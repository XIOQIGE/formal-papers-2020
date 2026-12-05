module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohit Mishra, Rene Schoof, Lawrence C.
   Washington, "Class groups of real cyclotomic fields", arXiv:2011.07409v1,
   https://arxiv.org/abs/2011.07409, DOI: https://doi.org/10.1007/s00605-020-01499-0. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.ClassGroup.Basic
public import TauCeti.NumberTheory.NumberField.RamifiedPrimes

import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.NumberField.Quadratic.Model
import TauCeti.NumberTheory.NumberField.QuadraticAlgebra
import TauCeti.NumberTheory.NumberField.Units.Dirichlet
import TauCeti.NumberTheory.NumberField.Units.Torsion

/-!
# Real Quadratic Fields with Prescribed Class-Group Element Order

Formalizes the theorem of Yamamoto (1970) and Weinberger (1973) invoked in Section 3 of
Mishra–Schoof–Washington (*Class groups of real cyclotomic fields*, `arXiv:2011.07409v1`): for every
odd positive integer $r \ge 1$ and finite set $S$ of natural numbers, there exist a squarefree
$d > 1$ with $d \equiv 1 \pmod{4}$, a fresh ramified prime $q \notin S$ dividing $d$ (with all
primes in $S$ unramified in $\mathbb{Q}(\sqrt{d})$), and $c \in \mathrm{Cl}(\mathcal{O}_K)$ of
exact order $r$, via Weinberger's archimedean trace bound on $D = p^{2r} + 4 = m^2 d$ under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2011_07409.exists_infinitely_many_realQuadratic_classGroup_element_order`

## Source correspondence

* `main.tex`, Section 3 (`lines 152–153`).
-/

public section

open IsDedekindDomain NumberField
open scoped NumberField

namespace Papers.arxiv_2011_07409

/-! ### Part 1: Squarefree Decomposition, Ramification, and Chinese Remainder Helpers -/

private theorem exists_sq_mul_squarefree :
    ∀ (D : ℕ), D ≠ 0 → ∃ m d : ℕ, D = m ^ 2 * d ∧ Squarefree d := by
  intro D; induction D using Nat.strongRecOn with
  | ind D ih =>
    intro hD
    by_cases hsf : Squarefree D
    · exact ⟨1, D, by ring, hsf⟩
    · simp only [Squarefree, Nat.isUnit_iff, not_forall] at hsf
      obtain ⟨x, ⟨D', rfl⟩, hx1⟩ := hsf
      have hx0 : x ≠ 0 := by rintro rfl; simp at hD
      have hD'0 : D' ≠ 0 := by rintro rfl; simp at hD
      have h4 : 4 ≤ x * x := by have h2 : 2 ≤ x := (by omega); nlinarith
      have hD'lt : D' < x * x * D' := by nlinarith [Nat.pos_of_ne_zero hD'0]
      obtain ⟨m', d, rfl, hsfd⟩ := ih D' hD'lt hD'0
      exact ⟨x * m', d, by ring, hsfd⟩

private theorem squarefree_intCast_of_nat {d : ℕ} (hsf : Squarefree d) : Squarefree (d : ℤ) := by
  intro x hxx
  have hu : IsUnit x.natAbs := hsf x.natAbs (Int.natCast_dvd_natCast.mp (by
    rw [← Int.natAbs_dvd, Int.natAbs_natCast, ← Int.natAbs_mul]; exact Int.natAbs_dvd.mpr hxx))
  rw [Nat.isUnit_iff] at hu; rw [Int.isUnit_iff]; omega

private theorem not_isSquare_intCast_of_one_lt {d : ℕ} (hd : 1 < d) (hsf : Squarefree d) :
    ¬ IsSquare (d : ℤ) := by
  rintro ⟨y, hy⟩
  rcases Int.isUnit_iff.mp (squarefree_intCast_of_nat hsf y (hy ▸ dvd_rfl)) with rfl | rfl <;>
    omega

private theorem discr_nat_eq {d : ℕ} [Fact (¬ IsSquare (d : ℚ))]
    (hsf : Squarefree (d : ℤ)) (hd4 : (d : ℤ) % 4 = 1) :
    NumberField.discr (QuadraticAlgebra ℚ (d : ℚ) 0) = (d : ℤ) := by
  have _ : Fact (¬ IsSquare (d : ℤ)) := ⟨Rat.isSquare_intCast_iff.not.mp Fact.out⟩
  exact QuadraticAlgebra.discr_eq_of_mod_four_eq_one (d := (d : ℤ)) hsf hd4

private theorem not_mem_ramifiedPrimes_of_not_dvd {d p : ℕ} [Fact (¬ IsSquare (d : ℚ))]
    (hsf : Squarefree (d : ℤ)) (hd4 : (d : ℤ) % 4 = 1) (hp : p.Prime) (hndvd : ¬ p ∣ d) :
    p ∉ NumberField.ramifiedPrimes (QuadraticAlgebra ℚ (d : ℚ) 0) := by
  rw [NumberField.mem_ramifiedPrimes_iff_dvd_discr hp, discr_nat_eq hsf hd4,
    Int.natCast_dvd_natCast]
  exact hndvd

private theorem exists_prime_avoiding_mod_four_eq_one (S : Finset ℕ) :
    ∃ q : ℕ, q.Prime ∧ q ∉ S ∧ q % 4 = 1 := by
  obtain ⟨q, hgt, hq, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (q := 4) (a := (1 : ZMod 4)) isUnit_one (S.sup id + 4)
  refine ⟨q, hq, fun hmem ↦ by have hle : q ≤ S.sup id := Finset.le_sup (f := id) hmem; omega, ?_⟩
  simpa using (ZMod.natCast_eq_natCast_iff' q 1 4).mp (by simpa using hmod)

private theorem coprime_sub_one_of_zmod_eq_neg_one {r p : ℕ} (hr : Odd r) (hp : 2 < p)
    (hmod : (p : ZMod r) = -1) : Nat.Coprime r (p - 1) := by
  have _ : NeZero r := ⟨ne_of_gt hr.pos⟩
  obtain ⟨k, hk⟩ : r ∣ p + 1 :=
    (ZMod.natCast_eq_zero_iff (p + 1) r).mp (by push_cast; rw [hmod]; ring)
  rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
  obtain ⟨ℓ, hℓ, hℓg⟩ := Nat.exists_prime_and_dvd hne
  have hℓr : ℓ ∣ r := dvd_trans hℓg (Nat.gcd_dvd_left _ _)
  have hℓ2 : ℓ ∣ 2 := (Nat.dvd_add_right (dvd_trans hℓg (Nat.gcd_dvd_right _ _))).mp (by
    rw [show p - 1 + 2 = r * k by omega]; exact dvd_mul_of_dvd_left hℓr k)
  exact hℓ.not_dvd_one (hr.coprime_two_right ▸ Nat.dvd_gcd hℓr hℓ2)

private theorem exists_crt_finset {ι : Type*} (s : Finset ι) (m r : ι → ℕ)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (m i) (m j)) :
    ∃ x : ℕ, ∀ i ∈ s, x ≡ r i [MOD m i] := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s has ih =>
    obtain ⟨x₀, hx₀⟩ := ih fun i hi j hj hij ↦
      hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    let crt := Nat.chineseRemainder (Nat.Coprime.prod_right fun i hi ↦
      hcop a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi) (fun h ↦ has (h ▸ hi)))
      (r a) x₀
    refine ⟨crt.val, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact crt.property.1
    · exact (crt.property.2.of_dvd (Finset.dvd_prod_of_mem m hi)).trans (hx₀ i hi)

/-! ### Part 2: Fresh Ramified Prime and Weinberger Parameter Selection -/

private theorem exists_fresh_prime_and_lift (r : ℕ) (hr : Odd r) (hr3 : 3 ≤ r) (B : Finset ℕ) :
    ∃ q t₀ a₀ : ℕ, q.Prime ∧ q ∉ B ∧ q % 4 = 1 ∧
      q ∣ t₀ ^ 2 + 4 ∧ ¬ q ^ 2 ∣ t₀ ^ 2 + 4 ∧
      (a₀ : ZMod (q ^ 2)) ^ r = (t₀ : ZMod (q ^ 2)) := by
  let crt := Nat.chineseRemainder (hr.coprime_two_right.symm.pow_left 2) 1 (r - 1)
  have hu_cop : Nat.Coprime crt.val (4 * r) := Nat.Coprime.mul_right
    (by rw [Nat.Coprime, Nat.ModEq.gcd_eq crt.property.1]; decide)
    (by rw [Nat.Coprime, Nat.ModEq.gcd_eq crt.property.2, show r = r - 1 + 1 by omega]
        exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _))
  have _ : NeZero (4 * r) := ⟨by omega⟩
  obtain ⟨q, hq_gt, hq, hq_mod⟩ := Nat.forall_exists_prime_gt_and_eq_mod (q := 4 * r)
    ((ZMod.isUnit_iff_coprime crt.val (4 * r)).mpr hu_cop) (max (B.sup id) (r + 4))
  have _ : Fact q.Prime := ⟨hq⟩
  have hq_not_B : q ∉ B := fun hmem ↦ by
    have hle : q ≤ B.sup id := Finset.le_sup (f := id) hmem
    have := lt_of_le_of_lt (le_max_left _ _) hq_gt; omega
  have hq_gt_r : r + 4 < q := lt_of_le_of_lt (le_max_right _ _) hq_gt
  have hq_mod_4r : q ≡ crt.val [MOD 4 * r] :=
    (ZMod.natCast_eq_natCast_iff q crt.val (4 * r)).mp hq_mod
  have hq4 : q % 4 = 1 := (hq_mod_4r.of_dvd (dvd_mul_right 4 r)).trans crt.property.1
  have hq_mod_r : (q : ZMod r) = -1 := by
    have _ : NeZero r := ⟨by omega⟩
    have hc := (ZMod.natCast_eq_natCast_iff q (r - 1) r).mpr
      ((hq_mod_4r.of_dvd (dvd_mul_left r 4)).trans crt.property.2)
    rw [hc, Nat.cast_sub (by omega : 1 ≤ r), ZMod.natCast_self, zero_sub, Nat.cast_one]
  have hcop_tot : Nat.Coprime r (Nat.totient (q ^ 2)) := by
    rw [Nat.totient_prime_pow hq (by omega : 0 < 2), pow_one]
    exact (hq.coprime_iff_not_dvd.mpr fun hd ↦ by have := Nat.le_of_dvd (by omega) hd; omega).symm
      |>.mul_right (coprime_sub_one_of_zmod_eq_neg_one hr (by omega) hq_mod_r)
  obtain ⟨y, hy⟩ : IsSquare (-1 : ZMod q) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  let t₁ : ℕ := (2 * y).val
  have ht₁_cast : (t₁ : ZMod q) = 2 * y := ZMod.natCast_zmod_val (2 * y)
  have ht₁_ndvd : ¬ q ∣ t₁ := fun hd ↦ by
    have h0 := (ZMod.natCast_eq_zero_iff t₁ q).mpr hd; rw [ht₁_cast] at h0
    have h2 : (2 : ZMod q) ≠ 0 := fun h ↦ by
      have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 q).mp h); omega
    exact mul_ne_zero h2 (by rintro rfl; simp at hy) h0
  have ht₁_dvd : q ∣ t₁ ^ 2 + 4 := by
    rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [ht₁_cast]; linear_combination 4 * hy.symm
  have ht₀_ex : ∃ t₀ : ℕ, ¬ q ∣ t₀ ∧ q ∣ t₀ ^ 2 + 4 ∧ ¬ q ^ 2 ∣ t₀ ^ 2 + 4 := by
    by_cases hsq_dvd : q ^ 2 ∣ t₁ ^ 2 + 4
    · refine ⟨t₁ + q, fun hd ↦ ht₁_ndvd ((Nat.dvd_add_left dvd_rfl).mp hd), ?_, fun h2 ↦ ?_⟩
      · rw [show (t₁ + q) ^ 2 + 4 = (t₁ ^ 2 + 4) + q * (2 * t₁ + q) by ring]
        exact dvd_add ht₁_dvd (dvd_mul_right q _)
      · rw [show (t₁ + q) ^ 2 + 4 = ((t₁ ^ 2 + 4) + q ^ 2) + q * (2 * t₁) by ring] at h2
        have hqm := (Nat.dvd_add_right (dvd_add hsq_dvd dvd_rfl)).mp h2; rw [sq] at hqm
        rcases hq.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_left hq.pos hqm) with hq2 | hqt
        · have := Nat.le_of_dvd (by decide) hq2; omega
        · exact ht₁_ndvd hqt
    · exact ⟨t₁, ht₁_ndvd, ht₁_dvd, hsq_dvd⟩
  obtain ⟨t₀, ht₀_ndvd, ht₀_dvd, ht₀_nsq⟩ := ht₀_ex
  have hcop_t₀ : Nat.Coprime t₀ (q ^ 2) :=
    ((hq.coprime_iff_not_dvd.mpr ht₀_ndvd).symm).pow_right 2
  let φq : ℕ := Nat.totient (q ^ 2)
  have hφq_gt1 : 1 < φq := by
    dsimp [φq]; rw [Nat.totient_prime_pow hq (by omega : 0 < 2), pow_one]
    have hq5 : 5 ≤ q := by omega
    have hq4' : 4 ≤ q - 1 := by omega
    nlinarith
  have _ : NeZero φq := ⟨by omega⟩
  let ur : (ZMod φq)ˣ := ZMod.unitOfCoprime r hcop_tot
  let e : ℕ := ((ur⁻¹ : (ZMod φq)ˣ) : ZMod φq).val
  have he : r * e % φq = 1 := by
    have hmul : ((r * e : ℕ) : ZMod φq) = ((1 : ℕ) : ZMod φq) := by
      push_cast; rw [ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime r hcop_tot]
      exact congrArg Units.val (mul_inv_cancel ur)
    have hmod := (ZMod.natCast_eq_natCast_iff' (r * e) 1 φq).mp hmul
    rwa [Nat.mod_eq_of_lt hφq_gt1] at hmod
  let a₀ : ℕ := (((ZMod.unitOfCoprime t₀ hcop_t₀) ^ e : (ZMod (q ^ 2))ˣ) : ZMod (q ^ 2)).val
  have _ : NeZero (q ^ 2) := ⟨pow_ne_zero 2 hq.ne_zero⟩
  refine ⟨q, t₀, a₀, hq, hq_not_B, hq4, ht₀_dvd, ht₀_nsq, ?_⟩
  rw [ZMod.natCast_zmod_val, ← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm e r,
    show r * e = 1 + φq * (r * e / φq) by have := Nat.div_add_mod (r * e) φq; omega,
    pow_add, pow_one, pow_mul, ZMod.pow_totient, one_pow, mul_one]
  exact ZMod.coe_unitOfCoprime t₀ hcop_t₀

private theorem exists_weinberger_params (r : ℕ) (hr : Odd r) (hr3 : 3 ≤ r) (S : Finset ℕ) :
    ∃ q_fresh p m d : ℕ,
      q_fresh.Prime ∧ q_fresh ∉ S ∧ 5 < q_fresh ∧ q_fresh ∣ d ∧
      p.Prime ∧ max r 5 < p ∧ p ^ (2 * r) + 4 = m ^ 2 * d ∧
      Odd m ∧ 5 < d ∧ Squarefree d ∧ d % 4 = 1 ∧
      ∀ p' ∈ S, p'.Prime → ¬ p' ∣ d := by
  obtain ⟨q_fresh, t₀, a₀, hq_prime, hq_not_B, _, ht₀_dvd, ht₀_nsq, ha₀_pow⟩ :=
    exists_fresh_prime_and_lift r hr hr3 (S ∪ {2, 3, 5})
  have hq_not_S : q_fresh ∉ S := fun h ↦ hq_not_B (Finset.mem_union_left _ h)
  have hq_gt5 : 5 < q_fresh := by
    have hnot : ∀ x ∈ ({2, 3, 5} : Finset ℕ), q_fresh ≠ x :=
      fun x hx h ↦ hq_not_B (Finset.mem_union_right _ (h ▸ hx))
    have h4 : q_fresh ≠ 4 := fun h ↦ by subst h; exact absurd hq_prime (by decide)
    have := hq_prime.two_le; simp only [Finset.mem_insert, Finset.mem_singleton] at hnot
    have := hnot 2 (by simp); have := hnot 3 (by simp); have := hnot 5 (by simp); omega
  have ha₀_cop : Nat.Coprime a₀ (q_fresh ^ 2) :=
    ((hq_prime.coprime_iff_not_dvd.mpr fun hd ↦ by
      have hmod_q : a₀ ^ r ≡ t₀ [MOD q_fresh] :=
        ((ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using ha₀_pow)).of_dvd
          (dvd_pow_self q_fresh (by omega))
      have hq_t₀ : q_fresh ∣ t₀ := (Nat.ModEq.dvd_iff hmod_q dvd_rfl).mp (dvd_pow hd (by omega))
      have hq_4 : q_fresh ∣ 4 := (Nat.dvd_add_right (dvd_pow hq_t₀ (by omega))).mp ht₀_dvd
      have := Nat.le_of_dvd (by decide) hq_4; omega).symm).pow_right 2
  let T : Finset ℕ := insert q_fresh (S.filter (fun p' ↦ p'.Prime ∧ p' ≠ 2))
  let modFn : ℕ → ℕ := fun x ↦ if x = q_fresh then q_fresh ^ 2 else x
  let remFn : ℕ → ℕ := fun x ↦ if x = q_fresh then a₀ else if x = 5 then 2 else 1
  have hT_prime : ∀ x ∈ T, x.Prime := fun x hx ↦
    (Finset.mem_insert.mp hx).elim (· ▸ hq_prime) fun hx' ↦ (Finset.mem_filter.mp hx').2.1
  obtain ⟨a_star, ha_star⟩ := exists_crt_finset T modFn remFn fun i hi j hj hij ↦ by
    have hcop_ij := (Nat.coprime_primes (hT_prime i hi) (hT_prime j hj)).mpr hij
    dsimp only [modFn]; split_ifs with h1 h2 h2
    · exact absurd (h1.trans h2.symm) hij
    · subst h1; exact hcop_ij.pow_left 2
    · subst h2; exact hcop_ij.pow_right 2
    · exact hcop_ij
  let M : ℕ := ∏ x ∈ T, modFn x
  have _ : NeZero M := ⟨Finset.prod_ne_zero_iff.mpr fun x hx ↦ by
    dsimp only [modFn]; split_ifs
    · exact pow_ne_zero 2 hq_prime.ne_zero
    · exact (hT_prime x hx).ne_zero⟩
  have ha_star_cop : Nat.Coprime a_star M := Nat.Coprime.prod_right fun x hx ↦ by
    rw [Nat.Coprime, Nat.ModEq.gcd_eq (ha_star x hx)]; dsimp only [modFn, remFn]
    split_ifs with h1 h2
    · exact ha₀_cop
    · subst h2; decide
    · exact Nat.coprime_one_left x
  obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ := Nat.forall_exists_prime_gt_and_eq_mod (q := M)
    ((ZMod.isUnit_iff_coprime a_star M).mpr ha_star_cop) (max r 5)
  have hp_mod_T : ∀ x ∈ T, p ≡ remFn x [MOD modFn x] := fun x hx ↦
    (((ZMod.natCast_eq_natCast_iff p a_star M).mp hp_mod).of_dvd
      (Finset.dvd_prod_of_mem modFn hx)).trans (ha_star x hx)
  let D : ℕ := p ^ (2 * r) + 4
  obtain ⟨m, d, hD_eq, hd_sf⟩ := exists_sq_mul_squarefree D (by positivity)
  have hD_mod4 : D % 4 = 1 := by
    rcases hp_prime.odd_of_ne_two (by omega) with ⟨k, rfl⟩
    have hp2 : (2 * k + 1) ^ 2 ≡ 1 [MOD 4] := by
      rw [Nat.ModEq, show (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 by ring]; omega
    have hpow4 : (2 * k + 1) ^ (2 * r) % 4 = 1 := by
      rw [pow_mul]; simpa [Nat.ModEq] using hp2.pow r
    dsimp only [D]; omega
  have hm_odd : Odd m := by
    by_contra hnot; obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.mp hnot
    have h4 : 4 ∣ D := hD_eq ▸ ⟨k ^ 2 * d, by ring⟩; omega
  have hd_mod4 : d % 4 = 1 := by
    rcases hm_odd with ⟨k, hk⟩
    have hm2 : m ^ 2 % 4 = 1 := by rw [show m ^ 2 = 4 * (k ^ 2 + k) + 1 by rw [hk]; ring]; omega
    have hmul := Nat.mul_mod (m ^ 2) d 4
    rw [← hD_eq, hD_mod4, hm2, one_mul, Nat.mod_mod] at hmul; omega
  have hD_mod_q2 : D ≡ t₀ ^ 2 + 4 [MOD q_fresh ^ 2] := by
    have hp_mod_q2 : p ≡ a₀ [MOD q_fresh ^ 2] := by
      simpa [modFn, remFn] using hp_mod_T q_fresh (Finset.mem_insert_self _ _)
    have hpr : p ^ r ≡ t₀ [MOD q_fresh ^ 2] :=
      (hp_mod_q2.pow r).trans (by rw [← ZMod.natCast_eq_natCast_iff]; simpa using ha₀_pow)
    rw [show D = (p ^ r) ^ 2 + 4 by dsimp only [D]; rw [← pow_mul, mul_comm r 2]]
    exact (hpr.pow 2).add_right 4
  have hq_dvd_d : q_fresh ∣ d := by
    have hq_dvd_D : q_fresh ∣ D :=
      (Nat.ModEq.dvd_iff (hD_mod_q2.of_dvd (dvd_pow_self q_fresh (by omega))) dvd_rfl).mpr ht₀_dvd
    have hq2_ndvd_D : ¬ q_fresh ^ 2 ∣ D :=
      fun hd ↦ ht₀_nsq ((Nat.ModEq.dvd_iff hD_mod_q2 dvd_rfl).mp hd)
    rw [hD_eq] at hq_dvd_D
    rcases hq_prime.dvd_mul.mp hq_dvd_D with hm2 | hd
    · exact absurd (hD_eq ▸ dvd_mul_of_dvd_left
        (pow_dvd_pow_of_dvd (hq_prime.dvd_of_dvd_pow hm2) 2) d) hq2_ndvd_D
    · exact hd
  have hd_gt5 : 5 < d := lt_of_lt_of_le hq_gt5
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (by rintro rfl; simp at hD_eq)) hq_dvd_d)
  refine ⟨q_fresh, p, m, d, hq_prime, hq_not_S, hq_gt5, hq_dvd_d, hp_prime, hp_gt,
    hD_eq, hm_odd, hd_gt5, hd_sf, hd_mod4, fun p' hp'S hp'p hdvd ↦ ?_⟩
  have hp'_ne2 : p' ≠ 2 := by rintro rfl; omega
  have hp'_ne_q : p' ≠ q_fresh := fun h ↦ hq_not_S (h ▸ hp'S)
  have hp'_dvd_D : p' ∣ D := hD_eq ▸ dvd_mul_of_dvd_right hdvd (m ^ 2)
  have hmod_p' :=
    hp_mod_T p' (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hp'S, hp'p, hp'_ne2⟩))
  simp only [modFn, remFn, hp'_ne_q, ↓reduceIte] at hmod_p'
  by_cases h5 : p' = 5
  · subst h5; simp only [↓reduceIte] at hmod_p'
    have h0 : ((2 ^ (2 * r) + 4 : ℕ) : ZMod 5) = 0 := (ZMod.natCast_eq_zero_iff _ 5).mpr
      ((Nat.ModEq.dvd_iff ((hmod_p'.pow (2 * r)).add_right 4) dvd_rfl).mp hp'_dvd_D)
    have hval : ((2 ^ (2 * r) + 4 : ℕ) : ZMod 5) = (3 : ZMod 5) := by
      push_cast; rw [pow_mul, show ((2 : ZMod 5) ^ 2) = (-1 : ZMod 5) by decide, hr.neg_one_pow]
      decide
    rw [hval] at h0; exact absurd h0 (by decide)
  · simp only [h5, ↓reduceIte] at hmod_p'
    have hp'_dvd_5 : p' ∣ 5 := (Nat.ModEq.dvd_iff
      (by simpa using (hmod_p'.pow (2 * r)).add_right 4) dvd_rfl).mp hp'_dvd_D
    rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hp'_dvd_5 with h1 | h5'
    · exact hp'p.ne_one h1
    · exact h5 h5'

/-! ### Part 3: Dedekind Ideal Root Extraction and Real Quadratic Arithmetic -/

private theorem exists_ideal_pow_eq_of_coprime_mul {R : Type*} [CommRing R] [IsDedekindDomain R]
    {A B C : Ideal R} {n : ℕ} (hn : n ≠ 0) (hA : A ≠ ⊥) (hB : B ≠ ⊥)
    (hcop : A ⊔ B = ⊤) (hmul : A * B = C ^ n) : ∃ I : Ideal R, I ≠ ⊥ ∧ I ^ n = A := by
  classical
  let fA := UniqueFactorizationMonoid.normalizedFactors A
  let fB := UniqueFactorizationMonoid.normalizedFactors B
  let fC := UniqueFactorizationMonoid.normalizedFactors C
  have hfac_eq : fA + fB = n • fC := by
    have h1 := UniqueFactorizationMonoid.normalizedFactors_mul hA hB
    rw [hmul] at h1
    exact h1.symm.trans (UniqueFactorizationMonoid.normalizedFactors_pow (x := C) n)
  have hdvd_cnt : ∀ P ∈ fA.toFinset, n ∣ Multiset.count P fA := fun P hP ↦ by
    have hPA := Multiset.mem_toFinset.mp hP
    have hPB : P ∉ fB := fun hPB ↦
      (Ideal.isPrime_of_prime (UniqueFactorizationMonoid.prime_of_normalized_factor P hPA)).ne_top
        (top_le_iff.mp (hcop ▸ sup_le
          (Ideal.dvd_iff_le.mp (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hPA))
          (Ideal.dvd_iff_le.mp (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hPB))))
    have hcnt := congrArg (Multiset.count P) hfac_eq
    simp only [Multiset.count_add, Multiset.count_nsmul, Multiset.count_eq_zero.mpr hPB,
      add_zero] at hcnt
    exact ⟨Multiset.count P fC, hcnt⟩
  let I : Ideal R := ∏ P ∈ fA.toFinset, P ^ (Multiset.count P fA / n)
  have hI_pow : I ^ n = A :=
    calc I ^ n = ∏ P ∈ fA.toFinset, (P ^ (Multiset.count P fA / n)) ^ n :=
          (Finset.prod_pow _ _ _).symm
      _ = ∏ P ∈ fA.toFinset, P ^ Multiset.count P fA := Finset.prod_congr rfl fun P hP ↦ by
          rw [← pow_mul, Nat.div_mul_cancel (hdvd_cnt P hP)]
      _ = fA.prod := (Finset.prod_multiset_count fA).symm
      _ = A := Ideal.prod_normalizedFactors_eq_self hA
  exact ⟨I, fun h0 ↦ by
    rw [h0, ← Ideal.zero_eq_bot, zero_pow hn, Ideal.zero_eq_bot] at hI_pow
    exact hA hI_pow.symm, hI_pow⟩

private def realEmbed (d : ℕ) (s : ℝ) (hs : s * s = (d : ℝ)) :
    QuadraticAlgebra ℚ (d : ℚ) 0 →+* ℝ where
  toFun z := (z.re : ℝ) + (z.im : ℝ) * s
  map_one' := by simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_mul' x y := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, zero_mul, add_zero,
      Rat.cast_add, Rat.cast_mul, Rat.cast_natCast]
    have : (d : ℝ) * (x.im : ℝ) * (y.im : ℝ) = (s * s) * (x.im : ℝ) * (y.im : ℝ) := by rw [hs]
    linarith [show ((x.re : ℝ) + x.im * s) * ((y.re : ℝ) + y.im * s) =
      (x.re : ℝ) * y.re + (s * s) * x.im * y.im + ((x.re : ℝ) * y.im + x.im * y.re) * s by ring]
  map_zero' := by simp
  map_add' x y := by
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, Rat.cast_add]; ring

section
variable {d : ℕ} [Fact (¬ IsSquare (d : ℚ))]

private noncomputable def equivHalf (hsf : Squarefree (d : ℤ)) (hd4 : (d : ℤ) % 4 = 1) :
    𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0) ≃ₐ[ℤ] QuadraticAlgebra ℤ (((d : ℤ) - 1) / 4) 1 :=
  let _ : Fact (¬ IsSquare (d : ℤ)) := ⟨Rat.isSquare_intCast_iff.not.mp Fact.out⟩
  QuadraticAlgebra.ringOfIntegersEquivHalf (d := (d : ℤ)) hsf hd4

private theorem equivHalf_symm_coe (hsf : Squarefree (d : ℤ)) (hd4 : (d : ℤ) % 4 = 1)
    (z : QuadraticAlgebra ℤ (((d : ℤ) - 1) / 4) 1) :
    (((equivHalf hsf hd4).symm z : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) :
      QuadraticAlgebra ℚ (d : ℚ) 0) = ⟨z.re + z.im / 2, z.im / 2⟩ :=
  let _ : Fact (¬ IsSquare (d : ℤ)) := ⟨Rat.isSquare_intCast_iff.not.mp Fact.out⟩
  QuadraticAlgebra.ringOfIntegersEquivHalf_symm_apply_coe (d := (d : ℤ)) hsf hd4 z

private theorem equivHalf_re (hsf : Squarefree (d : ℤ)) (hd4 : (d : ℤ) % 4 = 1)
    (z : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) :
    ((equivHalf hsf hd4 z).re : ℚ) =
      (z : QuadraticAlgebra ℚ (d : ℚ) 0).re - (z : QuadraticAlgebra ℚ (d : ℚ) 0).im :=
  let _ : Fact (¬ IsSquare (d : ℤ)) := ⟨Rat.isSquare_intCast_iff.not.mp Fact.out⟩
  QuadraticAlgebra.ringOfIntegersEquivHalf_apply_re (d := (d : ℤ)) hsf hd4 z

private theorem equivHalf_im (hsf : Squarefree (d : ℤ)) (hd4 : (d : ℤ) % 4 = 1)
    (z : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) :
    ((equivHalf hsf hd4 z).im : ℚ) = 2 * (z : QuadraticAlgebra ℚ (d : ℚ) 0).im :=
  let _ : Fact (¬ IsSquare (d : ℤ)) := ⟨Rat.isSquare_intCast_iff.not.mp Fact.out⟩
  QuadraticAlgebra.ringOfIntegersEquivHalf_apply_im (d := (d : ℤ)) hsf hd4 z

private noncomputable def realEmbedInt (s : ℝ) (hs : s * s = (d : ℝ)) :
    𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0) →+* ℝ :=
  (realEmbed d s hs).comp (algebraMap (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) _)

private theorem realEmbedInt_apply (s : ℝ) (hs : s * s = (d : ℝ))
    (z : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) :
    realEmbedInt s hs z = realEmbed d s hs (z : QuadraticAlgebra ℚ (d : ℚ) 0) := rfl

private theorem realEmbedInt_unit_zpow (s : ℝ) (hs : s * s = (d : ℝ))
    (u : (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))ˣ) (t : ℤ) :
    realEmbedInt s hs ((u ^ t : (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))ˣ) : 𝓞 _) =
      (realEmbedInt s hs (u : 𝓞 _)) ^ t := by
  let φ : (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))ˣ →* ℝˣ := Units.map (realEmbedInt s hs).toMonoidHom
  change ((φ (u ^ t) : ℝˣ) : ℝ) = _; rw [map_zpow, Units.val_zpow_eq_zpow_val]; rfl

private noncomputable def conjInt (hsf : Squarefree (d : ℤ)) (hd4 : (d : ℤ) % 4 = 1) :
    𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0) →+* 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0) :=
  let e := equivHalf hsf hd4
  { toFun z := e.symm (star (e z)), map_one' := by simp, map_mul' _ _ := by simp,
    map_zero' := by simp, map_add' _ _ := by simp }

private theorem conjInt_coe (hsf : Squarefree (d : ℤ)) (hd4 : (d : ℤ) % 4 = 1)
    (z : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) :
    (conjInt hsf hd4 z : QuadraticAlgebra ℚ (d : ℚ) 0) =
      star (z : QuadraticAlgebra ℚ (d : ℚ) 0) := by
  dsimp only [conjInt, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]; rw [equivHalf_symm_coe]
  have hre := equivHalf_re hsf hd4 z; have him := equivHalf_im hsf hd4 z
  ext
  · simp only [QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, one_mul, zero_mul, add_zero,
      Int.cast_add, Int.cast_neg]; linarith
  · simp only [QuadraticAlgebra.im_star, Int.cast_neg]; linarith

private theorem realEmbedInt_neg_eq_pos_conjInt (hsf : Squarefree (d : ℤ))
    (hd4 : (d : ℤ) % 4 = 1) (z : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) :
    realEmbedInt (-Real.sqrt d) (by simp [Real.mul_self_sqrt (Nat.cast_nonneg d)]) z =
      realEmbedInt (Real.sqrt d) (Real.mul_self_sqrt (Nat.cast_nonneg d))
        (conjInt hsf hd4 z) := by
  rw [realEmbedInt_apply, realEmbedInt_apply, conjInt_coe]
  simp only [realEmbed, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, zero_mul, add_zero, Rat.cast_neg]; ring

private noncomputable def intTrace (hsf : Squarefree (d : ℤ)) (hd4 : (d : ℤ) % 4 = 1)
    (z : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) : ℤ :=
  2 * (equivHalf hsf hd4 z).re + (equivHalf hsf hd4 z).im

private noncomputable def intNorm (hsf : Squarefree (d : ℤ)) (hd4 : (d : ℤ) % 4 = 1)
    (z : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) : ℤ :=
  let w := equivHalf hsf hd4 z; w.re ^ 2 + w.re * w.im - ((d : ℤ) - 1) / 4 * w.im ^ 2

private theorem intTrace_cast_ringOfIntegers (hsf : Squarefree (d : ℤ)) (hd4 : (d : ℤ) % 4 = 1)
    (z : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) :
    ((intTrace hsf hd4 z : ℤ) : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) = z + conjInt hsf hd4 z := by
  apply Subtype.ext
  change ((intTrace hsf hd4 z : ℤ) : QuadraticAlgebra ℚ (d : ℚ) 0) =
    (z : QuadraticAlgebra ℚ (d : ℚ) 0) + (conjInt hsf hd4 z : QuadraticAlgebra ℚ (d : ℚ) 0)
  rw [conjInt_coe]; have hre := equivHalf_re hsf hd4 z; have him := equivHalf_im hsf hd4 z
  ext
  · rw [QuadraticAlgebra.re_intCast]; dsimp only [intTrace]
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_star, zero_mul, add_zero,
      Int.cast_add, Int.cast_mul, Int.cast_ofNat]; linarith
  · rw [QuadraticAlgebra.im_intCast]
    simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_star]; ring

private theorem intTrace_cast_real (hsf : Squarefree (d : ℤ)) (hd4 : (d : ℤ) % 4 = 1)
    (z : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) :
    ((intTrace hsf hd4 z : ℤ) : ℝ) =
      realEmbedInt (Real.sqrt d) (Real.mul_self_sqrt (Nat.cast_nonneg d)) z +
        realEmbedInt (-Real.sqrt d) (by simp [Real.mul_self_sqrt (Nat.cast_nonneg d)]) z := by
  have h := congrArg (realEmbedInt (Real.sqrt d) (Real.mul_self_sqrt (Nat.cast_nonneg d)))
    (intTrace_cast_ringOfIntegers hsf hd4 z)
  rwa [map_intCast, map_add, ← realEmbedInt_neg_eq_pos_conjInt hsf hd4 z] at h

private theorem intNorm_cast_ringOfIntegers (hsf : Squarefree (d : ℤ)) (hd4 : (d : ℤ) % 4 = 1)
    (z : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) :
    ((intNorm hsf hd4 z : ℤ) : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) = z * conjInt hsf hd4 z := by
  apply Subtype.ext
  change ((intNorm hsf hd4 z : ℤ) : QuadraticAlgebra ℚ (d : ℚ) 0) =
    (z : QuadraticAlgebra ℚ (d : ℚ) 0) * (conjInt hsf hd4 z : QuadraticAlgebra ℚ (d : ℚ) 0)
  rw [conjInt_coe]; have hre := equivHalf_re hsf hd4 z; have him := equivHalf_im hsf hd4 z
  have h4q : (4 : ℚ) * ((((d : ℤ) - 1) / 4 : ℤ) : ℚ) = (d : ℚ) - 1 := by
    exact_mod_cast (by omega : (4 : ℤ) * (((d : ℤ) - 1) / 4) = (d : ℤ) - 1)
  ext
  · rw [QuadraticAlgebra.re_intCast]; dsimp only [intNorm]
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star,
      zero_mul, add_zero, Int.cast_sub, Int.cast_add, Int.cast_pow, Int.cast_mul, hre, him]
    linear_combination -h4q * (z : QuadraticAlgebra ℚ (d : ℚ) 0).im ^ 2
  · rw [QuadraticAlgebra.im_intCast]
    simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star,
      zero_mul, add_zero]; ring

private theorem intNorm_pow (hsf : Squarefree (d : ℤ)) (hd4 : (d : ℤ) % 4 = 1)
    (x : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) (n : ℕ) :
    intNorm hsf hd4 (x ^ n) = (intNorm hsf hd4 x) ^ n := by
  apply Int.cast_injective (α := 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))
  rw [intNorm_cast_ringOfIntegers, map_pow, Int.cast_pow, intNorm_cast_ringOfIntegers, mul_pow]

private theorem four_mul_intNorm_eq (hsf : Squarefree (d : ℤ)) (hd4 : (d : ℤ) % 4 = 1)
    (z : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) :
    ∃ v : ℤ, 4 * intNorm hsf hd4 z = (intTrace hsf hd4 z) ^ 2 - (d : ℤ) * v ^ 2 := by
  refine ⟨(equivHalf hsf hd4 z).im, ?_⟩; dsimp only [intNorm, intTrace]
  linear_combination -(by omega : (4 : ℤ) * (((d : ℤ) - 1) / 4) = (d : ℤ) - 1) *
    (equivHalf hsf hd4 z).im ^ 2

private theorem eq_intCast_of_conjInt_eq (hsf : Squarefree (d : ℤ)) (hd4 : (d : ℤ) % 4 = 1)
    (z : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) (hz : conjInt hsf hd4 z = z) :
    ∃ n : ℤ, z = (n : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) := by
  have him_q : (z : QuadraticAlgebra ℚ (d : ℚ) 0).im = 0 := by
    have hc := congrArg (fun x : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0) ↦
      (x : QuadraticAlgebra ℚ (d : ℚ) 0).im) hz
    rw [conjInt_coe, QuadraticAlgebra.im_star] at hc; linarith
  refine ⟨(equivHalf hsf hd4 z).re, Subtype.ext ?_⟩
  change (z : QuadraticAlgebra ℚ (d : ℚ) 0) = (((equivHalf hsf hd4 z).re : ℤ) : _)
  have hre := equivHalf_re hsf hd4 z; rw [him_q, sub_zero] at hre
  ext
  · rw [QuadraticAlgebra.re_intCast]; exact hre.symm
  · rw [QuadraticAlgebra.im_intCast]; exact him_q

private theorem int_dvd_of_intCast_dvd (hsf : Squarefree (d : ℤ)) (hd4 : (d : ℤ) % 4 = 1)
    {a b : ℤ} (h : ((a : ℤ) : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) ∣
      ((b : ℤ) : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))) : a ∣ b := by
  obtain ⟨w, hw⟩ := h; have heq := congrArg (fun x ↦ (equivHalf hsf hd4 x).re) hw
  simp only [map_intCast, map_mul, QuadraticAlgebra.re_intCast, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_intCast, zero_mul, mul_zero, add_zero] at heq
  exact ⟨(equivHalf hsf hd4 w).re, heq⟩

private theorem unit_decomp_realQuadratic (hd : 1 < d) (hsf : Squarefree (d : ℤ))
    (hd4 : (d : ℤ) % 4 = 1) :
    ∃ η : (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))ˣ,
      ∀ v : (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))ˣ,
        ∃ (σ : (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))ˣ) (k : ℤ),
          (σ = 1 ∨ σ = -1) ∧ v = σ * η ^ k := by
  let K := QuadraticAlgebra ℚ (d : ℚ) 0
  have hdeg : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two (d : ℚ) 0
  have htr : IsTotallyReal K :=
    NumberField.IsTotallyReal.of_zero_lt_discr (by rw [discr_nat_eq hsf hd4]; omega) (by omega)
  let w : InfinitePlace K := InfinitePlace.mk
    (Complex.ofRealHom.comp (realEmbed d (Real.sqrt d) (Real.mul_self_sqrt (Nat.cast_nonneg d))))
  have hw : w.IsReal := htr.isReal w
  obtain ⟨η, hη⟩ := NumberField.Units.exists_closure_sup_torsion_eq_top_of_rank_eq_one
    (NumberField.Units.rank_eq_one_of_finrank_eq_two_of_isReal hdeg hw)
  refine ⟨η, fun v ↦ ?_⟩
  obtain ⟨g, hg, ζ, hζ, rfl⟩ := Subgroup.mem_sup.mp (show v ∈ _ by rw [hη]; trivial)
  obtain ⟨k, rfl⟩ := Subgroup.mem_closure_singleton.mp hg
  exact ⟨ζ, k, TauCeti.NumberField.Units.torsion_eq_one_or_neg_one_of_isReal hw ⟨ζ, hζ⟩,
    mul_comm _ _⟩

end

/-! ### Part 4: Lucas Non-Power Lemma for the Unit `ε` -/

private theorem prime_dvd_int_of_mul_eq_prime_pow {p r : ℕ} (hp : p.Prime) {x y : ℤ}
    (hx : 1 < x) (hxy : x * y = (p : ℤ) ^ r) : (p : ℤ) ∣ x := by
  have hnat : x.natAbs * y.natAbs = p ^ r := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs hxy
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp ⟨y.natAbs, hnat.symm⟩
  have hk_pos : 1 ≤ k := by by_contra h0; rw [show k = 0 by omega, pow_zero] at hk; omega
  exact Int.natCast_dvd.mpr (hk ▸ dvd_pow_self p (by omega))

private theorem lucas_unit_not_pow_prime {d p r ℓ : ℕ} [Fact (¬ IsSquare (d : ℚ))]
    (hd5 : 5 < d) (hsf : Squarefree (d : ℤ)) (hd4 : (d : ℤ) % 4 = 1)
    (hp : p.Prime) (hr_pos : 0 < r) (hpr : r < p) (hℓ : ℓ.Prime) (hℓr : ℓ ∣ r) (hℓ_odd : Odd ℓ)
    (εU : (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))ˣ)
    (hε_norm : intNorm hsf hd4 (εU : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) = -1)
    (hε_trace : intTrace hsf hd4 (εU : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) = (p : ℤ) ^ r)
    (hε_gt1 : 1 < realEmbedInt (Real.sqrt d) (Real.mul_self_sqrt (Nat.cast_nonneg d))
      (εU : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))) :
    ¬ ∃ δ : (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))ˣ, δ ^ ℓ = εU := by
  let K := QuadraticAlgebra ℚ (d : ℚ) 0
  let ι₁ : 𝓞 K →+* ℝ := realEmbedInt (Real.sqrt d) (Real.mul_self_sqrt (Nat.cast_nonneg d))
  let ι₂ : 𝓞 K →+* ℝ :=
    realEmbedInt (-Real.sqrt d) (by simp [Real.mul_self_sqrt (Nat.cast_nonneg d)])
  rintro ⟨δ, hδ⟩
  have hδ_val : (δ : 𝓞 K) ^ ℓ = (εU : 𝓞 K) := by rw [← Units.val_pow_eq_pow_val, hδ]
  have hδ_norm : intNorm hsf hd4 (δ : 𝓞 K) = -1 := by
    have hpow : (intNorm hsf hd4 (δ : 𝓞 K)) ^ ℓ = -1 := by rw [← intNorm_pow, hδ_val, hε_norm]
    rcases Int.isUnit_iff.mp ((isUnit_pow_iff hℓ.ne_zero).mp (hpow ▸ isUnit_one.neg)) with h1 | h1
    · rw [h1, one_pow] at hpow; omega
    · exact h1
  have hconj_inv : ∀ w : (𝓞 K)ˣ, intNorm hsf hd4 (w : 𝓞 K) = -1 →
      conjInt hsf hd4 (w : 𝓞 K) = -((w⁻¹ : (𝓞 K)ˣ) : 𝓞 K) := fun w hw ↦ by
    have hmul : (w : 𝓞 K) * conjInt hsf hd4 (w : 𝓞 K) = -1 := by
      rw [← intNorm_cast_ringOfIntegers, hw]; simp
    have h1 := congrArg (((w⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * ·) hmul
    rw [← mul_assoc, Units.inv_mul, one_mul] at h1; linear_combination h1
  have hδ_conj := hconj_inv δ hδ_norm; have hε_conj := hconj_inv εU hε_norm
  have hι₁_δ_gt1 : 1 < ι₁ (δ : 𝓞 K) := by
    have hpow : (ι₁ (δ : 𝓞 K)) ^ ℓ = ι₁ (εU : 𝓞 K) := by rw [← map_pow, hδ_val]
    by_contra hle; push Not at hle
    by_cases h0 : 0 ≤ ι₁ (δ : 𝓞 K)
    · have := pow_le_pow_left₀ h0 hle ℓ; rw [one_pow, hpow] at this; linarith only [this, hε_gt1]
    · push Not at h0; linarith only [hℓ_odd.pow_neg h0, hpow, hε_gt1]
  let u : ℤ := intTrace hsf hd4 (δ : 𝓞 K)
  have hu_pos : 0 < u := by
    have hmul : ι₁ (δ : 𝓞 K) * ι₂ (δ : 𝓞 K) = -1 := by
      have h := congrArg ι₁ (intNorm_cast_ringOfIntegers hsf hd4 (δ : 𝓞 K))
      rw [hδ_norm, map_intCast, map_mul, ← realEmbedInt_neg_eq_pos_conjInt hsf hd4 (δ : 𝓞 K)] at h
      simpa [ι₁, ι₂] using h.symm
    have htr_r : (u : ℝ) = ι₁ (δ : 𝓞 K) + ι₂ (δ : 𝓞 K) := intTrace_cast_real hsf hd4 (δ : 𝓞 K)
    have hι₂ : ι₂ (δ : 𝓞 K) = -(ι₁ (δ : 𝓞 K))⁻¹ := by
      have hne : ι₁ (δ : 𝓞 K) ≠ 0 := by linarith only [hι₁_δ_gt1]
      field_simp; linarith only [hmul]
    exact_mod_cast (by
      linarith only [htr_r, hι₂, (inv_lt_one_iff₀).mpr (Or.inr hι₁_δ_gt1), hι₁_δ_gt1] :
      (0 : ℝ) < (u : ℝ))
  have hu_ge2 : 2 ≤ u := by
    by_contra hlt; have hu1 : u = 1 := by omega
    obtain ⟨v, hv⟩ := four_mul_intNorm_eq hsf hd4 (δ : 𝓞 K)
    rw [hδ_norm] at hv; change 4 * (-1) = u ^ 2 - (d : ℤ) * v ^ 2 at hv; rw [hu1] at hv
    have hv_ne0 : v ≠ 0 := by rintro rfl; omega
    have hv2 : 1 ≤ v ^ 2 := by rcases lt_or_gt_of_ne hv_ne0 with h | h <;> nlinarith only [h]
    nlinarith only [hv, hv2, show (6 : ℤ) ≤ (d : ℤ) by omega]
  have hδ2_val : ((δ ^ (2 : ℤ) : (𝓞 K)ˣ) : 𝓞 K) = (δ : 𝓞 K) * (δ : 𝓞 K) := by simp [sq]
  have hδm2_val : ((δ ^ (-2 : ℤ) : (𝓞 K)ˣ) : 𝓞 K) =
      ((δ⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * ((δ⁻¹ : (𝓞 K)ˣ) : 𝓞 K) := by
    rw [show (-2 : ℤ) = -1 + -1 by rfl, zpow_add, zpow_neg_one, Units.val_mul]
  let Q_ring : 𝓞 K := ∑ j ∈ Finset.range ℓ, ((δ ^ ((ℓ : ℤ) - 1 - 2 * (j : ℤ)) : (𝓞 K)ˣ) : 𝓞 K)
  let φ : (𝓞 K)ˣ →* (𝓞 K)ˣ := Units.map (conjInt hsf hd4).toMonoidHom
  have hφ2 : φ (δ ^ (2 : ℤ)) = δ ^ (-2 : ℤ) := by
    apply Units.ext; change conjInt hsf hd4 ((δ ^ (2 : ℤ) : (𝓞 K)ˣ) : 𝓞 K) = _
    rw [hδ2_val, map_mul, hδ_conj, hδm2_val]; ring
  have hconj_zpow_even : ∀ t : ℤ,
      conjInt hsf hd4 ((δ ^ (2 * t) : (𝓞 K)ˣ) : 𝓞 K) =
        ((δ ^ (-(2 * t)) : (𝓞 K)ˣ) : 𝓞 K) := fun t ↦ by
    change ((φ (δ ^ (2 * t)) : (𝓞 K)ˣ) : 𝓞 K) = _
    rw [zpow_mul, map_zpow, hφ2, ← zpow_mul, neg_mul]
  have hQ_conj : conjInt hsf hd4 Q_ring = Q_ring := by
    dsimp only [Q_ring]; rw [map_sum]; rcases hℓ_odd with ⟨h, hh⟩
    refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans (Finset.sum_range_reflect
      (fun j ↦ ((δ ^ ((ℓ : ℤ) - 1 - 2 * (j : ℤ)) : (𝓞 K)ˣ) : 𝓞 K)) ℓ)
    have hj_lt : j < ℓ := Finset.mem_range.mp hj
    rw [show (ℓ : ℤ) - 1 - 2 * (j : ℤ) = 2 * ((h : ℤ) - (j : ℤ)) by omega, hconj_zpow_even]
    congr 2; omega
  obtain ⟨Q, hQ_eq⟩ := eq_intCast_of_conjInt_eq hsf hd4 Q_ring hQ_conj
  have hu_ring : (u : 𝓞 K) = (δ : 𝓞 K) - ((δ⁻¹ : (𝓞 K)ˣ) : 𝓞 K) := by
    dsimp only [u]; rw [intTrace_cast_ringOfIntegers, hδ_conj]; ring
  have hprod_ring : (u : 𝓞 K) * Q_ring = ((p : ℤ) ^ r : 𝓞 K) := by
    rw [hu_ring]; dsimp only [Q_ring]; rw [Finset.mul_sum]
    have hterm : ∀ j ∈ Finset.range ℓ,
        ((δ : 𝓞 K) - ((δ⁻¹ : (𝓞 K)ˣ) : 𝓞 K)) *
          ((δ ^ ((ℓ : ℤ) - 1 - 2 * (j : ℤ)) : (𝓞 K)ˣ) : 𝓞 K) =
        ((δ ^ ((ℓ : ℤ) - 2 * (j : ℤ)) : (𝓞 K)ˣ) : 𝓞 K) -
          ((δ ^ ((ℓ : ℤ) - 2 * ((j + 1 : ℕ) : ℤ)) : (𝓞 K)ˣ) : 𝓞 K) := fun j _ ↦ by
      rw [sub_mul, ← Units.val_mul, ← Units.val_mul,
        show δ * δ ^ ((ℓ : ℤ) - 1 - 2 * (j : ℤ)) = δ ^ ((ℓ : ℤ) - 2 * (j : ℤ)) by
          rw [← zpow_one_add]; congr 1; ring,
        show δ⁻¹ * δ ^ ((ℓ : ℤ) - 1 - 2 * (j : ℤ)) = δ ^ ((ℓ : ℤ) - 2 * ((j + 1 : ℕ) : ℤ)) by
          rw [← zpow_neg_one, ← zpow_add]; congr 1; push_cast; ring]
    rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub'
      (fun j ↦ ((δ ^ ((ℓ : ℤ) - 2 * (j : ℤ)) : (𝓞 K)ˣ) : 𝓞 K)) ℓ,
      show ((δ ^ ((ℓ : ℤ) - 2 * (0 : ℕ)) : (𝓞 K)ˣ) : 𝓞 K) = (εU : 𝓞 K) by simp [← hδ],
      show ((δ ^ ((ℓ : ℤ) - 2 * (ℓ : ℤ)) : (𝓞 K)ˣ) : 𝓞 K) = ((εU⁻¹ : (𝓞 K)ˣ) : 𝓞 K) by
        rw [show (ℓ : ℤ) - 2 * (ℓ : ℤ) = -(ℓ : ℤ) by ring, zpow_neg, zpow_natCast, hδ]]
    have htr_ε := intTrace_cast_ringOfIntegers hsf hd4 (εU : 𝓞 K)
    rw [hε_trace, hε_conj] at htr_ε; push_cast at htr_ε ⊢; linear_combination -htr_ε
  have huQ : u * Q = (p : ℤ) ^ r := by
    apply Int.cast_injective (α := 𝓞 K); push_cast; rw [← hQ_eq, hprod_ring]; push_cast; rfl
  have hQ_gt1 : 1 < Q := by
    let g : ℕ → ℝ := fun j ↦ ι₁ ((δ ^ ((ℓ : ℤ) - 1 - 2 * (j : ℤ)) : (𝓞 K)ˣ) : 𝓞 K)
    have hι₁_Q : (Q : ℝ) = ∑ j ∈ Finset.range ℓ, g j := by
      rw [← map_intCast ι₁, ← hQ_eq]; dsimp only [Q_ring, g]; rw [map_sum]
    have h0_gt1 : 1 < g 0 := by
      have hℓ2 := hℓ.two_le; dsimp only [g]
      rw [realEmbedInt_unit_zpow,
        show (ℓ : ℤ) - 1 - 2 * ((0 : ℕ) : ℤ) = ((ℓ - 1 : ℕ) : ℤ) by omega, zpow_natCast]
      exact one_lt_pow₀ hι₁_δ_gt1 (by omega)
    have hsum_ge : g 0 ≤ ∑ j ∈ Finset.range ℓ, g j :=
      Finset.single_le_sum (fun j _ ↦ by
        dsimp only [g]; rw [realEmbedInt_unit_zpow]
        exact le_of_lt (zpow_pos (by linarith only [hι₁_δ_gt1]) _))
        (Finset.mem_range.mpr hℓ.pos)
    exact_mod_cast (by linarith only [hι₁_Q, h0_gt1, hsum_ge] : (1 : ℝ) < (Q : ℝ))
  have hp_dvd_u : (p : ℤ) ∣ u := prime_dvd_int_of_mul_eq_prime_pow hp (by omega) huQ
  have hp_dvd_Q : (p : ℤ) ∣ Q := prime_dvd_int_of_mul_eq_prime_pow hp hQ_gt1 (mul_comm u Q ▸ huQ)
  have hu_dvd_even : ∀ t : ℤ, (u : 𝓞 K) ∣ ((δ ^ (2 * t) : (𝓞 K)ˣ) : 𝓞 K) - 1 := fun t ↦ by
    rcases Int.eq_nat_or_neg t with ⟨n, rfl | rfl⟩
    · rw [show ((δ ^ (2 * (n : ℤ)) : (𝓞 K)ˣ) : 𝓞 K) = ((δ ^ (2 : ℤ) : (𝓞 K)ˣ) : 𝓞 K) ^ n by
        rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul], ← one_pow n]
      exact dvd_trans ⟨(δ : 𝓞 K), by rw [hu_ring, hδ2_val, sub_mul, Units.inv_mul]⟩
        (sub_dvd_pow_sub_pow _ 1 n)
    · rw [show ((δ ^ (2 * -(n : ℤ)) : (𝓞 K)ˣ) : 𝓞 K) = ((δ ^ (-2 : ℤ) : (𝓞 K)ˣ) : 𝓞 K) ^ n by
        rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, mul_neg, neg_mul],
        ← one_pow n]
      exact dvd_trans ⟨-((δ⁻¹ : (𝓞 K)ˣ) : 𝓞 K),
        by rw [hu_ring, hδm2_val]; linear_combination Units.mul_inv δ⟩ (sub_dvd_pow_sub_pow _ 1 n)
  have hu_dvd_Qsub : (u : 𝓞 K) ∣ Q_ring - (ℓ : 𝓞 K) := by
    have hdiff : Q_ring - (ℓ : 𝓞 K) =
        ∑ j ∈ Finset.range ℓ, (((δ ^ ((ℓ : ℤ) - 1 - 2 * (j : ℤ)) : (𝓞 K)ˣ) : 𝓞 K) - 1) := by
      dsimp only [Q_ring]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [hdiff]; refine Finset.dvd_sum fun j _ ↦ ?_; rcases hℓ_odd with ⟨h, hh⟩
    rw [show (ℓ : ℤ) - 1 - 2 * (j : ℤ) = 2 * ((h : ℤ) - (j : ℤ)) by omega]
    exact hu_dvd_even ((h : ℤ) - (j : ℤ))
  have hp_dvd_Qsub : (p : ℤ) ∣ Q - (ℓ : ℤ) := by
    apply int_dvd_of_intCast_dvd hsf hd4; obtain ⟨c, hc⟩ := hp_dvd_u
    rw [show ((Q - (ℓ : ℤ) : ℤ) : 𝓞 K) = Q_ring - (ℓ : 𝓞 K) by rw [hQ_eq]; push_cast; rfl]
    exact dvd_trans ⟨(c : 𝓞 K), by exact_mod_cast hc⟩ hu_dvd_Qsub
  have hp_dvd_ℓ : p ∣ ℓ :=
    Int.natCast_dvd_natCast.mp (by simpa using dvd_sub hp_dvd_Q hp_dvd_Qsub)
  have := Nat.le_of_dvd hr_pos hℓr; have := Nat.le_of_dvd hℓ.pos hp_dvd_ℓ; omega

/-! ### Part 5: Weinberger Archimedean Trace Bounds -/

private theorem not_int_of_gt_lt_add_one {n : ℤ} {x : ℝ} (h1 : (n : ℝ) < x)
    (h2 : x < (n : ℝ) + 1) : ¬ ∃ z : ℤ, (z : ℝ) = x := by
  rintro ⟨z, rfl⟩
  have : n < z := by exact_mod_cast h1
  have : z < n + 1 := by exact_mod_cast h2
  omega

private theorem pow_ge_343 {q₀ ℓ : ℕ} (hq₀ : 7 ≤ q₀) (hℓ3 : 3 ≤ ℓ) :
    (343 : ℝ) ≤ (q₀ : ℝ) ^ ℓ :=
  calc (343 : ℝ) = 7 ^ 3 := by norm_num
    _ ≤ 7 ^ ℓ := pow_le_pow_right₀ (by norm_num) hℓ3
    _ ≤ (q₀ : ℝ) ^ ℓ := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hq₀) ℓ

private theorem q_pow_ge_seven {q₀ m : ℕ} (hq₀ : 7 ≤ q₀) (hm : 1 ≤ m) :
    (7 : ℝ) ≤ (q₀ : ℝ) ^ m :=
  calc (7 : ℝ) = 7 ^ 1 := by norm_num
    _ ≤ 7 ^ m := pow_le_pow_right₀ (by norm_num) hm
    _ ≤ (q₀ : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hq₀) m

private theorem seven_mul_pow_le {q₀ m ℓ : ℕ} (hq₀ : 7 ≤ q₀) (h : m + 1 ≤ ℓ) :
    7 * (q₀ : ℝ) ^ m ≤ (q₀ : ℝ) ^ ℓ := by
  have hQ7 : (7 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀
  calc 7 * (q₀ : ℝ) ^ m ≤ (q₀ : ℝ) * (q₀ : ℝ) ^ m :=
        mul_le_mul_of_nonneg_right hQ7 (by positivity)
    _ = (q₀ : ℝ) ^ (m + 1) := (pow_succ' (q₀ : ℝ) m).symm
    _ ≤ (q₀ : ℝ) ^ ℓ := pow_le_pow_right₀ (by linarith only [hQ7]) h

private theorem one_sub_pow_le_inv {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (n : ℕ) :
    (1 - u) ^ n ≤ (1 + (n : ℝ) * u)⁻¹ := by
  rw [← one_div, le_div_iff₀ (by positivity)]
  have h1 : 1 + (n : ℝ) * u ≤ (1 + u) ^ n := one_add_mul_le_pow (by linarith only [hu0]) n
  have h2 : (1 - u) ^ n * (1 + u) ^ n ≤ 1 := by
    rw [← mul_pow]
    calc ((1 - u) * (1 + u)) ^ n ≤ 1 ^ n :=
          pow_le_pow_left₀ (by nlinarith only [hu0, hu1]) (by nlinarith only [hu0]) n
      _ = 1 := one_pow n
  have hnn : 0 ≤ (1 - u) ^ n := pow_nonneg (by linarith only [hu1]) n
  linarith only [h2, mul_le_mul_of_nonneg_left h1 hnn]

private theorem one_add_pow_le_of_mul_le_half {u : ℝ} (hu0 : 0 ≤ u) {n : ℕ}
    (hnu : (n : ℝ) * u ≤ 1 / 2) : (1 + u) ^ n ≤ 1 + 2 * (n : ℝ) * u := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  have hnu_nn : 0 ≤ (n : ℝ) * u := mul_nonneg (Nat.cast_nonneg n) hu0
  have hu1 : u ≤ 1 / 2 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
    nlinarith only [hn1, hu0, hnu]
  have hbern : 1 - (n : ℝ) * u ≤ (1 - u) ^ n := by
    have h := one_add_mul_le_pow (a := -u) (by linarith only [hu1]) n
    linarith only [h, show (1 + -u) ^ n = (1 - u) ^ n by ring]
  have hprod : (1 + u) ^ n * (1 - u) ^ n ≤ 1 := by
    rw [← mul_pow]
    calc ((1 + u) * (1 - u)) ^ n ≤ 1 ^ n :=
          pow_le_pow_left₀ (by nlinarith only [hu0, hu1]) (by nlinarith only [hu0]) n
      _ = 1 := one_pow n
  have hle :=
    le_trans (mul_le_mul_of_nonneg_left hbern (pow_nonneg (by linarith only [hu0]) n)) hprod
  nlinarith only [hle, hnu_nn, hnu]

private theorem two_mul_two_pow_lt_seven_pow {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) * 2 ^ n < 7 ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; norm_num
    · rw [pow_succ, pow_succ]
      nlinarith only [ih (by omega), pow_pos (by norm_num : (0 : ℝ) < 7) k]

private theorem weinberger_case_zero {q₀ ℓ : ℕ} (hq₀ : 7 ≤ q₀) (hℓ3 : 3 ≤ ℓ)
    {S_d a b : ℝ} (hSd_gt : (q₀ : ℝ) ^ ℓ < S_d) (ha_pos : 0 < a) (hb_neg : b < 0)
    (haℓ : a ^ ℓ = S_d + 2) (hbℓ : |b| ^ ℓ = S_d - 2)
    (hint : ∃ z : ℤ, (z : ℝ) = a + b) : False := by
  have hQ7 : (7 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀
  have hab_gt : |b| < a :=
    lt_of_pow_lt_pow_left₀ ℓ (le_of_lt ha_pos) (by linarith only [haℓ, hbℓ])
  have hb_gt2 : 2 < |b| := lt_of_pow_lt_pow_left₀ ℓ (abs_nonneg b) (by
    have h1 := two_mul_two_pow_lt_seven_pow (n := ℓ) (by omega)
    have h2 : (7 : ℝ) ^ ℓ ≤ (q₀ : ℝ) ^ ℓ := pow_le_pow_left₀ (by norm_num) hQ7 ℓ
    have h3 : (2 : ℝ) ≤ 2 ^ ℓ :=
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ ℓ := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith only [h1, h2, h3, hSd_gt, hbℓ])
  have hab_lt1 : a - |b| < 1 := by
    by_contra hge; push Not at hge
    have hb_pos : 0 < |b| := by linarith only [hb_gt2]
    have h1 : (|b| + 1) ^ ℓ ≤ a ^ ℓ :=
      pow_le_pow_left₀ (by linarith only [hb_pos]) (by linarith only [hge]) ℓ
    have hbern : |b| ^ ℓ + (ℓ : ℝ) * |b| ^ (ℓ - 1) ≤ (|b| + 1) ^ ℓ := by
      have hmul := mul_le_mul_of_nonneg_left
        (one_add_mul_le_pow (a := 1 / |b|)
          (le_trans (by norm_num : (-2 : ℝ) ≤ 0) (by positivity)) ℓ)
        (pow_nonneg (le_of_lt hb_pos) ℓ)
      have hlhs : |b| ^ ℓ * (1 + (ℓ : ℝ) * (1 / |b|)) = |b| ^ ℓ + (ℓ : ℝ) * |b| ^ (ℓ - 1) := by
        rw [mul_add, mul_one, show |b| ^ ℓ = |b| ^ (ℓ - 1) * |b| by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]]; field_simp
      have hrhs : |b| ^ ℓ * (1 + 1 / |b|) ^ ℓ = (|b| + 1) ^ ℓ := by
        rw [← mul_pow]; congr 1; field_simp
      linarith only [hmul, hlhs, hrhs]
    have hℓr : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ3
    have hb2 : (4 : ℝ) ≤ |b| ^ (ℓ - 1) :=
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (ℓ - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ |b| ^ (ℓ - 1) := pow_le_pow_left₀ (by norm_num) (le_of_lt hb_gt2) _
    nlinarith only [h1, hbern, hℓr, hb2, haℓ, hbℓ]
  have hsum : a + b = a - |b| := by rw [abs_of_neg hb_neg]; ring
  exact not_int_of_gt_lt_add_one (n := 0)
    (by simp only [Int.cast_zero]; linarith only [hsum, hab_gt])
    (by simp only [Int.cast_zero, zero_add]; linarith only [hsum, hab_lt1]) hint

private theorem diff_mul_eq_sq_lt_one {q₀ ℓ : ℕ} (hq₀ : 7 ≤ q₀) (hℓ3 : 3 ≤ ℓ) {x d c lo : ℝ}
    (hlo : 0 < lo) (hlox : lo < x) (hx2 : x < 2) (hc0 : 0 < c) (hc : c < 7 * lo)
    (hd : d < c / (q₀ : ℝ) ^ ℓ) : d * ((q₀ : ℝ) ^ 2 - x) / x < 1 := by
  have hQ7 : (7 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀
  have hQ2 : (49 : ℝ) ≤ (q₀ : ℝ) ^ 2 := by nlinarith only [hQ7]
  have hQℓ_pos : 0 < (q₀ : ℝ) ^ ℓ := by linarith only [pow_ge_343 hq₀ hℓ3]
  rw [div_lt_one (by linarith only [hlo, hlox])]
  have h1 := lt_trans (mul_lt_mul_of_pos_right hd (by linarith only [hQ2, hx2]))
    (mul_lt_mul_of_pos_left (by linarith only [hlo, hlox] : (q₀ : ℝ) ^ 2 - x < (q₀ : ℝ) ^ 2)
      (div_pos hc0 hQℓ_pos))
  have h2 : c / (q₀ : ℝ) ^ ℓ * (q₀ : ℝ) ^ 2 < lo := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hQℓ_pos]
    nlinarith only [seven_mul_pow_le hq₀ hℓ3, hQ2, hc, hlo]
  linarith only [h1, h2, hlox]

private theorem weinberger_case_one {q₀ ℓ : ℕ} (hq₀ : 7 ≤ q₀) (hℓ3 : 3 ≤ ℓ)
    {S_d a b : ℝ} (hSd_gt : (q₀ : ℝ) ^ ℓ < S_d) (hSd_lt : S_d < (q₀ : ℝ) ^ ℓ + 2 / (q₀ : ℝ) ^ ℓ)
    (hb_pos : 0 < b) (hab : a * b = (q₀ : ℝ) ^ 2)
    (hbℓ : b ^ ℓ = 2 * (S_d - 2) / (S_d + (q₀ : ℝ) ^ ℓ))
    (hint : ∃ z : ℤ, (z : ℝ) = a + b) : False := by
  have hQℓ_ge : (343 : ℝ) ≤ (q₀ : ℝ) ^ ℓ := pow_ge_343 hq₀ hℓ3
  have hQℓ_pos : 0 < (q₀ : ℝ) ^ ℓ := by linarith only [hQℓ_ge]
  have hden_pos : 0 < S_d + (q₀ : ℝ) ^ ℓ := by linarith only [hSd_gt, hQℓ_pos]
  have hb_lt1 : b < 1 := lt_of_pow_lt_pow_left₀ ℓ (by norm_num) (by
    rw [one_pow, hbℓ, div_lt_one hden_pos]
    have : 2 / (q₀ : ℝ) ^ ℓ < 4 := by rw [div_lt_iff₀ hQℓ_pos]; linarith only [hQℓ_ge]
    linarith only [hSd_lt, this])
  have h1sub_b : 1 - b < 2 / (q₀ : ℝ) ^ ℓ := by
    have h1sub_bℓ : 1 - b ^ ℓ < 2 / (q₀ : ℝ) ^ ℓ := by
      have heq : 1 - b ^ ℓ = (4 - (S_d - (q₀ : ℝ) ^ ℓ)) / (S_d + (q₀ : ℝ) ^ ℓ) := by
        rw [hbℓ]; have hne := ne_of_gt hden_pos; field_simp; ring
      rw [heq, div_lt_div_iff₀ hden_pos hQℓ_pos]; nlinarith only [hSd_gt, hQℓ_pos]
    have hb_le : b ^ ℓ ≤ b := by
      simpa using pow_le_pow_of_le_one (le_of_lt hb_pos) (le_of_lt hb_lt1) (by omega : 1 ≤ ℓ)
    linarith only [h1sub_bℓ, hb_le]
  have hb_gt_half : 1 / 2 < b := by
    have : 2 / (q₀ : ℝ) ^ ℓ < 1 / 2 := by
      rw [div_lt_div_iff₀ hQℓ_pos (by norm_num)]; linarith only [hQℓ_ge]
    linarith only [h1sub_b, this]
  have hdiff_eq : (a + b) - ((q₀ : ℝ) ^ 2 + 1) = (1 - b) * ((q₀ : ℝ) ^ 2 - b) / b := by
    have ha_eq : a = (q₀ : ℝ) ^ 2 / b := eq_div_of_mul_eq (ne_of_gt hb_pos) hab
    rw [ha_eq]; field_simp; ring
  have hQ2_ge49 : (49 : ℝ) ≤ (q₀ : ℝ) ^ 2 := by
    have : (7 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀
    nlinarith only [this]
  have hdiff_pos : 0 < (a + b) - ((q₀ : ℝ) ^ 2 + 1) := by
    rw [hdiff_eq]; exact div_pos (mul_pos (by linarith only [hb_lt1]) (by linarith)) hb_pos
  have hdiff_lt1 : (a + b) - ((q₀ : ℝ) ^ 2 + 1) < 1 := hdiff_eq ▸
    diff_mul_eq_sq_lt_one hq₀ hℓ3 (by norm_num) hb_gt_half (by linarith only [hb_lt1])
      (by norm_num) (by norm_num) h1sub_b
  exact not_int_of_gt_lt_add_one (n := (q₀ : ℤ) ^ 2 + 1)
    (by push_cast; linarith only [hdiff_pos]) (by push_cast; linarith only [hdiff_lt1]) hint

private theorem weinberger_case_neg_one {q₀ ℓ : ℕ} (hq₀ : 7 ≤ q₀) (hℓ3 : 3 ≤ ℓ)
    {S_d a b : ℝ} (hSd_gt : (q₀ : ℝ) ^ ℓ < S_d) (hSd_lt : S_d < (q₀ : ℝ) ^ ℓ + 2 / (q₀ : ℝ) ^ ℓ)
    (ha_pos : 0 < a) (hab : a * b = (q₀ : ℝ) ^ 2)
    (haℓ : a ^ ℓ = 2 * (S_d + 2) / (S_d + (q₀ : ℝ) ^ ℓ))
    (hint : ∃ z : ℤ, (z : ℝ) = a + b) : False := by
  have hQℓ_ge : (343 : ℝ) ≤ (q₀ : ℝ) ^ ℓ := pow_ge_343 hq₀ hℓ3
  have hQℓ_pos : 0 < (q₀ : ℝ) ^ ℓ := by linarith only [hQℓ_ge]
  have hden_pos : 0 < S_d + (q₀ : ℝ) ^ ℓ := by linarith only [hSd_gt, hQℓ_pos]
  have ha_gt1 : 1 < a := lt_of_pow_lt_pow_left₀ ℓ (le_of_lt ha_pos)
    (by rw [one_pow, haℓ, one_lt_div hden_pos]; linarith only [hSd_gt])
  have ha_sub1 : a - 1 < 3 / (q₀ : ℝ) ^ ℓ := by
    have haℓ_sub1 : a ^ ℓ - 1 < 3 / (q₀ : ℝ) ^ ℓ := by
      have heq : a ^ ℓ - 1 = (S_d - (q₀ : ℝ) ^ ℓ + 4) / (S_d + (q₀ : ℝ) ^ ℓ) := by
        rw [haℓ]; have hne := ne_of_gt hden_pos; field_simp; ring
      have h2div : 2 / (q₀ : ℝ) ^ ℓ < 2 := by rw [div_lt_iff₀ hQℓ_pos]; linarith only [hQℓ_ge]
      rw [heq, div_lt_div_iff₀ hden_pos hQℓ_pos]; nlinarith only [hSd_gt, hSd_lt, h2div, hQℓ_pos]
    have ha_le : a ≤ a ^ ℓ := by
      simpa using pow_le_pow_right₀ (le_of_lt ha_gt1) (by omega : 1 ≤ ℓ)
    linarith only [haℓ_sub1, ha_le]
  have ha_lt2 : a < 2 := by
    have : 3 / (q₀ : ℝ) ^ ℓ < 1 := by rw [div_lt_one hQℓ_pos]; linarith only [hQℓ_ge]
    linarith only [ha_sub1, this]
  have hdiff_eq : ((q₀ : ℝ) ^ 2 + 1) - (a + b) = (a - 1) * ((q₀ : ℝ) ^ 2 - a) / a := by
    have hb_eq : b = (q₀ : ℝ) ^ 2 / a := eq_div_of_mul_eq (ne_of_gt ha_pos) (mul_comm a b ▸ hab)
    rw [hb_eq]; field_simp; ring
  have hQ2_ge49 : (49 : ℝ) ≤ (q₀ : ℝ) ^ 2 := by
    have : (7 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀
    nlinarith only [this]
  have hdiff_pos : 0 < ((q₀ : ℝ) ^ 2 + 1) - (a + b) := by
    rw [hdiff_eq]; exact div_pos (mul_pos (by linarith only [ha_gt1]) (by linarith)) ha_pos
  have hdiff_lt1 : ((q₀ : ℝ) ^ 2 + 1) - (a + b) < 1 := hdiff_eq ▸
    diff_mul_eq_sq_lt_one hq₀ hℓ3 (by norm_num) ha_gt1 ha_lt2 (by norm_num) (by norm_num) ha_sub1
  exact not_int_of_gt_lt_add_one (n := (q₀ : ℤ) ^ 2)
    (by push_cast; linarith only [hdiff_lt1]) (by push_cast; linarith only [hdiff_pos]) hint

private theorem weinberger_E_pow_bound {q₀ ℓ k : ℕ} (hq₀ : 7 ≤ q₀) (hk2 : 2 ≤ k)
    (h2k : 2 * k + 1 ≤ ℓ) {E : ℝ} (hE_pos : 0 < E)
    (hE_lt : E < (q₀ : ℝ) ^ ℓ + 1 / (q₀ : ℝ) ^ ℓ) :
    E ^ k < (q₀ : ℝ) ^ (ℓ * k) * (1 + 1 / (q₀ : ℝ) ^ ℓ) := by
  have hQ7 : (7 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀
  have hQℓ_pos : 0 < (q₀ : ℝ) ^ ℓ := pow_pos (by linarith only [hQ7]) ℓ
  have hQ2ℓ_eq : (q₀ : ℝ) ^ (2 * ℓ) = (q₀ : ℝ) ^ ℓ * (q₀ : ℝ) ^ ℓ := by rw [two_mul, pow_add]
  have hQ2ℓ_pos : 0 < (q₀ : ℝ) ^ (2 * ℓ) := by positivity
  let u : ℝ := 1 / (q₀ : ℝ) ^ (2 * ℓ)
  have hE_k_lt : E ^ k < (q₀ : ℝ) ^ (ℓ * k) * (1 + u) ^ k := by
    have hE_fac : E < (q₀ : ℝ) ^ ℓ * (1 + u) := by
      have h1 : (q₀ : ℝ) ^ ℓ * (1 + u) = (q₀ : ℝ) ^ ℓ + 1 / (q₀ : ℝ) ^ ℓ := by
        dsimp only [u]; rw [mul_add, mul_one, mul_one_div, hQ2ℓ_eq]; field_simp
      linarith only [hE_lt, h1]
    calc E ^ k < ((q₀ : ℝ) ^ ℓ * (1 + u)) ^ k :=
          pow_lt_pow_left₀ hE_fac (le_of_lt hE_pos) (by omega)
      _ = (q₀ : ℝ) ^ (ℓ * k) * (1 + u) ^ k := by rw [mul_pow, ← pow_mul]
  have h2k_lt_Qℓ : (2 * k : ℝ) < (q₀ : ℝ) ^ ℓ := by
    have h1 : (ℓ : ℝ) < 7 ^ ℓ := by
      exact_mod_cast lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by decide) ℓ)
    have h2 : (7 : ℝ) ^ ℓ ≤ (q₀ : ℝ) ^ ℓ := pow_le_pow_left₀ (by norm_num) hQ7 ℓ
    have h3 : (2 * k : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 2 * k < ℓ)
    linarith only [h1, h2, h3]
  have hku_half : (k : ℝ) * u ≤ 1 / 2 := by
    dsimp only [u]; rw [mul_one_div, div_le_div_iff₀ hQ2ℓ_pos (by norm_num)]
    have hQℓ_ge1 : (1 : ℝ) ≤ (q₀ : ℝ) ^ ℓ := one_le_pow₀ (by linarith only [hQ7])
    nlinarith only [h2k_lt_Qℓ, hQ2ℓ_eq, hQℓ_ge1]
  have h2ku : 2 * (k : ℝ) * u < 1 / (q₀ : ℝ) ^ ℓ := by
    dsimp only [u]; rw [mul_one_div, div_lt_div_iff₀ hQ2ℓ_pos hQℓ_pos]
    nlinarith only [h2k_lt_Qℓ, hQ2ℓ_eq, hQℓ_pos]
  nlinarith only [hE_k_lt, one_add_pow_le_of_mul_le_half (by positivity) hku_half, h2ku,
    pow_pos (by linarith only [hQ7] : 0 < (q₀ : ℝ)) (ℓ * k)]

private theorem weinberger_case_ge_two {q₀ ℓ k : ℕ} (hq₀ : 7 ≤ q₀) (hk2 : 2 ≤ k)
    (h2k : 2 * k + 1 ≤ ℓ) {S_d E a b : ℝ}
    (hSd_gt : (q₀ : ℝ) ^ ℓ < S_d) (hSd_lt : S_d < (q₀ : ℝ) ^ ℓ + 2 / (q₀ : ℝ) ^ ℓ)
    (hE_gt : (q₀ : ℝ) ^ ℓ < E) (hE_lt : E < (q₀ : ℝ) ^ ℓ + 1 / (q₀ : ℝ) ^ ℓ)
    (ha_pos : 0 < a) (hab_abs : a * |b| = (q₀ : ℝ) ^ 2) (ha_pow : a ^ ℓ = E ^ k * (S_d + 2))
    (hb_even : Even k → b < 0) (hb_odd : Odd k → 0 < b)
    (hint : ∃ z : ℤ, (z : ℝ) = a + b) : False := by
  have hQ_pos : 0 < (q₀ : ℝ) := by positivity
  have hQℓ_ge : (343 : ℝ) ≤ (q₀ : ℝ) ^ ℓ := pow_ge_343 hq₀ (by omega)
  have hQℓ_pos : 0 < (q₀ : ℝ) ^ ℓ := by linarith only [hQℓ_ge]
  have hE_pos : 0 < E := by linarith only [hE_gt, hQℓ_pos]
  have hQkm1_ge7 : (7 : ℝ) ≤ (q₀ : ℝ) ^ (k - 1) := q_pow_ge_seven hq₀ (by omega)
  have hQkm1_pos : 0 < (q₀ : ℝ) ^ (k - 1) := by linarith only [hQkm1_ge7]
  have hQℓk1_pos : 0 < (q₀ : ℝ) ^ (ℓ * (k + 1)) := pow_pos hQ_pos _
  have ha_gt : (q₀ : ℝ) ^ (k + 1) < a := lt_of_pow_lt_pow_left₀ ℓ (le_of_lt ha_pos) (by
    rw [ha_pow, ← pow_mul]
    have h3 := mul_lt_mul'' (pow_lt_pow_left₀ hE_gt (le_of_lt hQℓ_pos) (by omega : k ≠ 0))
      (by linarith only [hSd_gt] : (q₀ : ℝ) ^ ℓ < S_d + 2)
      (pow_nonneg (le_of_lt hQℓ_pos) k) (le_of_lt hQℓ_pos)
    have hexp : ((q₀ : ℝ) ^ ℓ) ^ k * (q₀ : ℝ) ^ ℓ = (q₀ : ℝ) ^ ((k + 1) * ℓ) := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    linarith only [h3, hexp])
  have ha_lt : a < (q₀ : ℝ) ^ (k + 1) + 1 / (2 * (q₀ : ℝ) ^ (k - 1)) :=
    lt_of_pow_lt_pow_left₀ ℓ (by positivity) (by
      have haℓ_lt : a ^ ℓ < (q₀ : ℝ) ^ (ℓ * (k + 1)) * (1 + 5 / (q₀ : ℝ) ^ ℓ) := by
        rw [ha_pow]
        have hSd2 : S_d + 2 < (q₀ : ℝ) ^ ℓ * (1 + 3 / (q₀ : ℝ) ^ ℓ) := by
          have h1 : (q₀ : ℝ) ^ ℓ * (1 + 3 / (q₀ : ℝ) ^ ℓ) = (q₀ : ℝ) ^ ℓ + 3 := by
            rw [mul_add, mul_one, mul_div_cancel₀ _ (ne_of_gt hQℓ_pos)]
          have h2 : 2 / (q₀ : ℝ) ^ ℓ < 1 := by rw [div_lt_one hQℓ_pos]; linarith only [hQℓ_ge]
          linarith only [hSd_lt, h1, h2]
        have h1 := mul_lt_mul'' (weinberger_E_pow_bound hq₀ hk2 h2k hE_pos hE_lt) hSd2
          (pow_nonneg (le_of_lt hE_pos) k) (by linarith only [hSd_gt, hQℓ_pos])
        have h3lt : 3 / ((q₀ : ℝ) ^ ℓ * (q₀ : ℝ) ^ ℓ) < 1 / (q₀ : ℝ) ^ ℓ := by
          rw [div_lt_div_iff₀ (mul_pos hQℓ_pos hQℓ_pos) hQℓ_pos]; nlinarith only [hQℓ_ge]
        have hprod : ((q₀ : ℝ) ^ (ℓ * k) * (1 + 1 / (q₀ : ℝ) ^ ℓ)) *
            ((q₀ : ℝ) ^ ℓ * (1 + 3 / (q₀ : ℝ) ^ ℓ)) = (q₀ : ℝ) ^ (ℓ * (k + 1)) *
              (1 + 4 / (q₀ : ℝ) ^ ℓ + 3 / ((q₀ : ℝ) ^ ℓ * (q₀ : ℝ) ^ ℓ)) := by
          rw [show (q₀ : ℝ) ^ (ℓ * (k + 1)) = (q₀ : ℝ) ^ (ℓ * k) * (q₀ : ℝ) ^ ℓ by
            rw [← pow_add, mul_add, mul_one]]; field_simp; ring
        have h45 : 4 / (q₀ : ℝ) ^ ℓ + 1 / (q₀ : ℝ) ^ ℓ = 5 / (q₀ : ℝ) ^ ℓ := by ring
        nlinarith only [h1, hprod, h3lt, h45, hQℓk1_pos]
      have hrhs_ge : (q₀ : ℝ) ^ (ℓ * (k + 1)) * (1 + (ℓ : ℝ) / (2 * (q₀ : ℝ) ^ (2 * k))) ≤
          ((q₀ : ℝ) ^ (k + 1) + 1 / (2 * (q₀ : ℝ) ^ (k - 1))) ^ ℓ := by
        have hfac : (q₀ : ℝ) ^ (k + 1) + 1 / (2 * (q₀ : ℝ) ^ (k - 1)) =
            (q₀ : ℝ) ^ (k + 1) * (1 + 1 / (2 * (q₀ : ℝ) ^ (2 * k))) := by
          have hexp : (q₀ : ℝ) ^ (k + 1) * (q₀ : ℝ) ^ (k - 1) = (q₀ : ℝ) ^ (2 * k) := by
            rw [← pow_add]; congr 1; omega
          rw [mul_add, mul_one]; congr 1
          have hne1 := ne_of_gt hQkm1_pos; have hne2 : (q₀ : ℝ) ^ (2 * k) ≠ 0 := by positivity
          field_simp; linarith only [hexp]
        rw [hfac, mul_pow, ← pow_mul, mul_comm (k + 1) ℓ]
        have hbern := one_add_mul_le_pow (a := 1 / (2 * (q₀ : ℝ) ^ (2 * k)))
          (le_trans (by norm_num : (-2 : ℝ) ≤ 0) (by positivity)) ℓ
        rw [show (ℓ : ℝ) * (1 / (2 * (q₀ : ℝ) ^ (2 * k))) =
          (ℓ : ℝ) / (2 * (q₀ : ℝ) ^ (2 * k)) by ring] at hbern
        exact mul_le_mul_of_nonneg_left hbern (le_of_lt hQℓk1_pos)
      have hcmp : 5 / (q₀ : ℝ) ^ ℓ < (ℓ : ℝ) / (2 * (q₀ : ℝ) ^ (2 * k)) := by
        rw [div_lt_div_iff₀ hQℓ_pos (by positivity)]
        have hℓ5r : (5 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 5 ≤ ℓ)
        nlinarith only [seven_mul_pow_le hq₀ h2k, hℓ5r, pow_pos hQ_pos (2 * k)]
      nlinarith only [haℓ_lt, hrhs_ge, hcmp, hQℓk1_pos])
  have hexp_k : (q₀ : ℝ) ^ 2 * (q₀ : ℝ) ^ (k - 1) = (q₀ : ℝ) ^ (k + 1) := by
    rw [← pow_add]; congr 1; omega
  have hb_eq : |b| = (q₀ : ℝ) ^ 2 / a :=
    eq_div_of_mul_eq (ne_of_gt ha_pos) (mul_comm a |b| ▸ hab_abs)
  have hb_lt : |b| < 1 / (q₀ : ℝ) ^ (k - 1) := by
    rw [hb_eq, div_lt_div_iff₀ ha_pos hQkm1_pos, one_mul]; linarith only [ha_gt, hexp_k]
  have hb_gt : 1 / (2 * (q₀ : ℝ) ^ (k - 1)) < |b| := by
    have hsmall : 1 / (2 * (q₀ : ℝ) ^ (k - 1)) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith only [hQkm1_ge7])
    rw [hb_eq, div_lt_div_iff₀ (by positivity) ha_pos, one_mul]
    linarith only [ha_lt, hsmall, q_pow_ge_seven hq₀ (by omega : 1 ≤ k + 1), hexp_k]
  rcases Nat.even_or_odd k with hk_even | hk_odd
  · have hsum : a + b = a - |b| := by rw [abs_of_neg (hb_even hk_even)]; ring
    have hsmall : 1 / (q₀ : ℝ) ^ (k - 1) < 1 := (div_lt_one hQkm1_pos).mpr (by linarith)
    exact not_int_of_gt_lt_add_one (n := (q₀ : ℤ) ^ (k + 1) - 1)
      (by push_cast; linarith only [hsum, ha_gt, hb_lt, hsmall])
      (by push_cast; linarith only [hsum, ha_lt, hb_gt]) hint
  · have hsum : a + b = a + |b| := by rw [abs_of_pos (hb_odd hk_odd)]
    have hsmall : 1 / (2 * (q₀ : ℝ) ^ (k - 1)) + 1 / (q₀ : ℝ) ^ (k - 1) < 1 := by
      rw [show 1 / (2 * (q₀ : ℝ) ^ (k - 1)) + 1 / (q₀ : ℝ) ^ (k - 1) =
        3 / (2 * (q₀ : ℝ) ^ (k - 1)) by field_simp; ring, div_lt_one (by positivity)]
      linarith only [hQkm1_ge7]
    exact not_int_of_gt_lt_add_one (n := (q₀ : ℤ) ^ (k + 1))
      (by push_cast; linarith only [hsum, ha_gt, abs_nonneg b])
      (by push_cast; linarith only [hsum, ha_lt, hb_lt, hsmall]) hint

private theorem weinberger_case_le_neg_two {q₀ ℓ k : ℕ} (hq₀ : 7 ≤ q₀) (hk2 : 2 ≤ k)
    (h2k : 2 * k + 1 ≤ ℓ) {S_d E a b : ℝ}
    (hSd_gt : (q₀ : ℝ) ^ ℓ < S_d) (hSd_lt : S_d < (q₀ : ℝ) ^ ℓ + 2 / (q₀ : ℝ) ^ ℓ)
    (hE_gt : (q₀ : ℝ) ^ ℓ < E) (hE_lt : E < (q₀ : ℝ) ^ ℓ + 1 / (q₀ : ℝ) ^ ℓ)
    (hab_abs : a * |b| = (q₀ : ℝ) ^ 2) (hbℓ : |b| ^ ℓ = E ^ k * (S_d - 2))
    (hb_even : Even k → b < 0) (hb_odd : Odd k → 0 < b)
    (hint : ∃ z : ℤ, (z : ℝ) = a + b) : False := by
  have hQ_pos : 0 < (q₀ : ℝ) := by positivity
  have hQℓ_ge : (343 : ℝ) ≤ (q₀ : ℝ) ^ ℓ := pow_ge_343 hq₀ (by omega)
  have hQℓ_pos : 0 < (q₀ : ℝ) ^ ℓ := by linarith only [hQℓ_ge]
  have hE_pos : 0 < E := by linarith only [hE_gt, hQℓ_pos]
  have hQkm1_ge7 : (7 : ℝ) ≤ (q₀ : ℝ) ^ (k - 1) := q_pow_ge_seven hq₀ (by omega)
  have hQkm1_pos : 0 < (q₀ : ℝ) ^ (k - 1) := by linarith only [hQkm1_ge7]
  have hQℓk1_pos : 0 < (q₀ : ℝ) ^ (ℓ * (k + 1)) := pow_pos hQ_pos _
  have hinv_lt : ∀ c : ℝ, c < 7 → c / (q₀ : ℝ) ^ (k - 1) < 1 := fun c hc ↦
    (div_lt_one hQkm1_pos).mpr (by linarith only [hc, hQkm1_ge7])
  have hb_lt : |b| < (q₀ : ℝ) ^ (k + 1) := lt_of_pow_lt_pow_left₀ ℓ (by positivity) (by
    rw [hbℓ, ← pow_mul, mul_comm (k + 1) ℓ]
    have hSd_sub : S_d - 2 < (q₀ : ℝ) ^ ℓ - 3 / 2 := by
      have : 2 / (q₀ : ℝ) ^ ℓ < 1 / 2 := by
        rw [div_lt_div_iff₀ hQℓ_pos (by norm_num)]; linarith only [hQℓ_ge]
      linarith only [hSd_lt, this]
    have h1 := mul_lt_mul'' (weinberger_E_pow_bound hq₀ hk2 h2k hE_pos hE_lt) hSd_sub
      (pow_nonneg (le_of_lt hE_pos) k) (by linarith only [hSd_gt, hQℓ_ge])
    have hprod : ((q₀ : ℝ) ^ (ℓ * k) * (1 + 1 / (q₀ : ℝ) ^ ℓ)) * ((q₀ : ℝ) ^ ℓ - 3 / 2) =
        (q₀ : ℝ) ^ (ℓ * k) * ((q₀ : ℝ) ^ ℓ - 1 / 2 - 3 / (2 * (q₀ : ℝ) ^ ℓ)) := by
      have hne := ne_of_gt hQℓ_pos; field_simp; ring
    have hexp : (q₀ : ℝ) ^ (ℓ * k) * (q₀ : ℝ) ^ ℓ = (q₀ : ℝ) ^ (ℓ * (k + 1)) := by
      rw [← pow_add, mul_add, mul_one]
    nlinarith only [h1, hprod, hexp, pow_pos hQ_pos (ℓ * k),
      show (0 : ℝ) < 3 / (2 * (q₀ : ℝ) ^ ℓ) by positivity])
  have hb_gt : (q₀ : ℝ) ^ (k + 1) - 1 / (q₀ : ℝ) ^ (k - 1) < |b| :=
    lt_of_pow_lt_pow_left₀ ℓ (abs_nonneg b) (by
      have hlhs_le : ((q₀ : ℝ) ^ (k + 1) - 1 / (q₀ : ℝ) ^ (k - 1)) ^ ℓ ≤
          (q₀ : ℝ) ^ (ℓ * (k + 1)) * (1 + (ℓ : ℝ) / (q₀ : ℝ) ^ (2 * k))⁻¹ := by
        have hfac : (q₀ : ℝ) ^ (k + 1) - 1 / (q₀ : ℝ) ^ (k - 1) =
            (q₀ : ℝ) ^ (k + 1) * (1 - 1 / (q₀ : ℝ) ^ (2 * k)) := by
          have hexp : (q₀ : ℝ) ^ (k + 1) * (q₀ : ℝ) ^ (k - 1) = (q₀ : ℝ) ^ (2 * k) := by
            rw [← pow_add]; congr 1; omega
          rw [mul_sub, mul_one]; congr 1
          have hne1 := ne_of_gt hQkm1_pos; have hne2 : (q₀ : ℝ) ^ (2 * k) ≠ 0 := by positivity
          field_simp; linarith only [hexp]
        rw [hfac, mul_pow, ← pow_mul, mul_comm (k + 1) ℓ]
        have hu1 : 1 / (q₀ : ℝ) ^ (2 * k) < 1 := (div_lt_one (by positivity)).mpr
          (by linarith only [q_pow_ge_seven hq₀ (by omega : 1 ≤ 2 * k)])
        have hinv := one_sub_pow_le_inv (u := 1 / (q₀ : ℝ) ^ (2 * k)) (by positivity) hu1 ℓ
        rw [show (ℓ : ℝ) * (1 / (q₀ : ℝ) ^ (2 * k)) =
          (ℓ : ℝ) / (q₀ : ℝ) ^ (2 * k) by ring] at hinv
        exact mul_le_mul_of_nonneg_left hinv (le_of_lt hQℓk1_pos)
      have hrhs_gt : (q₀ : ℝ) ^ (ℓ * (k + 1)) * (1 - 2 / (q₀ : ℝ) ^ ℓ) < |b| ^ ℓ := by
        rw [hbℓ]
        have h3 := mul_lt_mul'' (pow_lt_pow_left₀ hE_gt (le_of_lt hQℓ_pos) (by omega : k ≠ 0))
          (by linarith only [hSd_gt] : (q₀ : ℝ) ^ ℓ - 2 < S_d - 2)
          (pow_nonneg (le_of_lt hQℓ_pos) k) (by linarith only [hQℓ_ge])
        have heq : ((q₀ : ℝ) ^ ℓ) ^ k * ((q₀ : ℝ) ^ ℓ - 2) =
            (q₀ : ℝ) ^ (ℓ * (k + 1)) * (1 - 2 / (q₀ : ℝ) ^ ℓ) := by
          rw [← pow_mul, show (q₀ : ℝ) ^ (ℓ * (k + 1)) = (q₀ : ℝ) ^ (ℓ * k) * (q₀ : ℝ) ^ ℓ by
            rw [← pow_add, mul_add, mul_one]]
          have hne := ne_of_gt hQℓ_pos; field_simp
        linarith only [h3, heq]
      have hcmp : (1 + (ℓ : ℝ) / (q₀ : ℝ) ^ (2 * k))⁻¹ < 1 - 2 / (q₀ : ℝ) ^ ℓ := by
        have hQ2k_pos : 0 < (q₀ : ℝ) ^ (2 * k) := pow_pos hQ_pos _
        rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
        have hℓ5r : (5 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 5 ≤ ℓ)
        have hexpand : (1 - 2 / (q₀ : ℝ) ^ ℓ) * (1 + (ℓ : ℝ) / (q₀ : ℝ) ^ (2 * k)) - 1 =
            ((ℓ : ℝ) * (q₀ : ℝ) ^ ℓ - 2 * (q₀ : ℝ) ^ (2 * k) - 2 * (ℓ : ℝ)) /
              ((q₀ : ℝ) ^ ℓ * (q₀ : ℝ) ^ (2 * k)) := by
          have hne1 := ne_of_gt hQℓ_pos; have hne2 := ne_of_gt hQ2k_pos; field_simp; ring
        have hnum_pos : 0 < (ℓ : ℝ) * (q₀ : ℝ) ^ ℓ - 2 * (q₀ : ℝ) ^ (2 * k) - 2 * (ℓ : ℝ) := by
          nlinarith only [hℓ5r, hQℓ_ge, seven_mul_pow_le hq₀ h2k, hQ2k_pos]
        linarith only [hexpand, div_pos hnum_pos (mul_pos hQℓ_pos hQ2k_pos)]
      nlinarith only [hlhs_le, hrhs_gt, hcmp, hQℓk1_pos])
  have hexp_k : (q₀ : ℝ) ^ 2 * (q₀ : ℝ) ^ (k - 1) = (q₀ : ℝ) ^ (k + 1) := by
    rw [← pow_add]; congr 1; omega
  have hb_half : (q₀ : ℝ) ^ (k + 1) / 2 < |b| := by
    linarith only [hb_gt, hinv_lt 1 (by norm_num), q_pow_ge_seven hq₀ (by omega : 1 ≤ k + 1)]
  have hb_pos_abs : 0 < |b| := lt_trans (by positivity) hb_half
  have ha_eq : a = (q₀ : ℝ) ^ 2 / |b| := eq_div_of_mul_eq (ne_of_gt hb_pos_abs) hab_abs
  have ha_gt : 1 / (q₀ : ℝ) ^ (k - 1) < a := by
    rw [ha_eq, div_lt_div_iff₀ hQkm1_pos hb_pos_abs, one_mul]; linarith only [hb_lt, hexp_k]
  have ha_lt : a < 2 / (q₀ : ℝ) ^ (k - 1) := by
    rw [ha_eq, div_lt_div_iff₀ hb_pos_abs hQkm1_pos]; linarith only [hb_half, hexp_k]
  rcases Nat.even_or_odd k with hk_even | hk_odd
  · have hsum : -(a + b) = |b| - a := by rw [abs_of_neg (hb_even hk_even)]; ring
    have h3eq : 1 / (q₀ : ℝ) ^ (k - 1) + 2 / (q₀ : ℝ) ^ (k - 1) = 3 / (q₀ : ℝ) ^ (k - 1) := by
      ring
    exact not_int_of_gt_lt_add_one (n := -((q₀ : ℤ) ^ (k + 1)))
      (by push_cast; linarith only [hsum, hb_lt, ha_gt,
        show (0 : ℝ) < 1 / (q₀ : ℝ) ^ (k - 1) by positivity])
      (by push_cast; linarith only [hsum, hb_gt, ha_lt, h3eq, hinv_lt 3 (by norm_num)]) hint
  · have hsum : a + b = a + |b| := by rw [abs_of_pos (hb_odd hk_odd)]
    exact not_int_of_gt_lt_add_one (n := (q₀ : ℤ) ^ (k + 1))
      (by push_cast; linarith only [hsum, ha_gt, hb_gt])
      (by push_cast; linarith only [hsum, ha_lt, hb_lt, hinv_lt 2 (by norm_num)]) hint

private theorem weinberger_archimedean_contradiction
    {q₀ ℓ : ℕ} (hq₀ : 7 ≤ q₀) (hℓ3 : 3 ≤ ℓ) (hℓ_odd : Odd ℓ)
    {s : ℤ} (hs : 2 * |s| < (ℓ : ℤ))
    {S_d E a b : ℝ} (hSd_pos : 0 < S_d) (hSd_sq : S_d ^ 2 = (q₀ : ℝ) ^ (2 * ℓ) + 4)
    (hE : E = ((q₀ : ℝ) ^ ℓ + S_d) / 2)
    (ha_pow : a ^ ℓ = E ^ s * (S_d + 2))
    (hb_pow : b ^ ℓ = (-E⁻¹) ^ s * (2 - S_d))
    (hint : ∃ z : ℤ, (z : ℝ) = a + b) : False := by
  have hQℓ_ge : (343 : ℝ) ≤ (q₀ : ℝ) ^ ℓ := pow_ge_343 hq₀ hℓ3
  have hQℓ_pos : 0 < (q₀ : ℝ) ^ ℓ := by linarith only [hQℓ_ge]
  have hSd_gt : (q₀ : ℝ) ^ ℓ < S_d := by
    have hsq : ((q₀ : ℝ) ^ ℓ) ^ 2 < S_d ^ 2 := by rw [hSd_sq, ← pow_mul, mul_comm ℓ 2]; linarith
    nlinarith only [hsq, hSd_pos, hQℓ_pos]
  have hSd_lt : S_d < (q₀ : ℝ) ^ ℓ + 2 / (q₀ : ℝ) ^ ℓ := by
    have hdiff : (S_d - (q₀ : ℝ) ^ ℓ) * (S_d + (q₀ : ℝ) ^ ℓ) = 4 := by
      have : S_d ^ 2 - ((q₀ : ℝ) ^ ℓ) ^ 2 = 4 := by rw [hSd_sq, ← pow_mul, mul_comm ℓ 2]; ring
      linarith only [this]
    have h2 : S_d - (q₀ : ℝ) ^ ℓ < 2 / (q₀ : ℝ) ^ ℓ := by
      rw [lt_div_iff₀ hQℓ_pos]; nlinarith only [hdiff, hSd_gt]
    linarith only [h2]
  have hE_gt : (q₀ : ℝ) ^ ℓ < E := by linarith only [hE, hSd_gt]
  have hE_pos : 0 < E := by linarith only [hE_gt, hQℓ_pos]
  have hE_lt : E < (q₀ : ℝ) ^ ℓ + 1 / (q₀ : ℝ) ^ ℓ := by
    linarith only [hE, hSd_lt, show 2 / (q₀ : ℝ) ^ ℓ = 2 * (1 / (q₀ : ℝ) ^ ℓ) by ring]
  have hE_ne0 : E ≠ 0 := ne_of_gt hE_pos
  have hpos_of_pow : ∀ {x : ℝ}, 0 < x ^ ℓ → 0 < x := fun hx ↦ by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hneg
    · rw [zero_pow (by omega)] at hx; linarith only [hx]
    · linarith only [hℓ_odd.pow_neg hneg, hx]
  have ha_pos : 0 < a :=
    hpos_of_pow (by rw [ha_pow]; exact mul_pos (zpow_pos hE_pos s) (by linarith only [hSd_pos]))
  have hb_abs_pow : |b| ^ ℓ = E ^ (-s) * (S_d - 2) := by
    rw [← abs_pow, hb_pow, abs_mul, abs_zpow, abs_neg, abs_inv, abs_of_pos hE_pos,
      inv_zpow', abs_of_neg (by linarith only [hSd_gt, hQℓ_ge] : 2 - S_d < 0)]
    ring
  have hab_abs : a * |b| = (q₀ : ℝ) ^ 2 := by
    have hpow : (a * |b|) ^ ℓ = ((q₀ : ℝ) ^ 2) ^ ℓ := by
      rw [mul_pow, ha_pow, hb_abs_pow]
      have hE_c : E ^ s * E ^ (-s) = 1 := by rw [← zpow_add₀ hE_ne0, add_neg_cancel, zpow_zero]
      have hS_p : (S_d + 2) * (S_d - 2) = (q₀ : ℝ) ^ (2 * ℓ) := by nlinarith only [hSd_sq]
      calc E ^ s * (S_d + 2) * (E ^ (-s) * (S_d - 2))
          = (E ^ s * E ^ (-s)) * ((S_d + 2) * (S_d - 2)) := by ring
        _ = ((q₀ : ℝ) ^ 2) ^ ℓ := by rw [hE_c, hS_p, one_mul, pow_mul]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt (pow_lt_pow_left₀ hlt (by positivity) (by omega)) hpow
    · exact ne_of_gt (pow_lt_pow_left₀ hgt (sq_nonneg _) (by omega)) hpow
  have hb_sign_pos : Odd s → 0 < b := fun ⟨t, ht⟩ ↦ hpos_of_pow (by
    rw [hb_pow, ht, zpow_add₀ (neg_ne_zero.mpr (inv_ne_zero hE_ne0)), zpow_one, zpow_mul,
      zpow_two, neg_mul_neg, ← zpow_two, ← zpow_mul]
    have hpos := mul_pos (zpow_pos (inv_pos.mpr hE_pos) (2 * t)) (inv_pos.mpr hE_pos)
    nlinarith only [hpos, hSd_gt, hQℓ_ge])
  have hb_sign_neg : Even s → b < 0 := fun ⟨t, ht⟩ ↦ by
    have hbp : b ^ ℓ < 0 := by
      rw [hb_pow, ht, show t + t = 2 * t by ring, zpow_mul, zpow_two, neg_mul_neg,
        ← zpow_two, ← zpow_mul]
      nlinarith only [zpow_pos (inv_pos.mpr hE_pos) (2 * t), hSd_gt, hQℓ_ge]
    by_contra hge; push Not at hge; linarith only [pow_nonneg hge ℓ, hbp]
  by_cases hs0 : s = 0
  · subst hs0
    exact weinberger_case_zero hq₀ hℓ3 hSd_gt ha_pos (hb_sign_neg ⟨0, rfl⟩)
      (by simpa using ha_pow) (by simpa using hb_abs_pow) hint
  · by_cases hs1 : s = 1
    · subst hs1
      have hb_pos : 0 < b := hb_sign_pos ⟨0, rfl⟩
      have hbℓ : b ^ ℓ = 2 * (S_d - 2) / (S_d + (q₀ : ℝ) ^ ℓ) := by
        rw [← abs_of_pos hb_pos, hb_abs_pow, zpow_neg_one, hE]
        have : 0 < S_d + (q₀ : ℝ) ^ ℓ := by linarith only [hSd_gt, hQℓ_pos]
        field_simp; ring
      exact weinberger_case_one hq₀ hℓ3 hSd_gt hSd_lt hb_pos
        (by rwa [abs_of_pos hb_pos] at hab_abs) hbℓ hint
    · by_cases hsm1 : s = -1
      · subst hsm1
        have hb_pos : 0 < b := hb_sign_pos ⟨-1, rfl⟩
        have haℓ : a ^ ℓ = 2 * (S_d + 2) / (S_d + (q₀ : ℝ) ^ ℓ) := by
          rw [ha_pow, zpow_neg_one, hE]
          have : 0 < S_d + (q₀ : ℝ) ^ ℓ := by linarith only [hSd_gt, hQℓ_pos]
          field_simp; ring
        exact weinberger_case_neg_one hq₀ hℓ3 hSd_gt hSd_lt ha_pos
          (by rwa [abs_of_pos hb_pos] at hab_abs) haℓ hint
      · by_cases hs_pos : 0 < s
        · let k : ℕ := s.toNat
          have hk_eq : (k : ℤ) = s := Int.toNat_of_nonneg (by omega)
          have h2k : 2 * k + 1 ≤ ℓ := by have := abs_of_pos hs_pos; omega
          exact weinberger_case_ge_two hq₀ (by omega) h2k hSd_gt hSd_lt hE_gt hE_lt ha_pos
            hab_abs (by rw [ha_pow, ← hk_eq, zpow_natCast])
            (fun ⟨t, ht⟩ ↦ hb_sign_neg ⟨t, by omega⟩)
            (fun ⟨t, ht⟩ ↦ hb_sign_pos ⟨t, by omega⟩) hint
        · have hs_neg : s < 0 := by omega
          let k : ℕ := (-s).toNat
          have hk_eq : (k : ℤ) = -s := Int.toNat_of_nonneg (by omega)
          have h2k : 2 * k + 1 ≤ ℓ := by have := abs_of_neg hs_neg; omega
          exact weinberger_case_le_neg_two hq₀ (by omega) h2k hSd_gt hSd_lt hE_gt hE_lt
            hab_abs (by rw [hb_abs_pow, ← hk_eq, zpow_natCast])
            (fun ⟨t, ht⟩ ↦ hb_sign_neg ⟨-t, by omega⟩)
            (fun ⟨t, ht⟩ ↦ hb_sign_pos ⟨-t - 1, by omega⟩) hint

/-! ### Part 6: Main Yamamoto–Weinberger Theorem -/

private theorem unit_reduce_mod_odd_prime {G : Type*} [CommGroup G] {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hℓ_odd : Odd ℓ) {εU u_unit η σ₁ σ₂ : G} {k₁ k₂ : ℤ}
    (hσ₁ : σ₁ ^ 2 = 1) (hσ₂ : σ₂ ^ 2 = 1)
    (hε_decomp : εU = σ₁ * η ^ k₁) (hu_decomp : u_unit = σ₂ * η ^ k₂)
    (hnot_pow : ¬ ∃ δ : G, δ ^ ℓ = εU) :
    ∃ (s : ℤ) (w : G), 2 * |s| < (ℓ : ℤ) ∧ u_unit = εU ^ s * w ^ ℓ := by
  have hpow_odd : ∀ σ : G, σ ^ 2 = 1 → σ ^ ℓ = σ := fun σ hσ ↦ by
    rcases hℓ_odd with ⟨h, rfl⟩; rw [pow_add, pow_mul, hσ, one_pow, one_mul, pow_one]
  have hℓ_ndvd_k₁ : ¬ (ℓ : ℤ) ∣ k₁ := fun ⟨t, ht⟩ ↦ hnot_pow ⟨σ₁ * η ^ t, by
    rw [mul_pow, hpow_odd σ₁ hσ₁, ← zpow_natCast (η ^ t) ℓ, ← zpow_mul, mul_comm t (ℓ : ℤ),
      ← ht, hε_decomp]⟩
  obtain ⟨A, B, hAB⟩ : IsCoprime (ℓ : ℤ) k₁ := Int.isCoprime_iff_nat_coprime.mpr (by
    simpa using hℓ.coprime_iff_not_dvd.mpr fun hd ↦ hℓ_ndvd_k₁ (Int.natCast_dvd.mpr hd))
  let s₀ : ℤ := B * k₂; let r₀ : ℤ := s₀ % (ℓ : ℤ)
  have hℓ_pos : (0 : ℤ) < (ℓ : ℤ) := by exact_mod_cast hℓ.pos
  have hs_ex : ∃ s q : ℤ, s₀ = q * (ℓ : ℤ) + s ∧ 2 * |s| < (ℓ : ℤ) := by
    have hr₀_nn : 0 ≤ r₀ := Int.emod_nonneg s₀ (ne_of_gt hℓ_pos)
    have hr₀_lt : r₀ < (ℓ : ℤ) := Int.emod_lt_of_pos s₀ hℓ_pos
    have hdiv := Int.mul_ediv_add_emod s₀ (ℓ : ℤ)
    by_cases hhalf : 2 * r₀ < (ℓ : ℤ)
    · exact ⟨r₀, s₀ / (ℓ : ℤ), by dsimp only [r₀]; linarith, by rwa [abs_of_nonneg hr₀_nn]⟩
    · refine ⟨r₀ - (ℓ : ℤ), s₀ / (ℓ : ℤ) + 1, by dsimp only [r₀]; linarith, ?_⟩
      rw [abs_of_neg (by omega)]; rcases hℓ_odd with ⟨h, hh⟩; omega
  obtain ⟨s, q, hs₀_eq, hs_abs⟩ := hs_ex
  have hηk₁ : η ^ k₁ = σ₁ * εU := by rw [hε_decomp, ← mul_assoc, ← sq, hσ₁, one_mul]
  let σ₃ : G := σ₂ * σ₁ ^ s
  have hσ₃_sq : σ₃ ^ 2 = 1 := by
    dsimp only [σ₃]
    rw [mul_pow, hσ₂, one_mul, ← zpow_natCast, ← zpow_mul, mul_comm s (2 : ℕ), zpow_mul,
      zpow_natCast, hσ₁, one_zpow]
  refine ⟨s, σ₃ * η ^ (A * k₂ + q * k₁), hs_abs, ?_⟩
  have hk₂_eq : k₂ = (A * k₂ + q * k₁) * (ℓ : ℤ) + s * k₁ := by
    dsimp only [s₀] at hs₀_eq; linear_combination -k₂ * hAB + k₁ * hs₀_eq
  have hstep1 : η ^ k₂ = (η ^ (A * k₂ + q * k₁)) ^ ℓ * (η ^ k₁) ^ s := by
    conv_lhs => rw [hk₂_eq]
    rw [zpow_add, zpow_mul, zpow_natCast, mul_comm s k₁, zpow_mul]
  rw [hu_decomp, hstep1, hηk₁, mul_zpow, mul_pow, hpow_odd σ₃ hσ₃_sq]
  dsimp only [σ₃]; simp only [mul_comm, mul_left_comm, mul_assoc]

/-- For every odd positive integer `r` and every finite set `S` of natural numbers, there exists a
squarefree integer `d > 1` with `d ≡ 1 (mod 4)` such that `ℚ(√d)` is unramified at all primes in
`S`, ramified at some fresh prime `q ∉ S`, and has an ideal class of exact multiplicative order
`r`. -/
theorem exists_infinitely_many_realQuadratic_classGroup_element_order
    (r : ℕ) (hr : Odd r) (S : Finset ℕ) :
    ∃ (d : ℕ) (_ : Fact (¬ IsSquare (d : ℚ))),
      1 < d ∧ Squarefree d ∧ d % 4 = 1 ∧
      (∃ q : ℕ, q.Prime ∧ q ∉ S ∧
        q ∈ NumberField.ramifiedPrimes (QuadraticAlgebra ℚ (d : ℚ) 0)) ∧
      (∀ p ∈ S, p ∉ NumberField.ramifiedPrimes (QuadraticAlgebra ℚ (d : ℚ) 0)) ∧
      (∃ c : ClassGroup (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)), orderOf c = r) := by
  by_cases hr1 : r = 1
  · subst hr1
    obtain ⟨q, hq, hqS, hq4⟩ := exists_prime_avoiding_mod_four_eq_one S
    have hq_sf_int : Squarefree (q : ℤ) := squarefree_intCast_of_nat hq.squarefree
    have hnsq_rat : ¬ IsSquare (q : ℚ) :=
      Rat.isSquare_intCast_iff.not.mpr (not_isSquare_intCast_of_one_lt hq.one_lt hq.squarefree)
    have _ : Fact (¬ IsSquare (q : ℚ)) := ⟨hnsq_rat⟩
    have hq4_int : (q : ℤ) % 4 = 1 := by omega
    refine ⟨q, ⟨hnsq_rat⟩, hq.one_lt, hq.squarefree, hq4, ⟨q, hq, hqS, ?_⟩, ?_, ⟨1, orderOf_one⟩⟩
    · rw [NumberField.mem_ramifiedPrimes_iff_dvd_discr hq, discr_nat_eq hq_sf_int hq4_int]
    · intro p hpS
      by_cases hpp : p.Prime
      · refine not_mem_ramifiedPrimes_of_not_dvd hq_sf_int hq4_int hpp fun hdvd ↦ ?_
        rcases (Nat.dvd_prime hq).mp hdvd with h1 | rfl
        · exact hpp.ne_one h1
        · exact hqS hpS
      · exact fun hmem ↦ hpp (NumberField.prime_of_mem_ramifiedPrimes hmem)
  · have hr3 : 3 ≤ r := by rcases hr with ⟨k, rfl⟩; omega
    obtain ⟨q_fresh, p, m, d, hq_prime, hq_not_S, hq_gt5, hq_dvd_d,
      hp_prime, hp_gt, hD_eq, hm_odd, hd_gt5, hd_sf, hd_mod4, hS_ndvd⟩ :=
      exists_weinberger_params r hr hr3 S
    have hd_gt1 : 1 < d := by omega
    have hsf_int : Squarefree (d : ℤ) := squarefree_intCast_of_nat hd_sf
    have hd4_int : (d : ℤ) % 4 = 1 := by omega
    have hnsq_rat : ¬ IsSquare (d : ℚ) :=
      Rat.isSquare_intCast_iff.not.mpr (not_isSquare_intCast_of_one_lt hd_gt1 hd_sf)
    have _ : Fact (¬ IsSquare (d : ℚ)) := ⟨hnsq_rat⟩
    let K := QuadraticAlgebra ℚ (d : ℚ) 0
    let e := equivHalf hsf_int hd4_int
    let ι₁ : 𝓞 K →+* ℝ := realEmbedInt (Real.sqrt d) (Real.mul_self_sqrt (Nat.cast_nonneg d))
    let ι₂ : 𝓞 K →+* ℝ :=
      realEmbedInt (-Real.sqrt d) (by simp [Real.mul_self_sqrt (Nat.cast_nonneg d)])
    have hp_gt_r : r < p := lt_of_le_of_lt (le_max_left r 5) hp_gt
    have hp_ge7 : 7 ≤ p := by
      have : 5 < p := lt_of_le_of_lt (le_max_right r 5) hp_gt
      have : p ≠ 6 := fun h ↦ by subst h; exact absurd hp_prime (by decide)
      omega
    have hp_odd : Odd p := hp_prime.odd_of_ne_two (by omega)
    let xε : ℤ := ((p ^ r : ℤ) - (m : ℤ)) / 2
    have hxε : 2 * xε + (m : ℤ) = (p : ℤ) ^ r := by
      rcases hp_odd.pow with ⟨a, ha⟩; rcases hm_odd with ⟨b, hb⟩
      have : (p : ℤ) ^ r = 2 * (a : ℤ) + 1 := by exact_mod_cast ha
      have : (m : ℤ) = 2 * (b : ℤ) + 1 := by exact_mod_cast hb
      dsimp only [xε]; omega
    let ε_ring : 𝓞 K := e.symm ⟨xε, (m : ℤ)⟩
    have hε_coe : (ε_ring : K) = ⟨((p ^ r : ℕ) : ℚ) / 2, (m : ℚ) / 2⟩ := by
      dsimp only [ε_ring]; rw [equivHalf_symm_coe]
      have hxε_q : (2 : ℚ) * (xε : ℚ) + (m : ℚ) = ((p ^ r : ℕ) : ℚ) := by exact_mod_cast hxε
      ext <;> simp only [Int.cast_natCast]; linarith only [hxε_q]
    have hε_norm : intNorm hsf_int hd4_int ε_ring = -1 := by
      have h4 :
          4 * intNorm hsf_int hd4_int ε_ring = (p : ℤ) ^ (2 * r) - (d : ℤ) * (m : ℤ) ^ 2 := by
        dsimp only [intNorm, ε_ring]; simp only [e, AlgEquiv.apply_symm_apply]
        have h4d : (4 : ℤ) * (((d : ℤ) - 1) / 4) = (d : ℤ) - 1 := by omega
        have hpow : (p : ℤ) ^ (2 * r) = ((p : ℤ) ^ r) ^ 2 := by rw [← pow_mul, mul_comm r 2]
        linear_combination (2 * xε + (m : ℤ) + (p : ℤ) ^ r) * hxε - h4d * (m : ℤ) ^ 2 - hpow
      have hDz : (p : ℤ) ^ (2 * r) + 4 = (m : ℤ) ^ 2 * (d : ℤ) := by exact_mod_cast hD_eq
      linarith only [h4, hDz]
    have hε_trace : intTrace hsf_int hd4_int ε_ring = (p : ℤ) ^ r := by
      dsimp only [intTrace, ε_ring]; simp [e, hxε]
    have hε_mul_conj : ε_ring * (-conjInt hsf_int hd4_int ε_ring) = 1 := by
      have h := intNorm_cast_ringOfIntegers hsf_int hd4_int ε_ring
      rw [hε_norm] at h; linear_combination -h.symm
    let εU : (𝓞 K)ˣ :=
      { val := ε_ring, inv := -conjInt hsf_int hd4_int ε_ring,
        val_inv := hε_mul_conj, inv_val := by rw [mul_comm]; exact hε_mul_conj }
    have hε_gt1 : 1 < ι₁ (εU : 𝓞 K) := by
      rw [realEmbedInt_apply]; change 1 < realEmbed d (Real.sqrt d) _ (ε_ring : K); rw [hε_coe]
      simp only [realEmbed, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
      have hpr_ge : (7 : ℝ) ≤ ((p ^ r : ℕ) : ℝ) := by
        exact_mod_cast le_trans hp_ge7
          (by simpa using Nat.pow_le_pow_right hp_prime.pos (by omega : 1 ≤ r))
      linarith only [hpr_ge, show (0 : ℝ) ≤ (m : ℝ) * Real.sqrt d by positivity]
    let α : 𝓞 K := e.symm ⟨2 - (m : ℤ), 2 * (m : ℤ)⟩
    let α' : 𝓞 K := conjInt hsf_int hd4_int α
    have hα_coe : (α : K) = ⟨2, (m : ℚ)⟩ := by
      dsimp only [α]; rw [equivHalf_symm_coe]; ext <;> simp
    have hα'_coe : (α' : K) = ⟨2, -(m : ℚ)⟩ := by
      dsimp only [α']; rw [conjInt_coe, hα_coe]; ext <;> simp
    have hα_add : α + α' = 4 := by
      apply Subtype.ext; change (α : K) + (α' : K) = ((4 : ℕ) : K); rw [hα_coe, hα'_coe]
      dsimp only [K]; ext
      · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_natCast]; norm_num
      · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_natCast]; ring
    have hα_mul : α * α' = -((p : 𝓞 K) ^ (2 * r)) := by
      apply Subtype.ext; change (α : K) * (α' : K) = -((p : K) ^ (2 * r))
      rw [hα_coe, hα'_coe, ← Nat.cast_pow]
      have hD_q' : ((p ^ (2 * r) : ℕ) : ℚ) + 4 = (m : ℚ) ^ 2 * (d : ℚ) := by exact_mod_cast hD_eq
      dsimp only [K]; ext
      · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_neg, QuadraticAlgebra.re_natCast]
        nlinarith only [hD_q']
      · simp only [QuadraticAlgebra.im_mul, zero_mul, add_zero, QuadraticAlgebra.im_neg,
          QuadraticAlgebra.im_natCast]; ring
    have hspan_mul : Ideal.span {α} * Ideal.span {α'} = Ideal.span {(p : 𝓞 K)} ^ (2 * r) := by
      rw [Ideal.span_singleton_mul_span_singleton, hα_mul, Ideal.span_singleton_neg,
        Ideal.span_singleton_pow]
    have hspan_cop : Ideal.span {α} ⊔ Ideal.span {α'} = ⊤ := by
      rw [Ideal.eq_top_iff_one]
      have h4_mem : (4 : 𝓞 K) ∈ Ideal.span {α} ⊔ Ideal.span {α'} :=
        hα_add ▸ Submodule.add_mem _ (Ideal.mem_sup_left (Ideal.subset_span rfl))
          (Ideal.mem_sup_right (Ideal.subset_span rfl))
      have hp_mem : (p : 𝓞 K) ^ (2 * r) ∈ Ideal.span {α} ⊔ Ideal.span {α'} := by
        simpa using Submodule.neg_mem _ (show -((p : 𝓞 K) ^ (2 * r)) ∈ _ from
          hα_mul ▸ Ideal.mem_sup_left (Ideal.mul_mem_right α' _ (Ideal.subset_span rfl)))
      obtain ⟨u₁, u₂, hu⟩ : IsCoprime (4 : ℤ) ((p : ℤ) ^ (2 * r)) :=
        Int.isCoprime_iff_nat_coprime.mpr (by
          simpa [Int.natAbs_pow] using
            (hp_odd.coprime_two_right.symm.pow_left 2).pow_right (2 * r))
      rw [← (by exact_mod_cast hu : (u₁ : 𝓞 K) * 4 + (u₂ : 𝓞 K) * (p : 𝓞 K) ^ (2 * r) = 1)]
      exact Submodule.add_mem _ (Ideal.mul_mem_left _ _ h4_mem) (Ideal.mul_mem_left _ _ hp_mem)
    obtain ⟨I, hI_ne0, hI_pow⟩ := exists_ideal_pow_eq_of_coprime_mul (by omega : 2 * r ≠ 0)
      (by rw [ne_eq, Ideal.span_singleton_eq_bot]; intro h0
          have h := congrArg (fun x : 𝓞 K ↦ (x : K).re) h0; rw [hα_coe] at h; simp at h)
      (by rw [ne_eq, Ideal.span_singleton_eq_bot]; intro h0
          have h := congrArg (fun x : 𝓞 K ↦ (x : K).re) h0; rw [hα'_coe] at h; simp at h)
      hspan_cop hspan_mul
    let J : Ideal (𝓞 K) := I ^ 2
    have hJ_nzd : J ∈ nonZeroDivisors (Ideal (𝓞 K)) :=
      mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero 2 hI_ne0)
    have hJ_pow_r : J ^ r = Ideal.span {α} := by dsimp only [J]; rw [← pow_mul]; exact hI_pow
    let c : ClassGroup (𝓞 K) := ClassGroup.mk0 ⟨J, hJ_nzd⟩
    have hc_pow_r : c ^ r = 1 := by
      have hpow_eq : c ^ r = ClassGroup.mk0 ⟨J ^ r, pow_mem hJ_nzd r⟩ := by rw [← map_pow]; rfl
      rw [hpow_eq, ClassGroup.mk0_eq_one_iff, hJ_pow_r]; exact ⟨⟨α, rfl⟩⟩
    have hc_not_div : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ r → c ^ (r / ℓ) ≠ 1 := by
      intro ℓ hℓ hℓr hc_eq1
      have hℓ_odd : Odd ℓ := hr.of_dvd_nat hℓr
      have hℓ_ge3 : 3 ≤ ℓ := by rcases hℓ_odd with ⟨k, hk⟩; have := hℓ.two_le; omega
      have hpow_eq : c ^ (r / ℓ) = ClassGroup.mk0 ⟨J ^ (r / ℓ), pow_mem hJ_nzd (r / ℓ)⟩ := by
        rw [← map_pow]; rfl
      rw [hpow_eq, ClassGroup.mk0_eq_one_iff] at hc_eq1
      obtain ⟨β, hβ⟩ := hc_eq1.principal
      have hβ' : Ideal.span {β} = J ^ (r / ℓ) := hβ.symm
      have hspan_eq : Ideal.span {β ^ ℓ} = Ideal.span {α} := by
        rw [← Ideal.span_singleton_pow, hβ', ← pow_mul, Nat.div_mul_cancel hℓr, hJ_pow_r]
      obtain ⟨u_unit, hu_unit⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan_eq
      obtain ⟨η, hη⟩ := unit_decomp_realQuadratic hd_gt1 hsf_int hd4_int
      obtain ⟨σ₁, k₁, hσ₁, hε_decomp⟩ := hη εU
      obtain ⟨σ₂, k₂, hσ₂, hu_decomp⟩ := hη u_unit
      obtain ⟨s, w, hs_abs, hu_eq⟩ := unit_reduce_mod_odd_prime hℓ hℓ_odd
        (by rcases hσ₁ with rfl | rfl <;> simp) (by rcases hσ₂ with rfl | rfl <;> simp)
        hε_decomp hu_decomp
        (lucas_unit_not_pow_prime hd_gt5 hsf_int hd4_int hp_prime (by omega : 0 < r)
          hp_gt_r hℓ hℓr hℓ_odd εU hε_norm hε_trace hε_gt1)
      let γ : 𝓞 K := (w : 𝓞 K) * β
      have hγ_pow : γ ^ ℓ = ((εU ^ (-s) : (𝓞 K)ˣ) : 𝓞 K) * α := by
        rw [show γ ^ ℓ = (w ^ ℓ : (𝓞 K)ˣ) * β ^ ℓ by
          dsimp only [γ]; rw [mul_pow, ← Units.val_pow_eq_pow_val],
          ← hu_unit, hu_eq, Units.val_mul, zpow_neg]
        calc ((w ^ ℓ : (𝓞 K)ˣ) : 𝓞 K) * β ^ ℓ
            = (((εU ^ s)⁻¹ : (𝓞 K)ˣ) * (εU ^ s : (𝓞 K)ˣ)) *
                (((w ^ ℓ : (𝓞 K)ˣ) : 𝓞 K) * β ^ ℓ) := by rw [Units.inv_mul, one_mul]
          _ = ((εU ^ s)⁻¹ : (𝓞 K)ˣ) *
                (β ^ ℓ * ((εU ^ s : (𝓞 K)ˣ) * ((w ^ ℓ : (𝓞 K)ˣ) : 𝓞 K))) := by ring
      let q₀ : ℕ := p ^ (r / ℓ)
      have hq₀_ge7 : 7 ≤ q₀ := le_trans hp_ge7 (by
        simpa using Nat.pow_le_pow_right hp_prime.pos
          (Nat.div_pos (Nat.le_of_dvd (by omega) hℓr) hℓ.pos))
      have hq₀_pow : q₀ ^ ℓ = p ^ r := by dsimp only [q₀]; rw [← pow_mul, Nat.div_mul_cancel hℓr]
      let S_d : ℝ := (m : ℝ) * Real.sqrt d
      have hSd_pos : 0 < S_d := mul_pos (by exact_mod_cast hm_odd.pos)
        (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d)))
      have hSd_sq : S_d ^ 2 = (q₀ : ℝ) ^ (2 * ℓ) + 4 := by
        dsimp only [S_d]; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
        exact_mod_cast (show q₀ ^ (2 * ℓ) + 4 = m ^ 2 * d by
          rw [mul_comm 2 ℓ, pow_mul, hq₀_pow, ← pow_mul, mul_comm r 2]; exact hD_eq).symm
      let E : ℝ := ι₁ (εU : 𝓞 K)
      have hE_eq : E = ((q₀ : ℝ) ^ ℓ + S_d) / 2 := by
        dsimp only [E, S_d, ι₁]; rw [realEmbedInt_apply]
        change realEmbed d (Real.sqrt d) _ (ε_ring : K) = _
        rw [hε_coe]; simp only [realEmbed, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
          Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
        rw [show ((p ^ r : ℕ) : ℝ) = (q₀ : ℝ) ^ ℓ by exact_mod_cast hq₀_pow.symm]; ring
      have hι₂_ε : ι₂ (εU : 𝓞 K) = -E⁻¹ := by
        have hmul : E * ι₂ (εU : 𝓞 K) = -1 := by
          have h := congrArg ι₁ (intNorm_cast_ringOfIntegers hsf_int hd4_int (εU : 𝓞 K))
          rw [show intNorm hsf_int hd4_int (εU : 𝓞 K) = -1 from hε_norm, map_intCast, map_mul,
            ← realEmbedInt_neg_eq_pos_conjInt hsf_int hd4_int (εU : 𝓞 K)] at h
          simpa [E, ι₁, ι₂] using h.symm
        have hE_ne0 : E ≠ 0 := by linarith only [hε_gt1]
        field_simp; linarith only [hmul]
      have hι_α : ∀ t (ht : t * t = (d : ℝ)), realEmbedInt t ht α = 2 + (m : ℝ) * t :=
        fun t ht ↦ by
        rw [realEmbedInt_apply, hα_coe]
        simp only [realEmbed, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
          Rat.cast_ofNat, Rat.cast_natCast]
      have ha_pow : (ι₁ γ) ^ ℓ = E ^ (-s) * (S_d + 2) := by
        rw [← map_pow, hγ_pow, map_mul, realEmbedInt_unit_zpow, hι_α]; ring
      have hb_pow : (ι₂ γ) ^ ℓ = (-E⁻¹) ^ (-s) * (2 - S_d) := by
        rw [← map_pow, hγ_pow, map_mul, realEmbedInt_unit_zpow, hι₂_ε, hι_α]; ring
      exact weinberger_archimedean_contradiction hq₀_ge7 hℓ_ge3 hℓ_odd
        (s := -s) (by simpa [abs_neg] using hs_abs) hSd_pos hSd_sq hE_eq ha_pow hb_pow
        ⟨intTrace hsf_int hd4_int γ, intTrace_cast_real hsf_int hd4_int γ⟩
    have hord_dvd : orderOf c ∣ r := orderOf_dvd_of_pow_eq_one hc_pow_r
    have hord_eq : orderOf c = r := by
      by_contra hne
      have hord_pos : 0 < orderOf c := Nat.pos_of_dvd_of_pos hord_dvd (by omega)
      have hord_lt : orderOf c < r := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hord_dvd) hne
      have hmul := Nat.mul_div_cancel' hord_dvd
      obtain ⟨ℓ, hℓ, t, ht⟩ := Nat.exists_prime_and_dvd
        (by nlinarith only [hmul, hord_pos, hord_lt] : r / orderOf c ≠ 1)
      have hdiv : r = ℓ * (orderOf c * t) := by rw [ht] at hmul; linarith only [hmul]
      exact hc_not_div ℓ hℓ ⟨orderOf c * t, hdiv⟩
        (orderOf_dvd_iff_pow_eq_one.mp ⟨t, by rw [hdiv, Nat.mul_div_cancel_left _ hℓ.pos]⟩)
    refine ⟨d, ⟨hnsq_rat⟩, hd_gt1, hd_sf, hd_mod4, ⟨q_fresh, hq_prime, hq_not_S, ?_⟩, ?_,
      ⟨c, hord_eq⟩⟩
    · rw [NumberField.mem_ramifiedPrimes_iff_dvd_discr hq_prime, discr_nat_eq hsf_int hd4_int,
        Int.natCast_dvd_natCast]
      exact hq_dvd_d
    · intro p' hp'S
      by_cases hp'p : p'.Prime
      · exact not_mem_ramifiedPrimes_of_not_dvd hsf_int hd4_int hp'p (hS_ndvd p' hp'S hp'p)
      · exact fun hmem ↦ hp'p (NumberField.prime_of_mem_ramifiedPrimes hmem)

end Papers.arxiv_2011_07409
