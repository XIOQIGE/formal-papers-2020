module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arya Chandran, Neha Elizabeth Thomas, K
   Vishnu Namboothiri, "A Menon-type Identity concerning Dirichlet characters and a
   generalization of the gcd function", arXiv:2005.12509, https://arxiv.org/abs/2005.12509.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.CohenRamanujan.Basic

import Mathlib.Data.Finset.Sort
import TauCeti.Data.Nat.ExactDivisor

/-!
# Preliminaries on Generalized GCD, Residue Systems, and Cohen's Partition Lemma

This module formalizes the preliminary arithmetic properties, residue-system definitions, and
Cohen's partition lemma from Section 2 of `main.tex`
(`arXiv:2005.12509`), building directly on `Nat.genGcd`, `ArithmeticFunction.kleeTotient`, and
`ArithmeticFunction.powDivisorCount` from `PaperLib.NumberTheory.CohenRamanujan.Basic`:

1. **Multiplicativity and non-multiplicativity of `Nat.genGcd`**: establishes coprime
   multiplicativity in both arguments (`genGcd_mul_left_of_coprime` and
   `genGcd_mul_right_of_coprime`), together with explicit counterexamples showing that
   `Nat.genGcd` is neither completely multiplicative in the first argument
   (`exists_genGcd_not_completely_multiplicative_left`) nor multiplicative in the order $s$
   (`exists_genGcd_not_multiplicative_order`).
2. **Prime-power evaluations**: establishes closed forms for `ArithmeticFunction.kleeTotient` at
   $p^k$ ($k \ge s$) and $p^{qs}$ ($q \ge 1$), and for `ArithmeticFunction.powDivisorCount` at
   $p^{qs}$.
3. **Complete and $s$-reduced residue systems**: defines `IsCompleteResidueSystem`,
   `IsSReducedSystem`, and `IsMinimalSReducedSystem` modulo $n$ together with their definitional
   and characterization lemmas, canonical representatives on $\{0, \dots, n - 1\}$ and
   $\{1, \dots, n\}$, cardinality equal to $\Phi_s(n)$, and periodic-sum invariance.
4. **Cohen's partition lemma**: proves Klee-totient divisibility
   (`kleeTotient_dvd_of_pow_dvd`), partitions $\{1 \le m \le n : (m, n)_s = 1\}$ into
   $\Phi_s(n) / \Phi_s(d)$ disjoint $s$-reduced residue systems modulo any $s$-th power divisor
   $d > 0$ of $n$ (`sReduced_partition_of_pow_dvd`), and deduces the resulting periodic sum
   factorization (`sum_filter_genGcd_eq_mul_sum_of_pow_dvd`).

## Main declarations

- `Papers.arxiv_2005_12509.genGcd_mul_left_of_coprime`,
  `Papers.arxiv_2005_12509.genGcd_mul_right_of_coprime`: coprime multiplicativity of
  `Nat.genGcd` in both arguments.
- `Papers.arxiv_2005_12509.exists_genGcd_not_completely_multiplicative_left`,
  `Papers.arxiv_2005_12509.exists_genGcd_not_multiplicative_order`: non-complete
  multiplicativity in the argument and non-multiplicativity in the order.
- `Papers.arxiv_2005_12509.kleeTotient_primePow_of_le`,
  `Papers.arxiv_2005_12509.kleeTotient_primePow_mul`,
  `Papers.arxiv_2005_12509.powDivisorCount_primePow_mul`: prime-power formulas for $\Phi_s$ and
  $\tau_s$.
- `Papers.arxiv_2005_12509.IsCompleteResidueSystem`,
  `Papers.arxiv_2005_12509.IsSReducedSystem`,
  `Papers.arxiv_2005_12509.IsMinimalSReducedSystem`: complete, $s$-reduced, and minimal
  $s$-reduced residue systems modulo $n$, with characterizations, cardinality, and periodic-sum
  identities.
- `Papers.arxiv_2005_12509.kleeTotient_dvd_of_pow_dvd`,
  `Papers.arxiv_2005_12509.sReduced_partition_of_pow_dvd`,
  `Papers.arxiv_2005_12509.sum_filter_genGcd_eq_mul_sum_of_pow_dvd`: Cohen's partition of
  relatively $s$-prime residues into $s$-reduced residue systems modulo $s$-th power divisors.

## Source correspondence

- `main.tex`, Section 2 (`arXiv:2005.12509`):
  - Multiplicativity of $(a, b)_s$ in the first and second variables:
    `genGcd_mul_left_of_coprime`, `genGcd_mul_right_of_coprime`.
  - Observation on non-complete multiplicativity and non-multiplicativity in $s$:
    `exists_genGcd_not_completely_multiplicative_left`,
    `exists_genGcd_not_multiplicative_order`.
  - Prime-power closed forms for $\Phi_s$ and $\tau_s$: `kleeTotient_primePow_of_le`,
    `kleeTotient_primePow_mul`, `powDivisorCount_primePow_mul`.
  - Complete residue systems, $s$-reduced systems, and minimal $s$-reduced systems:
    `IsCompleteResidueSystem` (`_def`, `_iff`, `_range`, `_Icc`), `IsSReducedSystem` (`_def`,
    `_iff`, `.card_eq_kleeTotient`, `.sum_eq_sum_Icc_of_periodic`), `IsMinimalSReducedSystem`
    (`_def`, `_iff_eq_filter_range`, `.isSReducedSystem`).
  - Cohen's partition of $\{1 \le m \le n : (m, n)_s = 1\}$ modulo an $s$-th power divisor $d$:
    `kleeTotient_dvd_of_pow_dvd`, `sReduced_partition_of_pow_dvd`,
    `sum_filter_genGcd_eq_mul_sum_of_pow_dvd`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2005_12509

open PaperLib

/-! ### Multiplicativity and Non-Multiplicativity of Generalized GCD -/

section GenGcdMultiplicativity

/-- Coprime multiplicativity of `Nat.genGcd` in the first argument: whenever $\gcd(a_1, a_2) = 1$,
$(a_1 a_2, b)_s = (a_1, b)_s (a_2, b)_s$. -/
theorem genGcd_mul_left_of_coprime {s a₁ a₂ b : ℕ} (ha : a₁.Coprime a₂) :
    Nat.genGcd s (a₁ * a₂) b = Nat.genGcd s a₁ b * Nat.genGcd s a₂ b := by
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  have hs : 1 ≤ s := Nat.pos_of_ne_zero hs0
  rcases eq_or_ne a₁ 0 with rfl | ha₁
  · have ha₂ : a₂ = 1 := by simpa using ha
    subst ha₂
    simp [Nat.genGcd_one_middle hs]
  rcases eq_or_ne a₂ 0 with rfl | ha₂
  · have ha₁' : a₁ = 1 := by simpa using ha
    subst ha₁'
    simp [Nat.genGcd_one_middle hs]
  have h12 : a₁ * a₂ ≠ 0 := mul_ne_zero ha₁ ha₂
  refine Nat.dvd_antisymm ?_ ?_
  · obtain ⟨l, _, hl⟩ := Nat.exists_pow_eq_genGcd (n := b) hs (Or.inl h12)
    set l₁ := l.gcd a₁
    set l₂ := l.gcd a₂
    have hl_dvd_a : l ∣ a₁ * a₂ := (dvd_pow_self l hs0).trans (hl ▸ Nat.genGcd_dvd_left hs)
    have hl_dvd_b : l ^ s ∣ b := hl ▸ Nat.genGcd_dvd_right hs
    have hl_prod : l₁ * l₂ = l := (ha.gcd_mul l).symm.trans (Nat.gcd_eq_left hl_dvd_a)
    have hl₁_pow_b : l₁ ^ s ∣ b := (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left l a₁) s).trans hl_dvd_b
    have hl₂_pow_b : l₂ ^ s ∣ b := (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left l a₂) s).trans hl_dvd_b
    have hl₁_pow_a : l₁ ^ s ∣ a₁ := by
      have hcop : Nat.Coprime (l₁ ^ s) a₂ :=
        (ha.coprime_dvd_left (Nat.gcd_dvd_right l a₁)).pow_left s
      have hdvd : l₁ ^ s ∣ a₁ * a₂ :=
        (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left l a₁) s).trans (hl ▸ Nat.genGcd_dvd_left hs)
      exact hcop.dvd_of_dvd_mul_right hdvd
    have hl₂_pow_a : l₂ ^ s ∣ a₂ := by
      have hcop : Nat.Coprime (l₂ ^ s) a₁ :=
        (ha.symm.coprime_dvd_left (Nat.gcd_dvd_right l a₂)).pow_left s
      have hdvd : l₂ ^ s ∣ a₁ * a₂ :=
        (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left l a₂) s).trans (hl ▸ Nat.genGcd_dvd_left hs)
      exact hcop.dvd_of_dvd_mul_left hdvd
    have hdvd₁ : l₁ ^ s ∣ Nat.genGcd s a₁ b :=
      (Nat.pow_dvd_genGcd_iff hs (Or.inl ha₁)).mpr ⟨hl₁_pow_a, hl₁_pow_b⟩
    have hdvd₂ : l₂ ^ s ∣ Nat.genGcd s a₂ b :=
      (Nat.pow_dvd_genGcd_iff hs (Or.inl ha₂)).mpr ⟨hl₂_pow_a, hl₂_pow_b⟩
    rw [hl, ← hl_prod, mul_pow]
    exact mul_dvd_mul hdvd₁ hdvd₂
  · obtain ⟨l₁, _, hl₁⟩ := Nat.exists_pow_eq_genGcd (n := b) hs (Or.inl ha₁)
    obtain ⟨l₂, _, hl₂⟩ := Nat.exists_pow_eq_genGcd (n := b) hs (Or.inl ha₂)
    have hl₁_a : l₁ ^ s ∣ a₁ := hl₁ ▸ Nat.genGcd_dvd_left hs
    have hl₁_b : l₁ ^ s ∣ b := hl₁ ▸ Nat.genGcd_dvd_right hs
    have hl₂_a : l₂ ^ s ∣ a₂ := hl₂ ▸ Nat.genGcd_dvd_left hs
    have hl₂_b : l₂ ^ s ∣ b := hl₂ ▸ Nat.genGcd_dvd_right hs
    have hcop : (l₁ ^ s).Coprime (l₂ ^ s) := (ha.coprime_dvd_left hl₁_a).coprime_dvd_right hl₂_a
    rw [hl₁, hl₂, ← mul_pow]
    refine (Nat.pow_dvd_genGcd_iff hs (Or.inl h12)).mpr ?_
    rw [mul_pow]
    exact ⟨mul_dvd_mul hl₁_a hl₂_a, hcop.mul_dvd_of_dvd_of_dvd hl₁_b hl₂_b⟩

/-- Coprime multiplicativity of `Nat.genGcd` in the second argument: whenever $\gcd(b_1, b_2) = 1$,
$(a, b_1 b_2)_s = (a, b_1)_s (a, b_2)_s$. -/
theorem genGcd_mul_right_of_coprime {s a b₁ b₂ : ℕ} (hb : b₁.Coprime b₂) :
    Nat.genGcd s a (b₁ * b₂) = Nat.genGcd s a b₁ * Nat.genGcd s a b₂ := by
  rw [Nat.genGcd_comm s a (b₁ * b₂), genGcd_mul_left_of_coprime hb,
    Nat.genGcd_comm s b₁ a, Nat.genGcd_comm s b₂ a]

/-- For every order $s \ge 1$, `Nat.genGcd s · b` fails to be completely multiplicative in the
first argument. -/
theorem exists_genGcd_not_completely_multiplicative_left {s : ℕ} (hs : 1 ≤ s) :
    ∃ a₁ a₂ b : ℕ, 1 ≤ a₁ ∧ 1 ≤ a₂ ∧ 1 ≤ b ∧
      Nat.genGcd s (a₁ * a₂) b ≠ Nat.genGcd s a₁ b * Nat.genGcd s a₂ b := by
  rcases eq_or_ne s 1 with rfl | hs1
  · exact ⟨2, 2, 2, by decide⟩
  · have hs2 : 2 ≤ s := by omega
    refine ⟨2, 2 ^ (s - 1), 2 ^ s, by omega, Nat.one_le_pow _ _ (by omega),
      Nat.one_le_pow _ _ (by omega), ?_⟩
    have hmul : 2 * 2 ^ (s - 1) = 2 ^ s := by
      have hs_eq : 1 + (s - 1) = s := by omega
      calc
        2 * 2 ^ (s - 1) = 2 ^ 1 * 2 ^ (s - 1) := by rw [pow_one]
        _ = 2 ^ (1 + (s - 1)) := (pow_add 2 1 (s - 1)).symm
        _ = 2 ^ s := by rw [hs_eq]
    have h1 : Nat.genGcd s 2 (2 ^ s) = 1 := by
      rw [Nat.genGcd_eq_one_iff_prime hs]
      intro p hp ⟨hp2, _⟩
      have hle : p ^ s ≤ 2 := Nat.le_of_dvd (by omega) hp2
      have hge : 2 ^ s ≤ p ^ s := Nat.pow_le_pow_left hp.two_le s
      have hpow : 2 < 2 ^ s := by
        calc
          2 = 2 ^ 1 := (pow_one 2).symm
          _ < 2 ^ s := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
    have h2 : Nat.genGcd s (2 ^ (s - 1)) (2 ^ s) = 1 := by
      rw [Nat.genGcd_eq_one_iff_prime hs]
      intro p hp ⟨hp2, _⟩
      have hle : p ^ s ≤ 2 ^ (s - 1) := Nat.le_of_dvd (pow_pos (by omega) _) hp2
      have hge : 2 ^ s ≤ p ^ s := Nat.pow_le_pow_left hp.two_le s
      have hpow : 2 ^ (s - 1) < 2 ^ s := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
    have hprod : Nat.genGcd s (2 * 2 ^ (s - 1)) (2 ^ s) = 2 ^ s := by
      rw [hmul, Nat.genGcd_pow_eq_pow_gcd hs, Nat.gcd_self]
    rw [hprod, h1, h2, mul_one]
    have hgt : 1 < 2 ^ s := Nat.one_lt_pow (by omega) (by omega)
    omega

/-- `Nat.genGcd` fails to be multiplicative in the order parameter $s$, even on coprime orders. -/
theorem exists_genGcd_not_multiplicative_order :
    ∃ a b s₁ s₂ : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ s₁ ∧ 1 ≤ s₂ ∧ s₁.Coprime s₂ ∧
      Nat.genGcd (s₁ * s₂) a b ≠ Nat.genGcd s₁ a b * Nat.genGcd s₂ a b :=
  ⟨4, 4, 2, 3, by decide⟩

end GenGcdMultiplicativity

/-! ### Prime-Power Evaluations of $\Phi_s$ and $\tau_s$ -/

section PrimePowerEvaluations

/-- Closed form for Klee's totient at a prime power $p^k$ for a prime $p$ and $1 \le s \le k$:
$\Phi_s(p^k) = p^k - p^{k - s}$. -/
theorem kleeTotient_primePow_of_le {p s k : ℕ} (hp : p.Prime) (hs : 1 ≤ s) (hsk : s ≤ k) :
    ArithmeticFunction.kleeTotient s (p ^ k) = p ^ k - p ^ (k - s) := by
  have hs0 : s ≠ 0 := by omega
  have hps_pos : 1 ≤ p ^ s := Nat.one_le_pow s p hp.pos
  have hps_dvd : p ^ s ∣ p ^ k := Nat.pow_dvd_pow p hsk
  have hfilt :
      (Finset.Icc 1 (p ^ k)).filter (Nat.genGcd s · (p ^ k) = 1) =
        (Finset.Icc 1 (p ^ k)).filter (fun m ↦ ¬ (p ^ s ∣ m)) := by
    ext m
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro _
    rw [Nat.genGcd_eq_one_iff_prime hs]
    refine ⟨fun h hm ↦ h p hp ⟨hm, hps_dvd⟩, fun h q hq ⟨hqm, hqk⟩ ↦ ?_⟩
    have hqdvd : q ∣ p ^ k := (dvd_pow_self q hs0).trans hqk
    have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqdvd)
    exact h (hqp ▸ hqm)
  rw [ArithmeticFunction.kleeTotient_apply, ite_eq_right hs0, hfilt]
  have hsum :=
    Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 (p ^ k)) (fun m ↦ p ^ s ∣ m)
  have hdvd_card : ((Finset.Icc 1 (p ^ k)).filter (fun m ↦ p ^ s ∣ m)).card = p ^ (k - s) := by
    rw [Nat.card_Icc_dvd hps_pos, Nat.pow_div hsk hp.pos]
  have hicc_card : (Finset.Icc 1 (p ^ k)).card = p ^ k := by simp
  omega

/-- Closed form for Klee's totient at a prime power $p^{qs}$ for a prime $p$, $1 \le s$, and
$1 \le q$: $\Phi_s(p^{qs}) = p^{qs} - p^{(q - 1)s}$. -/
theorem kleeTotient_primePow_mul {p s q : ℕ} (hp : p.Prime) (hs : 1 ≤ s) (hq : 1 ≤ q) :
    ArithmeticFunction.kleeTotient s (p ^ (q * s)) = p ^ (q * s) - p ^ ((q - 1) * s) := by
  have hsk : s ≤ q * s := Nat.le_mul_of_pos_left s hq
  have hsub : q * s - s = (q - 1) * s := by
    rw [Nat.sub_mul, one_mul]
  rw [kleeTotient_primePow_of_le hp hs hsk, hsub]

/-- Closed form for the $s$-th power divisor count at $p^{qs}$ for a prime $p$, $1 \le s$, and
$q \in \mathbb{N}$: $\tau_s(p^{qs}) = q + 1$. -/
theorem powDivisorCount_primePow_mul {p s q : ℕ} (hp : p.Prime) (hs : 1 ≤ s) :
    ArithmeticFunction.powDivisorCount s (p ^ (q * s)) = q + 1 := by
  rw [pow_mul, ArithmeticFunction.powDivisorCount_pow_eq_sigma_zero hs,
    ArithmeticFunction.sigma_zero_apply_prime_pow hp]

end PrimePowerEvaluations

/-! ### Complete Residue Systems and $s$-Reduced Residue Systems -/

section ResidueSystems

/-- A finite set $M \subset \mathbb{N}$ is a complete residue system modulo $n$ if every residue
class in $\mathbb{Z}/n\mathbb{Z}$ has a unique representative in $M$. -/
def IsCompleteResidueSystem (n : ℕ) (M : Finset ℕ) : Prop :=
  ∀ x : ZMod n, ∃! a ∈ M, (a : ZMod n) = x

/-- Definitional expansion of `IsCompleteResidueSystem`. -/
theorem isCompleteResidueSystem_def (n : ℕ) (M : Finset ℕ) :
    IsCompleteResidueSystem n M = (∀ x : ZMod n, ∃! a ∈ M, (a : ZMod n) = x) :=
  rfl

/-- For $1 \le n$, a finite set $M \subset \mathbb{N}$ is a complete residue system modulo $n$ if
and only if $\#M = n$ and reduction modulo $n$ is injective on $M$. -/
theorem isCompleteResidueSystem_iff {n : ℕ} (hn : 1 ≤ n) (M : Finset ℕ) :
    IsCompleteResidueSystem n M ↔
      M.card = n ∧ (M : Set ℕ).InjOn (fun a : ℕ ↦ (a : ZMod n)) := by
  let hne : NeZero n := ⟨by omega⟩
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hcard, hinj⟩ x ↦ ?_⟩
  · have himg : M.image (fun a : ℕ ↦ (a : ZMod n)) = Finset.univ := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, iff_true]
      obtain ⟨a, ha, _⟩ := h x
      exact ⟨a, ha⟩
    have hinj : (M : Set ℕ).InjOn (fun a : ℕ ↦ (a : ZMod n)) := fun a ha b hb hab ↦
      (h (a : ZMod n)).unique ⟨ha, rfl⟩ ⟨hb, hab.symm⟩
    rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_univ, ZMod.card]
  · intro a ha b hb hab
    exact (h (a : ZMod n)).unique ⟨ha, rfl⟩ ⟨hb, hab.symm⟩
  · have himg_card :
        (M.image (fun a : ℕ ↦ (a : ZMod n))).card = (Finset.univ : Finset (ZMod n)).card := by
      rw [Finset.card_image_of_injOn hinj, hcard, Finset.card_univ, ZMod.card]
    have himg : M.image (fun a : ℕ ↦ (a : ZMod n)) = Finset.univ :=
      Finset.eq_univ_of_card _ himg_card
    have hx : x ∈ M.image (fun a : ℕ ↦ (a : ZMod n)) := by rw [himg]; exact Finset.mem_univ x
    obtain ⟨a, haM, hax⟩ := Finset.mem_image.mp hx
    exact ⟨a, ⟨haM, hax⟩, fun b ⟨hbM, hbx⟩ ↦ hinj hbM haM (hbx.trans hax.symm)⟩

/-- For $1 \le n$, $\{0, \dots, n - 1\}$ is a complete residue system modulo $n$. -/
theorem isCompleteResidueSystem_range {n : ℕ} (hn : 1 ≤ n) :
    IsCompleteResidueSystem n (Finset.range n) := by
  rw [isCompleteResidueSystem_iff hn]
  refine ⟨Finset.card_range n, fun a ha b hb hab ↦ ?_⟩
  rw [Finset.mem_coe, Finset.mem_range] at ha hb
  have hval := congrArg ZMod.val hab
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hval

/-- For $1 \le n$, $\{1, \dots, n\}$ is a complete residue system modulo $n$. -/
theorem isCompleteResidueSystem_Icc {n : ℕ} (hn : 1 ≤ n) :
    IsCompleteResidueSystem n (Finset.Icc 1 n) := by
  rw [isCompleteResidueSystem_iff hn]
  refine ⟨by simp, fun a ha b hb hab ↦ ?_⟩
  rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
  have hval := congrArg ZMod.val hab
  rw [ZMod.val_natCast, ZMod.val_natCast] at hval
  rcases lt_or_eq_of_le ha.2 with ha_lt | rfl <;> rcases lt_or_eq_of_le hb.2 with hb_lt | rfl
  · simpa only [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] using hval
  · rw [Nat.mod_self, Nat.mod_eq_of_lt ha_lt] at hval
    omega
  · rw [Nat.mod_self, Nat.mod_eq_of_lt hb_lt] at hval
    omega
  · rfl

private lemma genGcd_zmod_val {s n : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n) (a : ℕ) :
    Nat.genGcd s (a : ZMod n).val n = Nat.genGcd s a n := by
  rw [ZMod.val_natCast, Nat.genGcd_mod_left hs (by omega)]

/-- A finite set $S \subset \mathbb{N}$ is an $s$-reduced residue system modulo $n$ if it consists
of those elements of some complete residue system $M$ modulo $n$ that satisfy $(a, n)_s = 1$. -/
def IsSReducedSystem (s n : ℕ) (S : Finset ℕ) : Prop :=
  ∃ M : Finset ℕ, IsCompleteResidueSystem n M ∧ S = M.filter (fun a ↦ Nat.genGcd s a n = 1)

/-- Definitional expansion of `IsSReducedSystem`. -/
theorem isSReducedSystem_def (s n : ℕ) (S : Finset ℕ) :
    IsSReducedSystem s n S =
      (∃ M : Finset ℕ, IsCompleteResidueSystem n M ∧
        S = M.filter (fun a ↦ Nat.genGcd s a n = 1)) :=
  rfl

/-- Characterization of `IsSReducedSystem` for $1 \le s$ and $1 \le n$: $S$ consists exclusively
of integers relatively $s$-prime to $n$, and contains a unique representative for every residue
class $x \in \mathbb{Z}/n\mathbb{Z}$ with $(x.\mathrm{val}, n)_s = 1$. -/
theorem isSReducedSystem_iff {s n : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n) (S : Finset ℕ) :
    IsSReducedSystem s n S ↔
      (∀ a ∈ S, Nat.genGcd s a n = 1) ∧
        ∀ x : ZMod n, Nat.genGcd s x.val n = 1 → ∃! a ∈ S, (a : ZMod n) = x := by
  let hne : NeZero n := ⟨by omega⟩
  constructor
  · rintro ⟨M, hM, rfl⟩
    refine ⟨fun a ha ↦ (Finset.mem_filter.mp ha).2, fun x hx ↦ ?_⟩
    obtain ⟨a, ⟨haM, hax⟩, ha_uniq⟩ := hM x
    have hga : Nat.genGcd s a n = 1 := by
      rw [← genGcd_zmod_val hs hn a, hax]
      exact hx
    refine ⟨a, ⟨Finset.mem_filter.mpr ⟨haM, hga⟩, hax⟩, fun b ⟨hbS, hbx⟩ ↦ ?_⟩
    exact ha_uniq b ⟨(Finset.mem_filter.mp hbS).1, hbx⟩
  · rintro ⟨hS_gcd, hS_uniq⟩
    refine ⟨S ∪ (Finset.range n).filter (fun a ↦ Nat.genGcd s a n ≠ 1), fun x ↦ ?_, ?_⟩
    · by_cases hx : Nat.genGcd s x.val n = 1
      · obtain ⟨a, ⟨haS, hax⟩, ha_uniq⟩ := hS_uniq x hx
        refine ⟨a, ⟨Finset.mem_union_left _ haS, hax⟩, fun b ⟨hbM, hbx⟩ ↦ ?_⟩
        rcases Finset.mem_union.mp hbM with hbS | hbR
        · exact ha_uniq b ⟨hbS, hbx⟩
        · have hb_gcd : Nat.genGcd s b n = 1 := by
            rw [← genGcd_zmod_val hs hn b, hbx]
            exact hx
          exact absurd hb_gcd (Finset.mem_filter.mp hbR).2
      · refine ⟨x.val, ⟨Finset.mem_union_right _ ?_, ZMod.natCast_zmod_val x⟩, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt x), hx⟩
        · rintro b ⟨hbM, hbx⟩
          rcases Finset.mem_union.mp hbM with hbS | hbR
          · have hb_gcd : Nat.genGcd s x.val n = 1 := by
              rw [← hbx, genGcd_zmod_val hs hn b]
              exact hS_gcd b hbS
            exact absurd hb_gcd hx
          · have hb_lt : b < n := Finset.mem_range.mp (Finset.mem_filter.mp hbR).1
            have hval := congrArg ZMod.val hbx
            rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hb_lt] at hval
    · ext a
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_range]
      refine ⟨fun ha ↦ ⟨Or.inl ha, hS_gcd a ha⟩, fun ⟨haM, ha_gcd⟩ ↦ ?_⟩
      rcases haM with haS | ⟨_, hne_gcd⟩
      · exact haS
      · exact absurd ha_gcd hne_gcd

private lemma card_eq_zmod_filter_of_isSReducedSystem {s n : ℕ} [NeZero n] (hs : 1 ≤ s)
    (hn : 1 ≤ n) {S : Finset ℕ} (hS : IsSReducedSystem s n S) :
    S.card = (Finset.univ.filter (fun x : ZMod n ↦ Nat.genGcd s x.val n = 1)).card := by
  have hiff := (isSReducedSystem_iff hs hn S).mp hS
  refine Finset.card_bij (fun a _ ↦ (a : ZMod n)) ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter, genGcd_zmod_val hs hn a]
    exact ⟨Finset.mem_univ _, hiff.1 a ha⟩
  · intro a₁ ha₁ a₂ ha₂ heq
    have huniq := hiff.2 (a₁ : ZMod n) (by rw [genGcd_zmod_val hs hn]; exact hiff.1 a₁ ha₁)
    exact huniq.unique ⟨ha₁, rfl⟩ ⟨ha₂, heq.symm⟩
  · intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨a, ⟨ha, hax⟩, _⟩ := hiff.2 x hx.2
    exact ⟨a, ha, hax⟩

private lemma sum_eq_zmod_filter_of_isSReducedSystem {R : Type*} [AddCommMonoid R]
    {s n : ℕ} [NeZero n] (hs : 1 ≤ s) (hn : 1 ≤ n) {S : Finset ℕ} (hS : IsSReducedSystem s n S)
    {g : ℕ → R} (hg : ∀ a b : ℕ, (a : ZMod n) = (b : ZMod n) → g a = g b) :
    ∑ a ∈ S, g a =
      ∑ x ∈ Finset.univ.filter (fun x : ZMod n ↦ Nat.genGcd s x.val n = 1), g x.val := by
  have hiff := (isSReducedSystem_iff hs hn S).mp hS
  refine Finset.sum_bij (fun a _ ↦ (a : ZMod n)) ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter, genGcd_zmod_val hs hn a]
    exact ⟨Finset.mem_univ _, hiff.1 a ha⟩
  · intro a₁ ha₁ a₂ ha₂ heq
    have huniq := hiff.2 (a₁ : ZMod n) (by rw [genGcd_zmod_val hs hn]; exact hiff.1 a₁ ha₁)
    exact huniq.unique ⟨ha₁, rfl⟩ ⟨ha₂, heq.symm⟩
  · intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨a, ⟨ha, hax⟩, _⟩ := hiff.2 x hx.2
    exact ⟨a, ha, hax⟩
  · intro a _
    exact hg a (a : ZMod n).val (ZMod.natCast_zmod_val (a : ZMod n)).symm

/-- Every $s$-reduced residue system modulo $n$ ($1 \le s$, $1 \le n$) has cardinality
$\Phi_s(n)$. -/
theorem IsSReducedSystem.card_eq_kleeTotient {s n : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n)
    {S : Finset ℕ} (hS : IsSReducedSystem s n S) :
    S.card = ArithmeticFunction.kleeTotient s n := by
  let hne : NeZero n := ⟨by omega⟩
  have hIcc : IsSReducedSystem s n ((Finset.Icc 1 n).filter (fun m ↦ Nat.genGcd s m n = 1)) :=
    ⟨Finset.Icc 1 n, isCompleteResidueSystem_Icc hn, rfl⟩
  rw [card_eq_zmod_filter_of_isSReducedSystem hs hn hS,
    ← card_eq_zmod_filter_of_isSReducedSystem hs hn hIcc,
    ArithmeticFunction.kleeTotient_apply, ite_eq_right (by omega)]

/-- Summing any $n$-periodic function with values in an additive commutative monoid over an
$s$-reduced residue system modulo $n$ ($1 \le s$, $1 \le n$) coincides with summing over
$\{1 \le m \le n : (m, n)_s = 1\}$. -/
theorem IsSReducedSystem.sum_eq_sum_Icc_of_periodic {R : Type*} [AddCommMonoid R]
    {s n : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n) {S : Finset ℕ} (hS : IsSReducedSystem s n S)
    {g : ℕ → R} (hg : ∀ a b : ℕ, (a : ZMod n) = (b : ZMod n) → g a = g b) :
    ∑ a ∈ S, g a = ∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦ Nat.genGcd s m n = 1), g m := by
  let hne : NeZero n := ⟨by omega⟩
  have hIcc : IsSReducedSystem s n ((Finset.Icc 1 n).filter (fun m ↦ Nat.genGcd s m n = 1)) :=
    ⟨Finset.Icc 1 n, isCompleteResidueSystem_Icc hn, rfl⟩
  rw [sum_eq_zmod_filter_of_isSReducedSystem hs hn hS hg,
    ← sum_eq_zmod_filter_of_isSReducedSystem hs hn hIcc hg]

/-- A finite set $S \subset \mathbb{N}$ is a minimal $s$-reduced residue system modulo $n$ if it
arises from a complete residue system $M \subseteq \{0, \dots, n - 1\}$ modulo $n$. -/
def IsMinimalSReducedSystem (s n : ℕ) (S : Finset ℕ) : Prop :=
  ∃ M : Finset ℕ, M ⊆ Finset.range n ∧ IsCompleteResidueSystem n M ∧
    S = M.filter (fun a ↦ Nat.genGcd s a n = 1)

/-- Definitional expansion of `IsMinimalSReducedSystem`. -/
theorem isMinimalSReducedSystem_def (s n : ℕ) (S : Finset ℕ) :
    IsMinimalSReducedSystem s n S =
      (∃ M : Finset ℕ, M ⊆ Finset.range n ∧ IsCompleteResidueSystem n M ∧
        S = M.filter (fun a ↦ Nat.genGcd s a n = 1)) :=
  rfl

/-- For $1 \le n$, the unique minimal $s$-reduced residue system modulo $n$ is
$\{0 \le a < n : (a, n)_s = 1\}$. -/
theorem isMinimalSReducedSystem_iff_eq_filter_range {s n : ℕ} (hn : 1 ≤ n) (S : Finset ℕ) :
    IsMinimalSReducedSystem s n S ↔ S = (Finset.range n).filter (fun a ↦ Nat.genGcd s a n = 1) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨M, hsub, hM, rfl⟩
    have hcard : (Finset.range n).card ≤ M.card := by
      rw [Finset.card_range, ((isCompleteResidueSystem_iff hn M).mp hM).1]
    rw [Finset.eq_of_subset_of_card_le hsub hcard]
  · rintro rfl
    exact ⟨Finset.range n, Finset.Subset.rfl, isCompleteResidueSystem_range hn, rfl⟩

/-- Every minimal $s$-reduced residue system modulo $n$ is an $s$-reduced residue system modulo
$n$. -/
theorem IsMinimalSReducedSystem.isSReducedSystem {s n : ℕ} {S : Finset ℕ}
    (hS : IsMinimalSReducedSystem s n S) : IsSReducedSystem s n S := by
  rcases hS with ⟨M, _, hM, rfl⟩
  exact ⟨M, hM, rfl⟩

end ResidueSystems

/-! ### Cohen's Partition Lemma for $s$-Reduced Residue Systems -/

section CohenPartition

private lemma exists_fiber_card_eq {s n d : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n) (hd : 0 < d)
    (hdn : d ∣ n) (hpow : ∃ l : ℕ, d = l ^ s) :
    ∃ q : ℕ, ArithmeticFunction.kleeTotient s n = ArithmeticFunction.kleeTotient s d * q ∧
      ∀ x : ZMod d, Nat.genGcd s x.val d = 1 →
        (((Finset.Icc 1 n).filter (fun m ↦ Nat.genGcd s m n = 1)).filter
          (fun m : ℕ ↦ (m : ZMod d) = x)).card = q := by
  have hs0 : s ≠ 0 := by omega
  have hn_ne : n ≠ 0 := by omega
  have hd_ne : d ≠ 0 := by omega
  let hne_n : NeZero n := ⟨hn_ne⟩
  let hne_d : NeZero d := ⟨hd_ne⟩
  rcases hpow with ⟨l, hl⟩
  let n_d := TauCeti.Nat.prodPrimePow n d.primeFactors
  let n' := n / n_d
  have hex : TauCeti.Nat.IsExactDivisor n_d n := TauCeti.Nat.isExactDivisor_prodPrimePow
  have hn_d_ne : n_d ≠ 0 := hex.ne_zero
  let hne_nd : NeZero n_d := ⟨hn_d_ne⟩
  have hn'_ne : n' ≠ 0 := (hex.div hn_ne).ne_zero
  let hne_n' : NeZero n' := ⟨hn'_ne⟩
  have hnd_dvd : n_d ∣ n := hex.dvd
  have hn_mul : n_d * n' = n := Nat.mul_div_cancel' hnd_dvd
  have hd_nd : d ∣ n_d := by
    refine (Nat.factorization_le_iff_dvd hd_ne hn_d_ne).mp (Finsupp.le_def.mpr fun p ↦ ?_)
    rw [TauCeti.Nat.factorization_prodPrimePow]
    split_ifs with hp
    · exact (Nat.factorization_le_iff_dvd hd_ne hn_ne).mpr hdn p
    · rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hp
      omega
  have hgen_iff : ∀ m : ℕ, Nat.genGcd s m n_d = 1 ↔ Nat.genGcd s m d = 1 := by
    intro m
    simp only [Nat.genGcd_eq_one_iff_prime hs]
    refine ⟨fun h p hp ⟨hpm, hpd⟩ ↦ h p hp ⟨hpm, hpd.trans hd_nd⟩,
      fun h p hp ⟨hpm, hpnd⟩ ↦ h p hp ⟨hpm, ?_⟩⟩
    have hpd_mem : p ∈ n_d.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self p hs0).trans hpnd, hn_d_ne⟩
    rw [TauCeti.Nat.primeFactors_prodPrimePow, Finset.mem_inter] at hpd_mem
    have hpd' : p ∣ d := Nat.dvd_of_mem_primeFactors hpd_mem.1
    rw [hl] at hpd' ⊢
    exact pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hpd') s
  have hgen_n_iff : ∀ m : ℕ, Nat.genGcd s m n = 1 ↔ Nat.genGcd s m d = 1 ∧ Nat.genGcd s m n' = 1 :=
    fun m ↦ by rw [← hn_mul, Nat.genGcd_mul_eq_one_iff_of_coprime hs hex.coprime, hgen_iff]
  let e := hex.ringEquivProd
  let π_nd : ZMod n_d →+* ZMod d := ZMod.castHom hd_nd (ZMod d)
  let K : Finset (ZMod n_d) := Finset.univ.filter (fun k : ZMod n_d ↦ π_nd k = 0)
  let R' : Finset (ZMod n') := Finset.univ.filter (fun z : ZMod n' ↦ Nat.genGcd s z.val n' = 1)
  let A : Finset ℕ := (Finset.Icc 1 n).filter (fun m ↦ Nat.genGcd s m n = 1)
  have hfiber : ∀ x : ZMod d, Nat.genGcd s x.val d = 1 →
      (A.filter (fun m : ℕ ↦ (m : ZMod d) = x)).card = K.card * R'.card := by
    intro x hx
    rw [← Finset.card_product]
    refine Finset.card_bij
      (fun m _ ↦ (((m : ℕ) : ZMod n_d) - (x.val : ZMod n_d), ((m : ℕ) : ZMod n'))) ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_filter, Finset.mem_filter] at hm
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, ?_⟩, ⟨Finset.mem_univ _, ?_⟩⟩
      · rw [map_sub, map_natCast, map_natCast, ZMod.natCast_zmod_val, hm.2, sub_self]
      · rw [genGcd_zmod_val hs (Nat.pos_of_ne_zero hn'_ne) m]
        exact ((hgen_n_iff m).mp hm.1.2).2
    · intro m₁ hm₁ m₂ hm₂ heq
      rw [Prod.ext_iff, sub_left_inj] at heq
      have hm₁_icc : m₁ ∈ Finset.Icc 1 n := (Finset.mem_filter.mp (Finset.mem_filter.mp hm₁).1).1
      have hm₂_icc : m₂ ∈ Finset.Icc 1 n := (Finset.mem_filter.mp (Finset.mem_filter.mp hm₂).1).1
      have he_eq : e (m₁ : ZMod n) = e (m₂ : ZMod n) := by
        rw [hex.ringEquivProd_apply, hex.ringEquivProd_apply, map_natCast, map_natCast,
          map_natCast, map_natCast]
        exact Prod.ext heq.1 heq.2
      have hz_eq : (m₁ : ZMod n) = (m₂ : ZMod n) := e.injective he_eq
      exact ((isCompleteResidueSystem_iff hn _).mp (isCompleteResidueSystem_Icc hn)).2
        hm₁_icc hm₂_icc hz_eq
    · rintro ⟨k, z⟩ hkz
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hkz
      let u : ZMod n := e.symm (k + (x.val : ZMod n_d), z)
      obtain ⟨m, ⟨hm_icc, hmu⟩, _⟩ := isCompleteResidueSystem_Icc hn u
      have he_m : e (m : ZMod n) = (k + (x.val : ZMod n_d), z) := by
        rw [hmu, e.apply_symm_apply]
      have hm_nd : (m : ZMod n_d) = k + (x.val : ZMod n_d) := by
        have h1 := congrArg Prod.fst he_m
        rwa [hex.ringEquivProd_apply, map_natCast] at h1
      have hm_n' : (m : ZMod n') = z := by
        have h2 := congrArg Prod.snd he_m
        rwa [hex.ringEquivProd_apply, map_natCast, map_natCast] at h2
      have hm_d : (m : ZMod d) = x := by
        have hπ := congrArg π_nd hm_nd
        rw [map_add, map_natCast, map_natCast, hkz.1.2, zero_add, ZMod.natCast_zmod_val] at hπ
        exact hπ
      have hm_gcd : Nat.genGcd s m n = 1 := by
        rw [hgen_n_iff]
        refine ⟨?_, ?_⟩
        · rw [← genGcd_zmod_val hs hd m, hm_d]
          exact hx
        · rw [← genGcd_zmod_val hs (Nat.pos_of_ne_zero hn'_ne) m, hm_n']
          exact hkz.2.2
      refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm_icc, hm_gcd⟩, hm_d⟩, ?_⟩
      rw [Prod.ext_iff, hm_nd, hm_n', add_sub_cancel_right]
      exact ⟨rfl, rfl⟩
  let R_d : Finset (ZMod d) := Finset.univ.filter (fun x : ZMod d ↦ Nat.genGcd s x.val d = 1)
  have hpart : A.card = ∑ x ∈ R_d, (A.filter (fun m : ℕ ↦ (m : ZMod d) = x)).card := by
    refine Finset.card_eq_sum_card_fiberwise fun m hm ↦ ?_
    rw [Finset.mem_coe, Finset.mem_filter] at hm
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [genGcd_zmod_val hs hd m]
    exact ((hgen_n_iff m).mp hm.2).1
  have hA_card : A.card = ArithmeticFunction.kleeTotient s n := by
    rw [ArithmeticFunction.kleeTotient_apply, ite_eq_right hs0]
  have hIcc_d : IsSReducedSystem s d ((Finset.Icc 1 d).filter (fun m ↦ Nat.genGcd s m d = 1)) :=
    ⟨Finset.Icc 1 d, isCompleteResidueSystem_Icc hd, rfl⟩
  have hRd_card : R_d.card = ArithmeticFunction.kleeTotient s d := by
    rw [← card_eq_zmod_filter_of_isSReducedSystem hs hd hIcc_d,
      ArithmeticFunction.kleeTotient_apply, ite_eq_right hs0]
  refine ⟨K.card * R'.card, ?_, hfiber⟩
  rw [← hA_card, ← hRd_card, hpart, Finset.sum_congr rfl fun x hx ↦
    hfiber x (Finset.mem_filter.mp hx).2, Finset.sum_const, smul_eq_mul]

/-- For any $1 \le s$ and any $s$-th power divisor $d > 0$ of $n$, $\Phi_s(d) \mid \Phi_s(n)$. -/
theorem kleeTotient_dvd_of_pow_dvd {s n d : ℕ} (hs : 1 ≤ s) (hd : 0 < d) (hdn : d ∣ n)
    (hpow : ∃ l : ℕ, d = l ^ s) :
    ArithmeticFunction.kleeTotient s d ∣ ArithmeticFunction.kleeTotient s n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · obtain ⟨q, hmul, _⟩ := exists_fiber_card_eq hs (Nat.pos_of_ne_zero hn0) hd hdn hpow
    exact ⟨q, hmul⟩

/-- Cohen's partition lemma: for $1 \le s$, $1 \le n$, and an $s$-th power divisor $d > 0$ of $n$,
the set $\{1 \le m \le n : (m, n)_s = 1\}$ is the disjoint union of $\Phi_s(n) / \Phi_s(d)$ sets,
each of which is an $s$-reduced residue system modulo $d$. -/
theorem sReduced_partition_of_pow_dvd {s n d : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n) (hd : 0 < d)
    (hdn : d ∣ n) (hpow : ∃ l : ℕ, d = l ^ s) :
    ∃ F : Fin (ArithmeticFunction.kleeTotient s n / ArithmeticFunction.kleeTotient s d) →
        Finset ℕ,
      Set.PairwiseDisjoint
        (Finset.univ :
          Finset (Fin (ArithmeticFunction.kleeTotient s n / ArithmeticFunction.kleeTotient s d)))
        F ∧
      Finset.univ.biUnion F = (Finset.Icc 1 n).filter (fun m ↦ Nat.genGcd s m n = 1) ∧
      ∀ i, IsSReducedSystem s d (F i) := by
  obtain ⟨q, hmul, hfiber⟩ := exists_fiber_card_eq hs hn hd hdn hpow
  have hpos : 0 < ArithmeticFunction.kleeTotient s d := ArithmeticFunction.kleeTotient_pos hs hd
  have hq : ArithmeticFunction.kleeTotient s n / ArithmeticFunction.kleeTotient s d = q := by
    rw [hmul, Nat.mul_div_cancel_left q hpos]
  rw [hq]
  let hne_d : NeZero d := ⟨by omega⟩
  let A : Finset ℕ := (Finset.Icc 1 n).filter (fun m ↦ Nat.genGcd s m n = 1)
  let R_d : Finset (ZMod d) := Finset.univ.filter (fun x : ZMod d ↦ Nat.genGcd s x.val d = 1)
  let fiber : ZMod d → Finset ℕ := fun x ↦ A.filter (fun m : ℕ ↦ (m : ZMod d) = x)
  have hcard : ∀ x : {x : ZMod d // x ∈ R_d}, (fiber x.1).card = q :=
    fun x ↦ hfiber x.1 (Finset.mem_filter.mp x.2).2
  let F : Fin q → Finset ℕ := fun i ↦
    R_d.attach.image fun x ↦ (fiber x.1).orderEmbOfFin (hcard x) i
  refine ⟨F, ?_, ?_, ?_⟩
  · intro i _ j _ hij
    change Disjoint (F i) (F j)
    rw [Finset.disjoint_left]
    intro m hmi hmj
    simp only [F, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hmi hmj
    obtain ⟨x, hx, rfl⟩ := hmi
    obtain ⟨y, hy, heq⟩ := hmj
    have hmx : (fiber x).orderEmbOfFin (hcard ⟨x, hx⟩) i ∈ fiber x :=
      Finset.orderEmbOfFin_mem _ _ _
    have hmy : (fiber y).orderEmbOfFin (hcard ⟨y, hy⟩) j ∈ fiber y :=
      Finset.orderEmbOfFin_mem _ _ _
    have hxy : x = y := by
      rw [← (Finset.mem_filter.mp hmx).2, ← heq, (Finset.mem_filter.mp hmy).2]
    subst hxy
    have hij_eq : i = j := ((fiber x).orderEmbOfFin (hcard ⟨x, hx⟩)).injective heq.symm
    exact hij hij_eq
  · ext m
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, F, Finset.mem_image,
      Finset.mem_attach, Subtype.exists]
    refine ⟨?_, fun hm ↦ ?_⟩
    · rintro ⟨i, x, hx, rfl⟩
      exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ _ _)).1
    · have hmd : Nat.genGcd s m d = 1 := by
        rw [Nat.genGcd_eq_one_iff_prime hs]
        intro p hp ⟨hpm, hpd⟩
        have hm_gcd := (Finset.mem_filter.mp hm).2
        rw [Nat.genGcd_eq_one_iff_prime hs] at hm_gcd
        exact hm_gcd p hp ⟨hpm, hpd.trans hdn⟩
      have hx : (m : ZMod d) ∈ R_d := by
        rw [Finset.mem_filter, genGcd_zmod_val hs hd m]
        exact ⟨Finset.mem_univ _, hmd⟩
      have hm_fib : m ∈ (fiber (m : ZMod d) : Set ℕ) :=
        Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hm, rfl⟩)
      rw [← Finset.range_orderEmbOfFin (fiber (m : ZMod d)) (hcard ⟨(m : ZMod d), hx⟩)] at hm_fib
      obtain ⟨i, hi⟩ := hm_fib
      exact ⟨i, (m : ZMod d), hx, hi⟩
  · intro i
    rw [isSReducedSystem_iff hs hd]
    refine ⟨fun a ha ↦ ?_, fun x hx ↦ ?_⟩
    · simp only [F, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at ha
      obtain ⟨x, hx, rfl⟩ := ha
      have hmem := Finset.orderEmbOfFin_mem (fiber x) (hcard ⟨x, hx⟩) i
      have hgx : Nat.genGcd s x.val d = 1 := (Finset.mem_filter.mp hx).2
      rw [← (Finset.mem_filter.mp hmem).2, genGcd_zmod_val hs hd] at hgx
      exact hgx
    · have hx_mem : x ∈ R_d := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
      refine ⟨(fiber x).orderEmbOfFin (hcard ⟨x, hx_mem⟩) i, ⟨?_, ?_⟩, ?_⟩
      · simp only [F, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        exact ⟨x, hx_mem, rfl⟩
      · exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (fiber x) _ _)).2
      · intro b ⟨hbF, hbx⟩
        simp only [F, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hbF
        obtain ⟨y, hy, rfl⟩ := hbF
        have hby : ((fiber y).orderEmbOfFin (hcard ⟨y, hy⟩) i : ZMod d) = y :=
          (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (fiber y) _ _)).2
        have hxy : x = y := hbx.symm.trans hby
        subst hxy
        rfl

/-- Periodic sum factorization via Cohen's partition: for $1 \le s$, $1 \le n$, an $s$-th power
divisor $d > 0$ of $n$, and any $d$-periodic function $g : \mathbb{N} \to R$,
$\sum_{1 \le m \le n,\, (m, n)_s = 1} g(m) =
(\Phi_s(n) / \Phi_s(d)) \cdot \sum_{1 \le k \le d,\, (k, d)_s = 1} g(k)$. -/
theorem sum_filter_genGcd_eq_mul_sum_of_pow_dvd {R : Type*} [AddCommMonoid R]
    {s n d : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n) (hd : 0 < d) (hdn : d ∣ n)
    (hpow : ∃ l : ℕ, d = l ^ s) {g : ℕ → R}
    (hg : ∀ a b : ℕ, (a : ZMod d) = (b : ZMod d) → g a = g b) :
    ∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦ Nat.genGcd s m n = 1), g m =
      (ArithmeticFunction.kleeTotient s n / ArithmeticFunction.kleeTotient s d) •
        ∑ k ∈ (Finset.Icc 1 d).filter (fun k ↦ Nat.genGcd s k d = 1), g k := by
  obtain ⟨F, hdisj, hunion, hred⟩ := sReduced_partition_of_pow_dvd hs hn hd hdn hpow
  rw [← hunion, Finset.sum_biUnion hdisj]
  have hconst : ∀ i, ∑ m ∈ F i, g m =
      ∑ k ∈ (Finset.Icc 1 d).filter (fun k ↦ Nat.genGcd s k d = 1), g k :=
    fun i ↦ (hred i).sum_eq_sum_Icc_of_periodic hs hd hg
  rw [Finset.sum_congr rfl fun i _ ↦ hconst i, Finset.sum_const, Finset.card_univ, Fintype.card_fin]

end CohenPartition

end Papers.arxiv_2005_12509
