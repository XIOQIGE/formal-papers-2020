module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amir Dahari, Nati Linial, "Hyperpaths", arXiv:2011.09936 (arXiv:2011.09936v1),
https://arxiv.org/abs/2011.09936. Original paper copyright (c) 2020 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2011_09936.NonAcyclic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Asymptotic Criterion Conjecture, Eligible-Parameter Ratios, and Quadratic Non-Acyclic Family

Formalizes Sections 5.1 and 5.2 (Conjecture 5.5, Claim 5.6, and lines 1021–1025)
of Amir Dahari and Nati Linial, *Hyperpaths* (`arXiv:2011.09936v1`), together with counterexample
witnesses and sharp bounds for the small-prime edge cases:

1. **Section 5.1 — Asymptotic criterion conjecture (Conjecture 5.5) & ratio claim (Claim 5.6)**:
   - `Papers.arxiv_2011_09936.HyperpathAsymptoticConjecture`: formal statement of
     Conjecture 5.5.
   - `Papers.arxiv_2011_09936.claim_conjecture_ratio_all_units`: upper bound
     `φ((n - 1)/2) / ((n - 1)/2)` over all `c ∈ (ZMod n)ˣ` (denominator `n - 1`).
   - `Papers.arxiv_2011_09936.eligibleAcyclicRatio_five_eq_one` and
     `Papers.arxiv_2011_09936.eligibleAcyclicRatio_seven_eq_one`: exact counterexamples
     (`1 > 1/2` at `n = 5`, `1 > 2/3` at `n = 7`) when using the eligible-`c` denominator `n - 4`
     from Figure 3, paired with the sharp bound
     `Papers.arxiv_2011_09936.claim_conjecture_ratio_eligible_sharp`.
2. **Section 5.2 — Quadratic family `c^2 + c - 1 = 0` (lines 1021–1025)**:
   - `Papers.arxiv_2011_09936.tildeLeftKernelVec` and
     `Papers.arxiv_2011_09936.not_isHypertree_two_of_sq_add_sub_one_eq_zero`:
     non-acyclicity for prime `n > 5` and `c ∉ {0, ±1, -2}` satisfying `c^2 + c - 1 = 0`,
     illustrated at `n = 11, c = 7` (primitive `c`), alongside the small-prime boundary
     `n = 5, c = 2` (`sec53_small_prime_five_counterexample`, acyclic because `t = 1`).

## Main declarations

- `Papers.arxiv_2011_09936.HyperpathAsymptoticConjecture`,
  `Papers.arxiv_2011_09936.hyperpathAsymptoticConjecture_def`,
  `Papers.arxiv_2011_09936.claim_conjecture_ratio_all_units`,
  `Papers.arxiv_2011_09936.eligibleAcyclicRatio`,
  `Papers.arxiv_2011_09936.eligibleAcyclicRatio_def`,
  `Papers.arxiv_2011_09936.eligibleAcyclicRatio_five_eq_one`,
  `Papers.arxiv_2011_09936.eligibleAcyclicRatio_seven_eq_one`,
  `Papers.arxiv_2011_09936.claim_conjecture_ratio_eligible_sharp`.
- `Papers.arxiv_2011_09936.tildeLeftKernelVec`,
  `Papers.arxiv_2011_09936.tildeLeftKernelVec_def`,
  `Papers.arxiv_2011_09936.tildeLeftKernelVec_ne_zero`,
  `Papers.arxiv_2011_09936.vecMul_reducedSEval_tildeLeftKernelVec_eq_zero`,
  `Papers.arxiv_2011_09936.not_isHypertree_two_of_sq_add_sub_one_eq_zero`,
  `Papers.arxiv_2011_09936.nonAcyclic_sq_add_sub_one_witness11`,
  `Papers.arxiv_2011_09936.sec53_small_prime_five_counterexample`.

## Source correspondence

- `arXiv:2011.09936v1`, Section 5.1 (lines 944–1020): `HyperpathAsymptoticConjecture`,
  `claim_conjecture_ratio_all_units`, `claim_conjecture_ratio_eligible_sharp`.
- `arXiv:2011.09936v1`, Section 5.2 (lines 1021–1025): `tildeLeftKernelVec`,
  `not_isHypertree_two_of_sq_add_sub_one_eq_zero`.

## Formalization Notes

- **Claim 5.6 (lines 998–1000) vs Figure 3 (line 993)**: the bound `φ((n-1)/2)/((n-1)/2)` holds
  over all `c ∈ (ZMod n)ˣ` (`claim_conjecture_ratio_all_units`) but fails at `n = 5` and `n = 7`
  over eligible `c ∈ 𝔽_n^* \ {±1, -2}` (`eligibleAcyclicRatio_five_eq_one`,
  `eligibleAcyclicRatio_seven_eq_one`).
- **Section 5.2 (lines 1023–1024)**: requires `5 < n`, since `n = 5, c = 2` satisfies
  `c^2 + c - 1 = 0` with `c ∉ {0, ±1, -2}` yet is acyclic (`sec53_small_prime_five_counterexample`).
-/

@[expose] public section

open scoped Papers.arxiv_2011_09936 BigOperators Matrix

namespace Papers.arxiv_2011_09936

/-! ### 1. Section 5.1: Conjecture 5.5, Claim 5.6, and eligible-parameter ratios -/

section Section52

/-- **Conjecture 5.5 (`main_extended.tex:965–985`)**:
asymptotically almost every complex `X_{2, n, c}` not excluded by Theorem 5.3 is a
`2`-hyperpath (acyclic):
1. Over primes `n ≡ 1 (mod 4)`, the fraction of primitive `c ∈ (ZMod n)ˣ` (`orderOf c = n - 1`) for
   which `X_{2, n, c}` is a `2`-hyperpath tends to `1` as `n → ∞`.
2. Over primes `n ≡ 3 (mod 4)`, the fraction of `c ∈ (ZMod n)ˣ` with
   `orderOf c = n - 1 ∨ orderOf c = (n - 1) / 2` for which `X_{2, n, c}` is a `2`-hyperpath tends
   to `1` as `n → ∞`. -/
def HyperpathAsymptoticConjecture : Prop :=
  Filter.Tendsto
    (fun n : ℕ ↦
      if hn : n = 0 then (0 : ℝ)
      else
        let _ : NeZero n := ⟨hn⟩
        (Nat.card {c : (ZMod n)ˣ // orderOf c = n - 1 ∧
            (hyperpathComplex 2 n (c : ZMod n)).IsHyperpath 2} : ℝ) /
          (Nat.card {c : (ZMod n)ˣ // orderOf c = n - 1} : ℝ))
    (Filter.atTop ⊓ Filter.principal {n : ℕ | Nat.Prime n ∧ n % 4 = 1})
    (nhds 1) ∧
  Filter.Tendsto
    (fun n : ℕ ↦
      if hn : n = 0 then (0 : ℝ)
      else
        let _ : NeZero n := ⟨hn⟩
        (Nat.card {c : (ZMod n)ˣ //
            (orderOf c = n - 1 ∨ orderOf c = (n - 1) / 2) ∧
            (hyperpathComplex 2 n (c : ZMod n)).IsHyperpath 2} : ℝ) /
          (Nat.card {c : (ZMod n)ˣ //
            orderOf c = n - 1 ∨ orderOf c = (n - 1) / 2} : ℝ))
    (Filter.atTop ⊓ Filter.principal {n : ℕ | Nat.Prime n ∧ n % 4 = 3})
    (nhds 1)

theorem hyperpathAsymptoticConjecture_def :
    HyperpathAsymptoticConjecture ↔
      Filter.Tendsto
        (fun n : ℕ ↦
          if hn : n = 0 then (0 : ℝ)
          else
            let _ : NeZero n := ⟨hn⟩
            (Nat.card {c : (ZMod n)ˣ // orderOf c = n - 1 ∧
                (hyperpathComplex 2 n (c : ZMod n)).IsHyperpath 2} :
                ℝ) /
              (Nat.card {c : (ZMod n)ˣ // orderOf c = n - 1} : ℝ))
        (Filter.atTop ⊓ Filter.principal {n : ℕ | Nat.Prime n ∧ n % 4 = 1})
        (nhds 1) ∧
      Filter.Tendsto
        (fun n : ℕ ↦
          if hn : n = 0 then (0 : ℝ)
          else
            let _ : NeZero n := ⟨hn⟩
            (Nat.card {c : (ZMod n)ˣ //
                (orderOf c = n - 1 ∨ orderOf c = (n - 1) / 2) ∧
                (hyperpathComplex 2 n (c : ZMod n)).IsHyperpath 2} :
                ℝ) /
              (Nat.card {c : (ZMod n)ˣ //
                orderOf c = n - 1 ∨ orderOf c = (n - 1) / 2} : ℝ))
        (Filter.atTop ⊓ Filter.principal {n : ℕ | Nat.Prime n ∧ n % 4 = 3})
        (nhds 1) := Iff.rfl

/-- **Claim 5.6 (lines 998–1017)** over all units `c ∈ (ZMod n)ˣ`:
for every prime `n ≥ 5`, the fraction of `c ∈ (ZMod n)ˣ` (out of `n - 1`) for which `X_{2, n, c}`
is a `2`-hypertree (equivalently a `2`-hyperpath) is at most `φ((n - 1) / 2) / ((n - 1) / 2)`. -/
theorem claim_conjecture_ratio_all_units {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) :
    (Nat.card {c : (ZMod n)ˣ //
        (hyperpathComplex 2 n (c : ZMod n)).IsHypertree 2} : ℚ) /
        (n - 1 : ℕ) ≤
      (((n - 1) / 2).totient : ℚ) / ((n - 1) / 2 : ℕ) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  obtain ⟨m, hm⟩ := (Fact.out : n.Prime).odd_of_ne_two (by omega)
  have hmod : n % 4 = 1 ∨ n % 4 = 3 := by omega
  have hne_bad : ∀ c : (ZMod n)ˣ,
      (hyperpathComplex 2 n (c : ZMod n)).IsHypertree 2 →
      (c : ZMod n) ≠ 1 ∧ (c : ZMod n) ≠ -1 ∧ (c : ZMod n) ≠ -2 := by
    intro c hc
    refine ⟨?_, ?_, ?_⟩
    · intro h1; rw [h1] at hc; exact not_isHypertree_two_of_c_one hn5 hc
    · intro hneg1; rw [hneg1] at hc; exact not_isHypertree_two_of_c_neg_one hn5 hc
    · intro hneg2; rw [hneg2] at hc; exact not_isHypertree_two_of_c_neg_two hn5 hc
  rcases hmod with hmod1 | hmod3
  · rw [← card_orderOf_eq_sub_one_div_eq_totient_half_ratio hmod1]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast Finset.card_le_card (fun c hc ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      obtain ⟨hc1, hc_neg1, hc_neg2⟩ := hne_bad c hc
      by_contra hord
      exact (singularity_property_T c.ne_zero hc1 hc_neg1 hc_neg2
        (Or.inl ⟨hmod1, by rwa [orderOf_units]⟩)).1 hc)
  · rw [← card_orderOf_eq_sub_one_or_half_div_eq_totient_half_ratio hmod3]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast Finset.card_le_card (fun c hc ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      obtain ⟨hc1, hc_neg1, hc_neg2⟩ := hne_bad c hc
      by_contra hord
      push Not at hord
      exact (singularity_property_T c.ne_zero hc1 hc_neg1 hc_neg2
        (Or.inr ⟨hmod3, by rw [orderOf_units]; exact hord.1,
          by rw [orderOf_units]; exact hord.2⟩)).1 hc)

/-- Eligible acyclic ratio from Figure 3 caption
(`main_extended.tex:993`): fraction of eligible parameters `c ∈ 𝔽_n^* \ {±1, -2}`
(denominator `n - 4`) for which `X_{2, n, c}` is a `2`-hyperpath. -/
noncomputable def eligibleAcyclicRatio (n : ℕ) [NeZero n] : ℚ :=
  (Nat.card {c : (ZMod n)ˣ //
      (c : ZMod n) ≠ 1 ∧ (c : ZMod n) ≠ -1 ∧ (c : ZMod n) ≠ -2 ∧
      (hyperpathComplex 2 n (c : ZMod n)).IsHyperpath 2} : ℚ) /
    (n - 4 : ℕ)

theorem eligibleAcyclicRatio_def (n : ℕ) [NeZero n] :
    eligibleAcyclicRatio n =
      (Nat.card {c : (ZMod n)ˣ //
          (c : ZMod n) ≠ 1 ∧ (c : ZMod n) ≠ -1 ∧ (c : ZMod n) ≠ -2 ∧
          (hyperpathComplex 2 n (c : ZMod n)).IsHyperpath 2} : ℚ) /
        (n - 4 : ℕ) := rfl

private instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
private instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

private def dotIntMod (n : ℕ) (a b : ZMod n × ZMod n) : ℤ :=
  if a = b then 1 else if a = (b.2, b.1) then -1 else 0

private lemma orientedEdgeDot_eq_dotIntMod (n : ℕ) (a b : ZMod n × ZMod n) :
    orientedEdgeDot a b = (dotIntMod n a b : ℚ) := by
  rw [orientedEdgeDot_def, dotIntMod]
  split_ifs <;> norm_num

private lemma det_reindex_ne_zero_of_eq {m n : ℕ} (hmn : m = n) {A : Matrix (Fin m) (Fin m) ℂ}
    {B : Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ i j : Fin n, A (i.cast hmn.symm) (j.cast hmn.symm) = B i j)
    (hdet : B.det ≠ 0) : A.det ≠ 0 := by
  have hA : A = Matrix.reindex (finCongr hmn.symm) (finCongr hmn.symm) B := by
    ext i j
    have hij := h (i.cast hmn) (j.cast hmn)
    simpa using hij
  rw [hA, Matrix.det_reindex_self]
  exact hdet

private lemma isHyperpath_two_5_2 :
    (hyperpathComplex 2 5 2).IsHyperpath 2 := by
  let lam : (ZMod 5)ˣ := ZMod.unitOfCoprime 2 (by decide)
  have hlam : orderOf lam = 5 - 1 := by
    rw [← orderOf_units, ZMod.coe_unitOfCoprime, Nat.cast_ofNat]
    rw [orderOf_eq_iff (by decide)]
    refine ⟨by decide, fun m hm1 hm2 ↦ ?_⟩
    interval_cases m <;> decide
  have hc0 : (2 : ZMod 5) ≠ 0 := by decide
  have hc1 : (2 : ZMod 5) ≠ 1 := by decide
  have hcn1 : (2 : ZMod 5) ≠ -1 := by decide
  have hcn2 : (2 : ZMod 5) ≠ -2 := by decide
  rw [isHyperpath_two_iff_isUnit_reducedSMatrix (n := 5) (by decide) hc0 hc1 hcn1 hcn2 hlam]
  have hcol0 : colLeader (n := 5) (by decide) hc0 hcn1 hcn2 hlam ⟨0, by decide⟩ = 0 :=
    colLeader_last (by decide) hc0 hcn1 hcn2 hlam (by decide)
  have hcolZ0 : colLeaderZ (n := 5) (by decide) hc0 hcn1 hcn2 hlam ⟨0, by decide⟩ = 2 := by
    rw [colLeaderZ_last (by decide) hc0 hcn1 hcn2 hlam (by decide)]
    have hinv : (2 : ZMod 5)⁻¹ = 3 := inv_eq_of_mul_eq_one_right (by decide)
    rw [hinv]; decide
  have hmat : reducedSMatrix (n := 5) (by decide) hc0 hcn1 hcn2 hlam = -1 := by
    ext ⟨α, i⟩ ⟨β, j⟩
    fin_cases α; fin_cases β
    rw [reducedSMatrix_apply]
    have hcol0' : colLeader (n := 5) (by decide) hc0 hcn1 hcn2 hlam ⟨0, by omega⟩ = 0 := hcol0
    have hcolZ0' : colLeaderZ (n := 5) (by decide) hc0 hcn1 hcn2 hlam ⟨0, by omega⟩ = 2 := hcolZ0
    have hrow0 : (rowLeader lam ⟨0, by omega⟩ : ZMod 5) = 2 := by
      rw [rowLeader_def, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Nat.cast_ofNat]
      decide
    have hi : ((lam ^ (i : ℕ) : (ZMod 5)ˣ) : ZMod 5) = (2 : ZMod 5) ^ (i : ℕ) := by
      rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Nat.cast_ofNat]
    have hj : ((lam ^ (j : ℕ) : (ZMod 5)ˣ) : ZMod 5) = (2 : ZMod 5) ^ (j : ℕ) := by
      rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Nat.cast_ofNat]
    dsimp only
    rw [hcol0', hcolZ0', hrow0, hi, hj, orientedEdgeDot_eq_dotIntMod, orientedEdgeDot_eq_dotIntMod,
      orientedEdgeDot_eq_dotIntMod, ← Int.cast_sub, ← Int.cast_add]
    have hneg1 : (-1 : Matrix (Fin 1 × Fin 4) (Fin 1 × Fin 4) ℚ) (⟨0, by omega⟩, i)
        (⟨0, by omega⟩, j) = ((if i = j then (-1 : ℤ) else 0 : ℤ) : ℚ) := by
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [hneg1]
    refine congrArg Int.cast ?_
    revert i j
    decide
  rw [hmat]
  exact isUnit_neg_one

/-- **Eligible-ratio counterexample (`n = 5`, Figure 3 & Claim 5.6, lines 993 & 998–1000)**:
for `n = 5`, `c = 2` is the sole eligible parameter in `𝔽_5^* \ {±1, -2}` and `X_{2, 5, 2}` is a
`2`-hyperpath, so `eligibleAcyclicRatio 5 = 1 > φ(2)/2 = 1/2`. -/
theorem eligibleAcyclicRatio_five_eq_one :
    eligibleAcyclicRatio 5 = 1 ∧
      (((5 - 1) / 2).totient : ℚ) / ((5 - 1) / 2 : ℕ) < eligibleAcyclicRatio 5 := by
  classical
  have hset : (Finset.univ.filter (fun c : (ZMod 5)ˣ ↦
      (c : ZMod 5) ≠ 1 ∧ (c : ZMod 5) ≠ -1 ∧ (c : ZMod 5) ≠ -2 ∧
      (hyperpathComplex 2 5 (c : ZMod 5)).IsHyperpath 2)).card = 1 := by
    have hmem : ∀ c : (ZMod 5)ˣ,
        ((c : ZMod 5) ≠ 1 ∧ (c : ZMod 5) ≠ -1 ∧ (c : ZMod 5) ≠ -2 ∧
          (hyperpathComplex 2 5 (c : ZMod 5)).IsHyperpath 2) ↔
          c = ZMod.unitOfCoprime 2 (by decide) := fun c ↦ by
      constructor
      · rintro ⟨h1, hn1, hn2, _⟩
        fin_cases c
        · exact False.elim (h1 (by decide))
        · ext; decide
        · exact False.elim (hn2 (by decide))
        · exact False.elim (hn1 (by decide))
      · rintro rfl
        refine ⟨by decide, by decide, by decide, ?_⟩
        simpa using isHyperpath_two_5_2
    have hfilt : Finset.univ.filter (fun c : (ZMod 5)ˣ ↦
        (c : ZMod 5) ≠ 1 ∧ (c : ZMod 5) ≠ -1 ∧ (c : ZMod 5) ≠ -2 ∧
        (hyperpathComplex 2 5 (c : ZMod 5)).IsHyperpath 2) =
        {ZMod.unitOfCoprime 2 (by decide)} := by
      ext c
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Finset.mem_singleton, hmem c]
    rw [hfilt, Finset.card_singleton]
  have hratio : eligibleAcyclicRatio 5 = 1 := by
    rw [eligibleAcyclicRatio_def, Nat.card_eq_fintype_card, Fintype.card_subtype, hset]
    norm_num
  refine ⟨hratio, ?_⟩
  rw [hratio]
  norm_num

private def spec7_c2 (α β : Fin 2) (i : Fin 6) : ℤ :=
  if α = 0 ∧ β = 0 then (if (i : ℕ) = 0 ∨ (i : ℕ) = 5 then 1 else 0)
  else if α = 0 ∧ β = 1 then (if (i : ℕ) = 0 then -1 else 0)
  else if α = 1 ∧ β = 0 then (if (i : ℕ) = 5 then -1 else 0)
  else 0

private def spec7_c3 (α β : Fin 2) (i : Fin 6) : ℤ :=
  if α = 0 ∧ β = 0 then (if (i : ℕ) = 2 then 1 else 0)
  else if α = 1 ∧ β = 0 then (if (i : ℕ) = 0 then 1 else 0)
  else if α = 1 ∧ β = 1 then (if (i : ℕ) = 0 then -1 else 0)
  else 0

private def spec7_c4 (α β : Fin 2) (i : Fin 6) : ℤ :=
  if α = 0 ∧ β = 0 then (if (i : ℕ) = 0 then 1 else 0)
  else if α = 0 ∧ β = 1 then (if (i : ℕ) = 5 then 1 else 0)
  else if α = 1 ∧ β = 0 then (if (i : ℕ) = 1 then 1 else 0)
  else 0

private lemma isHyperpath_two_7_of_mem {c : ZMod 7} (hc : c = 2 ∨ c = 3 ∨ c = 4) :
    (hyperpathComplex 2 7 c).IsHyperpath 2 := by
  let lam : (ZMod 7)ˣ := ZMod.unitOfCoprime 3 (by decide)
  have hlam : orderOf lam = 7 - 1 := by
    rw [← orderOf_units, ZMod.coe_unitOfCoprime, Nat.cast_ofNat]
    rw [orderOf_eq_iff (by decide)]
    refine ⟨by decide, fun m hm1 hm2 ↦ ?_⟩
    interval_cases m <;> decide
  have hc0 : c ≠ 0 := by rcases hc with rfl | rfl | rfl <;> decide
  have hc1 : c ≠ 1 := by rcases hc with rfl | rfl | rfl <;> decide
  have hcn1 : c ≠ -1 := by rcases hc with rfl | rfl | rfl <;> decide
  have hcn2 : c ≠ -2 := by rcases hc with rfl | rfl | rfl <;> decide
  rw [isHyperpath_two_iff_forall_divisors_det_ne_zero (n := 7) (by decide) hc0 hc1 hcn1 hcn2 hlam]
  intro k hk
  have hω_pow : (Matrix.primRootComplex k) ^ 6 = 1 := by
    have hk_dvd : k ∣ 6 := Nat.dvd_of_mem_divisors hk
    rcases hk_dvd with ⟨m, hm⟩
    rw [hm, pow_mul, Matrix.primRootComplex_pow_self, one_pow]
  have hω_ne : Matrix.primRootComplex k ≠ 0 := Matrix.primRootComplex_ne_zero k
  have hrow : ∀ α : Fin 2, (rowLeader lam (α.cast (by decide)) : ZMod 7) =
      (![3, 2] : Fin 2 → ZMod 7) α := fun α ↦ by
    rw [rowLeader_def, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Nat.cast_ofNat]
    fin_cases α <;> decide
  have hpow3 : ∀ i : Fin 6,
      ((lam ^ ((i.cast (by decide) : Fin (7 - 1)) : ℕ) : (ZMod 7)ˣ) : ZMod 7) =
        (3 : ZMod 7) ^ (i : ℕ) := fun i ↦ by
    rw [Fin.val_cast, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Nat.cast_ofNat]
  rcases hc with rfl | rfl | rfl
  · have hex : excludedLeaderIdx (by decide) hc0 hcn1 hcn2 hlam = ⟨1, by decide⟩ := by
      have hrl := rowLeader_excludedLeaderIdx_eq_or (by decide) hc0 hcn1 hcn2 hlam
      have hinv : ((2 : ZMod 7) + 1)⁻¹ = 5 := inv_eq_of_mul_eq_one_right (by decide)
      have hlt : (excludedLeaderIdx (by decide) hc0 hcn1 hcn2 hlam : ℕ) < 2 :=
        (excludedLeaderIdx (by decide) hc0 hcn1 hcn2 hlam).isLt
      by_cases hv : (excludedLeaderIdx (by decide) hc0 hcn1 hcn2 hlam : ℕ) = 0
      · exfalso
        have h0 : excludedLeaderIdx (by decide) hc0 hcn1 hcn2 hlam = ⟨0, by decide⟩ := Fin.ext hv
        rw [h0] at hrl
        rcases hrl with h | h <;>
          · rw [rowLeader_def, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime,
              Nat.cast_ofNat] at h
            try rw [hinv] at h
            revert h; decide
      · exact Fin.ext (by
          change (excludedLeaderIdx (by decide) hc0 hcn1 hcn2 hlam : ℕ) = 1
          omega)
    have hcol : ∀ β : Fin 2, colLeader (by decide) hc0 hcn1 hcn2 hlam (β.cast (by decide)) =
        (![3, 0] : Fin 2 → ZMod 7) β := fun β ↦ by
      fin_cases β
      · rw [colLeader_def, dite_eq_left_of_eq_true (eq_true (by decide))]
        simp only [hex]
        change (rowLeader lam (Fin.cast _ ((⟨1, by decide⟩ : Fin 2).succAbove ⟨0, by decide⟩)) :
            ZMod 7) = 3
        rw [show (⟨1, by decide⟩ : Fin 2).succAbove ⟨0, by decide⟩ = (0 : Fin 2) from by decide,
          rowLeader_def, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Nat.cast_ofNat]
        decide
      · exact colLeader_last (by decide) hc0 hcn1 hcn2 hlam (by decide)
    have hcolZ : ∀ β : Fin 2, colLeaderZ (by decide) hc0 hcn1 hcn2 hlam (β.cast (by decide)) =
        (![5, 3] : Fin 2 → ZMod 7) β := fun β ↦ by
      have h2inv : (2 : ZMod 7)⁻¹ = 4 := inv_eq_of_mul_eq_one_right (by decide)
      rw [colLeaderZ_def, faceThirdOfOne_def]
      have h0 := hcol β
      rw [h0, h2inv]
      fin_cases β <;> decide
    have hcoeff : ∀ α β : Fin 2, ∀ i : Fin 6,
        reducedSBlockCoeff (by decide) hc0 hcn1 hcn2 hlam (α.cast (by decide))
            (β.cast (by decide)) (i.cast (by decide)) = (spec7_c2 α β i : ℚ) := by
      intro α β i
      rw [reducedSBlockCoeff_apply, hrow α, hcol β, hcolZ β, hpow3 i]
      dsimp only
      rw [orientedEdgeDot_eq_dotIntMod, orientedEdgeDot_eq_dotIntMod,
        orientedEdgeDot_eq_dotIntMod, ← Int.cast_sub, ← Int.cast_add]
      refine congrArg Int.cast ?_
      revert α β i; decide
    let B : Matrix (Fin 2) (Fin 2) ℂ :=
      ![![1 + Matrix.primRootComplex k ^ 5, -1], ![-(Matrix.primRootComplex k ^ 5), 0]]
    refine det_reindex_ne_zero_of_eq (by decide : (7 - 3) / 2 = 2) (B := B) (fun α β ↦ ?_) ?_
    · rw [reducedSEval_apply]
      have hsum : (∑ i : Fin (7 - 1),
            (reducedSBlockCoeff (by decide) hc0 hcn1 hcn2 hlam (α.cast (by decide))
              (β.cast (by decide)) i : ℂ) * (Matrix.primRootComplex k) ^ (i : ℕ)) =
          ∑ i : Fin 6, ((spec7_c2 α β i : ℚ) : ℂ) * (Matrix.primRootComplex k) ^ (i : ℕ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hc' := hcoeff α β (i.cast (by decide))
        change reducedSBlockCoeff (by decide) hc0 hcn1 hcn2 hlam (α.cast (by decide))
            (β.cast (by decide)) i = (spec7_c2 α β (i.cast (by decide)) : ℚ) at hc'
        rw [hc']
        rfl
      rw [hsum, Fin.sum_univ_six]
      fin_cases α <;> fin_cases β <;> simp [B, spec7_c2]
    · rw [Matrix.det_fin_two]
      simp only [B, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_sub, neg_mul,
        neg_neg, one_mul, ne_eq, neg_eq_zero]
      exact pow_ne_zero 5 hω_ne
  · have hex : excludedLeaderIdx (by decide) hc0 hcn1 hcn2 hlam = ⟨0, by decide⟩ := by
      have hrl := rowLeader_excludedLeaderIdx_eq_or (by decide) hc0 hcn1 hcn2 hlam
      have hinv : ((3 : ZMod 7) + 1)⁻¹ = 2 := inv_eq_of_mul_eq_one_right (by decide)
      have hlt : (excludedLeaderIdx (by decide) hc0 hcn1 hcn2 hlam : ℕ) < 2 :=
        (excludedLeaderIdx (by decide) hc0 hcn1 hcn2 hlam).isLt
      by_cases hv : (excludedLeaderIdx (by decide) hc0 hcn1 hcn2 hlam : ℕ) = 0
      · exact Fin.ext hv
      · exfalso
        have h1 : excludedLeaderIdx (by decide) hc0 hcn1 hcn2 hlam = ⟨1, by decide⟩ :=
          Fin.ext (by
            change (excludedLeaderIdx (by decide) hc0 hcn1 hcn2 hlam : ℕ) = 1
            omega)
        rw [h1] at hrl
        rcases hrl with h | h <;>
          · rw [rowLeader_def, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime,
              Nat.cast_ofNat] at h
            try rw [hinv] at h
            revert h; decide
    have hcol : ∀ β : Fin 2, colLeader (by decide) hc0 hcn1 hcn2 hlam (β.cast (by decide)) =
        (![2, 0] : Fin 2 → ZMod 7) β := fun β ↦ by
      fin_cases β
      · rw [colLeader_def, dite_eq_left_of_eq_true (eq_true (by decide))]
        simp only [hex]
        change (rowLeader lam (Fin.cast _ ((⟨0, by decide⟩ : Fin 2).succAbove ⟨0, by decide⟩)) :
            ZMod 7) = 2
        rw [show (⟨0, by decide⟩ : Fin 2).succAbove ⟨0, by decide⟩ = (1 : Fin 2) from by decide,
          rowLeader_def, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Nat.cast_ofNat]
        decide
      · exact colLeader_last (by decide) hc0 hcn1 hcn2 hlam (by decide)
    have hcolZ : ∀ β : Fin 2, colLeaderZ (by decide) hc0 hcn1 hcn2 hlam (β.cast (by decide)) =
        (![6, 2] : Fin 2 → ZMod 7) β := fun β ↦ by
      have h3inv : (3 : ZMod 7)⁻¹ = 5 := inv_eq_of_mul_eq_one_right (by decide)
      rw [colLeaderZ_def, faceThirdOfOne_def]
      have h0 := hcol β
      rw [h0, h3inv]
      fin_cases β <;> decide
    have hcoeff : ∀ α β : Fin 2, ∀ i : Fin 6,
        reducedSBlockCoeff (by decide) hc0 hcn1 hcn2 hlam (α.cast (by decide))
            (β.cast (by decide)) (i.cast (by decide)) = (spec7_c3 α β i : ℚ) := by
      intro α β i
      rw [reducedSBlockCoeff_apply, hrow α, hcol β, hcolZ β, hpow3 i]
      dsimp only
      rw [orientedEdgeDot_eq_dotIntMod, orientedEdgeDot_eq_dotIntMod,
        orientedEdgeDot_eq_dotIntMod, ← Int.cast_sub, ← Int.cast_add]
      refine congrArg Int.cast ?_
      revert α β i; decide
    let B : Matrix (Fin 2) (Fin 2) ℂ := ![![Matrix.primRootComplex k ^ 2, 0], ![1, -1]]
    refine det_reindex_ne_zero_of_eq (by decide : (7 - 3) / 2 = 2) (B := B) (fun α β ↦ ?_) ?_
    · rw [reducedSEval_apply]
      have hsum : (∑ i : Fin (7 - 1),
            (reducedSBlockCoeff (by decide) hc0 hcn1 hcn2 hlam (α.cast (by decide))
              (β.cast (by decide)) i : ℂ) * (Matrix.primRootComplex k) ^ (i : ℕ)) =
          ∑ i : Fin 6, ((spec7_c3 α β i : ℚ) : ℂ) * (Matrix.primRootComplex k) ^ (i : ℕ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hc' := hcoeff α β (i.cast (by decide))
        change reducedSBlockCoeff (by decide) hc0 hcn1 hcn2 hlam (α.cast (by decide))
            (β.cast (by decide)) i = (spec7_c3 α β (i.cast (by decide)) : ℚ) at hc'
        rw [hc']
        rfl
      rw [hsum, Fin.sum_univ_six]
      fin_cases α <;> fin_cases β <;> simp [B, spec7_c3]
    · rw [Matrix.det_fin_two]
      simp only [B, Matrix.cons_val_zero, Matrix.cons_val_one, mul_neg, mul_one,
        sub_zero, ne_eq, neg_eq_zero]
      exact pow_ne_zero 2 hω_ne
  · have hex : excludedLeaderIdx (by decide) hc0 hcn1 hcn2 hlam = ⟨1, by decide⟩ := by
      have hrl := rowLeader_excludedLeaderIdx_eq_or (by decide) hc0 hcn1 hcn2 hlam
      have hinv : ((4 : ZMod 7) + 1)⁻¹ = 3 := inv_eq_of_mul_eq_one_right (by decide)
      have hlt : (excludedLeaderIdx (by decide) hc0 hcn1 hcn2 hlam : ℕ) < 2 :=
        (excludedLeaderIdx (by decide) hc0 hcn1 hcn2 hlam).isLt
      by_cases hv : (excludedLeaderIdx (by decide) hc0 hcn1 hcn2 hlam : ℕ) = 0
      · exfalso
        have h0 : excludedLeaderIdx (by decide) hc0 hcn1 hcn2 hlam = ⟨0, by decide⟩ := Fin.ext hv
        rw [h0] at hrl
        rcases hrl with h | h <;>
          · rw [rowLeader_def, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime,
              Nat.cast_ofNat] at h
            try rw [hinv] at h
            revert h; decide
      · exact Fin.ext (by
          change (excludedLeaderIdx (by decide) hc0 hcn1 hcn2 hlam : ℕ) = 1
          omega)
    have hcol : ∀ β : Fin 2, colLeader (by decide) hc0 hcn1 hcn2 hlam (β.cast (by decide)) =
        (![3, 0] : Fin 2 → ZMod 7) β := fun β ↦ by
      fin_cases β
      · rw [colLeader_def, dite_eq_left_of_eq_true (eq_true (by decide))]
        simp only [hex]
        change (rowLeader lam (Fin.cast _ ((⟨1, by decide⟩ : Fin 2).succAbove ⟨0, by decide⟩)) :
            ZMod 7) = 3
        rw [show (⟨1, by decide⟩ : Fin 2).succAbove ⟨0, by decide⟩ = (0 : Fin 2) from by decide,
          rowLeader_def, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Nat.cast_ofNat]
        decide
      · exact colLeader_last (by decide) hc0 hcn1 hcn2 hlam (by decide)
    have hcolZ : ∀ β : Fin 2, colLeaderZ (by decide) hc0 hcn1 hcn2 hlam (β.cast (by decide)) =
        (![6, 5] : Fin 2 → ZMod 7) β := fun β ↦ by
      have h4inv : (4 : ZMod 7)⁻¹ = 2 := inv_eq_of_mul_eq_one_right (by decide)
      rw [colLeaderZ_def, faceThirdOfOne_def]
      have h0 := hcol β
      rw [h0, h4inv]
      fin_cases β <;> decide
    have hcoeff : ∀ α β : Fin 2, ∀ i : Fin 6,
        reducedSBlockCoeff (by decide) hc0 hcn1 hcn2 hlam (α.cast (by decide))
            (β.cast (by decide)) (i.cast (by decide)) = (spec7_c4 α β i : ℚ) := by
      intro α β i
      rw [reducedSBlockCoeff_apply, hrow α, hcol β, hcolZ β, hpow3 i]
      dsimp only
      rw [orientedEdgeDot_eq_dotIntMod, orientedEdgeDot_eq_dotIntMod,
        orientedEdgeDot_eq_dotIntMod, ← Int.cast_sub, ← Int.cast_add]
      refine congrArg Int.cast ?_
      revert α β i; decide
    let B : Matrix (Fin 2) (Fin 2) ℂ :=
      ![![1, Matrix.primRootComplex k ^ 5], ![Matrix.primRootComplex k, 0]]
    refine det_reindex_ne_zero_of_eq (by decide : (7 - 3) / 2 = 2) (B := B) (fun α β ↦ ?_) ?_
    · rw [reducedSEval_apply]
      have hsum : (∑ i : Fin (7 - 1),
            (reducedSBlockCoeff (by decide) hc0 hcn1 hcn2 hlam (α.cast (by decide))
              (β.cast (by decide)) i : ℂ) * (Matrix.primRootComplex k) ^ (i : ℕ)) =
          ∑ i : Fin 6, ((spec7_c4 α β i : ℚ) : ℂ) * (Matrix.primRootComplex k) ^ (i : ℕ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hc' := hcoeff α β (i.cast (by decide))
        change reducedSBlockCoeff (by decide) hc0 hcn1 hcn2 hlam (α.cast (by decide))
            (β.cast (by decide)) i = (spec7_c4 α β (i.cast (by decide)) : ℚ) at hc'
        rw [hc']
        rfl
      rw [hsum, Fin.sum_univ_six]
      fin_cases α <;> fin_cases β <;> simp [B, spec7_c4]
    · rw [Matrix.det_fin_two]
      simp only [B, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_sub]
      have hmul : Matrix.primRootComplex k ^ 5 * Matrix.primRootComplex k = 1 := by
        rw [← pow_succ, hω_pow]
      rw [hmul]
      norm_num

/-- **Eligible-ratio counterexample (`n = 7`, Figure 3 & Claim 5.6, lines 993 & 998–1000)**:
for `n = 7`, all `3` eligible parameters `c ∈ {2, 3, 4} = 𝔽_7^* \ {±1, -2}` yield `2`-hyperpaths,
so `eligibleAcyclicRatio 7 = 1 > φ(3)/3 = 2/3`. -/
theorem eligibleAcyclicRatio_seven_eq_one :
    eligibleAcyclicRatio 7 = 1 ∧
      (((7 - 1) / 2).totient : ℚ) / ((7 - 1) / 2 : ℕ) < eligibleAcyclicRatio 7 := by
  classical
  have hset : (Finset.univ.filter (fun c : (ZMod 7)ˣ ↦
      (c : ZMod 7) ≠ 1 ∧ (c : ZMod 7) ≠ -1 ∧ (c : ZMod 7) ≠ -2 ∧
      (hyperpathComplex 2 7 (c : ZMod 7)).IsHyperpath 2)).card = 3 := by
    have hmem : ∀ c : (ZMod 7)ˣ,
        ((c : ZMod 7) ≠ 1 ∧ (c : ZMod 7) ≠ -1 ∧ (c : ZMod 7) ≠ -2 ∧
          (hyperpathComplex 2 7 (c : ZMod 7)).IsHyperpath 2) ↔
          (c : ZMod 7) = 2 ∨ (c : ZMod 7) = 3 ∨ (c : ZMod 7) = 4 := fun c ↦ by
      constructor
      · rintro ⟨h1, hn1, hn2, _⟩
        fin_cases c
        · exact False.elim (h1 (by decide))
        · exact Or.inl (by decide)
        · exact Or.inr (Or.inl (by decide))
        · exact Or.inr (Or.inr (by decide))
        · exact False.elim (hn2 (by decide))
        · exact False.elim (hn1 (by decide))
      · intro hc
        refine ⟨?_, ?_, ?_, isHyperpath_two_7_of_mem hc⟩
        · rcases hc with h | h | h <;> rw [h] <;> decide
        · rcases hc with h | h | h <;> rw [h] <;> decide
        · rcases hc with h | h | h <;> rw [h] <;> decide
    have hfilt : Finset.univ.filter (fun c : (ZMod 7)ˣ ↦
        (c : ZMod 7) ≠ 1 ∧ (c : ZMod 7) ≠ -1 ∧ (c : ZMod 7) ≠ -2 ∧
        (hyperpathComplex 2 7 (c : ZMod 7)).IsHyperpath 2) =
        {ZMod.unitOfCoprime 2 (by decide), ZMod.unitOfCoprime 3 (by decide),
          ZMod.unitOfCoprime 4 (by decide)} := by
      ext c
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, hmem c]
      constructor
      · rintro (h | h | h)
        · left; ext; rw [h]; decide
        · right; left; ext; rw [h]; decide
        · right; right; ext; rw [h]; decide
      · rintro (rfl | rfl | rfl)
        · left; decide
        · right; left; decide
        · right; right; decide
    rw [hfilt, Finset.card_insert_of_notMem (by decide), Finset.card_pair (by decide)]
  have hratio : eligibleAcyclicRatio 7 = 1 := by
    rw [eligibleAcyclicRatio_def, Nat.card_eq_fintype_card, Fintype.card_subtype, hset]
    norm_num
  refine ⟨hratio, ?_⟩
  rw [hratio, show (7 - 1) / 2 = 3 from rfl, Nat.totient_prime Nat.prime_three]
  norm_num

/-- **Sharp eligible-ratio bound (Claim 5.6 over eligible parameters)**:
for every prime `n ≥ 5`, `eligibleAcyclicRatio n` is bounded above by the exact fraction of
eligible parameters `c ∈ 𝔽_n^* \ {±1, -2}` not excluded by Theorem 5.3,
and hence by `((n - 1) / (n - 4)) * (φ((n - 1) / 2) / ((n - 1) / 2))`. -/
theorem claim_conjecture_ratio_eligible_sharp {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) :
    eligibleAcyclicRatio n ≤
      (Nat.card {c : (ZMod n)ˣ //
          (c : ZMod n) ≠ 1 ∧ (c : ZMod n) ≠ -1 ∧ (c : ZMod n) ≠ -2 ∧
          (n % 4 = 1 → orderOf c = n - 1) ∧
          (n % 4 = 3 → orderOf c = n - 1 ∨ orderOf c = (n - 1) / 2)} : ℚ) /
        (n - 4 : ℕ) ∧
      eligibleAcyclicRatio n ≤
        ((n - 1 : ℚ) / (n - 4 : ℕ)) * ((((n - 1) / 2).totient : ℚ) / ((n - 1) / 2 : ℕ)) := by
  classical
  have hsub : (Finset.univ.filter (fun c : (ZMod n)ˣ ↦
        (c : ZMod n) ≠ 1 ∧ (c : ZMod n) ≠ -1 ∧ (c : ZMod n) ≠ -2 ∧
        (hyperpathComplex 2 n (c : ZMod n)).IsHyperpath 2)).card ≤
      (Finset.univ.filter (fun c : (ZMod n)ˣ ↦
        (c : ZMod n) ≠ 1 ∧ (c : ZMod n) ≠ -1 ∧ (c : ZMod n) ≠ -2 ∧
        (n % 4 = 1 → orderOf c = n - 1) ∧
        (n % 4 = 3 → orderOf c = n - 1 ∨ orderOf c = (n - 1) / 2))).card := by
    refine Finset.card_le_card fun c hc ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    rcases hc with ⟨hc1, hcn1, hcn2, hhp⟩
    refine ⟨hc1, hcn1, hcn2, ?_, ?_⟩
    · intro h1
      by_contra hord
      exact (singularity_property_T c.ne_zero hc1 hcn1 hcn2
        (Or.inl ⟨h1, by rwa [orderOf_units]⟩)).2 hhp
    · intro h3
      by_contra hord
      push Not at hord
      exact (singularity_property_T c.ne_zero hc1 hcn1 hcn2
        (Or.inr ⟨h3, by rw [orderOf_units]; exact hord.1,
          by rw [orderOf_units]; exact hord.2⟩)).2 hhp
  have h1 : eligibleAcyclicRatio n ≤
      (Nat.card {c : (ZMod n)ˣ //
          (c : ZMod n) ≠ 1 ∧ (c : ZMod n) ≠ -1 ∧ (c : ZMod n) ≠ -2 ∧
          (n % 4 = 1 → orderOf c = n - 1) ∧
          (n % 4 = 3 → orderOf c = n - 1 ∨ orderOf c = (n - 1) / 2)} : ℚ) /
        (n - 4 : ℕ) := by
    rw [eligibleAcyclicRatio_def, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hsub) (by positivity)
  have h2 : eligibleAcyclicRatio n ≤
      ((n - 1 : ℚ) / (n - 4 : ℕ)) * ((((n - 1) / 2).totient : ℚ) / ((n - 1) / 2 : ℕ)) := by
    have hn4_pos : (0 : ℚ) < (n - 4 : ℕ) := by exact_mod_cast (by omega : 0 < n - 4)
    have hn1_pos : (0 : ℚ) < (n - 1 : ℕ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hmul : ((Finset.univ.filter (fun c : (ZMod n)ˣ ↦
          (c : ZMod n) ≠ 1 ∧ (c : ZMod n) ≠ -1 ∧ (c : ZMod n) ≠ -2 ∧
          (hyperpathComplex 2 n (c : ZMod n)).IsHyperpath 2)).card :
          ℚ) ≤
        ((Finset.univ.filter (fun c : (ZMod n)ˣ ↦
          (hyperpathComplex 2 n (c : ZMod n)).IsHypertree 2)).card :
          ℚ) := by
      exact_mod_cast Finset.card_le_card fun c hc ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        exact hc.2.2.2.isHypertree
    have hbound := claim_conjecture_ratio_all_units hn5
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hbound
    have hbound' := (div_le_div_of_nonneg_right hmul hn1_pos.le).trans hbound
    rw [eligibleAcyclicRatio_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
    calc ((Finset.univ.filter (fun c : (ZMod n)ˣ ↦
              (c : ZMod n) ≠ 1 ∧ (c : ZMod n) ≠ -1 ∧ (c : ZMod n) ≠ -2 ∧
              (hyperpathComplex 2 n (c : ZMod n)).IsHyperpath 2)).card :
              ℚ) /
            (n - 4 : ℕ)
        = ((n - 1 : ℕ) : ℚ) / (n - 4 : ℕ) *
            (((Finset.univ.filter (fun c : (ZMod n)ˣ ↦
              (c : ZMod n) ≠ 1 ∧ (c : ZMod n) ≠ -1 ∧ (c : ZMod n) ≠ -2 ∧
              (hyperpathComplex 2 n (c : ZMod n)).IsHyperpath 2)).card :
              ℚ) /
              (n - 1 : ℕ)) := by
          field_simp [hn4_pos.ne', hn1_pos.ne']
      _ ≤ ((n - 1 : ℕ) : ℚ) / (n - 4 : ℕ) *
            ((((n - 1) / 2).totient : ℚ) / ((n - 1) / 2 : ℕ)) := by
          exact mul_le_mul_of_nonneg_left hbound' (by positivity)
      _ = ((n - 1 : ℚ) / (n - 4 : ℕ)) *
            ((((n - 1) / 2).totient : ℚ) / ((n - 1) / 2 : ℕ)) := by
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  exact ⟨h1, h2⟩

end Section52

/-! ### 2. Section 5.2: The quadratic family `c^2 + c - 1 = 0` (lines 1021–1025) -/

section Section53

/-- Modified left kernel vector `\tilde{v}_{n, (n - 1)/2}` of Section 5.2
(`main_extended.tex:1024`), agreeing with `leftKernelVec hlam ((n - 1) / 2)` everywhere except at
`excludedLeaderIdx` (the row for `{-c - 1, -c}`), where it is set to `0`. -/
noncomputable def tildeLeftKernelVec {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2) {lam : (ZMod n)ˣ}
    (hlam : orderOf lam = n - 1) : Fin ((n - 3) / 2) → ℂ :=
  fun α ↦
    if α = excludedLeaderIdx hn5 hc0 hc_neg1 hc_neg2 hlam then 0
    else leftKernelVec hlam ((n - 1) / 2) α

theorem tildeLeftKernelVec_def {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2) {lam : (ZMod n)ˣ}
    (hlam : orderOf lam = n - 1) :
    tildeLeftKernelVec hn5 hc0 hc_neg1 hc_neg2 hlam =
      fun α ↦
        if α = excludedLeaderIdx hn5 hc0 hc_neg1 hc_neg2 hlam then 0
        else leftKernelVec hlam ((n - 1) / 2) α := rfl

/-- For prime `n > 5` (`(n - 3) / 2 ≥ 2`), `tildeLeftKernelVec` is nonzero. -/
theorem tildeLeftKernelVec_ne_zero {n : ℕ} [Fact n.Prime] (hn5 : 5 < n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2) {lam : (ZMod n)ˣ}
    (hlam : orderOf lam = n - 1) :
    tildeLeftKernelVec (by omega) hc0 hc_neg1 hc_neg2 hlam ≠ 0 := by
  have hodd : Odd n := (Fact.out : n.Prime).odd_of_ne_two (by omega)
  obtain ⟨m, rfl⟩ := hodd
  have hm3 : 3 ≤ m := by omega
  have ht2 : 2 ≤ (2 * m + 1 - 3) / 2 := by omega
  let α₀ : Fin ((2 * m + 1 - 3) / 2) :=
    if excludedLeaderIdx (by omega) hc0 hc_neg1 hc_neg2 hlam = ⟨0, by omega⟩ then
      ⟨1, by omega⟩
    else ⟨0, by omega⟩
  have hne : α₀ ≠ excludedLeaderIdx (by omega) hc0 hc_neg1 hc_neg2 hlam := by
    dsimp only [α₀]
    split_ifs with h
    · rw [h]; intro heq; exact absurd (congrArg Fin.val heq) (by simp)
    · exact Ne.symm h
  intro h0
  have he : tildeLeftKernelVec (by omega) hc0 hc_neg1 hc_neg2 hlam α₀ = 0 := congrFun h0 α₀
  rw [tildeLeftKernelVec_def] at he
  dsimp only at he
  rw [ite_eq_right hne, leftKernelVec_apply, dlog_rowLeader, sub_eq_zero] at he
  have hprim : IsPrimitiveRoot (Matrix.primRootComplex ((2 * m + 1 - 1) / 2))
      ((2 * m + 1 - 1) / 2) :=
    Matrix.isPrimitiveRoot_primRootComplex (by omega)
  have hdvd : (2 * m + 1 - 1) / 2 ∣ ((α₀ : ℕ) + 1) :=
    hprim.dvd_of_pow_eq_one ((α₀ : ℕ) + 1) he.symm
  have hle := Nat.le_of_dvd (by omega) hdvd
  have hlt : (α₀ : ℕ) + 1 < (2 * m + 1 - 1) / 2 := by omega
  omega

/-- **Section 5.2 left-kernel verification**: when `c^2 + c - 1 = 0`,
`\tilde{v}_{n, (n-1)/2} · \underline{S}_{n, c}(ω_{(n-1)/2}) = 0`. -/
theorem vecMul_reducedSEval_tildeLeftKernelVec_eq_zero {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n)
    {c : ZMod n} (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2)
    (hquad : c ^ 2 + c - 1 = 0) {lam : (ZMod n)ˣ} (hlam : orderOf lam = n - 1) :
    tildeLeftKernelVec hn5 hc0 hc_neg1 hc_neg2 hlam ᵥ*
        reducedSEval hn5 hc0 hc_neg1 hc_neg2 hlam
          (Matrix.primRootComplex ((n - 1) / 2)) = 0 := by
  set α_bad := excludedLeaderIdx hn5 hc0 hc_neg1 hc_neg2 hlam
  set x_bad : ZMod n := (rowLeader lam α_bad : ZMod n)
  have hx_bad_or : x_bad = -c ∨ x_bad = -c - 1 := by
    rcases rowLeader_excludedLeaderIdx_eq_or hn5 hc0 hc_neg1 hc_neg2 hlam with h | h
    · left
      have hc1 : c + 1 ≠ 0 := fun e ↦ hc_neg1 (by linear_combination e)
      have hmul : (c + 1) * (-c) = -1 := by linear_combination -hquad
      have hinv : -(c + 1 : ZMod n)⁻¹ = -c := by
        apply eq_neg_of_add_eq_zero_left
        calc -(c + 1 : ZMod n)⁻¹ + c = -((c + 1)⁻¹ - c) := by ring
          _ = -((c + 1)⁻¹ * (1 - (c + 1) * c)) := by
              rw [mul_sub, mul_one, ← mul_assoc, inv_mul_cancel₀ hc1, one_mul]
          _ = -((c + 1)⁻¹ * (-(c ^ 2 + c - 1))) := by ring_nf
          _ = 0 := by rw [hquad, neg_zero, mul_zero, neg_zero]
      exact h.trans hinv
    · exact Or.inr h
  have hbad_pair : ∀ u : ZMod n,
      u = x_bad ∨ u = x_bad⁻¹ ↔ u = -c ∨ u = -c - 1 := fun u ↦ by
    have hinv1 : (-c : ZMod n)⁻¹ = -c - 1 := by
      apply inv_eq_of_mul_eq_one_left
      linear_combination hquad
    have hinv2 : (-c - 1 : ZMod n)⁻¹ = -c := by
      apply inv_eq_of_mul_eq_one_left
      linear_combination hquad
    rcases hx_bad_or with h | h <;> rw [h]
    · rw [hinv1]
    · rw [hinv2, or_comm]
  set ω := Matrix.primRootComplex ((n - 1) / 2)
  have hω_pow : ω ^ (n - 1) = 1 := by
    rw [← two_mul_half_sub_one hn5, pow_mul', Matrix.primRootComplex_pow_self, one_pow]
  ext β
  simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
  by_cases hlast : (β : ℕ) + 1 = (n - 3) / 2
  · refine Finset.sum_eq_zero fun α _ ↦ ?_
    by_cases hα : α = α_bad
    · have hα' : α = excludedLeaderIdx hn5 hc0 hc_neg1 hc_neg2 hlam := hα
      rw [tildeLeftKernelVec_def]
      dsimp only
      rw [ite_eq_left hα', zero_mul]
    · have h1 : blockTerm1Eval hn5 hc0 hc_neg1 hc_neg2 hlam ω α β = 0 :=
        blockTerm1Eval_last_eq_zero hn5 hc0 hc_neg1 hc_neg2 hlam ω α β hlast
      have h3 : blockTerm3Eval hn5 hc0 hc_neg1 hc_neg2 hlam ω α β = 0 :=
        blockTerm3Eval_last_eq_zero hn5 hc0 hc_neg1 hc_neg2 hlam ω α β hlast
      have hz_eq : colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β = -c - 1 := by
        rw [colLeaderZ_last hn5 hc0 hc_neg1 hc_neg2 hlam hlast]
        have hmul : c * (-c - 1) = -1 := by linear_combination -hquad
        apply mul_left_cancel₀ hc0
        rw [mul_neg, mul_inv_cancel₀ hc0, hmul]
      have hz_ne1 : colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β ≠ (rowLeader lam α : ZMod n) := by
        intro heq
        rw [hz_eq] at heq
        have hor := (hbad_pair (rowLeader lam α : ZMod n)).mpr (Or.inr heq.symm)
        rcases hor with h | h
        · exact hα (rowLeader_injective hlam (Units.ext h))
        · exact rowLeader_ne_inv hn5 hlam α α_bad
            (Units.ext (h.trans (Units.val_inv_eq_inv_val _).symm))
      have hz_ne2 :
          colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β ≠ (rowLeader lam α : ZMod n)⁻¹ := by
        intro heq
        rw [hz_eq] at heq
        have hor := (hbad_pair (rowLeader lam α : ZMod n)⁻¹).mpr (Or.inr heq.symm)
        rcases hor with h | h
        · exact rowLeader_ne_inv hn5 hlam α_bad α
            (Units.ext (h.symm.trans (Units.val_inv_eq_inv_val _).symm))
        · have hu : (rowLeader lam α)⁻¹ = (rowLeader lam α_bad)⁻¹ :=
            Units.ext (by rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, h])
          exact hα (rowLeader_injective hlam (inv_injective hu))
      have h2 : blockTerm2Eval hn5 hc0 hc_neg1 hc_neg2 hlam ω α β = 0 := by
        rw [blockTerm2Eval_eq, ite_eq_right hz_ne1, ite_eq_right hz_ne2]
      rw [reducedSEval_eq_sum_three, h1, h2, h3, add_zero, add_zero, mul_zero]
  · have hy_lt : (β : ℕ) + 1 < (n - 3) / 2 := by omega
    set y := colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β
    set z := colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β
    have hy_not_bad : y ≠ -c ∧ y ≠ -c - 1 := by
      have hbad := colLeader_ne_bad hn5 hc0 hc_neg1 hc_neg2 hlam β
      have hc1 : c + 1 ≠ 0 := fun e ↦ hc_neg1 (by linear_combination e)
      have hinv : -(c + 1 : ZMod n)⁻¹ = -c := by
        apply eq_neg_of_add_eq_zero_left
        calc -(c + 1 : ZMod n)⁻¹ + c = -((c + 1)⁻¹ - c) := by ring
          _ = -((c + 1)⁻¹ * (1 - (c + 1) * c)) := by
              rw [mul_sub, mul_one, ← mul_assoc, inv_mul_cancel₀ hc1, one_mul]
          _ = -((c + 1)⁻¹ * (-(c ^ 2 + c - 1))) := by ring_nf
          _ = 0 := by rw [hquad, neg_zero, mul_zero, neg_zero]
      exact ⟨hinv ▸ hbad.2, hbad.1⟩
    have hy0 : y ≠ 0 := by
      intro h0
      exact hlast ((colLeader_eq_zero_iff hn5 hc0 hc_neg1 hc_neg2 hlam β).mp h0)
    have hz_add : 1 + y + c * z = 0 := mul_faceThirdOfOne_add hc0 y
    have hz_not_bad : z ≠ -c ∧ z ≠ -c - 1 := by
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have hy_eq : y = -c := by linear_combination hz_add + hquad - c * h
        exact hy_not_bad.1 hy_eq
      · have hy_eq : y = 0 := by
          have h1 : 1 + y + c * (-c - 1) = 0 := h ▸ hz_add
          linear_combination h1 + hquad
        exact hy0 hy_eq
    have hzy_not_bad : z * y⁻¹ ≠ -c ∧ z * y⁻¹ ≠ -c - 1 := by
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have hzy : z = -c * y := by
          calc z = (z * y⁻¹) * y := by rw [mul_assoc, inv_mul_cancel₀ hy0, mul_one]
            _ = (-c) * y := by rw [h]
        have h1c : 1 + c * y = 0 := by
          have h1 : 1 + y + c * (-c * y) = 0 := hzy ▸ hz_add
          linear_combination h1 + y * hquad
        have hy_eq : y = -c - 1 := by
          have hmul : -c - 1 = -c⁻¹ := by
            apply mul_left_cancel₀ hc0
            rw [mul_neg, mul_inv_cancel₀ hc0]
            linear_combination -hquad
          rw [hmul]
          apply mul_left_cancel₀ hc0
          rw [mul_neg, mul_inv_cancel₀ hc0]
          linear_combination h1c
        exact hy_not_bad.2 hy_eq
      · have hzy : z = (-c - 1) * y := by
          calc z = (z * y⁻¹) * y := by rw [mul_assoc, inv_mul_cancel₀ hy0, mul_one]
            _ = (-c - 1) * y := by rw [h]
        have h10 : (1 : ZMod n) = 0 := by
          have h1 : 1 + y + c * ((-c - 1) * y) = 0 := hzy ▸ hz_add
          linear_combination h1 + y * hquad
        exact one_ne_zero h10
    have hbad_row_zero : reducedSEval hn5 hc0 hc_neg1 hc_neg2 hlam ω α_bad β = 0 := by
      rw [reducedSEval_eq_sum_three,
        blockTerm1Eval_eq_of_pow_eq_one hn5 hc0 hc_neg1 hc_neg2 hlam hω_pow,
        blockTerm2Eval_eq_of_pow_eq_one hn5 hc0 hc_neg1 hc_neg2 hlam hω_pow,
        blockTerm3Eval_eq, dite_eq_right_of_eq_false (eq_false hy0)]
      have hb1 : y ≠ x_bad ∧ y ≠ x_bad⁻¹ := by
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · rcases (hbad_pair y).mp (Or.inl h) with h' | h'
          · exact hy_not_bad.1 h'
          · exact hy_not_bad.2 h'
        · rcases (hbad_pair y).mp (Or.inr h) with h' | h'
          · exact hy_not_bad.1 h'
          · exact hy_not_bad.2 h'
      have hb2 : z ≠ x_bad ∧ z ≠ x_bad⁻¹ := by
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · rcases (hbad_pair z).mp (Or.inl h) with h' | h'
          · exact hz_not_bad.1 h'
          · exact hz_not_bad.2 h'
        · rcases (hbad_pair z).mp (Or.inr h) with h' | h'
          · exact hz_not_bad.1 h'
          · exact hz_not_bad.2 h'
      have hb3 : z * y⁻¹ ≠ x_bad ∧ z * y⁻¹ ≠ x_bad⁻¹ := by
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · rcases (hbad_pair (z * y⁻¹)).mp (Or.inl h) with h' | h'
          · exact hzy_not_bad.1 h'
          · exact hzy_not_bad.2 h'
        · rcases (hbad_pair (z * y⁻¹)).mp (Or.inr h) with h' | h'
          · exact hzy_not_bad.1 h'
          · exact hzy_not_bad.2 h'
      rw [ite_eq_right hb1.1, ite_eq_right hb1.2, ite_eq_right hb2.1, ite_eq_right hb2.2,
        ite_eq_right hb3.1, ite_eq_right hb3.2, zero_add, zero_add]
    have hsum_eq :
        (∑ α : Fin ((n - 3) / 2),
          tildeLeftKernelVec hn5 hc0 hc_neg1 hc_neg2 hlam α *
            reducedSEval hn5 hc0 hc_neg1 hc_neg2 hlam ω α β) =
          ∑ α : Fin ((n - 3) / 2),
            leftKernelVec hlam ((n - 1) / 2) α *
              reducedSEval hn5 hc0 hc_neg1 hc_neg2 hlam ω α β := by
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [tildeLeftKernelVec_def]
      dsimp only
      split_ifs with hα
      · rw [hα, hbad_row_zero, zero_mul, mul_zero]
      · rfl
    rw [hsum_eq]
    simp_rw [reducedSEval_eq_sum_three, mul_add, Finset.sum_add_distrib]
    obtain ⟨h1, h2, h3⟩ :=
      lemma_different_cases_are_equal hn5 hc0 hc_neg1 hc_neg2 hlam (dvd_refl ((n - 1) / 2)) β
    rw [h1, h2, h3, dite_eq_right_of_eq_false (eq_false hy0),
      dite_eq_right_of_eq_false (eq_false hy0)]
    ring

/-- **Section 5.2 non-acyclicity theorem (`main_extended.tex:1023–1024`)**:
for any prime `n > 5` and `c ∉ {0, 1, -1, -2}` satisfying `c^2 + c - 1 = 0` in `ZMod n`,
`X_{2, n, c}` is neither a `2`-hypertree nor a `2`-hyperpath. -/
theorem not_isHypertree_two_of_sq_add_sub_one_eq_zero {n : ℕ} [Fact n.Prime] (hn5 : 5 < n)
    {c : ZMod n} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2)
    (hquad : c ^ 2 + c - 1 = 0) :
    ¬ (hyperpathComplex 2 n c).IsHypertree 2 ∧
      ¬ (hyperpathComplex 2 n c).IsHyperpath 2 := by
  obtain ⟨lam, hlam⟩ := exists_generator_zmod_units (n := n)
  set k := (n - 1) / 2
  have hk_dvd : k ∣ n - 1 := ⟨2, by rw [mul_comm]; exact (two_mul_half_sub_one hn5.le).symm⟩
  have hk_mem : k ∈ (n - 1).divisors := Nat.mem_divisors.mpr ⟨hk_dvd, by omega⟩
  have hvecMul := vecMul_reducedSEval_tildeLeftKernelVec_eq_zero hn5.le hc0 hc_neg1 hc_neg2
    hquad hlam
  have hne0 := tildeLeftKernelVec_ne_zero hn5 hc0 hc_neg1 hc_neg2 hlam (lam := lam)
  have hdet0 :
      (reducedSEval hn5.le hc0 hc_neg1 hc_neg2 hlam (Matrix.primRootComplex k)).det = 0 := by
    rw [← Matrix.det_transpose]
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hne0, ?_⟩
    rw [Matrix.mulVec_transpose]
    exact hvecMul
  exact not_isHypertree_two_of_det_reducedSEval_eq_zero hn5.le hc0 hc1 hc_neg1 hc_neg2 hlam
    hk_mem hdet0

/-- Joint non-vacuity witness for Section 5.2 not captured by Theorem 5.3:
for `n = 11` (`11 ≡ 3 mod 4`) and `c = 7` (`o(7) = 10 = 11 - 1`, `7^2 + 7 - 1 = 55 = 0 mod 11`),
`X_{2, 11, 7}` is non-acyclic. -/
theorem nonAcyclic_sq_add_sub_one_witness11 :
    orderOf (7 : ZMod 11) = 10 ∧ (7 : ZMod 11) ^ 2 + 7 - 1 = 0 ∧
      ¬ (hyperpathComplex 2 11 7).IsHypertree 2 ∧
      ¬ (hyperpathComplex 2 11 7).IsHyperpath 2 := by
  have hord : orderOf (7 : ZMod 11) = 10 := by
    rw [orderOf_eq_iff (by decide)]
    refine ⟨by decide, fun m hm1 hm2 ↦ ?_⟩
    interval_cases m <;> decide
  have hquad : (7 : ZMod 11) ^ 2 + 7 - 1 = 0 := by decide
  obtain ⟨ht, hp⟩ := @not_isHypertree_two_of_sq_add_sub_one_eq_zero 11 ⟨by decide⟩ (by decide) 7
    (by decide) (by decide) (by decide) (by decide) hquad
  exact ⟨hord, hquad, ht, hp⟩

/-- **Section 5.2 small-prime boundary (`n = 5, c = 2`, lines 1023–1024)**:
`n = 5` and `c = 2` satisfy `c ≠ 0, ±1, -2` and `2^2 + 2 - 1 = 0 (mod 5)`, yet `t = (5 - 3)/2 = 1`
forces `\tilde{v}_{5, 2} = 0` and `X_{2, 5, 2}` is acyclic (`IsHypertree 2` and `IsHyperpath 2`). -/
theorem sec53_small_prime_five_counterexample :
    (2 : ZMod 5) ≠ 0 ∧ (2 : ZMod 5) ≠ 1 ∧ (2 : ZMod 5) ≠ -1 ∧ (2 : ZMod 5) ≠ -2 ∧
      (2 : ZMod 5) ^ 2 + 2 - 1 = 0 ∧
      (hyperpathComplex 2 5 2).IsHypertree 2 ∧
      (hyperpathComplex 2 5 2).IsHyperpath 2 :=
  ⟨by decide, by decide, by decide, by decide, by decide,
    isHyperpath_two_5_2.isHypertree, isHyperpath_two_5_2⟩

end Section53

end Papers.arxiv_2011_09936
