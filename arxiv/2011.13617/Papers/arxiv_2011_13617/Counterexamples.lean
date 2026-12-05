module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry I. Khomovsky, "On natural densities
   of sets of some type integers", arXiv:2011.13617, https://arxiv.org/abs/2011.13617. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_13617.Section2GeneratingSeries

import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# Shared-Carrier Counterexamples for Proof-Display Discrepancies in `arXiv:2011.13617`

While all five main theorem/corollary statements of Dmitry I. Khomovsky,
*On natural densities of sets of some type integers* (`arXiv:2011.13617v1`, Theorems 1–4 and
Corollary 1) hold verbatim as stated, two intermediate proof displays in Section 2 require minor
corrections:

1. **Unexponentiated Euler factor $(1 - 1/p)$ instead of $(1 - 1/p^s)$ in Eq. (6)
   (`main.tex:109`) and Eq. (16) (`main.tex:143`)**:
   Factoring $\zeta(s) = \prod_p (1 - 1/p^s)^{-1}$ out of $\delta(s, z) = \sum_{n=1}^\infty
   z^{g(n)} / n^s$ introduces $(1 - 1/p^s)$ at each prime, whereas Eqs. (6) and (16) print
   $(1 - 1/p)$. At $s = 2, z = 1$ (with $h \equiv 0$, or $I = [1, 1]$), $\delta(2, 1) = \zeta(2) \ne
   0$, whereas $\prod_p (1 - 1/p)(1 + \sum_{i=1}^\infty 1/p^{2i}) = \prod_p (1 - 1/(p+1)) = 0$.
   The repaired identities are `dirichletGenSeries_exponentIndicator_eq_riemannZeta_mul_tprod` and
   `dirichletGenSeries_primeExponentSum_eq_riemannZeta_mul_tprod` in `Section2Main.lean`;
   `counterexample_eq_P1_unexponentiated_factor` and `counterexample_eq_T2_unexponentiated_factor`
   below refute the literal unexponentiated forms on the exact same definitions.

2. **Boundary failure of the middle generating-series equality in Eq. (7) (`main.tex:114`) at
   $z = 1$ when $1 \notin I$**:
   Theorem 3 (`main.tex:98`) assumes $0 < a_1 \le b_1 < \dots \le b_n$, which permits $a_1 > 1$
   (so $1 \notin I$, e.g. $I = [2, 2]$). When $1 \notin I$, every level set $\{y \ge 1 \mid g(y) =
   k\}$ has natural density $d_k = 0$ (`exponentSetLevelDensity_of_one_notMem`), so at $z = 1$
   ($|z| \le 1$, `main.tex:114`), $\sum_{k=0}^\infty d_k z^k = 0$, whereas $\lim_{m \to \infty}
   \frac{1}{m} \sum_{k=1}^m 1^{g(k)} = 1$. The repaired theorems are
   `eq7_triple_identity_of_one_mem` ($1 \in I, \|z\| \le 1$) and
   `eq7_triple_identity_of_norm_lt_one` (arbitrary $I, \|z\| < 1$) in
   `Section2GeneratingSeries.lean`; `counterexample_eq7_generating_series_at_one` and
   `counterexample_eq7_any_level_density_at_one` below refute the unrestricted boundary statement.
-/

public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2011_13617

/-- Decidable membership in `intervalUnion n a b`. -/
local instance instDecidableMemIntervalUnionCounterexample (n : ℕ) (a b : ℕ → ℕ) (k : ℕ) :
    Decidable (k ∈ intervalUnion n a b) :=
  decidable_of_iff (∃ j ∈ Finset.Icc 1 n, a j ≤ k ∧ k ≤ b j) mem_intervalUnion_iff.symm

/-! ### Counterexamples to Unexponentiated $(1 - 1/p)$ in Eqs. (6) and (16) (`main.tex:109, 143`) -/

private lemma summable_norm_dirichletGenTerm_zero_two_one :
    Summable fun m : ℕ ↦ ‖dirichletGenTerm (fun _ ↦ 0) (2 : ℂ) (1 : ℂ) m‖ := by
  have hp2 : Summable fun m : ℕ ↦ 1 / (m : ℝ) ^ 2 :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  refine hp2.congr fun m ↦ ?_
  by_cases hm : m = 0
  · simp [hm]
  · rw [dirichletGenTerm_apply hm]
    have hpow : ((m : ℂ) ^ (2 : ℂ)) = (m : ℂ) ^ (2 : ℕ) := Complex.cpow_natCast (m : ℂ) 2
    rw [pow_zero, hpow]
    simp

private lemma one_add_tsum_inv_prime_sq_pow_succ {p : ℕ} (hp : p.Prime) :
    (1 : ℂ) + ∑' i : ℕ, (1 : ℂ) / ((p : ℂ) ^ (2 : ℂ)) ^ (i + 1) =
      ((1 / (1 - 1 / (p : ℝ) ^ 2) : ℝ) : ℂ) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hpsq_gt : (1 : ℝ) < (p : ℝ) ^ 2 := by nlinarith
  have hlt1 : 1 / (p : ℝ) ^ 2 < 1 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hgeom : Summable fun i : ℕ ↦ (1 / (p : ℝ) ^ 2) ^ i :=
    summable_geometric_of_lt_one (by positivity) hlt1
  have hreal_eq : 1 + ∑' i : ℕ, (1 / (p : ℝ) ^ 2) ^ (i + 1) = 1 / (1 - 1 / (p : ℝ) ^ 2) := by
    have h0 := hgeom.tsum_eq_zero_add
    rw [pow_zero] at h0
    rw [← h0, tsum_geometric_of_lt_one (by positivity) hlt1]
    simp [one_div]
  have hcast_eq :
      (((1 + ∑' i : ℕ, (1 / (p : ℝ) ^ 2) ^ (i + 1) : ℝ)) : ℂ) =
        (1 : ℂ) + ∑' i : ℕ, (1 : ℂ) / ((p : ℂ) ^ (2 : ℂ)) ^ (i + 1) := by
    rw [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_tsum]
    congr 1
    refine tsum_congr fun i ↦ ?_
    have hcpow : ((p : ℂ) ^ (2 : ℂ)) = (p : ℂ) ^ (2 : ℕ) := Complex.cpow_natCast (p : ℂ) 2
    rw [hcpow, one_div_pow]
    push_cast
    rfl
  rw [← hcast_eq, hreal_eq]

private lemma dirichletGenSeries_zero_two_one_eq_riemannZeta :
    dirichletGenSeries (fun _ ↦ 0) (2 : ℂ) (1 : ℂ) = riemannZeta (2 : ℂ) := by
  have hs : 1 < ((2 : ℂ)).re := by norm_num
  have hsum := summable_norm_dirichletGenTerm_zero_two_one
  have hg : ∀ u : ℕ, 1 < u → (0 : ℕ) = primeExponentSum (fun _ _ ↦ 0) u := fun u _ ↦ by
    simp [primeExponentSum_def]
  rw [dirichletGenSeries_primeExponentSum_eq_riemannZeta_mul_tprod rfl hg hs hsum]
  have hfac1 : ∀ p : Nat.Primes,
      (1 - 1 / (p : ℂ) ^ (2 : ℂ)) *
        (1 + ∑' i : ℕ, (1 : ℂ) ^ (0 : ℕ) / ((p : ℂ) ^ (2 : ℂ)) ^ (i + 1)) = 1 := fun p ↦ by
    simp only [pow_zero]
    rw [one_add_tsum_inv_prime_sq_pow_succ p.prop]
    have hcpow : ((p : ℂ) ^ (2 : ℂ)) = (p : ℂ) ^ (2 : ℕ) := Complex.cpow_natCast (p : ℂ) 2
    rw [hcpow]
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
    have hpsq_gt : (1 : ℝ) < (p : ℝ) ^ 2 := by nlinarith
    have hne : (1 : ℝ) - 1 / (p : ℝ) ^ 2 ≠ 0 := by
      have hpos : 0 < 1 - 1 / (p : ℝ) ^ 2 := by
        rw [sub_pos, div_lt_iff₀ (by positivity)]
        linarith
      exact hpos.ne'
    have hcast : (1 - 1 / (p : ℂ) ^ (2 : ℕ)) = ((1 - 1 / (p : ℝ) ^ 2 : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast, ← Complex.ofReal_mul, mul_one_div_cancel hne, Complex.ofReal_one]
  simp_rw [hfac1, tprod_one, mul_one]

private lemma tprod_unexponentiated_at_two_eq_zero :
    (∏' p : Nat.Primes,
      ((1 - 1 / (p : ℂ)) *
        (1 + ∑' i : ℕ, (1 : ℂ) / ((p : ℂ) ^ (2 : ℂ)) ^ (i + 1)))) = 0 := by
  have hu0 : ∀ p : Nat.Primes, 0 ≤ 1 / ((p : ℝ) + 1) := fun _ ↦ by positivity
  have hu1 : ∀ p : Nat.Primes, 1 / ((p : ℝ) + 1) ≤ 1 := fun p ↦ by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hnotsum : ¬ Summable fun p : Nat.Primes ↦ 1 / ((p : ℝ) + 1) := by
    intro hsum
    apply Nat.Primes.not_summable_one_div
    have hhalf : Summable fun p : Nat.Primes ↦ (1 / 2 : ℝ) * (1 / (p : ℝ)) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun p ↦ ?_) hsum
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
      have hrew : (1 / 2 : ℝ) * (1 / (p : ℝ)) = 1 / (2 * (p : ℝ)) := by ring
      rw [hrew]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    refine (hhalf.mul_left 2).congr fun p ↦ ?_
    ring
  have hprod_real : HasProd (fun p : Nat.Primes ↦ 1 - 1 / ((p : ℝ) + 1)) 0 :=
    hasProd_one_sub_zero_of_not_summable hu0 hu1 hnotsum
  have hprod_c : HasProd
      (fun p : Nat.Primes ↦
        (1 - 1 / (p : ℂ)) *
          (1 + ∑' i : ℕ, (1 : ℂ) / ((p : ℂ) ^ (2 : ℂ)) ^ (i + 1))) 0 := by
    have hof : HasProd
        (fun p : Nat.Primes ↦ ((1 - 1 / ((p : ℝ) + 1) : ℝ) : ℂ)) 0 := by
      have h0 := (Complex.continuous_ofReal.tendsto 0).comp hprod_real
      rw [Complex.ofReal_zero] at h0
      refine h0.congr fun s ↦ ?_
      dsimp only [Function.comp_def]
      rw [Complex.ofReal_prod]
    refine hof.congr_fun fun p ↦ ?_
    rw [one_add_tsum_inv_prime_sq_pow_succ p.prop]
    have hcast : (1 - 1 / (p : ℂ)) = ((1 - 1 / (p : ℝ) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast, ← Complex.ofReal_mul]
    congr 1
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
    have hp0 : (p : ℝ) ≠ 0 := by positivity
    have hadd0 : (p : ℝ) + 1 ≠ 0 := by positivity
    have hpsq_gt : (1 : ℝ) < (p : ℝ) ^ 2 := by nlinarith
    have hsub0 : (p : ℝ) ^ 2 - 1 ≠ 0 := by linarith
    have h1sub : (1 : ℝ) - 1 / (p : ℝ) ^ 2 ≠ 0 := by
      have hpos : 0 < 1 - 1 / (p : ℝ) ^ 2 := by
        rw [sub_pos, div_lt_iff₀ (by positivity)]
        linarith
      exact hpos.ne'
    field_simp [hp0, hadd0, hsub0, h1sub]
    ring
  exact hprod_c.tprod_eq

/-- **Shared-carrier counterexample to literal Eq. (16) (`main.tex:143`)**:
Replacing $(1 - 1/p^s)$ by the unexponentiated factor $(1 - 1/p)$ in Eq. (16) fails at
$h \equiv 0$, $s = 2$, $z = 1$, where the left-hand side is $\zeta(2) \ne 0$ and the literal
right-hand side is $\zeta(2) \cdot 0 = 0$. Paired with the repaired theorem
`dirichletGenSeries_primeExponentSum_eq_riemannZeta_mul_tprod`. -/
theorem counterexample_eq_P1_unexponentiated_factor :
    ¬ (∀ (g : ℕ → ℕ) (h : ℕ → ℕ → ℕ),
        g 1 = 0 →
        (∀ u : ℕ, 1 < u → g u = primeExponentSum h u) →
        (∀ i : ℕ, 1 ≤ i → ∀ p : ℕ, p.Prime → h i p = 0 ∨ h i p = 1) →
        ∀ (s z : ℂ), 1 < s.re → ‖z‖ ≤ 1 →
          (Summable fun n : ℕ ↦ ‖dirichletGenTerm g s z n‖) →
          dirichletGenSeries g s z =
            riemannZeta s *
              ∏' p : Nat.Primes,
                ((1 - 1 / (p : ℂ)) *
                  (1 + ∑' i : ℕ, z ^ h (i + 1) p / ((p : ℂ) ^ s) ^ (i + 1)))) := by
  intro hall
  have hspec := hall (fun _ ↦ 0) (fun _ _ ↦ 0) rfl
    (fun u _ ↦ by simp [primeExponentSum_def])
    (fun _ _ _ _ ↦ Or.inl rfl)
    (2 : ℂ) (1 : ℂ) (by norm_num) (by simp)
    summable_norm_dirichletGenTerm_zero_two_one
  simp only [pow_zero] at hspec
  rw [dirichletGenSeries_zero_two_one_eq_riemannZeta, tprod_unexponentiated_at_two_eq_zero,
    mul_zero] at hspec
  exact riemannZeta_ne_zero_of_one_lt_re (by norm_num : 1 < ((2 : ℂ)).re) hspec

/-- **Shared-carrier counterexample to literal Eq. (6) (`main.tex:109`)**:
Replacing $(1 - 1/p^s)$ by $(1 - 1/p)$ in Eq. (6) fails on the valid ordered interval $I = [1, 1]$
(`isOrderedIntervalSeq_one_one`, $1 \in I$) at $s = 2$, $z = 1$, where $\delta(2, 1) = \zeta(2) \ne
0$ while the literal right-hand side vanishes. Paired with the repaired theorem
`dirichletGenSeries_exponentIndicator_eq_riemannZeta_mul_tprod`. -/
theorem counterexample_eq_T2_unexponentiated_factor :
    ¬ (∀ (n : ℕ) (a b : ℕ → ℕ), IsOrderedIntervalSeq n a b →
        1 ∈ intervalUnion n a b →
        ∀ (g : ℕ → ℕ), g 1 = 0 →
          (∀ u : ℕ, 1 < u → g u = exponentSum (exponentIndicator (intervalUnion n a b)) u) →
          ∀ (s z : ℂ), 1 < s.re → ‖z‖ ≤ 1 →
            (Summable fun m : ℕ ↦ ‖dirichletGenTerm g s z m‖) →
            dirichletGenSeries g s z =
              riemannZeta s *
                ∏' p : Nat.Primes,
                  ((1 - 1 / (p : ℂ)) *
                    (1 +
                      (∑' i : ℕ,
                        if i + 1 ∈ intervalUnion n a b then 1 / ((p : ℂ) ^ s) ^ (i + 1) else 0) +
                      (∑' i : ℕ,
                        if i + 1 ∉ intervalUnion n a b then
                          z / ((p : ℂ) ^ s) ^ (i + 1)
                        else 0)))) := by
  intro hall
  let a : ℕ → ℕ := fun j ↦ if j = 0 then 0 else 1
  let b : ℕ → ℕ := fun j ↦ if j = 0 then 0 else 1
  let I := intervalUnion 1 a b
  let g := exponentSum (exponentIndicator I)
  have h1 : 1 ∈ I := mem_intervalUnion_iff.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩,
    by simp [a], by simp [b]⟩
  have hterm_eq : dirichletGenTerm g (2 : ℂ) (1 : ℂ) =
      dirichletGenTerm (fun _ ↦ 0) (2 : ℂ) (1 : ℂ) := by
    ext m
    by_cases hm : m = 0
    · simp [hm]
    · simp [dirichletGenTerm_apply hm]
  have hsum : Summable fun m : ℕ ↦ ‖dirichletGenTerm g (2 : ℂ) (1 : ℂ) m‖ := by
    rw [hterm_eq]
    exact summable_norm_dirichletGenTerm_zero_two_one
  have hspec := hall 1 a b isOrderedIntervalSeq_one_one h1 g (exponentSum_one _)
    (fun _ _ ↦ rfl) (2 : ℂ) (1 : ℂ) (by norm_num) (by simp) hsum
  have hlhs : dirichletGenSeries g (2 : ℂ) (1 : ℂ) = riemannZeta (2 : ℂ) := by
    rw [dirichletGenSeries_def, hterm_eq, ← dirichletGenSeries_def]
    exact dirichletGenSeries_zero_two_one_eq_riemannZeta
  have hprod_eq :
      (∏' p : Nat.Primes,
        ((1 - 1 / (p : ℂ)) *
          (1 +
            (∑' i : ℕ, if i + 1 ∈ I then 1 / ((p : ℂ) ^ (2 : ℂ)) ^ (i + 1) else 0) +
            (∑' i : ℕ, if i + 1 ∉ I then (1 : ℂ) / ((p : ℂ) ^ (2 : ℂ)) ^ (i + 1) else 0)))) =
      ∏' p : Nat.Primes,
        ((1 - 1 / (p : ℂ)) *
          (1 + ∑' i : ℕ, (1 : ℂ) / ((p : ℂ) ^ (2 : ℂ)) ^ (i + 1))) := by
    refine tprod_congr fun p ↦ ?_
    congr 1
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
    have hpsq_gt : (1 : ℝ) < (p : ℝ) ^ 2 := by nlinarith
    have hlt1 : 1 / (p : ℝ) ^ 2 < 1 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have hdom : Summable fun i : ℕ ↦ 1 / ((p : ℝ) ^ 2) ^ (i + 1) := by
      refine ((_root_.summable_nat_add_iff 1).mpr
        (summable_geometric_of_lt_one (by positivity) hlt1)).congr fun i ↦ ?_
      rw [one_div_pow]
    have hnorm_p2 : ‖((p : ℕ) : ℂ) ^ (2 : ℂ)‖ = (p : ℝ) ^ 2 := by
      have hcpow : (((p : ℕ) : ℂ) ^ (2 : ℂ)) = ((p : ℕ) : ℂ) ^ (2 : ℕ) :=
        Complex.cpow_natCast ((p : ℕ) : ℂ) 2
      rw [hcpow, norm_pow, Complex.norm_natCast]
    have hsum1 : Summable fun i : ℕ ↦
        if i + 1 ∈ I then (1 : ℂ) / ((p : ℂ) ^ (2 : ℂ)) ^ (i + 1) else 0 := by
      refine Summable.of_norm_bounded hdom fun i ↦ ?_
      by_cases hi : i + 1 ∈ I
      · simp only [hi, ↓reduceIte, norm_div, norm_one, norm_pow, hnorm_p2, le_rfl]
      · simp only [hi, ↓reduceIte, norm_zero]
        positivity
    have hsum2 : Summable fun i : ℕ ↦
        if i + 1 ∉ I then (1 : ℂ) / ((p : ℂ) ^ (2 : ℂ)) ^ (i + 1) else 0 := by
      refine Summable.of_norm_bounded hdom fun i ↦ ?_
      by_cases hi : i + 1 ∈ I
      · simp only [hi, not_true_eq_false, ↓reduceIte, norm_zero]
        positivity
      · simp only [hi, not_false_eq_true, ↓reduceIte, norm_div, norm_one, norm_pow, hnorm_p2,
          le_rfl]
    rw [add_assoc, ← hsum1.tsum_add hsum2]
    congr 1
    refine tsum_congr fun i ↦ ?_
    by_cases hi : i + 1 ∈ I
    · simp [hi]
    · simp [hi]
  rw [hlhs, hprod_eq, tprod_unexponentiated_at_two_eq_zero, mul_zero] at hspec
  exact riemannZeta_ne_zero_of_one_lt_re (by norm_num : 1 < ((2 : ℂ)).re) hspec

/-! ### Counterexamples to Unrestricted Boundary $z = 1$ in Eq. (7) (`main.tex:114`) -/

private lemma isOrderedIntervalSeq_two_two :
    IsOrderedIntervalSeq 1 (fun j ↦ if j = 0 then 0 else 2)
      (fun j ↦ if j = 0 then 0 else 2) := by
  rw [isOrderedIntervalSeq_iff]
  refine ⟨rfl, rfl, fun j hj ↦ ?_, fun j hj1 hjn ↦ by omega⟩
  have hj1 : j = 1 := by
    rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩
    omega
  subst hj1
  simp

private lemma one_notMem_intervalUnion_two_two :
    (1 : ℕ) ∉ intervalUnion 1 (fun j ↦ if j = 0 then 0 else 2)
      (fun j ↦ if j = 0 then 0 else 2) := by
  intro hmem
  rcases mem_intervalUnion_iff.mp hmem with ⟨j, hj, hja, _⟩
  have hj1 : j = 1 := by
    rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩
    omega
  subst hj1
  simp at hja

private lemma tendsto_mean_at_one (I : Set ℕ) :
    Tendsto
      (fun m : ℕ ↦
        (∑ k ∈ Finset.Icc 1 m, (1 : ℂ) ^ exponentSum (exponentIndicator I) k) / (m : ℂ))
      atTop (𝓝 (1 : ℂ)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [hm0]

/-- **Shared-carrier counterexample to unrestricted boundary $z = 1$ in Eq. (7) (`main.tex:114`)**:
Under the hypotheses of Theorem 3 (`IsOrderedIntervalSeq n a b`) and $\|z\| \le 1$ (`main.tex:114`),
if $1 \notin I$ (specifically $n = 1, a_1 = b_1 = 2$, so $I = \{2\}$), then at $z = 1$ the Cesàro
limit $\lim_{m \to \infty} \frac{1}{m} \sum_{k=1}^m z^{g(k)}$ equals $1$ whereas
$\sum_{k=0}^\infty d_k z^k = 0$. Paired with `eq7_triple_identity_of_one_mem` ($1 \in I,
\|z\| \le 1$) and `eq7_triple_identity_of_norm_lt_one` (arbitrary $I, \|z\| < 1$). -/
theorem counterexample_eq7_generating_series_at_one :
    ¬ (∀ (n : ℕ) (a b : ℕ → ℕ), IsOrderedIntervalSeq n a b →
        ∀ z : ℂ, ‖z‖ ≤ 1 →
          let I := intervalUnion n a b
          Tendsto
            (fun m : ℕ ↦
              (∑ k ∈ Finset.Icc 1 m, z ^ exponentSum (exponentIndicator I) k) / (m : ℂ))
            atTop
            (𝓝 (∑' k : ℕ, (exponentSetLevelDensity I k : ℂ) * z ^ k))) := by
  intro hall
  let a : ℕ → ℕ := fun j ↦ if j = 0 then 0 else 2
  let b : ℕ → ℕ := fun j ↦ if j = 0 then 0 else 2
  let I := intervalUnion 1 a b
  have hlim_zero : Tendsto
      (fun m : ℕ ↦
        (∑ k ∈ Finset.Icc 1 m, (1 : ℂ) ^ exponentSum (exponentIndicator I) k) / (m : ℂ))
      atTop
      (𝓝 (∑' k : ℕ, (exponentSetLevelDensity I k : ℂ) * (1 : ℂ) ^ k)) :=
    hall 1 a b isOrderedIntervalSeq_two_two 1 (by simp)
  have htsum : (∑' k : ℕ, (exponentSetLevelDensity I k : ℂ) * (1 : ℂ) ^ k) = 0 := by
    have hdk : ∀ k : ℕ, exponentSetLevelDensity I k = 0 :=
      exponentSetLevelDensity_of_one_notMem one_notMem_intervalUnion_two_two
    simp [hdk]
  rw [htsum] at hlim_zero
  have h10 : (1 : ℂ) = 0 := tendsto_nhds_unique (tendsto_mean_at_one I) hlim_zero
  exact one_ne_zero h10

/-- **Carrier-independent counterexample to unrestricted boundary $z = 1$ in Eq. (7)
(`main.tex:114-116`)**:
No assignment of level-set natural densities $d_k$ satisfying `main.tex:116` can satisfy the middle
identity of Eq. (7) for all `IsOrderedIntervalSeq n a b` and all $\|z\| \le 1$. -/
theorem counterexample_eq7_any_level_density_at_one :
    ¬ (∀ (n : ℕ) (a b : ℕ → ℕ), IsOrderedIntervalSeq n a b →
        let I := intervalUnion n a b
        ∃ d : ℕ → ℝ,
          (∀ k : ℕ,
            Tendsto
              (fun x : ℝ ↦
                (((Finset.Icc 1 ⌊x⌋₊).filter
                  fun y ↦ exponentSum (exponentIndicator I) y = k).card : ℝ) / x)
              atTop (𝓝 (d k))) ∧
          ∀ z : ℂ, ‖z‖ ≤ 1 →
            Tendsto
              (fun m : ℕ ↦
                (∑ k ∈ Finset.Icc 1 m, z ^ exponentSum (exponentIndicator I) k) / (m : ℂ))
              atTop (𝓝 (∑' k : ℕ, (d k : ℂ) * z ^ k))) := by
  intro hall
  let a : ℕ → ℕ := fun j ↦ if j = 0 then 0 else 2
  let b : ℕ → ℕ := fun j ↦ if j = 0 then 0 else 2
  let I := intervalUnion 1 a b
  obtain ⟨d, hd_dens, hd_eq7⟩ := hall 1 a b isOrderedIntervalSeq_two_two
  have hd_zero : ∀ k : ℕ, d k = 0 := fun k ↦ by
    have h0 : exponentSetLevelDensity I k = 0 :=
      exponentSetLevelDensity_of_one_notMem one_notMem_intervalUnion_two_two k
    have hlim := tendsto_count_exponentSum_eq_div I k
    rw [h0] at hlim
    exact tendsto_nhds_unique (hd_dens k) hlim
  have hlim_zero := hd_eq7 1 (by simp)
  simp only [hd_zero, Complex.ofReal_zero, zero_mul, tsum_zero] at hlim_zero
  have h10 : (1 : ℂ) = 0 := tendsto_nhds_unique (tendsto_mean_at_one I) hlim_zero
  exact one_ne_zero h10

end Papers.arxiv_2011_13617
