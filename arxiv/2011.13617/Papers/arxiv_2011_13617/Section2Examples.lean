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

public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.NumberTheory.Primorial
public import Papers.arxiv_2011_13617.Section2Main

import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.ZetaValues

/-!
# Section 2 Examples: Applications of Theorems 3 and 4 (`arXiv:2011.13617`)

This module formalizes all eight worked density formulas in Section 2 of Dmitry I. Khomovsky,
*On natural densities of sets of some type integers* (`arXiv:2011.13617v1`, `main.tex:121-132,
149-180`):

- **Theorem 3 Examples (`main.tex:122-131`, Eqs. (10)–(14))**:
  1. `tendsto_countExponentSet_Icc_one` (Eq. (10), `main.tex:123`): $(k+1)$-power-free integers
     $I = [1, k]$ ($k \ge 1$), density $\prod_p (1 - 1/p^{k+1}) = 1 / \zeta(k + 1)$.
  2. `tendsto_countExponentSet_singleton_one_union_Ici` (Eq. (11), `main.tex:124`):
     $I = [1, 1] \cup [k, \infty)$ ($k \ge 2$), density $\prod_p (1 - 1/p^2 + 1/p^k)$.
  3. `tendsto_countExponentSet_Icc_union_Ici_compl_singleton` (Eq. (12), `main.tex:125`):
     $I = [1, k - 1] \cup [k + 1, \infty)$ ($k \ge 1$), density
     $\prod_p (1 - 1/p^k + 1/p^{k+1})$.
  4. `tendsto_countExponentSet_exponentiallyOdd` (Eq. (13), `main.tex:126-131`):
     exponentially odd integers $I = \bigcup_{j=0}^\infty [2j + 1, 2j + 1]$ (OEIS A065463),
     density $\prod_p (1 - 1 / (p(p + 1)))$.
  5. `tendsto_countExponentSet_arithProgOne` (Eq. (14), `main.tex:129`):
     $I = \bigcup_{j=0}^\infty [\ell j + 1, \ell j + 1]$ ($\ell \ge 1$), density
     $\prod_p (1 - (p^{\ell - 1} - 1) / (p(p^\ell - 1)))$.

- **Theorem 4 Examples 1, 2, 3 (`main.tex:151-179`, Eqs. (18)–(23))**:
  1. `tendsto_example1_kFreeCoprimePrimorial` (Example 1, Eqs. (18)–(19), `main.tex:151-160`):
     $k$th-power-free integers coprime to $q\#$ ($k \ge 2$).
  2. `tendsto_example2_kFreeCoprimeFinset` (Example 2, Eqs. (20)–(21), `main.tex:161-171`):
     $k$th-power-free integers coprime to a finite set $S$ of distinct primes ($k \ge 2$).
  3. `tendsto_example3_rhoPrime` and `tendsto_example3_atMostOnePowerGe` (Example 3, Eqs. (22)–(23),
     `main.tex:172-179`): $\rho_p = \frac{1}{\zeta(k)} \frac{p^k}{p^k - 1}$ and
     $\rho = \frac{1}{\zeta(k)} + \sum_{p \in \mathbb{P}} (\rho_p - \frac{1}{\zeta(k)}) =
       \frac{1}{\zeta(k)} (1 + \sum_{p \in \mathbb{P}} \frac{1}{p^k - 1})$ ($k \ge 2$).
-/

public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2011_13617

/-! ### Real Zeta Euler Product and Finite-Modification Helpers -/

private lemma hasProd_one_sub_inv_prime_pow_complex {m : ℕ} (hm : 2 ≤ m) :
    HasProd (fun p : Nat.Primes ↦ 1 - 1 / (p : ℂ) ^ m) (riemannZeta m)⁻¹ := by
  have hm_re : 1 < ((m : ℂ)).re := by
    simp
    omega
  have hzeta := riemannZeta_eulerProduct_hasProd hm_re
  have hne := riemannZeta_ne_zero_of_one_lt_re hm_re
  rw [HasProd] at hzeta ⊢
  refine (hzeta.inv₀ hne).congr fun S ↦ ?_
  rw [← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [inv_inv, Complex.cpow_neg, Complex.cpow_natCast, one_div]

/-- For an integer $m \ge 2$, $\zeta(m)$ is real: `(riemannZeta m).re` cast to $\mathbb{C}$ equals
`riemannZeta m`. -/
theorem riemannZeta_natCast_eq_ofReal_re {m : ℕ} (hm : 2 ≤ m) :
    ((riemannZeta m).re : ℂ) = riemannZeta m := by
  have hprod_c := hasProd_one_sub_inv_prime_pow_complex hm
  have hprod_re : HasProd (fun p : Nat.Primes ↦ 1 - 1 / (p : ℝ) ^ m) ((riemannZeta m)⁻¹).re := by
    have hre := (Complex.continuous_re.tendsto (riemannZeta m)⁻¹).comp hprod_c
    refine hre.congr fun s ↦ ?_
    dsimp only [Function.comp_def]
    have hcast : (∏ p ∈ s, (1 - 1 / (p : ℂ) ^ m)) =
        ((∏ p ∈ s, (1 - 1 / (p : ℝ) ^ m) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast, Complex.ofReal_re]
  have hprod_ofReal :
      HasProd (fun p : Nat.Primes ↦ 1 - 1 / (p : ℂ) ^ m) ((((riemannZeta m)⁻¹).re : ℝ) : ℂ) := by
    have hof := (Complex.continuous_ofReal.tendsto ((riemannZeta m)⁻¹).re).comp hprod_re
    refine hof.congr fun s ↦ ?_
    dsimp only [Function.comp_def]
    push_cast
    rfl
  have hinv_eq : (riemannZeta m)⁻¹ = Complex.ofReal ((riemannZeta m)⁻¹).re :=
    hprod_c.unique hprod_ofReal
  have hzeta_eq : riemannZeta m = Complex.ofReal (((riemannZeta m)⁻¹).re)⁻¹ := by
    calc riemannZeta m = ((riemannZeta m)⁻¹)⁻¹ := (inv_inv _).symm
      _ = (Complex.ofReal ((riemannZeta m)⁻¹).re)⁻¹ := congrArg Inv.inv hinv_eq
      _ = Complex.ofReal (((riemannZeta m)⁻¹).re)⁻¹ :=
          (Complex.ofReal_inv (((riemannZeta m)⁻¹).re)).symm
  have hre_eq : (riemannZeta m).re = (((riemannZeta m)⁻¹).re)⁻¹ :=
    (congrArg Complex.re hzeta_eq).trans (Complex.ofReal_re _)
  exact (hzeta_eq.trans (congrArg Complex.ofReal hre_eq.symm)).symm

/-- For an integer $m \ge 2$, the Euler product $\prod_p (1 - 1 / p^m)$ converges unconditionally
(`HasProd`) to $1 / \mathrm{Re}(\zeta(m))$, and $\mathrm{Re}(\zeta(m)) > 0$. -/
theorem hasProd_one_sub_inv_prime_pow_eq_inv_riemannZeta {m : ℕ} (hm : 2 ≤ m) :
    0 < (riemannZeta m).re ∧
      HasProd (fun p : Nat.Primes ↦ 1 - 1 / (p : ℝ) ^ m) (1 / (riemannZeta m).re) := by
  have hm_re : 1 < ((m : ℂ)).re := by
    simp
    omega
  have hzeta_ne := riemannZeta_ne_zero_of_one_lt_re hm_re
  have hre_ne : (riemannZeta m).re ≠ 0 := by
    intro h0
    apply hzeta_ne
    rw [← riemannZeta_natCast_eq_ofReal_re hm, h0, Complex.ofReal_zero]
  have hprod_c := hasProd_one_sub_inv_prime_pow_complex hm
  rw [← riemannZeta_natCast_eq_ofReal_re hm, ← Complex.ofReal_inv] at hprod_c
  have hprod_re : HasProd (fun p : Nat.Primes ↦ 1 - 1 / (p : ℝ) ^ m) ((riemannZeta m).re)⁻¹ := by
    have hre := (Complex.continuous_re.tendsto ((((riemannZeta m).re)⁻¹ : ℝ) : ℂ)).comp hprod_c
    rw [Complex.ofReal_re] at hre
    refine hre.congr fun s ↦ ?_
    dsimp only [Function.comp_def]
    have hcast : (∏ p ∈ s, (1 - 1 / (p : ℂ) ^ m)) =
        ((∏ p ∈ s, (1 - 1 / (p : ℝ) ^ m) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast, Complex.ofReal_re]
  have hinv_nonneg : 0 ≤ ((riemannZeta m).re)⁻¹ := by
    refine ge_of_tendsto' hprod_re fun s ↦ Finset.prod_nonneg fun p _ ↦ ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
    have hpm : (2 : ℝ) ≤ (p : ℝ) ^ m := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ (p : ℝ) ^ m := pow_le_pow_left₀ (by positivity) hp2 m
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    linarith
  have hinv_pos : 0 < ((riemannZeta m).re)⁻¹ :=
    lt_of_le_of_ne hinv_nonneg (inv_ne_zero hre_ne).symm
  have hpos : 0 < (riemannZeta m).re := inv_pos.mp hinv_pos
  rw [one_div]
  exact ⟨hpos, hprod_re⟩

/-- For an integer $m \ge 2$, $\prod_p (1 - 1 / p^m) = 1 / \mathrm{Re}(\zeta(m))$. -/
theorem tprod_one_sub_inv_prime_pow_eq_inv_riemannZeta {m : ℕ} (hm : 2 ≤ m) :
    (∏' p : Nat.Primes, (1 - 1 / (p : ℝ) ^ m)) = 1 / (riemannZeta m).re :=
  (hasProd_one_sub_inv_prime_pow_eq_inv_riemannZeta hm).2.tprod_eq

private lemma one_sub_inv_prime_pow_pos {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) :
    0 < 1 - 1 / (p : ℝ) ^ m := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hpm : (2 : ℝ) ≤ (p : ℝ) ^ m := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
      _ ≤ (p : ℝ) ^ m := pow_le_pow_left₀ (by positivity) hp2 m
  rw [sub_pos, div_lt_iff₀ (by positivity)]
  linarith

private lemma hasProd_of_eq_one_off_finset {α : Type*} (T : Finset α) {f : α → ℝ}
    (hf : ∀ a ∉ T, f a = 1) :
    HasProd f (∏ a ∈ T, f a) := by
  rw [HasProd]
  refine tendsto_const_nhds.congr' ((eventually_ge_atTop T).mono fun s hs ↦ ?_)
  exact Finset.prod_subset hs (fun a _ haT ↦ hf a haT)

private lemma hasProd_modify_finset_from_zeta {m : ℕ} (hm : 2 ≤ m) (T : Finset Nat.Primes)
    {f : Nat.Primes → ℝ} (hf : ∀ p ∉ T, f p = 1 - 1 / (p : ℝ) ^ m) :
    HasProd f ((1 / (riemannZeta m).re) * ∏ p ∈ T, (f p / (1 - 1 / (p : ℝ) ^ m))) := by
  have hzeta := (hasProd_one_sub_inv_prime_pow_eq_inv_riemannZeta hm).2
  have hratio : HasProd (fun p : Nat.Primes ↦ f p / (1 - 1 / (p : ℝ) ^ m))
      (∏ p ∈ T, (f p / (1 - 1 / (p : ℝ) ^ m))) := by
    refine hasProd_of_eq_one_off_finset T fun p hpT ↦ ?_
    have hpos := one_sub_inv_prime_pow_pos p.prop (by omega : 1 ≤ m)
    rw [hf p hpT, div_self hpos.ne']
  refine (hzeta.mul hratio).congr_fun fun p ↦ ?_
  have hpos := one_sub_inv_prime_pow_pos p.prop (by omega : 1 ≤ m)
  exact (mul_div_cancel₀ (f p) hpos.ne').symm

/-! ### Theorem 3 Examples: Eqs. (10)–(14) (`main.tex:122-131`) -/

/-- Single-interval union $\bigcup_{j=1}^1 [1, k]$ equals `Set.Icc 1 k`. -/
theorem intervalUnion_single_eq_Icc (k : ℕ) :
    intervalUnion 1 (fun j ↦ if j = 0 then 0 else 1) (fun j ↦ if j = 0 then 0 else k) =
      Set.Icc 1 k := by
  ext m
  simp only [mem_intervalUnion_iff, Set.mem_Icc]
  constructor
  · rintro ⟨j, hj, h1, h2⟩
    have hj1 : j = 1 := by
      rcases Finset.mem_Icc.mp hj with ⟨ha, hb⟩
      omega
    subst hj1
    simpa using ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, by simpa using h1, by simpa using h2⟩

/-- **Theorem 3 Example 1 — Eq. (10) (`main.tex:123`)**:
For every integer $k \ge 1$, the counting function $Q(x; [1, k])$ of $(k + 1)$-power-free integers
satisfies
$$\lim_{x \to \infty} \frac{Q(x; [1, k])}{x} = \prod_p \left(1 - \frac{1}{p^{k+1}}\right) =
  \frac{1}{\zeta(k + 1)}.$$ -/
theorem tendsto_countExponentSet_Icc_one {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun x : ℝ ↦ (countExponentSet (Set.Icc 1 k) x : ℝ) / x) atTop
        (𝓝 (∏' p : Nat.Primes, (1 - 1 / (p : ℝ) ^ (k + 1)))) ∧
      (∏' p : Nat.Primes, (1 - 1 / (p : ℝ) ^ (k + 1))) = 1 / (riemannZeta (k + 1)).re ∧
      (((∏' p : Nat.Primes, (1 - 1 / (p : ℝ) ^ (k + 1))) : ℝ) : ℂ) =
        1 / riemannZeta (k + 1) := by
  have hab := isOrderedIntervalSeq_single hk
  have hthm3 := tendsto_countExponentSet_intervalUnion_div hab
  rw [intervalUnion_single_eq_Icc] at hthm3
  have hprod_eq : (∏' p : Nat.Primes,
      ∑ i ∈ Finset.Icc 0 1,
        (1 / (p : ℝ) ^ (if i = 0 then 0 else 1) -
          1 / (p : ℝ) ^ ((if i = 0 then 0 else k) + 1))) =
      ∏' p : Nat.Primes, (1 - 1 / (p : ℝ) ^ (k + 1)) := by
    refine tprod_congr fun p ↦ ?_
    have hIcc : Finset.Icc 0 1 = ({0, 1} : Finset ℕ) := by decide
    rw [hIcc, Finset.sum_pair (by decide)]
    simp
  rw [hprod_eq] at hthm3
  have hcast_k : ((k + 1 : ℕ) : ℂ) = (k : ℂ) + 1 := by
    push_cast
    rfl
  have hzeta := tprod_one_sub_inv_prime_pow_eq_inv_riemannZeta (m := k + 1) (by omega)
  rw [hcast_k] at hzeta
  have hzeta_c : (((1 / (riemannZeta ((k : ℂ) + 1)).re : ℝ)) : ℂ) =
      1 / riemannZeta ((k : ℂ) + 1) := by
    rw [← hcast_k, Complex.ofReal_div, Complex.ofReal_one,
      riemannZeta_natCast_eq_ofReal_re (m := k + 1) (by omega)]
  refine ⟨hthm3, hzeta, ?_⟩
  rw [hzeta, hzeta_c]

/-- Asymptotic natural density form of Eq. (10) (`main.tex:123`). -/
theorem hasAsymptoticDensity_Icc_one {k : ℕ} (hk : 1 ≤ k) :
    ProbabilityTheory.HasAsymptoticDensity
      {m : ℕ | 1 ≤ m ∧ ∀ p ∈ m.primeFactors, m.factorization p ∈ Set.Icc 1 k}
      (1 / (riemannZeta (k + 1)).re) := by
  obtain ⟨hlim, hzeta, _⟩ := tendsto_countExponentSet_Icc_one hk
  rw [hzeta] at hlim
  refine @hasAsymptoticDensity_of_tendsto_card_Icc_div
    (fun m ↦ ∀ p ∈ m.primeFactors, m.factorization p ∈ Set.Icc 1 k)
    (Classical.decPred _) _ ?_
  simpa only [countExponentSet_def] using hlim

private lemma eulerFactor_singleton_one_union_Ici {k p : ℕ} (hk : 2 ≤ k) (hp : p.Prime) :
    primeExponentEulerFactor
        (fun α _ ↦ exponentIndicator (Set.Icc 1 1 ∪ Set.Ici k) α) p =
      1 - 1 / (p : ℝ) ^ 2 + 1 / (p : ℝ) ^ k := by
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  rw [primeExponentEulerFactor_def]
  have hfac : ((p : ℝ) - 1) / (p : ℝ) = 1 - 1 / (p : ℝ) := by
    field_simp [hp0]
  rw [hfac]
  rcases eq_or_lt_of_le hk with rfl | hk3
  · have hzero : (fun i : ℕ ↦
        (exponentIndicator (Set.Icc 1 1 ∪ Set.Ici 2) (i + 1) : ℝ) / (p : ℝ) ^ (i + 1)) =
        fun _ ↦ 0 := by
      ext i
      have hmem : i + 1 ∈ Set.Icc 1 1 ∪ Set.Ici 2 := by
        rcases eq_or_ne i 0 with rfl | hi0
        · exact Or.inl ⟨le_rfl, le_rfl⟩
        · refine Or.inr ?_
          change 2 ≤ i + 1
          omega
      rw [exponentIndicator_of_mem hmem]
      simp
    rw [hzero, tsum_zero]
    ring
  · have htsum_eq : (∑' i : ℕ,
        (exponentIndicator (Set.Icc 1 1 ∪ Set.Ici k) (i + 1) : ℝ) / (p : ℝ) ^ (i + 1)) =
        ∑ i ∈ Finset.Icc 1 (k - 2), 1 / (p : ℝ) ^ (i + 1) := by
      rw [tsum_eq_sum (s := Finset.Icc 1 (k - 2))]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        rcases Finset.mem_Icc.mp hi with ⟨hi1, hi2⟩
        have hnot : i + 1 ∉ Set.Icc 1 1 ∪ Set.Ici k := by
          simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ici]
          omega
        rw [exponentIndicator_of_notMem hnot, Nat.cast_one]
      · intro i hi
        have hmem : i + 1 ∈ Set.Icc 1 1 ∪ Set.Ici k := by
          simp only [Finset.mem_Icc] at hi
          simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ici]
          omega
        rw [exponentIndicator_of_mem hmem]
        simp
    have htele : (1 - 1 / (p : ℝ)) * ∑ i ∈ Finset.Icc 1 (k - 2), 1 / (p : ℝ) ^ (i + 1) =
        1 / (p : ℝ) ^ 2 - 1 / (p : ℝ) ^ k := by
      have hlen : 1 ≤ k - 2 := by omega
      have hind : ∀ v : ℕ, 1 ≤ v →
          (1 - 1 / (p : ℝ)) * ∑ i ∈ Finset.Icc 1 v, 1 / (p : ℝ) ^ (i + 1) =
            1 / (p : ℝ) ^ 2 - 1 / (p : ℝ) ^ (v + 2) := by
        intro v hv
        induction v, hv using Nat.le_induction with
        | base =>
          simp only [Finset.Icc_self, Finset.sum_singleton]
          ring
        | succ v _ ih =>
          rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
          simp only [pow_succ']
          ring
      rw [hind (k - 2) hlen, show k - 2 + 2 = k by omega]
    rw [htsum_eq, htele]
    ring

/-- **Theorem 3 Example 2 — Eq. (11) (`main.tex:124`)**:
For every integer $k \ge 2$, the counting function $Q(x; [1, 1] \cup [k, \infty))$ satisfies
$$\lim_{x \to \infty} \frac{Q(x; [1, 1] \cup [k, \infty))}{x} =
  \prod_p \left(1 - \frac{1}{p^2} + \frac{1}{p^k}\right),$$
and the Euler product converges unconditionally (`HasProd`). -/
theorem tendsto_countExponentSet_singleton_one_union_Ici {k : ℕ} (hk : 2 ≤ k) :
    (∃ d : ℝ,
      HasProd (fun p : Nat.Primes ↦ 1 - 1 / (p : ℝ) ^ 2 + 1 / (p : ℝ) ^ k) d ∧
      Tendsto
        (fun x : ℝ ↦ (countExponentSet (Set.Icc 1 1 ∪ Set.Ici k) x : ℝ) / x) atTop (𝓝 d)) ∧
    Tendsto
      (fun x : ℝ ↦ (countExponentSet (Set.Icc 1 1 ∪ Set.Ici k) x : ℝ) / x) atTop
      (𝓝 (∏' p : Nat.Primes, (1 - 1 / (p : ℝ) ^ 2 + 1 / (p : ℝ) ^ k))) := by
  obtain ⟨d, hprod, hlim⟩ := exists_hasProd_and_tendsto_countZeroPrimeExponentSum_div
    (h := fun α _ ↦ exponentIndicator (Set.Icc 1 1 ∪ Set.Ici k) α)
    (fun i _ _ _ ↦ exponentIndicator_mem_zero_one _ i)
  have hprod' : HasProd (fun p : Nat.Primes ↦ 1 - 1 / (p : ℝ) ^ 2 + 1 / (p : ℝ) ^ k) d :=
    hprod.congr_fun fun p ↦ (eulerFactor_singleton_one_union_Ici hk p.prop).symm
  have hlim' : Tendsto
      (fun x : ℝ ↦ (countExponentSet (Set.Icc 1 1 ∪ Set.Ici k) x : ℝ) / x) atTop (𝓝 d) := by
    simpa only [countExponentSet_eq_countZeroPrimeExponentSum] using hlim
  refine ⟨⟨d, hprod', hlim'⟩, ?_⟩
  rwa [hprod'.tprod_eq]

private lemma eulerFactor_Icc_union_Ici_compl_singleton {k p : ℕ} (hk : 1 ≤ k) (hp : p.Prime) :
    primeExponentEulerFactor
        (fun α _ ↦ exponentIndicator (Set.Icc 1 (k - 1) ∪ Set.Ici (k + 1)) α) p =
      1 - 1 / (p : ℝ) ^ k + 1 / (p : ℝ) ^ (k + 1) := by
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  rw [primeExponentEulerFactor_def]
  have htsum : (∑' i : ℕ,
      (exponentIndicator (Set.Icc 1 (k - 1) ∪ Set.Ici (k + 1)) (i + 1) : ℝ) /
        (p : ℝ) ^ (i + 1)) = 1 / (p : ℝ) ^ k := by
    rw [tsum_eq_single (k - 1)]
    · have hk1 : k - 1 + 1 = k := by omega
      have hnot : k ∉ Set.Icc 1 (k - 1) ∪ Set.Ici (k + 1) := by
        simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ici]
        omega
      rw [hk1, exponentIndicator_of_notMem hnot]
      simp
    · intro i hi
      have hmem : i + 1 ∈ Set.Icc 1 (k - 1) ∪ Set.Ici (k + 1) := by
        simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ici]
        omega
      simp [exponentIndicator_of_mem hmem]
  rw [htsum, pow_succ]
  field_simp [hp0]
  ring

/-- **Theorem 3 Example 3 — Eq. (12) (`main.tex:125`)**:
For every integer $k \ge 1$, the counting function $Q(x; [1, k - 1] \cup [k + 1, \infty))$ of
integers having no prime exponent equal to $k$ satisfies
$$\lim_{x \to \infty} \frac{Q(x; [1, k - 1] \cup [k + 1, \infty))}{x} =
  \prod_p \left(1 - \frac{1}{p^k} + \frac{1}{p^{k+1}}\right),$$
and the Euler product converges unconditionally (`HasProd`). -/
theorem tendsto_countExponentSet_Icc_union_Ici_compl_singleton {k : ℕ} (hk : 1 ≤ k) :
    (∃ d : ℝ,
      HasProd (fun p : Nat.Primes ↦ 1 - 1 / (p : ℝ) ^ k + 1 / (p : ℝ) ^ (k + 1)) d ∧
      Tendsto
        (fun x : ℝ ↦
          (countExponentSet (Set.Icc 1 (k - 1) ∪ Set.Ici (k + 1)) x : ℝ) / x)
        atTop (𝓝 d)) ∧
    Tendsto
      (fun x : ℝ ↦
        (countExponentSet (Set.Icc 1 (k - 1) ∪ Set.Ici (k + 1)) x : ℝ) / x)
      atTop
      (𝓝 (∏' p : Nat.Primes, (1 - 1 / (p : ℝ) ^ k + 1 / (p : ℝ) ^ (k + 1)))) := by
  obtain ⟨d, hprod, hlim⟩ := exists_hasProd_and_tendsto_countZeroPrimeExponentSum_div
    (h := fun α _ ↦ exponentIndicator (Set.Icc 1 (k - 1) ∪ Set.Ici (k + 1)) α)
    (fun i _ _ _ ↦ exponentIndicator_mem_zero_one _ i)
  have hprod' :
      HasProd (fun p : Nat.Primes ↦ 1 - 1 / (p : ℝ) ^ k + 1 / (p : ℝ) ^ (k + 1)) d :=
    hprod.congr_fun fun p ↦ (eulerFactor_Icc_union_Ici_compl_singleton hk p.prop).symm
  have hlim' : Tendsto
      (fun x : ℝ ↦
        (countExponentSet (Set.Icc 1 (k - 1) ∪ Set.Ici (k + 1)) x : ℝ) / x)
      atTop (𝓝 d) := by
    simpa only [countExponentSet_eq_countZeroPrimeExponentSum] using hlim
  refine ⟨⟨d, hprod', hlim'⟩, ?_⟩
  rwa [hprod'.tprod_eq]

private lemma eulerFactor_arithProgOne {ℓ p : ℕ} (hℓ : 1 ≤ ℓ) (hp : p.Prime) :
    primeExponentEulerFactor
        (fun α _ ↦ exponentIndicator (⋃ j : ℕ, Set.Icc (ℓ * j + 1) (ℓ * j + 1)) α) p =
      1 - ((p : ℝ) ^ (ℓ - 1) - 1) / ((p : ℝ) * ((p : ℝ) ^ ℓ - 1)) := by
  let I := ⋃ j : ℕ, Set.Icc (ℓ * j + 1) (ℓ * j + 1)
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hpℓ_gt : 1 < (p : ℝ) ^ ℓ := one_lt_pow₀ hp1 (by omega)
  have hpℓ_sub : (p : ℝ) ^ ℓ - 1 ≠ 0 := by linarith
  rw [primeExponentEulerFactor_eq_one_sub_inv_mul hp (fun i _ ↦ exponentIndicator_mem_zero_one I i)]
  have hinj : Function.Injective (fun j : ℕ ↦ ℓ * j) := mul_right_injective₀ (by omega)
  have hmem_iff : ∀ i : ℕ, i + 1 ∈ I ↔ ∃ j : ℕ, ℓ * j = i := fun i ↦ by
    simp only [I, Set.mem_iUnion, Set.Icc_self, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j, by omega⟩
    · rintro ⟨j, rfl⟩
      exact ⟨j, rfl⟩
  have hcomp_sum : (∑' i : ℕ, (1 - (exponentIndicator I (i + 1) : ℝ)) / (p : ℝ) ^ (i + 1)) =
      ∑' j : ℕ, 1 / (p : ℝ) ^ (ℓ * j + 1) := by
    symm
    have hinj_sum := Function.Injective.tsum_eq
      (f := fun i ↦ (1 - (exponentIndicator I (i + 1) : ℝ)) / (p : ℝ) ^ (i + 1)) hinj fun i hi ↦ by
        rw [Function.mem_support] at hi
        by_contra hnot_range
        apply hi
        have hnot : i + 1 ∉ I := by
          rw [hmem_iff]
          exact fun ⟨j, hj⟩ ↦ hnot_range ⟨j, hj⟩
        rw [exponentIndicator_of_notMem hnot]
        simp
    refine (tsum_congr fun j ↦ ?_).trans hinj_sum
    have hmem : ℓ * j + 1 ∈ I := (hmem_iff (ℓ * j)).mpr ⟨j, rfl⟩
    rw [exponentIndicator_of_mem hmem]
    simp
  have hgeom_val : (∑' j : ℕ, 1 / (p : ℝ) ^ (ℓ * j + 1)) =
      (p : ℝ) ^ (ℓ - 1) / ((p : ℝ) ^ ℓ - 1) := by
    have hlt : 1 / (p : ℝ) ^ ℓ < 1 := (div_lt_one (by positivity)).mpr hpℓ_gt
    have hrew : (fun j : ℕ ↦ 1 / (p : ℝ) ^ (ℓ * j + 1)) =
        fun j : ℕ ↦ (1 / (p : ℝ)) * (1 / (p : ℝ) ^ ℓ) ^ j := by
      ext j
      rw [pow_add, pow_one, pow_mul, one_div_pow]
      field_simp [hp0]
    have hpow_split : (p : ℝ) ^ ℓ = (p : ℝ) * (p : ℝ) ^ (ℓ - 1) := by
      conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega, pow_succ']
    rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hlt]
    have h1sub : 1 - 1 / (p : ℝ) ^ ℓ ≠ 0 := by linarith
    field_simp [hp0, hpℓ_sub, h1sub]
    rw [hpow_split]
  rw [hcomp_sum, hgeom_val]
  have hpow_split : (p : ℝ) ^ ℓ = (p : ℝ) * (p : ℝ) ^ (ℓ - 1) := by
    conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega, pow_succ']
  field_simp [hp0, hpℓ_sub]
  rw [hpow_split]
  ring

/-- **Theorem 3 Example 5 — Eq. (14) (`main.tex:129`)**:
For every positive integer $\ell \ge 1$, the counting function
$Q(x; \bigcup_{j=0}^\infty [\ell j + 1, \ell j + 1])$ of integers whose prime exponents are all
$\equiv 1 \pmod \ell$ satisfies
$$\lim_{x \to \infty} \frac{Q\left(x; \bigcup_{j=0}^\infty [\ell j + 1, \ell j + 1]\right)}{x} =
  \prod_p \left(1 - \frac{p^{\ell - 1} - 1}{p (p^\ell - 1)}\right),$$
and the Euler product converges unconditionally (`HasProd`). -/
theorem tendsto_countExponentSet_arithProgOne {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (∃ d : ℝ,
      HasProd
        (fun p : Nat.Primes ↦
          1 - ((p : ℝ) ^ (ℓ - 1) - 1) / ((p : ℝ) * ((p : ℝ) ^ ℓ - 1))) d ∧
      Tendsto
        (fun x : ℝ ↦
          (countExponentSet (⋃ j : ℕ, Set.Icc (ℓ * j + 1) (ℓ * j + 1)) x : ℝ) / x)
        atTop (𝓝 d)) ∧
    Tendsto
      (fun x : ℝ ↦
        (countExponentSet (⋃ j : ℕ, Set.Icc (ℓ * j + 1) (ℓ * j + 1)) x : ℝ) / x)
      atTop
      (𝓝 (∏' p : Nat.Primes,
        (1 - ((p : ℝ) ^ (ℓ - 1) - 1) / ((p : ℝ) * ((p : ℝ) ^ ℓ - 1))))) := by
  obtain ⟨d, hprod, hlim⟩ := exists_hasProd_and_tendsto_countZeroPrimeExponentSum_div
    (h := fun α _ ↦ exponentIndicator (⋃ j : ℕ, Set.Icc (ℓ * j + 1) (ℓ * j + 1)) α)
    (fun i _ _ _ ↦ exponentIndicator_mem_zero_one _ i)
  have hprod' : HasProd
      (fun p : Nat.Primes ↦
        1 - ((p : ℝ) ^ (ℓ - 1) - 1) / ((p : ℝ) * ((p : ℝ) ^ ℓ - 1))) d :=
    hprod.congr_fun fun p ↦ (eulerFactor_arithProgOne hℓ p.prop).symm
  have hlim' : Tendsto
      (fun x : ℝ ↦
        (countExponentSet (⋃ j : ℕ, Set.Icc (ℓ * j + 1) (ℓ * j + 1)) x : ℝ) / x)
      atTop (𝓝 d) := by
    simpa only [countExponentSet_eq_countZeroPrimeExponentSum] using hlim
  refine ⟨⟨d, hprod', hlim'⟩, ?_⟩
  rwa [hprod'.tprod_eq]

/-- The union $\bigcup_{j=0}^\infty [2j + 1, 2j + 1]$ equals the set `{m : ℕ | Odd m}` of odd
natural numbers (`main.tex:127, 131`). -/
theorem iUnion_two_mul_add_one_eq_odd :
    (⋃ j : ℕ, Set.Icc (2 * j + 1) (2 * j + 1)) = {m : ℕ | Odd m} := by
  ext m
  simp [Odd]

/-- **Theorem 3 Example 4 — Eq. (13) (`main.tex:126-131`, Exponentially Odd Numbers,
OEIS A065463)**:
The natural density of exponentially odd integers (integers all of whose prime-factorization
exponents are odd) is
$$\lim_{x \to \infty} \frac{Q\left(x; \bigcup_{j=0}^\infty [2j + 1, 2j + 1]\right)}{x} =
  \prod_p \left(1 - \frac{1}{p(p + 1)}\right),$$
and the Euler product converges unconditionally (`HasProd`). -/
theorem tendsto_countExponentSet_exponentiallyOdd :
    (∃ d : ℝ,
      HasProd (fun p : Nat.Primes ↦ 1 - 1 / ((p : ℝ) * ((p : ℝ) + 1))) d ∧
      Tendsto
        (fun x : ℝ ↦
          (countExponentSet (⋃ j : ℕ, Set.Icc (2 * j + 1) (2 * j + 1)) x : ℝ) / x)
        atTop (𝓝 d)) ∧
    Tendsto
      (fun x : ℝ ↦
        (countExponentSet (⋃ j : ℕ, Set.Icc (2 * j + 1) (2 * j + 1)) x : ℝ) / x)
      atTop
      (𝓝 (∏' p : Nat.Primes, (1 - 1 / ((p : ℝ) * ((p : ℝ) + 1))))) := by
  obtain ⟨⟨d, hprod, hlim⟩, _⟩ := tendsto_countExponentSet_arithProgOne (ℓ := 2) (by omega)
  have hfac_eq : ∀ p : Nat.Primes,
      1 - ((p : ℝ) ^ (2 - 1) - 1) / ((p : ℝ) * ((p : ℝ) ^ 2 - 1)) =
        1 - 1 / ((p : ℝ) * ((p : ℝ) + 1)) := fun p ↦ by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
    have hp0 : (p : ℝ) ≠ 0 := by positivity
    have hsub0 : (p : ℝ) - 1 ≠ 0 := by linarith
    have hadd0 : (p : ℝ) + 1 ≠ 0 := by positivity
    have hsq : (p : ℝ) ^ 2 - 1 = ((p : ℝ) - 1) * ((p : ℝ) + 1) := by ring
    simp only [Nat.reduceSub, pow_one, hsq]
    field_simp [hp0, hsub0, hadd0]
  have hprod' : HasProd (fun p : Nat.Primes ↦ 1 - 1 / ((p : ℝ) * ((p : ℝ) + 1))) d :=
    hprod.congr_fun fun p ↦ (hfac_eq p).symm
  refine ⟨⟨d, hprod', hlim⟩, ?_⟩
  rwa [hprod'.tprod_eq]

/-- Asymptotic natural density of exponentially odd numbers (OEIS A065463, `main.tex:127, 131`). -/
theorem hasAsymptoticDensity_exponentiallyOdd :
    ProbabilityTheory.HasAsymptoticDensity
      {m : ℕ | 1 ≤ m ∧ ∀ p ∈ m.primeFactors, Odd (m.factorization p)}
      (∏' p : Nat.Primes, (1 - 1 / ((p : ℝ) * ((p : ℝ) + 1)))) := by
  have hlim := tendsto_countExponentSet_exponentiallyOdd.2
  rw [iUnion_two_mul_add_one_eq_odd] at hlim
  refine @hasAsymptoticDensity_of_tendsto_card_Icc_div
    (fun m ↦ ∀ p ∈ m.primeFactors, Odd (m.factorization p))
    (Classical.decPred _) _ ?_
  refine hlim.congr fun x ↦ ?_
  rw [countExponentSet_def]
  rfl

/-! ### Theorem 4 Examples 1 and 2: $k$th-Power-Free Coprime Integers (`main.tex:151-171`) -/

/-- The indicator $h(\alpha, p)$ of Example 2 (`main.tex:163-168`, Eq. (20)):
$1$ if $p \in S$, $1$ if $\alpha \ge k$, and $0$ if $p \notin S$ and $\alpha < k$. -/
def kFreeCoprimeFinsetH (S : Finset ℕ) (k α p : ℕ) : ℕ :=
  if p ∈ S then 1 else if k ≤ α then 1 else 0

/-- Definitional expansion of `kFreeCoprimeFinsetH`. -/
theorem kFreeCoprimeFinsetH_def (S : Finset ℕ) (k α p : ℕ) :
    kFreeCoprimeFinsetH S k α p = if p ∈ S then 1 else if k ≤ α then 1 else 0 := by rfl

theorem kFreeCoprimeFinsetH_mem_zero_one (S : Finset ℕ) (k α p : ℕ) :
    kFreeCoprimeFinsetH S k α p = 0 ∨ kFreeCoprimeFinsetH S k α p = 1 := by
  simp only [kFreeCoprimeFinsetH]
  by_cases hp : p ∈ S
  · right
    simp [hp]
  · by_cases hk : k ≤ α
    · right
      simp [hp, hk]
    · left
      simp [hp, hk]

/-- Arithmetic characterization of Example 2 (`main.tex:162`): for $n \ge 1$, $k \ge 1$, and a
finite set $S$ of primes, `primeExponentSum (kFreeCoprimeFinsetH S k) n = 0` holds iff $n$ is
$k$th-power-free and coprime to every $q \in S$. -/
theorem primeExponentSum_kFreeCoprimeFinsetH_eq_zero_iff {S : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime) {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    primeExponentSum (kFreeCoprimeFinsetH S k) n = 0 ↔
      (∀ p : ℕ, p.Prime → ¬ p ^ k ∣ n) ∧ ∀ q ∈ S, n.Coprime q := by
  have hn0 : n ≠ 0 := by omega
  rw [primeExponentSum_eq_zero_iff]
  constructor
  · intro hzero
    refine ⟨fun p hp hdvd ↦ ?_, fun q hqS ↦ ?_⟩
    · have hp_dvd : p ∣ n := (dvd_pow_self p (by omega : k ≠ 0)).trans hdvd
      have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, hn0⟩
      have hle : k ≤ n.factorization p :=
        (hp.pow_dvd_iff_le_factorization hn0).mp hdvd
      have hz := hzero p hmem
      simp only [kFreeCoprimeFinsetH, hle, ↓reduceIte] at hz
      by_cases hpS : p ∈ S
      · simp [hpS] at hz
      · simp [hpS] at hz
    · have hq_prime : q.Prime := hS q hqS
      rw [Nat.coprime_comm, hq_prime.coprime_iff_not_dvd]
      intro hdvd
      have hmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_prime, hdvd, hn0⟩
      have hz := hzero q hmem
      simp [kFreeCoprimeFinsetH, hqS] at hz
  · rintro ⟨hfree, hcop⟩ p hp_mem
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
    have hp_notMem : p ∉ S := by
      intro hpS
      have hc := (hp.coprime_iff_not_dvd.mp (hcop p hpS).symm)
      exact hc hp_dvd
    have hlt : n.factorization p < k := by
      by_contra! hge
      exact hfree p hp ((hp.pow_dvd_iff_le_factorization hn0).mpr hge)
    have hnot_le : ¬ k ≤ n.factorization p := by omega
    simp [kFreeCoprimeFinsetH, hp_notMem, hnot_le]

private lemma eulerFactor_kFreeCoprimeFinsetH {S : Finset ℕ} {k p : ℕ}
    (hk : 2 ≤ k) (hp : p.Prime) :
    primeExponentEulerFactor (kFreeCoprimeFinsetH S k) p =
      if p ∈ S then 1 - 1 / (p : ℝ) else 1 - 1 / (p : ℝ) ^ k := by
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hsub0 : (p : ℝ) - 1 ≠ 0 := by linarith
  by_cases hpS : p ∈ S
  · simp only [hpS, ↓reduceIte, primeExponentEulerFactor_def]
    have h1 : (fun i : ℕ ↦ (kFreeCoprimeFinsetH S k (i + 1) p : ℝ) / (p : ℝ) ^ (i + 1)) =
        fun i : ℕ ↦ 1 / (p : ℝ) ^ (i + 1) := by
      ext i
      simp [kFreeCoprimeFinsetH, hpS]
    rw [h1, tsum_one_div_prime_pow_succ hp]
    field_simp [hp0, hsub0]
  · simp only [hpS, ↓reduceIte]
    rw [primeExponentEulerFactor_eq_one_sub_inv_mul hp
      (fun i _ ↦ kFreeCoprimeFinsetH_mem_zero_one S k i p)]
    have htsum : (∑' i : ℕ,
        (1 - (kFreeCoprimeFinsetH S k (i + 1) p : ℝ)) / (p : ℝ) ^ (i + 1)) =
        ∑ i ∈ Finset.range (k - 1), 1 / (p : ℝ) ^ (i + 1) := by
      rw [tsum_eq_sum (s := Finset.range (k - 1))]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hlt : ¬ k ≤ i + 1 := by
          have := Finset.mem_range.mp hi
          omega
        simp [kFreeCoprimeFinsetH, hpS, hlt]
      · intro i hi
        have hge : k ≤ i + 1 := by
          simp only [Finset.mem_range] at hi
          omega
        simp [kFreeCoprimeFinsetH, hpS, hge]
    have htele : (1 - 1 / (p : ℝ)) * (1 + ∑ i ∈ Finset.range (k - 1), 1 / (p : ℝ) ^ (i + 1)) =
        1 - 1 / (p : ℝ) ^ k := by
      have hind : ∀ m : ℕ,
          (1 - 1 / (p : ℝ)) * (1 + ∑ i ∈ Finset.range m, 1 / (p : ℝ) ^ (i + 1)) =
            1 - 1 / (p : ℝ) ^ (m + 1) := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ← add_assoc, mul_add, ih]
          simp only [pow_succ']
          ring
      rw [hind (k - 1), show k - 1 + 1 = k by omega]
    rw [htsum, htele]

/-- **Theorem 4 Example 2 — Eqs. (20)–(21) (`main.tex:161-171`)**:
Let $S$ be any finite set of primes and $k \ge 2$. Then the natural density of $k$th-power-free
integers coprime to all $q \in S$ is
$$\lim_{x \to \infty} \frac{Q(x; h)}{x} =
  \frac{1}{\zeta(k)} \prod_{q \in S} \frac{q^k - q^{k-1}}{q^k - 1}.$$ -/
theorem tendsto_example2_kFreeCoprimeFinset {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime)
    {k : ℕ} (hk : 2 ≤ k) :
    Tendsto
      (fun x : ℝ ↦ (countZeroPrimeExponentSum (kFreeCoprimeFinsetH S k) x : ℝ) / x)
      atTop
      (𝓝 ((1 / (riemannZeta k).re) *
        ∏ q ∈ S, (((q : ℝ) ^ k - (q : ℝ) ^ (k - 1)) / ((q : ℝ) ^ k - 1)))) := by
  let T : Finset Nat.Primes := S.subtype Nat.Prime
  have h4 := tendsto_countZeroPrimeExponentSum_div
    (h := kFreeCoprimeFinsetH S k)
    (fun i _ p _ ↦ kFreeCoprimeFinsetH_mem_zero_one S k i p)
  simp_rw [← primeExponentEulerFactor_def] at h4
  have hmod := hasProd_modify_finset_from_zeta hk T
    (f := fun p ↦ primeExponentEulerFactor (kFreeCoprimeFinsetH S k) p)
    fun p hpT ↦ by
      have hpS : (p : ℕ) ∉ S := by
        intro hm
        exact hpT (Finset.mem_subtype.mpr hm)
      rw [eulerFactor_kFreeCoprimeFinsetH hk p.prop]
      simp [hpS]
  rw [hmod.tprod_eq] at h4
  convert h4 using 2
  congr 1
  have hbij : (∏ p ∈ T,
      (primeExponentEulerFactor (kFreeCoprimeFinsetH S k) p / (1 - 1 / (p : ℝ) ^ k))) =
      ∏ q ∈ S, (((q : ℝ) ^ k - (q : ℝ) ^ (k - 1)) / ((q : ℝ) ^ k - 1)) := by
    symm
    refine Finset.prod_bij (fun q hq ↦ (⟨q, hS q hq⟩ : Nat.Primes))
      (fun q hq ↦ Finset.mem_subtype.mpr hq)
      (fun q₁ _ q₂ _ h ↦ congrArg Subtype.val h)
      (fun p hp ↦ ⟨p.1, Finset.mem_subtype.mp hp, Subtype.ext rfl⟩)
      fun q hq ↦ ?_
    have hq_prime : q.Prime := hS q hq
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_prime.two_le
    have hq0 : (q : ℝ) ≠ 0 := by positivity
    have hqk_gt : 1 < (q : ℝ) ^ k := one_lt_pow₀ (by linarith) (by omega)
    have hqk_sub : (q : ℝ) ^ k - 1 ≠ 0 := by linarith
    have h1sub : 1 - 1 / (q : ℝ) ^ k ≠ 0 := (one_sub_inv_prime_pow_pos hq_prime (by omega)).ne'
    have hpow_split : (q : ℝ) ^ k = (q : ℝ) * (q : ℝ) ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    dsimp only
    rw [eulerFactor_kFreeCoprimeFinsetH hk hq_prime]
    simp only [hq, ↓reduceIte]
    field_simp [hq0, hqk_sub, h1sub]
    rw [hpow_split]
    ring
  exact hbij.symm

/-- The indicator $h(\alpha, p)$ of Example 1 (`main.tex:152-157`, Eq. (18)):
$1$ if $p \le q$, $1$ if $p > q$ and $\alpha \ge k$, and $0$ if $p > q$ and $\alpha < k$. -/
def kFreeCoprimePrimorialH (q k α p : ℕ) : ℕ :=
  if p ≤ q then 1 else if k ≤ α then 1 else 0

/-- Definitional expansion of `kFreeCoprimePrimorialH`. -/
theorem kFreeCoprimePrimorialH_def (q k α p : ℕ) :
    kFreeCoprimePrimorialH q k α p = if p ≤ q then 1 else if k ≤ α then 1 else 0 := by rfl

/-- On prime arguments $p$, `kFreeCoprimePrimorialH q k α p` coincides with
`kFreeCoprimeFinsetH q.primesLE k α p`. -/
theorem kFreeCoprimePrimorialH_eq_finset {q k α p : ℕ} (hp : p.Prime) :
    kFreeCoprimePrimorialH q k α p = kFreeCoprimeFinsetH q.primesLE k α p := by
  simp [kFreeCoprimePrimorialH, kFreeCoprimeFinsetH, Nat.mem_primesLE, hp]

/-- Arithmetic characterization of Example 1 (`main.tex:151`): for $n \ge 1$ and $k \ge 1$,
`primeExponentSum (kFreeCoprimePrimorialH q k) n = 0` holds iff $n$ is $k$th-power-free and
$\gcd(n, q\#) = 1$. -/
theorem primeExponentSum_kFreeCoprimePrimorialH_eq_zero_iff {q k n : ℕ}
    (hk : 1 ≤ k) (hn : 1 ≤ n) :
    primeExponentSum (kFreeCoprimePrimorialH q k) n = 0 ↔
      (∀ p : ℕ, p.Prime → ¬ p ^ k ∣ n) ∧ n.Coprime (primorial q) := by
  have heq : primeExponentSum (kFreeCoprimePrimorialH q k) n =
      primeExponentSum (kFreeCoprimeFinsetH q.primesLE k) n := by
    rw [primeExponentSum_def, primeExponentSum_def]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    exact kFreeCoprimePrimorialH_eq_finset (Nat.prime_of_mem_primeFactors hp)
  rw [heq, primeExponentSum_kFreeCoprimeFinsetH_eq_zero_iff
    (fun r hr ↦ (Nat.mem_primesLE.mp hr).2) hk hn]
  refine and_congr_right' ?_
  rw [Nat.coprime_iff_gcd_eq_one]
  constructor
  · intro hcop
    by_contra hne
    obtain ⟨p, hp, hdvd_gcd⟩ := Nat.exists_prime_and_dvd hne
    have hdvd_n : p ∣ n := hdvd_gcd.trans (Nat.gcd_dvd_left n (primorial q))
    have hdvd_prim : p ∣ primorial q := hdvd_gcd.trans (Nat.gcd_dvd_right n (primorial q))
    have hple : p ≤ q := (hp.dvd_primorial_iff).mp hdvd_prim
    have hp_mem : p ∈ q.primesLE := Nat.mem_primesLE.mpr ⟨hple, hp⟩
    exact (hp.coprime_iff_not_dvd.mp (hcop p hp_mem).symm) hdvd_n
  · intro hgcd r hr
    rcases Nat.mem_primesLE.mp hr with ⟨hrle, hrp⟩
    rw [Nat.coprime_comm, hrp.coprime_iff_not_dvd]
    intro hdvd_n
    have hdvd_prim : r ∣ primorial q := hrp.dvd_primorial_iff.mpr hrle
    have hdvd_one : r ∣ 1 := hgcd ▸ Nat.dvd_gcd hdvd_n hdvd_prim
    exact hrp.not_dvd_one hdvd_one

/-- **Theorem 4 Example 1 — Eqs. (18)–(19) (`main.tex:151-160`)**:
For any $q \in \mathbb{N}$ (in particular any prime $q$) and integer $k \ge 2$, the natural density
of $k$th-power-free integers coprime to $q\#$ satisfies
$$\lim_{x \to \infty} \frac{Q(x; h)}{x} =
  \frac{\prod_{p \le q} (1 - 1/p)}{\zeta(k) \prod_{p \le q} (1 - 1/p^k)}.$$ -/
theorem tendsto_example1_kFreeCoprimePrimorial (q : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    Tendsto
      (fun x : ℝ ↦ (countZeroPrimeExponentSum (kFreeCoprimePrimorialH q k) x : ℝ) / x)
      atTop
      (𝓝 ((∏ p ∈ q.primesLE, (1 - 1 / (p : ℝ))) /
        ((riemannZeta k).re * ∏ p ∈ q.primesLE, (1 - 1 / (p : ℝ) ^ k)))) := by
  have hS : ∀ r ∈ q.primesLE, r.Prime := fun r hr ↦ (Nat.mem_primesLE.mp hr).2
  have h2 := tendsto_example2_kFreeCoprimeFinset hS hk
  have hcount : ∀ x : ℝ,
      countZeroPrimeExponentSum (kFreeCoprimePrimorialH q k) x =
        countZeroPrimeExponentSum (kFreeCoprimeFinsetH q.primesLE k) x := fun x ↦ by
    simp only [countZeroPrimeExponentSum_def]
    congr 1
    refine Finset.filter_congr fun n _ ↦ ?_
    have hsum : primeExponentSum (kFreeCoprimePrimorialH q k) n =
        primeExponentSum (kFreeCoprimeFinsetH q.primesLE k) n := by
      rw [primeExponentSum_def, primeExponentSum_def]
      exact Finset.sum_congr rfl fun p hp ↦
        kFreeCoprimePrimorialH_eq_finset (Nat.prime_of_mem_primeFactors hp)
    rw [hsum]
  simp_rw [hcount]
  convert h2 using 2
  have hzeta_ne : (riemannZeta k).re ≠ 0 :=
    (hasProd_one_sub_inv_prime_pow_eq_inv_riemannZeta hk).1.ne'
  have hprod_ne : (∏ p ∈ q.primesLE, (1 - 1 / (p : ℝ) ^ k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp ↦
      (one_sub_inv_prime_pow_pos (hS p hp) (by omega)).ne'
  have hratio_prod : (∏ p ∈ q.primesLE, (((p : ℝ) ^ k - (p : ℝ) ^ (k - 1)) / ((p : ℝ) ^ k - 1))) =
      (∏ p ∈ q.primesLE, (1 - 1 / (p : ℝ))) /
        (∏ p ∈ q.primesLE, (1 - 1 / (p : ℝ) ^ k)) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_prime := hS p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    have hp0 : (p : ℝ) ≠ 0 := by positivity
    have hpk_gt : 1 < (p : ℝ) ^ k := one_lt_pow₀ (by linarith) (by omega)
    have hpk_sub : (p : ℝ) ^ k - 1 ≠ 0 := by linarith
    have h1sub : 1 - 1 / (p : ℝ) ^ k ≠ 0 :=
      (one_sub_inv_prime_pow_pos hp_prime (by omega)).ne'
    have hpow_split : (p : ℝ) ^ k = (p : ℝ) * (p : ℝ) ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    field_simp [hp0, hpk_sub, h1sub]
    rw [hpow_split]
    ring
  rw [hratio_prod]
  field_simp [hzeta_ne, hprod_ne]

/-! ### Theorem 4 Example 3: At Most One Prime Exponent $\ge k$ (`main.tex:172-179`) -/

/-- The indicator $h_{p_0, k}(\alpha, q)$ for the first step of Example 3 (`main.tex:174`):
prime $p_0$ may appear to any power, and every other prime $q \ne p_0$ must have exponent $< k$. -/
def kFreeExceptPrimeH (p₀ k α q : ℕ) : ℕ :=
  if q ≠ p₀ ∧ k ≤ α then 1 else 0

/-- Definitional expansion of `kFreeExceptPrimeH`. -/
theorem kFreeExceptPrimeH_def (p₀ k α q : ℕ) :
    kFreeExceptPrimeH p₀ k α q = if q ≠ p₀ ∧ k ≤ α then 1 else 0 := by rfl

theorem kFreeExceptPrimeH_mem_zero_one (p₀ k α q : ℕ) :
    kFreeExceptPrimeH p₀ k α q = 0 ∨ kFreeExceptPrimeH p₀ k α q = 1 := by
  simp only [kFreeExceptPrimeH]
  by_cases h : q ≠ p₀ ∧ k ≤ α
  · right
    simp [h]
  · left
    simp [h]

/-- The density $\rho_p = \frac{1}{\zeta(k)} \frac{p^k}{p^k - 1}$ in Eq. (22) (`main.tex:176`). -/
noncomputable def rhoPrime (k p : ℕ) : ℝ :=
  (1 / (riemannZeta k).re) * ((p : ℝ) ^ k / ((p : ℝ) ^ k - 1))

/-- Definitional expansion of `rhoPrime`. -/
theorem rhoPrime_def (k p : ℕ) :
    rhoPrime k p = (1 / (riemannZeta k).re) * ((p : ℝ) ^ k / ((p : ℝ) ^ k - 1)) := by rfl

private lemma eulerFactor_kFreeExceptPrimeH {p₀ k q : ℕ} (hk : 2 ≤ k) (hq : q.Prime) :
    primeExponentEulerFactor (kFreeExceptPrimeH p₀ k) q =
      if q = p₀ then 1 else 1 - 1 / (q : ℝ) ^ k := by
  by_cases hqp : q = p₀
  · subst hqp
    simp [primeExponentEulerFactor_def, kFreeExceptPrimeH]
  · simp only [hqp, ↓reduceIte]
    have heq : primeExponentEulerFactor (kFreeExceptPrimeH p₀ k) q =
        primeExponentEulerFactor (kFreeCoprimeFinsetH ∅ k) q := by
      simp only [primeExponentEulerFactor_def, kFreeExceptPrimeH, kFreeCoprimeFinsetH,
        Finset.notMem_empty, ↓reduceIte, hqp, ne_eq, not_false_eq_true, true_and]
    rw [heq, eulerFactor_kFreeCoprimeFinsetH hk hq]
    simp

/-- **Theorem 4 Example 3, Part 1 — Eq. (22) (`main.tex:174-176`)**:
For any prime $p$ and integer $k \ge 2$, the natural density of integers whose prime factorization
can have any exponent at $p$ and has exponents $< k$ at all other primes is
$$\rho_p = \frac{1}{\zeta(k)} \frac{p^k}{p^k - 1}.$$ -/
theorem tendsto_example3_rhoPrime {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 2 ≤ k) :
    Tendsto
      (fun x : ℝ ↦ (countZeroPrimeExponentSum (kFreeExceptPrimeH p k) x : ℝ) / x)
      atTop (𝓝 (rhoPrime k p)) := by
  let pP : Nat.Primes := ⟨p, hp⟩
  have h4 := tendsto_countZeroPrimeExponentSum_div
    (h := kFreeExceptPrimeH p k)
    (fun i _ q _ ↦ kFreeExceptPrimeH_mem_zero_one p k i q)
  simp_rw [← primeExponentEulerFactor_def] at h4
  have hmod := hasProd_modify_finset_from_zeta hk ({pP} : Finset Nat.Primes)
    (f := fun q ↦ primeExponentEulerFactor (kFreeExceptPrimeH p k) q)
    fun q hq ↦ by
      have hne : (q : ℕ) ≠ p := by
        intro heq
        exact hq (Finset.mem_singleton.mpr (Subtype.ext heq))
      rw [eulerFactor_kFreeExceptPrimeH hk q.prop]
      simp [hne]
  rw [hmod.tprod_eq, Finset.prod_singleton] at h4
  convert h4 using 2
  rw [rhoPrime_def]
  congr 1
  change (p : ℝ) ^ k / ((p : ℝ) ^ k - 1) =
    primeExponentEulerFactor (kFreeExceptPrimeH p k) p / (1 - 1 / (p : ℝ) ^ k)
  rw [eulerFactor_kFreeExceptPrimeH hk hp]
  simp only [↓reduceIte]
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hpk_pos : (0 : ℝ) < (p : ℝ) ^ k := by positivity
  have hpk_gt : 1 < (p : ℝ) ^ k := one_lt_pow₀ (by linarith) (by omega)
  have hpk_sub : (p : ℝ) ^ k - 1 ≠ 0 := by linarith
  have h1sub : 1 - 1 / (p : ℝ) ^ k ≠ 0 := (one_sub_inv_prime_pow_pos hp (by omega)).ne'
  field_simp [hpk_pos.ne', hpk_sub, h1sub]

/-- Predicate for Example 3 (`main.tex:173`): positive integers $n$ in whose prime factorization at
most one prime has exponent $\ge k$ (and all other prime exponents are $< k$). -/
def IsAtMostOnePowerGe (k n : ℕ) : Prop :=
  (n.primeFactors.filter fun p ↦ k ≤ n.factorization p).card ≤ 1

/-- Definitional expansion of `IsAtMostOnePowerGe`. -/
theorem isAtMostOnePowerGe_def (k n : ℕ) :
    IsAtMostOnePowerGe k n =
      ((n.primeFactors.filter fun p ↦ k ≤ n.factorization p).card ≤ 1) := by rfl

/-- Decidability of `IsAtMostOnePowerGe k`. -/
local instance instDecidableIsAtMostOnePowerGe (k : ℕ) :
    DecidablePred (IsAtMostOnePowerGe k) := fun n ↦
  decidable_of_iff _ (Iff.of_eq (isAtMostOnePowerGe_def k n).symm)

/-- Equivalence between `IsAtMostOnePowerGe k n` and the verbal specification in `main.tex:173`:
there exists a prime (or integer) $p_0$ such that every other prime factor $q \ne p_0$ of $n$ has
exponent $< k$. -/
theorem isAtMostOnePowerGe_iff_exists {k n : ℕ} :
    IsAtMostOnePowerGe k n ↔
      ∃ p₀ : ℕ, ∀ q ∈ n.primeFactors, q ≠ p₀ → n.factorization q < k := by
  rw [isAtMostOnePowerGe_def]
  let B := n.primeFactors.filter fun p ↦ k ≤ n.factorization p
  change B.card ≤ 1 ↔ _
  constructor
  · intro hcard
    by_cases hne : B.Nonempty
    · rcases hne with ⟨p₀, hp₀⟩
      refine ⟨p₀, fun q hq hqp ↦ ?_⟩
      by_contra! hge
      have hqB : q ∈ B := Finset.mem_filter.mpr ⟨hq, hge⟩
      exact hqp (Finset.card_le_one.mp hcard q hqB p₀ hp₀)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨2, fun q hq _ ↦ ?_⟩
      by_contra! hge
      have hqB : q ∈ B := Finset.mem_filter.mpr ⟨hq, hge⟩
      rw [hne] at hqB
      exact Finset.notMem_empty q hqB
  · rintro ⟨p₀, hp₀⟩
    have hsub : B ⊆ {p₀} := fun q hq ↦ by
      rcases Finset.mem_filter.mp hq with ⟨hq_fac, hge⟩
      by_contra hne
      have hqp : q ≠ p₀ := Finset.notMem_singleton.mp hne
      have hlt := hp₀ q hq_fac hqp
      omega
    exact (Finset.card_le_card hsub).trans (by simp)

/-- Unconditional concrete witness: $n = 4 = 2^2$ satisfies `IsAtMostOnePowerGe 2 4` with one
prime exponent $\ge 2$. -/
theorem isAtMostOnePowerGe_four : IsAtMostOnePowerGe 2 4 := by
  rw [isAtMostOnePowerGe_iff_exists]
  refine ⟨2, fun q hq hne ↦ ?_⟩
  have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
  rw [h4, Nat.primeFactors_prime_pow (by omega) Nat.prime_two] at hq
  exact False.elim (hne (Finset.mem_singleton.mp hq))

/-- Counting function of integers $1 \le n \le x$ satisfying `IsAtMostOnePowerGe k n`
(`main.tex:173`). -/
noncomputable def countAtMostOnePowerGe (k : ℕ) (x : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter (IsAtMostOnePowerGe k)).card

/-- Definitional expansion of `countAtMostOnePowerGe`. -/
theorem countAtMostOnePowerGe_def (k : ℕ) (x : ℝ) :
    countAtMostOnePowerGe k x =
      ((Finset.Icc 1 ⌊x⌋₊).filter (IsAtMostOnePowerGe k)).card := by rfl

/-- Summability of $\sum_{p \in \mathbb{P}} 1 / p^k$ and $\sum_{p \in \mathbb{P}} 1 / (p^k - 1)$
for $k \ge 2$ (`main.tex:178`). -/
theorem summable_one_div_prime_pow_and_sub_one {k : ℕ} (hk : 2 ≤ k) :
    Summable (fun p : Nat.Primes ↦ 1 / (p : ℝ) ^ k) ∧
      Summable (fun p : Nat.Primes ↦ 1 / ((p : ℝ) ^ k - 1)) := by
  have hzeta2 : Summable fun p : Nat.Primes ↦ 1 / (p : ℝ) ^ 2 :=
    (hasSum_zeta_two.summable.comp_injective Nat.Primes.coe_nat_injective).congr fun p ↦ by simp
  have hsum_k : Summable fun p : Nat.Primes ↦ 1 / (p : ℝ) ^ k := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun p ↦ ?_) hzeta2
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
      linarith
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hp1 hk)
  refine ⟨hsum_k, ?_⟩
  refine Summable.of_nonneg_of_le
    (fun p ↦ by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
      have hgt : 1 < (p : ℝ) ^ k := one_lt_pow₀ (by linarith) (by omega)
      exact div_nonneg zero_le_one (by linarith))
    (fun p ↦ ?_) (hsum_k.mul_left 2)
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
  have hpk_ge2 : (2 : ℝ) ≤ (p : ℝ) ^ k := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ (p : ℝ) ^ k := pow_le_pow_left₀ (by positivity) hp2 k
  have hhalf : (p : ℝ) ^ k / 2 ≤ (p : ℝ) ^ k - 1 := by linarith
  calc 1 / ((p : ℝ) ^ k - 1) ≤ 1 / ((p : ℝ) ^ k / 2) :=
        one_div_le_one_div_of_le (by positivity) hhalf
    _ = 2 * (1 / (p : ℝ) ^ k) := by ring

private lemma rhoPrime_sub_inv_zeta_eq {k p : ℕ} (hk : 2 ≤ k) (hp : p.Prime) :
    rhoPrime k p - 1 / (riemannZeta k).re =
      (1 / (riemannZeta k).re) * (1 / ((p : ℝ) ^ k - 1)) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hgt : 1 < (p : ℝ) ^ k := one_lt_pow₀ (by linarith) (by omega)
  have hsub : (p : ℝ) ^ k - 1 ≠ 0 := by linarith
  rw [rhoPrime_def]
  field_simp [hsub]
  ring

private lemma card_filter_dvd_le (N m : ℕ) :
    ((Finset.Icc 1 N).filter fun n ↦ m ∣ n).card ≤ N / m := by
  have hcard : (Finset.Icc 1 (N / m)).card = N / m := by simp
  rw [← hcard]
  refine Finset.card_le_card_of_injOn (fun n ↦ n / m) (fun n hn ↦ ?_) (fun a ha b hb hab ↦ ?_)
  · rcases Finset.mem_filter.mp hn with ⟨hnIcc, hdvd⟩
    rcases Finset.mem_Icc.mp hnIcc with ⟨h1, hN⟩
    refine Finset.mem_Icc.mpr ⟨?_, Nat.div_le_div_right hN⟩
    by_contra hlt
    have h0 : n / m = 0 := Nat.lt_one_iff.mp (not_le.mp hlt)
    have hmul := Nat.mul_div_cancel' hdvd
    rw [h0, mul_zero] at hmul
    omega
  · have ha_dvd : m ∣ a := (Finset.mem_filter.mp ha).2
    have hb_dvd : m ∣ b := (Finset.mem_filter.mp hb).2
    dsimp only at hab
    calc a = m * (a / m) := (Nat.mul_div_cancel' ha_dvd).symm
      _ = m * (b / m) := by rw [hab]
      _ = b := Nat.mul_div_cancel' hb_dvd

/-- **Theorem 4 Example 3, Part 2 — Eq. (23) (`main.tex:173, 178`)**:
For every integer $k \ge 2$, the natural density $\rho$ of positive integers having at most one
prime-factorization exponent $\ge k$ exists and satisfies both identities of Eq. (23):
$$\lim_{x \to \infty} \frac{\text{countAtMostOnePowerGe } k\ x}{x} =
  \frac{1}{\zeta(k)} + \sum_{p \in \mathbb{P}} \left(\rho_p - \frac{1}{\zeta(k)}\right) =
  \frac{1}{\zeta(k)} \left(1 + \sum_{p \in \mathbb{P}} \frac{1}{p^k - 1}\right).$$ -/
theorem tendsto_example3_atMostOnePowerGe {k : ℕ} (hk : 2 ≤ k) :
    let ρ := 1 / (riemannZeta k).re +
      ∑' p : Nat.Primes, (rhoPrime k p - 1 / (riemannZeta k).re)
    Summable (fun p : Nat.Primes ↦ rhoPrime k p - 1 / (riemannZeta k).re) ∧
      ρ = (1 / (riemannZeta k).re) *
          (1 + ∑' p : Nat.Primes, 1 / ((p : ℝ) ^ k - 1)) ∧
      Tendsto (fun x : ℝ ↦ (countAtMostOnePowerGe k x : ℝ) / x) atTop (𝓝 ρ) := by
  intro ρ
  obtain ⟨hsum_pk, hsum_sub1⟩ := summable_one_div_prime_pow_and_sub_one hk
  have hsum_diff : Summable fun p : Nat.Primes ↦ rhoPrime k p - 1 / (riemannZeta k).re :=
    (hsum_sub1.mul_left (1 / (riemannZeta k).re)).congr fun p ↦
      (rhoPrime_sub_inv_zeta_eq hk p.prop).symm
  have hρ_eq : ρ = (1 / (riemannZeta k).re) *
      (1 + ∑' p : Nat.Primes, 1 / ((p : ℝ) ^ k - 1)) := by
    dsimp only [ρ]
    have htsum_eq : (∑' p : Nat.Primes, (rhoPrime k p - 1 / (riemannZeta k).re)) =
        (1 / (riemannZeta k).re) * ∑' p : Nat.Primes, 1 / ((p : ℝ) ^ k - 1) := by
      rw [← tsum_mul_left]
      exact tsum_congr fun p ↦ rhoPrime_sub_inv_zeta_eq hk p.prop
    rw [htsum_eq]
    ring
  refine ⟨hsum_diff, hρ_eq, ?_⟩
  -- Define A₀ (k-free integers) and B_p (at-most-one-power-ge with unique heavy prime p)
  let A₀ : ℕ → Finset ℕ := fun N ↦
    (Finset.Icc 1 N).filter fun n ↦ ∀ q ∈ n.primeFactors, n.factorization q < k
  let A_p : Nat.Primes → ℕ → Finset ℕ := fun p N ↦
    (Finset.Icc 1 N).filter fun n ↦
      ∀ q ∈ n.primeFactors, q ≠ (p : ℕ) → n.factorization q < k
  let B_p : Nat.Primes → ℕ → Finset ℕ := fun p N ↦
    (Finset.Icc 1 N).filter fun n ↦
      k ≤ n.factorization p ∧ ∀ q ∈ n.primeFactors, q ≠ (p : ℕ) → n.factorization q < k
  have hA₀_lim : Tendsto (fun x : ℝ ↦ ((A₀ ⌊x⌋₊).card : ℝ) / x) atTop
      (𝓝 (1 / (riemannZeta k).re)) := by
    obtain ⟨hlim, hzeta, _⟩ := tendsto_countExponentSet_Icc_one (k := k - 1) (by omega)
    rw [hzeta] at hlim
    have hk_cast : ((k - 1 : ℕ) : ℂ) + 1 = (k : ℂ) := by
      exact_mod_cast (show k - 1 + 1 = k by omega)
    rw [hk_cast] at hlim
    refine hlim.congr fun x ↦ ?_
    rw [countExponentSet_def]
    congr 1
    congr 1
    congr 1
    ext n
    dsimp only [A₀]
    simp only [Finset.mem_filter, Finset.mem_Icc, Set.mem_Icc, and_congr_right_iff]
    rintro ⟨hn1, _⟩
    refine forall_congr' fun q ↦ imp_congr_right fun hq ↦ ?_
    have hq_pos : 1 ≤ n.factorization q :=
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (by
        rwa [Nat.support_factorization]))
    omega
  have hB_lim : ∀ p : Nat.Primes,
      Tendsto (fun x : ℝ ↦ ((B_p p ⌊x⌋₊).card : ℝ) / x) atTop
        (𝓝 (rhoPrime k p - 1 / (riemannZeta k).re)) := fun p ↦ by
    have hAp_lim : Tendsto (fun x : ℝ ↦ ((A_p p ⌊x⌋₊).card : ℝ) / x) atTop
        (𝓝 (rhoPrime k p)) := by
      refine (tendsto_example3_rhoPrime p.prop hk).congr fun x ↦ ?_
      rw [countZeroPrimeExponentSum_def]
      congr 1
      congr 1
      congr 1
      ext n
      simp only [A_p, Finset.mem_filter, primeExponentSum_eq_zero_iff, kFreeExceptPrimeH,
        ite_eq_right_iff, one_ne_zero, imp_false, not_and, not_le]
    have hdiff := hAp_lim.sub hA₀_lim
    refine hdiff.congr fun x ↦ ?_
    have hpart : A_p p ⌊x⌋₊ = A₀ ⌊x⌋₊ ∪ B_p p ⌊x⌋₊ := by
      ext n
      simp only [A_p, A₀, B_p, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hnIcc, hcond⟩
        by_cases hge : k ≤ n.factorization p
        · exact Or.inr ⟨hnIcc, hge, hcond⟩
        · refine Or.inl ⟨hnIcc, fun q hq ↦ ?_⟩
          by_cases hqp : q = (p : ℕ)
          · subst hqp
            omega
          · exact hcond q hq hqp
      · rintro (⟨hnIcc, hlt⟩ | ⟨hnIcc, _, hcond⟩)
        · exact ⟨hnIcc, fun q hq _ ↦ hlt q hq⟩
        · exact ⟨hnIcc, hcond⟩
    have hdisj : Disjoint (A₀ ⌊x⌋₊) (B_p p ⌊x⌋₊) := by
      rw [Finset.disjoint_left]
      intro n hn0 hnB
      rcases Finset.mem_filter.mp hn0 with ⟨hnIcc, hlt⟩
      rcases Finset.mem_filter.mp hnB with ⟨_, hge, _⟩
      have hn_ne : n ≠ 0 := by
        have := (Finset.mem_Icc.mp hnIcc).1
        omega
      have hp_mem : (p : ℕ) ∈ n.primeFactors := by
        have hf_ne : n.factorization p ≠ 0 := by omega
        rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
      have hlt_p := hlt p hp_mem
      omega
    rw [hpart, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
    ring
  -- Squeeze via finite subset F of primes
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨F₁, hF₁⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp hsum_diff.hasSum (ε / 3) hε3)
  obtain ⟨F₂, hF₂⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp hsum_pk.hasSum (ε / 3) hε3)
  let F : Finset Nat.Primes := F₁ ∪ F₂
  have hF_diff : dist (∑ p ∈ F, (rhoPrime k p - 1 / (riemannZeta k).re))
      (∑' p : Nat.Primes, (rhoPrime k p - 1 / (riemannZeta k).re)) < ε / 3 :=
    hF₁ F Finset.subset_union_left
  have hF_pk : dist (∑ p ∈ F, 1 / (p : ℝ) ^ k)
      (∑' p : Nat.Primes, 1 / (p : ℝ) ^ k) < ε / 3 :=
    hF₂ F Finset.subset_union_right
  rw [Real.dist_eq] at hF_diff hF_pk
  let S_F : ℝ := 1 / (riemannZeta k).re + ∑ p ∈ F, (rhoPrime k p - 1 / (riemannZeta k).re)
  have hSF_lim : Tendsto
      (fun x : ℝ ↦ (((A₀ ⌊x⌋₊).card : ℝ) + ∑ p ∈ F, ((B_p p ⌊x⌋₊).card : ℝ)) / x)
      atTop (𝓝 S_F) := by
    have hsumF : Tendsto (fun x : ℝ ↦ ∑ p ∈ F, (((B_p p ⌊x⌋₊).card : ℝ) / x))
        atTop (𝓝 (∑ p ∈ F, (rhoPrime k p - 1 / (riemannZeta k).re))) := by
      induction F using Finset.cons_induction with
      | empty => simp
      | cons a s has ih =>
        simp_rw [Finset.sum_cons]
        exact (hB_lim a).add ih
    refine (hA₀_lim.add hsumF).congr fun x ↦ ?_
    rw [add_div, Finset.sum_div]
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Metric.tendsto_nhds.mp hSF_lim (ε / 3) hε3] with x hx1 hx_SF
  have hx_pos : 0 < x := by linarith
  rw [Real.dist_eq] at hx_SF ⊢
  -- Lower bound: A₀ ⊔ ⊔_{p ∈ F} B_p ⊆ filter (IsAtMostOnePowerGe k)
  have hdisj_B : (F : Set Nat.Primes).PairwiseDisjoint (fun p ↦ B_p p ⌊x⌋₊) := by
    intro p₁ _ p₂ _ hne
    change Disjoint (B_p p₁ ⌊x⌋₊) (B_p p₂ ⌊x⌋₊)
    rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    rcases Finset.mem_filter.mp hn₁ with ⟨hnIcc, hge₁, _⟩
    rcases Finset.mem_filter.mp hn₂ with ⟨_, _, hlt₂⟩
    have hn_ne : n ≠ 0 := by
      have := (Finset.mem_Icc.mp hnIcc).1
      omega
    have hp₁_mem : (p₁ : ℕ) ∈ n.primeFactors := by
      have hf_ne : n.factorization p₁ ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    have hne_val : (p₁ : ℕ) ≠ (p₂ : ℕ) := fun h ↦ hne (Subtype.ext h)
    have hlt := hlt₂ p₁ hp₁_mem hne_val
    omega
  have hdisj_A0_B : Disjoint (A₀ ⌊x⌋₊) (F.biUnion fun p ↦ B_p p ⌊x⌋₊) := by
    rw [Finset.disjoint_left]
    intro n hn0 hnU
    rcases Finset.mem_biUnion.mp hnU with ⟨p, _, hnB⟩
    rcases Finset.mem_filter.mp hn0 with ⟨hnIcc, hlt⟩
    rcases Finset.mem_filter.mp hnB with ⟨_, hge, _⟩
    have hp_mem : (p : ℕ) ∈ n.primeFactors := by
      have hf_ne : n.factorization p ≠ 0 := by omega
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    have hlt_p := hlt p hp_mem
    omega
  have hsub_lower : A₀ ⌊x⌋₊ ∪ F.biUnion (fun p ↦ B_p p ⌊x⌋₊) ⊆
      (Finset.Icc 1 ⌊x⌋₊).filter (IsAtMostOnePowerGe k) := by
    intro n hn
    rcases Finset.mem_union.mp hn with hn0 | hnU
    · rcases Finset.mem_filter.mp hn0 with ⟨hnIcc, hlt⟩
      exact Finset.mem_filter.mpr
        ⟨hnIcc, isAtMostOnePowerGe_iff_exists.mpr ⟨2, fun q hq _ ↦ hlt q hq⟩⟩
    · rcases Finset.mem_biUnion.mp hnU with ⟨p, _, hnB⟩
      rcases Finset.mem_filter.mp hnB with ⟨hnIcc, _, hcond⟩
      exact Finset.mem_filter.mpr ⟨hnIcc, isAtMostOnePowerGe_iff_exists.mpr ⟨p, hcond⟩⟩
  have hcard_lower_nat : (A₀ ⌊x⌋₊).card + ∑ p ∈ F, (B_p p ⌊x⌋₊).card ≤
      countAtMostOnePowerGe k x := by
    rw [countAtMostOnePowerGe_def, ← Finset.card_biUnion hdisj_B,
      ← Finset.card_union_of_disjoint hdisj_A0_B]
    exact Finset.card_le_card hsub_lower
  have hcard_lower : (((A₀ ⌊x⌋₊).card : ℝ) + ∑ p ∈ F, ((B_p p ⌊x⌋₊).card : ℝ)) / x ≤
      (countAtMostOnePowerGe k x : ℝ) / x := by
    refine div_le_div_of_nonneg_right ?_ hx_pos.le
    exact_mod_cast hcard_lower_nat
  -- Upper bound via prime-power multiples p^k | n for p ∉ F
  let T_x : Finset Nat.Primes := ((Finset.Icc 2 ⌊x⌋₊).subtype Nat.Prime) \ F
  have hsub_upper : (Finset.Icc 1 ⌊x⌋₊).filter (IsAtMostOnePowerGe k) ⊆
      (A₀ ⌊x⌋₊ ∪ F.biUnion (fun p ↦ B_p p ⌊x⌋₊)) ∪
        T_x.biUnion (fun p ↦ (Finset.Icc 1 ⌊x⌋₊).filter fun n ↦ (p : ℕ) ^ k ∣ n) := by
    intro n hn
    by_cases hmemL : n ∈ A₀ ⌊x⌋₊ ∪ F.biUnion (fun p ↦ B_p p ⌊x⌋₊)
    · exact Finset.mem_union.mpr (Or.inl hmemL)
    · refine Finset.mem_union.mpr (Or.inr ?_)
      rcases Finset.mem_filter.mp hn with ⟨hnIcc, hatmost⟩
      have hn_notA0 : n ∉ A₀ ⌊x⌋₊ := fun h0 ↦ hmemL (Finset.mem_union.mpr (Or.inl h0))
      have hex_q : ∃ q₀ ∈ n.primeFactors, k ≤ n.factorization q₀ := by
        by_contra! hlt_all
        exact hn_notA0 (Finset.mem_filter.mpr ⟨hnIcc, hlt_all⟩)
      rcases hex_q with ⟨q₀, hq₀_fac, hq₀_ge⟩
      have hq₀_prime : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_fac
      let p₀ : Nat.Primes := ⟨q₀, hq₀_prime⟩
      have hn_Bp0 : n ∈ B_p p₀ ⌊x⌋₊ := by
        refine Finset.mem_filter.mpr ⟨hnIcc, hq₀_ge, fun q hq hne ↦ ?_⟩
        by_contra! hge_q
        have hmem1 : q ∈ n.primeFactors.filter (fun r ↦ k ≤ n.factorization r) :=
          Finset.mem_filter.mpr ⟨hq, hge_q⟩
        have hmem2 : q₀ ∈ n.primeFactors.filter (fun r ↦ k ≤ n.factorization r) :=
          Finset.mem_filter.mpr ⟨hq₀_fac, hq₀_ge⟩
        exact hne (Finset.card_le_one.mp hatmost q hmem1 q₀ hmem2)
      have hp0_notF : p₀ ∉ F := fun hpF ↦
        hmemL (Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨p₀, hpF, hn_Bp0⟩)))
      rcases Finset.mem_Icc.mp hnIcc with ⟨hn1, hn_le⟩
      have hq₀_le : q₀ ≤ ⌊x⌋₊ :=
        (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq₀_fac)).trans hn_le
      have hp0_Tx : p₀ ∈ T_x :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_subtype.mpr
          (Finset.mem_Icc.mpr ⟨hq₀_prime.two_le, hq₀_le⟩), hp0_notF⟩
      have hdvd_pow : q₀ ^ k ∣ n :=
        (pow_dvd_pow q₀ hq₀_ge).trans (Nat.ordProj_dvd n q₀)
      exact Finset.mem_biUnion.mpr ⟨p₀, hp0_Tx, Finset.mem_filter.mpr ⟨hnIcc, hdvd_pow⟩⟩
  have hcard_upper_nat : countAtMostOnePowerGe k x ≤
      (A₀ ⌊x⌋₊).card + (∑ p ∈ F, (B_p p ⌊x⌋₊).card) +
        ∑ p ∈ T_x, (⌊x⌋₊ / (p : ℕ) ^ k) := by
    rw [countAtMostOnePowerGe_def]
    calc ((Finset.Icc 1 ⌊x⌋₊).filter (IsAtMostOnePowerGe k)).card
        ≤ ((A₀ ⌊x⌋₊ ∪ F.biUnion (fun p ↦ B_p p ⌊x⌋₊)) ∪
            T_x.biUnion (fun p ↦ (Finset.Icc 1 ⌊x⌋₊).filter fun n ↦ (p : ℕ) ^ k ∣ n)).card :=
          Finset.card_le_card hsub_upper
      _ ≤ (A₀ ⌊x⌋₊ ∪ F.biUnion (fun p ↦ B_p p ⌊x⌋₊)).card +
            (T_x.biUnion (fun p ↦ (Finset.Icc 1 ⌊x⌋₊).filter fun n ↦ (p : ℕ) ^ k ∣ n)).card :=
          Finset.card_union_le _ _
      _ = (A₀ ⌊x⌋₊).card + (∑ p ∈ F, (B_p p ⌊x⌋₊).card) +
            (T_x.biUnion (fun p ↦ (Finset.Icc 1 ⌊x⌋₊).filter fun n ↦ (p : ℕ) ^ k ∣ n)).card := by
          rw [Finset.card_union_of_disjoint hdisj_A0_B, Finset.card_biUnion hdisj_B]
      _ ≤ (A₀ ⌊x⌋₊).card + (∑ p ∈ F, (B_p p ⌊x⌋₊).card) +
            ∑ p ∈ T_x, ((Finset.Icc 1 ⌊x⌋₊).filter fun n ↦ (p : ℕ) ^ k ∣ n).card :=
          Nat.add_le_add_left Finset.card_biUnion_le _
      _ ≤ (A₀ ⌊x⌋₊).card + (∑ p ∈ F, (B_p p ⌊x⌋₊).card) +
            ∑ p ∈ T_x, (⌊x⌋₊ / (p : ℕ) ^ k) :=
          Nat.add_le_add_left
            (Finset.sum_le_sum fun p _ ↦ card_filter_dvd_le ⌊x⌋₊ _) _
  have htail_le : (∑ p ∈ T_x, ((⌊x⌋₊ / (p : ℕ) ^ k : ℕ) : ℝ)) / x ≤
      (∑' p : Nat.Primes, 1 / (p : ℝ) ^ k) - ∑ p ∈ F, 1 / (p : ℝ) ^ k := by
    have hstep1 : (∑ p ∈ T_x, ((⌊x⌋₊ / (p : ℕ) ^ k : ℕ) : ℝ)) / x ≤
        ∑ p ∈ T_x, 1 / (p : ℝ) ^ k := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.pos
      have hpk_pos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos hp_pos k
      have hdiv_le : ((⌊x⌋₊ / (p : ℕ) ^ k : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) / (p : ℝ) ^ k := by
        rw [le_div_iff₀ hpk_pos]
        exact_mod_cast Nat.div_mul_le_self ⌊x⌋₊ ((p : ℕ) ^ k)
      have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx_pos.le
      calc ((⌊x⌋₊ / (p : ℕ) ^ k : ℕ) : ℝ) / x
          ≤ ((⌊x⌋₊ : ℝ) / (p : ℝ) ^ k) / x := div_le_div_of_nonneg_right hdiv_le hx_pos.le
        _ ≤ (x / (p : ℝ) ^ k) / x :=
            div_le_div_of_nonneg_right
              (div_le_div_of_nonneg_right hfl hpk_pos.le) hx_pos.le
        _ = 1 / (p : ℝ) ^ k := by
            have hx0 : x ≠ 0 := hx_pos.ne'
            field_simp [hx0]
    have hdisj_TF : Disjoint T_x F := Finset.sdiff_disjoint
    have hunion_le : (∑ p ∈ T_x, 1 / (p : ℝ) ^ k) + ∑ p ∈ F, 1 / (p : ℝ) ^ k ≤
        ∑' p : Nat.Primes, 1 / (p : ℝ) ^ k := by
      rw [← Finset.sum_union hdisj_TF]
      exact hsum_pk.sum_le_tsum (T_x ∪ F) fun _ _ ↦ by positivity
    linarith
  have hcard_upper : (countAtMostOnePowerGe k x : ℝ) / x ≤
      (((A₀ ⌊x⌋₊).card : ℝ) + ∑ p ∈ F, ((B_p p ⌊x⌋₊).card : ℝ)) / x +
        ((∑' p : Nat.Primes, 1 / (p : ℝ) ^ k) - ∑ p ∈ F, 1 / (p : ℝ) ^ k) := by
    have hcast : (countAtMostOnePowerGe k x : ℝ) ≤
        (((A₀ ⌊x⌋₊).card : ℝ) + ∑ p ∈ F, ((B_p p ⌊x⌋₊).card : ℝ)) +
          ∑ p ∈ T_x, ((⌊x⌋₊ / (p : ℕ) ^ k : ℕ) : ℝ) := by
      exact_mod_cast hcard_upper_nat
    have hdiv := div_le_div_of_nonneg_right hcast hx_pos.le
    rw [add_div] at hdiv
    linarith
  have hSF_le_ρ : S_F ≤ ρ := by
    dsimp only [S_F, ρ]
    have hle : ∑ p ∈ F, (rhoPrime k p - 1 / (riemannZeta k).re) ≤
        ∑' p : Nat.Primes, (rhoPrime k p - 1 / (riemannZeta k).re) := by
      refine hsum_diff.sum_le_tsum F fun p _ ↦ ?_
      rw [rhoPrime_sub_inv_zeta_eq hk p.prop]
      have hz_pos := (hasProd_one_sub_inv_prime_pow_eq_inv_riemannZeta hk).1
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
      have hgt : 1 < (p : ℝ) ^ k := one_lt_pow₀ (by linarith) (by omega)
      exact mul_nonneg (by positivity) (div_nonneg zero_le_one (by linarith))
    linarith
  have hρ_lt_SF : ρ - S_F < ε / 3 := by
    dsimp only [S_F, ρ]
    have habs := neg_abs_le
      ((∑ p ∈ F, (rhoPrime k p - 1 / (riemannZeta k).re)) -
        ∑' p : Nat.Primes, (rhoPrime k p - 1 / (riemannZeta k).re))
    linarith
  have htail_lt : (∑' p : Nat.Primes, 1 / (p : ℝ) ^ k) - ∑ p ∈ F, 1 / (p : ℝ) ^ k < ε / 3 := by
    have habs := neg_abs_le
      ((∑ p ∈ F, 1 / (p : ℝ) ^ k) - ∑' p : Nat.Primes, 1 / (p : ℝ) ^ k)
    linarith
  have hSF_close_lo :
      S_F - ε / 3 < (((A₀ ⌊x⌋₊).card : ℝ) + ∑ p ∈ F, ((B_p p ⌊x⌋₊).card : ℝ)) / x := by
    have habs := neg_abs_le
      ((((A₀ ⌊x⌋₊).card : ℝ) + ∑ p ∈ F, ((B_p p ⌊x⌋₊).card : ℝ)) / x - S_F)
    linarith
  have hSF_close_hi :
      (((A₀ ⌊x⌋₊).card : ℝ) + ∑ p ∈ F, ((B_p p ⌊x⌋₊).card : ℝ)) / x < S_F + ε / 3 := by
    have habs := le_abs_self
      ((((A₀ ⌊x⌋₊).card : ℝ) + ∑ p ∈ F, ((B_p p ⌊x⌋₊).card : ℝ)) / x - S_F)
    linarith
  rw [abs_lt]
  constructor
  · linarith
  · linarith

/-- Asymptotic natural density formulation of Example 3 Eq. (23) (`main.tex:173, 178`). -/
theorem hasAsymptoticDensity_atMostOnePowerGe {k : ℕ} (hk : 2 ≤ k) :
    ProbabilityTheory.HasAsymptoticDensity
      {n : ℕ | 1 ≤ n ∧ IsAtMostOnePowerGe k n}
      ((1 / (riemannZeta k).re) * (1 + ∑' p : Nat.Primes, 1 / ((p : ℝ) ^ k - 1))) := by
  obtain ⟨_, hρ_eq, hlim⟩ := tendsto_example3_atMostOnePowerGe hk
  rw [hρ_eq] at hlim
  exact hasAsymptoticDensity_of_tendsto_card_Icc_div (IsAtMostOnePowerGe k) hlim

end Papers.arxiv_2011_13617
