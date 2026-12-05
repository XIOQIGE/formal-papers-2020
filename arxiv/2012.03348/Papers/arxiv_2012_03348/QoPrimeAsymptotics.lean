module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tudor Giurgica-Tiron, Iordanis Kerenidis,
   Farrokh Labib, Anupam Prakash, William Zeng, "Low depth algorithms for quantum amplitude
   estimation", arXiv:2012.03348, https://arxiv.org/abs/2012.03348, DOI:
   https://doi.org/10.22331/q-2022-06-27-745. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# QoPrime Parameter Selection and Noiseless / Noisy Asymptotics (Section 3.3–3.4)

Formalizes the coprime moduli construction and asymptotic complexity analysis of Section 3.3–3.4
(`main.tex:677–805`) of `arXiv:2012.03348`:

- **Lemma 3.8 (`lemma:coprimes`, `main.tex:682–685`)**: `exists_coprime_moduli_asymp` constructs,
  for every `k ≥ 2`, explicit strictly increasing pairwise coprime odd integers
  `n₀(N) < n₁(N) < ⋯ < n_{k-1}(N)` via an odd Sylvester residue family such that
  `(n_i(N) : ℝ) / N^{1/k} → 1`, `(∏ i, n_i(N)) / N → 1`, and `n_{k-1}(N) / n₀(N) → 1` as `N → ∞`.
- **Noiseless QoPrime asymptotics (`eq:noiselessalgo`, `eq:noiselessprefactor`, `eq:noiselesslimit`,
  `main.tex:691–727`)**:
  - `qoprime_noiseless_group_asymp`: for equal-size-`q` groups (`q ∣ k`), each group depth scales
    as `(π / ε)^{1 - q/k}` and total oracle-call sum scales as `(k / q) (π / ε)^{1 + q/k}`.
  - `qoprime_noiseless_k_opt_min` and `qoprime_noiseless_optimal_limit`: proves optimality of
    `k*(ε) = log(1/ε)` at `q = 1` and exact limit `C e ε⁻¹ log(1/ε) log(4 log(1/ε) / δ)`.
- **Noisy QoPrime asymptotics (`eq:noisyalgo`, `eq:prefactor`, `eq:noisylimit`,
  `main.tex:752–796`)**:
  - `qoprime_noisy_calls_lower_bound`: proves the quantum lower envelope `Ω(ε⁻¹)` for all valid
    `(k, q)` with `1 ≤ q ≤ k - 1`.
  - `qoprime_noisy_classical_limit`: for fixed depolarizing noise `γ ∈ (0, 1 / 2)` and
    `k*(ε, γ) = log(π/ε) / log(log(1/ε) / (2 γ log(π/ε)))` with `q = k* - 1`, proves the exact
    classical-limit scaling
    `ε² · N(k*, k* - 1, γ, ε, δ) → 2 C · (2 γ e) · log(8 / δ)` as `ε → 0⁺`.
-/

public section

namespace Papers.arxiv_2012_03348

open Finset Filter Topology Function

/-! ### 1. Lemma 3.8: Pairwise Coprime Odd Moduli (`lemma:coprimes`, `main.tex:682–685`) -/

/-- Structural recursion computing the pair `(r_j, ∏_{i ≤ j} r_i)` for the odd Sylvester sequence
`r_0 = 3`, `r_{j+1} = 2 ∏_{i ≤ j} r_i + 1`. -/
def sylvesterOddPair : ℕ → ℕ × ℕ
  | 0 => (3, 3)
  | j + 1 =>
    let p := (sylvesterOddPair j).2
    let r := 2 * p + 1
    (r, p * r)

/-- Odd Sylvester sequence `r_0 = 3`, `r_{j+1} = 2 ∏_{i ≤ j} r_i + 1`, providing an infinite
strictly increasing family of pairwise coprime odd integers `≥ 3`. -/
def sylvesterOdd (j : ℕ) : ℕ := (sylvesterOddPair j).1

private lemma sylvesterOddPair_snd (j : ℕ) :
    (sylvesterOddPair j).2 = ∏ i ∈ Finset.range (j + 1), sylvesterOdd i := by
  induction j with
  | zero => rfl
  | succ m ih =>
    rw [Finset.prod_range_succ, ← ih]
    rfl

private lemma sylvesterOdd_succ (j : ℕ) :
    sylvesterOdd (j + 1) = 2 * (∏ i ∈ Finset.range (j + 1), sylvesterOdd i) + 1 := by
  change 2 * (sylvesterOddPair j).2 + 1 = _
  rw [sylvesterOddPair_snd]

/-- Every term of `sylvesterOdd` is odd. -/
theorem sylvesterOdd_odd (j : ℕ) : Odd (sylvesterOdd j) := by
  cases j with
  | zero => exact ⟨1, rfl⟩
  | succ m => exact ⟨∏ i ∈ Finset.range (m + 1), sylvesterOdd i, sylvesterOdd_succ m⟩

/-- Every term of `sylvesterOdd` is at least `3`. -/
theorem sylvesterOdd_ge_three (j : ℕ) : 3 ≤ sylvesterOdd j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero => decide
    | succ m =>
      rw [sylvesterOdd_succ]
      have hprod : 1 ≤ ∏ i ∈ Finset.range (m + 1), sylvesterOdd i :=
        Finset.one_le_prod fun i hi ↦ by
          have := ih i (Finset.mem_range.mp hi); omega
      omega

/-- `sylvesterOdd` is strictly increasing. -/
theorem sylvesterOdd_strictMono : StrictMono sylvesterOdd := by
  refine strictMono_nat_of_lt_succ fun m ↦ ?_
  rw [sylvesterOdd_succ]
  have hdvd : sylvesterOdd m ∣ ∏ i ∈ Finset.range (m + 1), sylvesterOdd i :=
    Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_self m))
  have hpos : 0 < ∏ i ∈ Finset.range (m + 1), sylvesterOdd i :=
    Finset.prod_pos fun i _ ↦ by have := sylvesterOdd_ge_three i; omega
  have hle : sylvesterOdd m ≤ ∏ i ∈ Finset.range (m + 1), sylvesterOdd i :=
    Nat.le_of_dvd hpos hdvd
  omega

/-- Distinct terms of `sylvesterOdd` are pairwise coprime. -/
theorem sylvesterOdd_coprime : Pairwise (Nat.Coprime on sylvesterOdd) := by
  have hlt : ∀ {i j : ℕ}, i < j → Nat.Coprime (sylvesterOdd i) (sylvesterOdd j) := by
    intro i j hij
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    have him : i ∈ Finset.range (m + 1) := Finset.mem_range.mpr hij
    have hdvd_prod : sylvesterOdd i ∣ ∏ t ∈ Finset.range (m + 1), sylvesterOdd t :=
      Finset.dvd_prod_of_mem _ him
    refine Nat.coprime_of_dvd' fun p _ hp1 hp2 ↦ ?_
    have hp_prod : p ∣ 2 * ∏ t ∈ Finset.range (m + 1), sylvesterOdd t :=
      dvd_mul_of_dvd_right (hp1.trans hdvd_prod) 2
    have hp_succ : p ∣ 2 * (∏ t ∈ Finset.range (m + 1), sylvesterOdd t) + 1 := by
      rwa [← sylvesterOdd_succ]
    exact (Nat.dvd_add_right hp_prod).mp hp_succ
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hlt h
  · exact (hlt h).symm

/-- Period `Q(k) = 2 · (sylvesterOdd k)!`, divisible by `2` and by every difference
`sylvesterOdd j - sylvesterOdd i` for `i < j < k`. -/
def coprimeModuliPeriod (k : ℕ) : ℕ :=
  2 * (sylvesterOdd k).factorial

/-- Explicit family of `k` strictly increasing pairwise coprime odd integers asymptotically equal
to `N^{1/k}` (`lemma:coprimes`, `main.tex:682–685`). -/
noncomputable def coprimeModuli (k : ℕ) (N : ℝ) (i : Fin k) : ℕ :=
  Nat.floor (N ^ (1 / (k : ℝ)) / (coprimeModuliPeriod k : ℝ)) * coprimeModuliPeriod k +
    sylvesterOdd i.val

/-- Every modulus in `coprimeModuli k N` is odd and at least `3`. -/
theorem coprimeModuli_odd_and_ge_three (k : ℕ) (N : ℝ) (i : Fin k) :
    Odd (coprimeModuli k N i) ∧ 3 ≤ coprimeModuli k N i := by
  unfold coprimeModuli coprimeModuliPeriod
  rcases sylvesterOdd_odd i.val with ⟨m, hm⟩
  have h3 := sylvesterOdd_ge_three i.val
  constructor
  · refine ⟨Nat.floor (N ^ (1 / (k : ℝ)) / ((2 * (sylvesterOdd k).factorial : ℕ) : ℝ)) *
      (sylvesterOdd k).factorial + m, ?_⟩
    rw [hm]; ring
  · omega

/-- For every `N : ℝ`, `coprimeModuli k N` is strictly increasing. -/
theorem coprimeModuli_strictMono (k : ℕ) (N : ℝ) : StrictMono (coprimeModuli k N) := by
  intro i j hij
  unfold coprimeModuli
  exact Nat.add_lt_add_left (sylvesterOdd_strictMono hij) _

/-- For every `N : ℝ`, `coprimeModuli k N` is pairwise coprime. -/
theorem coprimeModuli_pairwise_coprime (k : ℕ) (N : ℝ) :
    Pairwise (Nat.Coprime on coprimeModuli k N) := by
  have hlt : ∀ {i j : Fin k}, i < j →
      Nat.Coprime (coprimeModuli k N i) (coprimeModuli k N j) := by
    intro i j hij
    set q : ℕ := Nat.floor (N ^ (1 / (k : ℝ)) / (coprimeModuliPeriod k : ℝ))
    set Q : ℕ := coprimeModuliPeriod k
    refine Nat.coprime_of_dvd' fun p _ hp1 hp2 ↦ ?_
    have hri_lt : sylvesterOdd i.val < sylvesterOdd j.val := sylvesterOdd_strictMono hij
    have hrj_le : sylvesterOdd j.val ≤ sylvesterOdd k :=
      le_of_lt (sylvesterOdd_strictMono j.isLt)
    have hdiff_pos : 0 < sylvesterOdd j.val - sylvesterOdd i.val := by omega
    have hdiff_le : sylvesterOdd j.val - sylvesterOdd i.val ≤ sylvesterOdd k := by omega
    have hdiff_dvd_Q : sylvesterOdd j.val - sylvesterOdd i.val ∣ Q :=
      dvd_mul_of_dvd_right (Nat.dvd_factorial hdiff_pos hdiff_le) 2
    have hsub_eq : q * Q + sylvesterOdd j.val - (q * Q + sylvesterOdd i.val) =
        sylvesterOdd j.val - sylvesterOdd i.val := by omega
    have hp_diff : p ∣ sylvesterOdd j.val - sylvesterOdd i.val := by
      rw [← hsub_eq]
      exact Nat.dvd_sub hp2 hp1
    have hp_qQ : p ∣ q * Q := dvd_mul_of_dvd_right (hp_diff.trans hdiff_dvd_Q) q
    have hp_ri : p ∣ sylvesterOdd i.val := (Nat.dvd_add_right hp_qQ).mp hp1
    have hp_rj : p ∣ sylvesterOdd j.val := (Nat.dvd_add_right hp_qQ).mp hp2
    have hcop_r : Nat.Coprime (sylvesterOdd i.val) (sylvesterOdd j.val) :=
      sylvesterOdd_coprime (Fin.val_ne_of_ne (ne_of_lt hij))
    exact Nat.dvd_gcd hp_ri hp_rj |>.trans (by rw [hcop_r.gcd_eq_one])
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hlt h
  · exact (hlt h).symm

/-- Each coordinate `coprimeModuli k N i` is asymptotic to `N^{1/k}` as `N → ∞`. -/
theorem coprimeModuli_tendsto_rpow {k : ℕ} (hk : 1 ≤ k) (i : Fin k) :
    Tendsto (fun N : ℝ ↦ (coprimeModuli k N i : ℝ) / N ^ (1 / (k : ℝ))) atTop (nhds 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hinv_pos : (0 : ℝ) < 1 / (k : ℝ) := by positivity
  set Q : ℕ := coprimeModuliPeriod k
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by
    have : 0 < Q := Nat.mul_pos (by decide) (Nat.factorial_pos _)
    exact_mod_cast this
  have htend_pow : Tendsto (fun N : ℝ ↦ N ^ (1 / (k : ℝ))) atTop atTop :=
    tendsto_rpow_atTop hinv_pos
  have htend_lo : Tendsto
      (fun N : ℝ ↦ 1 + ((sylvesterOdd i.val : ℝ) - (Q : ℝ)) / N ^ (1 / (k : ℝ)))
      atTop (nhds 1) := by
    have h0 : Tendsto (fun N : ℝ ↦ ((sylvesterOdd i.val : ℝ) - (Q : ℝ)) / N ^ (1 / (k : ℝ)))
        atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop htend_pow
    simpa using tendsto_const_nhds.add h0
  have htend_hi : Tendsto
      (fun N : ℝ ↦ 1 + (sylvesterOdd i.val : ℝ) / N ^ (1 / (k : ℝ)))
      atTop (nhds 1) := by
    have h0 : Tendsto (fun N : ℝ ↦ (sylvesterOdd i.val : ℝ) / N ^ (1 / (k : ℝ)))
        atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop htend_pow
    simpa using tendsto_const_nhds.add h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_lo htend_hi ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with N hN
    have hP_pos : 0 < N ^ (1 / (k : ℝ)) := Real.rpow_pos_of_pos hN _
    have hfl_gt : N ^ (1 / (k : ℝ)) / (Q : ℝ) - 1 <
        (Nat.floor (N ^ (1 / (k : ℝ)) / (Q : ℝ)) : ℝ) :=
      Nat.sub_one_lt_floor _
    have hmul : N ^ (1 / (k : ℝ)) - (Q : ℝ) ≤
        (Nat.floor (N ^ (1 / (k : ℝ)) / (Q : ℝ)) : ℝ) * (Q : ℝ) := by
      have h1 := mul_lt_mul_of_pos_right hfl_gt hQ_pos
      have hlhs : (N ^ (1 / (k : ℝ)) / (Q : ℝ) - 1) * (Q : ℝ) = N ^ (1 / (k : ℝ)) - (Q : ℝ) := by
        field_simp
      linarith
    have hnum : N ^ (1 / (k : ℝ)) + ((sylvesterOdd i.val : ℝ) - (Q : ℝ)) ≤
        (coprimeModuli k N i : ℝ) := by
      unfold coprimeModuli
      push_cast
      dsimp only [Q] at hmul ⊢
      linarith
    have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt hP_pos)
    rwa [add_div, div_self (ne_of_gt hP_pos)] at hdiv
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with N hN
    have hP_pos : 0 < N ^ (1 / (k : ℝ)) := Real.rpow_pos_of_pos hN _
    have hfl_le : (Nat.floor (N ^ (1 / (k : ℝ)) / (Q : ℝ)) : ℝ) ≤
        N ^ (1 / (k : ℝ)) / (Q : ℝ) :=
      Nat.floor_le (div_nonneg (le_of_lt hP_pos) (le_of_lt hQ_pos))
    have hmul : (Nat.floor (N ^ (1 / (k : ℝ)) / (Q : ℝ)) : ℝ) * (Q : ℝ) ≤
        N ^ (1 / (k : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_right hfl_le (le_of_lt hQ_pos)
      rwa [div_mul_cancel₀ _ (ne_of_gt hQ_pos)] at h1
    have hnum : (coprimeModuli k N i : ℝ) ≤ N ^ (1 / (k : ℝ)) + (sylvesterOdd i.val : ℝ) := by
      unfold coprimeModuli
      push_cast
      dsimp only [Q] at hmul ⊢
      linarith
    have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt hP_pos)
    rwa [add_div, div_self (ne_of_gt hP_pos)] at hdiv

private lemma tendsto_finset_prod_real {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (a i))) :
    Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (nhds (∏ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_finset_sum_real {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- **Lemma 3.8 (`lemma:coprimes`, `main.tex:682–685`)**:
For any fixed integer `k ≥ 2`, there exists a family `n : ℝ → Fin k → ℕ` of `k` strictly increasing,
mutually coprime odd integers (`n_0(N) < n_1(N) < ⋯ < n_{k-1}(N)`) such that:
1. `(∏ i, n_i(N)) / N → 1` as `N → ∞`, and
2. `n_{k-1}(N) / n_0(N) → 1` as `N → ∞`. -/
theorem exists_coprime_moduli_asymp {k : ℕ} (hk : 2 ≤ k) :
    ∃ n : ℝ → Fin k → ℕ,
      (∀ N : ℝ, StrictMono (n N)) ∧
      (∀ N : ℝ, Pairwise (Nat.Coprime on n N)) ∧
      (∀ N : ℝ, ∀ i : Fin k, Odd (n N i)) ∧
      Tendsto (fun N : ℝ ↦ ((∏ i : Fin k, n N i : ℕ) : ℝ) / N) atTop (nhds 1) ∧
      Tendsto (fun N : ℝ ↦ (n N ⟨k - 1, by omega⟩ : ℝ) / (n N ⟨0, by omega⟩ : ℝ))
        atTop (nhds 1) := by
  refine ⟨coprimeModuli k, coprimeModuli_strictMono k, coprimeModuli_pairwise_coprime k,
    fun N i ↦ (coprimeModuli_odd_and_ge_three k N i).1, ?_, ?_⟩
  · have hprod_lim : Tendsto
        (fun N : ℝ ↦ ∏ i : Fin k, ((coprimeModuli k N i : ℝ) / N ^ (1 / (k : ℝ))))
        atTop (nhds 1) := by
      have h := tendsto_finset_prod_real (Finset.univ : Finset (Fin k)) fun i _ ↦
        coprimeModuli_tendsto_rpow (by omega : 1 ≤ k) i
      simpa using h
    refine hprod_lim.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with N hN
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hN), Nat.cast_prod]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [one_div_mul_cancel hk_ne, Real.rpow_one]
  · have hhi := coprimeModuli_tendsto_rpow (by omega : 1 ≤ k) ⟨k - 1, by omega⟩
    have hlo := coprimeModuli_tendsto_rpow (by omega : 1 ≤ k) ⟨0, by omega⟩
    have hdiv : Tendsto
        (fun N : ℝ ↦ ((coprimeModuli k N ⟨k - 1, by omega⟩ : ℝ) / N ^ (1 / (k : ℝ))) /
          ((coprimeModuli k N ⟨0, by omega⟩ : ℝ) / N ^ (1 / (k : ℝ))))
        atTop (nhds 1) := by
      have h1 := hhi.div hlo one_ne_zero
      rw [div_one] at h1
      exact h1
    refine hdiv.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with N hN
    have hP_ne : N ^ (1 / (k : ℝ)) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hN _)
    field_simp

/-! ### 2. Noiseless QoPrime Asymptotics (`eq:noiselessalgo`, `eq:noiselesslimit`) -/

/-- For any `r ≥ 1` groups of common cardinality `q` built from `coprimeModuli k (π / ε)`
(`k ≥ 1`, e.g. `q ∣ k` with `r = k / q`), as `ε → 0⁺`:
1. each group product satisfies `N_j(ε) / (π / ε)^{q / k} → 1`,
2. each group depth satisfies `(N(ε) / N_j(ε)) / (π / ε)^{1 - q / k} → 1`, and
3. the oracle-call sum `∑_j N_j² (N / N_j)` satisfies
   `(∑_j N_j² (N / N_j)) / (r (π / ε)^{1 + q / k}) → 1` (`eq:noiselessalgo`, `main.tex:691–700`). -/
theorem qoprime_noiseless_group_asymp {k q r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    (G : Fin r → Finset (Fin k)) (hcard : ∀ j : Fin r, (G j).card = q) :
    let n : ℝ → Fin k → ℕ := fun ε ↦ coprimeModuli k (Real.pi / ε)
    let N : ℝ → ℝ := fun ε ↦ ((∏ i : Fin k, n ε i : ℕ) : ℝ)
    let Nj : Fin r → ℝ → ℝ := fun j ε ↦ ((∏ i ∈ G j, n ε i : ℕ) : ℝ)
    (∀ j : Fin r, Tendsto (fun ε : ℝ ↦ Nj j ε / (Real.pi / ε) ^ ((q : ℝ) / (k : ℝ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)) ∧
    (∀ j : Fin r, Tendsto (fun ε : ℝ ↦ (N ε / Nj j ε) / (Real.pi / ε) ^ (1 - (q : ℝ) / (k : ℝ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)) ∧
    Tendsto (fun ε : ℝ ↦ (∑ j : Fin r, Nj j ε ^ 2 * (N ε / Nj j ε)) /
      ((r : ℝ) * (Real.pi / ε) ^ (1 + (q : ℝ) / (k : ℝ))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  intro n N Nj
  have htend_inv : Tendsto (fun ε : ℝ ↦ Real.pi / ε) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    Filter.Tendsto.const_mul_atTop Real.pi_pos tendsto_inv_nhdsGT_zero
  have hcoord : ∀ i : Fin k, Tendsto
      (fun ε : ℝ ↦ (n ε i : ℝ) / (Real.pi / ε) ^ (1 / (k : ℝ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := fun i ↦
    (coprimeModuli_tendsto_rpow (by omega : 1 ≤ k) i).comp htend_inv
  have hN_lim : Tendsto (fun ε : ℝ ↦ N ε / (Real.pi / ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hprod : Tendsto
        (fun ε : ℝ ↦ ∏ i : Fin k, ((n ε i : ℝ) / (Real.pi / ε) ^ (1 / (k : ℝ))))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      simpa using tendsto_finset_prod_real (Finset.univ : Finset (Fin k)) fun i _ ↦ hcoord i
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hpos : 0 < Real.pi / ε := div_pos Real.pi_pos hε
    dsimp only [N]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hpos), Nat.cast_prod]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [one_div_mul_cancel hk_ne, Real.rpow_one]
  have hNj_lim : ∀ j : Fin r,
      Tendsto (fun ε : ℝ ↦ Nj j ε / (Real.pi / ε) ^ ((q : ℝ) / (k : ℝ)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := fun j ↦ by
    have hprod : Tendsto
        (fun ε : ℝ ↦ ∏ i ∈ G j, ((n ε i : ℝ) / (Real.pi / ε) ^ (1 / (k : ℝ))))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      simpa using tendsto_finset_prod_real (G j) fun i _ ↦ hcoord i
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hpos : 0 < Real.pi / ε := div_pos Real.pi_pos hε
    dsimp only [Nj]
    rw [Finset.prod_div_distrib, Finset.prod_const, hcard j, ← Real.rpow_natCast,
      ← Real.rpow_mul (le_of_lt hpos), Nat.cast_prod]
    congr 2; ring
  have hdepth_lim : ∀ j : Fin r,
      Tendsto (fun ε : ℝ ↦ (N ε / Nj j ε) / (Real.pi / ε) ^ (1 - (q : ℝ) / (k : ℝ)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := fun j ↦ by
    have hdiv : Tendsto
        (fun ε : ℝ ↦ (N ε / (Real.pi / ε)) / (Nj j ε / (Real.pi / ε) ^ ((q : ℝ) / (k : ℝ))))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have h1 := hN_lim.div (hNj_lim j) one_ne_zero
      rw [div_one] at h1
      exact h1
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hpos : 0 < Real.pi / ε := div_pos Real.pi_pos hε
    have hsplit : (Real.pi / ε) ^ (1 - (q : ℝ) / (k : ℝ)) =
        (Real.pi / ε) / (Real.pi / ε) ^ ((q : ℝ) / (k : ℝ)) := by
      rw [Real.rpow_sub hpos, Real.rpow_one]
    rw [hsplit]
    have h1 : Real.pi / ε ≠ 0 := ne_of_gt hpos
    have h2 : (Real.pi / ε) ^ ((q : ℝ) / (k : ℝ)) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hpos _)
    have hNj_pos : 0 < Nj j ε := by
      dsimp only [Nj]
      have hp : 0 < ∏ i ∈ G j, n ε i :=
        Finset.prod_pos fun i _ ↦ by
          have := (coprimeModuli_odd_and_ge_three k (Real.pi / ε) i).2
          dsimp only [n]; omega
      exact_mod_cast hp
    have h3 : Nj j ε ≠ 0 := ne_of_gt hNj_pos
    field_simp
  refine ⟨hNj_lim, hdepth_lim, ?_⟩
  have hsum_lim : Tendsto
      (fun ε : ℝ ↦ (∑ j : Fin r, (N ε / (Real.pi / ε)) *
        (Nj j ε / (Real.pi / ε) ^ ((q : ℝ) / (k : ℝ)))) / (r : ℝ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hterm : ∀ j : Fin r, Tendsto
        (fun ε : ℝ ↦ (N ε / (Real.pi / ε)) * (Nj j ε / (Real.pi / ε) ^ ((q : ℝ) / (k : ℝ))))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := fun j ↦ by
      simpa using hN_lim.mul (hNj_lim j)
    have hsum := tendsto_finset_sum_real (Finset.univ : Finset (Fin r)) fun j _ ↦ hterm j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
    have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simpa [div_self hr_ne] using hsum.div_const (r : ℝ)
  refine hsum_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hpos : 0 < Real.pi / ε := div_pos Real.pi_pos hε
  have hpow : (Real.pi / ε) ^ (1 + (q : ℝ) / (k : ℝ)) =
      (Real.pi / ε) * (Real.pi / ε) ^ ((q : ℝ) / (k : ℝ)) := by
    rw [Real.rpow_add hpos, Real.rpow_one]
  rw [hpow]
  have hterms : ∀ j : Fin r, Nj j ε ^ 2 * (N ε / Nj j ε) = N ε * Nj j ε := fun j ↦ by
    have hNj_pos : 0 < Nj j ε := by
      dsimp only [Nj]
      have hp : 0 < ∏ i ∈ G j, n ε i :=
        Finset.prod_pos fun i _ ↦ by
          have := (coprimeModuli_odd_and_ge_three k (Real.pi / ε) i).2
          dsimp only [n]; omega
      exact_mod_cast hp
    have h3 : Nj j ε ≠ 0 := ne_of_gt hNj_pos
    field_simp
  simp_rw [hterms]
  have hsimp : ∑ j : Fin r, (N ε / (Real.pi / ε)) * (Nj j ε / (Real.pi / ε) ^ ((q : ℝ) / (k : ℝ))) =
      (∑ j : Fin r, N ε * Nj j ε) / ((Real.pi / ε) * (Real.pi / ε) ^ ((q : ℝ) / (k : ℝ))) := by
    symm
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsimp, div_div, mul_comm ((Real.pi / ε) * _)]

/-- Continuous noiseless QoPrime call-scaling formula (`eq:noiselessprefactor`, `main.tex:715`). -/
noncomputable def qoprimeNoiselessCallsCont (C k q ε δ : ℝ) : ℝ :=
  C * (k / q) * ε ^ (-(1 + q / k)) * Real.log (4 / δ * (k / q))

/-- **Optimality of `k*(ε) = log(1/ε)` at `q = 1` (`main.tex:721`)**:
for every `ε ∈ (0, 1)` and every `k > 0`, `k · ε^{-(1 + 1/k)} ≥ e · ε⁻¹ · log(1/ε)`, with exact
equality at `k = log(1/ε)`. -/
theorem qoprime_noiseless_k_opt_min {ε k : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hk : 0 < k) :
    Real.exp 1 * (1 / ε) * Real.log (1 / ε) ≤ k * ε ^ (-(1 + 1 / k)) := by
  have hlog_pos : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε0).mpr hε1)
  have hpow : ε ^ (-(1 + 1 / k)) = (1 / ε) * Real.exp (Real.log (1 / ε) / k) := by
    rw [Real.rpow_def_of_pos hε0]
    have harg : Real.log ε * -(1 + 1 / k) = -Real.log ε + Real.log (1 / ε) / k := by
      rw [Real.log_div one_ne_zero (ne_of_gt hε0), Real.log_one, zero_sub]
      ring
    rw [harg, Real.exp_add, Real.exp_neg, Real.exp_log hε0, one_div]
  rw [hpow]
  set u : ℝ := Real.log (1 / ε) / k
  have hu_pos : 0 < u := div_pos hlog_pos hk
  have hexp_u : Real.exp 1 * u ≤ Real.exp u := by
    have h1 : u ≤ Real.exp (u - 1) := by linarith [Real.add_one_le_exp (u - 1)]
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos 1))
    rwa [← Real.exp_add, add_sub_cancel] at h2
  have hmul := mul_le_mul_of_nonneg_right hexp_u (le_of_lt hk)
  have huk : u * k = Real.log (1 / ε) := div_mul_cancel₀ _ (ne_of_gt hk)
  have hstep : Real.exp 1 * Real.log (1 / ε) ≤ k * Real.exp u := by
    calc Real.exp 1 * Real.log (1 / ε) = Real.exp 1 * u * k := by rw [← huk]; ring
      _ ≤ Real.exp u * k := hmul
      _ = k * Real.exp u := mul_comm _ _
  have hinv_nn : 0 ≤ 1 / ε := by positivity
  calc Real.exp 1 * (1 / ε) * Real.log (1 / ε)
      = (1 / ε) * (Real.exp 1 * Real.log (1 / ε)) := by ring
    _ ≤ (1 / ε) * (k * Real.exp u) := mul_le_mul_of_nonneg_left hstep hinv_nn
    _ = k * ((1 / ε) * Real.exp u) := by ring

/-- **Noiseless optimal scaling (`eq:noiselesslimit`, `main.tex:725–727`)**:
evaluating `qoprimeNoiselessCallsCont` at `q = 1` and `k*(ε) = log(1/ε)` yields the exact quantum
scaling `C · e · (1 / ε) · log(1 / ε) · log(4 log(1 / ε) / δ)` for every `ε ∈ (0, 1)`. -/
theorem qoprime_noiseless_optimal_limit (C δ : ℝ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    qoprimeNoiselessCallsCont C (Real.log (1 / ε)) 1 ε δ =
      C * Real.exp 1 * (1 / ε) * Real.log (1 / ε) * Real.log (4 * Real.log (1 / ε) / δ) := by
  have hlog_pos : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε0).mpr hε1)
  have hlog_ne : Real.log (1 / ε) ≠ 0 := ne_of_gt hlog_pos
  unfold qoprimeNoiselessCallsCont
  have hpow : ε ^ (-(1 + 1 / Real.log (1 / ε))) = (1 / ε) * Real.exp 1 := by
    rw [Real.rpow_def_of_pos hε0]
    have hlog_inv : Real.log (1 / ε) = -Real.log ε := by simp [one_div]
    have harg : Real.log ε * -(1 + 1 / Real.log (1 / ε)) = -Real.log ε + 1 := by
      rw [hlog_inv]
      have hne : Real.log ε ≠ 0 := by intro h0; rw [h0, neg_zero] at hlog_inv; linarith
      field_simp
      ring
    rw [harg, Real.exp_add, Real.exp_neg, Real.exp_log hε0, one_div]
  rw [div_one, hpow]
  have harg2 : 4 / δ * Real.log (1 / ε) = 4 * Real.log (1 / ε) / δ := by ring
  rw [harg2]
  ring

/-! ### 3. Noisy QoPrime Asymptotics (`eq:noisyalgo`, `eq:prefactor`, `eq:noisylimit`) -/

/-- Noisy QoPrime call-scaling formula (`eq:prefactor`, `main.tex:765`) with integer ceiling
`⌈k / q⌉₊`. -/
noncomputable def qoprimeNoisyCalls (C k q γ ε δ : ℝ) : ℝ :=
  C * (Nat.ceil (k / q) : ℝ) * ε ^ (-(1 + q / k)) *
    Real.exp (2 * γ * (Real.pi / ε) ^ (1 - q / k)) *
    Real.log (4 / δ * (Nat.ceil (k / q) : ℝ))

/-- Optimal noisy `k*(ε, γ) = log(π/ε) / log(log(1/ε) / (2 γ log(π/ε)))` (`main.tex:789`). -/
noncomputable def qoprimeNoisyOptK (ε γ : ℝ) : ℝ :=
  Real.log (Real.pi / ε) / Real.log (Real.log (1 / ε) / (2 * γ * Real.log (Real.pi / ε)))

/-- **Quantum lower envelope (`main.tex:776–778`)**:
for any `C > 0`, `γ ≥ 0`, `δ ∈ (0, 4)`, `ε ∈ (0, 1]`, and valid parameters `1 ≤ q ≤ k`,
`qoprimeNoisyCalls` is bounded below by the quantum scaling `C · ε⁻¹ · log(4 / δ)`. -/
theorem qoprime_noisy_calls_lower_bound {C k q γ ε δ : ℝ}
    (hC : 0 < C) (hγ : 0 ≤ γ) (hδ0 : 0 < δ) (hδ4 : δ < 4)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hq : 0 < q) (hqk : q ≤ k) :
    C * (1 / ε) * Real.log (4 / δ) ≤ qoprimeNoisyCalls C k q γ ε δ := by
  have hk_pos : 0 < k := lt_of_lt_of_le hq hqk
  have hkq_ge1 : 1 ≤ k / q := (one_le_div hq).mpr hqk
  have hceil_ge1 : (1 : ℝ) ≤ (Nat.ceil (k / q) : ℝ) := by
    have h1 : 1 ≤ Nat.ceil (k / q) :=
      Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.ceil_pos.mpr (by linarith)))
    exact_mod_cast h1
  have hpow_ge : 1 / ε ≤ ε ^ (-(1 + q / k)) := by
    rw [one_div, ← Real.rpow_neg_one ε]
    have hqkn : 0 ≤ q / k := div_nonneg (le_of_lt hq) (le_of_lt hk_pos)
    exact Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (by linarith)
  have hexp_ge1 : 1 ≤ Real.exp (2 * γ * (Real.pi / ε) ^ (1 - q / k)) :=
    Real.one_le_exp (by
      have hpos : 0 < Real.pi / ε := div_pos Real.pi_pos hε0
      have : 0 ≤ (Real.pi / ε) ^ (1 - q / k) := le_of_lt (Real.rpow_pos_of_pos hpos _)
      positivity)
  have hlog_pos : 0 ≤ Real.log (4 / δ) := Real.log_nonneg (le_of_lt ((one_lt_div hδ0).mpr hδ4))
  have hlog_le : Real.log (4 / δ) ≤ Real.log (4 / δ * (Nat.ceil (k / q) : ℝ)) := by
    apply Real.log_le_log (div_pos (by norm_num) hδ0)
    nlinarith [div_pos (by norm_num : (0 : ℝ) < 4) hδ0]
  unfold qoprimeNoisyCalls
  have h1 : C * (1 / ε) ≤
      C * (Nat.ceil (k / q) : ℝ) * ε ^ (-(1 + q / k)) *
        Real.exp (2 * γ * (Real.pi / ε) ^ (1 - q / k)) := by
    have ha : C ≤ C * (Nat.ceil (k / q) : ℝ) := by nlinarith
    have hb : C * (1 / ε) ≤ C * (Nat.ceil (k / q) : ℝ) * ε ^ (-(1 + q / k)) :=
      mul_le_mul ha hpow_ge (by positivity) (by positivity)
    have hc : C * (Nat.ceil (k / q) : ℝ) * ε ^ (-(1 + q / k)) * 1 ≤
        C * (Nat.ceil (k / q) : ℝ) * ε ^ (-(1 + q / k)) *
          Real.exp (2 * γ * (Real.pi / ε) ^ (1 - q / k)) :=
      mul_le_mul_of_nonneg_left hexp_ge1 (by positivity)
    linarith
  exact mul_le_mul h1 hlog_le hlog_pos (by positivity)

/-- **Noisy classical limit (`eq:noisylimit`, `main.tex:788–795`)**:
For any fixed noise rate `γ ∈ (0, 1 / 2)` and real parameters `C, δ : ℝ` (intended for `C > 0`
and failure probability `δ ∈ (0, 1)`), evaluating `qoprimeNoisyCalls` along `q = k*(ε, γ) - 1`
with `k*(ε, γ) = qoprimeNoisyOptK ε γ` yields the exact classical-limit asymptotic constant
`lim_{ε → 0⁺} ε² · N(k*(ε, γ), k*(ε, γ) - 1, γ, ε, δ) = 2 C · (2 γ e) · log(8 / δ)`. -/
theorem qoprime_noisy_classical_limit (C δ : ℝ) {γ : ℝ} (hγ0 : 0 < γ) (hγ_half : γ < 1 / 2) :
    Tendsto
      (fun ε : ℝ ↦ ε ^ 2 * qoprimeNoisyCalls C (qoprimeNoisyOptK ε γ)
        (qoprimeNoisyOptK ε γ - 1) γ ε δ)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (2 * C * (2 * γ * Real.exp 1) * Real.log (8 / δ))) := by
  have htend_inv : Tendsto (fun ε : ℝ ↦ ε⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    tendsto_inv_nhdsGT_zero
  have htend_L1 : Tendsto (fun ε : ℝ ↦ Real.log (1 / ε)) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    (Real.tendsto_log_atTop.comp htend_inv).congr fun ε ↦ by simp [one_div]
  have htend_L2 : Tendsto (fun ε : ℝ ↦ Real.log (Real.pi / ε))
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    have h1 : Tendsto (fun ε : ℝ ↦ Real.pi / ε) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
      Filter.Tendsto.const_mul_atTop Real.pi_pos htend_inv
    exact Real.tendsto_log_atTop.comp h1
  have htend_ratio : Tendsto (fun ε : ℝ ↦ Real.log (1 / ε) / Real.log (Real.pi / ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have h1 : Tendsto (fun ε : ℝ ↦ 1 - Real.log Real.pi / Real.log (Real.pi / ε))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop htend_L2)
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin, htend_L2.eventually_gt_atTop 0] with ε hε hL2
    have hsplit : Real.log (Real.pi / ε) = Real.log Real.pi + Real.log (1 / ε) := by
      rw [Real.log_div (ne_of_gt Real.pi_pos) (ne_of_gt hε),
        Real.log_div one_ne_zero (ne_of_gt hε), Real.log_one]
      ring
    have hne : Real.log (Real.pi / ε) ≠ 0 := ne_of_gt hL2
    field_simp
    linarith
  have h2γ_inv_gt1 : 1 < 1 / (2 * γ) := (one_lt_div (by positivity)).mpr (by linarith)
  have htend_arg : Tendsto
      (fun ε : ℝ ↦ Real.log (1 / ε) / (2 * γ * Real.log (Real.pi / ε)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / (2 * γ))) := by
    have h1 := htend_ratio.div_const (2 * γ)
    refine h1.congr' ?_
    filter_upwards with ε
    ring
  have hlog_pos : 0 < Real.log (1 / (2 * γ)) := Real.log_pos h2γ_inv_gt1
  have htend_den : Tendsto
      (fun ε : ℝ ↦ Real.log (Real.log (1 / ε) / (2 * γ * Real.log (Real.pi / ε))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log (1 / (2 * γ)))) :=
    (Real.continuousAt_log (ne_of_gt (by positivity : (0 : ℝ) < 1 / (2 * γ)))).tendsto.comp
      htend_arg
  have htend_k : Tendsto (fun ε : ℝ ↦ qoprimeNoisyOptK ε γ)
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    have hinv_den : Tendsto
        (fun ε : ℝ ↦ (Real.log (Real.log (1 / ε) / (2 * γ * Real.log (Real.pi / ε))))⁻¹)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log (1 / (2 * γ)))⁻¹) :=
      htend_den.inv₀ (ne_of_gt hlog_pos)
    have hmul := Filter.Tendsto.atTop_mul_pos (inv_pos.mpr hlog_pos) htend_L2 hinv_den
    simpa [qoprimeNoisyOptK, div_eq_mul_inv] using hmul
  have htend_expPart : Tendsto
      (fun ε : ℝ ↦ Real.exp (Real.log (1 / ε) / Real.log (Real.pi / ε)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.exp 1)) :=
    (Real.continuous_exp.tendsto 1).comp htend_ratio
  have htend_epsPow : Tendsto
      (fun ε : ℝ ↦ (2 * γ * Real.log (Real.pi / ε) / Real.log (1 / ε)) ^
        (Real.log (1 / ε) / Real.log (Real.pi / ε)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * γ)) := by
    have hbase : Tendsto
        (fun ε : ℝ ↦ 2 * γ * Real.log (Real.pi / ε) / Real.log (1 / ε))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * γ)) := by
      have h1 : Tendsto (fun ε : ℝ ↦ (2 * γ) / (Real.log (1 / ε) / Real.log (Real.pi / ε)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * γ)) := by
        have h := (tendsto_const_nhds (x := 2 * γ)).div htend_ratio one_ne_zero
        rw [div_one] at h
        exact h
      refine h1.congr' ?_
      filter_upwards [htend_L1.eventually_gt_atTop 0, htend_L2.eventually_gt_atTop 0] with ε h1' h2'
      have hn1 : Real.log (1 / ε) ≠ 0 := ne_of_gt h1'
      have hn2 : Real.log (Real.pi / ε) ≠ 0 := ne_of_gt h2'
      field_simp
    have hcomp := Filter.Tendsto.rpow hbase htend_ratio (Or.inl (ne_of_gt (by positivity)))
    simpa using hcomp
  have htend_prod : Tendsto
      (fun ε : ℝ ↦ 2 * C *
        ((2 * γ * Real.log (Real.pi / ε) / Real.log (1 / ε)) ^
          (Real.log (1 / ε) / Real.log (Real.pi / ε)) *
        Real.exp (Real.log (1 / ε) / Real.log (Real.pi / ε))) *
        Real.log (8 / δ))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (2 * C * (2 * γ * Real.exp 1) * Real.log (8 / δ))) :=
    ((tendsto_const_nhds.mul (htend_epsPow.mul htend_expPart)).mul tendsto_const_nhds)
  refine htend_prod.congr' ?_
  filter_upwards [self_mem_nhdsWithin, htend_L1.eventually_gt_atTop 0,
    htend_L2.eventually_gt_atTop 0, htend_k.eventually_gt_atTop 2,
    htend_arg.eventually (Ioi_mem_nhds h2γ_inv_gt1)] with ε hε hL1 hL2 hk2 harg1
  set k : ℝ := qoprimeNoisyOptK ε γ
  have hk_pos : 0 < k := by linarith
  have hk1_pos : 0 < k - 1 := by linarith
  have hceil2 : Nat.ceil (k / (k - 1)) = 2 := by
    have hgt1 : 1 < k / (k - 1) := by
      rw [one_lt_div hk1_pos]; linarith
    have hle2 : k / (k - 1) ≤ 2 := by
      rw [div_le_iff₀ hk1_pos]; linarith
    have hle : Nat.ceil (k / (k - 1)) ≤ 2 := Nat.ceil_le.mpr (by exact_mod_cast hle2)
    have hgt : 1 < Nat.ceil (k / (k - 1)) := Nat.lt_ceil.mpr (by exact_mod_cast hgt1)
    omega
  have h1_sub : 1 - (k - 1) / k = 1 / k := by
    have hk_ne : k ≠ 0 := ne_of_gt hk_pos
    field_simp; ring
  have harg_pos : 0 < Real.log (1 / ε) / (2 * γ * Real.log (Real.pi / ε)) := by positivity
  have hlog_arg_pos : 0 < Real.log (Real.log (1 / ε) / (2 * γ * Real.log (Real.pi / ε))) :=
    Real.log_pos harg1
  have hL2_div_k : Real.log (Real.pi / ε) / k =
      Real.log (Real.log (1 / ε) / (2 * γ * Real.log (Real.pi / ε))) := by
    dsimp only [k, qoprimeNoisyOptK]
    have hne1 : Real.log (Real.pi / ε) ≠ 0 := ne_of_gt hL2
    have hne2 : Real.log (Real.log (1 / ε) / (2 * γ * Real.log (Real.pi / ε))) ≠ 0 :=
      ne_of_gt hlog_arg_pos
    field_simp
  have hpi_pow : (Real.pi / ε) ^ (1 / k) =
      Real.log (1 / ε) / (2 * γ * Real.log (Real.pi / ε)) := by
    rw [Real.rpow_def_of_pos (div_pos Real.pi_pos hε), mul_one_div, hL2_div_k,
      Real.exp_log harg_pos]
  have hexp_eq : Real.exp (2 * γ * (Real.pi / ε) ^ (1 - (k - 1) / k)) =
      Real.exp (Real.log (1 / ε) / Real.log (Real.pi / ε)) := by
    rw [h1_sub, hpi_pow]
    congr 1
    have hγ_ne : γ ≠ 0 := ne_of_gt hγ0
    field_simp
  have heps_pow : ε ^ 2 * ε ^ (-(1 + (k - 1) / k)) =
      (2 * γ * Real.log (Real.pi / ε) / Real.log (1 / ε)) ^
        (Real.log (1 / ε) / Real.log (Real.pi / ε)) := by
    have h2 : ε ^ (2 : ℕ) = ε ^ (2 : ℝ) := by norm_cast
    rw [h2, ← Real.rpow_add hε]
    have hexp_sum : (2 : ℝ) + -(1 + (k - 1) / k) = 1 / k := by
      have hk_ne : k ≠ 0 := ne_of_gt hk_pos
      field_simp
      ring
    rw [hexp_sum, Real.rpow_def_of_pos hε,
      Real.rpow_def_of_pos (by positivity : 0 < 2 * γ * Real.log (Real.pi / ε) / Real.log (1 / ε))]
    congr 1
    have hlog_inv : Real.log ε = -Real.log (1 / ε) := by
      rw [Real.log_div one_ne_zero (ne_of_gt hε), Real.log_one]; ring
    have hlog_recip : Real.log (2 * γ * Real.log (Real.pi / ε) / Real.log (1 / ε)) =
        -Real.log (Real.log (1 / ε) / (2 * γ * Real.log (Real.pi / ε))) := by
      rw [← Real.log_inv, inv_div]
    rw [hlog_inv, hlog_recip, ← hL2_div_k]
    have hL2_ne : Real.log (Real.pi / ε) ≠ 0 := ne_of_gt hL2
    have hk_ne : k ≠ 0 := ne_of_gt hk_pos
    field_simp
  unfold qoprimeNoisyCalls
  rw [hceil2, Nat.cast_ofNat, hexp_eq]
  have hlog8 : 4 / δ * (2 : ℝ) = 8 / δ := by ring
  rw [hlog8]
  calc 2 * C *
        ((2 * γ * Real.log (Real.pi / ε) / Real.log (1 / ε)) ^
          (Real.log (1 / ε) / Real.log (Real.pi / ε)) *
          Real.exp (Real.log (1 / ε) / Real.log (Real.pi / ε))) *
        Real.log (8 / δ)
      = 2 * C * (ε ^ 2 * ε ^ (-(1 + (k - 1) / k))) *
          Real.exp (Real.log (1 / ε) / Real.log (Real.pi / ε)) * Real.log (8 / δ) := by
        rw [heps_pow]; ring
    _ = ε ^ 2 * (C * 2 * ε ^ (-(1 + (k - 1) / k)) *
          Real.exp (Real.log (1 / ε) / Real.log (Real.pi / ε)) * Real.log (8 / δ)) := by ring

end Papers.arxiv_2012_03348
