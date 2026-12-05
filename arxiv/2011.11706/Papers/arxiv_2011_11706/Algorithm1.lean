module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Jowhari, "An Estimator for Matching
   Size in Low Arboricity Graphs with Two Applications", arXiv:2011.11706,
   https://arxiv.org/abs/2011.11706. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.PMF.Event
public import CslibFrontier.Probability.PMF.Uniform
public import Papers.arxiv_2011_11706.Defs

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm 1: High-Level Locally Superior Estimator (`lem:locally superioralg`)

This module formalizes Algorithm 1 and Lemma `lem:locally superioralg` from Section 3 of Hossein
Jowhari, *An Estimator for Matching Size in Low Arboricity Graphs with Two Applications*
(`arXiv:2011.11706`, `main.tex:855-908`): sampling `s` vertices uniformly without replacement
across `r = ⌈8 / ε²⌉` independent parallel repetitions yields a `(1 ± ε)`-approximation to
`ℓ(G)` with probability at least `7 / 8` whenever `s ≥ n / ℓ(G)`.

## Main definitions

* `Papers.arxiv_2011_11706.SubsetsCard`: the finite sample space of `s`-element subsets of `V`.
* `Papers.arxiv_2011_11706.singleTrialEstimate`: single-repetition estimate `(n / s) * |S ∩ L|`.
* `Papers.arxiv_2011_11706.avgEstimate`: average of `r` independent repetitions.
* `Papers.arxiv_2011_11706.highLevelEstimatorPMF`: the output distribution of Algorithm 1.

## Main results

* `Papers.arxiv_2011_11706.uniformOfFintype_prob_eq`,
  `Papers.arxiv_2011_11706.uniform_markov`,
  `Papers.arxiv_2011_11706.uniform_iid_chebyshev`: finite uniform probability helpers.
* `Papers.arxiv_2011_11706.singleTrialEstimate_mean_and_variance`: exact expectation `E[X] = ℓ`
  and variance bound `Var[X] ≤ (n / s) * ℓ - ℓ` (`main.tex:888-900`).
* `Papers.arxiv_2011_11706.highLevelEstimator_prob_bound`: Lemma `lem:locally superioralg`
  (`main.tex:873-878`).
-/

public section

namespace Papers.arxiv_2011_11706

open SimpleGraph Cslib.Probability.PMF

section FiniteProbabilityHelpers

/-- Uniform `PMF` event probability expressed as `|filter P| / |Ω|`. -/
theorem uniformOfFintype_prob_eq {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (P : Ω → Prop) [DecidablePred P] :
    ((uniformOfFintype Ω).toOuterMeasure {ω | P ω}).toReal =
      ((Finset.univ.filter P).card : ℝ) / (Fintype.card Ω : ℝ) := by
  simpa using toOuterMeasure_uniformOfFintype_toReal (α := Ω) {ω | P ω}

/-- Finite Markov's inequality on a uniform sample space. -/
theorem uniform_markov {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ)
    (hf : ∀ ω, 0 ≤ f ω) {t : ℝ} (ht : 0 < t) [DecidablePred fun ω ↦ t ≤ f ω] :
    ((Finset.univ.filter fun ω ↦ t ≤ f ω).card : ℝ) / (Fintype.card Ω : ℝ) ≤
      (∑ ω : Ω, f ω) / ((Fintype.card Ω : ℝ) * t) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : t * ((Finset.univ.filter fun ω ↦ t ≤ f ω).card : ℝ) ≤ ∑ ω : Ω, f ω := by
    calc
      t * ((Finset.univ.filter fun ω ↦ t ≤ f ω).card : ℝ)
          = ∑ _ ∈ Finset.univ.filter (fun ω ↦ t ≤ f ω), t := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ ω ∈ Finset.univ.filter (fun ω ↦ t ≤ f ω), f ω :=
            Finset.sum_le_sum fun ω hω ↦ (Finset.mem_filter.mp hω).2
      _ ≤ ∑ ω : Ω, f ω := Finset.sum_le_univ_sum_of_nonneg hf
  rw [div_le_div_iff₀ hcard_pos (mul_pos hcard_pos ht)]
  nlinarith

/-- Sum of `g (ω i)` over all tuples `ω : Fin r → Ω` factors out coordinate `i`. -/
private lemma sum_pi_single {Ω : Type*} [Fintype Ω] {r : ℕ} (i : Fin r) (g : Ω → ℝ) :
    ∑ ω : Fin r → Ω, g (ω i) = (Fintype.card Ω : ℝ) ^ (r - 1) * ∑ x : Ω, g x := by
  classical
  let e : (Fin r → Ω) ≃ Ω × ({k : Fin r // k ≠ i} → Ω) :=
    { toFun := fun ω ↦ (ω i, fun k ↦ ω k.1)
      invFun := fun ⟨x, rest⟩ k ↦ if hk : k = i then x else rest ⟨k, hk⟩
      left_inv := fun ω ↦ by
        funext k
        by_cases hk : k = i
        · subst hk; simp
        · simp [hk]
      right_inv := fun ⟨x, rest⟩ ↦ by
        ext
        · simp
        · rename_i k
          simp [k.2] }
  rw [Fintype.sum_equiv e (fun ω ↦ g (ω i)) (fun p ↦ g p.1) (fun _ ↦ rfl),
    Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul, mul_comm]
  congr 1
  rw [Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  norm_cast

/-- Cross-term vanishing: if `∑ x, g x = 0` and `i ≠ j`, then
`∑ ω : Fin r → Ω, g (ω i) * g (ω j) = 0`. -/
private lemma sum_pi_cross_eq_zero {Ω : Type*} [Fintype Ω] {r : ℕ} {i j : Fin r} (hij : i ≠ j)
    (g : Ω → ℝ) (hzero : ∑ x : Ω, g x = 0) :
    ∑ ω : Fin r → Ω, g (ω i) * g (ω j) = 0 := by
  classical
  let e : (Fin r → Ω) ≃ Ω × ({k : Fin r // k ≠ i} → Ω) :=
    { toFun := fun ω ↦ (ω i, fun k ↦ ω k.1)
      invFun := fun ⟨x, rest⟩ k ↦ if hk : k = i then x else rest ⟨k, hk⟩
      left_inv := fun ω ↦ by
        funext k
        by_cases hk : k = i
        · subst hk; simp
        · simp [hk]
      right_inv := fun ⟨x, rest⟩ ↦ by
        ext
        · simp
        · rename_i k
          simp [k.2] }
  let j' : {k : Fin r // k ≠ i} := ⟨j, hij.symm⟩
  rw [Fintype.sum_equiv e (fun ω ↦ g (ω i) * g (ω j)) (fun p ↦ g p.1 * g (p.2 j')) (fun _ ↦ rfl),
    Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, hzero, zero_mul]

/-- Finite Chebyshev's inequality for the sample mean of `r` independent uniform draws from `Ω`. -/
theorem uniform_iid_chebyshev {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) {r : ℕ}
    (hr : 0 < r) {t : ℝ} (ht : 0 < t) :
    let μ : ℝ := (∑ x : Ω, f x) / (Fintype.card Ω : ℝ)
    let v : ℝ := (∑ x : Ω, (f x - μ) ^ 2) / (Fintype.card Ω : ℝ)
    ((uniformOfFintype (Fin r → Ω)).toOuterMeasure
      {ω | t ≤ |(∑ i : Fin r, f (ω i)) / (r : ℝ) - μ|}).toReal ≤
      v / ((r : ℝ) * t ^ 2) := by
  classical
  intro μ v
  have hcard_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  let g : Ω → ℝ := fun x ↦ f x - μ
  have hg_zero : ∑ x : Ω, g x = 0 := by
    simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, μ]
    field_simp
    ring
  have hg_sq : ∑ x : Ω, g x ^ 2 = (Fintype.card Ω : ℝ) * v := by
    simp only [g, v]
    field_simp
  have hsum_sq : ∑ ω : Fin r → Ω, ((∑ i : Fin r, f (ω i)) / (r : ℝ) - μ) ^ 2 =
      (Fintype.card Ω : ℝ) ^ r * (v / (r : ℝ)) := by
    have hdiff : ∀ ω : Fin r → Ω,
        (∑ i : Fin r, f (ω i)) / (r : ℝ) - μ = (∑ i : Fin r, g (ω i)) / (r : ℝ) := by
      intro ω
      simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp
    simp_rw [hdiff, div_pow, ← Finset.sum_div, sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∑ i : Fin r, ∑ ω : Fin r → Ω, ∑ j : Fin r, g (ω i) * g (ω j) =
        (r : ℝ) * ((Fintype.card Ω : ℝ) ^ r * v) := by
      have hswap : ∀ i : Fin r,
          ∑ ω : Fin r → Ω, ∑ j : Fin r, g (ω i) * g (ω j) =
            (Fintype.card Ω : ℝ) ^ r * v := by
        intro i
        rw [Finset.sum_comm, Finset.sum_eq_single i]
        · have h1 := sum_pi_single i (fun x ↦ g x * g x)
          have h2 : ∑ x : Ω, g x * g x = (Fintype.card Ω : ℝ) * v := by
            simpa only [sq] using hg_sq
          rw [h1, h2, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hr]
        · intro j _ hji
          exact sum_pi_cross_eq_zero hji.symm g hg_zero
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      simp_rw [hswap, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hinner]
    field_simp
  rw [uniformOfFintype_prob_eq]
  have hfilt : (Finset.univ.filter fun ω : Fin r → Ω ↦
      t ≤ |(∑ i : Fin r, f (ω i)) / (r : ℝ) - μ|) =
      Finset.univ.filter fun ω : Fin r → Ω ↦
        t ^ 2 ≤ ((∑ i : Fin r, f (ω i)) / (r : ℝ) - μ) ^ 2 := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← sq_abs ((∑ i : Fin r, f (ω i)) / (r : ℝ) - μ)]
    exact (sq_le_sq₀ ht.le (abs_nonneg _)).symm
  rw [hfilt]
  have hmk := uniform_markov (fun ω : Fin r → Ω ↦ ((∑ i : Fin r, f (ω i)) / (r : ℝ) - μ) ^ 2)
    (fun _ ↦ sq_nonneg _) (sq_pos_of_pos ht)
  refine hmk.trans ?_
  rw [hsum_sq, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  have hpow_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) ^ r := pow_pos hcard_pos r
  have htsq_pos : (0 : ℝ) < t ^ 2 := sq_pos_of_pos ht
  have heq : (Fintype.card Ω : ℝ) ^ r * (v / (r : ℝ)) / ((Fintype.card Ω : ℝ) ^ r * t ^ 2) =
      v / ((r : ℝ) * t ^ 2) := by
    field_simp
  exact le_of_eq heq

/-- Standard variance identity `Var(f) = E[f²] - (E[f])²` on a finite uniform space. -/
theorem uniform_variance_eq_sub {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) :
    let μ : ℝ := (∑ x : Ω, f x) / (Fintype.card Ω : ℝ)
    (∑ x : Ω, (f x - μ) ^ 2) / (Fintype.card Ω : ℝ) =
      (∑ x : Ω, f x ^ 2) / (Fintype.card Ω : ℝ) - μ ^ 2 := by
  intro μ
  have hcard_ne : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hexp : ∑ x : Ω, (f x - μ) ^ 2 =
      (∑ x : Ω, f x ^ 2) - 2 * μ * (∑ x : Ω, f x) + (Fintype.card Ω : ℝ) * μ ^ 2 := by
    calc
      ∑ x : Ω, (f x - μ) ^ 2 = ∑ x : Ω, (f x ^ 2 - 2 * μ * f x + μ ^ 2) :=
        Finset.sum_congr rfl fun x _ ↦ by ring
      _ = (∑ x : Ω, f x ^ 2) - (∑ x : Ω, 2 * μ * f x) + ∑ _ : Ω, μ ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (∑ x : Ω, f x ^ 2) - 2 * μ * (∑ x : Ω, f x) + (Fintype.card Ω : ℝ) * μ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hexp]
  have hsum_f : ∑ x : Ω, f x = (Fintype.card Ω : ℝ) * μ := by
    simp only [μ]; field_simp
  rw [hsum_f]
  field_simp
  ring

end FiniteProbabilityHelpers

section AlgorithmOne

variable {V : Type*} [Fintype V]

/-- The finite type of `s`-element subsets of `V`, modeling uniform sampling without replacement
in Algorithm 1 (`main.tex:862`). -/
abbrev SubsetsCard (V : Type*) (s : ℕ) : Type _ :=
  {S : Finset V // S.card = s}

/-- `SubsetsCard V s` is nonempty whenever `s ≤ Fintype.card V`. -/
theorem nonempty_subsetsCard {s : ℕ} (hs : s ≤ Fintype.card V) :
    Nonempty (SubsetsCard V s) := by
  obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq (by simpa using hs : s ≤ Finset.univ.card)
  exact ⟨⟨S, hScard⟩⟩

/-- Cardinality of `SubsetsCard V s` is `(Fintype.card V).choose s`. -/
theorem card_subsetsCard (s : ℕ) :
    Fintype.card (SubsetsCard V s) = (Fintype.card V).choose s := by
  classical
  let e : SubsetsCard V s ≃ (Finset.univ : Finset V).powersetCard s :=
    { toFun := fun ⟨S, hS⟩ ↦ ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS⟩⟩
      invFun := fun ⟨S, hS⟩ ↦ ⟨S, (Finset.mem_powersetCard.mp hS).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]

/-- Number of `s`-subsets containing a fixed vertex `u` is `(n - 1).choose (s - 1)`. -/
private lemma card_subsetsCard_containing [DecidableEq V] {s : ℕ} (hs : 1 ≤ s) (u : V) :
    (Finset.univ.filter fun S : SubsetsCard V s ↦ u ∈ S.1).card =
      (Fintype.card V - 1).choose (s - 1) := by
  let e : {S : SubsetsCard V s // u ∈ S.1} ≃
      ((Finset.univ : Finset V).erase u).powersetCard (s - 1) :=
    { toFun := fun ⟨⟨S, hS⟩, hu⟩ ↦
        ⟨S.erase u, Finset.mem_powersetCard.mpr
          ⟨Finset.erase_subset_erase u (Finset.subset_univ S),
            by rw [Finset.card_erase_of_mem hu, hS]⟩⟩
      invFun := fun ⟨T, hT⟩ ↦
        have hTsub : T ⊆ Finset.univ.erase u := (Finset.mem_powersetCard.mp hT).1
        have hTcard : T.card = s - 1 := (Finset.mem_powersetCard.mp hT).2
        have huT : u ∉ T := fun h ↦ (Finset.mem_erase.mp (hTsub h)).1 rfl
        ⟨⟨insert u T, by rw [Finset.card_insert_of_notMem huT, hTcard]; omega⟩,
          Finset.mem_insert_self u T⟩
      left_inv := fun ⟨⟨S, _⟩, hu⟩ ↦ Subtype.ext (Subtype.ext (Finset.insert_erase hu))
      right_inv := fun ⟨T, hT⟩ ↦ by
        have hTsub : T ⊆ Finset.univ.erase u := (Finset.mem_powersetCard.mp hT).1
        have huT : u ∉ T := fun h ↦ (Finset.mem_erase.mp (hTsub h)).1 rfl
        exact Subtype.ext (Finset.erase_insert huT) }
  have h1 : (Finset.univ.filter fun S : SubsetsCard V s ↦ u ∈ S.1).card =
      Fintype.card {S : SubsetsCard V s // u ∈ S.1} := (Fintype.card_subtype _).symm
  rw [h1, Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]

/-- Number of `s`-subsets containing two distinct fixed vertices `u ≠ v`. -/
private lemma card_subsetsCard_containing_pair [DecidableEq V] {s : ℕ} (hs : 2 ≤ s) {u v : V}
    (huv : u ≠ v) :
    (Finset.univ.filter fun S : SubsetsCard V s ↦ u ∈ S.1 ∧ v ∈ S.1).card =
      (Fintype.card V - 2).choose (s - 2) := by
  let U := ((Finset.univ : Finset V).erase u).erase v
  let e : {S : SubsetsCard V s // u ∈ S.1 ∧ v ∈ S.1} ≃ U.powersetCard (s - 2) :=
    { toFun := fun ⟨⟨S, hS⟩, hu, hv⟩ ↦
        have hv' : v ∈ S.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
        ⟨(S.erase u).erase v, Finset.mem_powersetCard.mpr
          ⟨Finset.erase_subset_erase v (Finset.erase_subset_erase u (Finset.subset_univ S)),
            by rw [Finset.card_erase_of_mem hv', Finset.card_erase_of_mem hu, hS]; omega⟩⟩
      invFun := fun ⟨T, hT⟩ ↦
        have hTsub : T ⊆ U := (Finset.mem_powersetCard.mp hT).1
        have hTcard : T.card = s - 2 := (Finset.mem_powersetCard.mp hT).2
        have hvT : v ∉ T := fun h ↦ (Finset.mem_erase.mp (hTsub h)).1 rfl
        have huT : u ∉ T := fun h ↦
          (Finset.mem_erase.mp (Finset.mem_erase.mp (hTsub h)).2).1 rfl
        have hu_ins : u ∉ insert v T := by
          simp only [Finset.mem_insert, not_or]; exact ⟨huv, huT⟩
        ⟨⟨insert u (insert v T), by
            rw [Finset.card_insert_of_notMem hu_ins, Finset.card_insert_of_notMem hvT, hTcard]
            omega⟩,
          Finset.mem_insert_self u _, Finset.mem_insert_of_mem (Finset.mem_insert_self v T)⟩
      left_inv := fun ⟨⟨S, _⟩, hu, hv⟩ ↦ by
        have hv' : v ∈ S.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
        apply Subtype.ext
        apply Subtype.ext
        dsimp only
        rw [Finset.insert_erase hv', Finset.insert_erase hu]
      right_inv := fun ⟨T, hT⟩ ↦ by
        have hTsub : T ⊆ U := (Finset.mem_powersetCard.mp hT).1
        have hvT : v ∉ T := fun h ↦ (Finset.mem_erase.mp (hTsub h)).1 rfl
        have huT : u ∉ T := fun h ↦
          (Finset.mem_erase.mp (Finset.mem_erase.mp (hTsub h)).2).1 rfl
        have hu_ins : u ∉ insert v T := by
          simp only [Finset.mem_insert, not_or]; exact ⟨huv, huT⟩
        apply Subtype.ext
        dsimp only
        rw [Finset.erase_insert hu_ins, Finset.erase_insert hvT] }
  have h1 : (Finset.univ.filter fun S : SubsetsCard V s ↦ u ∈ S.1 ∧ v ∈ S.1).card =
      Fintype.card {S : SubsetsCard V s // u ∈ S.1 ∧ v ∈ S.1} := (Fintype.card_subtype _).symm
  have hv_in : v ∈ (Finset.univ : Finset V).erase u :=
    Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
  rw [h1, Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard]
  simp only [U, Finset.card_erase_of_mem hv_in, Finset.card_erase_of_mem (Finset.mem_univ u),
    Finset.card_univ, Nat.sub_sub]

/-- Single-repetition estimator `(n / s) * |S ∩ L|` from steps 1--4 of Algorithm 1
(`main.tex:862-868`). -/
noncomputable def singleTrialEstimate (G : SimpleGraph V) (s : ℕ) (S : SubsetsCard V s) : ℝ := by
  classical
  exact ((Fintype.card V : ℝ) / (s : ℝ)) * ((S.1.filter (IsLocallySuperior G)).card : ℝ)

/-- Average of `r` independent repetitions in Algorithm 1 (`main.tex:859-860`). -/
noncomputable def avgEstimate (G : SimpleGraph V) (s r : ℕ)
    (ω : Fin r → SubsetsCard V s) : ℝ :=
  (∑ i : Fin r, singleTrialEstimate G s (ω i)) / (r : ℝ)

/-- The output distribution of Algorithm 1 (`main.tex:855-871`). -/
noncomputable def highLevelEstimatorPMF (G : SimpleGraph V) {s : ℕ}
    (hs : s ≤ Fintype.card V) (r : ℕ) : PMF ℝ :=
  have : Nonempty (SubsetsCard V s) := nonempty_subsetsCard hs
  (uniformOfFintype (Fin r → SubsetsCard V s)).map (avgEstimate G s r)

/-- Explicit formula for `singleTrialEstimate` in terms of any `DecidablePred` instance. -/
theorem singleTrialEstimate_eq_mul_card (G : SimpleGraph V) (s : ℕ) (S : SubsetsCard V s)
    [DecidablePred (IsLocallySuperior G)] :
    singleTrialEstimate G s S =
      ((Fintype.card V : ℝ) / (s : ℝ)) * ((S.1.filter (IsLocallySuperior G)).card : ℝ) := by
  simp only [singleTrialEstimate]
  congr 2
  exact congrArg Finset.card (by ext x; simp)

/-- Explicit formula for `avgEstimate` as the arithmetic mean of `r` trials. -/
theorem avgEstimate_eq_sum_div (G : SimpleGraph V) (s r : ℕ) (ω : Fin r → SubsetsCard V s) :
    avgEstimate G s r ω = (∑ i : Fin r, singleTrialEstimate G s (ω i)) / (r : ℝ) := by
  rfl

/-- Outer measure of `highLevelEstimatorPMF` pulled back along `avgEstimate`. -/
theorem highLevelEstimatorPMF_toOuterMeasure (G : SimpleGraph V) {s : ℕ}
    (hs : s ≤ Fintype.card V) (r : ℕ) [Nonempty (SubsetsCard V s)] (A : Set ℝ) :
    (highLevelEstimatorPMF G hs r).toOuterMeasure A =
      (uniformOfFintype (Fin r → SubsetsCard V s)).toOuterMeasure (avgEstimate G s r ⁻¹' A) := by
  unfold highLevelEstimatorPMF
  rw [PMF.toOuterMeasure_map_apply]

/-- Exact expectation `E[X] = ℓ(G)` and variance bound `Var[X] ≤ (n / s) * ℓ(G) - ℓ(G)` for a
single repetition of Algorithm 1 (`main.tex:888-900`). -/
theorem singleTrialEstimate_mean_and_variance (G : SimpleGraph V) {s : ℕ}
    (hs_pos : 1 ≤ s) (hs_le : s ≤ Fintype.card V) :
    let μ : ℝ := (∑ S : SubsetsCard V s, singleTrialEstimate G s S) /
      (Fintype.card (SubsetsCard V s) : ℝ)
    μ = (locallySuperiorCount G : ℝ) ∧
      (∑ S : SubsetsCard V s, (singleTrialEstimate G s S - μ) ^ 2) /
        (Fintype.card (SubsetsCard V s) : ℝ) ≤
        ((Fintype.card V : ℝ) / (s : ℝ)) * (locallySuperiorCount G : ℝ) -
          (locallySuperiorCount G : ℝ) := by
  classical
  have : Nonempty (SubsetsCard V s) := nonempty_subsetsCard hs_le
  intro μ
  let n := Fintype.card V
  let L : Finset V := (locallySuperiorSet G).toFinset
  have hL_card : L.card = locallySuperiorCount G := by
    rw [locallySuperiorCount_eq_ncard, ← Set.ncard_coe_finset, Set.coe_toFinset]
  have hn_pos : 1 ≤ n := hs_pos.trans hs_le
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hs_real : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
  have hchoose_pos : (0 : ℝ) < ((n.choose s : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hs_le)
  have hcard_eq : (Fintype.card (SubsetsCard V s) : ℝ) = (n.choose s : ℝ) := by
    exact_mod_cast card_subsetsCard (V := V) s
  have hprob1 : ∀ u : V,
      ((Finset.univ.filter fun S : SubsetsCard V s ↦ u ∈ S.1).card : ℝ) /
        (n.choose s : ℝ) = (s : ℝ) / (n : ℝ) := by
    intro u
    rw [card_subsetsCard_containing hs_pos u]
    have hnat : n * (n - 1).choose (s - 1) = n.choose s * s := by
      have h := Nat.add_one_mul_choose_eq (n - 1) (s - 1)
      have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn_pos
      have hs1 : s - 1 + 1 = s := Nat.sub_add_cancel hs_pos
      rw [hn1, hs1] at h
      exact h
    have hreal : (n : ℝ) * ((n - 1).choose (s - 1) : ℝ) = (n.choose s : ℝ) * (s : ℝ) := by
      exact_mod_cast hnat
    rw [div_eq_div_iff hchoose_pos.ne' hn_real.ne']
    linarith
  have hsingle_eq : ∀ S : SubsetsCard V s,
      singleTrialEstimate G s S =
        ((n : ℝ) / (s : ℝ)) * ∑ u ∈ L, (if u ∈ S.1 then (1 : ℝ) else 0) := by
    intro S
    simp only [singleTrialEstimate, n]
    congr 1
    have hfilt : (S.1.filter (IsLocallySuperior G)) = L.filter (fun u ↦ u ∈ S.1) := by
      ext u
      simp only [Finset.mem_filter, Set.mem_toFinset, mem_locallySuperiorSet_iff, L]
      exact and_comm
    rw [hfilt, Finset.sum_boole]
  have hμ : μ = (locallySuperiorCount G : ℝ) := by
    simp only [μ, hcard_eq]
    simp_rw [hsingle_eq, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ u ∈ L,
        ∑ S : SubsetsCard V s, (if u ∈ S.1 then (1 : ℝ) else 0) =
          ((Finset.univ.filter fun S : SubsetsCard V s ↦ u ∈ S.1).card : ℝ) := by
      intro u _
      rw [Finset.sum_boole]
    rw [Finset.sum_congr rfl hinner, mul_div_assoc, Finset.sum_div]
    have hsum_prob :
        ∑ u ∈ L, ((Finset.univ.filter fun S : SubsetsCard V s ↦ u ∈ S.1).card : ℝ) /
          (n.choose s : ℝ) = (L.card : ℝ) * ((s : ℝ) / (n : ℝ)) := by
      rw [Finset.sum_congr rfl fun u _ ↦ hprob1 u, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_prob, hL_card]
    field_simp
  refine ⟨hμ, ?_⟩
  have hvar_eq : (∑ S : SubsetsCard V s, (singleTrialEstimate G s S - μ) ^ 2) /
      (Fintype.card (SubsetsCard V s) : ℝ) =
      (∑ S : SubsetsCard V s, singleTrialEstimate G s S ^ 2) /
        (Fintype.card (SubsetsCard V s) : ℝ) - μ ^ 2 :=
    uniform_variance_eq_sub (singleTrialEstimate G s)
  rw [hvar_eq, hμ, hcard_eq]
  have hprob2 : ∀ u v : V, u ≠ v →
      ((Finset.univ.filter fun S : SubsetsCard V s ↦ u ∈ S.1 ∧ v ∈ S.1).card : ℝ) /
        (n.choose s : ℝ) ≤ ((s : ℝ) / (n : ℝ)) ^ 2 := by
    intro u v huv
    have hn2 : 2 ≤ n := by
      have : ({u, v} : Finset V).card ≤ Finset.univ.card := Finset.card_le_univ _
      rw [Finset.card_pair huv, Finset.card_univ] at this
      exact this
    by_cases hs2 : 2 ≤ s
    · rw [card_subsetsCard_containing_pair hs2 huv]
      have hnat1 : n * (n - 1).choose (s - 1) = n.choose s * s := by
        have h := Nat.add_one_mul_choose_eq (n - 1) (s - 1)
        rwa [Nat.sub_add_cancel hn_pos, Nat.sub_add_cancel hs_pos] at h
      have hnat2 : (n - 1) * (n - 2).choose (s - 2) = (n - 1).choose (s - 1) * (s - 1) := by
        have h := Nat.add_one_mul_choose_eq (n - 2) (s - 2)
        have h1 : n - 2 + 1 = n - 1 := by omega
        have h2 : s - 2 + 1 = s - 1 := by omega
        rwa [h1, h2] at h
      have hnat : n * (n - 1) * (n - 2).choose (s - 2) = n.choose s * (s * (s - 1)) := by
        calc
          n * (n - 1) * (n - 2).choose (s - 2)
              = n * ((n - 1) * (n - 2).choose (s - 2)) := by ring
          _ = n * ((n - 1).choose (s - 1) * (s - 1)) := by rw [hnat2]
          _ = (n * (n - 1).choose (s - 1)) * (s - 1) := by ring
          _ = n.choose s * s * (s - 1) := by rw [hnat1]
          _ = n.choose s * (s * (s - 1)) := by ring
      have hreal : (n : ℝ) * ((n : ℝ) - 1) * ((n - 2).choose (s - 2) : ℝ) =
          (n.choose s : ℝ) * ((s : ℝ) * ((s : ℝ) - 1)) := by
        have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub hn_pos, Nat.cast_one]
        have h2 : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
          rw [Nat.cast_sub hs_pos, Nat.cast_one]
        have h3 : ((n * (n - 1) * (n - 2).choose (s - 2) : ℕ) : ℝ) =
            ((n.choose s * (s * (s - 1)) : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at h3
        rw [h1, h2] at h3
        exact h3
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        linarith
      have hs_le_r : (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs_le
      have hratio : ((n - 2).choose (s - 2) : ℝ) / (n.choose s : ℝ) =
          (s : ℝ) * ((s : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1)) := by
        rw [div_eq_div_iff hchoose_pos.ne' (mul_pos hn_real hn1_pos).ne']
        linarith
      rw [hratio, div_pow, div_le_div_iff₀ (mul_pos hn_real hn1_pos) (sq_pos_of_pos hn_real)]
      have hdiff : (s : ℝ) * ((s : ℝ) - 1) * (n : ℝ) ^ 2 -
          (s : ℝ) ^ 2 * ((n : ℝ) * ((n : ℝ) - 1)) =
          (s : ℝ) * (n : ℝ) * ((s : ℝ) - (n : ℝ)) := by ring
      have hnonpos : (s : ℝ) * (n : ℝ) * ((s : ℝ) - (n : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hs_real.le hn_real.le) (sub_nonpos.mpr hs_le_r)
      linarith
    · have hs1 : s = 1 := by omega
      have hempty : (Finset.univ.filter fun S : SubsetsCard V s ↦ u ∈ S.1 ∧ v ∈ S.1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        rintro ⟨S, hSc⟩ _ ⟨hu, hv⟩
        exact huv (Finset.card_le_one.mp (by omega : S.card ≤ 1) u hu v hv)
      rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
      positivity
  have hEsq :
      (∑ S : SubsetsCard V s, singleTrialEstimate G s S ^ 2) / (n.choose s : ℝ) ≤
        ((n : ℝ) / (s : ℝ)) * (L.card : ℝ) + (L.card : ℝ) * ((L.card : ℝ) - 1) := by
    have hexpand : ∀ S : SubsetsCard V s,
        singleTrialEstimate G s S ^ 2 =
          ((n : ℝ) / (s : ℝ)) ^ 2 *
            (∑ u ∈ L, (if u ∈ S.1 then (1 : ℝ) else 0) +
              ∑ u ∈ L, ∑ v ∈ L.erase u,
                (if u ∈ S.1 ∧ v ∈ S.1 then (1 : ℝ) else 0)) := by
      intro S
      rw [hsingle_eq S, mul_pow]
      congr 1
      rw [sq, Finset.sum_mul_sum]
      have hdiag : ∀ u ∈ L,
          ∑ v ∈ L, (if u ∈ S.1 then (1 : ℝ) else 0) * (if v ∈ S.1 then (1 : ℝ) else 0) =
            (if u ∈ S.1 then (1 : ℝ) else 0) +
              ∑ v ∈ L.erase u, (if u ∈ S.1 ∧ v ∈ S.1 then (1 : ℝ) else 0) := by
        intro u hu
        rw [← Finset.add_sum_erase _ _ hu]
        congr 1
        · split_ifs <;> norm_num
        · refine Finset.sum_congr rfl fun v _ ↦ ?_
          split_ifs <;> simp_all
      rw [Finset.sum_congr rfl hdiag, Finset.sum_add_distrib]
    simp_rw [hexpand, ← Finset.mul_sum, Finset.sum_add_distrib]
    rw [mul_div_assoc, add_div]
    have hdiag_sum :
        (∑ S : SubsetsCard V s, ∑ u ∈ L, (if u ∈ S.1 then (1 : ℝ) else 0)) / (n.choose s : ℝ) =
          (L.card : ℝ) * ((s : ℝ) / (n : ℝ)) := by
      rw [Finset.sum_comm, Finset.sum_div]
      have h1 : ∀ u ∈ L,
          (∑ S : SubsetsCard V s, (if u ∈ S.1 then (1 : ℝ) else 0)) / (n.choose s : ℝ) =
            (s : ℝ) / (n : ℝ) := by
        intro u _
        rw [Finset.sum_boole]
        exact hprob1 u
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    have hoff_sum :
        (∑ S : SubsetsCard V s, ∑ u ∈ L, ∑ v ∈ L.erase u,
            (if u ∈ S.1 ∧ v ∈ S.1 then (1 : ℝ) else 0)) / (n.choose s : ℝ) ≤
          (L.card : ℝ) * ((L.card : ℝ) - 1) * ((s : ℝ) / (n : ℝ)) ^ 2 := by
      rw [Finset.sum_comm, Finset.sum_div]
      have h1 : ∀ u ∈ L,
          (∑ S : SubsetsCard V s, ∑ v ∈ L.erase u,
              (if u ∈ S.1 ∧ v ∈ S.1 then (1 : ℝ) else 0)) / (n.choose s : ℝ) ≤
            ((L.card : ℝ) - 1) * ((s : ℝ) / (n : ℝ)) ^ 2 := by
        intro u hu
        rw [Finset.sum_comm, Finset.sum_div]
        calc
          ∑ v ∈ L.erase u,
              (∑ S : SubsetsCard V s, (if u ∈ S.1 ∧ v ∈ S.1 then (1 : ℝ) else 0)) /
                (n.choose s : ℝ)
              ≤ ∑ _ ∈ L.erase u, ((s : ℝ) / (n : ℝ)) ^ 2 := by
                refine Finset.sum_le_sum fun v hv ↦ ?_
                rw [Finset.sum_boole]
                exact hprob2 u v (Finset.mem_erase.mp hv).1.symm
          _ = ((L.erase u).card : ℝ) * ((s : ℝ) / (n : ℝ)) ^ 2 := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ = ((L.card : ℝ) - 1) * ((s : ℝ) / (n : ℝ)) ^ 2 := by
                rw [Finset.card_erase_of_mem hu, Nat.cast_sub (Finset.card_pos.mpr ⟨u, hu⟩),
                  Nat.cast_one]
      calc
        ∑ u ∈ L, (∑ S : SubsetsCard V s, ∑ v ∈ L.erase u,
            (if u ∈ S.1 ∧ v ∈ S.1 then (1 : ℝ) else 0)) / (n.choose s : ℝ)
            ≤ ∑ _ ∈ L, ((L.card : ℝ) - 1) * ((s : ℝ) / (n : ℝ)) ^ 2 := Finset.sum_le_sum h1
        _ = (L.card : ℝ) * ((L.card : ℝ) - 1) * ((s : ℝ) / (n : ℝ)) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    rw [hdiag_sum]
    have hcoeff_nonneg : (0 : ℝ) ≤ ((n : ℝ) / (s : ℝ)) ^ 2 := sq_nonneg _
    refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl hoff_sum) hcoeff_nonneg).trans_eq ?_
    field_simp
  rw [← hL_card]
  linarith

/-- **Lemma `lem:locally superioralg`** (`main.tex:873-878`): assuming `s ≥ n / ℓ(G)` (with
`ℓ(G) > 0`, `s ≤ n`, `ε > 0`, and `r = ⌈8 / ε²⌉`), Algorithm 1 returns a `(1 ± ε)`-approximation
of `ℓ(G)` with probability at least `7 / 8` (and error probability at most `1 / 8`). -/
theorem highLevelEstimator_prob_bound (G : SimpleGraph V) {s : ℕ} {ε : ℝ}
    (hε : 0 < ε) (hL_pos : 0 < locallySuperiorCount G)
    (hs_le : s ≤ Fintype.card V)
    (hs_ge : (Fintype.card V : ℝ) / (locallySuperiorCount G : ℝ) ≤ (s : ℝ)) :
    let r := Nat.ceil (8 / ε ^ 2)
    ((highLevelEstimatorPMF G hs_le r).toOuterMeasure
        {y | ε * (locallySuperiorCount G : ℝ) < |y - (locallySuperiorCount G : ℝ)|}).toReal ≤
        1 / 8 ∧
      7 / 8 ≤ ((highLevelEstimatorPMF G hs_le r).toOuterMeasure
        {y | |y - (locallySuperiorCount G : ℝ)| ≤ ε * (locallySuperiorCount G : ℝ)}).toReal := by
  classical
  intro r
  have hL_real : (0 : ℝ) < (locallySuperiorCount G : ℝ) := Nat.cast_pos.mpr hL_pos
  have hn_pos : 0 < Fintype.card V := lt_of_lt_of_le hL_pos (locallySuperiorCount_le_card G)
  have hn_real : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hn_pos
  have hs_pos : 1 ≤ s := by
    have hdiv : (0 : ℝ) < (Fintype.card V : ℝ) / (locallySuperiorCount G : ℝ) :=
      div_pos hn_real hL_real
    have hs_r : (0 : ℝ) < (s : ℝ) := lt_of_lt_of_le hdiv hs_ge
    exact Nat.succ_le_of_lt (by exact_mod_cast hs_r)
  have hr_ge : 8 / ε ^ 2 ≤ (r : ℝ) := Nat.le_ceil _
  have hr_pos : 0 < r := by
    have h8 : (0 : ℝ) < 8 / ε ^ 2 := by positivity
    exact_mod_cast lt_of_lt_of_le h8 hr_ge
  have : Nonempty (SubsetsCard V s) := nonempty_subsetsCard hs_le
  have ⟨hμ, hvar⟩ := singleTrialEstimate_mean_and_variance G hs_pos hs_le
  rw [hμ] at hvar
  have hcheb := uniform_iid_chebyshev (singleTrialEstimate G s) hr_pos (mul_pos hε hL_real)
  dsimp only at hcheb
  rw [hμ] at hcheb
  have herr_le :
      ((highLevelEstimatorPMF G hs_le r).toOuterMeasure
        {y | ε * (locallySuperiorCount G : ℝ) < |y - (locallySuperiorCount G : ℝ)|}).toReal ≤
        1 / 8 := by
    unfold highLevelEstimatorPMF
    rw [PMF.toOuterMeasure_map_apply]
    have hsub : avgEstimate G s r ⁻¹'
        {y | ε * (locallySuperiorCount G : ℝ) < |y - (locallySuperiorCount G : ℝ)|} ⊆
        {ω | ε * (locallySuperiorCount G : ℝ) ≤
          |(∑ i : Fin r, singleTrialEstimate G s (ω i)) / (r : ℝ) -
            (locallySuperiorCount G : ℝ)|} := fun ω h ↦ by
      simpa only [Set.mem_preimage, Set.mem_ofPred_eq, avgEstimate] using le_of_lt h
    have hmono := ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      ((uniformOfFintype (Fin r → SubsetsCard V s)).toOuterMeasure.mono hsub)
    refine hmono.trans (hcheb.trans ?_)
    have hden_pos : (0 : ℝ) < (r : ℝ) * (ε * (locallySuperiorCount G : ℝ)) ^ 2 := by positivity
    have hnum_le :
        (∑ S : SubsetsCard V s,
            (singleTrialEstimate G s S - (locallySuperiorCount G : ℝ)) ^ 2) /
          (Fintype.card (SubsetsCard V s) : ℝ) ≤
          ((Fintype.card V : ℝ) / (s : ℝ)) * (locallySuperiorCount G : ℝ) := by
      linarith
    have h1 : ((Fintype.card V : ℝ) / (s : ℝ)) * (locallySuperiorCount G : ℝ) /
        ((r : ℝ) * (ε * (locallySuperiorCount G : ℝ)) ^ 2) ≤ 1 / 8 := by
      have hs_real : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
      have hn_le_sL : (Fintype.card V : ℝ) ≤ (s : ℝ) * (locallySuperiorCount G : ℝ) := by
        rwa [div_le_iff₀ hL_real] at hs_ge
      have h8_le : 8 ≤ (r : ℝ) * ε ^ 2 := by
        rwa [div_le_iff₀ (sq_pos_of_pos hε)] at hr_ge
      rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 8)]
      have hstep1 : ((Fintype.card V : ℝ) / (s : ℝ)) * (locallySuperiorCount G : ℝ) ≤
          (locallySuperiorCount G : ℝ) ^ 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hs_real]
        nlinarith
      nlinarith
    exact (div_le_div_of_nonneg_right hnum_le hden_pos.le).trans h1
  refine ⟨herr_le, ?_⟩
  have hcompl := toOuterMeasure_toReal_add_compl (highLevelEstimatorPMF G hs_le r)
    {y | ε * (locallySuperiorCount G : ℝ) < |y - (locallySuperiorCount G : ℝ)|}
  have hset : {y | ε * (locallySuperiorCount G : ℝ) < |y - (locallySuperiorCount G : ℝ)|}ᶜ =
      {y | |y - (locallySuperiorCount G : ℝ)| ≤ ε * (locallySuperiorCount G : ℝ)} := by
    ext y; simp [not_lt]
  rw [hset] at hcompl
  linarith

end AlgorithmOne

end Papers.arxiv_2011_11706
