module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jalal Arabneydi, Amir G. Aghdam,
   "Near-Optimal Design for Fault-Tolerant Systems with Homogeneous Components under Incomplete
   Information", arXiv:2012.00961, https://arxiv.org/abs/2012.00961. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Fault-Tolerant Homogeneous Component Model and Aggregate Markov Kernel

Microscopic component-level failure/repair dynamics and exact aggregation to the number of faulty
components $m_t \in \{0, 1, \dots, n\}$ for a system of $n$ homogeneous components with independent
per-step failure probability $p \in [0, 1]$ and three control options (do nothing, inspect, repair).

## Main declarations

- `Papers.arxiv_2012_00961.FaultAction`: the three control actions (`doNothing`, `inspect`,
  `repair`), equipped with `Fintype`, `DecidableEq`, `Nonempty`, and `faultActionEquivFin3`.
- `Papers.arxiv_2012_00961.faultyCount`: aggregate faulty-component count $m = \sum_{i=1}^n x^i$
  mapping `(Fin n → Bool)` to `Fin (n + 1)`.
- `Papers.arxiv_2012_00961.bernoulliPMF`, `Papers.arxiv_2012_00961.binomialPMF`: finite `PMF`
  representations of $\mathrm{Bernoulli}(p)$ on `Bool` and $\mathrm{Binom}(n, p)$ on `Fin (n + 1)`.
- `Papers.arxiv_2012_00961.singleComponentStepPMF`,
  `Papers.arxiv_2012_00961.componentStepPMF`: independent Bernoulli failure and repair transition
  kernels on individual and joint components.
- `Papers.arxiv_2012_00961.phiPMF`: discrete convolution
  $\mathrm{Binom}(m, 1) * \mathrm{Binom}(n - m, p)$ on `Fin (n + 1)`.
- `Papers.arxiv_2012_00961.componentStepPMF_map_faultyCount` and case specializations: exact
  aggregate Markov transition law of $m_{t+1}$ given $(m_t, u_t)$.
- `Papers.arxiv_2012_00961.TmPMF`, `Papers.arxiv_2012_00961.TmMat`,
  `Papers.arxiv_2012_00961.tmStepPMF`, `Papers.arxiv_2012_00961.tmMat_pow_apply`: passive fault
  transition kernel $T_m$, its real transition matrix, $z$-step iterated kernel, and matrix-power
  Chapman–Kolmogorov identity.

## Source correspondence

Corresponds to `final.tex` (`arXiv:2012.00961`, Sections II–III):
- Equations `(1)`–`(3)`:
  `FaultAction`, `faultyCount`, `singleComponentStepPMF`, `componentStepPMF`.
- Equation `(6)` and Theorem 1: `phiPMF`,
  `componentStepPMF_map_faultyCount`, `componentStepPMF_map_faultyCount_zero`,
  `componentStepPMF_map_faultyCount_last`, `componentStepPMF_map_faultyCount_interior`,
  `componentStepPMF_map_faultyCount_repair`.
- Equation `(7)`: `TmPMF`, `TmMat`, `tmStepPMF`, `tmMat_pow_apply`.

## Formalization Notes

In `final.tex` (`\label{thm:1}`, line 160), the third bullet prints $\phi(m_t, y + 1)$ instead of
$\phi(m_t, y)$, a 1-based indexing shift on $\mathcal{P}(\{0, 1, \dots, n\})$. Here
`componentStepPMF_map_faultyCount_interior` states the exact 0-indexed convolution evaluation
`phiPMF n p hp m y`.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2012_00961

/-! ### Control Actions and Component States -/

/-- The three control actions available at each time step:
`doNothing` ($u = 1$), `inspect` ($u = 2$), and `repair` ($u = 3$). -/
inductive FaultAction : Type
  | doNothing
  | inspect
  | repair
  deriving DecidableEq, Repr

instance : Inhabited FaultAction := ⟨.doNothing⟩

/-- Equivalence between `FaultAction` and `Fin 3` (`0 ↦ doNothing`, `1 ↦ inspect`, `2 ↦ repair`). -/
def faultActionEquivFin3 : FaultAction ≃ Fin 3 where
  toFun
    | .doNothing => 0
    | .inspect => 1
    | .repair => 2
  invFun
    | ⟨0, _⟩ => .doNothing
    | ⟨1, _⟩ => .inspect
    | ⟨2, _⟩ => .repair
  left_inv u := by cases u <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype FaultAction := Fintype.ofEquiv (Fin 3) faultActionEquivFin3.symm

@[simp] lemma faultActionEquivFin3_doNothing : faultActionEquivFin3 .doNothing = 0 := by
  simp [faultActionEquivFin3]

@[simp] lemma faultActionEquivFin3_inspect : faultActionEquivFin3 .inspect = 1 := by
  simp [faultActionEquivFin3]

@[simp] lemma faultActionEquivFin3_repair : faultActionEquivFin3 .repair = 2 := by
  simp [faultActionEquivFin3]

/-- Total number of faulty components $m = \sum_{i=1}^n x^i \in \{0, 1, \dots, n\}$. -/
def faultyCount {n : ℕ} (x : Fin n → Bool) : Fin (n + 1) :=
  ⟨(Finset.univ.filter fun i ↦ x i).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin n))⟩

lemma faultyCount_def {n : ℕ} (x : Fin n → Bool) :
    (faultyCount x : ℕ) = (Finset.univ.filter fun i ↦ x i).card := by
  rw [faultyCount]

@[simp] lemma faultyCount_zero_dim (x : Fin 0 → Bool) : faultyCount x = 0 := by
  ext; simp [faultyCount]

@[simp] lemma faultyCount_const_false (n : ℕ) : faultyCount (fun _ : Fin n ↦ false) = 0 := by
  ext; simp [faultyCount]

@[simp] lemma faultyCount_const_true (n : ℕ) :
    faultyCount (fun _ : Fin n ↦ true) = Fin.last n := by
  ext; simp [faultyCount]

lemma faultyCount_cons {n : ℕ} (b : Bool) (x : Fin n → Bool) :
    (faultyCount (Fin.cons (α := fun _ ↦ Bool) b x) : ℕ) =
      (if b then 1 else 0) + (faultyCount x : ℕ) := by
  have hsub : (Finset.univ.map ⟨Fin.succ, Fin.succ_injective n⟩).filter
      (fun i : Fin (n + 1) ↦ Fin.cons (α := fun _ ↦ Bool) b x i = true) =
      (Finset.univ.filter fun i ↦ x i = true).map ⟨Fin.succ, Fin.succ_injective n⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨j, rfl⟩, hj⟩
      exact ⟨j, by simpa using hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, rfl⟩, by simpa using hj⟩
  cases b
  · simp only [faultyCount_def, Fin.univ_succ, Finset.filter_cons, Fin.cons_zero,
      Bool.false_eq_true, ↓reduceIte, hsub, Finset.card_map, zero_add]
  · simp only [faultyCount_def, Fin.univ_succ, Finset.filter_cons, Fin.cons_zero,
      ↓reduceIte, Finset.card_cons, hsub, Finset.card_map, Nat.add_comm]

/-! ### Finite Bernoulli and Binomial Mass Functions -/

/-- Bernoulli probability mass function on `Bool` with success (`true`) probability `p ∈ [0, 1]`. -/
def bernoulliPMF (p : ℝ≥0) (hp : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b ↦ bif b then (p : ℝ≥0∞) else (1 - p : ℝ≥0)) (by
    rw [Fintype.sum_bool]
    simp only [Bool.cond_true, Bool.cond_false]
    norm_cast
    exact add_tsub_cancel_of_le hp)

@[simp] lemma bernoulliPMF_apply (p : ℝ≥0) (hp : p ≤ 1) (b : Bool) :
    bernoulliPMF p hp b = bif b then (p : ℝ≥0∞) else (1 - p : ℝ≥0) := by
  rw [bernoulliPMF, PMF.ofFintype_apply]

lemma bernoulliPMF_true (p : ℝ≥0) (hp : p ≤ 1) :
    bernoulliPMF p hp true = p := by
  simp [bernoulliPMF_apply]

lemma bernoulliPMF_false (p : ℝ≥0) (hp : p ≤ 1) :
    bernoulliPMF p hp false = (1 - p : ℝ≥0) := by
  simp [bernoulliPMF_apply]

private lemma binomial_weights_sum_one (p : ℝ≥0) (hp : p ≤ 1) (n : ℕ) :
    (∑ i : Fin (n + 1),
      ((n.choose i.val : ℝ≥0∞) * (p : ℝ≥0∞) ^ i.val *
        ((1 - p : ℝ≥0) : ℝ≥0∞) ^ (n - i.val))) = 1 := by
  have h1 : (∑ i ∈ Finset.range (n + 1),
      (p ^ i * (1 - p) ^ (n - i) * (n.choose i : ℝ≥0))) = (p + (1 - p)) ^ n :=
    (Commute.add_pow (Commute.all p (1 - p)) n).symm
  rw [add_tsub_cancel_of_le hp, one_pow] at h1
  have h2 : (∑ i : Fin (n + 1),
      ((n.choose i.val : ℝ≥0) * p ^ i.val * (1 - p) ^ (n - i.val))) = 1 := by
    rw [← Fin.sum_univ_eq_sum_range] at h1
    convert h1 using 2 with i
    ring
  exact_mod_cast h2

/-- Binomial probability mass function $\mathrm{Binom}(n, p)$ on `Fin (n + 1)`. -/
def binomialPMF (p : ℝ≥0) (hp : p ≤ 1) (n : ℕ) : PMF (Fin (n + 1)) :=
  PMF.ofFintype
    (fun i ↦ (n.choose i.val : ℝ≥0∞) * (p : ℝ≥0∞) ^ i.val *
      ((1 - p : ℝ≥0) : ℝ≥0∞) ^ (n - i.val))
    (binomial_weights_sum_one p hp n)

lemma binomialPMF_apply (p : ℝ≥0) (hp : p ≤ 1) (n : ℕ) (i : Fin (n + 1)) :
    binomialPMF p hp n i =
      (n.choose i.val : ℝ≥0∞) * (p : ℝ≥0∞) ^ i.val *
        ((1 - p : ℝ≥0) : ℝ≥0∞) ^ (n - i.val) := by
  rw [binomialPMF, PMF.ofFintype_apply]

@[simp] lemma binomialPMF_apply_zero (p : ℝ≥0) (hp : p ≤ 1) (n : ℕ) :
    binomialPMF p hp n 0 = ((1 - p : ℝ≥0) : ℝ≥0∞) ^ n := by
  simp [binomialPMF_apply]

@[simp] lemma binomialPMF_apply_last (p : ℝ≥0) (hp : p ≤ 1) (n : ℕ) :
    binomialPMF p hp n (Fin.last n) = (p : ℝ≥0∞) ^ n := by
  simp [binomialPMF_apply]

private lemma binomialPMF_one_eq_pure (k : ℕ) :
    binomialPMF (1 : ℝ≥0) le_rfl k = PMF.pure (Fin.last k) := by
  ext a
  by_cases ha : a = Fin.last k
  · subst ha; simp
  · have hlt : a.val < k := lt_of_le_of_ne (Nat.le_of_lt_succ a.isLt) (Fin.val_ne_of_ne ha)
    have hpos : 0 < k - a.val := Nat.sub_pos_of_lt hlt
    simp [binomialPMF_apply, PMF.pure_apply, ha, zero_pow (Nat.ne_of_gt hpos)]

/-! ### Component Transition Kernels -/

/-- One-step transition distribution of a single component with failure probability `p ∈ [0, 1]`:
under `doNothing` or `inspect`, operating (`false`) components fail with probability `p` while
faulty (`true`) components stay faulty; under `repair`, any component resets to operating. -/
def singleComponentStepPMF (p : ℝ≥0) (hp : p ≤ 1) (b : Bool) (u : FaultAction) : PMF Bool :=
  match u with
  | .doNothing | .inspect => bif b then PMF.pure true else bernoulliPMF p hp
  | .repair => PMF.pure false

lemma singleComponentStepPMF_def (p : ℝ≥0) (hp : p ≤ 1) (b : Bool) (u : FaultAction) :
    singleComponentStepPMF p hp b u =
      match u with
      | .doNothing | .inspect => bif b then PMF.pure true else bernoulliPMF p hp
      | .repair => PMF.pure false := by
  cases u <;> rfl

@[simp] lemma singleComponentStepPMF_true_doNothing (p : ℝ≥0) (hp : p ≤ 1) :
    singleComponentStepPMF p hp true .doNothing = PMF.pure true := by
  simp [singleComponentStepPMF]

@[simp] lemma singleComponentStepPMF_true_inspect (p : ℝ≥0) (hp : p ≤ 1) :
    singleComponentStepPMF p hp true .inspect = PMF.pure true := by
  simp [singleComponentStepPMF]

@[simp] lemma singleComponentStepPMF_false_doNothing (p : ℝ≥0) (hp : p ≤ 1) :
    singleComponentStepPMF p hp false .doNothing = bernoulliPMF p hp := by
  simp [singleComponentStepPMF]

@[simp] lemma singleComponentStepPMF_false_inspect (p : ℝ≥0) (hp : p ≤ 1) :
    singleComponentStepPMF p hp false .inspect = bernoulliPMF p hp := by
  simp [singleComponentStepPMF]

@[simp] lemma singleComponentStepPMF_repair (p : ℝ≥0) (hp : p ≤ 1) (b : Bool) :
    singleComponentStepPMF p hp b .repair = PMF.pure false := by
  simp [singleComponentStepPMF]

lemma singleComponentStepPMF_inspect_eq_doNothing (p : ℝ≥0) (hp : p ≤ 1) (b : Bool) :
    singleComponentStepPMF p hp b .inspect = singleComponentStepPMF p hp b .doNothing := by
  cases b <;> simp

/-- Joint one-step transition distribution of `n` independent homogeneous components. -/
def componentStepPMF (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) (x : Fin n → Bool) (u : FaultAction) :
    PMF (Fin n → Bool) :=
  PMF.pi fun i ↦ singleComponentStepPMF p hp (x i) u

lemma componentStepPMF_def (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) (x : Fin n → Bool) (u : FaultAction) :
    componentStepPMF n p hp x u = PMF.pi fun i ↦ singleComponentStepPMF p hp (x i) u := by
  rw [componentStepPMF]

lemma componentStepPMF_apply (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) (x y : Fin n → Bool)
    (u : FaultAction) :
    componentStepPMF n p hp x u y = ∏ i : Fin n, singleComponentStepPMF p hp (x i) u (y i) := by
  simp [componentStepPMF, PMF.pi_apply]

lemma componentStepPMF_inspect_eq_doNothing (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) (x : Fin n → Bool) :
    componentStepPMF n p hp x .inspect = componentStepPMF n p hp x .doNothing := by
  simp [componentStepPMF, singleComponentStepPMF_inspect_eq_doNothing]

/-! ### Discrete Convolution $\phi$ and Theorem 1 -/

/-- Discrete convolution $\phi(m, \cdot) = \mathrm{Binom}(m, 1) * \mathrm{Binom}(n - m, p)$ on
`Fin (n + 1)` representing the sum of $m$ deterministic failures and $n - m$ independent
$\mathrm{Bernoulli}(p)$ failures. -/
def phiPMF (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) (m : Fin (n + 1)) : PMF (Fin (n + 1)) :=
  (binomialPMF (1 : ℝ≥0) le_rfl m.val).bind fun a ↦
    (binomialPMF p hp (n - m.val)).map fun b ↦
      ⟨a.val + b.val, by omega⟩

lemma phiPMF_def (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) (m : Fin (n + 1)) :
    phiPMF n p hp m =
      (binomialPMF (1 : ℝ≥0) le_rfl m.val).bind fun a ↦
        (binomialPMF p hp (n - m.val)).map fun b ↦
          ⟨a.val + b.val, by omega⟩ := by
  rw [phiPMF]

lemma phiPMF_eq_map_binomial (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) (m : Fin (n + 1)) :
    phiPMF n p hp m =
      (binomialPMF p hp (n - m.val)).map fun b ↦ ⟨m.val + b.val, by omega⟩ := by
  simp [phiPMF, binomialPMF_one_eq_pure]

lemma phiPMF_apply (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) (m y : Fin (n + 1)) :
    phiPMF n p hp m y =
      if h : m.val ≤ y.val then
        binomialPMF p hp (n - m.val) ⟨y.val - m.val, by omega⟩
      else 0 := by
  rw [phiPMF_eq_map_binomial, PMF.map_apply, tsum_fintype]
  split_ifs with h
  · refine (Finset.sum_eq_single ⟨y.val - m.val, by omega⟩ ?_ ?_).trans ?_
    · intro b _ hb
      have hne : y ≠ ⟨m.val + b.val, by omega⟩ := by
        intro heq
        apply hb
        apply Fin.ext
        have hyb : y.val = m.val + b.val := congrArg Fin.val heq
        change b.val = y.val - m.val
        omega
      split_ifs with h'
      · exact absurd h' hne
      · rfl
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · have heq : y = ⟨m.val + (y.val - m.val), by omega⟩ := by
        apply Fin.ext; change y.val = m.val + (y.val - m.val); omega
      split_ifs with h'
      · rfl
      · exact absurd heq h'
  · refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hne : y ≠ ⟨m.val + b.val, by omega⟩ := by
      intro heq
      have hyb : y.val = m.val + b.val := congrArg Fin.val heq
      omega
    split_ifs with h'
    · exact absurd h' hne
    · rfl

@[simp] lemma phiPMF_zero (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) :
    phiPMF n p hp 0 = binomialPMF p hp n := by
  ext y
  rw [phiPMF_apply]
  simp only [Fin.val_zero, zero_le, ↓reduceDIte, tsub_zero]
  rfl

@[simp] lemma phiPMF_last (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) :
    phiPMF n p hp (Fin.last n) = PMF.pure (Fin.last n) := by
  ext y
  rw [phiPMF_apply, PMF.pure_apply]
  split_ifs with h1 h2 h2
  · have hsub : (⟨y.val - (Fin.last n).val, by omega⟩ : Fin (n - (Fin.last n).val + 1)) = 0 := by
      ext; simp; omega
    rw [hsub, binomialPMF_apply_zero]; simp
  · exfalso; apply h2; ext; simp at h1 ⊢; omega
  · exfalso; apply h1; subst h2; exact le_rfl
  · rfl

lemma phiPMF_last_eq_binomial_one (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) :
    phiPMF n p hp (Fin.last n) = binomialPMF (1 : ℝ≥0) le_rfl n := by
  rw [phiPMF_last, binomialPMF_one_eq_pure]

private lemma bernoulli_add_binomial (p : ℝ≥0) (hp : p ≤ 1) (k : ℕ) :
    (bernoulliPMF p hp).bind (fun b ↦
      (binomialPMF p hp k).map fun j ↦
        (⟨(if b then 1 else 0) + j.val, by cases b <;> dsimp <;> omega⟩ : Fin (k + 2))) =
      binomialPMF p hp (k + 1) := by
  ext y
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp only [bernoulliPMF_true, bernoulliPMF_false, Bool.false_eq_true, ↓reduceIte, zero_add]
  have htrue :
      ((binomialPMF p hp k).map fun a : Fin (k + 1) ↦
        (⟨1 + a.val, by omega⟩ : Fin (k + 2))) y =
      if h : 1 ≤ y.val then binomialPMF p hp k ⟨y.val - 1, by omega⟩ else 0 := by
    rw [PMF.map_apply, tsum_fintype]
    split_ifs with h
    · refine (Finset.sum_eq_single ⟨y.val - 1, by omega⟩ ?_ ?_).trans ?_
      · intro a _ ha
        have hne : y ≠ ⟨1 + a.val, by omega⟩ := by
          intro heq; apply ha; apply Fin.ext
          have hya : y.val = 1 + a.val := congrArg Fin.val heq
          change a.val = y.val - 1
          omega
        split_ifs with h'
        · exact absurd h' hne
        · rfl
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · have heq : y = ⟨1 + (y.val - 1), by omega⟩ := by
          apply Fin.ext; change y.val = 1 + (y.val - 1); omega
        split_ifs with h'
        · rfl
        · exact absurd heq h'
    · refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hne : y ≠ ⟨1 + a.val, by omega⟩ := by
        intro heq
        have hya : y.val = 1 + a.val := congrArg Fin.val heq
        omega
      split_ifs with h'
      · exact absurd h' hne
      · rfl
  have hfalse :
      ((binomialPMF p hp k).map fun a : Fin (k + 1) ↦
        (⟨a.val, by omega⟩ : Fin (k + 2))) y =
      if h : y.val ≤ k then binomialPMF p hp k ⟨y.val, Nat.lt_succ_of_le h⟩ else 0 := by
    rw [PMF.map_apply, tsum_fintype]
    split_ifs with h
    · refine (Finset.sum_eq_single ⟨y.val, Nat.lt_succ_of_le h⟩ ?_ ?_).trans ?_
      · intro a _ ha
        have hne : y ≠ ⟨a.val, by omega⟩ := by
          intro heq; apply ha; apply Fin.ext
          have hya : y.val = a.val := congrArg Fin.val heq
          change a.val = y.val
          omega
        split_ifs with h'
        · exact absurd h' hne
        · rfl
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · have heq : y = ⟨y.val, by omega⟩ := by ext; rfl
        split_ifs with h'
        · rfl
        · exact absurd heq h'
    · refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hne : y ≠ ⟨a.val, by omega⟩ := by
        intro heq
        have hya : y.val = a.val := congrArg Fin.val heq
        omega
      split_ifs with h'
      · exact absurd h' hne
      · rfl
  rw [htrue, hfalse, binomialPMF_apply]
  by_cases hy0 : y.val = 0
  · have hy_eq : y = 0 := Fin.ext hy0
    subst hy_eq
    simp [binomialPMF_apply, pow_succ']
  · by_cases hy_top : y.val = k + 1
    · have hy_eq : y = Fin.last (k + 1) := Fin.ext hy_top
      subst hy_eq
      simp [binomialPMF_apply, pow_succ']
    · have hy1 : 1 ≤ y.val := Nat.one_le_iff_ne_zero.mpr hy0
      have hyk : y.val ≤ k := by omega
      simp only [hy1, ↓reduceDIte, hyk, binomialPMF_apply]
      obtain ⟨j, hj⟩ : ∃ j, y.val = j + 1 := ⟨y.val - 1, by omega⟩
      have hexp : k - j = (k - (j + 1)) + 1 := by omega
      have hexp' : k + 1 - (j + 1) = (k - (j + 1)) + 1 := by omega
      rw [hj, Nat.add_sub_cancel, Nat.choose_succ_succ, Nat.cast_add]
      conv_lhs => rw [hexp, pow_succ]
      conv_rhs => rw [hexp', pow_succ]
      ring

private lemma componentStepPMF_pi_cons (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1)
    (b₀ : Bool) (x' : Fin n → Bool) (u : FaultAction) :
    componentStepPMF (n + 1) p hp (Fin.cons (α := fun _ ↦ Bool) b₀ x') u =
      (singleComponentStepPMF p hp b₀ u).bind fun y₀ ↦
        (componentStepPMF n p hp x' u).map fun y' ↦ Fin.cons (α := fun _ ↦ Bool) y₀ y' := by
  ext y
  rw [componentStepPMF_apply, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp only [PMF.map_apply, tsum_fintype, componentStepPMF_apply]
  have hterm (b : Bool) :
      (∑ a : Fin n → Bool,
        if y = Fin.cons (α := fun _ ↦ Bool) b a then
          ∏ i : Fin n, singleComponentStepPMF p hp (x' i) u (a i)
        else 0) =
      if y 0 = b then
        ∏ i : Fin n, singleComponentStepPMF p hp (x' i) u (y i.succ)
      else 0 := by
    split_ifs with hyb
    · refine (Finset.sum_eq_single (fun i : Fin n ↦ y i.succ) ?_ ?_).trans ?_
      · intro a _ ha
        have hne : y ≠ Fin.cons (α := fun _ ↦ Bool) b a := by
          intro heq
          apply ha
          funext i
          have := congrFun heq i.succ
          simpa using this.symm
        split_ifs with h'
        · exact absurd h' hne
        · rfl
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · have heq : y = Fin.cons (α := fun _ ↦ Bool) b (fun i : Fin n ↦ y i.succ) := by
          funext i
          refine Fin.cases ?_ ?_ i
          · simpa using hyb
          · intro j; simp
        split_ifs
        · rfl
    · refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hne : y ≠ Fin.cons (α := fun _ ↦ Bool) b a := by
        intro heq
        apply hyb
        have := congrFun heq 0
        simpa using this
      split_ifs with h'
      · exact absurd h' hne
      · rfl
  rw [hterm true, hterm false, Fin.prod_univ_succ]
  cases hy0 : y 0 <;> simp

private lemma componentStepPMF_map_faultyCount_doNothing (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1)
    (x : Fin n → Bool) :
    (componentStepPMF n p hp x .doNothing).map faultyCount =
      phiPMF n p hp (faultyCount x) := by
  induction n with
  | zero =>
    ext y; fin_cases y
    simp [componentStepPMF, PMF.pi_apply, phiPMF_zero, binomialPMF_apply]
  | succ n ih =>
    have hx : x = Fin.cons (α := fun _ ↦ Bool) (x 0) (fun i : Fin n ↦ x i.succ) := by
      funext i
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro j; rfl
    rw [hx, componentStepPMF_pi_cons, PMF.map_bind]
    have hmap_step (b : Bool) :
        (componentStepPMF n p hp (fun i ↦ x i.succ) .doNothing).map
          (faultyCount ∘ Fin.cons (α := fun _ ↦ Bool) b) =
        ((componentStepPMF n p hp (fun i ↦ x i.succ) .doNothing).map faultyCount).map
          fun m ↦
            (⟨(if b then 1 else 0) + m.val, by cases b <;> dsimp <;> omega⟩ : Fin (n + 2)) := by
      rw [PMF.map_comp]
      congr 1
      funext y
      ext
      simp [faultyCount_cons]
    cases hx0 : x 0
    · simp only [singleComponentStepPMF_false_doNothing, PMF.map_comp, hmap_step, ih,
        phiPMF_eq_map_binomial]
      have hm_val :
          (faultyCount (Fin.cons (α := fun _ ↦ Bool) false fun i : Fin n ↦ x i.succ)).val =
          (faultyCount fun i : Fin n ↦ x i.succ).val := by
        simp [faultyCount_cons]
      have hsub :
          n + 1 - (faultyCount fun i : Fin n ↦ x i.succ).val =
          (n - (faultyCount fun i : Fin n ↦ x i.succ).val) + 1 := by omega
      have hfactor :
          ((bernoulliPMF p hp).bind fun b ↦
            PMF.map
              ((fun m ↦ (⟨(if b then 1 else 0) + m.val, by cases b <;> dsimp <;> omega⟩ :
                Fin (n + 2))) ∘
                fun j : Fin (n - (faultyCount fun i : Fin n ↦ x i.succ).val + 1) ↦
                  (⟨(faultyCount fun i : Fin n ↦ x i.succ).val + j.val, by omega⟩ : Fin (n + 1)))
              (binomialPMF p hp (n - (faultyCount fun i : Fin n ↦ x i.succ).val))) =
          ((bernoulliPMF p hp).bind fun b ↦
            (binomialPMF p hp (n - (faultyCount fun i : Fin n ↦ x i.succ).val)).map fun j ↦
              (⟨(if b then 1 else 0) + j.val, by cases b <;> dsimp <;> omega⟩ :
                Fin ((n - (faultyCount fun i : Fin n ↦ x i.succ).val) + 2))).map
            fun r ↦
              (⟨(faultyCount fun i : Fin n ↦ x i.succ).val + r.val, by omega⟩ : Fin (n + 2)) := by
        simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_apply]
        congr 1
        funext b
        congr 1
        funext j
        rcases j with ⟨jv, hj_lt⟩
        ext
        dsimp only [Function.comp_apply]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        · simp only [↓reduceIte]
          congr 3
          exact Nat.add_left_comm 1 _ jv
      rw [hfactor, bernoulli_add_binomial]
      ext y
      simp only [PMF.map_apply, tsum_fintype, binomialPMF_apply, hm_val, hsub]
      refine Finset.sum_nbij (fun j ↦ ⟨j.val, by omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun j₁ _ j₂ _ h ↦ by simp only [Fin.mk.injEq] at h; exact Fin.ext h)
        (fun j _ ↦ ⟨⟨j.val, by omega⟩, Finset.mem_univ _, by ext; rfl⟩)
        (fun j _ ↦ ?_)
      dsimp
    · simp only [singleComponentStepPMF_true_doNothing, PMF.pure_bind, PMF.map_comp, hmap_step, ih,
        phiPMF_eq_map_binomial]
      have hm_val :
          (faultyCount (Fin.cons (α := fun _ ↦ Bool) true fun i : Fin n ↦ x i.succ)).val =
          1 + (faultyCount fun i : Fin n ↦ x i.succ).val := by
        simp [faultyCount_cons]
      have hsub :
          n + 1 - (1 + (faultyCount fun i : Fin n ↦ x i.succ).val) =
          n - (faultyCount fun i : Fin n ↦ x i.succ).val := by omega
      ext y
      simp only [PMF.map_apply, tsum_fintype, binomialPMF_apply, hm_val, hsub, Function.comp_apply]
      refine Finset.sum_nbij (fun j ↦ ⟨j.val, by omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun j₁ _ j₂ _ h ↦ by simp only [Fin.mk.injEq] at h; exact Fin.ext h)
        (fun j _ ↦ ⟨⟨j.val, by omega⟩, Finset.mem_univ _, by ext; rfl⟩)
        (fun j _ ↦ ?_)
      dsimp
      have heq :
          (y = ⟨1 + ((faultyCount fun i : Fin n ↦ x i.succ).val + j.val), by omega⟩) ↔
          (y = ⟨1 + (faultyCount fun i : Fin n ↦ x i.succ).val + j.val, by omega⟩) := by
        constructor <;> intro h <;> exact h.trans (by ext; dsimp; omega)
      simp only [heq]

/-- **Theorem 1**: For any microscopic component state `x : Fin n → Bool` with
aggregate faulty count `m = faultyCount x`, the pushforward of `componentStepPMF` under
`faultyCount` depends only on `(m, u)`, equals `phiPMF n p hp m` under `doNothing` or `inspect`,
and equals `PMF.pure 0` under `repair`. -/
theorem componentStepPMF_map_faultyCount (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1)
    (x : Fin n → Bool) (u : FaultAction) :
    (componentStepPMF n p hp x u).map faultyCount =
      match u with
      | .doNothing | .inspect => phiPMF n p hp (faultyCount x)
      | .repair => PMF.pure 0 := by
  cases u with
  | doNothing => exact componentStepPMF_map_faultyCount_doNothing n p hp x
  | inspect =>
    rw [componentStepPMF_inspect_eq_doNothing]
    exact componentStepPMF_map_faultyCount_doNothing n p hp x
  | repair =>
    ext y
    simp only [PMF.map_apply, componentStepPMF_apply, tsum_fintype]
    have hterm :
        (∑ a : Fin n → Bool,
          if y = faultyCount a then
            ∏ i : Fin n, singleComponentStepPMF p hp (x i) .repair (a i)
          else 0) =
        if y = faultyCount (fun _ : Fin n ↦ false) then 1 else 0 := by
      split_ifs with hy
      · refine (Finset.sum_eq_single (fun _ : Fin n ↦ false) ?_ ?_).trans ?_
        · intro a _ ha
          split_ifs with h'
          · exfalso
            apply ha
            funext i
            by_cases hai : a i = true
            · exfalso
              have hpos : 0 < (Finset.univ.filter fun j : Fin n ↦ a j = true).card :=
                Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hai⟩⟩
              have hval := congrArg Fin.val (hy.symm.trans h')
              simp only [faultyCount_const_false, Fin.val_zero, faultyCount_def] at hval
              omega
            · exact Bool.eq_false_iff.mpr hai
          · rfl
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · split_ifs
          · simp
      · refine Finset.sum_eq_zero fun a _ ↦ ?_
        split_ifs with h'
        · by_cases ha : a = fun _ : Fin n ↦ false
          · subst ha; exact absurd h' hy
          · obtain ⟨i, hi⟩ : ∃ i : Fin n, a i ≠ false := by
              by_contra hall
              push Not at hall
              exact ha (funext hall)
            have hi_true : a i = true := Bool.eq_true_of_not_eq_false hi
            refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
            simp [hi_true]
        · rfl
    rw [hterm, faultyCount_const_false, PMF.pure_apply]
    split_ifs <;> rfl

/-- **Theorem 1, bullet 1**: When `m_t = 0` and `u_t ∈ {doNothing, inspect}`, the next faulty
component count follows `binomialPMF p hp n`. -/
theorem componentStepPMF_map_faultyCount_zero (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1)
    {x : Fin n → Bool} (hx : faultyCount x = 0) {u : FaultAction} (hu : u ≠ .repair)
    (y : Fin (n + 1)) :
    (componentStepPMF n p hp x u).map faultyCount y = binomialPMF p hp n y := by
  rw [componentStepPMF_map_faultyCount]
  cases u with
  | doNothing | inspect => rw [hx, phiPMF_zero]
  | repair => exact absurd rfl hu

/-- **Theorem 1, bullet 2**: When `m_t = n` and `u_t ∈ {doNothing, inspect}`, the next faulty
component count follows `binomialPMF 1 le_rfl n`, i.e., `1` at `y = n` and `0` otherwise. -/
theorem componentStepPMF_map_faultyCount_last (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1)
    {x : Fin n → Bool} (hx : faultyCount x = Fin.last n) {u : FaultAction} (hu : u ≠ .repair)
    (y : Fin (n + 1)) :
    (componentStepPMF n p hp x u).map faultyCount y =
      if y = Fin.last n then 1 else 0 := by
  rw [componentStepPMF_map_faultyCount]
  cases u with
  | doNothing | inspect => simp [hx, phiPMF_last, PMF.pure_apply]
  | repair => exact absurd rfl hu

/-- **Theorem 1, bullet 3**: For any aggregate faulty count `m : Fin (n + 1)` (in particular for
`0 < m < n`) and `u_t ∈ {doNothing, inspect}`, the next faulty component count is given by
`phiPMF n p hp m y`. -/
theorem componentStepPMF_map_faultyCount_interior (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1)
    {x : Fin n → Bool} {m : Fin (n + 1)} (hx : faultyCount x = m)
    {u : FaultAction} (hu : u ≠ .repair) (y : Fin (n + 1)) :
    (componentStepPMF n p hp x u).map faultyCount y = phiPMF n p hp m y := by
  rw [componentStepPMF_map_faultyCount]
  cases u with
  | doNothing | inspect => rw [hx]
  | repair => exact absurd rfl hu

/-- **Theorem 1, bullet 4**: When `u_t = repair`, the next faulty component count is `0` with
probability `1`. -/
theorem componentStepPMF_map_faultyCount_repair (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1)
    (x : Fin n → Bool) (y : Fin (n + 1)) :
    (componentStepPMF n p hp x .repair).map faultyCount y = if y = 0 then 1 else 0 := by
  simp [componentStepPMF_map_faultyCount, PMF.pure_apply]

/-! ### Passive Transition Matrix $T_m$ and Chapman–Kolmogorov Powers -/

/-- Passive transition kernel $T_m(\cdot \mid m)$ of the faulty-component count under
non-repair actions (`doNothing` or `inspect`). -/
def TmPMF (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) (m : Fin (n + 1)) : PMF (Fin (n + 1)) :=
  phiPMF n p hp m

lemma TmPMF_def (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) (m : Fin (n + 1)) :
    TmPMF n p hp m = phiPMF n p hp m := by
  rw [TmPMF]

/-- Real transition probability matrix $T_m(m', m) = \mathbb{P}(m_{t+1} = m' \mid m_t = m)$
indexed with next count $m'$ as row and current count $m$ as column. -/
def TmMat (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun m' m ↦ (TmPMF n p hp m m').toReal

lemma TmMat_apply (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) (m' m : Fin (n + 1)) :
    TmMat n p hp m' m = (TmPMF n p hp m m').toReal := by
  rw [TmMat, Matrix.of_apply]

/-- The `z`-step transition distribution of the passive fault Markov chain starting from `m`. -/
def tmStepPMF (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) : ℕ → Fin (n + 1) → PMF (Fin (n + 1))
  | 0, m => PMF.pure m
  | z + 1, m => (tmStepPMF n p hp z m).bind (TmPMF n p hp)

@[simp] lemma tmStepPMF_zero (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) (m : Fin (n + 1)) :
    tmStepPMF n p hp 0 m = PMF.pure m := by
  rw [tmStepPMF]

lemma tmStepPMF_succ (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) (z : ℕ) (m : Fin (n + 1)) :
    tmStepPMF n p hp (z + 1) m = (tmStepPMF n p hp z m).bind (TmPMF n p hp) := by
  rw [tmStepPMF]

@[simp] lemma tmStepPMF_one (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) (m : Fin (n + 1)) :
    tmStepPMF n p hp 1 m = TmPMF n p hp m := by
  rw [tmStepPMF_succ, tmStepPMF_zero, PMF.pure_bind]

lemma tmStepPMF_add (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) (z₁ z₂ : ℕ) (m : Fin (n + 1)) :
    tmStepPMF n p hp (z₁ + z₂) m = (tmStepPMF n p hp z₁ m).bind (tmStepPMF n p hp z₂) := by
  induction z₂ with
  | zero =>
    have h0 : tmStepPMF n p hp 0 = PMF.pure := funext (tmStepPMF_zero n p hp)
    rw [h0, PMF.bind_pure]
    rfl
  | succ z₂ ih =>
    rw [← Nat.add_assoc, tmStepPMF_succ, ih, PMF.bind_bind]
    rfl

/-- **Chapman–Kolmogorov matrix power identity**: the `(m', m)` entry of $T_m^z$ equals the
`z`-step transition probability $\mathbb{P}(m_{t+z} = m' \mid m_t = m)$. -/
theorem tmMat_pow_apply (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) (z : ℕ) (m' m : Fin (n + 1)) :
    (TmMat n p hp ^ z) m' m = (tmStepPMF n p hp z m m').toReal := by
  induction z generalizing m' m with
  | zero =>
    rw [pow_zero, Matrix.one_apply, tmStepPMF_zero, PMF.pure_apply]
    split_ifs <;> simp
  | succ z ih =>
    rw [pow_succ', Matrix.mul_apply, tmStepPMF_succ, PMF.bind_apply, tsum_fintype]
    rw [ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ENNReal.toReal_mul, TmMat_apply, ih, mul_comm]
    · intro k _
      exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)

end Papers.arxiv_2012_00961
