module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salwa Faour, Fabian Kuhn, "Approximate
   Bipartite Vertex Cover in the CONGEST Model", arXiv:2011.10014,
   https://arxiv.org/abs/2011.10014. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_10014.ClusteringGivenCore
public import Papers.arxiv_2011_10014.DiameterApprox
public import Papers.arxiv_2011_10014.Model

import Cslib.Probability.PMF
import CslibFrontier.Probability.Product
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Truncated Geometric Shifts & Component Min-ID Clustering

Provides the foundational components for **Lemma 4.2 (`clustering:rand`)**:
1. The discrete truncated geometric distribution `geomTrunc M hM r : ProbComp (Fin (r + 1))` with
   exact PMF, tail probability, discrete memorylessness window bound (`geomTrunc_window_le`), and
   exponential tail bound (`geomTrunc_tail_le_half_pow`).
2. The deterministic `(r + 2)`-round MPX flood + 1-round shrink + 1-round parent-notify protocol
   `mpxDetProtocol` with exact `RoutableClustering G 1 r` witness `mpxRoutableClustering` and
   boundary characterization (`mpxDet_spec`).
3. The deterministic `(n + 1)`-round connected-component min-ID BFS clustering protocol
   `compMinIdClusterProtocol` (handling the small-`λ ≤ 1 / (n + 2)` regime with `0` unclustered
   edges and `O(1 / λ)` rounds, eliminating any `log(1 / λ)` factor).

## Main definitions

* `Papers.arxiv_2011_10014.geomTrunc`: truncated discrete geometric shift distribution.
* `Papers.arxiv_2011_10014.mpxWinner`, `mpxRoutableClustering`, `mpxDetProtocol`: deterministic
  MPX shifted-distance clustering protocol and its `(1, r)`-routable clustering witness.
* `Papers.arxiv_2011_10014.compMinIdClusterProtocol`: connected-component min-ID BFS clustering.

## Main results

* `Papers.arxiv_2011_10014.dist_le_one_of_adj`, `dist_triangle_le`: graph-distance helpers.
* `Papers.arxiv_2011_10014.geomTrunc_window_le`: discrete memorylessness window bound.
* `Papers.arxiv_2011_10014.mpxDet_spec`: deterministic correctness, `3`-hop separation,
  `(1, r)`-routability, and exact boundary criterion of `mpxDetProtocol`.
* `Papers.arxiv_2011_10014.compMinIdCluster_spec`: exact `1`-dense, `3`-hop separated,
  `(1, n)`-routable clustering in `n + 1` deterministic rounds.
-/

public section

namespace Papers.arxiv_2011_10014

open Cslib Cslib.Distributed.LocalGraph SimpleGraph
open scoped ENNReal

/-! ### Discrete Truncated Geometric Distribution `geomTrunc` -/

/-- Discrete geometric distribution with success probability `1 / M` (`M ≥ 2`), truncated at `r`
so all draws lie in `Fin (r + 1)`. -/
def geomTrunc (M : ℕ) (hM : 2 ≤ M) : (r : ℕ) → ProbComp (Fin (r + 1))
  | 0 => pure 0
  | r + 1 => do
      let x ← ProbComp.unifFin (M - 1)
      if x.val = 0 then pure 0
      else Fin.succ <$> geomTrunc M hM r

private theorem unifFin_apply_val (m : ℕ) (x : Fin (m + 1)) :
    (ProbComp.eval (ProbComp.unifFin m)) x = ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [ProbComp.eval_unifFin, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin]

/-- Triangle inequality for `SimpleGraph.dist` between reachable vertices. -/
theorem dist_triangle_le {V : Type*} {G : SimpleGraph V} {u v w : V}
    (h1 : G.Reachable u v) (h2 : G.Reachable v w) : G.dist u w ≤ G.dist u v + G.dist v w := by
  obtain ⟨p, hp⟩ := h1.exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := h2.exists_walk_length_eq_dist
  simpa only [SimpleGraph.Walk.length_append, hp, hq] using SimpleGraph.dist_le (p.append q)

/-- Adjacent vertices have distance at most `1`. -/
theorem dist_le_one_of_adj {V : Type*} {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    G.dist u v ≤ 1 := by
  simpa using SimpleGraph.dist_le (SimpleGraph.Walk.cons h .nil)

/-- Exact PMF of `geomTrunc M hM r` on indices strictly below `r`. -/
theorem geomTrunc_apply_lt {M : ℕ} (hM : 2 ≤ M) :
    ∀ {r : ℕ} {k : Fin (r + 1)}, k.val < r →
      (ProbComp.eval (geomTrunc M hM r)) k =
        (((M - 1 : ℕ) : ℝ≥0∞) / (M : ℝ≥0∞)) ^ k.val * (M : ℝ≥0∞)⁻¹
  | 0, k, hk => by omega
  | r + 1, k, hk => by
    have hM_eq : M - 1 + 1 = M := by omega
    have hM_ne0 : (M : ℝ≥0∞) ≠ 0 := by positivity
    have hM_ne_top : (M : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top M
    dsimp only [geomTrunc]
    rw [ProbComp.eval_bind, PMF.bind_apply, tsum_fintype]
    -- Split sum over `x : Fin (M - 1 + 1)` into `x = 0` and `x ≠ 0`.
    cases k using Fin.cases with
    | zero =>
      have hterm : ∀ x : Fin (M - 1 + 1),
          (ProbComp.eval (ProbComp.unifFin (M - 1))) x *
            (ProbComp.eval (if x.val = 0 then pure (0 : Fin (r + 2))
              else Fin.succ <$> geomTrunc M hM r)) 0 =
          if x.val = 0 then (M : ℝ≥0∞)⁻¹ else 0 := by
        intro x
        by_cases hx0 : x.val = 0
        · rw [ite_eq_left hx0, ite_eq_left hx0, ProbComp.eval_pure, PMF.pure_apply_self, mul_one,
            unifFin_apply_val, hM_eq]
        · rw [ite_eq_right hx0, ite_eq_right hx0, ProbComp.eval_map, PMF.map_apply, tsum_fintype]
          refine (congrArg ((ProbComp.eval (ProbComp.unifFin (M - 1))) x * ·) ?_).trans
            (mul_zero _)
          exact Finset.sum_eq_zero fun b _ ↦ ite_eq_right (Fin.succ_ne_zero b).symm
      have hsum : (∑ x : Fin (M - 1 + 1),
          (ProbComp.eval (ProbComp.unifFin (M - 1))) x *
            (ProbComp.eval (if x.val = 0 then pure (0 : Fin (r + 2))
              else Fin.succ <$> geomTrunc M hM r)) 0) =
          ∑ x : Fin (M - 1 + 1), if x.val = 0 then (M : ℝ≥0∞)⁻¹ else 0 :=
        Finset.sum_congr rfl fun x _ ↦ hterm x
      rw [hsum, Finset.sum_ite, Finset.sum_const_zero, add_zero]
      have hfilt : (Finset.univ.filter fun x : Fin (M - 1 + 1) ↦ x.val = 0) =
          {⟨0, Nat.succ_pos _⟩} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      rw [hfilt, Finset.sum_singleton]
      simp
    | succ j =>
      have hj_lt : j.val < r := by simpa using hk
      have hterm : ∀ x : Fin (M - 1 + 1),
          (ProbComp.eval (ProbComp.unifFin (M - 1))) x *
            (ProbComp.eval (if x.val = 0 then pure (0 : Fin (r + 2))
              else Fin.succ <$> geomTrunc M hM r)) j.succ =
          if x.val = 0 then 0 else
            (M : ℝ≥0∞)⁻¹ * (ProbComp.eval (geomTrunc M hM r)) j := by
        intro x
        by_cases hx0 : x.val = 0
        · rw [ite_eq_left hx0, ite_eq_left hx0, ProbComp.eval_pure,
            PMF.pure_apply_of_ne _ _ (Fin.succ_ne_zero j), mul_zero]
        · rw [ite_eq_right hx0, ite_eq_right hx0, unifFin_apply_val, hM_eq, ProbComp.eval_map,
            PMF.map_apply, tsum_fintype]
          congr 1
          rw [Finset.sum_eq_single j]
          · simp
          · intro b _ hne; rw [ite_eq_right (fun h ↦ hne (Fin.succ_inj.1 h).symm)]
          · intro h; exact absurd (Finset.mem_univ j) h
      have hsum : (∑ x : Fin (M - 1 + 1),
          (ProbComp.eval (ProbComp.unifFin (M - 1))) x *
            (ProbComp.eval (if x.val = 0 then pure (0 : Fin (r + 2))
              else Fin.succ <$> geomTrunc M hM r)) j.succ) =
          ∑ x : Fin (M - 1 + 1), if x.val = 0 then 0 else
            (M : ℝ≥0∞)⁻¹ * (ProbComp.eval (geomTrunc M hM r)) j :=
        Finset.sum_congr rfl fun x _ ↦ hterm x
      rw [hsum, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
      have hcard_ne0 : (Finset.univ.filter fun x : Fin (M - 1 + 1) ↦ ¬ x.val = 0).card = M - 1 := by
        have hcompl : (Finset.univ.filter fun x : Fin (M - 1 + 1) ↦ x.val = 0).card +
            (Finset.univ.filter fun x : Fin (M - 1 + 1) ↦ ¬ x.val = 0).card = M := by
          rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin, hM_eq]
        have hfilt : (Finset.univ.filter fun x : Fin (M - 1 + 1) ↦ x.val = 0) =
            {⟨0, Nat.succ_pos _⟩} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]
        rw [hfilt, Finset.card_singleton] at hcompl
        omega
      rw [hcard_ne0, geomTrunc_apply_lt hM hj_lt]
      simp only [Fin.val_succ, pow_succ, ENNReal.div_eq_inv_mul]
      ring

/-- Exact PMF of `geomTrunc M hM r` at the truncation cap `r`. -/
theorem geomTrunc_apply_last {M : ℕ} (hM : 2 ≤ M) :
    ∀ r : ℕ,
      (ProbComp.eval (geomTrunc M hM r)) ⟨r, Nat.lt_succ_self r⟩ =
        (((M - 1 : ℕ) : ℝ≥0∞) / (M : ℝ≥0∞)) ^ r
  | 0 => by simp [geomTrunc, ProbComp.eval_pure]
  | r + 1 => by
    have hM_eq : M - 1 + 1 = M := by omega
    dsimp only [geomTrunc]
    rw [ProbComp.eval_bind, PMF.bind_apply, tsum_fintype]
    let lastR : Fin (r + 1) := ⟨r, Nat.lt_succ_self r⟩
    have hlast_eq : (⟨r + 1, Nat.lt_succ_self (r + 1)⟩ : Fin (r + 2)) = lastR.succ := rfl
    rw [hlast_eq]
    have hterm : ∀ x : Fin (M - 1 + 1),
        (ProbComp.eval (ProbComp.unifFin (M - 1))) x *
          (ProbComp.eval (if x.val = 0 then pure (0 : Fin (r + 2))
            else Fin.succ <$> geomTrunc M hM r)) lastR.succ =
        if x.val = 0 then 0 else
          (M : ℝ≥0∞)⁻¹ * (ProbComp.eval (geomTrunc M hM r)) lastR := by
      intro x
      by_cases hx0 : x.val = 0
      · rw [ite_eq_left hx0, ite_eq_left hx0, ProbComp.eval_pure,
          PMF.pure_apply_of_ne _ _ (Fin.succ_ne_zero lastR), mul_zero]
      · rw [ite_eq_right hx0, ite_eq_right hx0, unifFin_apply_val, hM_eq, ProbComp.eval_map,
          PMF.map_apply, tsum_fintype]
        congr 1
        rw [Finset.sum_eq_single lastR]
        · simp
        · intro b _ hne; rw [ite_eq_right (fun h ↦ hne (Fin.succ_inj.1 h).symm)]
        · intro h; exact absurd (Finset.mem_univ lastR) h
    have hsum : (∑ x : Fin (M - 1 + 1),
        (ProbComp.eval (ProbComp.unifFin (M - 1))) x *
          (ProbComp.eval (if x.val = 0 then pure (0 : Fin (r + 2))
            else Fin.succ <$> geomTrunc M hM r)) lastR.succ) =
        ∑ x : Fin (M - 1 + 1), if x.val = 0 then 0 else
          (M : ℝ≥0∞)⁻¹ * (ProbComp.eval (geomTrunc M hM r)) lastR :=
      Finset.sum_congr rfl fun x _ ↦ hterm x
    rw [hsum, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
    have hcard_ne0 : (Finset.univ.filter fun x : Fin (M - 1 + 1) ↦ ¬ x.val = 0).card = M - 1 := by
      have hcompl : (Finset.univ.filter fun x : Fin (M - 1 + 1) ↦ x.val = 0).card +
          (Finset.univ.filter fun x : Fin (M - 1 + 1) ↦ ¬ x.val = 0).card = M := by
        rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin, hM_eq]
      have hfilt : (Finset.univ.filter fun x : Fin (M - 1 + 1) ↦ x.val = 0) =
          {⟨0, Nat.succ_pos _⟩} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      rw [hfilt, Finset.card_singleton] at hcompl
      omega
    rw [hcard_ne0, geomTrunc_apply_last hM r]
    simp only [pow_succ, ENNReal.div_eq_inv_mul]
    ring

/-- Exact upper-tail probability of `geomTrunc M hM r`: `P(δ ≥ t) = ((M - 1) / M) ^ t`
for every `t ≤ r`. -/
theorem geomTrunc_tail_eq {M : ℕ} (hM : 2 ≤ M) {r t : ℕ} (ht : t ≤ r) :
    (ProbComp.eval (geomTrunc M hM r)).toOuterMeasure {δ | t ≤ δ.val} =
      (((M - 1 : ℕ) : ℝ≥0∞) / (M : ℝ≥0∞)) ^ t := by
  let q : ℝ≥0∞ := ((M - 1 : ℕ) : ℝ≥0∞) / (M : ℝ≥0∞)
  let p : ℝ≥0∞ := (M : ℝ≥0∞)⁻¹
  have hM_ne0 : (M : ℝ≥0∞) ≠ 0 := by positivity
  have hM_ne_top : (M : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top M
  have hqp : q + p = 1 := by
    dsimp only [q, p]
    rw [ENNReal.div_eq_inv_mul, mul_comm, ← add_one_mul]
    have hadd : ((M - 1 : ℕ) : ℝ≥0∞) + 1 = (M : ℝ≥0∞) := by
      have : M - 1 + 1 = M := by omega
      exact_mod_cast this
    rw [hadd, ENNReal.mul_inv_cancel hM_ne0 hM_ne_top]
  -- Downward induction on `d = r - t`.
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ht
  induction d generalizing t with
  | zero =>
    have htr : t = r := by omega
    subst htr
    rw [PMF.toOuterMeasure_apply, tsum_fintype]
    rw [Finset.sum_eq_single ⟨t, Nat.lt_succ_self t⟩]
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, le_refl, ↓reduceIte]
      exact geomTrunc_apply_last hM t
    · intro b _ hne
      have hlt : ¬ t ≤ b.val := by
        have hb := b.isLt
        intro hle; apply hne; exact Fin.ext (show b.val = t by omega)
      exact Set.indicator_of_notMem hlt _
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ d ih =>
    have ht1_le : t + 1 ≤ r := by omega
    have hih := ih ht1_le (by omega)
    have hsplit : {δ : Fin (r + 1) | t ≤ δ.val} =
        {⟨t, by omega⟩} ∪ {δ : Fin (r + 1) | t + 1 ≤ δ.val} := by
      ext δ; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff, Fin.ext_iff]
      omega
    have hdisj : Disjoint ({⟨t, by omega⟩} : Set (Fin (r + 1)))
        {δ : Fin (r + 1) | t + 1 ≤ δ.val} := by
      rw [Set.disjoint_left]; intro δ h1 h2
      rw [Set.mem_singleton_iff] at h1; subst h1; simp at h2
    rw [hsplit, PMF.toOuterMeasure_apply]
    rw [PMF.toOuterMeasure_apply] at hih
    have hsum :
        (∑' δ : Fin (r + 1),
          ({⟨t, by omega⟩} ∪ {δ : Fin (r + 1) | t + 1 ≤ δ.val}).indicator
            (ProbComp.eval (geomTrunc M hM r)) δ) =
        (ProbComp.eval (geomTrunc M hM r)) ⟨t, by omega⟩ +
        (∑' δ : Fin (r + 1),
          {δ : Fin (r + 1) | t + 1 ≤ δ.val}.indicator (ProbComp.eval (geomTrunc M hM r)) δ) := by
      rw [tsum_fintype, tsum_fintype]
      have h1 : (ProbComp.eval (geomTrunc M hM r)) ⟨t, by omega⟩ =
          ∑ δ : Fin (r + 1), ({⟨t, by omega⟩} : Set (Fin (r + 1))).indicator
            (ProbComp.eval (geomTrunc M hM r)) δ := by
        rw [Finset.sum_eq_single ⟨t, by omega⟩]
        · simp
        · intro b _ hne
          simp [Set.indicator_of_notMem (show b ∉ ({⟨t, by omega⟩} : Set _) from hne)]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun δ _ ↦ ?_
      exact congrFun (Set.indicator_union_of_disjoint hdisj _) δ
    rw [hsum, hih, geomTrunc_apply_lt hM (k := ⟨t, by omega⟩) (by dsimp; omega)]
    calc q ^ t * p + q ^ (t + 1) = q ^ t * (q + p) := by rw [pow_succ]; ring
      _ = q ^ t := by rw [hqp, mul_one]

/-- Discrete memorylessness window bound for `geomTrunc`: for ANY `M ≥ 4`, `r : ℕ`, and `k : ℤ`,
`P(k ≤ δ ≤ k + 2 ∧ δ < r) ≤ (4 / M) * P(k + 1 ≤ δ)`. -/
theorem geomTrunc_window_le {M : ℕ} (hM : 4 ≤ M) (r : ℕ) (k : ℤ) :
    let μ := ProbComp.eval (geomTrunc M (by omega) r)
    μ.toOuterMeasure {δ | k ≤ (δ.val : ℤ) ∧ (δ.val : ℤ) ≤ k + 2 ∧ δ.val < r} ≤
      ((4 : ℝ≥0∞) / (M : ℝ≥0∞)) * μ.toOuterMeasure {δ | k + 1 ≤ (δ.val : ℤ)} := by
  intro μ
  let q : ℝ≥0∞ := ((M - 1 : ℕ) : ℝ≥0∞) / (M : ℝ≥0∞)
  let p : ℝ≥0∞ := (M : ℝ≥0∞)⁻¹
  have hM_ne0 : (M : ℝ≥0∞) ≠ 0 := by positivity
  have hM_ne_top : (M : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top M
  have hq_le1 : q ≤ 1 := by
    dsimp only [q]
    rw [ENNReal.div_le_iff_le_mul (Or.inl hM_ne0) (Or.inl hM_ne_top), one_mul]
    exact_mod_cast (Nat.sub_le M 1)
  have h3p_le : 3 * p ≤ (4 : ℝ≥0∞) / (M : ℝ≥0∞) * q := by
    have hnat : 3 * M ≤ 4 * (M - 1) := by omega
    have hR : (3 * (M : ℝ≥0∞)) ≤ 4 * ((M - 1 : ℕ) : ℝ≥0∞) := by exact_mod_cast hnat
    dsimp only [p, q]
    rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
    calc 3 * (M : ℝ≥0∞)⁻¹
        = (3 * (M : ℝ≥0∞)) * ((M : ℝ≥0∞)⁻¹ * (M : ℝ≥0∞)⁻¹) := by
          rw [mul_assoc, ← mul_assoc (M : ℝ≥0∞), ENNReal.mul_inv_cancel hM_ne0 hM_ne_top, one_mul]
      _ ≤ (4 * ((M - 1 : ℕ) : ℝ≥0∞)) * ((M : ℝ≥0∞)⁻¹ * (M : ℝ≥0∞)⁻¹) :=
          mul_le_mul_of_nonneg_right hR zero_le
      _ = (M : ℝ≥0∞)⁻¹ * 4 * ((M : ℝ≥0∞)⁻¹ * ((M - 1 : ℕ) : ℝ≥0∞)) := by ring
  -- Helper: bound the measure of `{δ | t ≤ δ.val ∧ δ.val ≤ t + 2 ∧ δ.val < r}` by `3 * q ^ t * p`.
  have hwin_nat : ∀ t : ℕ,
      μ.toOuterMeasure {δ | t ≤ δ.val ∧ δ.val ≤ t + 2 ∧ δ.val < r} ≤ 3 * q ^ t * p := by
    intro t
    rw [PMF.toOuterMeasure_apply, tsum_fintype]
    let S : Finset (Fin (r + 1)) :=
      Finset.univ.filter fun δ ↦ t ≤ δ.val ∧ δ.val ≤ t + 2 ∧ δ.val < r
    have hsum_eq :
        (∑ δ : Fin (r + 1), {δ | t ≤ δ.val ∧ δ.val ≤ t + 2 ∧ δ.val < r}.indicator μ δ) =
        ∑ δ ∈ S, μ δ := by
      simp only [S, Finset.sum_filter]
      refine Finset.sum_congr rfl fun δ _ ↦ ?_
      by_cases h : t ≤ δ.val ∧ δ.val ≤ t + 2 ∧ δ.val < r
      · rw [Set.indicator_of_mem h, ite_eq_left h]
      · rw [Set.indicator_of_notMem h, ite_eq_right h]
    rw [hsum_eq]
    have hcard_S : S.card ≤ 3 := by
      have hinj : Set.InjOn Fin.val (S : Set (Fin (r + 1))) := fun _ _ _ _ h ↦ Fin.ext h
      have hsub : S.image Fin.val ⊆ {t, t + 1, t + 2} := by
        intro x hx
        rcases Finset.mem_image.1 hx with ⟨δ, hδ, rfl⟩
        have h := (Finset.mem_filter.1 hδ).2
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      calc S.card = (S.image Fin.val).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ ({t, t + 1, t + 2} : Finset ℕ).card := Finset.card_le_card hsub
        _ ≤ 3 := by
          calc ({t, t + 1, t + 2} : Finset ℕ).card
              ≤ ({t + 1, t + 2} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
            _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
            _ = 3 := rfl
    have hterm_le : ∀ δ ∈ S, μ δ ≤ q ^ t * p := by
      intro δ hδ
      have h := (Finset.mem_filter.1 hδ).2
      rw [geomTrunc_apply_lt (by omega) h.2.2]
      refine mul_le_mul_of_nonneg_right ?_ zero_le
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h.1
      rw [hd, pow_add]
      calc q ^ t * q ^ d ≤ q ^ t * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ zero_le hq_le1) zero_le
        _ = q ^ t := mul_one _
    calc ∑ δ ∈ S, μ δ
        ≤ ∑ _δ ∈ S, q ^ t * p := Finset.sum_le_sum hterm_le
      _ = (S.card : ℝ≥0∞) * (q ^ t * p) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 3 * (q ^ t * p) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_S) zero_le
      _ = 3 * q ^ t * p := by ring
  -- Now split on the integer value of `k`.
  by_cases hkr : (r : ℤ) ≤ k
  · have hemp : {δ : Fin (r + 1) | k ≤ (δ.val : ℤ) ∧ (δ.val : ℤ) ≤ k + 2 ∧ δ.val < r} = ∅ := by
      ext δ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; omega
    rw [hemp]; simp
  · by_cases hk0 : 0 ≤ k
    · let t : ℕ := k.toNat
      have ht_eq : (t : ℤ) = k := Int.toNat_of_nonneg hk0
      have ht1_le : t + 1 ≤ r := by omega
      have hset_lhs :
          {δ : Fin (r + 1) | k ≤ (δ.val : ℤ) ∧ (δ.val : ℤ) ≤ k + 2 ∧ δ.val < r} =
          {δ : Fin (r + 1) | t ≤ δ.val ∧ δ.val ≤ t + 2 ∧ δ.val < r} := by
        ext δ; simp only [Set.mem_ofPred_eq]; omega
      have hset_rhs :
          {δ : Fin (r + 1) | k + 1 ≤ (δ.val : ℤ)} = {δ : Fin (r + 1) | t + 1 ≤ δ.val} := by
        ext δ; simp only [Set.mem_ofPred_eq]; omega
      rw [hset_lhs, hset_rhs, geomTrunc_tail_eq (by omega) ht1_le]
      calc μ.toOuterMeasure {δ | t ≤ δ.val ∧ δ.val ≤ t + 2 ∧ δ.val < r}
          ≤ 3 * q ^ t * p := hwin_nat t
        _ = q ^ t * (3 * p) := by ring
        _ ≤ q ^ t * ((4 : ℝ≥0∞) / (M : ℝ≥0∞) * q) := mul_le_mul_of_nonneg_left h3p_le zero_le
        _ = (4 : ℝ≥0∞) / (M : ℝ≥0∞) * q ^ (t + 1) := by rw [pow_succ]; ring
    · -- `k < 0`: `k + 1 ≤ 0`, so RHS event is `Set.univ` (measure `1`).
      have hset_rhs : {δ : Fin (r + 1) | k + 1 ≤ (δ.val : ℤ)} = Set.univ := by
        ext δ; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; omega
      have hsub_lhs :
          {δ : Fin (r + 1) | k ≤ (δ.val : ℤ) ∧ (δ.val : ℤ) ≤ k + 2 ∧ δ.val < r} ⊆
          {δ : Fin (r + 1) | 0 ≤ δ.val ∧ δ.val ≤ 0 + 2 ∧ δ.val < r} := by
        intro δ hδ; simp only [Set.mem_ofPred_eq] at hδ ⊢; omega
      have hμ_univ : μ.toOuterMeasure Set.univ = 1 := by
        rw [PMF.toOuterMeasure_apply]
        simpa only [Set.indicator_univ] using PMF.tsum_coe μ
      rw [hset_rhs, hμ_univ, mul_one]
      calc μ.toOuterMeasure {δ | k ≤ (δ.val : ℤ) ∧ (δ.val : ℤ) ≤ k + 2 ∧ δ.val < r}
          ≤ μ.toOuterMeasure {δ | 0 ≤ δ.val ∧ δ.val ≤ 0 + 2 ∧ δ.val < r} :=
            MeasureTheory.OuterMeasure.mono _ hsub_lhs
        _ ≤ 3 * q ^ 0 * p := hwin_nat 0
        _ = 3 * (M : ℝ≥0∞)⁻¹ := by simp [p]
        _ ≤ 4 * (M : ℝ≥0∞)⁻¹ := mul_le_mul_of_nonneg_right (by norm_num) zero_le
        _ = (4 : ℝ≥0∞) / (M : ℝ≥0∞) := by rw [ENNReal.div_eq_inv_mul, mul_comm]

/-- Exponential upper bound on `((M - 1) / M) ^ (M * K)`: at most `(1 / 2) ^ K` for `M ≥ 2`. -/
theorem geom_decay_le_half_pow {M : ℕ} (hM : 2 ≤ M) (K : ℕ) :
    (((M - 1 : ℕ) : ℝ≥0∞) / (M : ℝ≥0∞)) ^ (M * K) ≤ ((2 : ℝ≥0∞)⁻¹) ^ K := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hq_real : ((M - 1 : ℕ) : ℝ) / (M : ℝ) ≤ Real.exp (-(1 : ℝ) / (M : ℝ)) := by
    have h1 : ((M - 1 : ℕ) : ℝ) / (M : ℝ) = -(1 : ℝ) / (M : ℝ) + 1 := by
      have hsub : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
        simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ M)
      rw [hsub]; field_simp; ring
    rw [h1]
    exact Real.add_one_le_exp _
  have hpowM : (((M - 1 : ℕ) : ℝ) / (M : ℝ)) ^ M ≤ (2 : ℝ)⁻¹ := by
    have h1 : (((M - 1 : ℕ) : ℝ) / (M : ℝ)) ^ M ≤ (Real.exp (-(1 : ℝ) / (M : ℝ))) ^ M :=
      pow_le_pow_left₀ (by positivity) hq_real M
    have h2 : (Real.exp (-(1 : ℝ) / (M : ℝ))) ^ M = Real.exp (-1) := by
      rw [← Real.exp_nat_mul]
      congr 1; field_simp
    have h3 : Real.exp (-1) ≤ (2 : ℝ)⁻¹ := by
      rw [Real.exp_neg, inv_le_inv₀ (Real.exp_pos 1) (by norm_num)]
      have h := Real.add_one_le_exp (1 : ℝ)
      linarith
    linarith
  have hpow_enn : ((((M - 1 : ℕ) : ℝ≥0∞) / (M : ℝ≥0∞)) ^ M) ≤ (2 : ℝ≥0∞)⁻¹ := by
    have hM_ne0 : (M : ℝ≥0∞) ≠ 0 := by positivity
    have hM_ne_top : (M : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top M
    have hcast_q : (((M - 1 : ℕ) : ℝ≥0∞) / (M : ℝ≥0∞)) =
        ENNReal.ofReal (((M - 1 : ℕ) : ℝ) / (M : ℝ)) := by
      rw [ENNReal.ofReal_div_of_pos hM_pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    have hcast_2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((2 : ℝ)⁻¹) := by
      rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
    rw [hcast_q, hcast_2, ← ENNReal.ofReal_pow (by positivity)]
    exact ENNReal.ofReal_le_ofReal hpowM
  rw [pow_mul]
  exact pow_le_pow_left' hpow_enn K

/-! ### Deterministic Component Min-ID BFS Clustering (Small-`λ` Regime) -/

/-- State of the deterministic `(n + 1)`-round component min-ID BFS clustering protocol. -/
structure CompMinIdState where
  /-- Best `(centerUid, distToCenter)` seen so far. -/
  bestUid : ℕ
  /-- Distance to `bestUid`. -/
  bestDist : ℕ
  /-- Parent port toward `bestUid`, or `none` if `bestDist = 0`. -/
  parent : Option ℕ
  /-- Final tree-edge cluster IDs per incident port. -/
  treeEdgeCids : ℕ → List ℕ

/-- Encode `(cid, dist)` with `cid < (n + 2) ^ c_id` and `dist ≤ n` into `Fin (2 ^ B)` when
`B = diameterApproxBandwidth n c_id`. -/
private def encodeCidDist (n c_id : ℕ) (cid dist : ℕ) :
    Fin (2 ^ diameterApproxBandwidth n c_id) :=
  let v := cid * (n + 2) + min dist (n + 1)
  if hv : v < 2 ^ diameterApproxBandwidth n c_id then ⟨v, hv⟩
  else ⟨0, Nat.two_pow_pos _⟩

/-- Decode `(cid, dist)` from `encodeCidDist`. -/
private def decodeCidDist (n c_id : ℕ)
    (m : Fin (2 ^ diameterApproxBandwidth n c_id)) : ℕ × ℕ :=
  (m.val / (n + 2), m.val % (n + 2))

private theorem decode_encodeCidDist {n c_id cid dist : ℕ}
    (hcid : cid < (n + 2) ^ c_id) (hdist : dist ≤ n) :
    decodeCidDist n c_id (encodeCidDist n c_id cid dist) = (cid, dist) := by
  have hfit : cid * (n + 2) + min dist (n + 1) < 2 ^ diameterApproxBandwidth n c_id := by
    set L := Nat.clog 2 (n + 2)
    have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.2 fun h ↦ by
      have hpow : n + 2 ≤ 2 ^ L := Nat.le_pow_clog (by decide : 1 < 2) (n + 2)
      rw [h] at hpow; omega
    have hpow1 : (n + 2) ^ (c_id + 1) ≤ 2 ^ ((c_id + 1) * L) :=
      pow_le_two_pow_mul_clog n (c_id + 1)
    have hpow2 : 2 ^ ((c_id + 1) * L) ≤ 2 ^ ((c_id + 4) * L) :=
      Nat.pow_le_pow_right (by decide) (by nlinarith)
    have hmin : min dist (n + 1) < n + 2 := by omega
    have hlt1 : cid * (n + 2) + min dist (n + 1) < (n + 2) ^ (c_id + 1) := by
      rw [pow_succ]
      have hmul : (cid + 1) * (n + 2) ≤ (n + 2) ^ c_id * (n + 2) :=
        Nat.mul_le_mul_right (n + 2) hcid
      nlinarith
    exact lt_of_lt_of_le hlt1 (hpow1.trans hpow2)
  dsimp only [encodeCidDist, decodeCidDist]
  rw [dite_eq_left hfit]
  dsimp only
  have hmin_eq : min dist (n + 1) = dist := min_eq_left (by omega)
  rw [hmin_eq]
  ext
  · dsimp only
    rw [mul_comm cid (n + 2), Nat.mul_add_div (by omega : 0 < n + 2),
      Nat.div_eq_of_lt (by omega : dist < n + 2), add_zero]
  · dsimp only
    rw [mul_comm cid (n + 2), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : dist < n + 2)]

private theorem diameterApproxBandwidth_pos (n c_id : ℕ) :
    1 ≤ diameterApproxBandwidth n c_id := by
  have hL : 1 ≤ Nat.clog 2 (n + 2) := Nat.one_le_iff_ne_zero.2 fun h ↦ by
    have hpow : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog (by decide : 1 < 2) (n + 2)
    rw [h] at hpow; omega
  exact Nat.mul_pos (by omega) hL

/-- Deterministic `(n + 1)`-round `CONGEST` protocol computing the exact min-ID BFS tree of every
connected component: produces a `1`-dense (all edges clustered!), `3`-hop separated,
`(1, n)`-routable clustering. -/
def compMinIdClusterProtocol (n c_id : ℕ) :
    CongestProtocol (diameterApproxBandwidth n c_id) ℕ CompMinIdState LocalClusteringOutput where
  init _ uid := { bestUid := uid, bestDist := 0, parent := none, treeEdgeCids := fun _ ↦ [] }
  send t _ s p :=
    if t < n then encodeCidDist n c_id s.bestUid s.bestDist
    else if t = n then
      match s.parent with
      | some par =>
          if par = p.val then ⟨1, by
            have hpos := diameterApproxBandwidth_pos n c_id
            calc 1 < 2 ^ 1 := by decide
              _ ≤ 2 ^ diameterApproxBandwidth n c_id := Nat.pow_le_pow_right (by decide) hpos⟩
          else ⟨0, Nat.two_pow_pos _⟩
      | none => ⟨0, Nat.two_pow_pos _⟩
    else ⟨0, Nat.two_pow_pos _⟩
  recv t deg s incoming :=
    if t < n then
      let res := (List.finRange deg).foldl (fun (acc : ℕ × ℕ × Option ℕ) p ↦
        let msg := decodeCidDist n c_id (incoming p)
        let candU := msg.1
        let candD := msg.2 + 1
        if candU < acc.1 || (candU == acc.1 && candD < acc.2.1) then
          (candU, candD, some p.val)
        else acc) (s.bestUid, s.bestDist, s.parent)
      { s with bestUid := res.1, bestDist := res.2.1, parent := res.2.2 }
    else if t = n then
      let edges : ℕ → List ℕ := fun p ↦
        if hp : p < deg then
          if s.parent = some p || (incoming ⟨p, hp⟩).val == 1 then [s.bestUid] else []
        else []
      { s with treeEdgeCids := edges }
    else s
  output s := { cluster := some s.bestUid, treeEdgeCids := s.treeEdgeCids }

/-- Helper: foldl-minimum over lexicographic `(uid, dist)` pairs in `compMinIdClusterProtocol`. -/
private theorem foldl_min_uid_dist_spec {deg : ℕ} (f : Fin deg → ℕ × ℕ) :
    ∀ (L : List (Fin deg)) (acc : ℕ × ℕ × Option ℕ),
      let res := L.foldl (fun (a : ℕ × ℕ × Option ℕ) p ↦
        let u := (f p).1; let d := (f p).2 + 1
        if u < a.1 || (u == a.1 && d < a.2.1) then (u, d, some p.val) else a) acc
      (res = acc ∨ ∃ p ∈ L, res = ((f p).1, (f p).2 + 1, some p.val)) ∧
      (res.1 < acc.1 ∨ (res.1 = acc.1 ∧ res.2.1 ≤ acc.2.1)) ∧
      (∀ p ∈ L, res.1 < (f p).1 ∨ (res.1 = (f p).1 ∧ res.2.1 ≤ (f p).2 + 1)) := by
  intro L
  induction L with
  | nil =>
    intro acc
    exact ⟨Or.inl rfl, Or.inr ⟨rfl, le_rfl⟩, fun _ h ↦ nomatch h⟩
  | cons a as ih =>
    intro acc
    dsimp only [List.foldl_cons]
    let u := (f a).1
    let d := (f a).2 + 1
    by_cases hlt : u < acc.1 ∨ (u = acc.1 ∧ d < acc.2.1)
    · have hcond : (u < acc.1 || (u == acc.1 && d < acc.2.1)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]; exact hlt
      simp only [show (decide ((f a).1 < acc.1) ||
          ((f a).1 == acc.1 && decide ((f a).2 + 1 < acc.2.1))) = true from hcond, ↓reduceIte]
      obtain ⟨hsrc, hle_step, hle_as⟩ := ih ((f a).1, (f a).2 + 1, some a.val)
      refine ⟨?_, ?_, ?_⟩
      · rcases hsrc with heq | ⟨p, hp, hpeq⟩
        · exact Or.inr ⟨a, List.mem_cons_self, heq⟩
        · exact Or.inr ⟨p, List.mem_cons_of_mem a hp, hpeq⟩
      · rcases hle_step with h1 | ⟨h1, h2⟩ <;> rcases hlt with h3 | ⟨h3, h4⟩
        · left; exact lt_trans h1 h3
        · left; rw [← h3]; exact h1
        · left; rw [h1]; exact h3
        · right; exact ⟨h1.trans h3, le_trans h2 (le_of_lt h4)⟩
      · intro p hp
        rcases List.mem_cons.1 hp with rfl | hp'
        · exact hle_step
        · exact hle_as p hp'
    · have hcond : (u < acc.1 || (u == acc.1 && d < acc.2.1)) = false := by
        cases hb : (u < acc.1 || (u == acc.1 && d < acc.2.1)) with
        | false => rfl
        | true =>
          exfalso; apply hlt
          simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at hb
          exact hb
      simp only [show (decide ((f a).1 < acc.1) ||
          ((f a).1 == acc.1 && decide ((f a).2 + 1 < acc.2.1))) = false from hcond,
        Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hsrc, hle_step, hle_as⟩ := ih acc
      refine ⟨?_, hle_step, ?_⟩
      · rcases hsrc with heq | ⟨p, hp, hpeq⟩
        · exact Or.inl heq
        · exact Or.inr ⟨p, List.mem_cons_of_mem a hp, hpeq⟩
      · intro p hp
        rcases List.mem_cons.1 hp with rfl | hp'
        · push Not at hlt
          rcases hle_step with h1 | ⟨h1, h2⟩
          · left; exact lt_of_lt_of_le h1 hlt.1
          · by_cases heq : acc.1 = u
            · right; exact ⟨h1.trans heq, le_trans h2 (hlt.2 heq.symm)⟩
            · left; exact h1 ▸ lt_of_le_of_ne hlt.1 heq
        · exact hle_as p hp'

private theorem compMinId_recv_lt {n c_id t deg : ℕ} (ht : t < n) (s : CompMinIdState)
    (incoming : Fin deg → Fin (2 ^ diameterApproxBandwidth n c_id)) :
    let s' := (compMinIdClusterProtocol n c_id).recv t deg s incoming
    (s'.bestUid, s'.bestDist, s'.parent) =
      (List.finRange deg).foldl (fun (a : ℕ × ℕ × Option ℕ) p ↦
        let msg := decodeCidDist n c_id (incoming p)
        let uu := msg.1; let dd := msg.2 + 1
        if uu < a.1 || (uu == a.1 && dd < a.2.1) then (uu, dd, some p.val) else a)
        (s.bestUid, s.bestDist, s.parent) := by
  dsimp only [compMinIdClusterProtocol]
  rw [ite_eq_left ht]

private theorem compMinId_recv_eq {n c_id deg : ℕ} (s : CompMinIdState)
    (incoming : Fin deg → Fin (2 ^ diameterApproxBandwidth n c_id)) :
    let s' := (compMinIdClusterProtocol n c_id).recv n deg s incoming
    s'.bestUid = s.bestUid ∧
    s'.treeEdgeCids = fun p ↦
      if hp : p < deg then
        if s.parent = some p || (incoming ⟨p, hp⟩).val == 1 then [s.bestUid] else []
      else [] := by
  dsimp only [compMinIdClusterProtocol]
  rw [ite_eq_right (lt_irrefl n), ite_eq_left rfl]
  exact ⟨rfl, rfl⟩

/-- Exact specification of `compMinIdClusterProtocol`: after `n + 1` deterministic rounds, every
vertex is clustered by its connected component's minimum ID, yielding a `1`-dense (for any
nonnegative edge weights), `3`-hop separated, `(1, n)`-routable clustering with cluster IDs
`< (n + 2) ^ c_id`. -/
theorem compMinIdCluster_spec {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [G.LocallyFinite] (N : PortNumbering G)
    {n c_id : ℕ} (hcard : Fintype.card V = n) {uid : V → ℕ} (huid : ValidIDs c_id uid) :
    let out := (compMinIdClusterProtocol n c_id).run N uid (n + 1)
    ∃ RC : RoutableClustering G 1 n,
      (∀ u : V, (RC.cluster u).isSome = true) ∧
      IsHopSeparated G 3 RC.cluster ∧
      (∀ cid ∈ RC.clusterIds, cid < (n + 2) ^ c_id) ∧
      RealizesRoutableClustering N RC out := by
  classical
  intro out
  have huid_lt : ∀ u : V, uid u < (n + 2) ^ c_id := fun u ↦ by
    simpa only [← hcard] using huid.2 u
  let st (t : ℕ) (u : V) : CompMinIdState := (compMinIdClusterProtocol n c_id).state N uid t u
  -- Minimum-ID vertex in `u`'s connected component.
  let compMin (u : V) : V := by
    let C : Finset V := Finset.univ.filter fun x ↦ G.Reachable x u
    have hne : C.Nonempty :=
      ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, SimpleGraph.Reachable.refl u⟩⟩
    exact Classical.choose (Finset.exists_min_image C uid hne)
  have hcomp_spec : ∀ u : V,
      G.Reachable (compMin u) u ∧
      (∀ x : V, G.Reachable x u → uid (compMin u) ≤ uid x) ∧
      (∀ v : V, G.Reachable u v → compMin v = compMin u) := by
    have h1 : ∀ u : V, G.Reachable (compMin u) u ∧
        ∀ x : V, G.Reachable x u → uid (compMin u) ≤ uid x := by
      intro u
      let C : Finset V := Finset.univ.filter fun x ↦ G.Reachable x u
      have hne : C.Nonempty :=
        ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, SimpleGraph.Reachable.refl u⟩⟩
      have hs := Classical.choose_spec (Finset.exists_min_image C uid hne)
      exact ⟨(Finset.mem_filter.1 hs.1).2, fun x hx ↦
        hs.2 x (Finset.mem_filter.2 ⟨Finset.mem_univ x, hx⟩)⟩
    intro u
    refine ⟨(h1 u).1, (h1 u).2, fun v huv ↦ ?_⟩
    apply huid.1
    exact le_antisymm ((h1 v).2 (compMin u) ((h1 u).1.trans huv))
      ((h1 u).2 (compMin v) ((h1 v).1.trans huv.symm))
  -- Round-`t` (`t ≤ n`) invariants:
  -- 1. `∃ x, G.Reachable x u ∧ st.bestUid = uid x ∧ st.bestDist = G.dist x u ≤ t`
  -- 2. For every `x` reachable in `≤ t` hops, `(st.bestUid, st.bestDist) ≤_lex (uid x, dist x u)`.
  -- 3. Parent pointer soundness: if `st.parent = none` then `st.bestDist = 0 ∧ st.bestUid = uid u`;
  --    if `st.parent = some p` then `p < deg u` and neighbor `w` has `st.bestDist = G.dist x w + 1`
  --    where `uid x = st.bestUid` (and at round `t = n`, `x = compMin u = compMin w`!).
  have hinv : ∀ t ≤ n, ∀ u : V,
      (∃ x : V, G.Reachable x u ∧ (st t u).bestUid = uid x ∧ (st t u).bestDist = G.dist x u ∧
        (st t u).bestDist ≤ t ∧
        ((st t u).parent = none → x = u) ∧
        (∀ p : ℕ, (st t u).parent = some p → ∃ hp : p < G.degree u,
          let w := ((N.port u).symm ⟨p, hp⟩).1
          G.Reachable x w ∧ G.dist x u = G.dist x w + 1)) ∧
      (∀ x : V, G.Reachable x u → G.dist x u ≤ t →
        (st t u).bestUid < uid x ∨
          ((st t u).bestUid = uid x ∧ (st t u).bestDist ≤ G.dist x u)) := by
    intro t
    induction t with
    | zero =>
      intro _ u
      refine ⟨⟨u, SimpleGraph.Reachable.refl u, rfl, SimpleGraph.dist_self.symm, le_rfl,
        fun _ ↦ rfl, fun _ h ↦ nomatch h⟩, fun x hx hd ↦ ?_⟩
      have hd0 : G.dist x u = 0 := by omega
      have hxu : x = u := (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.1 hd0).resolve_right
        (not_not.2 hx)
      subst hxu; exact Or.inr ⟨rfl, by simp [st, compMinIdClusterProtocol]⟩
    | succ t ih =>
      intro ht_le u
      obtain ⟨⟨x0, hx0_r, hx0_uid, hx0_d, hx0_tle, hx0_none, hx0_some⟩, hopt_t⟩ := ih (by omega) u
      have ht_lt : t < n := by omega
      have hrecv : st (t + 1) u =
          (compMinIdClusterProtocol n c_id).recv t (G.degree u) (st t u)
            (fun p ↦ (compMinIdClusterProtocol n c_id).send t (G.degree ((N.port u).symm p).1)
              (st t ((N.port u).symm p).1)
              (N.port ((N.port u).symm p).1 ⟨u, ((N.port u).symm p).2.symm⟩)) := by
        dsimp only [st]; rw [PortProtocol.state_succ]
      have hdec : ∀ p : Fin (G.degree u),
          let w := ((N.port u).symm p).1
          decodeCidDist n c_id ((compMinIdClusterProtocol n c_id).send t (G.degree w) (st t w)
            (N.port w ⟨u, ((N.port u).symm p).2.symm⟩)) =
            ((st t w).bestUid, (st t w).bestDist) := by
        intro p w
        dsimp only [compMinIdClusterProtocol]
        rw [ite_eq_left ht_lt]
        obtain ⟨xw, _, hxw_uid, _, hxw_tle, _, _⟩ := (ih (by omega) w).1
        exact decode_encodeCidDist (hxw_uid ▸ huid_lt xw) (by omega)
      let f : Fin (G.degree u) → ℕ × ℕ := fun p ↦
        ((st t ((N.port u).symm p).1).bestUid, (st t ((N.port u).symm p).1).bestDist)
      have hstep_fields :
          ((st (t + 1) u).bestUid, (st (t + 1) u).bestDist, (st (t + 1) u).parent) =
          (List.finRange (G.degree u)).foldl (fun (a : ℕ × ℕ × Option ℕ) p ↦
            let uu := (f p).1; let dd := (f p).2 + 1
            if uu < a.1 || (uu == a.1 && dd < a.2.1) then (uu, dd, some p.val) else a)
            ((st t u).bestUid, (st t u).bestDist, (st t u).parent) := by
        rw [hrecv, compMinId_recv_lt ht_lt]
        simp only [hdec]; rfl
      obtain ⟨hsrc, hle_acc, hle_nbr⟩ :=
        foldl_min_uid_dist_spec f (List.finRange (G.degree u))
          ((st t u).bestUid, (st t u).bestDist, (st t u).parent)
      rw [← hstep_fields] at hsrc hle_acc hle_nbr
      dsimp only at hle_acc hle_nbr
      -- First prove the optimality part (for every `x` with `G.dist x u ≤ t + 1`).
      have hopt_succ : ∀ x : V, G.Reachable x u → G.dist x u ≤ t + 1 →
          (st (t + 1) u).bestUid < uid x ∨
            ((st (t + 1) u).bestUid = uid x ∧ (st (t + 1) u).bestDist ≤ G.dist x u) := by
        intro x hx hd
        by_cases hd0 : G.dist x u = 0
        · have hxu : x = u :=
            (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.1 hd0).resolve_right (not_not.2 hx)
          subst hxu
          have h0 := hopt_t x hx (by omega)
          rcases hle_acc with h1 | ⟨h1, h2⟩ <;> rcases h0 with h3 | ⟨h3, h4⟩
          · left; omega
          · left; omega
          · left; omega
          · right; omega
        · obtain ⟨walk, hlen⟩ := hx.exists_walk_length_eq_dist
          let m := walk.length - 1
          have hm_lt : m < walk.length := by omega
          let w := walk.getVert m
          have hadj_wu : G.Adj w u := by
            have h1 := walk.adj_getVert_succ hm_lt
            have hm1 : m + 1 = walk.length := by omega
            rw [hm1, SimpleGraph.Walk.getVert_length] at h1
            exact h1
          have hr_xw : G.Reachable x w := hx.trans hadj_wu.symm.reachable
          have hd_xw : G.dist x w ≤ G.dist x u - 1 := by
            have hprefix : ∀ (k : ℕ), k ≤ walk.length →
                G.Reachable x (walk.getVert k) ∧ G.dist x (walk.getVert k) ≤ k := by
              intro k hk
              induction k with
              | zero => simp [SimpleGraph.Walk.getVert_zero]
              | succ k ihk =>
                have hprev := ihk (by omega)
                have hadj_k := walk.adj_getVert_succ (by omega : k < walk.length)
                have htri := dist_triangle_le hprev.1 hadj_k.reachable
                have h1' : G.dist (walk.getVert k) (walk.getVert (k + 1)) ≤ 1 :=
                  dist_le_one_of_adj hadj_k
                exact ⟨hprev.1.trans hadj_k.reachable, by omega⟩
            have hle : G.dist x w ≤ m := (hprefix m (by omega)).2
            omega
          let p : Fin (G.degree u) := N.port u ⟨w, hadj_wu.symm⟩
          have hpw : ((N.port u).symm p).1 = w := by simp [p, Equiv.symm_apply_apply]
          have hnbr_p := hle_nbr p (List.mem_finRange p)
          have hopt_w := (ih (by omega) w).2 x hr_xw (by omega)
          dsimp only [f] at hnbr_p
          rw [hpw] at hnbr_p
          rcases hnbr_p with h1 | ⟨h1, h2⟩ <;> rcases hopt_w with h3 | ⟨h3, h4⟩
          · left; omega
          · left; omega
          · left; omega
          · right; omega
      refine ⟨?_, hopt_succ⟩
      -- Now prove the witness part from `hsrc`.
      rcases hsrc with hkeep | ⟨p, _, hfrom⟩
      · have hbu : (st (t + 1) u).bestUid = (st t u).bestUid := congrArg Prod.fst hkeep
        have hbd : (st (t + 1) u).bestDist = (st t u).bestDist :=
          congrArg (fun z ↦ z.2.1) hkeep
        have hbp : (st (t + 1) u).parent = (st t u).parent := congrArg (fun z ↦ z.2.2) hkeep
        exact ⟨x0, hx0_r, hbu.trans hx0_uid, hbd.trans hx0_d, by omega,
          fun h ↦ hx0_none (hbp ▸ h), fun p' hp' ↦ hx0_some p' (hbp ▸ hp')⟩
      · let w := ((N.port u).symm p).1
        have hadj_uw : G.Adj u w := ((N.port u).symm p).2
        obtain ⟨xw, hxw_r, hxw_uid, hxw_d, hxw_tle, _, _⟩ := (ih (by omega) w).1
        have hbu : (st (t + 1) u).bestUid = uid xw :=
          (congrArg Prod.fst hfrom).trans hxw_uid
        have hbd : (st (t + 1) u).bestDist = G.dist xw w + 1 :=
          (congrArg (fun z ↦ z.2.1) hfrom).trans (congrArg (· + 1) hxw_d)
        have hbp : (st (t + 1) u).parent = some p.val := congrArg (fun z ↦ z.2.2) hfrom
        have hxw_ru : G.Reachable xw u := hxw_r.trans hadj_uw.symm.reachable
        have hdist_le : G.dist xw u ≤ G.dist xw w + 1 := by
          have htri := dist_triangle_le hxw_r hadj_uw.symm.reachable
          have h1' : G.dist w u ≤ 1 := dist_le_one_of_adj hadj_uw.symm
          omega
        have hdist_ge : G.dist xw w + 1 ≤ G.dist xw u := by
          have hopt_xw := hopt_succ xw hxw_ru (by omega)
          rw [hbu, hbd] at hopt_xw
          rcases hopt_xw with hlt | ⟨_, hle⟩ <;> omega
        have hdist_eq : G.dist xw u = G.dist xw w + 1 := le_antisymm hdist_le hdist_ge
        refine ⟨xw, hxw_ru, hbu, hbd.trans hdist_eq.symm, by omega,
          (fun h ↦ by rw [hbp] at h; cases h), fun p' hp' ↦ ?_⟩
        have hpeq : p' = p.val := Option.some.inj (hp'.symm.trans hbp)
        subst hpeq
        exact ⟨p.isLt, hxw_r, hdist_eq⟩
  -- At round `t = n`, every shortest path has length `< n`, so `st n u` finds `compMin u`!
  have hn_exact : ∀ u : V,
      (st n u).bestUid = uid (compMin u) ∧
      (st n u).bestDist = G.dist (compMin u) u ∧
      G.dist (compMin u) u ≤ n ∧
      ((st n u).parent = none → u = compMin u) ∧
      (∀ p : ℕ, (st n u).parent = some p → ∃ hp : p < G.degree u,
        let w := ((N.port u).symm ⟨p, hp⟩).1
        compMin w = compMin u ∧ G.dist (compMin u) u = G.dist (compMin u) w + 1) := by
    intro u
    obtain ⟨⟨x, hx_r, hx_uid, hx_d, hx_le, hx_none, hx_some⟩, hopt_n⟩ := hinv n le_rfl u
    have hdist_cm : G.dist (compMin u) u ≤ n := by
      obtain ⟨walk, hpath, hlen⟩ := (hcomp_spec u).1.exists_path_of_dist
      have hnodup := hpath.support_nodup
      have hsub : walk.support.length ≤ Fintype.card V := hnodup.length_le_card
      rw [SimpleGraph.Walk.length_support, hlen, hcard] at hsub
      omega
    have hopt_cm := hopt_n (compMin u) (hcomp_spec u).1 hdist_cm
    have hmin_x := (hcomp_spec u).2.1 x hx_r
    have hx_eq_cm : x = compMin u := by
      apply huid.1
      rw [hx_uid] at hopt_cm
      rcases hopt_cm with hlt | ⟨heq, _⟩ <;> omega
    subst hx_eq_cm
    refine ⟨hx_uid, hx_d, hdist_cm, fun h ↦ (hx_none h).symm, fun p hp ↦ ?_⟩
    obtain ⟨hp_lt, _, hd⟩ := hx_some p hp
    exact ⟨hp_lt, (hcomp_spec u).2.2 _ ((N.port u).symm ⟨p, hp_lt⟩).2.reachable, hd⟩
  -- Round `n`: parent-edge notify!
  have hout_eq : ∀ u : V,
      (out u).cluster = some (uid (compMin u)) ∧
      ∀ p : Fin (G.degree u),
        let w := ((N.port u).symm p).1
        let q := N.port w ⟨u, ((N.port u).symm p).2.symm⟩
        (out u).treeEdgeCids p.val =
          if (st n u).parent = some p.val ∨ (st n w).parent = some q.val then
            [uid (compMin u)]
          else [] := by
    intro u
    have hrecv : st (n + 1) u =
        (compMinIdClusterProtocol n c_id).recv n (G.degree u) (st n u)
          (fun p ↦ (compMinIdClusterProtocol n c_id).send n (G.degree ((N.port u).symm p).1)
            (st n ((N.port u).symm p).1)
            (N.port ((N.port u).symm p).1 ⟨u, ((N.port u).symm p).2.symm⟩)) := by
      dsimp only [st]; rw [PortProtocol.state_succ]
    have hsend_val : ∀ p : Fin (G.degree u),
        let w := ((N.port u).symm p).1
        let q := N.port w ⟨u, ((N.port u).symm p).2.symm⟩
        ((compMinIdClusterProtocol n c_id).send n (G.degree w) (st n w) q).val =
          if (st n w).parent = some q.val then 1 else 0 := by
      intro p w q
      dsimp only [compMinIdClusterProtocol]
      rw [ite_eq_right (lt_irrefl n), ite_eq_left rfl]
      cases hpw : (st n w).parent with
      | none => simp
      | some par =>
        by_cases hpeq : par = q.val
        · subst hpeq; simp
        · simp [hpeq]
    have hcl_out : (out u).cluster = some (st (n + 1) u).bestUid := rfl
    have hte_out : (out u).treeEdgeCids = (st (n + 1) u).treeEdgeCids := rfl
    obtain ⟨hbu_eq, hte_eq⟩ := compMinId_recv_eq (n := n) (c_id := c_id) (st n u)
      (fun p ↦ (compMinIdClusterProtocol n c_id).send n (G.degree ((N.port u).symm p).1)
        (st n ((N.port u).symm p).1)
        (N.port ((N.port u).symm p).1 ⟨u, ((N.port u).symm p).2.symm⟩))
    rw [← hrecv] at hbu_eq hte_eq
    rw [hcl_out, hte_out, hbu_eq, hte_eq, (hn_exact u).1]
    refine ⟨rfl, fun p ↦ ?_⟩
    dsimp only
    let w := ((N.port u).symm p).1
    let q := N.port w ⟨u, ((N.port u).symm p).2.symm⟩
    rw [dite_eq_left p.isLt, hsend_val p]
    by_cases h1 : (st n u).parent = some p.val <;> simp [h1]
  -- Assemble the `1`-dense, `3`-hop separated, `(1, n)`-routable clustering `RC`!
  let cids : Finset ℕ := Finset.univ.image fun u ↦ uid (compMin u)
  let treeNodes (cid : ℕ) : Finset V := Finset.univ.filter fun u ↦ uid (compMin u) = cid
  let treeRoot (cid : ℕ) (hne : (treeNodes cid).Nonempty) : V := compMin (Classical.choose hne)
  have hroot_spec : ∀ cid (hne : (treeNodes cid).Nonempty),
      uid (treeRoot cid hne) = cid ∧ compMin (treeRoot cid hne) = treeRoot cid hne := by
    intro cid hne
    let u0 := Classical.choose hne
    have hu0 : uid (compMin u0) = cid := (Finset.mem_filter.1 (Classical.choose_spec hne)).2
    have hcm_self : compMin (compMin u0) = compMin u0 :=
      (hcomp_spec u0).2.2 (compMin u0) (hcomp_spec u0).1.symm
    exact ⟨hu0, hcm_self⟩
  let mkTree (cid : ℕ) : RoutingTree G :=
    if hne : (treeNodes cid).Nonempty then
      { nodes := treeNodes cid
        root := treeRoot cid hne
        parent := fun u ↦
          if u ∈ treeNodes cid then
            if u = treeRoot cid hne then none
            else match (st n u).parent with
              | some p => if hp : p < G.degree u then some ((N.port u).symm ⟨p, hp⟩).1 else none
              | none => none
          else none
        depth := fun u ↦ G.dist (treeRoot cid hne) u
        root_mem := fun _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, by
          rw [(hroot_spec cid hne).2, (hroot_spec cid hne).1]⟩
        parent_root := by simp
        depth_root := SimpleGraph.dist_self
        parent_spec := fun v hv hvr ↦ by
          have hv_cid : uid (compMin v) = cid := (Finset.mem_filter.1 hv).2
          have hcm_eq : compMin v = treeRoot cid hne :=
            huid.1 (hv_cid.trans (hroot_spec cid hne).1.symm)
          cases hp : (st n v).parent with
          | none => exact absurd (((hn_exact v).2.2.2.1 hp).trans hcm_eq) hvr
          | some p =>
            obtain ⟨hp_lt, hcm_w, hd⟩ := (hn_exact v).2.2.2.2 p hp
            let w := ((N.port v).symm ⟨p, hp_lt⟩).1
            have hw_mem : w ∈ treeNodes cid := Finset.mem_filter.2 ⟨Finset.mem_univ w, by
              rw [hcm_w, hv_cid]⟩
            refine ⟨w, hw_mem, ?_, ((N.port v).symm ⟨p, hp_lt⟩).2, by rw [← hcm_eq]; exact hd⟩
            simp only [ite_eq_left hv, ite_eq_right hvr, dite_eq_left hp_lt]; rfl }
    else
      { nodes := ∅, root := Classical.arbitrary V, parent := fun _ ↦ none, depth := fun _ ↦ 0,
        root_mem := (fun h ↦ nomatch h), parent_root := rfl, depth_root := rfl,
        parent_spec := (fun _ h ↦ nomatch h) }
  have huses_iff : ∀ (cid : ℕ) (u : V) (p : Fin (G.degree u)),
      let w := ((N.port u).symm p).1
      let q := N.port w ⟨u, ((N.port u).symm p).2.symm⟩
      (mkTree cid).usesEdge s(u, w) ↔
        cid = uid (compMin u) ∧ ((st n u).parent = some p.val ∨ (st n w).parent = some q.val) := by
    intro cid u p w q
    have hback : ((N.port w).symm q).1 = u := by simp [q, Equiv.symm_apply_apply]
    have hcm_uw : compMin w = compMin u := (hcomp_spec u).2.2 w ((N.port u).symm p).2.reachable
    constructor
    · rintro ⟨a, b, hab, ha, hb, hpar_ab⟩
      by_cases hne : (treeNodes cid).Nonempty
      · simp only [mkTree, dite_eq_left hne] at ha hb hpar_ab
        have ha_cid : uid (compMin a) = cid := (Finset.mem_filter.1 ha).2
        have hb_cid : uid (compMin b) = cid := (Finset.mem_filter.1 hb).2
        have hcid_u : cid = uid (compMin u) := by
          rcases Sym2.eq_iff.1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ha_cid.symm
          · exact hb_cid.symm
        refine ⟨hcid_u, ?_⟩
        have extract_par : ∀ x y : V,
            (if x ∈ treeNodes cid then
              if x = treeRoot cid hne then none
              else match (st n x).parent with
                | some k => if hk : k < G.degree x then some ((N.port x).symm ⟨k, hk⟩).1 else none
                | none => none
            else none) = some y →
            ∃ k : Fin (G.degree x), (st n x).parent = some k.val ∧ ((N.port x).symm k).1 = y := by
          intro x y h
          by_cases hx1 : x ∈ treeNodes cid
          · rw [ite_eq_left hx1] at h
            by_cases hx2 : x = treeRoot cid hne
            · rw [ite_eq_left hx2] at h; cases h
            · rw [ite_eq_right hx2] at h
              cases hpx : (st n x).parent with
              | none => simp only [hpx] at h; cases h
              | some k =>
                simp only [hpx] at h
                by_cases hk : k < G.degree x
                · rw [dite_eq_left hk] at h
                  exact ⟨⟨k, hk⟩, rfl, Option.some.inj h⟩
                · rw [dite_eq_right hk] at h; cases h
          · rw [ite_eq_right hx1] at h; cases h
        rcases Sym2.eq_iff.1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases hpar_ab with h1 | h2
          · obtain ⟨k, hpk, hkw⟩ := extract_par u w h1
            left; have : k = p := (N.port u).symm.injective (Subtype.ext hkw); rw [hpk, this]
          · obtain ⟨k, hpk, hku⟩ := extract_par w u h2
            right; have : k = q := (N.port w).symm.injective (Subtype.ext (hku.trans hback.symm))
            rw [hpk, this]
        · rcases hpar_ab with h1 | h2
          · obtain ⟨k, hpk, hku⟩ := extract_par w u h1
            right; have : k = q := (N.port w).symm.injective (Subtype.ext (hku.trans hback.symm))
            rw [hpk, this]
          · obtain ⟨k, hpk, hkw⟩ := extract_par u w h2
            left; have : k = p := (N.port u).symm.injective (Subtype.ext hkw); rw [hpk, this]
      · simp only [mkTree, dite_eq_right hne] at ha; exact nomatch ha
    · rintro ⟨rfl, hpar⟩
      have hne : (treeNodes (uid (compMin u))).Nonempty :=
        ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, rfl⟩⟩
      have hu_mem : u ∈ treeNodes (uid (compMin u)) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ u, rfl⟩
      have hw_mem : w ∈ treeNodes (uid (compMin u)) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ w, by rw [hcm_uw]⟩
      rcases hpar with hpu | hpw
      · obtain ⟨_, _, hd⟩ := (hn_exact u).2.2.2.2 p.val hpu
        have hu_ne : u ≠ treeRoot (uid (compMin u)) hne := by
          intro heq
          have hcm_eq : compMin u = treeRoot (uid (compMin u)) hne :=
            huid.1 (hroot_spec (uid (compMin u)) hne).1.symm
          have hdist0 : G.dist (compMin u) u = 0 := by rw [hcm_eq, ← heq, SimpleGraph.dist_self]
          omega
        refine ⟨u, w, rfl, by simp [mkTree, hne, hu_mem], by simp [mkTree, hne, hw_mem], Or.inl ?_⟩
        simp only [mkTree, dite_eq_left hne, ite_eq_left hu_mem, ite_eq_right hu_ne, hpu,
          dite_eq_left p.isLt]; rfl
      · obtain ⟨_, _, hd⟩ := (hn_exact w).2.2.2.2 q.val hpw
        have hw_ne : w ≠ treeRoot (uid (compMin u)) hne := by
          intro heq
          have hcm_eq : compMin w = treeRoot (uid (compMin u)) hne :=
            huid.1 (by rw [hcm_uw]; exact (hroot_spec (uid (compMin u)) hne).1.symm)
          have hdist0 : G.dist (compMin w) w = 0 := by rw [hcm_eq, ← heq, SimpleGraph.dist_self]
          omega
        refine ⟨u, w, rfl, by simp [mkTree, hne, hu_mem], by simp [mkTree, hne, hw_mem], Or.inr ?_⟩
        simp only [mkTree, dite_eq_left hne, ite_eq_left hw_mem, ite_eq_right hw_ne, hpw,
          dite_eq_left q.isLt]
        congr 1
  let RC : RoutableClustering G 1 n :=
    { cluster := fun u ↦ some (uid (compMin u))
      clusterIds := cids
      tree := mkTree
      mem_clusterIds := fun v cid hv ↦ by
        cases hv; exact Finset.mem_image.2 ⟨v, Finset.mem_univ v, rfl⟩
      subset_tree := fun v cid hv ↦ by
        cases hv
        have hne : (treeNodes (uid (compMin v))).Nonempty :=
          ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v, rfl⟩⟩
        simp [mkTree, hne, treeNodes]
      height_le := fun cid _ v hv ↦ by
        by_cases hne : (treeNodes cid).Nonempty
        · simp only [mkTree, dite_eq_left hne] at hv ⊢
          have hv_cid : uid (compMin v) = cid := (Finset.mem_filter.1 hv).2
          have hcm_eq : compMin v = treeRoot cid hne :=
            huid.1 (hv_cid.trans (hroot_spec cid hne).1.symm)
          rw [← hcm_eq]; exact (hn_exact v).2.2.1
        · simp only [mkTree, dite_eq_right hne] at hv; exact nomatch hv
      congestion_le := fun e he ↦ by
        induction e using Sym2.ind with
        | _ u v =>
          have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.1 he
          let p : Fin (G.degree u) := N.port u ⟨v, hadj⟩
          have hpv : ((N.port u).symm p).1 = v := by simp [p, Equiv.symm_apply_apply]
          have hsub : (cids.filter fun cid ↦ (mkTree cid).usesEdge s(u, v)) ⊆
              {uid (compMin u)} := by
            intro cid hcid
            have huse := (Finset.mem_filter.1 hcid).2
            rw [← hpv] at huse
            exact Finset.mem_singleton.2 ((huses_iff cid u p).1 huse).1
          exact (Finset.card_le_card hsub).trans (by simp) }
  refine ⟨RC, fun _ ↦ rfl, ?_, ?_, ?_⟩
  · -- `3`-hop separated (distinct clusters lie in distinct connected components, so `edist = ⊤`).
    intro u v c₁ c₂ hu hv hne
    have hc1 : uid (compMin u) = c₁ := Option.some.inj hu
    have hc2 : uid (compMin v) = c₂ := Option.some.inj hv
    have hnot_r : ¬ G.Reachable u v := fun hr ↦
      hne (hc1.symm.trans ((congrArg uid ((hcomp_spec u).2.2 v hr).symm).trans hc2))
    rw [SimpleGraph.edist_eq_top_of_not_reachable hnot_r]
    exact le_top
  · intro cid hcid
    rcases Finset.mem_image.1 hcid with ⟨u, _, rfl⟩
    exact huid_lt (compMin u)
  · refine ⟨fun u ↦ (hout_eq u).1, fun u p ↦ ?_⟩
    let w := ((N.port u).symm p).1
    let q := N.port w ⟨u, ((N.port u).symm p).2.symm⟩
    have hte_u := (hout_eq u).2 p
    refine ⟨?_, ?_, ?_⟩
    · rw [hte_u]; split_ifs <;> simp
    · rw [hte_u]; split_ifs <;> simp
    · intro cid
      have hiff := huses_iff cid u p
      dsimp only at hiff
      rw [hte_u]
      by_cases hcond : (st n u).parent = some p.val ∨ (st n w).parent = some q.val
      · rw [ite_eq_left hcond]
        simp only [List.mem_singleton]
        exact ⟨fun h ↦ ⟨Finset.mem_image.2 ⟨u, Finset.mem_univ u, h.symm⟩,
          hiff.2 ⟨h, hcond⟩⟩, fun ⟨_, h⟩ ↦ (hiff.1 h).1⟩
      · rw [ite_eq_right hcond]
        simp only [List.not_mem_nil, false_iff, not_and]
        intro _ h; exact hcond (hiff.1 h).2

end Papers.arxiv_2011_10014
