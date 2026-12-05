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
public import Papers.arxiv_2011_10014.ClusteringRandCore
public import Papers.arxiv_2011_10014.ClusteringRandGeom
public import Papers.arxiv_2011_10014.DiameterApprox
public import Papers.arxiv_2011_10014.Model

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.Product
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomized `3`-Hop Separated Low-Diameter Clustering (Lemma 4.2)

Formalizes **Lemma 4.2 (`clustering:rand`)** of Salwa Faour and Fabian Kuhn,
*Approximate Bipartite Vertex Cover in the CONGEST Model* (`arXiv:2011.10014`):
for any `λ ∈ (0, 1]` and `n`-node graph `G` with nonnegative edge weights `w`, computes a `3`-hop
separated `(1, O(log n / λ))`-routable clustering (with probability `1`) in `O(log n / λ)`
randomized `O(log n)`-bit `CONGEST` rounds that is `(1 - λ)`-dense in expectation.

## Main definitions

* `Papers.arxiv_2011_10014.sampleShiftsProtocol`: 1-round local truncated-geometric shift sampler.
* `Papers.arxiv_2011_10014.mpxClusterProtocol`: `(r + 3)`-round randomized MPX clustering
  protocol composing `sampleShiftsProtocol` with `mpxDetProtocol`.

## Main results

* `Papers.arxiv_2011_10014.mpxCluster_expected_weight_ge`: exact MPX expected clustered-weight
  lower bound `(1 - 8 / M - n · ((M - 1) / M)^r) · W` on arbitrary nonnegative edge weights `w`.
* `Papers.arxiv_2011_10014.clustering_rand`: **Lemma 4.2 (`clustering:rand`)** covering both
  `λ ≤ 1 / (n + 2)` (deterministic component min-ID BFS) and `1 / (n + 2) < λ ≤ 1` (MPX).
-/

public section

namespace Papers.arxiv_2011_10014

open Cslib Cslib.Distributed.LocalGraph SimpleGraph
open scoped ENNReal

/-! ### Product-PMF Conditioning & Finite-Support Real Expectation Helpers -/

/-- Re-sampling coordinate `x` independently preserves a product PMF `PMF.pi p`. -/
private theorem pi_bind_update_eq {V R : Type*} [Fintype V] [DecidableEq V] [Finite R]
    (p : V → PMF R) (x : V) :
    (Cslib.Probability.PMF.pi p).bind (fun δ ↦ (p x).map (fun d ↦ Function.update δ x d)) =
      Cslib.Probability.PMF.pi p := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  ext δ'
  rw [PMF.bind_apply, tsum_fintype, Cslib.Probability.PMF.pi_apply]
  have hterm : ∀ δ : V → R,
      (Cslib.Probability.PMF.pi p) δ *
        ((p x).map (fun d ↦ Function.update δ x d)) δ' =
      if ∀ u : V, u ≠ x → δ u = δ' u then
        (Cslib.Probability.PMF.pi p) δ * p x (δ' x)
      else 0 := by
    intro δ
    rw [PMF.map_apply, tsum_fintype]
    by_cases hagree : ∀ u : V, u ≠ x → δ u = δ' u
    · rw [ite_eq_left hagree]
      congr 1
      rw [Finset.sum_eq_single (δ' x)]
      · have heq : δ' = Function.update δ x (δ' x) := by
          funext u
          by_cases hux : u = x
          · subst hux; simp
          · simp [Function.update, hux, hagree u hux]
        rw [ite_eq_left heq]
      · intro d _ hne
        refine ite_eq_right fun heq ↦ hne ?_
        have hx := congrFun heq x
        simp at hx
        exact hx.symm
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hagree]
      refine (congrArg ((Cslib.Probability.PMF.pi p) δ * ·) ?_).trans (mul_zero _)
      exact Finset.sum_eq_zero fun d _ ↦ ite_eq_right fun heq ↦ hagree fun u hux ↦ by
        have hu := congrFun heq u
        simp [Function.update, hux] at hu
        exact hu.symm
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hfilt : (Finset.univ.filter fun δ : V → R ↦ ∀ u : V, u ≠ x → δ u = δ' u) =
      Finset.univ.image (fun c : R ↦ Function.update δ' x c) := by
    ext δ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      refine ⟨δ x, ?_⟩
      funext u
      by_cases hux : u = x
      · subst hux; simp
      · simp [Function.update, hux, h u hux]
    · rintro ⟨c, rfl⟩ u hux
      simp [Function.update, hux]
  have hinj : Function.Injective (fun c : R ↦ Function.update δ' x c) := by
    intro c₁ c₂ h
    have hx := congrFun h x
    simpa using hx
  rw [hfilt, Finset.sum_image (fun _ _ _ _ h ↦ hinj h), ← Finset.sum_mul]
  have hprod : ∀ c : R,
      (Cslib.Probability.PMF.pi p) (Function.update δ' x c) =
        p x c * ∏ u ∈ Finset.univ.erase x, p u (δ' u) := by
    intro c
    rw [Cslib.Probability.PMF.pi_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x)]
    simp only [Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun u hu ↦ ?_
    have hux : u ≠ x := (Finset.mem_erase.1 hu).1
    simp [Function.update, hux]
  simp_rw [hprod]
  have hpx := PMF.tsum_coe (p x)
  rw [tsum_fintype] at hpx
  rw [← Finset.sum_mul, hpx, one_mul, mul_comm]
  exact Finset.mul_prod_erase Finset.univ (fun u ↦ p u (δ' u)) (Finset.mem_univ x)

/-- Conditioning inequality on a single coordinate `x` of a product PMF `PMF.pi p`. -/
private theorem pi_toOuterMeasure_le_of_update {V R : Type*} [Fintype V] [DecidableEq V]
    [Finite R] (p : V → PMF R) (x : V) (A B : Set (V → R)) (c : ℝ≥0∞)
    (hcond : ∀ δ : V → R,
      (p x).toOuterMeasure {d | Function.update δ x d ∈ A} ≤
        c * (p x).toOuterMeasure {d | Function.update δ x d ∈ B}) :
    (Cslib.Probability.PMF.pi p).toOuterMeasure A ≤
      c * (Cslib.Probability.PMF.pi p).toOuterMeasure B := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  have hexp : ∀ S : Set (V → R),
      (Cslib.Probability.PMF.pi p).toOuterMeasure S =
        ∑ δ : V → R, (Cslib.Probability.PMF.pi p) δ *
          (p x).toOuterMeasure {d | Function.update δ x d ∈ S} := by
    intro S
    conv_lhs => rw [← pi_bind_update_eq p x]
    rw [PMF.toOuterMeasure_bind_apply, tsum_fintype]
    refine Finset.sum_congr rfl fun δ _ ↦ ?_
    rw [PMF.toOuterMeasure_map_apply]
    rfl
  rw [hexp A, hexp B, Finset.mul_sum]
  refine Finset.sum_le_sum fun δ _ ↦ ?_
  calc (Cslib.Probability.PMF.pi p) δ * (p x).toOuterMeasure {d | Function.update δ x d ∈ A}
      ≤ (Cslib.Probability.PMF.pi p) δ *
          (c * (p x).toOuterMeasure {d | Function.update δ x d ∈ B}) :=
        mul_le_mul_of_nonneg_left (hcond δ) zero_le
    _ = c * ((Cslib.Probability.PMF.pi p) δ *
          (p x).toOuterMeasure {d | Function.update δ x d ∈ B}) := by ring

/-- Real expectation of `F` under a pushforward `μ.map g` from a finite type `α` equals the
finite sum `∑ a : α, (μ a).toReal * F (g a)`. -/
theorem tsum_pmf_map_toReal {α β : Type*} [Fintype α] (μ : PMF α) (g : α → β) (F : β → ℝ) :
    ∑' b : β, ((μ.map g) b).toReal * F b = ∑ a : α, (μ a).toReal * F (g a) := by
  classical
  have hsupp : Function.support (fun b : β ↦ ((μ.map g) b).toReal * F b) ⊆
      ((Finset.univ.image g : Finset β) : Set β) := by
    intro b hb
    simp only [Function.mem_support, ne_eq] at hb
    have hpos : (μ.map g) b ≠ 0 := fun h0 ↦ hb (by simp [h0])
    obtain ⟨a, _, rfl⟩ := (PMF.mem_support_map_iff g μ b).1 hpos
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨a, Finset.mem_univ a, rfl⟩)
  rw [tsum_eq_sum (s := Finset.univ.image g) fun b hb ↦ by
    by_contra hne; exact hb (Finset.mem_coe.1 (hsupp hne))]
  have hmap_toReal : ∀ b : β,
      ((μ.map g) b).toReal = ∑ a ∈ Finset.univ.filter (fun a ↦ g a = b), (μ a).toReal := by
    intro b
    rw [PMF.map_apply, tsum_fintype]
    have hsum : (∑ a : α, if b = g a then μ a else 0) =
        ∑ a ∈ Finset.univ.filter (fun a ↦ g a = b), μ a := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases h : g a = b
      · rw [ite_eq_left h.symm, ite_eq_left h]
      · rw [ite_eq_right (Ne.symm h), ite_eq_right h]
    rw [hsum, ENNReal.toReal_sum fun a _ ↦ PMF.apply_ne_top μ a]
  simp_rw [hmap_toReal, Finset.sum_mul]
  have hinner : ∀ a : α,
      (∑ b ∈ Finset.univ.image g, if g a = b then (μ a).toReal * F b else 0) =
        (μ a).toReal * F (g a) := by
    intro a
    rw [Finset.sum_eq_single (g a)]
    · simp
    · intro b _ hne; exact ite_eq_right (Ne.symm hne)
    · intro h; exact absurd (Finset.mem_image.2 ⟨a, Finset.mem_univ a, rfl⟩) h
  have hstep :
      (∑ b ∈ Finset.univ.image g, ∑ a ∈ Finset.univ.filter (fun a ↦ g a = b),
        (μ a).toReal * F b) =
      ∑ a : α, ∑ b ∈ Finset.univ.image g, if g a = b then (μ a).toReal * F b else 0 := by
    simp_rw [Finset.sum_filter]
    exact Finset.sum_comm
  rw [hstep]
  exact Finset.sum_congr rfl fun a _ ↦ hinner a

/-! ### Randomized MPX Clustering Protocol -/

/-- 1-round `B`-bit randomized `CONGEST` protocol where each vertex `u` keeps its identifier
`uid u` and independently draws a truncated geometric shift `δ u ~ geomTrunc M hM r`. -/
def sampleShiftsProtocol (B M : ℕ) (hM : 2 ≤ M) (r : ℕ) :
    RandCongestProtocol B ℕ (ℕ × Fin (r + 1)) (Fin (r + 1)) (ℕ × Fin (r + 1)) where
  init _ uid := (uid, ⟨0, Nat.succ_pos r⟩)
  sample _ _ _ := geomTrunc M hM r
  send _ _ _ _ _ := ⟨0, Nat.two_pow_pos B⟩
  recv _ _ s ρ _ := (s.1, ρ)
  output s := s

/-- Running `sampleShiftsProtocol` for `1` round produces independent `geomTrunc` shifts paired
with `uid`. -/
theorem eval_sampleShifts_run_one {V : Type} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (B M : ℕ) (hM : 2 ≤ M) (r : ℕ) (uid : V → ℕ) :
    ProbComp.eval ((sampleShiftsProtocol B M hM r).run N uid 1) =
      (Cslib.Probability.PMF.pi (fun _ : V ↦ ProbComp.eval (geomTrunc M hM r))).map
        (fun δ u ↦ (uid u, δ u)) := by
  rw [RandPortProtocol.run_eq, RandPortProtocol.states_succ, RandPortProtocol.states_zero,
    ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
  simp only [RandPortProtocol.step_eq, sampleShiftsProtocol, ProbComp.eval_bind,
    ProbComp.eval_pure, ProbComp.eval_sampleEach, PMF.map_bind]
  rw [← PMF.bind_pure_comp]
  congr 1
  funext δ
  change (PMF.pure fun u ↦ (uid u, δ u)).map (fun st u ↦ st u) = PMF.pure (fun u ↦ (uid u, δ u))
  exact PMF.map_id _

/-- Randomized `(r + 3)`-round `B`-bit `CONGEST` protocol computing a `3`-hop separated
`(1, r)`-routable MPX clustering from node identifiers `uid`. -/
def mpxClusterProtocol (B M : ℕ) (hM : 2 ≤ M) (r : ℕ) :
    RandCongestProtocol B ℕ ((ℕ × Fin (r + 1)) × MpxDetState) (Fin (r + 1) ⊕ PUnit)
      LocalClusteringOutput :=
  (sampleShiftsProtocol B M hM r).seq 1 (RandPortProtocol.ofDet (mpxDetProtocol B r))

/-- Exact output distribution of `mpxClusterProtocol` after `1 + (r + 2)` rounds. -/
theorem eval_mpxCluster_run {V : Type} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (B M : ℕ) (hM : 2 ≤ M) (r : ℕ) (uid : V → ℕ) :
    ProbComp.eval ((mpxClusterProtocol B M hM r).run N uid (1 + (r + 2))) =
      (Cslib.Probability.PMF.pi (fun _ : V ↦ ProbComp.eval (geomTrunc M hM r))).map
        (fun δ ↦ (mpxDetProtocol B r).run N (fun u ↦ (uid u, δ u)) (r + 2)) := by
  unfold mpxClusterProtocol
  rw [RandPortProtocol.eval_seq_run, eval_sampleShifts_run_one, PMF.bind_map]
  simp_rw [RandPortProtocol.eval_ofDet_run]
  change (Cslib.Probability.PMF.pi (fun _ : V ↦ ProbComp.eval (geomTrunc M hM r))).bind
      (PMF.pure ∘ fun δ ↦ (mpxDetProtocol B r).run N (fun u ↦ (uid u, δ u)) (r + 2)) = _
  rw [PMF.bind_pure_comp]

/-! ### MPX Per-Vertex & Per-Edge Unclustered Probability Analysis -/

/-- For every vertex `v`, the probability under i.i.d. `geomTrunc M hM r` shifts (`M ≥ 4`) that
`v` is stripped during MPX boundary shrinking (i.e., has a neighbor with a different `mpxWinner`)
is at most `4 / M + n · ((M - 1) / M) ^ r`. -/
theorem mpx_unclustered_prob_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    {uid : V → ℕ} (huid_inj : Function.Injective uid)
    {M : ℕ} (hM : 4 ≤ M) (r : ℕ) (v : V) :
    let μ := Cslib.Probability.PMF.pi (fun _ : V ↦ ProbComp.eval (geomTrunc M (by omega) r))
    μ.toOuterMeasure {δ | ∃ w : V, G.Adj v w ∧ mpxWinner G uid δ w ≠ mpxWinner G uid δ v} ≤
      ((4 : ℝ≥0∞) / (M : ℝ≥0∞)) +
        (Fintype.card V : ℝ≥0∞) * (((M - 1 : ℕ) : ℝ≥0∞) / (M : ℝ≥0∞)) ^ r := by
  classical
  intro μ
  let p_one : PMF (Fin (r + 1)) := ProbComp.eval (geomTrunc M (by omega) r)
  let Uncl : Set (V → Fin (r + 1)) :=
    {δ | ∃ w : V, G.Adj v w ∧ mpxWinner G uid δ w ≠ mpxWinner G uid δ v}
  let HitCap : Set (V → Fin (r + 1)) := {δ | ∃ u : V, (δ u).val = r}
  let WinAt (x : V) : Set (V → Fin (r + 1)) := {δ | mpxWinner G uid δ v = x}
  let NearTie (x : V) : Set (V → Fin (r + 1)) :=
    {δ | mpxWinner G uid δ v = x ∧ (δ x).val < r ∧
      ∃ y : V, y ≠ x ∧ G.Reachable y v ∧ mpxArrTime G δ y v ≤ mpxArrTime G δ x v + 2}
  -- Step 1: Bound `μ(HitCap) ≤ |V| * ((M - 1) / M) ^ r`.
  have hHitCap : μ.toOuterMeasure HitCap ≤
      (Fintype.card V : ℝ≥0∞) * (((M - 1 : ℕ) : ℝ≥0∞) / (M : ℝ≥0∞)) ^ r := by
    have hEq : HitCap = ⋃ u : V, {δ : V → Fin (r + 1) | (δ u).val = r} := by
      ext δ; simp [HitCap]
    rw [hEq]
    calc μ.toOuterMeasure (⋃ u : V, {δ : V → Fin (r + 1) | (δ u).val = r})
        ≤ ∑' u : V, μ.toOuterMeasure {δ : V → Fin (r + 1) | (δ u).val = r} :=
          MeasureTheory.measure_iUnion_le _
      _ = ∑ u : V, μ.toOuterMeasure {δ : V → Fin (r + 1) | (δ u).val = r} := tsum_fintype _
      _ = ∑ _u : V, (((M - 1 : ℕ) : ℝ≥0∞) / (M : ℝ≥0∞)) ^ r := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          have hpre : {δ : V → Fin (r + 1) | (δ u).val = r} =
              (fun δ : V → Fin (r + 1) ↦ δ u) ⁻¹' {⟨r, Nat.lt_succ_self r⟩} := by
            ext δ; simp [Fin.ext_iff]
          rw [hpre, ← PMF.toOuterMeasure_map_apply, Cslib.Probability.PMF.pi_map_eval,
            PMF.toOuterMeasure_apply, tsum_fintype, Finset.sum_eq_single ⟨r, Nat.lt_succ_self r⟩]
          · simp only [Set.indicator_apply, Set.mem_singleton_iff, ↓reduceIte]
            exact geomTrunc_apply_last (by omega) r
          · intro b _ hne
            exact Set.indicator_of_notMem (show b ∉ ({⟨r, Nat.lt_succ_self r⟩} : Set _) from hne) _
          · intro h; exact absurd (Finset.mem_univ _) h
      _ = (Fintype.card V : ℝ≥0∞) * (((M - 1 : ℕ) : ℝ≥0∞) / (M : ℝ≥0∞)) ^ r := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  -- Step 2: Geometric containment `Uncl ∩ HitCapᶜ ⊆ ⋃ x, NearTie x`.
  have hsub_near : Uncl ∩ HitCapᶜ ⊆ ⋃ x : V, NearTie x := by
    rintro δ ⟨⟨w, hadj, hne_win⟩, hnot_cap⟩
    refine Set.mem_iUnion.2 ⟨mpxWinner G uid δ v, rfl, ?_, ?_⟩
    · have hne_r : (δ (mpxWinner G uid δ v)).val ≠ r := fun h ↦
        hnot_cap ⟨mpxWinner G uid δ v, h⟩
      have hlt := (δ (mpxWinner G uid δ v)).isLt
      omega
    · set x := mpxWinner G uid δ v
      set y := mpxWinner G uid δ w
      have hreach_x : G.Reachable x v := (mpxWinner_spec (G := G) huid_inj δ v).1
      have hreach_y : G.Reachable y w := (mpxWinner_spec (G := G) huid_inj δ w).1
      have hreach_yv : G.Reachable y v := hreach_y.trans hadj.symm.reachable
      have hreach_xw : G.Reachable x w := hreach_x.trans hadj.reachable
      have hdyv : G.dist y v ≤ G.dist y w + 1 := by
        have h1 := dist_triangle_le hreach_y hadj.symm.reachable
        have h2 := dist_le_one_of_adj hadj.symm
        omega
      have hdxw : G.dist x w ≤ G.dist x v + 1 := by
        have h1 := dist_triangle_le hreach_x hadj.reachable
        have h2 := dist_le_one_of_adj hadj
        omega
      have hopt_w := (mpxWinner_spec (G := G) huid_inj δ w).2.2.1 x hreach_xw
      change mpxArrTime G δ y w < mpxArrTime G δ x w ∨
        (mpxArrTime G δ y w = mpxArrTime G δ x w ∧ uid y ≤ uid x) at hopt_w
      have harr_yw_le : mpxArrTime G δ y w ≤ mpxArrTime G δ x w := by
        rcases hopt_w with hlt | ⟨heq, _⟩ <;> omega
      refine ⟨y, hne_win, hreach_yv, ?_⟩
      rw [mpxArrTime_eq, mpxArrTime_eq] at harr_yw_le ⊢
      omega
  -- Step 3: Per-center conditioning `μ(NearTie x) ≤ (4 / M) * μ(WinAt x)`.
  have hnear_le : ∀ x : V,
      μ.toOuterMeasure (NearTie x) ≤ ((4 : ℝ≥0∞) / (M : ℝ≥0∞)) * μ.toOuterMeasure (WinAt x) := by
    intro x
    let S_other : Finset V := Finset.univ.filter fun z ↦ z ≠ x ∧ G.Reachable z v
    by_cases hreach_xv : G.Reachable x v
    · by_cases hne : S_other.Nonempty
      · refine pi_toOuterMeasure_le_of_update (fun _ : V ↦ p_one) x (NearTie x) (WinAt x)
          ((4 : ℝ≥0∞) / (M : ℝ≥0∞)) fun δ ↦ ?_
        -- Minimum competitor arrival time `mOther` depends only on `δ_{-x}`!
        let mOther : ℕ := (S_other.image fun z ↦ mpxArrTime G δ z v).min' (hne.image _)
        have hmOther_le : ∀ z ∈ S_other, mOther ≤ mpxArrTime G δ z v := fun z hz ↦
          Finset.min'_le _ _ (Finset.mem_image.2 ⟨z, hz, rfl⟩)
        have hmOther_ex : ∃ z ∈ S_other, mpxArrTime G δ z v = mOther := by
          have hmem := Finset.min'_mem (S_other.image fun z ↦ mpxArrTime G δ z v) (hne.image _)
          rcases Finset.mem_image.1 hmem with ⟨z, hz, heq⟩
          exact ⟨z, hz, heq⟩
        have harr_other : ∀ (d : Fin (r + 1)) (z : V), z ≠ x →
            mpxArrTime G (Function.update δ x d) z v = mpxArrTime G δ z v := by
          intro d z hzx
          rw [mpxArrTime_eq, mpxArrTime_eq]
          simp [Function.update, hzx]
        let K : ℤ := (r : ℤ) + (G.dist x v : ℤ) - (mOther : ℤ)
        have hsub_lhs :
            {d : Fin (r + 1) | Function.update δ x d ∈ NearTie x} ⊆
            {d : Fin (r + 1) | K ≤ (d.val : ℤ) ∧ (d.val : ℤ) ≤ K + 2 ∧ d.val < r} := by
          intro d hd
          rcases hd with ⟨hwin_eq, hd_lt, y, hyx, hyr, hy_near⟩
          have hd_upd : (Function.update δ x d x).val = d.val := by simp
          rw [hd_upd] at hd_lt
          have hy_mem : y ∈ S_other := Finset.mem_filter.2 ⟨Finset.mem_univ y, hyx, hyr⟩
          have hm_le_y : mOther ≤ mpxArrTime G δ y v := hmOther_le y hy_mem
          obtain ⟨z0, hz0_mem, hz0_eq⟩ := hmOther_ex
          have hz0_ne : z0 ≠ x := (Finset.mem_filter.1 hz0_mem).2.1
          have hz0_r : G.Reachable z0 v := (Finset.mem_filter.1 hz0_mem).2.2
          have hopt_x := (mpxWinner_spec (G := G) huid_inj (Function.update δ x d) v).2.2.1
            z0 hz0_r
          rw [hwin_eq] at hopt_x
          have hax_le : mpxArrTime G (Function.update δ x d) x v ≤ mOther := by
            rw [harr_other d z0 hz0_ne, hz0_eq] at hopt_x
            rcases hopt_x with hlt | ⟨heq, _⟩ <;> omega
          have hax_eq : mpxArrTime G (Function.update δ x d) x v = r - d.val + G.dist x v := by
            rw [mpxArrTime_eq]; simp
          rw [harr_other d y hyx, hax_eq] at hy_near
          rw [hax_eq] at hax_le
          have hd_le_r : d.val ≤ r := le_of_lt hd_lt
          refine ⟨?_, ?_, hd_lt⟩
          · dsimp only [K]; omega
          · dsimp only [K]; omega
        have hsub_rhs :
            {d : Fin (r + 1) | K + 1 ≤ (d.val : ℤ)} ⊆
            {d : Fin (r + 1) | Function.update δ x d ∈ WinAt x} := by
          intro d hd
          change mpxWinner G uid (Function.update δ x d) v = x
          have hd_le_r : d.val ≤ r := Nat.le_of_lt_succ d.isLt
          have hstrict : ∀ z : V, z ≠ x → G.Reachable z v →
              mpxArrTime G (Function.update δ x d) x v <
                mpxArrTime G (Function.update δ x d) z v := by
            intro z hzx hzr
            have hz_mem : z ∈ S_other := Finset.mem_filter.2 ⟨Finset.mem_univ z, hzx, hzr⟩
            have hm_le := hmOther_le z hz_mem
            rw [harr_other d z hzx]
            have hax_eq : mpxArrTime G (Function.update δ x d) x v = r - d.val + G.dist x v := by
              rw [mpxArrTime_eq]; simp
            rw [hax_eq]
            have hlt_z : ((r - d.val + G.dist x v : ℕ) : ℤ) < (mOther : ℤ) := by
              rw [Nat.cast_add, Int.ofNat_sub hd_le_r]
              have hd' : (r : ℤ) + (G.dist x v : ℤ) - (mOther : ℤ) + 1 ≤ (d.val : ℤ) := hd
              linarith
            have hlt_nat : r - d.val + G.dist x v < mOther := by exact_mod_cast hlt_z
            exact lt_of_lt_of_le hlt_nat hm_le
          by_contra hne_win
          set w := mpxWinner G uid (Function.update δ x d) v
          have hw_r : G.Reachable w v :=
            (mpxWinner_spec (G := G) huid_inj (Function.update δ x d) v).1
          have hw_opt := (mpxWinner_spec (G := G) huid_inj (Function.update δ x d) v).2.2.1
            x hreach_xv
          change mpxArrTime G (Function.update δ x d) w v <
              mpxArrTime G (Function.update δ x d) x v ∨
            (mpxArrTime G (Function.update δ x d) w v =
              mpxArrTime G (Function.update δ x d) x v ∧ uid w ≤ uid x) at hw_opt
          have hlt := hstrict w hne_win hw_r
          rcases hw_opt with h1 | ⟨h1, _⟩ <;> omega
        calc p_one.toOuterMeasure {d | Function.update δ x d ∈ NearTie x}
            ≤ p_one.toOuterMeasure {d | K ≤ (d.val : ℤ) ∧ (d.val : ℤ) ≤ K + 2 ∧ d.val < r} :=
              MeasureTheory.OuterMeasure.mono _ hsub_lhs
          _ ≤ ((4 : ℝ≥0∞) / (M : ℝ≥0∞)) * p_one.toOuterMeasure {d | K + 1 ≤ (d.val : ℤ)} :=
              geomTrunc_window_le hM r K
          _ ≤ ((4 : ℝ≥0∞) / (M : ℝ≥0∞)) *
                p_one.toOuterMeasure {d | Function.update δ x d ∈ WinAt x} :=
              mul_le_mul_of_nonneg_left (MeasureTheory.OuterMeasure.mono _ hsub_rhs) zero_le
      · -- `S_other = ∅`: no competitor `y ≠ x` is reachable from `v`, so `NearTie x = ∅`.
        have hemp : NearTie x = ∅ := by
          ext δ
          simp only [NearTie, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨_, _, y, hyx, hyr, _⟩
          exact hne ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ y, hyx, hyr⟩⟩
        rw [hemp]; simp
    · -- `¬ G.Reachable x v`: `x` can never win at `v`, so `NearTie x = ∅`.
      have hemp : NearTie x = ∅ := by
        ext δ
        simp only [NearTie, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hwin, _⟩
        exact hreach_xv (hwin ▸ (mpxWinner_spec (G := G) huid_inj δ v).1)
      rw [hemp]; simp
  -- Step 4: Sum `μ(WinAt x)` over all `x : V` (pairwise disjoint partition of `Set.univ`!).
  have hsum_win : ∑ x : V, μ.toOuterMeasure (WinAt x) = 1 := by
    have hterm : ∀ x : V, μ.toOuterMeasure (WinAt x) = ∑ δ : V → Fin (r + 1),
        (WinAt x).indicator μ δ := fun x ↦ by rw [PMF.toOuterMeasure_apply, tsum_fintype]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hinner : ∀ δ : V → Fin (r + 1),
        (∑ x : V, (WinAt x).indicator μ δ) = μ δ := by
      intro δ
      rw [Finset.sum_eq_single (mpxWinner G uid δ v)]
      · exact Set.indicator_of_mem (show δ ∈ WinAt (mpxWinner G uid δ v) from rfl) _
      · intro x _ hne
        exact Set.indicator_of_notMem (show δ ∉ WinAt x from Ne.symm hne) _
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    have h1 := PMF.tsum_coe μ
    rwa [tsum_fintype] at h1
  -- Step 5: Combine `Uncl ⊆ (Uncl ∩ HitCapᶜ) ∪ HitCap`!
  have huncl_sub : Uncl ⊆ (⋃ x : V, NearTie x) ∪ HitCap := fun δ hδ ↦ by
    by_cases hc : δ ∈ HitCap
    · exact Or.inr hc
    · exact Or.inl (hsub_near ⟨hδ, hc⟩)
  calc μ.toOuterMeasure Uncl
      ≤ μ.toOuterMeasure ((⋃ x : V, NearTie x) ∪ HitCap) :=
        MeasureTheory.OuterMeasure.mono _ huncl_sub
    _ ≤ μ.toOuterMeasure (⋃ x : V, NearTie x) + μ.toOuterMeasure HitCap :=
        MeasureTheory.measure_union_le _ _
    _ ≤ (∑' x : V, μ.toOuterMeasure (NearTie x)) + μ.toOuterMeasure HitCap :=
        add_le_add (MeasureTheory.measure_iUnion_le _) le_rfl
    _ = (∑ x : V, μ.toOuterMeasure (NearTie x)) + μ.toOuterMeasure HitCap := by
        rw [tsum_fintype]
    _ ≤ (∑ x : V, ((4 : ℝ≥0∞) / (M : ℝ≥0∞)) * μ.toOuterMeasure (WinAt x)) +
          (Fintype.card V : ℝ≥0∞) * (((M - 1 : ℕ) : ℝ≥0∞) / (M : ℝ≥0∞)) ^ r :=
        add_le_add (Finset.sum_le_sum fun x _ ↦ hnear_le x) hHitCap
    _ = ((4 : ℝ≥0∞) / (M : ℝ≥0∞)) * (∑ x : V, μ.toOuterMeasure (WinAt x)) +
          (Fintype.card V : ℝ≥0∞) * (((M - 1 : ℕ) : ℝ≥0∞) / (M : ℝ≥0∞)) ^ r := by
        rw [← Finset.mul_sum]
    _ = ((4 : ℝ≥0∞) / (M : ℝ≥0∞)) +
          (Fintype.card V : ℝ≥0∞) * (((M - 1 : ℕ) : ℝ≥0∞) / (M : ℝ≥0∞)) ^ r := by
        rw [hsum_win, mul_one]

/-- Expected clustered edge weight lower bound for `mpxClusterProtocol`: for `M ≥ 4` and any
nonnegative edge weights `w`, the expected total weight of edges with both endpoints clustered
is at least `(1 - 8 / M - 2 * n · ((M - 1) / M) ^ r) · totalEdgeWeight G w`. -/
theorem mpxCluster_expected_weight_ge {V : Type} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [G.LocallyFinite] (N : PortNumbering G)
    {n c_id B M r : ℕ} (hcard : Fintype.card V = n)
    (hB : (n + 2) ^ c_id + 1 ≤ 2 ^ B) (hB1 : 1 ≤ B) (hM : 4 ≤ M)
    {uid : V → ℕ} (huid : ValidIDs c_id uid)
    {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e) :
    let μ := ProbComp.eval ((mpxClusterProtocol B M (by omega) r).run N uid (1 + (r + 2)))
    (1 - (8 : ℝ) / (M : ℝ) - (2 * n : ℝ) * (((M - 1 : ℕ) : ℝ) / (M : ℝ)) ^ r) *
        totalEdgeWeight G w ≤
      ∑' out, (μ out).toReal * clusteredEdgeWeight G w (fun u ↦ (out u).cluster) := by
  classical
  intro μ
  let μ_δ := Cslib.Probability.PMF.pi (fun _ : V ↦ ProbComp.eval (geomTrunc M (by omega) r))
  let outOf : (V → Fin (r + 1)) → (V → LocalClusteringOutput) :=
    fun δ ↦ (mpxDetProtocol B r).run N (fun u ↦ (uid u, δ u)) (r + 2)
  have hμ_eq : μ = μ_δ.map outOf := eval_mpxCluster_run N B M (by omega) r uid
  rw [hμ_eq, tsum_pmf_map_toReal]
  -- Express `∑ δ, (μ_δ δ).toReal * clusteredEdgeWeight` as a sum over edges `e ∈ G.edgeFinset`.
  have hcl_eq : ∀ δ : V → Fin (r + 1),
      clusteredEdgeWeight G w (fun u ↦ (outOf δ u).cluster) =
        ∑ e ∈ G.edgeFinset,
          if ∀ v ∈ e, ((outOf δ v).cluster).isSome = true then w e else 0 := by
    intro δ
    rw [clusteredEdgeWeight_eq_sum, Finset.sum_filter]
  simp_rw [hcl_eq, Finset.mul_sum]
  rw [Finset.sum_comm, totalEdgeWeight_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun e he ↦ ?_
  -- Bound the probability that edge `e = s(u, v)` is clustered.
  induction e using Sym2.ind with
  | _ u v =>
    have hsum_e :
        (∑ δ : V → Fin (r + 1), (μ_δ δ).toReal *
          if ∀ x ∈ s(u, v), ((outOf δ x).cluster).isSome = true then w s(u, v) else 0) =
        (∑ δ : V → Fin (r + 1),
          if ∀ x ∈ s(u, v), ((outOf δ x).cluster).isSome = true then (μ_δ δ).toReal else 0) *
          w s(u, v) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun δ _ ↦ ?_
      split_ifs <;> ring
    rw [hsum_e]
    refine mul_le_mul_of_nonneg_right ?_ (hw s(u, v))
    -- Convert `∑_{clustered} (μ_δ δ).toReal` into `1 - (μ_δ.toOuterMeasure UnclEdge).toReal`.
    let GoodEdge : Set (V → Fin (r + 1)) :=
      {δ | ∀ x ∈ s(u, v), ((outOf δ x).cluster).isSome = true}
    let BadEdge : Set (V → Fin (r + 1)) :=
      {δ | ¬ ∀ x ∈ s(u, v), ((outOf δ x).cluster).isSome = true}
    have hsum_good :
        (∑ δ : V → Fin (r + 1),
          if ∀ x ∈ s(u, v), ((outOf δ x).cluster).isSome = true then (μ_δ δ).toReal else 0) =
        1 - (μ_δ.toOuterMeasure BadEdge).toReal := by
      have htot : (∑ δ : V → Fin (r + 1), (μ_δ δ).toReal) = 1 := by
        have h1 := PMF.tsum_coe μ_δ
        rw [tsum_fintype] at h1
        rw [← ENNReal.toReal_sum fun δ _ ↦ PMF.apply_ne_top μ_δ δ, h1, ENNReal.toReal_one]
      have hbad_eq : (μ_δ.toOuterMeasure BadEdge).toReal =
          ∑ δ : V → Fin (r + 1),
            if ¬ ∀ x ∈ s(u, v), ((outOf δ x).cluster).isSome = true then (μ_δ δ).toReal else 0 := by
        rw [PMF.toOuterMeasure_apply, tsum_fintype,
          ENNReal.toReal_sum fun δ _ ↦ by
            by_cases h : δ ∈ BadEdge
            · rw [Set.indicator_of_mem h]; exact PMF.apply_ne_top μ_δ δ
            · rw [Set.indicator_of_notMem h]; exact ENNReal.zero_ne_top]
        refine Finset.sum_congr rfl fun δ _ ↦ ?_
        by_cases h : ∀ x ∈ s(u, v), ((outOf δ x).cluster).isSome = true
        · have hnb : δ ∉ BadEdge := fun hb ↦ hb h
          rw [Set.indicator_of_notMem hnb, ite_eq_right (not_not.2 h), ENNReal.toReal_zero]
        · have hb : δ ∈ BadEdge := h
          rw [Set.indicator_of_mem hb, ite_eq_left h]
      rw [hbad_eq]
      have hadd :
          (∑ δ : V → Fin (r + 1),
            if ∀ x ∈ s(u, v), ((outOf δ x).cluster).isSome = true then (μ_δ δ).toReal else 0) +
          (∑ δ : V → Fin (r + 1),
            if ¬ ∀ x ∈ s(u, v), ((outOf δ x).cluster).isSome = true then (μ_δ δ).toReal else 0) =
          1 := by
        rw [← Finset.sum_add_distrib, ← htot]
        refine Finset.sum_congr rfl fun δ _ ↦ ?_
        by_cases h : ∀ x ∈ s(u, v), ((outOf δ x).cluster).isSome = true
        · rw [ite_eq_left h, ite_eq_right (not_not.2 h), add_zero]
        · rw [ite_eq_right h, ite_eq_left h, zero_add]
      linarith
    rw [hsum_good]
    let UnclV (z : V) : Set (V → Fin (r + 1)) :=
      {δ | ∃ w : V, G.Adj z w ∧ mpxWinner G uid δ w ≠ mpxWinner G uid δ z}
    have hbad_sub : BadEdge ⊆ UnclV u ∪ UnclV v := by
      intro δ hδ
      obtain ⟨RC, _, _, hreal, hcrit⟩ := mpxDet_spec N hcard hB hB1 huid δ
      by_contra hnot
      rw [Set.mem_union, not_or] at hnot
      apply hδ
      intro x hx
      rw [hreal.1 x, hcrit x]
      rcases Sym2.mem_iff.1 hx with rfl | rfl
      · intro w hadj
        by_contra hne; exact hnot.1 ⟨w, hadj, hne⟩
      · intro w hadj
        by_contra hne; exact hnot.2 ⟨w, hadj, hne⟩
    have hbad_enn :
        μ_δ.toOuterMeasure BadEdge ≤
          ((8 : ℝ≥0∞) / (M : ℝ≥0∞)) +
            ((2 * n : ℕ) : ℝ≥0∞) * (((M - 1 : ℕ) : ℝ≥0∞) / (M : ℝ≥0∞)) ^ r := by
      have hu := mpx_unclustered_prob_le (G := G) huid.1 hM r u
      have hv := mpx_unclustered_prob_le (G := G) huid.1 hM r v
      rw [hcard] at hu hv
      calc μ_δ.toOuterMeasure BadEdge
          ≤ μ_δ.toOuterMeasure (UnclV u ∪ UnclV v) := MeasureTheory.OuterMeasure.mono _ hbad_sub
        _ ≤ μ_δ.toOuterMeasure (UnclV u) + μ_δ.toOuterMeasure (UnclV v) :=
            MeasureTheory.measure_union_le _ _
        _ ≤ (((4 : ℝ≥0∞) / (M : ℝ≥0∞)) +
              (n : ℝ≥0∞) * (((M - 1 : ℕ) : ℝ≥0∞) / (M : ℝ≥0∞)) ^ r) +
            (((4 : ℝ≥0∞) / (M : ℝ≥0∞)) +
              (n : ℝ≥0∞) * (((M - 1 : ℕ) : ℝ≥0∞) / (M : ℝ≥0∞)) ^ r) :=
            add_le_add hu hv
        _ = ((8 : ℝ≥0∞) / (M : ℝ≥0∞)) +
              ((2 * n : ℕ) : ℝ≥0∞) * (((M - 1 : ℕ) : ℝ≥0∞) / (M : ℝ≥0∞)) ^ r := by
            push_cast
            simp only [ENNReal.div_eq_inv_mul]
            ring
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have hbad_real :
        (μ_δ.toOuterMeasure BadEdge).toReal ≤
          (8 : ℝ) / (M : ℝ) + (2 * n : ℝ) * (((M - 1 : ℕ) : ℝ) / (M : ℝ)) ^ r := by
      have hM_ne0 : (M : ℝ≥0∞) ≠ 0 := by positivity
      have hM_ne_top : (M : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top M
      have hrhs_eq :
          ((8 : ℝ≥0∞) / (M : ℝ≥0∞)) +
            ((2 * n : ℕ) : ℝ≥0∞) * (((M - 1 : ℕ) : ℝ≥0∞) / (M : ℝ≥0∞)) ^ r =
          ENNReal.ofReal
            ((8 : ℝ) / (M : ℝ) + (2 * n : ℝ) * (((M - 1 : ℕ) : ℝ) / (M : ℝ)) ^ r) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_div_of_pos hM_pos, ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
          ENNReal.ofReal_div_of_pos hM_pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
        congr 2
        push_cast; rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
          ENNReal.ofReal_natCast]
      rw [hrhs_eq] at hbad_enn
      have hne_top : ENNReal.ofReal
          ((8 : ℝ) / (M : ℝ) + (2 * n : ℝ) * (((M - 1 : ℕ) : ℝ) / (M : ℝ)) ^ r) ≠ ⊤ :=
        ENNReal.ofReal_ne_top
      have hto := ENNReal.toReal_mono hne_top hbad_enn
      rwa [ENNReal.toReal_ofReal (by positivity)] at hto
    linarith

/-! ### Lemma 4.2 (`clustering:rand`) -/

/-- Auxiliary real-cast decay inequality: `((M - 1) / M) ^ (M * K) ≤ (1 / 2) ^ K` in `ℝ`. -/
theorem geom_decay_real_le_half_pow {M : ℕ} (hM : 2 ≤ M) (K : ℕ) :
    (((M - 1 : ℕ) : ℝ) / (M : ℝ)) ^ (M * K) ≤ ((2 : ℝ)⁻¹) ^ K := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hq : (((M - 1 : ℕ) : ℝ) / (M : ℝ)) ^ (M * K) =
      (((((M - 1 : ℕ) : ℝ≥0∞) / (M : ℝ≥0∞)) ^ (M * K))).toReal := by
    have h1 : (((M - 1 : ℕ) : ℝ≥0∞) / (M : ℝ≥0∞)) =
        ENNReal.ofReal (((M - 1 : ℕ) : ℝ) / (M : ℝ)) := by
      rw [ENNReal.ofReal_div_of_pos hM_pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    rw [h1, ← ENNReal.ofReal_pow (by positivity), ENNReal.toReal_ofReal (by positivity)]
  have hhalf : ((2 : ℝ)⁻¹) ^ K = (((2 : ℝ≥0∞)⁻¹) ^ K).toReal := by
    have h1 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((2 : ℝ)⁻¹) := by
      rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
    rw [h1, ← ENNReal.ofReal_pow (by positivity), ENNReal.toReal_ofReal (by positivity)]
  rw [hq, hhalf]
  exact ENNReal.toReal_mono (ENNReal.pow_ne_top (by simp)) (geom_decay_le_half_pow hM K)

/-- **Lemma 4.2 (`clustering:rand`)** (Faour–Kuhn 2020):
For any `n > 0` and `λ ∈ (0, 1]`, there is a randomized `O(log n)`-bit `CONGEST` protocol running
in `O(log n / λ)` rounds that, on any `n`-node graph `G` with nonnegative edge weights `w`,
computes with probability `1` a `3`-hop separated `(1, O(log n / λ))`-routable clustering (with
cluster IDs `< (n + 2) ^ c_id`) that is `(1 - λ)`-dense in expectation. -/
theorem clustering_rand (n c_id : ℕ) (hn : 0 < n) (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    ∃ (B d : ℕ) (S R : Type) (_ : Finite R)
      (P : RandCongestProtocol B ℕ S R LocalClusteringOutput) (T : ℕ),
      B ≤ (c_id + 4) * Nat.clog 2 (n + 2) ∧
      0 < d ∧
      (d : ℝ) ≤ 120 * (Nat.clog 2 (n + 2) : ℝ) / lam ∧
      (T : ℝ) ≤ 124 * (Nat.clog 2 (n + 2) : ℝ) / lam ∧
      ∀ {V : Type} [Fintype V] (_hcard : Fintype.card V = n)
        (G : SimpleGraph V) [DecidableRel G.Adj] [G.LocallyFinite] (N : PortNumbering G)
        (uid : V → ℕ) (_huid : ValidIDs c_id uid)
        (w : Sym2 V → ℝ) (_hw : ∀ e, 0 ≤ w e),
        let μ := ProbComp.eval (P.run N uid T)
        (∀ out ∈ μ.support, ∃ RC : RoutableClustering G 1 d,
          IsHopSeparated G 3 RC.cluster ∧
          (∀ cid ∈ RC.clusterIds, cid < (n + 2) ^ c_id) ∧
          RealizesRoutableClustering N RC out) ∧
        (1 - lam) * totalEdgeWeight G w ≤
          ∑' out, (μ out).toReal * clusteredEdgeWeight G w (fun u ↦ (out u).cluster) := by
  have hL1 : 1 ≤ Nat.clog 2 (n + 2) := Nat.one_le_iff_ne_zero.2 fun h ↦ by
    have hpow : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog (by decide : 1 < 2) (n + 2)
    rw [h] at hpow; omega
  have hL_real : (1 : ℝ) ≤ (Nat.clog 2 (n + 2) : ℝ) := by exact_mod_cast hL1
  by_cases hsmall : lam ≤ 1 / ((n + 2 : ℕ) : ℝ)
  · -- Small-`λ` regime: exact deterministic component min-ID BFS clustering (`1`-dense!).
    have hn2_le : ((n + 2 : ℕ) : ℝ) ≤ 1 / lam := by
      have hpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
      rw [le_div_iff₀ hlam0]
      have h1 := (le_div_iff₀ hpos).1 hsmall
      linarith
    have hd_bound : (n : ℝ) ≤ 120 * (Nat.clog 2 (n + 2) : ℝ) / lam := by
      have hn_le : (n : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by push_cast; linarith
      have h1 : (1 : ℝ) / lam ≤ 120 * (Nat.clog 2 (n + 2) : ℝ) / lam := by
        rw [div_le_div_iff_of_pos_right hlam0]; linarith
      exact hn_le.trans (hn2_le.trans h1)
    have hT_bound : ((n + 1 : ℕ) : ℝ) ≤ 124 * (Nat.clog 2 (n + 2) : ℝ) / lam := by
      have hn_le : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by push_cast; linarith
      have h1 : (1 : ℝ) / lam ≤ 124 * (Nat.clog 2 (n + 2) : ℝ) / lam := by
        rw [div_le_div_iff_of_pos_right hlam0]; linarith
      exact hn_le.trans (hn2_le.trans h1)
    refine ⟨diameterApproxBandwidth n c_id, n, CompMinIdState, PUnit, inferInstance,
      RandPortProtocol.ofDet (compMinIdClusterProtocol n c_id), n + 1, le_rfl, hn,
      hd_bound, hT_bound, ?_⟩
    intro V _ hcard G _ _ N uid huid w hw
    have _ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    dsimp only
    rw [RandPortProtocol.eval_ofDet_run]
    obtain ⟨RC, hall, hsep, hcid_lt, hreal⟩ := compMinIdCluster_spec N hcard huid
    refine ⟨?_, ?_⟩
    · intro out hout
      rw [PMF.mem_support_pure_iff] at hout
      subst hout
      exact ⟨RC, hsep, hcid_lt, hreal⟩
    · set out0 := (compMinIdClusterProtocol n c_id).run N uid (n + 1)
      rw [tsum_eq_single out0 (fun b hne ↦ by simp [PMF.pure_apply_of_ne _ _ hne])]
      simp only [PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
      have hcl_all : clusteredEdgeWeight G w (fun u ↦ (out0 u).cluster) = totalEdgeWeight G w := by
        rw [clusteredEdgeWeight_eq_sum, totalEdgeWeight_eq_sum]
        congr 1
        ext e
        simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro _ v _
        rw [hreal.1 v]
        exact hall v
      rw [hcl_all]
      have hW0 : 0 ≤ totalEdgeWeight G w := Finset.sum_nonneg fun e _ ↦ hw e
      nlinarith
  · -- Main regime `1 / (n + 2) < lam ≤ 1`: MPX clustering with truncated geometric shifts.
    push Not at hsmall
    set L := Nat.clog 2 (n + 2)
    set M := max 16 (Nat.ceil (16 / lam))
    have hM16 : 16 ≤ M := le_max_left 16 _
    have hM4 : 4 ≤ M := by omega
    have hM2 : 2 ≤ M := by omega
    have hM_ge : 16 / lam ≤ (M : ℝ) :=
      (Nat.le_ceil (16 / lam)).trans (by exact_mod_cast le_max_right 16 (Nat.ceil (16 / lam)))
    have hM_le : (M : ℝ) ≤ 17 / lam := by
      have h16_le : (16 : ℝ) ≤ 16 / lam := by
        rw [le_div_iff₀ hlam0]; linarith
      have hceil_lt : (Nat.ceil (16 / lam) : ℝ) < 16 / lam + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h1_le : (1 : ℝ) ≤ 1 / lam := by rw [le_div_iff₀ hlam0]; linarith
      have hmax_le : (M : ℝ) ≤ max (16 : ℝ) (Nat.ceil (16 / lam) : ℝ) := by
        dsimp only [M]; exact_mod_cast le_rfl
      have hmax_r : max (16 : ℝ) (Nat.ceil (16 / lam) : ℝ) ≤ 17 / lam := by
        refine max_le ?_ ?_
        · rw [le_div_iff₀ hlam0]; linarith
        · have : 16 / lam + 1 ≤ 16 / lam + 1 / lam := by linarith
          have hadd : 16 / lam + 1 / lam = 17 / lam := by ring
          linarith
      exact hmax_le.trans hmax_r
    set r := 4 * M * L
    have hr_pos : 0 < r := by
      dsimp only [r]; exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hL1
    have hr_bound : (r : ℝ) ≤ 120 * (L : ℝ) / lam := by
      have h1 : (r : ℝ) = 4 * (M : ℝ) * (L : ℝ) := by dsimp only [r]; push_cast; ring
      rw [h1]
      have h2 : 4 * (M : ℝ) * (L : ℝ) ≤ 4 * (17 / lam) * (L : ℝ) := by
        have hL0 : (0 : ℝ) ≤ (L : ℝ) := by positivity
        nlinarith
      have h3 : 4 * (17 / lam) * (L : ℝ) = 68 * (L : ℝ) / lam := by ring
      have h4 : 68 * (L : ℝ) / lam ≤ 120 * (L : ℝ) / lam := by
        rw [div_le_div_iff_of_pos_right hlam0]; linarith
      linarith
    have hT_bound : ((1 + (r + 2) : ℕ) : ℝ) ≤ 124 * (L : ℝ) / lam := by
      have h1 : ((1 + (r + 2) : ℕ) : ℝ) = (r : ℝ) + 3 := by push_cast; ring
      have h3_le : (3 : ℝ) ≤ 4 * (L : ℝ) / lam := by
        rw [le_div_iff₀ hlam0]; nlinarith
      rw [h1]
      have hadd : 120 * (L : ℝ) / lam + 4 * (L : ℝ) / lam = 124 * (L : ℝ) / lam := by ring
      linarith
    set B := diameterApproxBandwidth n c_id
    have hB_fit : (n + 2) ^ c_id + 1 ≤ 2 ^ B := by
      have h1 : (n + 2) ^ c_id ≤ 2 ^ (c_id * L) := pow_le_two_pow_mul_clog n c_id
      have h2 : 2 ^ (c_id * L) * 2 ≤ 2 ^ B := by
        rw [← pow_succ]
        exact Nat.pow_le_pow_right (by decide)
          (by dsimp only [B]; rw [diameterApproxBandwidth_eq]; nlinarith)
      have hpos : 1 ≤ 2 ^ (c_id * L) := Nat.two_pow_pos _
      omega
    have hB1 : 1 ≤ B := by
      dsimp only [B]; rw [diameterApproxBandwidth_eq]
      exact Nat.mul_pos (by omega) hL1
    refine ⟨B, r, (ℕ × Fin (r + 1)) × MpxDetState, Fin (r + 1) ⊕ PUnit, inferInstance,
      mpxClusterProtocol B M hM2 r, 1 + (r + 2), le_rfl, hr_pos, hr_bound, hT_bound, ?_⟩
    intro V _ hcard G _ _ N uid huid w hw
    have _ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    dsimp only
    constructor
    · -- Probability-1 `3`-hop separated `(1, r)`-routable clustering!
      intro out hout
      rw [eval_mpxCluster_run, PMF.mem_support_map_iff] at hout
      obtain ⟨δ, _, rfl⟩ := hout
      obtain ⟨RC, hsep, hcid_lt, hreal, _⟩ := mpxDet_spec N hcard hB_fit hB1 huid δ
      exact ⟨RC, hsep, hcid_lt, hreal⟩
    · -- `(1 - lam)`-dense in expectation!
      have hexp := mpxCluster_expected_weight_ge (r := r) N hcard hB_fit hB1 hM4 huid hw
      have h8M : (8 : ℝ) / (M : ℝ) ≤ lam / 2 := by
        have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
        rw [div_le_div_iff₀ hM_pos (by norm_num : (0 : ℝ) < 2)]
        have h1 := (div_le_iff₀ hlam0).1 hM_ge
        linarith
      have hdecay : (2 * n : ℝ) * (((M - 1 : ℕ) : ℝ) / (M : ℝ)) ^ r ≤ lam / 2 := by
        have hr_eq : r = M * (4 * L) := by dsimp only [r]; ring
        rw [hr_eq]
        have hd1 := geom_decay_real_le_half_pow hM2 (4 * L)
        have h2pow : ((2 : ℝ)⁻¹) ^ (4 * L) ≤ (((n + 2 : ℕ) : ℝ) ^ 4)⁻¹ := by
          have hn2_le : ((n + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ L := by
            exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (n + 2)
          have hpow4 : ((n + 2 : ℕ) : ℝ) ^ 4 ≤ ((2 : ℝ) ^ L) ^ 4 :=
            pow_le_pow_left₀ (by positivity) hn2_le 4
          have hpow_eq : ((2 : ℝ) ^ L) ^ 4 = (2 : ℝ) ^ (4 * L) := by
            rw [← pow_mul, mul_comm]
          rw [inv_pow, inv_le_inv₀ (by positivity) (by positivity), ← hpow_eq]
          exact hpow4
        have h2n_le : (2 * n : ℝ) * (((n + 2 : ℕ) : ℝ) ^ 4)⁻¹ ≤ 1 / (2 * ((n + 2 : ℕ) : ℝ)) := by
          rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
          have hnat : 4 * n * (n + 2) ≤ (n + 2) ^ 4 := by
            have hcube : 4 * n ≤ (n + 2) ^ 3 := by
              have : (n + 2) ^ 3 = n ^ 3 + 6 * n ^ 2 + 12 * n + 8 := by ring
              nlinarith
            calc 4 * n * (n + 2) ≤ (n + 2) ^ 3 * (n + 2) := Nat.mul_le_mul_right _ hcube
              _ = (n + 2) ^ 4 := by ring
          have hR : (4 * n * (n + 2) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ 4 := by exact_mod_cast hnat
          push_cast at hR ⊢
          linarith
        have hhalf_small : 1 / (2 * ((n + 2 : ℕ) : ℝ)) ≤ lam / 2 := by
          have : 1 / (2 * ((n + 2 : ℕ) : ℝ)) = (1 / ((n + 2 : ℕ) : ℝ)) / 2 := by ring
          linarith
        calc (2 * n : ℝ) * (((M - 1 : ℕ) : ℝ) / (M : ℝ)) ^ (M * (4 * L))
            ≤ (2 * n : ℝ) * ((2 : ℝ)⁻¹) ^ (4 * L) :=
              mul_le_mul_of_nonneg_left hd1 (by positivity)
          _ ≤ (2 * n : ℝ) * (((n + 2 : ℕ) : ℝ) ^ 4)⁻¹ :=
              mul_le_mul_of_nonneg_left h2pow (by positivity)
          _ ≤ 1 / (2 * ((n + 2 : ℕ) : ℝ)) := h2n_le
          _ ≤ lam / 2 := hhalf_small
      have hW0 : 0 ≤ totalEdgeWeight G w := Finset.sum_nonneg fun e _ ↦ hw e
      have hcoeff : 1 - lam ≤
          1 - (8 : ℝ) / (M : ℝ) - (2 * n : ℝ) * (((M - 1 : ℕ) : ℝ) / (M : ℝ)) ^ r := by
        linarith
      exact (mul_le_mul_of_nonneg_right hcoeff hW0).trans hexp

end Papers.arxiv_2011_10014
