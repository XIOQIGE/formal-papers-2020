module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thiago Bergamaschi, "Simulated Quantum
   Annealing is Efficient on the Spike Hamiltonian", arXiv:2011.15094,
   https://arxiv.org/abs/2011.15094. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_15094.BinomialBounds
public import Papers.arxiv_2011_15094.Defs
public import Papers.arxiv_2011_15094.SpinCorrelations
public import Papers.arxiv_2011_15094.TransferMatrix
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spike-Time Moments: Proof of Lemma 4.2 and Refutation of Lemmas 4.3 and 4.4

This module formalizes Section 4.1 and Appendix A
of `arXiv:2011.15094`:

- `tiltedPMF_spikeTime_moment_le` and `spike_time_low_moments`: non-asymptotic and asymptotic
  proofs of **Lemma 4.2** (`\label{lowmoments}`, `main.tex:307-310`, `415-418`), establishing
  `𝔼[ST^m] ≤ (1 + ε) (L n^(η - 1/2))^m` for every fixed `m ≥ 1` and `η ∈ (0, 1)` via greedy
  separated-seed decomposition and `tiltedPMF_k_slice_spikeRegion_dist_le` (plus the companion
  bound `spike_time_low_moments_eta_zero` with constant `2` for `η = 0`).
- `spike_time_mgf_exact_identity`: the true exact MGF expansion over subsets `S ⊆ Fin L`.
- `composition_identity_false`: concrete `L = 2, m = 3` refutation of the combinatorial
  composition step at `main.tex:327-331`.
- `refute_large_spike_time_moments`: complete disproof of **Lemma 4.3** (`\label{largemomlemma}`,
  `main.tex:315-323`) showing that for every `n ≥ 4, L ≥ 2, β > 0, s ∈ [0, 1), η ≥ 0`, there
  exists `m ≥ 2 L` violating `𝔼[ST^m] ≤ m^L L^L n^(L (η - 1/2))`.
- `refute_spike_time_mgf` and `refute_spike_time_mgf_paper_regime`: complete disproofs of
  **Lemma 4.4** (`main.tex:344-346`) and the Chernoff step (`main.tex:369-371`), both for fixed
  `(n, L)` at large `λ` and along the paper's exact asymptotic choice `λ = c_λ n^α β log n`.
-/

public section

namespace Papers.arxiv_2011_15094

open scoped BigOperators Real
open Filter Topology

/-! ### Cyclic Distance, Greedy Separated Seeds, and Master Moment Bound -/

/-- Cyclic distance between two time slices on `Fin L`. -/
def cycDist {L : ℕ} (u v : Fin L) : ℕ :=
  min ((u.val + L - v.val) % L) ((v.val + L - u.val) % L)

/-- Symmetry of `cycDist`. -/
theorem cycDist_comm {L : ℕ} (u v : Fin L) : cycDist u v = cycDist v u := by
  unfold cycDist
  exact min_comm _ _

/-- `cycDist u v = 0 ↔ u = v`. -/
theorem cycDist_eq_zero_iff {L : ℕ} (u v : Fin L) : cycDist u v = 0 ↔ u = v := by
  have hL : 0 < L := lt_of_le_of_lt (Nat.zero_le _) u.isLt
  constructor
  · intro h0
    unfold cycDist at h0
    rcases min_eq_iff.mp h0 with ⟨h1, _⟩ | ⟨h2, _⟩
    · have hdiv : L ∣ (u.val + L - v.val) := Nat.dvd_of_mod_eq_zero h1
      obtain ⟨k, hk⟩ := hdiv
      have hu : u.val < L := u.isLt
      have hv : v.val < L := v.isLt
      have hk1 : k = 1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : k = 0 := by omega
          subst this; omega
        · have : 2 ≤ k := by omega
          have : 2 * L ≤ L * k := by nlinarith
          omega
      subst hk1
      ext; omega
    · have hdiv : L ∣ (v.val + L - u.val) := Nat.dvd_of_mod_eq_zero h2
      obtain ⟨k, hk⟩ := hdiv
      have hu : u.val < L := u.isLt
      have hv : v.val < L := v.isLt
      have hk1 : k = 1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : k = 0 := by omega
          subst this; omega
        · have : 2 ≤ k := by omega
          have : 2 * L ≤ L * k := by nlinarith
          omega
      subst hk1
      ext; omega
  · rintro rfl
    unfold cycDist
    simp

/-- If a strictly increasing tuple `t : Fin k → Fin L` (`k ≥ 1`) is pairwise `g0`-separated in
`cycDist` and `g0 ≤ L`, then every cyclic gap `cycGap t r` is at least `g0`. -/
theorem le_cycGap_of_pairwise_cycDist {k L g0 : ℕ} (hgL : g0 ≤ L)
    {t : Fin k → Fin L} (ht : StrictMono t)
    (hsep : ∀ i j : Fin k, i ≠ j → g0 ≤ cycDist (t i) (t j)) (r : Fin k) :
    g0 ≤ cycGap t r := by
  have hL : 0 < L := lt_of_le_of_lt (Nat.zero_le _) (t r).isLt
  rw [cycGap_eq]
  split_ifs with h
  · let r' : Fin k := ⟨r.val + 1, h⟩
    have hne : r ≠ r' := by intro heq; have := congrArg Fin.val heq; dsimp only [r'] at this; omega
    have hlt : (t r).val < (t r').val := ht (by change r.val < r.val + 1; omega)
    have hdist : g0 ≤ cycDist (t r) (t r') := hsep r r' hne
    have hmod : ((t r').val + L - (t r).val) % L = (t r').val - (t r).val := by
      have heq : (t r').val + L - (t r).val = ((t r').val - (t r).val) + L := by omega
      have hltL : (t r').val - (t r).val < L := by have := (t r').isLt; omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hltL]
    have hle : cycDist (t r) (t r') ≤ (t r').val - (t r).val := by
      unfold cycDist
      rw [← hmod]
      exact min_le_right _ _
    exact hdist.trans hle
  · let r0 : Fin k := ⟨0, lt_of_le_of_lt (Nat.zero_le _) r.isLt⟩
    by_cases hr0 : r = r0
    · have ht0 : (t r).val = (t ⟨0, lt_of_le_of_lt (Nat.zero_le _) r.isLt⟩).val :=
        congrArg (fun x ↦ (t x).val) hr0
      have hlt : (t r).val < L := (t r).isLt
      omega
    · have hlt : (t r0).val < (t r).val := ht (by
        have hne : r.val ≠ 0 := fun hz ↦ hr0 (Fin.ext hz)
        change 0 < r.val; omega)
      have hdist : g0 ≤ cycDist (t r0) (t r) := hsep r0 r (Ne.symm hr0)
      have hmod : ((t r0).val + L - (t r).val) % L = L - (t r).val + (t r0).val := by
        have hltL : (t r0).val + L - (t r).val < L := by omega
        rw [Nat.mod_eq_of_lt hltL]; omega
      have hle : cycDist (t r0) (t r) ≤ L - (t r).val + (t r0).val := by
        unfold cycDist
        rw [← hmod]
        exact min_le_left _ _
      exact hdist.trans hle

/-- At most `2 * g0` time slices lie within cyclic distance `< g0` of any given slice `u`. -/
theorem card_filter_cycDist_lt_le {L : ℕ} (u : Fin L) (g0 : ℕ) :
    (Finset.univ.filter fun v : Fin L ↦ cycDist u v < g0).card ≤ 2 * g0 := by
  have hL : 0 < L := lt_of_le_of_lt (Nat.zero_le _) u.isLt
  have hsub :
      (Finset.univ.filter fun v : Fin L ↦ cycDist u v < g0) ⊆
        (Finset.univ.filter fun v : Fin L ↦ (u.val + L - v.val) % L < g0) ∪
          (Finset.univ.filter fun v : Fin L ↦ (v.val + L - u.val) % L < g0) := by
    intro v hv
    have hv' : cycDist u v < g0 := (Finset.mem_filter.mp hv).2
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact min_lt_iff.mp hv'
  have hcard1 :
      (Finset.univ.filter fun v : Fin L ↦ (u.val + L - v.val) % L < g0).card ≤ g0 := by
    have hinj :
        Set.InjOn (fun v : Fin L ↦ (u.val + L - v.val) % L)
          ↑(Finset.univ.filter fun v : Fin L ↦ (u.val + L - v.val) % L < g0) := by
      intro v1 _ v2 _ heq
      have h1 : u.val + L - v1.val ≡ u.val + L - v2.val [MOD L] := heq
      have hv1 : v1.val < L := v1.isLt
      have hv2 : v2.val < L := v2.isLt
      have hu : u.val < L := u.isLt
      have hsub1 : (u.val + L - v1.val) + v1.val = u.val + L := by omega
      have hsub2 : (u.val + L - v2.val) + v2.val = u.val + L := by omega
      have hadd : (u.val + L - v1.val) + v2.val ≡ (u.val + L - v2.val) + v2.val [MOD L] :=
        Nat.ModEq.add_right v2.val h1
      rw [hsub2] at hadd
      have h2 : (u.val + L - v1.val) + v2.val + v1.val ≡ u.val + L + v1.val [MOD L] :=
        Nat.ModEq.add_right v1.val hadd
      have h3 : u.val + L + v2.val ≡ u.val + L + v1.val [MOD L] := by
        have hre : (u.val + L - v1.val) + v2.val + v1.val = u.val + L + v2.val := by omega
        rwa [hre] at h2
      have h4 : v2.val ≡ v1.val [MOD L] := Nat.ModEq.add_left_cancel' (u.val + L) h3
      rw [Nat.ModEq, Nat.mod_eq_of_lt hv2, Nat.mod_eq_of_lt hv1] at h4
      exact Fin.ext h4.symm
    have hmap :
        ((Finset.univ.filter fun v : Fin L ↦ (u.val + L - v.val) % L < g0).image
          (fun v : Fin L ↦ (u.val + L - v.val) % L)) ⊆ Finset.range g0 := by
      intro d hd
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hd
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hv).2
    calc (Finset.univ.filter fun v : Fin L ↦ (u.val + L - v.val) % L < g0).card
        = ((Finset.univ.filter fun v : Fin L ↦ (u.val + L - v.val) % L < g0).image
            (fun v : Fin L ↦ (u.val + L - v.val) % L)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range g0).card := Finset.card_le_card hmap
      _ = g0 := Finset.card_range g0
  have hcard2 :
      (Finset.univ.filter fun v : Fin L ↦ (v.val + L - u.val) % L < g0).card ≤ g0 := by
    have hinj :
        Set.InjOn (fun v : Fin L ↦ (v.val + L - u.val) % L)
          ↑(Finset.univ.filter fun v : Fin L ↦ (v.val + L - u.val) % L < g0) := by
      intro v1 _ v2 _ heq
      have h1 : v1.val + L - u.val ≡ v2.val + L - u.val [MOD L] := heq
      have hv1 : v1.val < L := v1.isLt
      have hv2 : v2.val < L := v2.isLt
      have hu : u.val < L := u.isLt
      have hadd : (v1.val + L - u.val) + u.val ≡ (v2.val + L - u.val) + u.val [MOD L] :=
        Nat.ModEq.add_right u.val h1
      have hre1 : (v1.val + L - u.val) + u.val = v1.val + L := by omega
      have hre2 : (v2.val + L - u.val) + u.val = v2.val + L := by omega
      rw [hre1, hre2] at hadd
      rw [Nat.ModEq, Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt hv1,
        Nat.mod_eq_of_lt hv2] at hadd
      exact Fin.ext hadd
    have hmap :
        ((Finset.univ.filter fun v : Fin L ↦ (v.val + L - u.val) % L < g0).image
          (fun v : Fin L ↦ (v.val + L - u.val) % L)) ⊆ Finset.range g0 := by
      intro d hd
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hd
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hv).2
    calc (Finset.univ.filter fun v : Fin L ↦ (v.val + L - u.val) % L < g0).card
        = ((Finset.univ.filter fun v : Fin L ↦ (v.val + L - u.val) % L < g0).image
            (fun v : Fin L ↦ (v.val + L - u.val) % L)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range g0).card := Finset.card_le_card hmap
      _ = g0 := Finset.card_range g0
  calc (Finset.univ.filter fun v : Fin L ↦ cycDist u v < g0).card
      ≤ ((Finset.univ.filter fun v : Fin L ↦ (u.val + L - v.val) % L < g0) ∪
          (Finset.univ.filter fun v : Fin L ↦ (v.val + L - u.val) % L < g0)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ.filter fun v : Fin L ↦ (u.val + L - v.val) % L < g0).card +
          (Finset.univ.filter fun v : Fin L ↦ (v.val + L - u.val) % L < g0).card :=
        Finset.card_union_le _ _
    _ ≤ g0 + g0 := Nat.add_le_add hcard1 hcard2
    _ = 2 * g0 := by omega

private def greedySeedsPrefix {m L : ℕ} (g0 : ℕ) (f : Fin m → Fin L) : ℕ → Finset (Fin m)
  | 0 => ∅
  | j + 1 =>
    let S := greedySeedsPrefix g0 f j
    if h : j < m then
      if ∀ i ∈ S, g0 ≤ cycDist (f i) (f ⟨j, h⟩) then insert ⟨j, h⟩ S else S
    else S

private def greedySeeds {m L : ℕ} (g0 : ℕ) (f : Fin m → Fin L) : Finset (Fin m) :=
  greedySeedsPrefix g0 f m

private theorem greedySeedsPrefix_lt {m L : ℕ} (g0 : ℕ) (f : Fin m → Fin L) (j : ℕ) :
    ∀ i ∈ greedySeedsPrefix g0 f j, i.val < j := by
  induction j with
  | zero => simp [greedySeedsPrefix]
  | succ j ih =>
    intro i hi
    dsimp only [greedySeedsPrefix] at hi
    split_ifs at hi with h hsep
    · rcases Finset.mem_insert.mp hi with rfl | hmem
      · simp
      · exact Nat.lt_succ_of_lt (ih i hmem)
    · exact Nat.lt_succ_of_lt (ih i hi)
    · exact Nat.lt_succ_of_lt (ih i hi)

private theorem greedySeedsPrefix_mono {m L : ℕ} (g0 : ℕ) (f : Fin m → Fin L) :
    ∀ {a b : ℕ}, a ≤ b → greedySeedsPrefix g0 f a ⊆ greedySeedsPrefix g0 f b := by
  intro a b hab
  induction hab with
  | refl => exact Finset.Subset.refl _
  | @step k _ ih =>
    refine ih.trans ?_
    intro i hi
    dsimp only [greedySeedsPrefix]
    split_ifs
    · exact Finset.mem_insert_of_mem hi
    · exact hi
    · exact hi

private theorem greedySeeds_sep {m L : ℕ} (g0 : ℕ) (f : Fin m → Fin L) :
    ∀ i ∈ greedySeeds g0 f, ∀ j ∈ greedySeeds g0 f, i ≠ j → g0 ≤ cycDist (f i) (f j) := by
  have haux : ∀ k : ℕ, ∀ i ∈ greedySeedsPrefix g0 f k, ∀ j ∈ greedySeedsPrefix g0 f k,
      i ≠ j → g0 ≤ cycDist (f i) (f j) := by
    intro k
    induction k with
    | zero => simp [greedySeedsPrefix]
    | succ k ih =>
      intro i hi j hj hij
      dsimp only [greedySeedsPrefix] at hi hj
      split_ifs at hi hj with hk hsep
      · rcases Finset.mem_insert.mp hi with rfl | hi' <;>
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact absurd rfl hij
        · rw [cycDist_comm]; exact hsep j hj'
        · exact hsep i hi'
        · exact ih i hi' j hj' hij
      · exact ih i hi j hj hij
      · exact ih i hi j hj hij
  exact haux m

private theorem greedySeeds_nonempty {m L : ℕ} (hm : 0 < m) (g0 : ℕ) (f : Fin m → Fin L) :
    (greedySeeds g0 f).Nonempty := by
  refine ⟨⟨0, hm⟩, greedySeedsPrefix_mono g0 f (by omega : 1 ≤ m) ?_⟩
  simp [greedySeedsPrefix, hm]

private theorem greedySeeds_cover {m L : ℕ} (g0 : ℕ) (f : Fin m → Fin L) (j : Fin m)
    (hj : j ∉ greedySeeds g0 f) :
    ∃ i ∈ greedySeeds g0 f, cycDist (f i) (f j) < g0 := by
  have hj_not_succ : j ∉ greedySeedsPrefix g0 f (j.val + 1) :=
    fun hmem ↦ hj (greedySeedsPrefix_mono g0 f j.isLt hmem)
  dsimp only [greedySeedsPrefix] at hj_not_succ
  simp only [j.isLt, ↓reduceDIte] at hj_not_succ
  split_ifs at hj_not_succ with hsep
  · exact absurd (Finset.mem_insert_self j _) hj_not_succ
  · push Not at hsep
    obtain ⟨i, hi, hlt⟩ := hsep
    exact ⟨i, greedySeedsPrefix_mono g0 f (by omega) hi, hlt⟩

private theorem card_fiber_greedySeeds_le {m L : ℕ} (g0 : ℕ) (A : Finset (Fin m)) :
    (Finset.univ.filter fun f : Fin m → Fin L ↦ greedySeeds g0 f = A).card ≤
      L ^ A.card * (2 * m * g0) ^ (m - A.card) := by
  let e : (Fin m → Fin L) ≃ ({a : Fin m // a ∈ A} → Fin L) × ({b : Fin m // b ∉ A} → Fin L) :=
    { toFun := fun f ↦ (fun a ↦ f a.1, fun b ↦ f b.1)
      invFun := fun ⟨g, h⟩ j ↦ if hj : j ∈ A then g ⟨j, hj⟩ else h ⟨j, hj⟩
      left_inv := fun f ↦ by funext j; dsimp only; split_ifs <;> rfl
      right_inv := fun ⟨g, h⟩ ↦ by
        ext a
        · simp [a.2]
        · simp [a.2] }
  let S := Finset.univ.filter fun f : Fin m → Fin L ↦ greedySeeds g0 f = A
  let badBall (g : {a : Fin m // a ∈ A} → Fin L) : Finset (Fin L) :=
    Finset.univ.biUnion fun a : {a : Fin m // a ∈ A} ↦
      Finset.univ.filter fun v : Fin L ↦ cycDist (g a) v < g0
  have hball_card : ∀ g : {a : Fin m // a ∈ A} → Fin L, (badBall g).card ≤ 2 * m * g0 := by
    intro g
    calc (badBall g).card
        ≤ ∑ a : {a : Fin m // a ∈ A},
            (Finset.univ.filter fun v : Fin L ↦ cycDist (g a) v < g0).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _a : {a : Fin m // a ∈ A}, (2 * g0) :=
          Finset.sum_le_sum fun a _ ↦ card_filter_cycDist_lt_le (g a) g0
      _ = A.card * (2 * g0) := by simp
      _ ≤ m * (2 * g0) := Nat.mul_le_mul_right _ (by simpa using Finset.card_le_univ A)
      _ = 2 * m * g0 := by ring
  let T : Finset (({a : Fin m // a ∈ A} → Fin L) × ({b : Fin m // b ∉ A} → Fin L)) :=
    Finset.univ.biUnion fun g : {a : Fin m // a ∈ A} → Fin L ↦
      (Fintype.piFinset fun _ : {b : Fin m // b ∉ A} ↦ badBall g).image fun h ↦ (g, h)
  have hsub : S.image e ⊆ T := by
    intro p hp
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hp
    have hEq : greedySeeds g0 f = A := (Finset.mem_filter.mp hf).2
    refine Finset.mem_biUnion.mpr ⟨fun a ↦ f a.1, Finset.mem_univ _, ?_⟩
    refine Finset.mem_image.mpr ⟨fun b ↦ f b.1, ?_, rfl⟩
    refine Fintype.mem_piFinset.mpr fun b ↦ ?_
    have hb : b.1 ∉ greedySeeds g0 f := hEq ▸ b.2
    obtain ⟨i, hi, hlt⟩ := greedySeeds_cover g0 f b.1 hb
    have hiA : i ∈ A := hEq ▸ hi
    exact Finset.mem_biUnion.mpr ⟨⟨i, hiA⟩, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
  have hcompl_card : Fintype.card {b : Fin m // b ∉ A} = m - A.card := by
    have h1 : Fintype.card {b : Fin m // b ∉ A} = (Aᶜ).card := by
      rw [← Fintype.card_coe]; exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp)
    rw [h1, Finset.card_compl, Fintype.card_fin]
  have hT_card : T.card ≤ L ^ A.card * (2 * m * g0) ^ (m - A.card) := by
    calc T.card
        ≤ ∑ g : {a : Fin m // a ∈ A} → Fin L,
            ((Fintype.piFinset fun _ : {b : Fin m // b ∉ A} ↦ badBall g).image
              fun h ↦ (g, h)).card := Finset.card_biUnion_le
      _ ≤ ∑ g : {a : Fin m // a ∈ A} → Fin L,
            (Fintype.piFinset fun _ : {b : Fin m // b ∉ A} ↦ badBall g).card :=
          Finset.sum_le_sum fun g _ ↦ Finset.card_image_le
      _ = ∑ g : {a : Fin m // a ∈ A} → Fin L, (badBall g).card ^ (m - A.card) := by
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, hcompl_card]
      _ ≤ ∑ _g : {a : Fin m // a ∈ A} → Fin L, (2 * m * g0) ^ (m - A.card) :=
          Finset.sum_le_sum fun g _ ↦ Nat.pow_le_pow_left (hball_card g) _
      _ = L ^ A.card * (2 * m * g0) ^ (m - A.card) := by
          simp [Fintype.card_fin]
  calc S.card = (S.image e).card := (Finset.card_image_of_injective S e.injective).symm
    _ ≤ T.card := Finset.card_le_card hsub
    _ ≤ L ^ A.card * (2 * m * g0) ^ (m - A.card) := hT_card

/-- **Master non-asymptotic moment bound** for `spikeTime` under `tiltedPMF`:
for all `L, m ≥ 1`, `1 ≤ g0 ≤ L`, `a, ω > 0`, and `η : ℝ`,
`𝔼[ST^m] ≤ (L * binomSpikeProb n η p_∞ + 2 m g0)^m + L^m n (2^m m r^g0 + r^L)`. -/
theorem tiltedPMF_spikeTime_moment_le {n L m g0 : ℕ} (hL : 0 < L) (hm : 0 < m)
    (hg1 : 1 ≤ g0) (hgL : g0 ≤ L) {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) (η : ℝ) :
    pmfExpect (tiltedPMF n L ha hω) (fun x ↦ (spikeTime n L η x : ℝ) ^ m) ≤
      ((L : ℝ) * binomSpikeProb n η (tmPInf a ω) + ((2 * m * g0 : ℕ) : ℝ)) ^ m +
        (L : ℝ) ^ m * (n : ℝ) *
          ((2 : ℝ) ^ m * (m : ℝ) * tmRatio a ω ^ g0 + tmRatio a ω ^ L) := by
  classical
  let μ := tiltedPMF n L ha hω
  let q := binomSpikeProb n η (tmPInf a ω)
  let r := tmRatio a ω
  have hq0 : 0 ≤ q := binomSpikeProb_nonneg (tmPInf_pos ha hω).le (tmPInf_lt_one ha hω).le
  have hr0 : 0 < r := tmRatio_pos ha hω
  have hr1 : r < 1 := tmRatio_lt_one ha hω
  -- Expand 𝔼[ST^m] = ∑_{f : Fin m → Fin L} ℙ[∀ j, x (f j) ∈ R]
  have hexpand :
      pmfExpect μ (fun x ↦ (spikeTime n L η x : ℝ) ^ m) =
        ∑ f : Fin m → Fin L, pmfProb μ {x | ∀ j : Fin m, x (f j) ∈ spikeRegion n η} := by
    rw [pmfExpect_eq_sum]
    have hpow : ∀ x : Fin L → Fin n → Bool,
        (spikeTime n L η x : ℝ) ^ m =
          ∑ f : Fin m → Fin L, if ∀ j : Fin m, x (f j) ∈ spikeRegion n η then (1 : ℝ) else 0 := by
      intro x
      rw [spikeTime_eq_sum]
      have h1 : (∑ i : Fin L, if x i ∈ spikeRegion n η then (1 : ℝ) else 0) ^ m =
          ∏ _j : Fin m, ∑ i : Fin L, if x i ∈ spikeRegion n η then (1 : ℝ) else 0 := by simp
      rw [h1, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      by_cases hf : ∀ j : Fin m, x (f j) ∈ spikeRegion n η
      · simp [hf]
      · simp only [hf, ↓reduceIte]
        push Not at hf
        obtain ⟨j0, hj0⟩ := hf
        exact Finset.prod_eq_zero (Finset.mem_univ j0) (by simp [hj0])
    simp_rw [hpow, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [pmfProb_eq_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Set.mem_ofPred_eq]
    split_ifs <;> ring
  rw [hexpand]
  -- Bound each tuple f via its greedy separated seed set A = greedySeeds g0 f
  let err : ℝ := (n : ℝ) * ((2 : ℝ) ^ m * (m : ℝ) * r ^ g0 + r ^ L)
  have htuple : ∀ f : Fin m → Fin L,
      pmfProb μ {x | ∀ j : Fin m, x (f j) ∈ spikeRegion n η} ≤
        q ^ (greedySeeds g0 f).card + err := by
    intro f
    let A := greedySeeds g0 f
    have hA_ne : A.Nonempty := greedySeeds_nonempty hm g0 f
    have hA_pos : 0 < A.card := Finset.card_pos.mpr hA_ne
    have hA_le : A.card ≤ m := by simpa using Finset.card_le_univ A
    have hinj : Set.InjOn f ↑A := by
      intro i hi j hj heq
      by_contra hne
      have hsep := greedySeeds_sep g0 f i hi j hj hne
      have h0 : cycDist (f i) (f j) = 0 := (cycDist_eq_zero_iff _ _).mpr heq
      omega
    have hcard_img : (A.image f).card = A.card := Finset.card_image_of_injOn hinj
    let emb : Fin A.card ↪o Fin L := (A.image f).orderEmbOfFin hcard_img
    let t : Fin A.card → Fin L := fun i ↦ emb i
    have ht_mono : StrictMono t := emb.strictMono
    have ht_mem : ∀ i : Fin A.card, t i ∈ A.image f := fun i ↦ Finset.orderEmbOfFin_mem _ _ i
    have ht_sep : ∀ i j : Fin A.card, i ≠ j → g0 ≤ cycDist (t i) (t j) := by
      intro i j hij
      obtain ⟨ai, hai, hfi⟩ := Finset.mem_image.mp (ht_mem i)
      obtain ⟨aj, haj, hfj⟩ := Finset.mem_image.mp (ht_mem j)
      have hne_a : ai ≠ aj := fun h ↦ hij (emb.injective (by
        change t i = t j; rw [← hfi, ← hfj, h]))
      rw [← hfi, ← hfj]
      exact greedySeeds_sep g0 f ai hai aj haj hne_a
    have hsub : {x : Fin L → Fin n → Bool | ∀ j : Fin m, x (f j) ∈ spikeRegion n η} ⊆
        {x : Fin L → Fin n → Bool | ∀ i : Fin A.card, x (t i) ∈ spikeRegion n η} := by
      intro x hx i
      obtain ⟨a, _, hfa⟩ := Finset.mem_image.mp (ht_mem i)
      rw [← hfa]; exact hx a
    have hdist := tiltedPMF_k_slice_spikeRegion_dist_le (n := n) hA_pos hL ha hω η ht_mono
    have hup := (abs_le.mp hdist).2
    have hgap_sum : ∑ i : Fin A.card, r ^ cycGap t i ≤ (A.card : ℝ) * r ^ g0 := by
      calc ∑ i : Fin A.card, r ^ cycGap t i
          ≤ ∑ _i : Fin A.card, r ^ g0 :=
            Finset.sum_le_sum fun i _ ↦
              pow_le_pow_of_le_one hr0.le hr1.le
                (le_cycGap_of_pairwise_cycDist hgL ht_mono ht_sep i)
        _ = (A.card : ℝ) * r ^ g0 := by simp [Finset.sum_const, nsmul_eq_mul]
    have h2A : (2 : ℝ) ^ A.card ≤ (2 : ℝ) ^ m :=
      pow_le_pow_right₀ (by norm_num) hA_le
    have hA_r : (A.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hA_le
    have herr_le :
        (n : ℝ) * ((2 : ℝ) ^ A.card * (∑ i : Fin A.card, r ^ cycGap t i) + r ^ L) ≤ err := by
      dsimp only [err]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
      have hmul1 : (2 : ℝ) ^ A.card * (∑ i : Fin A.card, r ^ cycGap t i) ≤
          (2 : ℝ) ^ A.card * ((A.card : ℝ) * r ^ g0) :=
        mul_le_mul_of_nonneg_left hgap_sum (by positivity)
      have hmul2 : (2 : ℝ) ^ A.card * ((A.card : ℝ) * r ^ g0) ≤
          (2 : ℝ) ^ m * ((m : ℝ) * r ^ g0) :=
        mul_le_mul h2A (mul_le_mul_of_nonneg_right hA_r (pow_nonneg hr0.le g0))
          (by positivity) (by positivity)
      linarith
    calc pmfProb μ {x | ∀ j : Fin m, x (f j) ∈ spikeRegion n η}
        ≤ pmfProb μ {x | ∀ i : Fin A.card, x (t i) ∈ spikeRegion n η} := pmfProb_mono μ hsub
      _ ≤ q ^ A.card +
            (n : ℝ) * ((2 : ℝ) ^ A.card * (∑ i : Fin A.card, r ^ cycGap t i) + r ^ L) := by
          linarith
      _ ≤ q ^ A.card + err := add_le_add_right herr_le _
  -- Group tuples by A = greedySeeds g0 f and sum using the Binomial theorem
  have hgroup :
      ∑ f : Fin m → Fin L, q ^ (greedySeeds g0 f).card =
        ∑ A : Finset (Fin m),
          ((Finset.univ.filter fun f : Fin m → Fin L ↦ greedySeeds g0 f = A).card : ℝ) *
            q ^ A.card := by
    have hbi :
        (Finset.univ : Finset (Fin m → Fin L)) =
          Finset.univ.biUnion
            (fun A : Finset (Fin m) ↦
              Finset.univ.filter fun f : Fin m → Fin L ↦ greedySeeds g0 f = A) := by
      ext f; simp
    conv_lhs => rw [hbi]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun A _ ↦ ?_
      have hcongr :
          ∑ f ∈ Finset.univ.filter (fun f : Fin m → Fin L ↦ greedySeeds g0 f = A),
              q ^ (greedySeeds g0 f).card =
            ∑ _f ∈ Finset.univ.filter (fun f : Fin m → Fin L ↦ greedySeeds g0 f = A),
              q ^ A.card :=
        Finset.sum_congr rfl fun f hf ↦ by
          rw [(Finset.mem_filter.mp hf).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    · intro A1 _ A2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro f h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
  have hbinom :
      ∑ A : Finset (Fin m),
          ((L : ℝ) ^ A.card * ((2 * m * g0 : ℕ) : ℝ) ^ (m - A.card)) * q ^ A.card =
        ((L : ℝ) * q + ((2 * m * g0 : ℕ) : ℝ)) ^ m := by
    have hprod :
        ((L : ℝ) * q + ((2 * m * g0 : ℕ) : ℝ)) ^ m =
          ∏ _j : Fin m, ((L : ℝ) * q + ((2 * m * g0 : ℕ) : ℝ)) := by simp
    rw [hprod, Finset.prod_add]
    have hpow : (Finset.univ : Finset (Fin m)).powerset = Finset.univ := by
      ext A; simp
    rw [hpow]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    have hsdiff : (Finset.univ \ A).card = m - A.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    simp only [Finset.prod_const, hsdiff, mul_pow]
    ring
  calc ∑ f : Fin m → Fin L, pmfProb μ {x | ∀ j : Fin m, x (f j) ∈ spikeRegion n η}
      ≤ ∑ f : Fin m → Fin L, (q ^ (greedySeeds g0 f).card + err) :=
        Finset.sum_le_sum fun f _ ↦ htuple f
    _ = (∑ f : Fin m → Fin L, q ^ (greedySeeds g0 f).card) + (L : ℝ) ^ m * err := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    _ ≤ (∑ A : Finset (Fin m),
          ((L : ℝ) ^ A.card * ((2 * m * g0 : ℕ) : ℝ) ^ (m - A.card)) * q ^ A.card) +
          (L : ℝ) ^ m * err := by
        rw [hgroup]
        refine add_le_add_left (Finset.sum_le_sum fun A _ ↦ ?_) _
        have hfib :
            ((Finset.univ.filter fun f : Fin m → Fin L ↦ greedySeeds g0 f = A).card : ℝ) ≤
              (L : ℝ) ^ A.card * ((2 * m * g0 : ℕ) : ℝ) ^ (m - A.card) := by
          exact_mod_cast card_fiber_greedySeeds_le g0 A
        exact mul_le_mul_of_nonneg_right hfib (pow_nonneg hq0 _)
    _ = ((L : ℝ) * q + ((2 * m * g0 : ℕ) : ℝ)) ^ m +
          (L : ℝ) ^ m * (n : ℝ) *
            ((2 : ℝ) ^ m * (m : ℝ) * r ^ g0 + r ^ L) := by
        rw [hbinom]; dsimp only [err]; ring

/-- Non-asymptotic version of Lemma 4.2 directly for `spikelessPMF`. -/
theorem spikeless_spikeTime_moment_le {n L m g0 : ℕ} (hL : 0 < L) (hm : 0 < m)
    (hg1 : 1 ≤ g0) (hgL : g0 ≤ L) {η β s : ℝ} (hβ : 0 < β) (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hβL : β ≤ (L : ℝ)) :
    pmfExpect (spikelessPMF n L hL hβ hs1) (fun x ↦ (spikeTime n L η x : ℝ) ^ m) ≤
      ((L : ℝ) * binomSpikeProb n η (tmPInf (tmField L β s) (trotterOmega L β s)) +
          ((2 * m * g0 : ℕ) : ℝ)) ^ m +
        (L : ℝ) ^ m * (n : ℝ) *
          ((2 : ℝ) ^ m * (m : ℝ) * Real.exp (-(β * (g0 : ℝ) / (8 * (L : ℝ)))) +
            Real.exp (-(β / 8))) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  rw [spikelessPMF_eq_tiltedPMF hL hβ hs1]
  refine (tiltedPMF_spikeTime_moment_le hL hm hg1 hgL
    (tmField_pos L β s) (trotterOmega_pos hL hβ hs1) η).trans ?_
  have hr0 : 0 < tmRatio (tmField L β s) (trotterOmega L β s) :=
    tmRatio_pos (tmField_pos L β s) (trotterOmega_pos hL hβ hs1)
  have hr_le : tmRatio (tmField L β s) (trotterOmega L β s) ≤ Real.exp (-(β / (8 * (L : ℝ)))) :=
    tmRatio_spikeless_le_exp hL hβ hs0 hs1 hβL
  have hrg : tmRatio (tmField L β s) (trotterOmega L β s) ^ g0 ≤
      Real.exp (-(β * (g0 : ℝ) / (8 * (L : ℝ)))) := by
    calc tmRatio (tmField L β s) (trotterOmega L β s) ^ g0
        ≤ Real.exp (-(β / (8 * (L : ℝ)))) ^ g0 := pow_le_pow_left₀ hr0.le hr_le g0
      _ = Real.exp (-(β * (g0 : ℝ) / (8 * (L : ℝ)))) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  have hrL : tmRatio (tmField L β s) (trotterOmega L β s) ^ L ≤ Real.exp (-(β / 8)) := by
    calc tmRatio (tmField L β s) (trotterOmega L β s) ^ L
        ≤ Real.exp (-(β / (8 * (L : ℝ)))) ^ L := pow_le_pow_left₀ hr0.le hr_le L
      _ = Real.exp (-(β / 8)) := by
          rw [← Real.exp_nat_mul]; congr 1; field_simp [hL_pos.ne']
  gcongr

/-! ### Asymptotic Proof of Lemma 4.2 (`\label{lowmoments}`, `main.tex:307-310`) -/

private theorem two_pow_mul_le_exp_two_mul (m : ℕ) :
    (2 : ℝ) ^ m * (m : ℝ) ≤ Real.exp ((2 * m : ℕ) : ℝ) := by
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have hme : (m : ℝ) ≤ Real.exp (m : ℝ) := by
    have := Real.add_one_le_exp (m : ℝ); linarith
  have h2m : (2 : ℝ) ^ m ≤ Real.exp (m : ℝ) := by
    calc (2 : ℝ) ^ m ≤ Real.exp 1 ^ m := pow_le_pow_left₀ (by norm_num) h2e m
      _ = Real.exp (m : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
  calc (2 : ℝ) ^ m * (m : ℝ)
      ≤ Real.exp (m : ℝ) * Real.exp (m : ℝ) :=
        mul_le_mul h2m hme (Nat.cast_nonneg m) (Real.exp_pos _).le
    _ = Real.exp ((2 * m : ℕ) : ℝ) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring

private theorem tail_exp_sum_le {n L m g0 : ℕ} {β : ℝ} (hn_pos : (0 : ℝ) < (n : ℝ))
    (hL_r : (0 : ℝ) < (L : ℝ)) (hβ : 0 < β) (hlog_pos : 0 < Real.log (n : ℝ))
    (hg0_ge : (8 * (L : ℝ) / β) * (((m : ℝ) + 3) * Real.log (n : ℝ) + ((2 * m : ℕ) : ℝ)) ≤
      (g0 : ℝ))
    (hβ_ge : 16 * ((m : ℝ) + 4) * Real.log (n : ℝ) ≤ β) :
    (2 : ℝ) ^ m * (m : ℝ) * Real.exp (-(β * (g0 : ℝ) / (8 * (L : ℝ)))) +
        Real.exp (-(β / 8)) ≤ 2 * (n : ℝ) ^ (-((m : ℝ) + 3)) := by
  let A : ℝ := ((m : ℝ) + 3) * Real.log (n : ℝ) + ((2 * m : ℕ) : ℝ)
  have hexp_g : Real.exp (-(β * (g0 : ℝ) / (8 * (L : ℝ)))) ≤ Real.exp (-A) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : A ≤ β * (g0 : ℝ) / (8 * (L : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hmul : (8 * (L : ℝ) / β) * A * β = 8 * (L : ℝ) * A := by field_simp [hβ.ne']
      nlinarith
    linarith
  have hpow_eq : Real.exp (-(((m : ℝ) + 3) * Real.log (n : ℝ))) = (n : ℝ) ^ (-((m : ℝ) + 3)) := by
    rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring
  have hterm1 : (2 : ℝ) ^ m * (m : ℝ) * Real.exp (-A) ≤ (n : ℝ) ^ (-((m : ℝ) + 3)) := by
    have hsplit : Real.exp (-A) =
        Real.exp (-(((2 * m : ℕ) : ℝ))) * Real.exp (-(((m : ℝ) + 3) * Real.log (n : ℝ))) := by
      rw [← Real.exp_add]; dsimp only [A]; congr 1; ring
    rw [hsplit, ← mul_assoc, hpow_eq]
    have hcancel : (2 : ℝ) ^ m * (m : ℝ) * Real.exp (-(((2 * m : ℕ) : ℝ))) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      exact two_pow_mul_le_exp_two_mul m
    calc (2 : ℝ) ^ m * (m : ℝ) * Real.exp (-(((2 * m : ℕ) : ℝ))) * (n : ℝ) ^ (-((m : ℝ) + 3))
        ≤ 1 * (n : ℝ) ^ (-((m : ℝ) + 3)) :=
          mul_le_mul_of_nonneg_right hcancel (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ (-((m : ℝ) + 3)) := one_mul _
  have hterm2 : Real.exp (-(β / 8)) ≤ (n : ℝ) ^ (-((m : ℝ) + 3)) := by
    rw [← hpow_eq]; refine Real.exp_le_exp.mpr ?_; linarith
  have h1 : (2 : ℝ) ^ m * (m : ℝ) * Real.exp (-(β * (g0 : ℝ) / (8 * (L : ℝ)))) ≤
      (2 : ℝ) ^ m * (m : ℝ) * Real.exp (-A) :=
    mul_le_mul_of_nonneg_left hexp_g (by positivity)
  linarith

private theorem pow_tail_cmp {n m : ℕ} {η δ0 : ℝ} (hn1 : (1 : ℝ) ≤ (n : ℝ)) (hm : 1 ≤ m)
    (hη : 0 ≤ η) (h2n : (2 : ℝ) / (n : ℝ) ≤ δ0) :
    (n : ℝ) * (2 * (n : ℝ) ^ (-((m : ℝ) + 3))) ≤ δ0 * ((n : ℝ) ^ (η - 1 / 2)) ^ m := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hpow_m : ((n : ℝ) ^ (η - 1 / 2)) ^ m = (n : ℝ) ^ ((m : ℝ) * (η - 1 / 2)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; ring
  have hneg_le : (n : ℝ) ^ (-((m : ℝ) + 2)) ≤ (n : ℝ) ^ ((m : ℝ) * (η - 1 / 2) - 1) := by
    refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith only [hm1, hη]
  have hident1 : (n : ℝ) * (2 * (n : ℝ) ^ (-((m : ℝ) + 3))) =
      2 * (n : ℝ) ^ (-((m : ℝ) + 2)) := by
    have h1 : (n : ℝ) * (n : ℝ) ^ (-((m : ℝ) + 3)) = (n : ℝ) ^ (-((m : ℝ) + 2)) := by
      calc (n : ℝ) * (n : ℝ) ^ (-((m : ℝ) + 3))
          = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-((m : ℝ) + 3)) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ (1 + -((m : ℝ) + 3)) := (Real.rpow_add hn_pos _ _).symm
        _ = (n : ℝ) ^ (-((m : ℝ) + 2)) := by congr 1; ring
    linarith only [h1]
  have hident2 : 2 * (n : ℝ) ^ ((m : ℝ) * (η - 1 / 2) - 1) =
      ((2 : ℝ) / (n : ℝ)) * ((n : ℝ) ^ (η - 1 / 2)) ^ m := by
    rw [hpow_m, Real.rpow_sub hn_pos, Real.rpow_one]; ring
  calc (n : ℝ) * (2 * (n : ℝ) ^ (-((m : ℝ) + 3)))
      = 2 * (n : ℝ) ^ (-((m : ℝ) + 2)) := hident1
    _ ≤ 2 * (n : ℝ) ^ ((m : ℝ) * (η - 1 / 2) - 1) := by linarith only [hneg_le]
    _ = ((2 : ℝ) / (n : ℝ)) * ((n : ℝ) ^ (η - 1 / 2)) ^ m := hident2
    _ ≤ δ0 * ((n : ℝ) ^ (η - 1 / 2)) ^ m := mul_le_mul_of_nonneg_right h2n (by positivity)

/-- **Lemma 4.2 (`\label{lowmoments}`, `main.tex:307-310`, Appendix A `main.tex:415-418`)**:
For every fixed `m ≥ 1`, `η ∈ (0, 1)`, and sequences `(L n, β n, s n)` with `β n ≤ L n` and
`β n / (max (n^(1/2 - η)) 1 * log n) → +∞`, we have
`𝔼[ST^m]_{\tilde{\pi}} ≤ (1 + ε) (L n * n^(η - 1/2))^m` eventually for every `ε > 0`. -/
theorem spike_time_low_moments {m : ℕ} (hm : 1 ≤ m) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    {L : ℕ → ℕ} {β s : ℕ → ℝ}
    (hL_pos : ∀ n, 0 < L n) (hβ_pos : ∀ n, 0 < β n)
    (hs0 : ∀ n, 0 ≤ s n) (hs1 : ∀ n, s n < 1)
    (hβL : ∀ᶠ n in atTop, β n ≤ (L n : ℝ))
    (hβ_gap : Tendsto (fun n : ℕ ↦ β n / ((n : ℝ) ^ (1 / 2 - η) * Real.log (n : ℝ))) atTop atTop)
    (hβ_log : Tendsto (fun n : ℕ ↦ β n / Real.log (n : ℝ)) atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      pmfExpect (spikelessPMF n (L n) (hL_pos n) (hβ_pos n) (hs1 n))
          (fun x ↦ (spikeTime n (L n) η x : ℝ) ^ m) ≤
        (1 + ε) * ((L n : ℝ) * (n : ℝ) ^ (η - 1 / 2)) ^ m := by
  -- Pick δ > 0 so that (1 + δ)^m + δ ≤ 1 + ε.
  have hcont : ContinuousAt (fun x : ℝ ↦ (1 + x) ^ m + x) 0 := by fun_prop
  have hlim0 : Tendsto (fun x : ℝ ↦ (1 + x) ^ m + x) (𝓝 0) (𝓝 1) := by
    simpa using hcont.tendsto
  have hmem : Set.Iio (1 + ε) ∈ 𝓝 (1 : ℝ) := Iio_mem_nhds (by linarith)
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := Metric.eventually_nhds_iff.mp (hlim0.eventually hmem)
  let δ0 : ℝ := min (δ / 2) (1 / 2)
  have hδ0_pos : 0 < δ0 := lt_min (half_pos hδ_pos) (by norm_num)
  have hδ0_bound : (1 + δ0) ^ m + δ0 ≤ 1 + ε := by
    have hdist : dist δ0 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ0_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
    exact (hδ_lt hdist).le
  -- Asymptotic thresholds in n
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hnat
  have hpow_eta : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ η) atTop atTop :=
    (tendsto_rpow_atTop hη0).comp hnat
  have hpow_1m : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - η)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hη1)).comp hnat
  have hpow_neg : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop zero_lt_one).comp hnat
  have h1 : ∀ᶠ n : ℕ in atTop, 200 ≤ n := eventually_ge_atTop 200
  have h2 : ∀ᶠ n : ℕ in atTop, (14 : ℝ) ≤ (n : ℝ) ^ η :=
    hpow_eta.eventually (eventually_ge_atTop 14)
  have h3 : ∀ᶠ n : ℕ in atTop, (100 : ℝ) ≤ (n : ℝ) ^ (1 - η) :=
    hpow_1m.eventually (eventually_ge_atTop 100)
  have h4 : ∀ᶠ n : ℕ in atTop, (2 * m + 1 : ℝ) ≤ Real.log (n : ℝ) :=
    hlog_top.eventually (eventually_ge_atTop (2 * m + 1 : ℝ))
  have h5 : ∀ᶠ n : ℕ in atTop, (2 : ℝ) / (n : ℝ) ≤ δ0 := by
    have hinv : Tendsto (fun n : ℕ ↦ (2 : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      have := tendsto_const_nhds (x := (2 : ℝ)).div_atTop hnat
      exact this
    exact hinv.eventually (Iic_mem_nhds hδ0_pos)
  let Cgap : ℝ := (32 * (m : ℝ) * ((m : ℝ) + 4)) / δ0 + 16 * ((m : ℝ) + 4)
  have h6 : ∀ᶠ n : ℕ in atTop,
      Cgap ≤ β n / ((n : ℝ) ^ (1 / 2 - η) * Real.log (n : ℝ)) :=
    hβ_gap.eventually (eventually_ge_atTop Cgap)
  have h7 : ∀ᶠ n : ℕ in atTop,
      (16 * ((m : ℝ) + 4) : ℝ) ≤ β n / Real.log (n : ℝ) :=
    hβ_log.eventually (eventually_ge_atTop (16 * ((m : ℝ) + 4) : ℝ))
  filter_upwards [hβL, h1, h2, h3, h4, h5, h6, h7] with n hβLn hn200 h14 h100 hlog h2n hgap hlogβ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
  have hL_r : (0 : ℝ) < (L n : ℝ) := Nat.cast_pos.mpr (hL_pos n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hwin : (n : ℝ) ^ η ≤ (n : ℝ) / 100 := by
    have hmul : (n : ℝ) ^ η * (n : ℝ) ^ (1 - η) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; simp
    have hpow_pos : 0 < (n : ℝ) ^ η := Real.rpow_pos_of_pos hn_pos η
    nlinarith
  -- Choose separation threshold g0 = ⌈(8 L / β) * ((m + 3) log n + 2 m)⌉
  let A : ℝ := ((m : ℝ) + 3) * Real.log (n : ℝ) + ((2 * m : ℕ) : ℝ)
  have hA_le : A ≤ ((m : ℝ) + 4) * Real.log (n : ℝ) := by
    dsimp only [A]; push_cast; linarith
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  let gReal : ℝ := (8 * (L n : ℝ) / β n) * A
  have hgReal_pos : 0 < gReal := by
    dsimp only [gReal]; have := hβ_pos n; positivity
  let g0 : ℕ := Nat.ceil gReal
  have hg0_ge : gReal ≤ (g0 : ℝ) := Nat.le_ceil gReal
  have hg0_lt : (g0 : ℝ) < gReal + 1 := Nat.ceil_lt_add_one hgReal_pos.le
  have hg0_1 : 1 ≤ g0 := Nat.one_le_iff_ne_zero.mpr fun hz ↦ by
    have h0 : (g0 : ℝ) = 0 := by exact_mod_cast hz
    linarith
  have hβ_ge_16 : 16 * ((m : ℝ) + 4) * Real.log (n : ℝ) ≤ β n := by
    rwa [le_div_iff₀ hlog_pos] at hlogβ
  have hgReal_half : gReal ≤ (L n : ℝ) / 2 := by
    dsimp only [gReal]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (hβ_pos n) (by norm_num)]
    have h16A : 16 * A ≤ β n := by nlinarith
    nlinarith
  have hg0_le : g0 ≤ L n := by
    have hLn_ge2 : (2 : ℝ) ≤ (L n : ℝ) := by
      have hβ2 : (2 : ℝ) ≤ β n := by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        nlinarith
      linarith
    have : (g0 : ℝ) ≤ (L n : ℝ) := by linarith
    exact_mod_cast this
  -- Apply the non-asymptotic moment bound
  have hmain := spikeless_spikeTime_moment_le (n := n) (hL_pos n) (by omega : 0 < m) hg0_1 hg0_le
    (hβ_pos n) (hs0 n) (hs1 n) hβLn (η := η)
  -- Bound q = binomSpikeProb n η p_∞ ≤ n^(η - 1/2)
  have hp_pos :=
    tmPInf_pos (tmField_pos (L n) (β n) (s n)) (trotterOmega_pos (hL_pos n) (hβ_pos n) (hs1 n))
  have hp_lt1 :=
    tmPInf_lt_one (tmField_pos (L n) (β n) (s n)) (trotterOmega_pos (hL_pos n) (hβ_pos n) (hs1 n))
  have hq_le :
      binomSpikeProb n η (tmPInf (tmField (L n) (β n) (s n)) (trotterOmega (L n) (β n) (s n))) ≤
        (n : ℝ) ^ (η - 1 / 2) :=
    binomSpikeProb_le_rpow hn200 hwin h14 hp_pos.le hp_lt1.le
  -- Bound 2 m g0 ≤ δ0 * L * n^(η - 1/2)
  have hrpow_inv : (n : ℝ) ^ (1 / 2 - η) * (n : ℝ) ^ (η - 1 / 2) = 1 := by
    rw [← Real.rpow_add hn_pos]; norm_num
  have h2mg_le : ((2 * m * g0 : ℕ) : ℝ) ≤ δ0 * ((L n : ℝ) * (n : ℝ) ^ (η - 1 / 2)) := by
    have hg0_le2 : (g0 : ℝ) ≤ 2 * gReal := by
      have h1 : 1 ≤ gReal := by
        dsimp only [gReal]
        have hLβ : 1 ≤ (L n : ℝ) / β n := (one_le_div (hβ_pos n)).mpr hβLn
        have hA1 : 1 ≤ A := by
          dsimp only [A]
          have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          push_cast
          nlinarith only [hm1, hlog_pos]
        have : (8 * (L n : ℝ) / β n) * A = 8 * ((L n : ℝ) / β n) * A := by ring
        rw [this]; nlinarith
      linarith
    have hβ_ge_gap : Cgap * ((n : ℝ) ^ (1 / 2 - η) * Real.log (n : ℝ)) ≤ β n := by
      have hden : 0 < (n : ℝ) ^ (1 / 2 - η) * Real.log (n : ℝ) :=
        mul_pos (Real.rpow_pos_of_pos hn_pos _) hlog_pos
      rwa [le_div_iff₀ hden] at hgap
    have hCgap_ge : (32 * (m : ℝ) * ((m : ℝ) + 4)) / δ0 ≤ Cgap := by
      dsimp only [Cgap]; linarith [show (0 : ℝ) ≤ 16 * ((m : ℝ) + 4) by positivity]
    have h2m_g : ((2 * m * g0 : ℕ) : ℝ) ≤
        32 * (m : ℝ) * (L n : ℝ) * (((m : ℝ) + 4) * Real.log (n : ℝ)) / β n := by
      push_cast
      have h1 : 2 * (m : ℝ) * (g0 : ℝ) ≤ 2 * (m : ℝ) * (2 * gReal) := by nlinarith
      have h2 : 2 * (m : ℝ) * (2 * gReal) = 32 * (m : ℝ) * (L n : ℝ) * A / β n := by
        dsimp only [gReal]; ring
      have h3 : 32 * (m : ℝ) * (L n : ℝ) * A / β n ≤
          32 * (m : ℝ) * (L n : ℝ) * (((m : ℝ) + 4) * Real.log (n : ℝ)) / β n :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hA_le (by positivity)) (hβ_pos n).le
      linarith
    refine h2m_g.trans ?_
    rw [div_le_iff₀ (hβ_pos n)]
    have hstep1 :
        (32 * (m : ℝ) * ((m : ℝ) + 4) / δ0) * ((n : ℝ) ^ (1 / 2 - η) * Real.log (n : ℝ)) ≤ β n :=
      le_trans (mul_le_mul_of_nonneg_right hCgap_ge (by positivity)) hβ_ge_gap
    have hstep2 :
        32 * (m : ℝ) * ((m : ℝ) + 4) * Real.log (n : ℝ) ≤
          δ0 * (n : ℝ) ^ (η - 1 / 2) * β n := by
      have hmul := mul_le_mul_of_nonneg_left hstep1
        (mul_nonneg hδ0_pos.le (Real.rpow_pos_of_pos hn_pos (η - 1 / 2)).le)
      have hlhs_eq :
          δ0 * (n : ℝ) ^ (η - 1 / 2) *
            ((32 * (m : ℝ) * ((m : ℝ) + 4) / δ0) * ((n : ℝ) ^ (1 / 2 - η) * Real.log (n : ℝ))) =
          32 * (m : ℝ) * ((m : ℝ) + 4) * Real.log (n : ℝ) := by
        calc δ0 * (n : ℝ) ^ (η - 1 / 2) *
              ((32 * (m : ℝ) * ((m : ℝ) + 4) / δ0) * ((n : ℝ) ^ (1 / 2 - η) * Real.log (n : ℝ)))
            = (δ0 / δ0) * ((n : ℝ) ^ (1 / 2 - η) * (n : ℝ) ^ (η - 1 / 2)) *
                (32 * (m : ℝ) * ((m : ℝ) + 4) * Real.log (n : ℝ)) := by ring
          _ = 32 * (m : ℝ) * ((m : ℝ) + 4) * Real.log (n : ℝ) := by
              rw [div_self hδ0_pos.ne', hrpow_inv, one_mul, one_mul]
      linarith only [hmul, hlhs_eq]
    have hmulL := mul_le_mul_of_nonneg_left hstep2 hL_r.le
    linarith only [hmulL]
  -- Bound the tail error term ≤ δ0 * (L * n^(η - 1/2))^m
  have htail_le :
      (L n : ℝ) ^ m * (n : ℝ) *
          ((2 : ℝ) ^ m * (m : ℝ) * Real.exp (-(β n * (g0 : ℝ) / (8 * (L n : ℝ)))) +
            Real.exp (-(β n / 8))) ≤
        δ0 * ((L n : ℝ) * (n : ℝ) ^ (η - 1 / 2)) ^ m := by
    have hsum_terms :
        (2 : ℝ) ^ m * (m : ℝ) * Real.exp (-(β n * (g0 : ℝ) / (8 * (L n : ℝ)))) +
            Real.exp (-(β n / 8)) ≤ 2 * (n : ℝ) ^ (-((m : ℝ) + 3)) :=
      tail_exp_sum_le hn_pos hL_r (hβ_pos n) hlog_pos hg0_ge hβ_ge_16
    have hpow_cmp : (n : ℝ) * (2 * (n : ℝ) ^ (-((m : ℝ) + 3))) ≤
        δ0 * ((n : ℝ) ^ (η - 1 / 2)) ^ m :=
      pow_tail_cmp (by linarith only [hn_ge2]) hm hη0.le h2n
    rw [mul_pow]
    calc (L n : ℝ) ^ m * (n : ℝ) *
            ((2 : ℝ) ^ m * (m : ℝ) * Real.exp (-(β n * (g0 : ℝ) / (8 * (L n : ℝ)))) +
              Real.exp (-(β n / 8)))
        ≤ (L n : ℝ) ^ m * (n : ℝ) * (2 * (n : ℝ) ^ (-((m : ℝ) + 3))) :=
          mul_le_mul_of_nonneg_left hsum_terms (by positivity)
      _ = (L n : ℝ) ^ m * ((n : ℝ) * (2 * (n : ℝ) ^ (-((m : ℝ) + 3)))) := by ring
      _ ≤ (L n : ℝ) ^ m * (δ0 * ((n : ℝ) ^ (η - 1 / 2)) ^ m) :=
          mul_le_mul_of_nonneg_left hpow_cmp (by positivity)
      _ = δ0 * ((L n : ℝ) ^ m * ((n : ℝ) ^ (η - 1 / 2)) ^ m) := by ring
  -- Combine main term + tail term
  have hbase_le :
      (L n : ℝ) * binomSpikeProb n η (tmPInf (tmField (L n) (β n) (s n))
          (trotterOmega (L n) (β n) (s n))) + ((2 * m * g0 : ℕ) : ℝ) ≤
        (1 + δ0) * ((L n : ℝ) * (n : ℝ) ^ (η - 1 / 2)) := by
    have h1 : (L n : ℝ) * binomSpikeProb n η (tmPInf (tmField (L n) (β n) (s n))
          (trotterOmega (L n) (β n) (s n))) ≤ (L n : ℝ) * (n : ℝ) ^ (η - 1 / 2) :=
      mul_le_mul_of_nonneg_left hq_le hL_r.le
    linarith
  have hbase_nonneg :
      0 ≤ (L n : ℝ) * binomSpikeProb n η (tmPInf (tmField (L n) (β n) (s n))
          (trotterOmega (L n) (β n) (s n))) + ((2 * m * g0 : ℕ) : ℝ) := by
    have hq0 := binomSpikeProb_nonneg hp_pos.le hp_lt1.le (n := n) (η := η)
    positivity
  have hpow_main :
      ((L n : ℝ) * binomSpikeProb n η (tmPInf (tmField (L n) (β n) (s n))
          (trotterOmega (L n) (β n) (s n))) + ((2 * m * g0 : ℕ) : ℝ)) ^ m ≤
        (1 + δ0) ^ m * ((L n : ℝ) * (n : ℝ) ^ (η - 1 / 2)) ^ m := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hbase_nonneg hbase_le m
  calc pmfExpect (spikelessPMF n (L n) (hL_pos n) (hβ_pos n) (hs1 n))
        (fun x ↦ (spikeTime n (L n) η x : ℝ) ^ m)
      ≤ ((L n : ℝ) * binomSpikeProb n η (tmPInf (tmField (L n) (β n) (s n))
            (trotterOmega (L n) (β n) (s n))) + ((2 * m * g0 : ℕ) : ℝ)) ^ m +
          (L n : ℝ) ^ m * (n : ℝ) *
            ((2 : ℝ) ^ m * (m : ℝ) * Real.exp (-(β n * (g0 : ℝ) / (8 * (L n : ℝ)))) +
              Real.exp (-(β n / 8))) := hmain
    _ ≤ (1 + δ0) ^ m * ((L n : ℝ) * (n : ℝ) ^ (η - 1 / 2)) ^ m +
          δ0 * ((L n : ℝ) * (n : ℝ) ^ (η - 1 / 2)) ^ m := add_le_add hpow_main htail_le
    _ = ((1 + δ0) ^ m + δ0) * ((L n : ℝ) * (n : ℝ) ^ (η - 1 / 2)) ^ m := by ring
    _ ≤ (1 + ε) * ((L n : ℝ) * (n : ℝ) ^ (η - 1 / 2)) ^ m :=
        mul_le_mul_of_nonneg_right hδ0_bound (by positivity)

/-- Companion bound for the boundary case `η = 0`: when `η = 0`, `spikeRegion n 0` can contain
two Hamming weights (`n ≡ 2 (mod 4)`), giving leading constant `2` rather than `1`. -/
theorem spike_time_low_moments_eta_zero {m : ℕ} (hm : 1 ≤ m)
    {L : ℕ → ℕ} {β s : ℕ → ℝ}
    (hL_pos : ∀ n, 0 < L n) (hβ_pos : ∀ n, 0 < β n)
    (hs0 : ∀ n, 0 ≤ s n) (hs1 : ∀ n, s n < 1)
    (hβL : ∀ᶠ n in atTop, β n ≤ (L n : ℝ))
    (hβ_gap : Tendsto (fun n : ℕ ↦ β n / (Real.sqrt (n : ℝ) * Real.log (n : ℝ))) atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      pmfExpect (spikelessPMF n (L n) (hL_pos n) (hβ_pos n) (hs1 n))
          (fun x ↦ (spikeTime n (L n) 0 x : ℝ) ^ m) ≤
        (1 + ε) * (2 * (L n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) ^ m := by
  have hcont : ContinuousAt (fun x : ℝ ↦ (1 + x) ^ m + x) 0 := by fun_prop
  have hlim0 : Tendsto (fun x : ℝ ↦ (1 + x) ^ m + x) (𝓝 0) (𝓝 1) := by
    simpa using hcont.tendsto
  obtain ⟨δ, hδ_pos, hδ_lt⟩ :=
    Metric.eventually_nhds_iff.mp (hlim0.eventually (Iio_mem_nhds (by linarith : (1 : ℝ) < 1 + ε)))
  let δ0 : ℝ := min (δ / 2) (1 / 2)
  have hδ0_pos : 0 < δ0 := lt_min (half_pos hδ_pos) (by norm_num)
  have hδ0_bound : (1 + δ0) ^ m + δ0 ≤ 1 + ε := by
    have hdist : dist δ0 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ0_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
    exact (hδ_lt hdist).le
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hnat
  have h1 : ∀ᶠ n : ℕ in atTop, 200 ≤ n := eventually_ge_atTop 200
  have h4 : ∀ᶠ n : ℕ in atTop, (2 * m + 1 : ℝ) ≤ Real.log (n : ℝ) :=
    hlog_top.eventually (eventually_ge_atTop (2 * m + 1 : ℝ))
  have h5 : ∀ᶠ n : ℕ in atTop, (2 : ℝ) / (n : ℝ) ≤ δ0 := by
    exact (tendsto_const_nhds (x := (2 : ℝ)).div_atTop hnat).eventually (Iic_mem_nhds hδ0_pos)
  let Cgap : ℝ := (16 * (m : ℝ) * ((m : ℝ) + 4)) / δ0 + 16 * ((m : ℝ) + 4)
  have h6 : ∀ᶠ n : ℕ in atTop,
      Cgap ≤ β n / (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) :=
    hβ_gap.eventually (eventually_ge_atTop Cgap)
  filter_upwards [hβL, h1, h4, h5, h6] with n hβLn hn200 hlog h2n hgap
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsqn_ge1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hn_pos.le]; norm_num; exact_mod_cast (by omega : 1 ≤ n)
  have hL_r : (0 : ℝ) < (L n : ℝ) := Nat.cast_pos.mpr (hL_pos n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hwin : (n : ℝ) ^ (0 : ℝ) ≤ (n : ℝ) / 100 := by
    rw [Real.rpow_zero]
    have h200 : (200 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn200
    linarith
  let A : ℝ := ((m : ℝ) + 3) * Real.log (n : ℝ) + ((2 * m : ℕ) : ℝ)
  have hA_le : A ≤ ((m : ℝ) + 4) * Real.log (n : ℝ) := by
    dsimp only [A]; push_cast; linarith
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  let gReal : ℝ := (8 * (L n : ℝ) / β n) * A
  have hgReal_pos : 0 < gReal := by
    dsimp only [gReal]; have := hβ_pos n; positivity
  let g0 : ℕ := Nat.ceil gReal
  have hg0_ge : gReal ≤ (g0 : ℝ) := Nat.le_ceil gReal
  have hg0_lt : (g0 : ℝ) < gReal + 1 := Nat.ceil_lt_add_one hgReal_pos.le
  have hg0_1 : 1 ≤ g0 := Nat.one_le_iff_ne_zero.mpr fun hz ↦ by
    have h0 : (g0 : ℝ) = 0 := by exact_mod_cast hz
    linarith
  have hβ_ge_gap : Cgap * (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) ≤ β n := by
    rwa [le_div_iff₀ (mul_pos (Real.sqrt_pos.mpr hn_pos) hlog_pos)] at hgap
  have hβ_ge_16 : 16 * ((m : ℝ) + 4) * Real.log (n : ℝ) ≤ β n := by
    have hC16 : 16 * ((m : ℝ) + 4) ≤ Cgap := by
      dsimp only [Cgap]
      linarith [show (0 : ℝ) ≤ (16 * (m : ℝ) * ((m : ℝ) + 4)) / δ0 by positivity]
    nlinarith [mul_le_mul hC16 hsqn_ge1 zero_le_one (by positivity : (0 : ℝ) ≤ Cgap)]
  have hgReal_half : gReal ≤ (L n : ℝ) / 2 := by
    dsimp only [gReal]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (hβ_pos n) (by norm_num)]
    have h16A : 16 * A ≤ β n := by nlinarith
    nlinarith
  have hg0_le : g0 ≤ L n := by
    have hLn_ge2 : (2 : ℝ) ≤ (L n : ℝ) := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith [show (2 : ℝ) ≤ β n by nlinarith]
    have : (g0 : ℝ) ≤ (L n : ℝ) := by linarith
    exact_mod_cast this
  have hmain := spikeless_spikeTime_moment_le (n := n) (hL_pos n) (by omega : 0 < m) hg0_1 hg0_le
    (hβ_pos n) (hs0 n) (hs1 n) hβLn (η := 0)
  have hp_pos :=
    tmPInf_pos (tmField_pos (L n) (β n) (s n)) (trotterOmega_pos (hL_pos n) (hβ_pos n) (hs1 n))
  have hp_lt1 :=
    tmPInf_lt_one (tmField_pos (L n) (β n) (s n)) (trotterOmega_pos (hL_pos n) (hβ_pos n) (hs1 n))
  have hq_le :
      binomSpikeProb n 0 (tmPInf (tmField (L n) (β n) (s n)) (trotterOmega (L n) (β n) (s n))) ≤
        2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    refine (binomSpikeProb_le_of_window hn200 hwin hp_pos.le hp_lt1.le).trans ?_
    rw [Real.rpow_zero, Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow]
    have h1 :
        (1 + 1 : ℝ) * (93 / 100 / Real.sqrt (n : ℝ)) = (186 / 100 : ℝ) / Real.sqrt (n : ℝ) := by
      ring
    rw [h1, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
  have hsq_inv : Real.sqrt (n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos]; norm_num
  have h2mg_le : ((2 * m * g0 : ℕ) : ℝ) ≤ δ0 * (2 * (L n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
    have hg0_le2 : (g0 : ℝ) ≤ 2 * gReal := by
      have h1 : 1 ≤ gReal := by
        dsimp only [gReal]
        have hLβ : 1 ≤ (L n : ℝ) / β n := (one_le_div (hβ_pos n)).mpr hβLn
        have hA1 : 1 ≤ A := by
          dsimp only [A]
          have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          push_cast
          nlinarith only [hm1, hlog_pos]
        have : (8 * (L n : ℝ) / β n) * A = 8 * ((L n : ℝ) / β n) * A := by ring
        rw [this]; nlinarith
      linarith
    have h2m_g : ((2 * m * g0 : ℕ) : ℝ) ≤
        32 * (m : ℝ) * (L n : ℝ) * (((m : ℝ) + 4) * Real.log (n : ℝ)) / β n := by
      push_cast
      have h1 : 2 * (m : ℝ) * (g0 : ℝ) ≤ 2 * (m : ℝ) * (2 * gReal) := by nlinarith
      have h2 : 2 * (m : ℝ) * (2 * gReal) = 32 * (m : ℝ) * (L n : ℝ) * A / β n := by
        dsimp only [gReal]; ring
      have h3 : 32 * (m : ℝ) * (L n : ℝ) * A / β n ≤
          32 * (m : ℝ) * (L n : ℝ) * (((m : ℝ) + 4) * Real.log (n : ℝ)) / β n :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hA_le (by positivity)) (hβ_pos n).le
      linarith
    refine h2m_g.trans ?_
    rw [div_le_iff₀ (hβ_pos n)]
    have hCgap_ge : (16 * (m : ℝ) * ((m : ℝ) + 4)) / δ0 ≤ Cgap := by
      dsimp only [Cgap]; linarith [show (0 : ℝ) ≤ 16 * ((m : ℝ) + 4) by positivity]
    have hstep1 :
        (16 * (m : ℝ) * ((m : ℝ) + 4) / δ0) * (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) ≤ β n :=
      le_trans (mul_le_mul_of_nonneg_right hCgap_ge (by positivity)) hβ_ge_gap
    have hmul := mul_le_mul_of_nonneg_left hstep1
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hδ0_pos.le)
        (Real.rpow_pos_of_pos hn_pos (-(1 / 2 : ℝ))).le)
    have hlhs_eq :
        2 * δ0 * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
          ((16 * (m : ℝ) * ((m : ℝ) + 4) / δ0) * (Real.sqrt (n : ℝ) * Real.log (n : ℝ))) =
        32 * (m : ℝ) * ((m : ℝ) + 4) * Real.log (n : ℝ) := by
      calc 2 * δ0 * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
            ((16 * (m : ℝ) * ((m : ℝ) + 4) / δ0) * (Real.sqrt (n : ℝ) * Real.log (n : ℝ)))
          = (δ0 / δ0) * (Real.sqrt (n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) *
              (32 * (m : ℝ) * ((m : ℝ) + 4) * Real.log (n : ℝ)) := by ring
        _ = 32 * (m : ℝ) * ((m : ℝ) + 4) * Real.log (n : ℝ) := by
            rw [div_self hδ0_pos.ne', hsq_inv, one_mul, one_mul]
    have hstep2 : 32 * (m : ℝ) * ((m : ℝ) + 4) * Real.log (n : ℝ) ≤
        2 * δ0 * (n : ℝ) ^ (-(1 / 2 : ℝ)) * β n := by
      linarith only [hmul, hlhs_eq]
    have hmulL := mul_le_mul_of_nonneg_left hstep2 hL_r.le
    linarith only [hmulL]
  have htail_le :
      (L n : ℝ) ^ m * (n : ℝ) *
          ((2 : ℝ) ^ m * (m : ℝ) * Real.exp (-(β n * (g0 : ℝ) / (8 * (L n : ℝ)))) +
            Real.exp (-(β n / 8))) ≤
        δ0 * (2 * (L n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) ^ m := by
    have hsum_terms :
        (2 : ℝ) ^ m * (m : ℝ) * Real.exp (-(β n * (g0 : ℝ) / (8 * (L n : ℝ)))) +
            Real.exp (-(β n / 8)) ≤ 2 * (n : ℝ) ^ (-((m : ℝ) + 3)) :=
      tail_exp_sum_le hn_pos hL_r (hβ_pos n) hlog_pos hg0_ge hβ_ge_16
    have hpow_cmp : (n : ℝ) * (2 * (n : ℝ) ^ (-((m : ℝ) + 3))) ≤
        δ0 * (2 * (n : ℝ) ^ (-(1 / 2 : ℝ))) ^ m := by
      have h1 := pow_tail_cmp (by exact_mod_cast (by omega : 1 ≤ n)) hm le_rfl h2n
      rw [zero_sub] at h1
      have h2m_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      have hbase_nonneg : 0 ≤ ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ m :=
        pow_nonneg (Real.rpow_nonneg hn_pos.le _) m
      rw [mul_pow]
      exact h1.trans
        (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hbase_nonneg h2m_ge1) hδ0_pos.le)
    have hre : (2 * (L n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) ^ m =
        (L n : ℝ) ^ m * (2 * (n : ℝ) ^ (-(1 / 2 : ℝ))) ^ m := by
      rw [← mul_pow]; congr 1; ring
    rw [hre]
    calc (L n : ℝ) ^ m * (n : ℝ) *
            ((2 : ℝ) ^ m * (m : ℝ) * Real.exp (-(β n * (g0 : ℝ) / (8 * (L n : ℝ)))) +
              Real.exp (-(β n / 8)))
        ≤ (L n : ℝ) ^ m * (n : ℝ) * (2 * (n : ℝ) ^ (-((m : ℝ) + 3))) :=
          mul_le_mul_of_nonneg_left hsum_terms (by positivity)
      _ = (L n : ℝ) ^ m * ((n : ℝ) * (2 * (n : ℝ) ^ (-((m : ℝ) + 3)))) := by ring
      _ ≤ (L n : ℝ) ^ m * (δ0 * (2 * (n : ℝ) ^ (-(1 / 2 : ℝ))) ^ m) :=
          mul_le_mul_of_nonneg_left hpow_cmp (by positivity)
      _ = δ0 * ((L n : ℝ) ^ m * (2 * (n : ℝ) ^ (-(1 / 2 : ℝ))) ^ m) := by ring
  have hbase_le :
      (L n : ℝ) * binomSpikeProb n 0 (tmPInf (tmField (L n) (β n) (s n))
          (trotterOmega (L n) (β n) (s n))) + ((2 * m * g0 : ℕ) : ℝ) ≤
        (1 + δ0) * (2 * (L n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
    have h1 : (L n : ℝ) * binomSpikeProb n 0 (tmPInf (tmField (L n) (β n) (s n))
          (trotterOmega (L n) (β n) (s n))) ≤ (L n : ℝ) * (2 * (n : ℝ) ^ (-(1 / 2 : ℝ))) :=
      mul_le_mul_of_nonneg_left hq_le hL_r.le
    linarith
  have hbase_nonneg :
      0 ≤ (L n : ℝ) * binomSpikeProb n 0 (tmPInf (tmField (L n) (β n) (s n))
          (trotterOmega (L n) (β n) (s n))) + ((2 * m * g0 : ℕ) : ℝ) := by
    have hq0 := binomSpikeProb_nonneg hp_pos.le hp_lt1.le (n := n) (η := 0)
    positivity
  have hpow_main :
      ((L n : ℝ) * binomSpikeProb n 0 (tmPInf (tmField (L n) (β n) (s n))
          (trotterOmega (L n) (β n) (s n))) + ((2 * m * g0 : ℕ) : ℝ)) ^ m ≤
        (1 + δ0) ^ m * (2 * (L n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) ^ m := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hbase_nonneg hbase_le m
  calc pmfExpect (spikelessPMF n (L n) (hL_pos n) (hβ_pos n) (hs1 n))
        (fun x ↦ (spikeTime n (L n) 0 x : ℝ) ^ m)
      ≤ ((L n : ℝ) * binomSpikeProb n 0 (tmPInf (tmField (L n) (β n) (s n))
            (trotterOmega (L n) (β n) (s n))) + ((2 * m * g0 : ℕ) : ℝ)) ^ m +
          (L n : ℝ) ^ m * (n : ℝ) *
            ((2 : ℝ) ^ m * (m : ℝ) * Real.exp (-(β n * (g0 : ℝ) / (8 * (L n : ℝ)))) +
              Real.exp (-(β n / 8))) := hmain
    _ ≤ (1 + δ0) ^ m * (2 * (L n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) ^ m +
          δ0 * (2 * (L n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) ^ m := add_le_add hpow_main htail_le
    _ = ((1 + δ0) ^ m + δ0) * (2 * (L n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) ^ m := by ring
    _ ≤ (1 + ε) * (2 * (L n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) ^ m :=
        mul_le_mul_of_nonneg_right hδ0_bound (by positivity)

/-! ### Exact MGF Identity and Refutation of Eq. 327–331, Lemma 4.3, and Lemma 4.4 -/

/-- Exact MGF expansion for `spikeTime` under any PMF `μ`:
`𝔼[e^(λ ST)] = ∑_{S ⊆ Fin L} (e^λ - 1)^|S| ℙ[∀ i ∈ S, x i ∈ R]`. -/
theorem spike_time_mgf_exact_identity {n L : ℕ} (η lam : ℝ)
    (μ : PMF (Fin L → Fin n → Bool)) :
    pmfExpect μ (fun x ↦ Real.exp (lam * (spikeTime n L η x : ℝ))) =
      ∑ S : Finset (Fin L),
        (Real.exp lam - 1) ^ S.card * pmfProb μ {x | ∀ i ∈ S, x i ∈ spikeRegion n η} := by
  classical
  rw [pmfExpect_eq_sum]
  have hpoint : ∀ x : Fin L → Fin n → Bool,
      Real.exp (lam * (spikeTime n L η x : ℝ)) =
        ∑ S : Finset (Fin L),
          (Real.exp lam - 1) ^ S.card *
            (if ∀ i ∈ S, x i ∈ spikeRegion n η then (1 : ℝ) else 0) := by
    intro x
    rw [spikeTime_eq_sum, Finset.mul_sum, Real.exp_sum]
    have hfac : ∀ i : Fin L,
        Real.exp (lam * (if x i ∈ spikeRegion n η then (1 : ℝ) else 0)) =
          (if x i ∈ spikeRegion n η then Real.exp lam - 1 else 0) + 1 := by
      intro i; split_ifs <;> simp
    simp_rw [hfac]
    rw [Finset.prod_add]
    have hpow : (Finset.univ : Finset (Fin L)).powerset = Finset.univ := by ext S; simp
    rw [hpow]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    simp only [Finset.prod_const_one, mul_one]
    by_cases hS : ∀ i ∈ S, x i ∈ spikeRegion n η
    · have hite : (if ∀ i ∈ S, x i ∈ spikeRegion n η then (1 : ℝ) else 0) = 1 :=
        ite_eq_left_iff.mpr fun h ↦ absurd hS h
      rw [hite, mul_one]
      have hcongr : (∏ i ∈ S, if x i ∈ spikeRegion n η then Real.exp lam - 1 else 0) =
          ∏ _i ∈ S, (Real.exp lam - 1) :=
        Finset.prod_congr rfl fun i hi ↦ by simp [hS i hi]
      rw [hcongr, Finset.prod_const]
    · have hite : (if ∀ i ∈ S, x i ∈ spikeRegion n η then (1 : ℝ) else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ absurd h hS
      rw [hite, mul_zero]
      push Not at hS
      obtain ⟨i0, hi0S, hi0⟩ := hS
      exact Finset.prod_eq_zero hi0S (by simp [hi0])
  simp_rw [hpoint, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [pmfProb_eq_sum, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [Set.mem_ofPred_eq]
  split_ifs <;> ring

/-- Direct refutation of the combinatorial composition identity at `main.tex:327-331`:
for `L = 2, m = 3` and constant indicator `1`, the LHS counts `2^3 = 8` tuples whereas
`∑_{l=1}^2 C(2, l-1) * C(2, l) = 1 * 2 + 2 * 1 = 4 ≠ 8` (missing the `l! S(m, l)` factor). -/
theorem composition_identity_false :
    (Fintype.card (Fin 3 → Fin 2)) ≠
      ∑ l ∈ Finset.Icc 1 2, Nat.choose (3 - 1) (l - 1) * Nat.choose 2 l := by
  decide

/-- **Refutation of Lemma 4.3 (`\label{largemomlemma}`, `main.tex:315-323`)**:
For every `n ≥ 4`, `L ≥ 2`, `η ≥ 0`, `β > 0`, and `0 ≤ s < 1`, there exists `m ≥ 2 * L` such that
the claimed bound `𝔼[ST^m] ≤ m^L L^L n^(L (η - 1/2))` strictly fails. -/
theorem refute_large_spike_time_moments {n L : ℕ} (hn : 4 ≤ n) (hL2 : 2 ≤ L)
    {η β s : ℝ} (hη : 0 ≤ η) (hβ : 0 < β) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ∃ m : ℕ, 2 * L ≤ m ∧
      (m : ℝ) ^ L * (L : ℝ) ^ L * (n : ℝ) ^ ((L : ℝ) * (η - 1 / 2)) <
        pmfExpect (spikelessPMF n L (by omega) hβ hs1) (fun x ↦ (spikeTime n L η x : ℝ) ^ m) := by
  have hL : 0 < L := by omega
  have hL_ge2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL2
  let c : ℝ := ((2 : ℝ)⁻¹) ^ n * Real.exp (-(n : ℝ) * β)
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  let K : ℝ := ((L : ℝ) ^ L * (n : ℝ) ^ ((L : ℝ) * (η - 1 / 2))) / c
  have hlogL : 0 < Real.log (L : ℝ) := Real.log_pos (by linarith)
  have htend : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ L / Real.exp (Real.log (L : ℝ) * (m : ℝ)))
      atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero L).comp
      ((tendsto_const_mul_atTop_of_pos hlogL).mpr tendsto_natCast_atTop_atTop)
    have hscaled : Tendsto
        (fun m : ℕ ↦ ((Real.log (L : ℝ)) ^ L)⁻¹ *
          ((Real.log (L : ℝ) * (m : ℝ)) ^ L * Real.exp (-(Real.log (L : ℝ) * (m : ℝ)))))
        atTop (𝓝 (((Real.log (L : ℝ)) ^ L)⁻¹ * 0)) := h.const_mul _
    rw [mul_zero] at hscaled
    refine hscaled.congr fun m ↦ ?_
    rw [mul_pow, Real.exp_neg]
    field_simp [hlogL.ne']
  have hev1 : ∀ᶠ m : ℕ in atTop, 2 * L ≤ m := eventually_ge_atTop (2 * L)
  have hev2 : ∀ᶠ m : ℕ in atTop,
      (m : ℝ) ^ L / Real.exp (Real.log (L : ℝ) * (m : ℝ)) < (max K 1)⁻¹ :=
    htend.eventually (Iio_mem_nhds (inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right K 1))))
  obtain ⟨m, hm2L, hm_lt⟩ := (hev1.and hev2).exists
  refine ⟨m, hm2L, ?_⟩
  have hexp_eq : Real.exp (Real.log (L : ℝ) * (m : ℝ)) = (L : ℝ) ^ m := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by linarith)]
  rw [hexp_eq] at hm_lt
  have hLm_pos : 0 < (L : ℝ) ^ m := by positivity
  have hmax_pos : 0 < max K 1 := lt_of_lt_of_le zero_lt_one (le_max_right K 1)
  have h1 : (m : ℝ) ^ L * max K 1 < (L : ℝ) ^ m := by
    rw [div_lt_iff₀ hLm_pos] at hm_lt
    have hmul := mul_lt_mul_of_pos_right hm_lt hmax_pos
    have hrhs : (max K 1)⁻¹ * (L : ℝ) ^ m * max K 1 = (L : ℝ) ^ m := by
      field_simp [hmax_pos.ne']
    linarith
  have h2 : (m : ℝ) ^ L * K < (L : ℝ) ^ m := by
    have hle : (m : ℝ) ^ L * K ≤ (m : ℝ) ^ L * max K 1 :=
      mul_le_mul_of_nonneg_left (le_max_left K 1) (by positivity)
    linarith
  have h3 : (m : ℝ) ^ L * (L : ℝ) ^ L * (n : ℝ) ^ ((L : ℝ) * (η - 1 / 2)) < c * (L : ℝ) ^ m := by
    have hmul := mul_lt_mul_of_pos_left h2 hc_pos
    have hid : c * ((m : ℝ) ^ L * K) =
        (m : ℝ) ^ L * (L : ℝ) ^ L * (n : ℝ) ^ ((L : ℝ) * (η - 1 / 2)) := by
      dsimp only [K]; field_simp [hc_pos.ne']
    linarith
  exact lt_of_lt_of_le h3 (spikeless_spikeTime_moment_ge_const hn hL hη hβ hs0 hs1 m)

/-- **Refutation of Lemma 4.4 (`main.tex:344-346`) at fixed `(n, L)`**:
For every universal constant `C > 0` and every `n ≥ 4`, `L ≥ 2` with `C + 1 ≤ L`, `η ≥ 0`,
`β > 0`, `0 ≤ s < 1`, there exists `lam > 1` such that
`exp (C * (lam + L log lam + L log n)) < 𝔼[exp (lam * ST)]`. -/
theorem refute_spike_time_mgf {n L : ℕ} (hn : 4 ≤ n) (hL2 : 2 ≤ L)
    {C η β s : ℝ} (hC : 0 < C) (hLC : C + 1 ≤ (L : ℝ))
    (hη : 0 ≤ η) (hβ : 0 < β) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ∃ lam : ℝ, 1 < lam ∧
      Real.exp (C * (lam + (L : ℝ) * Real.log lam + (L : ℝ) * Real.log (n : ℝ))) <
        pmfExpect (spikelessPMF n L (by omega) hβ hs1)
          (fun x ↦ Real.exp (lam * (spikeTime n L η x : ℝ))) := by
  have hL : 0 < L := by omega
  have hlog_sub : ∀ lam : ℝ, 1 < lam → Real.log lam ≤ lam / (2 * C * (L : ℝ)) +
      Real.log (2 * C * (L : ℝ)) := by
    intro lam hlam
    have hCL : 0 < 2 * C * (L : ℝ) := by positivity
    have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < lam) hCL)
    rw [Real.log_div (by linarith : lam ≠ 0) hCL.ne'] at h1
    linarith
  let B : ℝ := (n : ℝ) * Real.log 2 + (n : ℝ) * β +
    C * (L : ℝ) * Real.log (2 * C * (L : ℝ)) + C * (L : ℝ) * Real.log (n : ℝ)
  let lam : ℝ := max 2 (2 * |B| + 2)
  have hlam1 : 1 < lam := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hlamB : 2 * |B| + 2 ≤ lam := le_max_right _ _
  refine ⟨lam, hlam1, ?_⟩
  refine lt_of_lt_of_le ?_ (spikeless_spikeTime_mgf_ge_const hn hL hη hβ hs0 hs1 lam)
  have hpow2 : ((2 : ℝ)⁻¹) ^ n = Real.exp (-((n : ℝ) * Real.log 2)) := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), inv_pow]
  rw [hpow2, ← Real.exp_add]
  refine Real.exp_lt_exp.mpr ?_
  have hlog := hlog_sub lam hlam1
  have hCL_ne : 2 * C * (L : ℝ) ≠ 0 := by positivity
  have hmul : C * (L : ℝ) * Real.log lam ≤ lam / 2 + C * (L : ℝ) * Real.log (2 * C * (L : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ C * (L : ℝ))
    have h2 : C * (L : ℝ) * (lam / (2 * C * (L : ℝ))) = lam / 2 := by field_simp [hCL_ne]
    linarith
  have hB_le : B ≤ |B| := le_abs_self B
  dsimp only [B] at hB_le
  nlinarith

/-- **Refutation of Lemma 4.4 and the Chernoff step (`main.tex:369-371`) in the paper's exact
asymptotic regime**: along `β n = c_β n^(1/2 + α + η)`, `L n ≥ c_L n^2 (β n)^(3/2)`, and
`lam n = c_λ n^α β n log n`, (1) for every constant `C > 0` Lemma 4.4 fails eventually, and
(2) the Chernoff upper bound `𝔼[e^(λ ST)] / e^(λ b_θ)` diverges to `+∞`. -/
theorem refute_spike_time_mgf_paper_regime {α η cβ cL cLam θ : ℝ}
    (hα : 0 ≤ α) (hη : 0 ≤ η) (hcβ : 0 < cβ) (hcL : 0 < cL)
    (hcLam : 0 < cLam) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {L : ℕ → ℕ} {β s : ℕ → ℝ}
    (hL_pos : ∀ n, 0 < L n) (hβ_pos : ∀ n, 0 < β n)
    (hs0 : ∀ n, 0 ≤ s n) (hs1 : ∀ n, s n < 1)
    (hβ_eq : ∀ᶠ n : ℕ in atTop, β n = cβ * (n : ℝ) ^ (1 / 2 + α + η))
    (hL_lo : ∀ᶠ n : ℕ in atTop, cL * (n : ℝ) ^ 2 * (β n) ^ (3 / 2 : ℝ) ≤ (L n : ℝ)) :
    (∀ C : ℝ, 0 < C →
      ∀ᶠ n : ℕ in atTop,
        let lam := cLam * (n : ℝ) ^ α * β n * Real.log (n : ℝ)
        Real.exp (C * (lam + (L n : ℝ) * Real.log lam + (L n : ℝ) * Real.log (n : ℝ))) <
          pmfExpect (spikelessPMF n (L n) (hL_pos n) (hβ_pos n) (hs1 n))
            (fun x ↦ Real.exp (lam * (spikeTime n (L n) η x : ℝ)))) ∧
    Tendsto
      (fun n : ℕ ↦
        let lam := cLam * (n : ℝ) ^ α * β n * Real.log (n : ℝ)
        pmfExpect (spikelessPMF n (L n) (hL_pos n) (hβ_pos n) (hs1 n))
          (fun x ↦ Real.exp (lam * (spikeTime n (L n) η x : ℝ))) /
          Real.exp (lam * spikeThreshold (L n) n α (β n) θ))
      atTop atTop := by
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hpow_half : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hnat
  have hβ_top : Tendsto β atTop atTop := by
    have h1 : Tendsto (fun n : ℕ ↦ cβ * (n : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos hcβ).mpr hpow_half
    refine tendsto_atTop_mono' atTop ?_ h1
    filter_upwards [hβ_eq, eventually_ge_atTop 2] with n hβn hn2
    rw [hβn]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) hcβ.le
  have hL_div_nβ : Tendsto (fun n : ℕ ↦ (L n : ℝ) / ((n : ℝ) * β n)) atTop atTop := by
    have hbase : Tendsto (fun n : ℕ ↦ cL * (n : ℝ)) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos hcL).mpr hnat
    refine tendsto_atTop_mono' atTop ?_ hbase
    filter_upwards [hL_lo, hβ_top.eventually (eventually_ge_atTop 1), eventually_ge_atTop 2] with
      n hLn hβ1 hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hβ_pow : β n ≤ (β n) ^ (3 / 2 : ℝ) := by
      conv_lhs => rw [← Real.rpow_one (β n)]
      exact Real.rpow_le_rpow_of_exponent_le hβ1 (by norm_num)
    rw [le_div_iff₀ (mul_pos hn_pos (hβ_pos n))]
    calc cL * (n : ℝ) * ((n : ℝ) * β n) = cL * (n : ℝ) ^ 2 * β n := by ring
      _ ≤ cL * (n : ℝ) ^ 2 * (β n) ^ (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hβ_pow (by positivity)
      _ ≤ (L n : ℝ) := hLn
  have hlog_lam_le : ∀ᶠ n : ℕ in atTop,
      Real.log (cLam * (n : ℝ) ^ α * β n * Real.log (n : ℝ)) ≤
        ((2 * α + η + 3) : ℝ) * Real.log (n : ℝ) := by
    have hC_ev : ∀ᶠ n : ℕ in atTop, cLam * cβ ≤ (n : ℝ) :=
      hnat.eventually (eventually_ge_atTop (cLam * cβ))
    filter_upwards [hβ_eq, hC_ev, eventually_ge_atTop 4] with n hβn hC hn4
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn_ge4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    have hlog_le_n : Real.log (n : ℝ) ≤ (n : ℝ) := by
      have := Real.log_le_sub_one_of_pos hn_pos; linarith
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    have hprod_le : cLam * (n : ℝ) ^ α * β n * Real.log (n : ℝ) ≤
        (n : ℝ) ^ (2 * α + η + 3) := by
      rw [hβn]
      have h1 : cLam * (n : ℝ) ^ α * (cβ * (n : ℝ) ^ (1 / 2 + α + η)) * Real.log (n : ℝ) =
          (cLam * cβ) * Real.log (n : ℝ) * (n : ℝ) ^ (1 / 2 + 2 * α + η) := by
        have hadd : (n : ℝ) ^ α * (n : ℝ) ^ (1 / 2 + α + η) = (n : ℝ) ^ (1 / 2 + 2 * α + η) := by
          rw [← Real.rpow_add hn_pos]; congr 1; ring
        have hre : cLam * (n : ℝ) ^ α * (cβ * (n : ℝ) ^ (1 / 2 + α + η)) * Real.log (n : ℝ) =
            (cLam * cβ) * Real.log (n : ℝ) * ((n : ℝ) ^ α * (n : ℝ) ^ (1 / 2 + α + η)) := by ring
        rw [hre, hadd]
      rw [h1]
      have h2 : (cLam * cβ) * Real.log (n : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) := by
        rw [Real.rpow_two]; nlinarith
      calc (cLam * cβ) * Real.log (n : ℝ) * (n : ℝ) ^ (1 / 2 + 2 * α + η)
          ≤ (n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (1 / 2 + 2 * α + η) :=
            mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hn_pos.le _)
        _ = (n : ℝ) ^ (5 / 2 + 2 * α + η) := by rw [← Real.rpow_add hn_pos]; congr 1; ring
        _ ≤ (n : ℝ) ^ (2 * α + η + 3) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hprod_pos : 0 < cLam * (n : ℝ) ^ α * β n * Real.log (n : ℝ) := by
      have := hβ_pos n; positivity
    calc Real.log (cLam * (n : ℝ) ^ α * β n * Real.log (n : ℝ))
        ≤ Real.log ((n : ℝ) ^ (2 * α + η + 3)) :=
          Real.log_le_log hprod_pos hprod_le
      _ = (2 * α + η + 3) * Real.log (n : ℝ) := Real.log_rpow hn_pos _
  constructor
  · intro C hC
    let M0 : ℝ := (2 * C * (2 * α + η + 5) + 4) / cLam + 1
    have hev_β : ∀ᶠ n in atTop, M0 ≤ β n := hβ_top.eventually (eventually_ge_atTop M0)
    have hev_L : ∀ᶠ n in atTop, max 2 (2 * C) ≤ (L n : ℝ) / ((n : ℝ) * β n) :=
      hL_div_nβ.eventually (eventually_ge_atTop (max 2 (2 * C)))
    filter_upwards [hlog_lam_le, hev_β, hev_L, eventually_ge_atTop 4] with
      n hlog_lam hβM hLrat hn4
    dsimp only
    set lam := cLam * (n : ℝ) ^ α * β n * Real.log (n : ℝ)
    refine lt_of_lt_of_le ?_ (spikeless_spikeTime_mgf_ge_const hn4 (hL_pos n) hη (hβ_pos n)
      (hs0 n) (hs1 n) lam)
    have hpow2 : ((2 : ℝ)⁻¹) ^ n = Real.exp (-((n : ℝ) * Real.log 2)) := by
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), inv_pow]
    rw [hpow2, ← Real.exp_add]
    refine Real.exp_lt_exp.mpr ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
      have h1 : Real.exp 1 ≤ (4 : ℝ) := by linarith [Real.exp_one_lt_d9]
      have h2 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith)
    have hL_r : (0 : ℝ) < (L n : ℝ) := Nat.cast_pos.mpr (hL_pos n)
    have hna_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ α := Real.one_le_rpow hn1 hα
    have hβ_ge1 : (1 : ℝ) ≤ β n := by
      have : 0 ≤ (2 * C * (2 * α + η + 5) + 4) / cLam := by positivity
      dsimp only [M0] at hβM; linarith
    have hcLam_β : 2 * C * (2 * α + η + 5) + 4 ≤ cLam * β n := by
      have h1 : (2 * C * (2 * α + η + 5) + 4) / cLam ≤ β n := by
        dsimp only [M0] at hβM; linarith only [hβM]
      rw [div_le_iff₀ hcLam] at h1
      linarith only [h1]
    have hL_ge2C : 2 * C * ((n : ℝ) * β n) ≤ (L n : ℝ) := by
      have h1 : 2 * C ≤ (L n : ℝ) / ((n : ℝ) * β n) := le_trans (le_max_right _ _) hLrat
      rwa [le_div_iff₀ (mul_pos hn_pos (hβ_pos n))] at h1
    have hL_ge2 : 2 * ((n : ℝ) * β n) ≤ (L n : ℝ) := by
      have h1 : 2 ≤ (L n : ℝ) / ((n : ℝ) * β n) := le_trans (le_max_left _ _) hLrat
      rwa [le_div_iff₀ (mul_pos hn_pos (hβ_pos n))] at h1
    have hC_lam_le : C * lam ≤ (1 / 2 : ℝ) * (lam * (L n : ℝ)) := by
      have hnβ1 : 1 ≤ (n : ℝ) * β n := by nlinarith only [hn1, hβ_ge1]
      have hL_ge2C' : 2 * C ≤ (L n : ℝ) := by nlinarith only [hC, hnβ1, hL_ge2C]
      have hlam_pos : 0 < lam := by
        dsimp only [lam]
        have := hβ_pos n; positivity
      nlinarith only [hL_ge2C', hlam_pos]
    have hlog2_le : Real.log 2 ≤ 1 := by
      have : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
      rw [← Real.log_exp 1]; exact Real.log_le_log (by norm_num) this
    have hn_terms : (n : ℝ) * Real.log 2 + (n : ℝ) * β n ≤ (L n : ℝ) * Real.log (n : ℝ) := by
      have h1 : (n : ℝ) * Real.log 2 + (n : ℝ) * β n ≤ 2 * ((n : ℝ) * β n) := by
        nlinarith only [hn_pos, hlog2_le, hβ_ge1]
      nlinarith only [h1, hL_ge2, hL_r, hlog_ge1]
    have hhalf_lamL :
        (C * (2 * α + η + 5) + 2) * ((L n : ℝ) * Real.log (n : ℝ)) ≤
          (1 / 2 : ℝ) * (lam * (L n : ℝ)) := by
      dsimp only [lam]
      have hcb_pos : 0 < cLam * β n := mul_pos hcLam (hβ_pos n)
      have h1 : 2 * C * (2 * α + η + 5) + 4 ≤ cLam * (n : ℝ) ^ α * β n := by
        nlinarith only [hcLam_β, hna_ge1, hcb_pos]
      have h2 := mul_le_mul_of_nonneg_right h1
        (mul_nonneg hL_r.le (by linarith only [hlog_ge1] : 0 ≤ Real.log (n : ℝ)))
      linarith only [h2]
    have hlog_terms :
        C * ((L n : ℝ) * Real.log lam + (L n : ℝ) * Real.log (n : ℝ)) ≤
          C * (2 * α + η + 4) * ((L n : ℝ) * Real.log (n : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hlog_lam hL_r.le
      have h2 : (L n : ℝ) * Real.log lam + (L n : ℝ) * Real.log (n : ℝ) ≤
          (2 * α + η + 4) * ((L n : ℝ) * Real.log (n : ℝ)) := by linarith only [h1]
      have h3 := mul_le_mul_of_nonneg_left h2 hC.le
      linarith only [h3]
    have hLlog_pos : 0 < (L n : ℝ) * Real.log (n : ℝ) :=
      mul_pos hL_r (by linarith only [hlog_ge1])
    nlinarith only [hC_lam_le, hn_terms, hhalf_lamL, hlog_terms, hC, hLlog_pos]
  · have hev_β : ∀ᶠ n in atTop,
        Real.log θ⁻¹ + 3 / cLam + 1 ≤ β n :=
      hβ_top.eventually (eventually_ge_atTop (Real.log θ⁻¹ + 3 / cLam + 1))
    have hev_L : ∀ᶠ n in atTop, (2 : ℝ) ≤ (L n : ℝ) / ((n : ℝ) * β n) :=
      hL_div_nβ.eventually (eventually_ge_atTop 2)
    have hlogθ : 0 ≤ Real.log θ⁻¹ := Real.log_nonneg ((one_le_inv₀ hθ0).mpr hθ1.le)
    have hL_top : Tendsto (fun n : ℕ ↦ (L n : ℝ)) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ hnat
      filter_upwards [hev_L, hev_β, eventually_ge_atTop 4] with n hLrat hβ1 hn4
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hβ_ge1 : (1 : ℝ) ≤ β n := by
        have : 0 ≤ 3 / cLam := by positivity
        linarith
      have h2 : 2 * ((n : ℝ) * β n) ≤ (L n : ℝ) :=
        (le_div_iff₀ (mul_pos hn_pos (hβ_pos n))).mp hLrat
      nlinarith
    have hexp_L : Tendsto (fun n : ℕ ↦ Real.exp (L n : ℝ)) atTop atTop :=
      Real.tendsto_exp_atTop.comp hL_top
    refine tendsto_atTop_mono' atTop ?_ hexp_L
    filter_upwards [hev_L, hev_β, eventually_ge_atTop 4] with n hLrat hβ_big hn4
    dsimp only
    set lam := cLam * (n : ℝ) ^ α * β n * Real.log (n : ℝ)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hL_r : (0 : ℝ) < (L n : ℝ) := Nat.cast_pos.mpr (hL_pos n)
    have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
      have h1 : Real.exp 1 ≤ (4 : ℝ) := by linarith [Real.exp_one_lt_d9]
      have h2 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith)
    have hβ_ge1 : (1 : ℝ) ≤ β n := by
      have : 0 ≤ 3 / cLam := by positivity
      linarith
    have hna_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ α := Real.one_le_rpow hn1 hα
    have hL_ge2 : 2 * ((n : ℝ) * β n) ≤ (L n : ℝ) :=
      (le_div_iff₀ (mul_pos hn_pos (hβ_pos n))).mp hLrat
    have hthr : lam * spikeThreshold (L n) n α (β n) θ =
        cLam * (L n : ℝ) * Real.log (n : ℝ) * Real.log θ⁻¹ := by
      rw [spikeThreshold_eq]
      dsimp only [lam]
      field_simp [(hβ_pos n).ne', (Real.rpow_pos_of_pos hn_pos α).ne']
    have hge := spikeless_spikeTime_mgf_ge_const hn4 (hL_pos n) hη (hβ_pos n) (hs0 n) (hs1 n) lam
    have hdiv :
        ((2 : ℝ)⁻¹) ^ n * Real.exp (-(n : ℝ) * β n + lam * (L n : ℝ)) /
            Real.exp (lam * spikeThreshold (L n) n α (β n) θ) ≤
          pmfExpect (spikelessPMF n (L n) (hL_pos n) (hβ_pos n) (hs1 n))
            (fun x ↦ Real.exp (lam * (spikeTime n (L n) η x : ℝ))) /
            Real.exp (lam * spikeThreshold (L n) n α (β n) θ) :=
      div_le_div_of_nonneg_right hge (Real.exp_pos _).le
    refine le_trans ?_ hdiv
    have hpow2 : ((2 : ℝ)⁻¹) ^ n = Real.exp (-((n : ℝ) * Real.log 2)) := by
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), inv_pow]
    rw [hpow2, ← Real.exp_add, ← Real.exp_sub, hthr]
    refine Real.exp_le_exp.mpr ?_
    have hlog2_le : Real.log 2 ≤ 1 := by
      have : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
      rw [← Real.log_exp 1]; exact Real.log_le_log (by norm_num) this
    have hcLam_β : cLam * Real.log θ⁻¹ + 3 ≤ cLam * β n := by
      have h1 : Real.log θ⁻¹ + 3 / cLam ≤ β n := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hcLam.le
      have h3 : cLam * (Real.log θ⁻¹ + 3 / cLam) = cLam * Real.log θ⁻¹ + 3 := by
        field_simp [hcLam.ne']
      linarith
    have hlamL :
        (cLam * Real.log θ⁻¹ + 3) * ((L n : ℝ) * Real.log (n : ℝ)) ≤ lam * (L n : ℝ) := by
      dsimp only [lam]
      have hcb_pos : 0 < cLam * β n := mul_pos hcLam (hβ_pos n)
      have h1 : cLam * Real.log θ⁻¹ + 3 ≤ cLam * (n : ℝ) ^ α * β n := by
        nlinarith only [hcLam_β, hna_ge1, hcb_pos]
      have h2 := mul_le_mul_of_nonneg_right h1
        (mul_nonneg hL_r.le (by linarith only [hlog_ge1] : 0 ≤ Real.log (n : ℝ)))
      linarith only [h2]
    have hn_terms : (n : ℝ) * Real.log 2 + (n : ℝ) * β n ≤ (L n : ℝ) * Real.log (n : ℝ) := by
      have h1 : (n : ℝ) * Real.log 2 + (n : ℝ) * β n ≤ 2 * ((n : ℝ) * β n) := by
        nlinarith only [hn_pos, hlog2_le, hβ_ge1]
      nlinarith only [h1, hL_ge2, hL_r, hlog_ge1]
    have hL_le_Llog : (L n : ℝ) ≤ (L n : ℝ) * Real.log (n : ℝ) := by
      nlinarith only [hL_r, hlog_ge1]
    linarith only [hlamL, hn_terms, hL_le_Llog]

end Papers.arxiv_2011_15094
