module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ljuben Mutafchiev, "Large Parts of Random
   Plane Partitions: a Poisson Limit Theorem", arXiv:2003.11577,
   https://arxiv.org/abs/2003.11577. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2003_11577.Defs

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Data.Fintype.CardEmbedding
import Papers.arxiv_2003_11577.LinearPartitionsMoments

/-!
# Fristedt's Poisson Limit Theorem for Linear Integer Partitions

This module proves Fristedt's Poisson limit theorem for the number of parts greater than
$m(n) = \frac{\sqrt{6n}}{\pi} (\log \frac{\sqrt{6n}}{\pi} + c)$ in a uniformly random linear
integer partition of $n$, under standard Lean axioms only.

Building on the Hardy–Ramanujan ratio and geometric-sum estimates in `LinearPartitionsMoments`,
the proof combines an elementary multiplicity bound showing repeated large parts are asymptotically
negligible, exact falling factorial moments for the count of distinct large parts, and finite
Bonferroni inequalities.
-/

namespace Papers.arxiv_2003_11577

public section

open Filter Topology
open scoped BigOperators Nat

/-! ### Elementary finite-sum helpers -/

private lemma sum_union_le_of_nonneg {ι : Type*} [DecidableEq ι] {s t : Finset ι} {f : ι → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have hinter : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg fun x _ ↦ hf x
  linarith [Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)]

private lemma sum_biUnion_le_of_nonneg {ι κ : Type*} [DecidableEq κ] {s : Finset ι}
    {t : ι → Finset κ} {f : κ → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_of_nonneg hf).trans (add_le_add le_rfl ih)

private lemma tendsto_finset_sum_real {ι : Type*} {s : Finset ι} {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using h1.add h2

/-! ### Negligibility of repeated large parts -/

private lemma tendsto_prob_linear_ne_distinct (c : ℝ) :
    Tendsto (fun n : ℕ ↦
      linearProb n (fun p ↦
        linearLargeParts (fristedtThreshold c n) p ≠ distinctLargeParts (thresholdFloor c n) p))
      atTop (𝓝 0) := by
  classical
  rcases card_partition_div_le_all with ⟨C, hC_pos, h_all⟩
  have h_ub : Tendsto (fun n : ℕ ↦
      8 * Real.exp (-(thresholdFloor c n : ℝ) * alpha n) * geomSum c n +
        C * (n : ℝ) ^ 2 * Real.exp (-cutoff n * alpha n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦
        8 * Real.exp (-(thresholdFloor c n : ℝ) * alpha n) * geomSum c n) atTop (𝓝 0) := by
      have h := ((tendsto_exp_neg_thresholdFloor_alpha c).const_mul 8).mul (tendsto_geomSum c)
      simpa using h
    have h2 : Tendsto (fun n : ℕ ↦ C * (n : ℝ) ^ 2 * Real.exp (-cutoff n * alpha n))
        atTop (𝓝 0) := by
      have h := (tendsto_pow_mul_exp_neg_cutoff_alpha 2).const_mul C
      simpa [mul_assoc] using h
    simpa using h1.add h2
  refine squeeze_zero' (Eventually.of_forall fun n ↦ ?_) ?_ h_ub
  · rw [linearProb_def]
    positivity
  · filter_upwards [eventually_ge_atTop 1, eventually_fristedtThreshold_nonneg c,
      card_partition_div_le_half, h_all,
      tendsto_cutoff_div_self.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with n hn h0 h_half h_all_n h_cut
    rw [linearProb_eq_div_card]
    have hcard_le :
        (Finset.univ.filter fun p : n.Partition ↦
          linearLargeParts (fristedtThreshold c n) p ≠
            distinctLargeParts (thresholdFloor c n) p).card ≤
        ∑ a ∈ Finset.Ioc (thresholdFloor c n) (n / 2), Fintype.card (n - 2 * a).Partition := by
      have hfilt :
          (Finset.univ.filter fun p : n.Partition ↦
            linearLargeParts (fristedtThreshold c n) p ≠
              distinctLargeParts (thresholdFloor c n) p) =
          (Finset.univ.filter fun p : n.Partition ↦
            (p.parts.filter fun a ↦ thresholdFloor c n < a).card ≠
              distinctLargeParts (thresholdFloor c n) p) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          linearLargeParts_eq_filter_floor h0, thresholdFloor_def]
      rw [hfilt]
      exact card_repeated_large_parts_le n (thresholdFloor c n)
    have hcut_le : cutoff n ≤ (n : ℝ) / 2 := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ))).mp h_cut
      linarith
    have ha : 0 < alpha n := alpha_pos hn
    calc ((Finset.univ.filter fun p : n.Partition ↦
            linearLargeParts (fristedtThreshold c n) p ≠
              distinctLargeParts (thresholdFloor c n) p).card : ℝ) /
            (Fintype.card n.Partition : ℝ)
        ≤ (∑ a ∈ Finset.Ioc (thresholdFloor c n) (n / 2),
            (Fintype.card (n - 2 * a).Partition : ℝ)) / (Fintype.card n.Partition : ℝ) := by
          gcongr
          exact_mod_cast hcard_le
      _ = ∑ a ∈ Finset.Ioc (thresholdFloor c n) (n / 2),
            (Fintype.card (n - 2 * a).Partition : ℝ) / (Fintype.card n.Partition : ℝ) :=
          Finset.sum_div _ _ _
      _ ≤ ∑ a ∈ Finset.Ioc (thresholdFloor c n) (n / 2),
            (8 * Real.exp (-(thresholdFloor c n : ℝ) * alpha n) * Real.exp (-(a : ℝ) * alpha n) +
              C * (n : ℝ) * Real.exp (-cutoff n * alpha n)) := by
          refine Finset.sum_le_sum fun a ha_mem ↦ ?_
          have hMlt : thresholdFloor c n < a := (Finset.mem_Ioc.mp ha_mem).1
          have h2a_le_n : 2 * a ≤ n := by
            have := (Finset.mem_Ioc.mp ha_mem).2; omega
          by_cases h2a_half : 2 * a ≤ n / 2
          · have h1 := h_half (2 * a) h2a_half
            have hexp : Real.exp (-((2 * a : ℕ) : ℝ) * alpha n) ≤
                Real.exp (-(thresholdFloor c n : ℝ) * alpha n) *
                  Real.exp (-(a : ℝ) * alpha n) := by
              rw [← Real.exp_add]
              apply Real.exp_le_exp.mpr
              have hMa : (thresholdFloor c n : ℝ) ≤ (a : ℝ) := by exact_mod_cast hMlt.le
              push_cast
              nlinarith
            have hterm2 : 0 ≤ C * (n : ℝ) * Real.exp (-cutoff n * alpha n) := by positivity
            linarith
          · have h1 := h_all_n (2 * a) h2a_le_n
            have h2a_gt : (n : ℝ) / 2 ≤ ((2 * a : ℕ) : ℝ) := by
              have hnat : n ≤ 4 * a := by omega
              have hR : (n : ℝ) ≤ 4 * (a : ℝ) := by exact_mod_cast hnat
              push_cast; linarith
            have hexp : Real.exp (-((2 * a : ℕ) : ℝ) * alpha n) ≤
                Real.exp (-cutoff n * alpha n) := by
              apply Real.exp_le_exp.mpr
              nlinarith
            have hterm1 : 0 ≤ 8 * Real.exp (-(thresholdFloor c n : ℝ) * alpha n) *
                Real.exp (-(a : ℝ) * alpha n) := by positivity
            have hmul : C * (n : ℝ) * Real.exp (-((2 * a : ℕ) : ℝ) * alpha n) ≤
                C * (n : ℝ) * Real.exp (-cutoff n * alpha n) := by gcongr
            linarith
      _ = 8 * Real.exp (-(thresholdFloor c n : ℝ) * alpha n) *
            (∑ a ∈ Finset.Ioc (thresholdFloor c n) (n / 2), Real.exp (-(a : ℝ) * alpha n)) +
          ((Finset.Ioc (thresholdFloor c n) (n / 2)).card : ℝ) *
            (C * (n : ℝ) * Real.exp (-cutoff n * alpha n)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ 8 * Real.exp (-(thresholdFloor c n : ℝ) * alpha n) * geomSum c n +
          C * (n : ℝ) ^ 2 * Real.exp (-cutoff n * alpha n) := by
          have hsub_sum :
              ∑ a ∈ Finset.Ioc (thresholdFloor c n) (n / 2), Real.exp (-(a : ℝ) * alpha n) ≤
                geomSum c n := by
            rw [geomSum_def]
            refine Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Ioc_subset_Ioc_right (Nat.div_le_self n 2)) (fun _ _ _ ↦ (Real.exp_pos _).le)
          have hcard_ioc : ((Finset.Ioc (thresholdFloor c n) (n / 2)).card : ℝ) ≤ (n : ℝ) := by
            have : (Finset.Ioc (thresholdFloor c n) (n / 2)).card ≤ n := by
              rw [Nat.card_Ioc]; omega
            exact_mod_cast this
          have h1 : 8 * Real.exp (-(thresholdFloor c n : ℝ) * alpha n) *
              (∑ a ∈ Finset.Ioc (thresholdFloor c n) (n / 2), Real.exp (-(a : ℝ) * alpha n)) ≤
              8 * Real.exp (-(thresholdFloor c n : ℝ) * alpha n) * geomSum c n := by gcongr
          have h2 : ((Finset.Ioc (thresholdFloor c n) (n / 2)).card : ℝ) *
              (C * (n : ℝ) * Real.exp (-cutoff n * alpha n)) ≤
              C * (n : ℝ) ^ 2 * Real.exp (-cutoff n * alpha n) := by
            calc ((Finset.Ioc (thresholdFloor c n) (n / 2)).card : ℝ) *
                  (C * (n : ℝ) * Real.exp (-cutoff n * alpha n))
                ≤ (n : ℝ) * (C * (n : ℝ) * Real.exp (-cutoff n * alpha n)) := by gcongr
              _ = C * (n : ℝ) ^ 2 * Real.exp (-cutoff n * alpha n) := by ring
          linarith

/-! ### Exact falling factorial moments of `distinctLargeParts` -/

private def tupleMultiset {r : ℕ} (f : Fin r → ℕ) : Multiset ℕ :=
  Finset.univ.val.map f

private lemma tupleMultiset_sum {r : ℕ} (f : Fin r → ℕ) :
    (tupleMultiset f).sum = ∑ i : Fin r, f i := rfl

private lemma tupleMultiset_le_iff {r : ℕ} {f : Fin r → ℕ} (hf : Function.Injective f)
    (m : Multiset ℕ) :
    tupleMultiset f ≤ m ↔ ∀ i : Fin r, f i ∈ m := by
  constructor
  · intro h i
    exact Multiset.mem_of_le h (Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  · intro h
    have hnd : (tupleMultiset f).Nodup := (Finset.univ.nodup).map hf
    rw [Multiset.le_iff_count]
    intro x
    by_cases hx : x ∈ tupleMultiset f
    · rcases Multiset.mem_map.mp hx with ⟨i, _, rfl⟩
      rw [Multiset.count_eq_one_of_mem hnd hx]
      exact Nat.one_le_iff_ne_zero.mpr (Multiset.count_ne_zero.mpr (h i))
    · rw [Multiset.count_eq_zero_of_notMem hx]
      exact Nat.zero_le _

private lemma sum_descFactorial_distinctLargeParts (n M r : ℕ) :
    ∑ p : n.Partition, (distinctLargeParts M p).descFactorial r =
      ∑ f ∈ (Fintype.piFinset fun _ : Fin r ↦ Finset.Ioc M n).filter
          (fun f ↦ Function.Injective f ∧ ∑ i, f i ≤ n),
        Fintype.card (n - ∑ i, f i).Partition := by
  classical
  set A : Finset (Fin r → ℕ) :=
    (Fintype.piFinset fun _ : Fin r ↦ Finset.Ioc M n).filter
      (fun f ↦ Function.Injective f ∧ ∑ i, f i ≤ n)
  have h_desc : ∀ p : n.Partition,
      (distinctLargeParts M p).descFactorial r =
        (A.filter fun f ↦ tupleMultiset f ≤ p.parts).card := by
    intro p
    set S : Finset ℕ := p.parts.toFinset.filter fun a ↦ M < a
    have hcard_emb :
        (distinctLargeParts M p).descFactorial r = Fintype.card (Fin r ↪ {a : ℕ // a ∈ S}) := by
      rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe, distinctLargeParts_def]
    rw [hcard_emb, ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun e ↦
          ⟨fun i ↦ (e i).1, by
            simp only [A, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Ioc]
            have hmem : ∀ i, (e i).1 ∈ p.parts ∧ M < (e i).1 := fun i ↦ by
              have hi := (e i).2
              simp only [S, Finset.mem_filter, Multiset.mem_toFinset] at hi
              exact hi
            have hinj : Function.Injective (fun i ↦ (e i).1) :=
              Subtype.val_injective.comp e.injective
            have hle : tupleMultiset (fun i ↦ (e i).1) ≤ p.parts :=
              (tupleMultiset_le_iff hinj p.parts).mpr fun i ↦ (hmem i).1
            have hsum_le : ∑ i, (e i).1 ≤ n := by
              rw [← tupleMultiset_sum, ← p.parts_sum]
              exact multiset_sum_le_of_le hle
            refine ⟨⟨fun i ↦ ⟨(hmem i).2, ?_⟩, hinj, hsum_le⟩, hle⟩
            rw [← p.parts_sum]
            exact Multiset.le_sum_of_mem (hmem i).1⟩
        invFun := fun f ↦
          ⟨fun i ↦ ⟨f.1 i, by
            have hf := f.2
            simp only [A, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Ioc] at hf
            simp only [S, Finset.mem_filter, Multiset.mem_toFinset]
            exact ⟨(tupleMultiset_le_iff hf.1.2.1 p.parts).mp hf.2 i, (hf.1.1 i).1⟩⟩,
          fun i j h ↦ by
            have hf := f.2
            simp only [A, Finset.mem_filter] at hf
            exact hf.1.2.1 (congrArg Subtype.val h)⟩
        left_inv := fun e ↦ by ext i; rfl
        right_inv := fun f ↦ by ext i; rfl }
  have h_swap :
      ∑ p : n.Partition, (A.filter fun f ↦ tupleMultiset f ≤ p.parts).card =
        ∑ f ∈ A, (Finset.univ.filter fun p : n.Partition ↦ tupleMultiset f ≤ p.parts).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [Finset.sum_congr rfl fun p _ ↦ h_desc p, h_swap]
  refine Finset.sum_congr rfl fun f hf ↦ ?_
  simp only [A, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Ioc] at hf
  rw [← Fintype.card_subtype]
  refine Fintype.card_congr
    { toFun := fun p ↦
        { parts := p.1.parts - tupleMultiset f
          parts_pos := fun h ↦
            p.1.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) h)
          parts_sum := by
            have hadd := congrArg Multiset.sum (Multiset.sub_add_cancel p.2)
            rw [Multiset.sum_add, tupleMultiset_sum, p.1.parts_sum] at hadd
            omega }
      invFun := fun q ↦
        ⟨{ parts := q.parts + tupleMultiset f
           parts_pos := fun h ↦ by
             rcases Multiset.mem_add.mp h with hq | hf0
             · exact q.parts_pos hq
             · rcases Multiset.mem_map.mp hf0 with ⟨i, _, hi⟩
               have := (hf.1 i).1
               omega
           parts_sum := by
             rw [Multiset.sum_add, q.parts_sum, tupleMultiset_sum]
             omega },
         Multiset.le_add_left _ _⟩
      left_inv := fun p ↦ by
        apply Subtype.ext
        apply Nat.Partition.ext
        exact Multiset.sub_add_cancel p.2
      right_inv := fun q ↦ by
        apply Nat.Partition.ext
        exact Multiset.add_sub_cancel_right }

private lemma tendsto_descFactorial_moment (c : ℝ) (r : ℕ) :
    Tendsto (fun n : ℕ ↦
      (∑ p : n.Partition, ((distinctLargeParts (thresholdFloor c n) p).descFactorial r : ℝ)) /
        (Fintype.card n.Partition : ℝ))
      atTop (𝓝 ((Real.exp (-c)) ^ r)) := by
  classical
  set I : ℕ → Finset (Fin r → ℕ) :=
    fun n ↦ Fintype.piFinset fun _ : Fin r ↦ Finset.Ioc (thresholdFloor c n) n
  set A : ℕ → Finset (Fin r → ℕ) :=
    fun n ↦ (I n).filter fun f ↦ Function.Injective f ∧ ∑ i, f i ≤ n
  set B : ℕ → Finset (Fin r → ℕ) :=
    fun n ↦ (A n).filter fun f ↦ ((∑ i, f i : ℕ) : ℝ) ≤ cutoff n
  set W : ℕ → (Fin r → ℕ) → ℝ :=
    fun n f ↦ Real.exp (-((∑ i : Fin r, f i : ℕ) : ℝ) * alpha n)
  have hW_prod : ∀ n f, W n f = ∏ i : Fin r, Real.exp (-(f i : ℝ) * alpha n) := by
    intro n f
    simp only [W, ← Real.exp_sum, ← Finset.sum_mul, ← Finset.sum_neg_distrib, Nat.cast_sum]
  have hW_nonneg : ∀ n f, 0 ≤ W n f := fun n f ↦ (Real.exp_pos _).le
  have hI_sum : ∀ n, ∑ f ∈ I n, W n f = (geomSum c n) ^ r := by
    intro n
    simp_rw [hW_prod]
    have hprod := (Fintype.prod_sum
      (fun (_ : Fin r) (a : Finset.Ioc (thresholdFloor c n) n) ↦
        Real.exp (-(a.1 : ℝ) * alpha n))).symm
    have h1 : ∏ _ : Fin r, ∑ a : Finset.Ioc (thresholdFloor c n) n,
        Real.exp (-(a.1 : ℝ) * alpha n) = (geomSum c n) ^ r := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      rw [geomSum_def]
      exact Finset.sum_coe_sort (Finset.Ioc (thresholdFloor c n) n)
        (fun a : ℕ ↦ Real.exp (-(a : ℝ) * alpha n))
    rw [← h1, ← hprod]
    refine Finset.sum_bij (fun f hf ↦ fun i ↦ ⟨f i, Fintype.mem_piFinset.mp hf i⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro f₁ _ f₂ _ h
      ext i
      exact congrArg Subtype.val (congrFun h i)
    · intro g _
      exact ⟨fun i ↦ (g i).1, Fintype.mem_piFinset.mpr fun i ↦ (g i).2, by ext i; rfl⟩
    · intro _ _; rfl
  have hI_card : ∀ n, ((I n).card : ℝ) ≤ (n : ℝ) ^ r := by
    intro n
    have hnat : (I n).card ≤ n ^ r := by
      simp only [I, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact Nat.pow_le_pow_left (by rw [Nat.card_Ioc]; omega) r
    exact_mod_cast hnat
  have h_noninj_bound :
      ∀ᶠ n : ℕ in atTop,
        ∑ f ∈ (I n).filter (fun f ↦ ¬ Function.Injective f), W n f ≤
          (r : ℝ) ^ 2 * Real.exp (-(thresholdFloor c n : ℝ) * alpha n) *
            (geomSum c n) ^ (r - 1) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have ha : 0 < alpha n := alpha_pos hn
    set P : Finset (Fin r × Fin r) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
    have hsub : (I n).filter (fun f ↦ ¬ Function.Injective f) ⊆
        P.biUnion fun p ↦ (I n).filter fun f ↦ f p.1 = f p.2 := by
      intro f hf
      simp only [Finset.mem_filter] at hf
      unfold Function.Injective at hf
      push Not at hf
      rcases hf.2 with ⟨i, j, hij, hne⟩
      exact Finset.mem_biUnion.mpr
        ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩,
          Finset.mem_filter.mpr ⟨hf.1, hij⟩⟩
    have h_pair : ∀ p ∈ P,
        ∑ f ∈ (I n).filter (fun f ↦ f p.1 = f p.2), W n f ≤
          Real.exp (-(thresholdFloor c n : ℝ) * alpha n) * (geomSum c n) ^ (r - 1) := by
      intro p hp
      have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      set S_p := (I n).filter fun f ↦ f p.1 = f p.2
      set rest : (Fin r → ℕ) → ({k : Fin r // k ≠ p.2} → ℕ) := fun f k ↦ f k.1
      have hinj_rest : Set.InjOn rest S_p := by
        intro f₁ hf₁ f₂ hf₂ h
        have h1 : f₁ p.1 = f₁ p.2 := (Finset.mem_filter.mp hf₁).2
        have h2 : f₂ p.1 = f₂ p.2 := (Finset.mem_filter.mp hf₂).2
        ext k
        by_cases hk : k = p.2
        · subst hk
          have hi : f₁ p.1 = f₂ p.1 := congrFun h ⟨p.1, hne⟩
          linarith
        · exact congrFun h ⟨k, hk⟩
      have hcard_sub : Fintype.card {k : Fin r // k ≠ p.2} = r - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
      set J := Fintype.piFinset fun _ : {k : Fin r // k ≠ p.2} ↦
        Finset.Ioc (thresholdFloor c n) n
      have himg_sub : S_p.image rest ⊆ J := by
        intro g hg
        rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
        exact Fintype.mem_piFinset.mpr fun k ↦
          Fintype.mem_piFinset.mp (Finset.mem_filter.mp hf).1 k.1
      have h_each : ∀ f ∈ S_p,
          W n f ≤ Real.exp (-(thresholdFloor c n : ℝ) * alpha n) *
            ∏ k : {k : Fin r // k ≠ p.2}, Real.exp (-(rest f k : ℝ) * alpha n) := by
        intro f hf
        rw [hW_prod]
        have hsplit :
            ∏ i : Fin r, Real.exp (-(f i : ℝ) * alpha n) =
              Real.exp (-(f p.2 : ℝ) * alpha n) *
                ∏ k : {k : Fin r // k ≠ p.2}, Real.exp (-(f k.1 : ℝ) * alpha n) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p.2)]
          congr 1
          refine (Finset.prod_bij (fun k _ ↦ k.1) ?_ ?_ ?_ ?_).symm
          · intro k _; exact Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩
          · intro k₁ _ k₂ _ h; exact Subtype.ext h
          · intro k hk; exact ⟨⟨k, (Finset.mem_erase.mp hk).1⟩, Finset.mem_univ _, rfl⟩
          · intro _ _; rfl
        rw [hsplit]
        have hMlt : thresholdFloor c n < f p.2 :=
          (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hf).1 p.2)).1
        have hexp_le : Real.exp (-(f p.2 : ℝ) * alpha n) ≤
            Real.exp (-(thresholdFloor c n : ℝ) * alpha n) := by
          apply Real.exp_le_exp.mpr
          have : (thresholdFloor c n : ℝ) ≤ (f p.2 : ℝ) := by exact_mod_cast hMlt.le
          nlinarith
        exact mul_le_mul_of_nonneg_right hexp_le (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
      have hJ_sum :
          ∑ g ∈ J, ∏ k : {k : Fin r // k ≠ p.2}, Real.exp (-(g k : ℝ) * alpha n) =
            (geomSum c n) ^ (r - 1) := by
        have hprod := (Fintype.prod_sum
          (fun (_ : {k : Fin r // k ≠ p.2}) (a : Finset.Ioc (thresholdFloor c n) n) ↦
            Real.exp (-(a.1 : ℝ) * alpha n))).symm
        have h1 : ∏ _ : {k : Fin r // k ≠ p.2},
            ∑ a : Finset.Ioc (thresholdFloor c n) n, Real.exp (-(a.1 : ℝ) * alpha n) =
              (geomSum c n) ^ (r - 1) := by
          simp only [Finset.prod_const, Finset.card_univ, hcard_sub]
          congr 1
          rw [geomSum_def]
          exact Finset.sum_coe_sort (Finset.Ioc (thresholdFloor c n) n)
            (fun a : ℕ ↦ Real.exp (-(a : ℝ) * alpha n))
        rw [← h1, ← hprod]
        refine Finset.sum_bij (fun g hg ↦ fun k ↦ ⟨g k, Fintype.mem_piFinset.mp hg k⟩)
          ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro g₁ _ g₂ _ h; ext k; exact congrArg Subtype.val (congrFun h k)
        · intro g _; exact ⟨fun k ↦ (g k).1, Fintype.mem_piFinset.mpr fun k ↦ (g k).2,
          by ext k; rfl⟩
        · intro _ _; rfl
      calc ∑ f ∈ S_p, W n f
          ≤ ∑ f ∈ S_p, Real.exp (-(thresholdFloor c n : ℝ) * alpha n) *
              ∏ k : {k : Fin r // k ≠ p.2}, Real.exp (-(rest f k : ℝ) * alpha n) :=
            Finset.sum_le_sum h_each
        _ = Real.exp (-(thresholdFloor c n : ℝ) * alpha n) *
              ∑ f ∈ S_p, ∏ k : {k : Fin r // k ≠ p.2}, Real.exp (-(rest f k : ℝ) * alpha n) := by
            rw [Finset.mul_sum]
        _ = Real.exp (-(thresholdFloor c n : ℝ) * alpha n) *
              ∑ g ∈ S_p.image rest,
                ∏ k : {k : Fin r // k ≠ p.2}, Real.exp (-(g k : ℝ) * alpha n) := by
            congr 1
            exact (Finset.sum_image (f := fun g : {k : Fin r // k ≠ p.2} → ℕ ↦
              ∏ k : {k : Fin r // k ≠ p.2}, Real.exp (-(g k : ℝ) * alpha n)) hinj_rest).symm
        _ ≤ Real.exp (-(thresholdFloor c n : ℝ) * alpha n) *
              ∑ g ∈ J, ∏ k : {k : Fin r // k ≠ p.2}, Real.exp (-(g k : ℝ) * alpha n) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg himg_sub
                fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
              (Real.exp_pos _).le
        _ = Real.exp (-(thresholdFloor c n : ℝ) * alpha n) * (geomSum c n) ^ (r - 1) := by
            rw [hJ_sum]
    have hP_card : (P.card : ℝ) ≤ (r : ℝ) ^ 2 := by
      have hnat : P.card ≤ r * r := by
        calc P.card ≤ (Finset.univ : Finset (Fin r × Fin r)).card := Finset.card_le_univ _
          _ = r * r := by simp
      have hR : (P.card : ℝ) ≤ ((r * r : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hR
      linarith
    calc ∑ f ∈ (I n).filter (fun f ↦ ¬ Function.Injective f), W n f
        ≤ ∑ f ∈ P.biUnion (fun p ↦ (I n).filter fun f ↦ f p.1 = f p.2), W n f :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun f _ _ ↦ hW_nonneg n f)
      _ ≤ ∑ p ∈ P, ∑ f ∈ (I n).filter (fun f ↦ f p.1 = f p.2), W n f :=
          sum_biUnion_le_of_nonneg (fun f ↦ hW_nonneg n f)
      _ ≤ ∑ _p ∈ P, Real.exp (-(thresholdFloor c n : ℝ) * alpha n) * (geomSum c n) ^ (r - 1) :=
          Finset.sum_le_sum h_pair
      _ = (P.card : ℝ) * (Real.exp (-(thresholdFloor c n : ℝ) * alpha n) *
            (geomSum c n) ^ (r - 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (r : ℝ) ^ 2 * Real.exp (-(thresholdFloor c n : ℝ) * alpha n) *
            (geomSum c n) ^ (r - 1) := by
          have hnonneg : 0 ≤ Real.exp (-(thresholdFloor c n : ℝ) * alpha n) *
              (geomSum c n) ^ (r - 1) := by
            apply mul_nonneg (Real.exp_pos _).le
            rw [geomSum_def]
            exact pow_nonneg (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le) _
          have := mul_le_mul_of_nonneg_right hP_card hnonneg
          linarith
  have hB_tendsto : Tendsto (fun n : ℕ ↦ ∑ f ∈ B n, W n f) atTop (𝓝 ((Real.exp (-c)) ^ r)) := by
    have h_diff : Tendsto (fun n : ℕ ↦ ∑ f ∈ I n, W n f - ∑ f ∈ B n, W n f) atTop (𝓝 0) := by
      have h_ub : Tendsto (fun n : ℕ ↦
          (r : ℝ) ^ 2 * Real.exp (-(thresholdFloor c n : ℝ) * alpha n) * (geomSum c n) ^ (r - 1) +
            (n : ℝ) ^ r * Real.exp (-cutoff n * alpha n)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ ↦
            (r : ℝ) ^ 2 * Real.exp (-(thresholdFloor c n : ℝ) * alpha n) *
              (geomSum c n) ^ (r - 1)) atTop (𝓝 0) := by
          have h := ((tendsto_exp_neg_thresholdFloor_alpha c).const_mul ((r : ℝ) ^ 2)).mul
            ((tendsto_geomSum c).pow (r - 1))
          simpa using h
        simpa using h1.add (tendsto_pow_mul_exp_neg_cutoff_alpha r)
      refine squeeze_zero' ?_ ?_ h_ub
      · refine Eventually.of_forall fun n ↦ ?_
        have hBI : B n ⊆ I n :=
          (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
        linarith [Finset.sum_le_sum_of_subset_of_nonneg hBI (fun f _ _ ↦ hW_nonneg n f)]
      · filter_upwards [eventually_ge_atTop 1, h_noninj_bound,
          tendsto_cutoff_div_self.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))]
          with n hn hni hcut
        have hBI : B n ⊆ I n :=
          (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
        have hcut_le : cutoff n ≤ (n : ℝ) := by
          have := (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ))).mp hcut
          linarith
        have hsub : I n \ B n ⊆
            (I n).filter (fun f ↦ ¬ Function.Injective f) ∪
              (I n).filter (fun f ↦ cutoff n < ((∑ i, f i : ℕ) : ℝ)) := by
          intro f hf
          rw [Finset.mem_sdiff] at hf
          rw [Finset.mem_union]
          by_cases hinj : Function.Injective f
          · right
            refine Finset.mem_filter.mpr ⟨hf.1, ?_⟩
            by_contra hle
            push Not at hle
            have hsum_le : ∑ i, f i ≤ n := by
              have : ((∑ i, f i : ℕ) : ℝ) ≤ (n : ℝ) := le_trans hle hcut_le
              exact_mod_cast this
            exact hf.2 (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hf.1, hinj, hsum_le⟩, hle⟩)
          · left
            exact Finset.mem_filter.mpr ⟨hf.1, hinj⟩
        have htail : ∑ f ∈ (I n).filter (fun f ↦ cutoff n < ((∑ i, f i : ℕ) : ℝ)), W n f ≤
            (n : ℝ) ^ r * Real.exp (-cutoff n * alpha n) := by
          have ha : 0 < alpha n := alpha_pos hn
          calc ∑ f ∈ (I n).filter (fun f ↦ cutoff n < ((∑ i, f i : ℕ) : ℝ)), W n f
              ≤ ∑ _f ∈ (I n).filter (fun f ↦ cutoff n < ((∑ i, f i : ℕ) : ℝ)),
                  Real.exp (-cutoff n * alpha n) := by
                refine Finset.sum_le_sum fun f hf ↦ ?_
                have hgt := (Finset.mem_filter.mp hf).2
                apply Real.exp_le_exp.mpr
                nlinarith
            _ = (((I n).filter (fun f ↦ cutoff n < ((∑ i, f i : ℕ) : ℝ))).card : ℝ) *
                  Real.exp (-cutoff n * alpha n) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ((I n).card : ℝ) * Real.exp (-cutoff n * alpha n) := by
                gcongr
                exact Finset.filter_subset _ _
            _ ≤ (n : ℝ) ^ r * Real.exp (-cutoff n * alpha n) := by
                gcongr
                exact hI_card n
        have hsdiff : ∑ f ∈ I n, W n f - ∑ f ∈ B n, W n f = ∑ f ∈ I n \ B n, W n f := by
          rw [Finset.sum_sdiff_eq_sub hBI]
        rw [hsdiff]
        calc ∑ f ∈ I n \ B n, W n f
            ≤ ∑ f ∈ (I n).filter (fun f ↦ ¬ Function.Injective f) ∪
                (I n).filter (fun f ↦ cutoff n < ((∑ i, f i : ℕ) : ℝ)), W n f :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun f _ _ ↦ hW_nonneg n f)
          _ ≤ ∑ f ∈ (I n).filter (fun f ↦ ¬ Function.Injective f), W n f +
                ∑ f ∈ (I n).filter (fun f ↦ cutoff n < ((∑ i, f i : ℕ) : ℝ)), W n f :=
              sum_union_le_of_nonneg (fun f ↦ hW_nonneg n f)
          _ ≤ (r : ℝ) ^ 2 * Real.exp (-(thresholdFloor c n : ℝ) * alpha n) *
                (geomSum c n) ^ (r - 1) +
                (n : ℝ) ^ r * Real.exp (-cutoff n * alpha n) := by linarith
    have h := (((tendsto_geomSum c).pow r).sub h_diff)
    rw [sub_zero] at h
    refine h.congr fun n ↦ ?_
    rw [← hI_sum n]
    ring
  rcases card_partition_div_le_all with ⟨C, hC_pos, h_all⟩
  have h_tail_A : Tendsto (fun n : ℕ ↦
      ∑ f ∈ A n \ B n, (Fintype.card (n - ∑ i, f i).Partition : ℝ) / (Fintype.card n.Partition : ℝ))
      atTop (𝓝 0) := by
    have h_ub : Tendsto (fun n : ℕ ↦ C * (n : ℝ) ^ (r + 1) * Real.exp (-cutoff n * alpha n))
        atTop (𝓝 0) := by
      simpa [mul_assoc] using (tendsto_pow_mul_exp_neg_cutoff_alpha (r + 1)).const_mul C
    refine squeeze_zero' (Eventually.of_forall fun n ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
      ?_ h_ub
    filter_upwards [eventually_ge_atTop 1, h_all] with n hn h_all_n
    have ha : 0 < alpha n := alpha_pos hn
    calc ∑ f ∈ A n \ B n,
            (Fintype.card (n - ∑ i, f i).Partition : ℝ) / (Fintype.card n.Partition : ℝ)
        ≤ ∑ _f ∈ A n \ B n, C * (n : ℝ) * Real.exp (-cutoff n * alpha n) := by
          refine Finset.sum_le_sum fun f hf ↦ ?_
          rw [Finset.mem_sdiff] at hf
          have hsum_le : ∑ i, f i ≤ n := (Finset.mem_filter.mp hf.1).2.2
          have hgt : cutoff n < ((∑ i, f i : ℕ) : ℝ) := by
            by_contra hle
            push Not at hle
            exact hf.2 (Finset.mem_filter.mpr ⟨hf.1, hle⟩)
          calc (Fintype.card (n - ∑ i, f i).Partition : ℝ) / (Fintype.card n.Partition : ℝ)
              ≤ C * (n : ℝ) * Real.exp (-((∑ i, f i : ℕ) : ℝ) * alpha n) :=
                h_all_n (∑ i, f i) hsum_le
            _ ≤ C * (n : ℝ) * Real.exp (-cutoff n * alpha n) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
      _ = ((A n \ B n).card : ℝ) * (C * (n : ℝ) * Real.exp (-cutoff n * alpha n)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((I n).card : ℝ) * (C * (n : ℝ) * Real.exp (-cutoff n * alpha n)) := by
          gcongr
          exact Finset.sdiff_subset.trans (Finset.filter_subset _ _)
      _ ≤ (n : ℝ) ^ r * (C * (n : ℝ) * Real.exp (-cutoff n * alpha n)) := by
          gcongr
          exact hI_card n
      _ = C * (n : ℝ) ^ (r + 1) * Real.exp (-cutoff n * alpha n) := by ring
  have h_main_B : Tendsto (fun n : ℕ ↦
      ∑ f ∈ B n, (Fintype.card (n - ∑ i, f i).Partition : ℝ) / (Fintype.card n.Partition : ℝ))
      atTop (𝓝 ((Real.exp (-c)) ^ r)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set L : ℝ := (Real.exp (-c)) ^ r
    have hL_pos : 0 < L := pow_pos (Real.exp_pos _) r
    set δ : ℝ := min (1 / 2) (ε / (4 * L))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have h_ev : ∀ᶠ n : ℕ in atTop,
        |∑ f ∈ B n, (Fintype.card (n - ∑ i, f i).Partition : ℝ) /
            (Fintype.card n.Partition : ℝ) - L| < ε := by
      filter_upwards [card_partition_div_uniform_cutoff hδ_pos,
        hB_tendsto.eventually (Metric.ball_mem_nhds L (lt_min (by linarith : 0 < ε / 4) hL_pos))]
        with n h_unif h_ball
      rw [Real.dist_eq] at h_ball
      have hB_le : ∑ f ∈ B n, W n f ≤ 2 * L := by
        have := (abs_lt.mp h_ball).2
        linarith [min_le_right (ε / 4) L]
      have hB_lo : (1 - δ) * ∑ f ∈ B n, W n f ≤
          ∑ f ∈ B n, (Fintype.card (n - ∑ i, f i).Partition : ℝ) /
            (Fintype.card n.Partition : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun f hf ↦ (h_unif (∑ i, f i) (Finset.mem_filter.mp hf).2).1
      have hB_hi : ∑ f ∈ B n, (Fintype.card (n - ∑ i, f i).Partition : ℝ) /
            (Fintype.card n.Partition : ℝ) ≤ (1 + δ) * ∑ f ∈ B n, W n f := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun f hf ↦ (h_unif (∑ i, f i) (Finset.mem_filter.mp hf).2).2
      have hδB : δ * ∑ f ∈ B n, W n f ≤ ε / 2 := by
        calc δ * ∑ f ∈ B n, W n f
            ≤ (ε / (4 * L)) * (2 * L) := by
              exact mul_le_mul (min_le_right _ _) hB_le
                (Finset.sum_nonneg fun f _ ↦ hW_nonneg n f) (by positivity)
          _ = ε / 2 := by field_simp; ring
      have h_absB : |∑ f ∈ B n, W n f - L| < ε / 4 :=
        lt_of_lt_of_le h_ball (min_le_left _ _)
      rw [abs_lt] at h_absB ⊢
      constructor <;> linarith
    rcases eventually_atTop.mp h_ev with ⟨N, hN⟩
    exact ⟨N, fun n hn ↦ by simpa [Real.dist_eq] using hN n hn⟩
  have h_sum := h_main_B.add h_tail_A
  rw [add_zero] at h_sum
  refine h_sum.congr fun n ↦ ?_
  have hBA : B n ⊆ A n := Finset.filter_subset _ _
  rw [add_comm, Finset.sum_sdiff hBA, ← Finset.sum_div]
  congr 1
  exact_mod_cast (sum_descFactorial_distinctLargeParts n (thresholdFloor c n) r).symm

/-! ### Finite Bonferroni inequalities and Poisson convergence -/

private lemma alt_choose_sum (d N : ℕ) :
    ∑ j ∈ Finset.range (N + 1), (-1 : ℝ) ^ j * (((d + 1).choose j : ℕ) : ℝ) =
      (-1 : ℝ) ^ N * ((d.choose N : ℕ) : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ]
    push_cast
    ring

private lemma descFactorial_div_factorials (m k j : ℕ) :
    (m.descFactorial (k + j) : ℝ) / ((k ! : ℝ) * (j ! : ℝ)) =
      ((m.choose (k + j) * (k + j).choose k : ℕ) : ℝ) := by
  have hk : (k ! : ℝ) ≠ 0 := by positivity
  have hj : (j ! : ℝ) ≠ 0 := by positivity
  rw [div_eq_iff (mul_ne_zero hk hj)]
  have hnat : m.descFactorial (k + j) = m.choose (k + j) * (k + j).choose k * (k ! * j !) := by
    have h1 := Nat.descFactorial_eq_factorial_mul_choose m (k + j)
    have h2 : (k + j).choose k * (k ! * j !) = (k + j)! := by
      have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k j)
      simpa [Nat.add_sub_cancel_left, mul_assoc] using this
    calc m.descFactorial (k + j)
        = (k + j)! * m.choose (k + j) := h1
      _ = m.choose (k + j) * ((k + j).choose k * (k ! * j !)) := by rw [h2, mul_comm]
      _ = m.choose (k + j) * (k + j).choose k * (k ! * j !) := by ring
  exact_mod_cast hnat

private lemma bonferroni_bounds (m k J : ℕ) :
    ∑ j ∈ Finset.range (2 * J + 2),
        (-1 : ℝ) ^ j * ((m.descFactorial (k + j) : ℝ) / ((k ! : ℝ) * (j ! : ℝ))) ≤
      (if m = k then (1 : ℝ) else 0) ∧
    (if m = k then (1 : ℝ) else 0) ≤
      ∑ j ∈ Finset.range (2 * J + 1),
        (-1 : ℝ) ^ j * ((m.descFactorial (k + j) : ℝ) / ((k ! : ℝ) * (j ! : ℝ))) := by
  simp_rw [descFactorial_div_factorials]
  have h_eval : ∀ N : ℕ,
      ∑ j ∈ Finset.range (N + 1),
        (-1 : ℝ) ^ j * ((m.choose (k + j) * (k + j).choose k : ℕ) : ℝ) =
      if m < k then 0
      else if m = k then 1
      else ((m.choose k : ℕ) : ℝ) * (-1 : ℝ) ^ N * (((m - k - 1).choose N : ℕ) : ℝ) := by
    intro N
    split_ifs with hlt heq
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [Nat.choose_eq_zero_of_lt (by omega : m < k + j)]
      simp
    · subst heq
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj0
        rw [Nat.choose_eq_zero_of_lt (by omega : m < m + j)]
        simp
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h0
    · have hgt : k < m := by omega
      have hterm : ∀ j : ℕ,
          m.choose (k + j) * (k + j).choose k = m.choose k * (m - k).choose j := fun j ↦ by
        simpa [Nat.add_sub_cancel_left] using Nat.choose_mul (n := m) (Nat.le_add_right k j)
      have hd : m - k = (m - k - 1) + 1 := by omega
      calc ∑ j ∈ Finset.range (N + 1),
              (-1 : ℝ) ^ j * ((m.choose (k + j) * (k + j).choose k : ℕ) : ℝ)
          = ∑ j ∈ Finset.range (N + 1),
              ((m.choose k : ℕ) : ℝ) * ((-1 : ℝ) ^ j * (((m - k).choose j : ℕ) : ℝ)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hterm j]
            push_cast
            ring
        _ = ((m.choose k : ℕ) : ℝ) *
              ∑ j ∈ Finset.range (N + 1),
                (-1 : ℝ) ^ j * (((m - k - 1 + 1).choose j : ℕ) : ℝ) := by
            rw [← Finset.mul_sum, ← hd]
        _ = ((m.choose k : ℕ) : ℝ) * ((-1 : ℝ) ^ N * (((m - k - 1).choose N : ℕ) : ℝ)) := by
            rw [alt_choose_sum]
        _ = ((m.choose k : ℕ) : ℝ) * (-1 : ℝ) ^ N * (((m - k - 1).choose N : ℕ) : ℝ) := by ring
  rw [show 2 * J + 2 = (2 * J + 1) + 1 by omega, h_eval (2 * J + 1), h_eval (2 * J)]
  by_cases hlt : m < k
  · simp [hlt, ne_of_lt hlt]
  · by_cases heq : m = k
    · simp [heq]
    · simp only [hlt, heq, ↓reduceIte]
      have hodd : (-1 : ℝ) ^ (2 * J + 1) = -1 := by
        rw [pow_succ, pow_mul]; norm_num
      have heven : (-1 : ℝ) ^ (2 * J) = 1 := by
        rw [pow_mul]; norm_num
      rw [hodd, heven]
      constructor
      · have hnn :
            0 ≤ ((m.choose k : ℕ) : ℝ) * (((m - k - 1).choose (2 * J + 1) : ℕ) : ℝ) := by
          positivity
        linarith
      · positivity

private lemma tendsto_prob_distinctLargeParts (c : ℝ) (k : ℕ) :
    Tendsto (fun n : ℕ ↦
      linearProb n (fun p ↦ distinctLargeParts (thresholdFloor c n) p = k))
      atTop (𝓝 (poissonPMFReal (Real.exp (-c)) k)) := by
  classical
  set lam : ℝ := Real.exp (-c)
  set A : ℕ → ℕ → ℝ := fun N n ↦
    ∑ j ∈ Finset.range (N + 1),
      (-1 : ℝ) ^ j / ((k ! : ℝ) * (j ! : ℝ)) *
        ((∑ p : n.Partition,
            ((distinctLargeParts (thresholdFloor c n) p).descFactorial (k + j) : ℝ)) /
          (Fintype.card n.Partition : ℝ))
  set L : ℕ → ℝ := fun N ↦
    (lam ^ k / (k ! : ℝ)) * ∑ j ∈ Finset.range (N + 1), (-lam) ^ j / (j ! : ℝ)
  have hA_tendsto : ∀ N : ℕ, Tendsto (A N) atTop (𝓝 (L N)) := by
    intro N
    have hsum : Tendsto (A N) atTop (𝓝 (∑ j ∈ Finset.range (N + 1),
        (-1 : ℝ) ^ j / ((k ! : ℝ) * (j ! : ℝ)) * lam ^ (k + j))) :=
      tendsto_finset_sum_real fun j _ ↦ (tendsto_descFactorial_moment c (k + j)).const_mul _
    convert hsum using 2
    simp only [L, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_add, neg_eq_neg_one_mul, mul_pow]
    ring
  have hL_tendsto : Tendsto L atTop (𝓝 (poissonPMFReal lam k)) := by
    have hexp : HasSum (fun j : ℕ ↦ (-lam) ^ j / (j ! : ℝ)) (Real.exp (-lam)) := by
      simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (-lam)
    have h_part : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range (N + 1), (-lam) ^ j / (j ! : ℝ))
        atTop (𝓝 (Real.exp (-lam))) :=
      hexp.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have h_mul := h_part.const_mul (lam ^ k / (k ! : ℝ))
    rw [show poissonPMFReal lam k = (lam ^ k / (k ! : ℝ)) * Real.exp (-lam) by
      rw [poissonPMFReal_def]; ring]
    exact h_mul
  have h_bonf : ∀ n J : ℕ,
      A (2 * J + 1) n ≤
        linearProb n (fun p ↦ distinctLargeParts (thresholdFloor c n) p = k) ∧
      linearProb n (fun p ↦ distinctLargeParts (thresholdFloor c n) p = k) ≤ A (2 * J) n := by
    intro n J
    rw [linearProb_eq_div_card]
    have hcard_eq :
        ((Finset.univ.filter fun p : n.Partition ↦
            distinctLargeParts (thresholdFloor c n) p = k).card : ℝ) =
        ∑ p : n.Partition,
          if distinctLargeParts (thresholdFloor c n) p = k then (1 : ℝ) else 0 := by
      simp [Finset.sum_boole]
    have hA_eq : ∀ N : ℕ,
        A N n = (∑ p : n.Partition, ∑ j ∈ Finset.range (N + 1),
          (-1 : ℝ) ^ j *
            (((distinctLargeParts (thresholdFloor c n) p).descFactorial (k + j) : ℝ) /
              ((k ! : ℝ) * (j ! : ℝ)))) / (Fintype.card n.Partition : ℝ) := by
      intro N
      calc A N n
          = ∑ j ∈ Finset.range (N + 1),
              (∑ p : n.Partition, (-1 : ℝ) ^ j *
                (((distinctLargeParts (thresholdFloor c n) p).descFactorial (k + j) : ℝ) /
                  ((k ! : ℝ) * (j ! : ℝ)))) / (Fintype.card n.Partition : ℝ) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← mul_div_assoc, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            ring
        _ = (∑ j ∈ Finset.range (N + 1), ∑ p : n.Partition,
              (-1 : ℝ) ^ j *
                (((distinctLargeParts (thresholdFloor c n) p).descFactorial (k + j) : ℝ) /
                  ((k ! : ℝ) * (j ! : ℝ)))) / (Fintype.card n.Partition : ℝ) := by
            rw [Finset.sum_div]
        _ = _ := by rw [Finset.sum_comm]
    rw [hcard_eq, hA_eq (2 * J + 1), hA_eq (2 * J)]
    constructor
    · refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      exact Finset.sum_le_sum fun p _ ↦
        (bonferroni_bounds (distinctLargeParts (thresholdFloor c n) p) k J).1
    · refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      exact Finset.sum_le_sum fun p _ ↦
        (bonferroni_bounds (distinctLargeParts (thresholdFloor c n) p) k J).2
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hL_ev := Metric.tendsto_atTop.mp hL_tendsto (ε / 2) (by positivity)
  rcases hL_ev with ⟨J₀, hJ₀⟩
  have hlo_L : |L (2 * J₀ + 1) - poissonPMFReal lam k| < ε / 2 := by
    simpa [Real.dist_eq] using hJ₀ (2 * J₀ + 1) (by omega)
  have hhi_L : |L (2 * J₀) - poissonPMFReal lam k| < ε / 2 := by
    simpa [Real.dist_eq] using hJ₀ (2 * J₀) (by omega)
  rcases Metric.tendsto_atTop.mp (hA_tendsto (2 * J₀ + 1)) (ε / 2) (by positivity) with ⟨N₁, hN₁⟩
  rcases Metric.tendsto_atTop.mp (hA_tendsto (2 * J₀)) (ε / 2) (by positivity) with ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have h1 : |A (2 * J₀ + 1) n - L (2 * J₀ + 1)| < ε / 2 := by
    simpa [Real.dist_eq] using hN₁ n (le_trans (le_max_left _ _) hn)
  have h2 : |A (2 * J₀) n - L (2 * J₀)| < ε / 2 := by
    simpa [Real.dist_eq] using hN₂ n (le_trans (le_max_right _ _) hn)
  have hb := h_bonf n J₀
  rw [Real.dist_eq, abs_lt]
  rw [abs_lt] at hlo_L hhi_L h1 h2
  constructor <;> linarith

private lemma abs_linearProb_sub_le {n : ℕ} (X Y : n.Partition → ℕ) (k : ℕ) :
    |linearProb n (fun p ↦ X p = k) - linearProb n (fun p ↦ Y p = k)| ≤
      linearProb n (fun p ↦ X p ≠ Y p) := by
  classical
  simp only [linearProb_eq_div_card]
  have hsub1 : (Finset.univ.filter fun p ↦ X p = k) ⊆
      (Finset.univ.filter fun p ↦ Y p = k) ∪ (Finset.univ.filter fun p ↦ X p ≠ Y p) := by
    intro p hp
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    by_cases h : X p = Y p
    · left; omega
    · right; exact h
  have hsub2 : (Finset.univ.filter fun p ↦ Y p = k) ⊆
      (Finset.univ.filter fun p ↦ X p = k) ∪ (Finset.univ.filter fun p ↦ X p ≠ Y p) := by
    intro p hp
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    by_cases h : X p = Y p
    · left; omega
    · right; exact h
  have hc1 : ((Finset.univ.filter fun p ↦ X p = k).card : ℝ) ≤
      ((Finset.univ.filter fun p ↦ Y p = k).card : ℝ) +
        ((Finset.univ.filter fun p ↦ X p ≠ Y p).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub1).trans (Finset.card_union_le _ _)
  have hc2 : ((Finset.univ.filter fun p ↦ Y p = k).card : ℝ) ≤
      ((Finset.univ.filter fun p ↦ X p = k).card : ℝ) +
        ((Finset.univ.filter fun p ↦ X p ≠ Y p).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub2).trans (Finset.card_union_le _ _)
  have hden : |(Fintype.card n.Partition : ℝ)| = (Fintype.card n.Partition : ℝ) :=
    abs_of_nonneg (Nat.cast_nonneg _)
  rw [← sub_div, abs_div, hden]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [abs_le]
  constructor <;> linarith

/-! ### Main results: Fristedt's Poisson limit theorem and non-vacuity witness -/

/-- Fristedt's Poisson limit theorem for linear integer partitions: under the uniform probability
measure on integer partitions of `n`, the number of parts strictly greater than
`fristedtThreshold c n` converges in distribution to the Poisson distribution with parameter
`exp (-c)`. -/
theorem theorem1_fristedt (c : ℝ) (k : ℕ) :
    Tendsto
      (fun n : ℕ ↦ linearProb n (fun p ↦ linearLargeParts (fristedtThreshold c n) p = k))
      atTop (𝓝 (poissonPMFReal (Real.exp (-c)) k)) := by
  have hdiff : Tendsto (fun n : ℕ ↦
      linearProb n (fun p ↦ linearLargeParts (fristedtThreshold c n) p = k) -
        linearProb n (fun p ↦ distinctLargeParts (thresholdFloor c n) p = k)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_prob_linear_ne_distinct c)
    exact Eventually.of_forall fun n ↦
      abs_linearProb_sub_le (linearLargeParts (fristedtThreshold c n))
        (distinctLargeParts (thresholdFloor c n)) k
  have h := (tendsto_prob_distinctLargeParts c k).add hdiff
  rw [add_zero] at h
  refine h.congr fun n ↦ ?_
  ring

/-- Reformulation of Fristedt's Poisson limit theorem in terms of Mathlib's
`ProbabilityTheory.poissonMeasure`. -/
theorem theorem1_fristedt_poissonMeasure (c : ℝ) (k : ℕ) :
    Tendsto
      (fun n : ℕ ↦ linearProb n (fun p ↦ linearLargeParts (fristedtThreshold c n) p = k))
      atTop
      (𝓝 ((ProbabilityTheory.poissonMeasure (Real.toNNReal (Real.exp (-c))) {k}).toReal)) := by
  have hmeas :
      (ProbabilityTheory.poissonMeasure (Real.toNNReal (Real.exp (-c))) {k}).toReal =
        poissonPMFReal (Real.exp (-c)) k := by
    rw [ProbabilityTheory.poissonMeasure_singleton, ENNReal.toReal_ofReal (by positivity),
      Real.coe_toNNReal _ (Real.exp_nonneg (-c)), poissonPMFReal_def]
  rw [hmeas]
  exact theorem1_fristedt c k

/-- Non-vacuity witness for linear-partition large-part counts and uniform probabilities:
for `n = 5` and threshold `m = 2`, the statistic `linearLargeParts 2` takes distinct values on
`Nat.Partition 5`, and `linearProb 5 (fun p ↦ linearLargeParts 2 p = 1)` lies strictly between
`0` and `1`. -/
theorem linearLargeParts_nondegenerate_witness :
    (∃ p₁ p₂ : Nat.Partition 5, linearLargeParts 2 p₁ = 1 ∧ linearLargeParts 2 p₂ = 0) ∧
      0 < linearProb 5 (fun p ↦ linearLargeParts 2 p = 1) ∧
      linearProb 5 (fun p ↦ linearLargeParts 2 p = 1) < 1 := by
  classical
  let p₁ : Nat.Partition 5 :=
    { parts := {5}, parts_pos := fun h ↦ by simp at h; omega, parts_sum := by simp }
  let p₂ : Nat.Partition 5 :=
    { parts := {2, 2, 1}, parts_pos := fun h ↦ by simp at h; omega, parts_sum := by decide }
  have hfl : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
  have hp₁ : linearLargeParts 2 p₁ = 1 := by
    rw [linearLargeParts_eq_filter_floor (by norm_num : (0 : ℝ) ≤ 2), hfl]; decide
  have hp₂ : linearLargeParts 2 p₂ = 0 := by
    rw [linearLargeParts_eq_filter_floor (by norm_num : (0 : ℝ) ≤ 2), hfl]; decide
  have hcard_pos : 0 < (Finset.univ.filter fun p : Nat.Partition 5 ↦
      linearLargeParts 2 p = 1).card :=
    Finset.card_pos.mpr ⟨p₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₁⟩⟩
  have hcard_lt : (Finset.univ.filter fun p : Nat.Partition 5 ↦
      linearLargeParts 2 p = 1).card < Fintype.card (Nat.Partition 5) := by
    rw [← Finset.card_univ]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
    intro heq
    have hmem : p₂ ∈ Finset.univ.filter fun p : Nat.Partition 5 ↦ linearLargeParts 2 p = 1 := by
      rw [heq]; exact Finset.mem_univ _
    have := (Finset.mem_filter.mp hmem).2
    omega
  have htot_pos : (0 : ℝ) < (Fintype.card (Nat.Partition 5) : ℝ) := by
    exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le _) hcard_lt
  refine ⟨⟨p₁, p₂, hp₁, hp₂⟩, ?_, ?_⟩
  · rw [linearProb_eq_div_card]
    exact div_pos (by exact_mod_cast hcard_pos) htot_pos
  · rw [linearProb_eq_div_card, div_lt_one htot_pos]
    exact_mod_cast hcard_lt

end

end Papers.arxiv_2003_11577
