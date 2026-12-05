module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinyuan Jia, Yupei Liu, Xiaoyu Cao, Neil
   Zhenqiang Gong, "Certified Robustness of Nearest Neighbors against Data Poisoning and
   Backdoor Attacks", arXiv:2012.03765, https://arxiv.org/abs/2012.03765. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_03765.Defs

import Mathlib.Tactic.Linarith

/-!
# Individual Certification of kNN and rNN (Theorems 1 and 2)

This module formalizes Section 3.1 and Appendices A–B of
Jinyuan Jia, Yupei Liu, Xiaoyu Cao, and Neil Zhenqiang Gong,
*"Certified Robustness of Nearest Neighbors against Data Poisoning and Backdoor Attacks"*
(`arXiv:2012.03765`):

- Neighborhood stability under multiset data poisoning for both rNN (`rnnNeighbors_sub_card_le`)
  and kNN with deterministic collision-free tie-breaking (`knnNeighbors_sub_card_le`).
- **Theorem 1** (`\label{nn_certified_theorem}`, Appendix A): certified invariance of the
  predicted label for kNN (`knn_certified_prediction`) and rNN (`rnn_certified_prediction`),
  together with tightness of the certified radius for rNN (`rnn_certifiedRadius_sharp`).
- **Theorem 2** (`\label{theorem_of_ic_aggregate}`, Appendix B): individual certification lower
  bound on `CA(e)` for kNN (`knn_individual_certification`) and rNN
  (`rnn_individual_certification`).

All results are proved strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2012_03765

/-! ### Neighborhood Stability under Data Poisoning -/

/-- Under rNN, the number of neighbors removed when passing from `D` to `D'` is at most
`poisoningSize D D'`. -/
theorem rnnNeighbors_sub_card_le {X L : Type*} [PseudoMetricSpace X]
    [DecidableEq X] [DecidableEq L]
    (r : ℝ) (D D' : Multiset (X × L)) (x : X) :
    (rnnNeighbors r D x - rnnNeighbors r D' x).card ≤ poisoningSize D D' := by
  rw [← rnnNeighbors_sub]
  exact le_trans (Multiset.card_le_card (rnnNeighbors_le r (D - D') x))
    (card_sub_le_poisoningSize D D')

/-- Under rNN, the number of neighbors added when passing from `D` to `D'` is at most
`poisoningSize D D'`. -/
theorem rnnNeighbors_sub_right_card_le {X L : Type*} [PseudoMetricSpace X]
    [DecidableEq X] [DecidableEq L]
    (r : ℝ) (D D' : Multiset (X × L)) (x : X) :
    (rnnNeighbors r D' x - rnnNeighbors r D x).card ≤ poisoningSize D D' := by
  rw [poisoningSize_comm]
  exact rnnNeighbors_sub_card_le r D' D x

/-- General prefix stability: for any injective key into a linear order, the multiset difference
between the `k` smallest elements of `D` and `D'` has cardinality at most `poisoningSize D D'`. -/
theorem topKBy_sub_card_le {α β : Type*} [LinearOrder β] [DecidableEq α]
    (key : α ↪ β) (k : ℕ) (D D' : Multiset α) :
    (topKBy key k D - topKBy key k D').card ≤ poisoningSize D D' := by
  set M₁ := topKBy key k D
  set M₂ := topKBy key k D'
  set C := D ∩ D'
  have hCD : C ≤ D := Multiset.inter_le_left
  have hCD' : C ≤ D' := Multiset.inter_le_right
  set m₁ := (M₁ ∩ C).card
  set m₂ := (M₂ ∩ C).card
  have hpref1 : M₁ ∩ C = topKBy key m₁ C := topKBy_inter_eq_topKBy key k hCD
  have hpref2 : M₂ ∩ C = topKBy key m₂ C := topKBy_inter_eq_topKBy key k hCD'
  -- The smaller prefix of `C` lies in both `M₁` and `M₂`.
  have hmin_le : topKBy key (min m₁ m₂) C ≤ M₁ ∩ M₂ := by
    refine Multiset.le_inter ?_ ?_
    · calc
        topKBy key (min m₁ m₂) C ≤ topKBy key m₁ C := topKBy_mono_k key (min_le_left _ _) C
        _ = M₁ ∩ C := hpref1.symm
        _ ≤ M₁ := Multiset.inter_le_left
    · calc
        topKBy key (min m₁ m₂) C ≤ topKBy key m₂ C := topKBy_mono_k key (min_le_right _ _) C
        _ = M₂ ∩ C := hpref2.symm
        _ ≤ M₂ := Multiset.inter_le_left
  have hm1_le_C : m₁ ≤ C.card := Multiset.card_le_card Multiset.inter_le_right
  have hm2_le_C : m₂ ≤ C.card := Multiset.card_le_card Multiset.inter_le_right
  have hinter_ge : min m₁ m₂ ≤ (M₁ ∩ M₂).card := by
    have hcard := Multiset.card_le_card hmin_le
    rw [topKBy_card] at hcard
    have hmin : min (min m₁ m₂) C.card = min m₁ m₂ :=
      min_eq_left (le_trans (min_le_left _ _) hm1_le_C)
    rwa [hmin] at hcard
  have hsub_add : (M₁ - M₂).card + (M₁ ∩ M₂).card = M₁.card := by
    rw [← Multiset.card_add]
    congr 1
    ext x
    simp only [Multiset.count_add, Multiset.count_sub, Multiset.count_inter]
    omega
  have hM1C_add : (M₁ - C).card + m₁ = M₁.card := by
    rw [← Multiset.card_add]
    congr 1
    ext x
    simp only [Multiset.count_add, Multiset.count_sub, Multiset.count_inter]
    omega
  have hM2C_add : (M₂ - C).card + m₂ = M₂.card := by
    rw [← Multiset.card_add]
    congr 1
    ext x
    simp only [Multiset.count_add, Multiset.count_sub, Multiset.count_inter]
    omega
  have hDC_add : (D - C).card + C.card = D.card := by
    rw [← Multiset.card_add]
    congr 1
    ext x
    have hcx : C.count x ≤ D.count x := Multiset.le_iff_count.mp hCD x
    simp only [Multiset.count_add, Multiset.count_sub]
    omega
  have hD'C_add : (D' - C).card + C.card = D'.card := by
    rw [← Multiset.card_add]
    congr 1
    ext x
    have hcx : C.count x ≤ D'.count x := Multiset.le_iff_count.mp hCD' x
    simp only [Multiset.count_add, Multiset.count_sub]
    omega
  have hM1_sub_le : (M₁ - C).card ≤ (D - C).card := by
    refine Multiset.card_le_card ?_
    rw [Multiset.le_iff_count]
    intro x
    have hle : M₁.count x ≤ D.count x := Multiset.le_iff_count.mp (topKBy_le key k D) x
    simp only [Multiset.count_sub]
    omega
  have hM2_sub_le : (M₂ - C).card ≤ (D' - C).card := by
    refine Multiset.card_le_card ?_
    rw [Multiset.le_iff_count]
    intro x
    have hle : M₂.count x ≤ D'.count x := Multiset.le_iff_count.mp (topKBy_le key k D') x
    simp only [Multiset.count_sub]
    omega
  have hM1_card : M₁.card = min k D.card := topKBy_card key k D
  have hM2_card : M₂.card = min k D'.card := topKBy_card key k D'
  have hS : poisoningSize D D' = max D'.card D.card - C.card := by
    rw [poisoningSize_eq_max_card_sub_inter]
    have hcomm : D' ∩ D = C := Multiset.inter_comm D' D
    rw [hcomm]
  rw [hS]
  omega

/-- Under kNN with deterministic collision-free ranking `rank`, the number of neighbors removed
when passing from `D` to `D'` is at most `poisoningSize D D'`. -/
theorem knnNeighbors_sub_card_le {X L R : Type*} [PseudoMetricSpace X] [LinearOrder R]
    [DecidableEq X] [DecidableEq L]
    (rank : X × L ↪ R) (k : ℕ) (D D' : Multiset (X × L)) (x : X) :
    (knnNeighbors rank k D x - knnNeighbors rank k D' x).card ≤ poisoningSize D D' := by
  rw [knnNeighbors_eq_topKBy, knnNeighbors_eq_topKBy]
  exact topKBy_sub_card_le (knnKeyEmbedding rank x) k D D'

/-- Under kNN with deterministic collision-free ranking `rank`, the number of neighbors added
when passing from `D` to `D'` is at most `poisoningSize D D'`. -/
theorem knnNeighbors_sub_right_card_le {X L R : Type*} [PseudoMetricSpace X] [LinearOrder R]
    [DecidableEq X] [DecidableEq L]
    (rank : X × L ↪ R) (k : ℕ) (D D' : Multiset (X × L)) (x : X) :
    (knnNeighbors rank k D' x - knnNeighbors rank k D x).card ≤ poisoningSize D D' := by
  rw [poisoningSize_comm]
  exact knnNeighbors_sub_card_le rank k D' D x

/-! ### Vote Perturbation and Theorem 1 -/

/-- If the two directional multiset differences between `N` and `N'` each have size at most `S`,
then every label's vote count changes by at most `S`. -/
theorem voteCount_bounds_of_sub_le {X L : Type*} [DecidableEq X] [DecidableEq L]
    {N N' : Multiset (X × L)} {S : ℕ}
    (h1 : (N - N').card ≤ S) (h2 : (N' - N).card ≤ S) (l : L) :
    (voteCount N l : ℤ) - (S : ℤ) ≤ (voteCount N' l : ℤ) ∧
      (voteCount N' l : ℤ) ≤ (voteCount N l : ℤ) + (S : ℤ) := by
  have hb1 := voteCount_sub_le_card_sub N N' l
  have hb2 := voteCount_sub_le_card_sub N' N l
  omega

/-- General majority-vote invariance: if `N` and `N'` differ by at most `S` removed and `S` added
voters, and `S ≤ certifiedRadius N`, then `majorityVote N' = majorityVote N`. -/
theorem majorityVote_eq_of_sub_card_le {X L : Type*} [Fintype L] [LinearOrder L] [Nontrivial L]
    [DecidableEq X]
    {N N' : Multiset (X × L)} {S : ℕ}
    (h1 : (N - N').card ≤ S) (h2 : (N' - N).card ≤ S)
    (hS : (S : ℤ) ≤ certifiedRadius N) :
    majorityVote N' = majorityVote N := by
  set a := majorityVote N with ha_def
  have h2S : 2 * (S : ℤ) < (voteCount N a : ℤ) - (voteCount N (runnerUpLabel N) : ℤ) +
      if runnerUpLabel N < a then 1 else 0 :=
    (le_certifiedRadius_iff N S).mp hS
  rw [majorityVote_eq_iff]
  intro l hl
  have hcomp := tieAdjustedMargin_le_competitor N hl
  rw [← ha_def] at hcomp
  have ha_lo := (voteCount_bounds_of_sub_le h1 h2 a).1
  have hl_hi := (voteCount_bounds_of_sub_le h1 h2 l).2
  by_cases hla : l < a
  · simp only [hla, ↓reduceIte] at hcomp
    have hle : voteCount N' l ≤ voteCount N' a := by omega
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, hla⟩
  · simp only [hla, ↓reduceIte] at hcomp
    exact Or.inl (by omega)

/-- **Theorem 1 (kNN case)** (`\label{nn_certified_theorem}`, Appendix A of `arXiv:2012.03765`):
for any poisoned training dataset `D_tr'` with `poisoningSize D_tr D_tr' ≤ certifiedRadius`,
kNN with deterministic tie-breaking `rank` predicts the same label `a` for `x`. -/
theorem knn_certified_prediction {X L R : Type*} [PseudoMetricSpace X] [LinearOrder R]
    [Fintype L] [LinearOrder L] [Nontrivial L]
    (rank : X × L ↪ R) (k : ℕ) (D_tr D_tr' : Multiset (X × L)) (x : X)
    (hS : (poisoningSize D_tr D_tr' : ℤ) ≤ certifiedRadius (knnNeighbors rank k D_tr x)) :
    knnPredict rank k D_tr' x = knnPredict rank k D_tr x := by
  classical
  rw [knnPredict_eq_majorityVote, knnPredict_eq_majorityVote]
  exact majorityVote_eq_of_sub_card_le
    (knnNeighbors_sub_card_le rank k D_tr D_tr' x)
    (knnNeighbors_sub_right_card_le rank k D_tr D_tr' x)
    hS

/-- **Theorem 1 (rNN case)** (`\label{nn_certified_theorem}`, Appendix A of `arXiv:2012.03765`):
for any poisoned training dataset `D_tr'` with `poisoningSize D_tr D_tr' ≤ certifiedRadius`,
rNN with radius `r` predicts the same label `a` for `x`. -/
theorem rnn_certified_prediction {X L : Type*} [PseudoMetricSpace X]
    [Fintype L] [LinearOrder L] [Nontrivial L]
    (r : ℝ) (D_tr D_tr' : Multiset (X × L)) (x : X)
    (hS : (poisoningSize D_tr D_tr' : ℤ) ≤ certifiedRadius (rnnNeighbors r D_tr x)) :
    rnnPredict r D_tr' x = rnnPredict r D_tr x := by
  classical
  rw [rnnPredict_eq_majorityVote, rnnPredict_eq_majorityVote]
  exact majorityVote_eq_of_sub_card_le
    (rnnNeighbors_sub_card_le r D_tr D_tr' x)
    (rnnNeighbors_sub_right_card_le r D_tr D_tr' x)
    hS

/-- Sharpness of Theorem 1 for rNN: whenever `0 ≤ r`, there exists a poisoned training dataset
`D_tr'` of poisoning size exactly `certifiedRadius + 1` on which rNN changes its prediction. -/
theorem rnn_certifiedRadius_sharp {X L : Type*} [PseudoMetricSpace X]
    [Fintype L] [LinearOrder L] [Nontrivial L]
    {r : ℝ} (hr : 0 ≤ r) (D_tr : Multiset (X × L)) (x : X) :
    ∃ D_tr' : Multiset (X × L),
      (poisoningSize D_tr D_tr' : ℤ) = certifiedRadius (rnnNeighbors r D_tr x) + 1 ∧
        rnnPredict r D_tr' x ≠ rnnPredict r D_tr x := by
  classical
  set N := rnnNeighbors r D_tr x
  set a := majorityVote N with ha_def
  set b := runnerUpLabel N with hb_def
  have hab : b ≠ a := runnerUpLabel_ne_majorityVote N
  have hrnn_nonneg : (0 : ℤ) ≤ certifiedRadius N := certifiedRadius_nonneg N
  set e₁ : ℕ := (certifiedRadius N + 1).toNat
  have he₁_cast : (e₁ : ℤ) = certifiedRadius N + 1 := Int.toNat_of_nonneg (by omega)
  have hnot_le : ¬ ((e₁ : ℤ) ≤ certifiedRadius N) := by omega
  have h2e₁_ge : (voteCount N a : ℤ) - (voteCount N b : ℤ) +
      (if b < a then 1 else 0) ≤ 2 * (e₁ : ℤ) := by
    have hiff := (le_certifiedRadius_iff N e₁).not.mp hnot_le
    rw [← ha_def, ← hb_def] at hiff
    omega
  have h2e₁_le : 2 * (e₁ : ℤ) ≤ (voteCount N a : ℤ) - (voteCount N b : ℤ) +
      (if b < a then 1 else 0) + 1 := by
    have hprev : ((e₁ - 1 : ℕ) : ℤ) ≤ certifiedRadius N := by omega
    have hlt := (le_certifiedRadius_iff N (e₁ - 1)).mp hprev
    rw [← ha_def, ← hb_def] at hlt
    omega
  have hdist_x : dist x x ≤ r := by simpa only [dist_self] using hr
  by_cases hsa : voteCount N a = 0
  · have hsb : voteCount N b = 0 :=
      Nat.eq_zero_of_le_zero (hsa ▸ voteCount_le_majorityVote N b)
    have hba : b < a := by
      have h1 := one_le_tieAdjustedMargin N
      rw [← ha_def, ← hb_def] at h1
      simp only [hsa, hsb] at h1
      split_ifs at h1 with hlt
      · exact hlt
      · omega
    have he₁_eq_one : e₁ = 1 := by
      simp only [hsa, hsb, hba, ↓reduceIte] at h2e₁_ge h2e₁_le
      omega
    have hne : rnnPredict r ((x, b) ::ₘ D_tr) x ≠ rnnPredict r D_tr x := by
      rw [rnnPredict_eq_majorityVote, rnnPredict_eq_majorityVote, rnnNeighbors_cons]
      simp only [hdist_x, ↓reduceIte]
      intro heq
      have hle := voteCount_le_majorityVote ((x, b) ::ₘ N) b
      rw [heq, ← ha_def] at hle
      simp only [voteCount_cons, ↓reduceIte, hab, add_zero, hsa, hsb] at hle
      omega
    refine ⟨(x, b) ::ₘ D_tr, ?_, hne⟩
    have hle1 : poisoningSize D_tr ((x, b) ::ₘ D_tr) ≤ 1 :=
      poisoningSize_le_one_of_isSingleEdit (IsSingleEdit.add D_tr (x, b))
    have hgt : ¬ ((poisoningSize D_tr ((x, b) ::ₘ D_tr) : ℤ) ≤ certifiedRadius N) := fun h ↦
      hne (rnn_certified_prediction r D_tr ((x, b) ::ₘ D_tr) x h)
    omega
  · have he₁_le_sa : e₁ ≤ voteCount N a := by
      split_ifs at h2e₁_le <;> omega
    obtain ⟨R, hRleN, hRcard, hRlbl⟩ := exists_submultiset_of_le_voteCount N a he₁_le_sa
    have hRleD : R ≤ D_tr := le_trans hRleN (rnnNeighbors_le r D_tr x)
    set A : Multiset (X × L) := Multiset.replicate e₁ (x, b)
    set D_tr' : Multiset (X × L) := (D_tr - R) + A
    have hS_le : poisoningSize D_tr D_tr' ≤ e₁ := by
      rw [poisoningSize_eq_max_sub]
      have hsub1 : D_tr - D_tr' ≤ R := by
        rw [Multiset.le_iff_count]
        intro p
        have hRp : R.count p ≤ D_tr.count p := Multiset.le_iff_count.mp hRleD p
        simp only [D_tr', Multiset.count_sub, Multiset.count_add]
        omega
      have hsub2 : D_tr' - D_tr ≤ A := by
        rw [Multiset.le_iff_count]
        intro p
        simp only [D_tr', Multiset.count_sub, Multiset.count_add]
        omega
      have hc1 : (D_tr - D_tr').card ≤ e₁ := hRcard ▸ Multiset.card_le_card hsub1
      have hc2 : (D_tr' - D_tr).card ≤ e₁ := by
        simpa only [A, Multiset.card_replicate] using Multiset.card_le_card hsub2
      exact max_le hc1 hc2
    have hN'_eq : rnnNeighbors r D_tr' x = (N - R) + A := by
      have hR_rnn : rnnNeighbors r R x = R := by
        rw [rnnNeighbors_eq_filter, Multiset.filter_eq_self]
        intro p hp
        exact (mem_rnnNeighbors.mp (Multiset.mem_of_le hRleN hp)).2
      have hA_rnn : rnnNeighbors r A x = A := by
        rw [rnnNeighbors_eq_filter, Multiset.filter_eq_self]
        intro p hp
        have hp' : p = (x, b) := Multiset.eq_of_mem_replicate hp
        simpa only [hp'] using hdist_x
      simp only [D_tr', rnnNeighbors_add, rnnNeighbors_sub, hR_rnn, hA_rnn]
      rfl
    have hRa : voteCount R a = e₁ :=
      (voteCount_eq_card_of_forall_eq hRlbl).trans hRcard
    have hRb : voteCount R b = 0 :=
      voteCount_eq_zero_of_forall_ne fun p hp hpb ↦ hab (hpb.symm.trans (hRlbl p hp))
    have hAa : voteCount A a = 0 :=
      voteCount_eq_zero_of_forall_ne fun p hp ↦ by
        have hp' : p = (x, b) := Multiset.eq_of_mem_replicate hp
        simpa only [hp'] using hab
    have hAb : voteCount A b = e₁ := by
      have hall : ∀ p ∈ A, p.2 = b := fun p hp ↦ by
        have hp' : p = (x, b) := Multiset.eq_of_mem_replicate hp
        simp only [hp']
      simpa only [A, Multiset.card_replicate] using voteCount_eq_card_of_forall_eq hall
    have hNR_add : (N - R) + R = N := by
      ext p
      have hRp : R.count p ≤ N.count p := Multiset.le_iff_count.mp hRleN p
      simp only [Multiset.count_add, Multiset.count_sub]
      omega
    have hvc_a : voteCount (rnnNeighbors r D_tr' x) a = voteCount N a - e₁ := by
      rw [hN'_eq, voteCount_add, hAa, add_zero]
      have hsum := congrArg (fun M ↦ voteCount M a) hNR_add
      rw [voteCount_add, hRa] at hsum
      omega
    have hvc_b : voteCount (rnnNeighbors r D_tr' x) b = voteCount N b + e₁ := by
      rw [hN'_eq, voteCount_add, hAb]
      have hsum := congrArg (fun M ↦ voteCount M b) hNR_add
      rw [voteCount_add, hRb, add_zero] at hsum
      omega
    have hne : rnnPredict r D_tr' x ≠ rnnPredict r D_tr x := by
      rw [rnnPredict_eq_majorityVote, rnnPredict_eq_majorityVote]
      intro heq
      have hbeats := (majorityVote_eq_iff (rnnNeighbors r D_tr' x) a).mp heq b hab
      rw [hvc_a, hvc_b] at hbeats
      by_cases hba : b < a
      · simp only [hba, ↓reduceIte] at h2e₁_ge
        rcases hbeats with hlt | ⟨_, _⟩ <;> omega
      · simp only [hba, ↓reduceIte] at h2e₁_ge
        rcases hbeats with hlt | ⟨_, hlt⟩
        · omega
        · exact hba hlt
    refine ⟨D_tr', ?_, hne⟩
    have hgt : ¬ ((poisoningSize D_tr D_tr' : ℤ) ≤ certifiedRadius N) := fun h ↦
      hne (rnn_certified_prediction r D_tr D_tr' x h)
    omega

/-! ### Theorem 2: Individual Certification -/

/-- Number of testing examples in `D_te` that are individually certified correct at poisoning size
`e` under neighborhood map `N`. -/
noncomputable def individualCertCount {X L : Type*} [Fintype L] [LinearOrder L] [Nontrivial L]
    (N : Multiset (X × L) → X → Multiset (X × L))
    (D_tr D_te : Multiset (X × L)) (e : ℕ) : ℕ :=
  (D_te.filter fun p ↦
    majorityVote (N D_tr p.1) = p.2 ∧ (e : ℤ) ≤ certifiedRadius (N D_tr p.1)).card

/-- Individual certification lower bound on `CA(e)` from Theorem 2 of `arXiv:2012.03765`:
`(∑_{(x_i, y_i) ∈ D_te} I(a_i = y_i) · I(e ≤ e_i^*)) / |D_te|`. -/
noncomputable def individualCertBound {X L : Type*} [Fintype L] [LinearOrder L] [Nontrivial L]
    (N : Multiset (X × L) → X → Multiset (X × L))
    (D_tr D_te : Multiset (X × L)) (e : ℕ) : ℝ :=
  (individualCertCount N D_tr D_te e : ℝ) / (D_te.card : ℝ)

/-- Ratio formula for `individualCertBound`. -/
theorem individualCertBound_eq_div {X L : Type*} [Fintype L] [LinearOrder L] [Nontrivial L]
    (N : Multiset (X × L) → X → Multiset (X × L))
    (D_tr D_te : Multiset (X × L)) (e : ℕ) :
    individualCertBound N D_tr D_te e =
      (individualCertCount N D_tr D_te e : ℝ) / (D_te.card : ℝ) := by
  rfl

/-- Cardinality characterization of `individualCertCount`. -/
theorem individualCertCount_eq_card_filter {X L : Type*}
    [Fintype L] [LinearOrder L] [Nontrivial L]
    (N : Multiset (X × L) → X → Multiset (X × L))
    (D_tr D_te : Multiset (X × L)) (e : ℕ) :
    individualCertCount N D_tr D_te e =
      (D_te.filter fun p ↦
        majorityVote (N D_tr p.1) = p.2 ∧ (e : ℤ) ≤ certifiedRadius (N D_tr p.1)).card := by
  rfl

/-- Equivalence between `individualCertCount` and the indicator-product sum
`∑_{(x_i, y_i) ∈ D_te} I(a_i = y_i) · I(e ≤ e_i^*)`. -/
theorem individualCertCount_eq_sum_indicator {X L : Type*}
    [Fintype L] [LinearOrder L] [Nontrivial L]
    (N : Multiset (X × L) → X → Multiset (X × L))
    (D_tr D_te : Multiset (X × L)) (e : ℕ) :
    (individualCertCount N D_tr D_te e : ℝ) =
      (D_te.map fun p ↦
        (if majorityVote (N D_tr p.1) = p.2 then (1 : ℝ) else 0) *
        (if (e : ℤ) ≤ certifiedRadius (N D_tr p.1) then (1 : ℝ) else 0)).sum := by
  induction D_te using Multiset.induction with
  | empty =>
    simp only [individualCertCount, Multiset.filter_zero, Multiset.card_zero, Nat.cast_zero,
      Multiset.map_zero, Multiset.sum_zero]
  | cons p s ih =>
    simp only [individualCertCount, Multiset.filter_cons, Multiset.map_cons, Multiset.sum_cons]
    by_cases h1 : majorityVote (N D_tr p.1) = p.2 <;>
      by_cases h2 : (e : ℤ) ≤ certifiedRadius (N D_tr p.1)
    · simp only [h1, h2, and_self, ↓reduceIte, Multiset.singleton_add, Multiset.card_cons,
        Nat.cast_add, Nat.cast_one, mul_one, add_comm]
      exact congrArg (1 + ·) ih
    · simp only [h1, h2, and_false, ↓reduceIte, zero_add, mul_zero]
      exact ih
    · simp only [h1, h2, false_and, ↓reduceIte, zero_add, zero_mul]
      exact ih
    · simp only [h1, h2, and_self, ↓reduceIte, zero_add, zero_mul]
      exact ih

/-- General individual certification lower bound for any majority-vote nearest neighbor algorithm
whose predicted label is invariant whenever `poisoningSize D_tr D_tr' ≤ certifiedRadius`. -/
theorem individual_certification_of_invariance {X L : Type*}
    [Fintype L] [LinearOrder L] [Nontrivial L]
    (N : Multiset (X × L) → X → Multiset (X × L))
    (M : Multiset (X × L) → X → L)
    (hcert : ∀ (D_tr D_tr' : Multiset (X × L)) (x : X),
      (poisoningSize D_tr D_tr' : ℤ) ≤ certifiedRadius (N D_tr x) →
        M D_tr' x = majorityVote (N D_tr x))
    (D_tr D_te : Multiset (X × L)) (e : ℕ) :
    individualCertBound N D_tr D_te e ≤ certifiedAccuracy M D_tr D_te e := by
  rw [le_certifiedAccuracy_iff]
  intro D_tr' hS
  rw [individualCertBound]
  refine div_le_accuracy M D_tr' D_te ?_
  exact Nat.cast_le.mpr (card_filter_le_correctCount M D_tr' D_te _ fun p _ ⟨hpred, hrad⟩ ↦ by
    have hS' : (poisoningSize D_tr D_tr' : ℤ) ≤ certifiedRadius (N D_tr p.1) :=
      le_trans (Int.ofNat_le.mpr hS) hrad
    rw [hcert D_tr D_tr' p.1 hS', hpred])

/-- **Theorem 2 (Individual Certification — kNN)** (`\label{theorem_of_ic_aggregate}`, Appendix B
of `arXiv:2012.03765`): lower bound on `CA(e)` for `k`-nearest neighbors with deterministic
tie-breaking ranking `rank`. -/
theorem knn_individual_certification {X L R : Type*} [PseudoMetricSpace X] [LinearOrder R]
    [Fintype L] [LinearOrder L] [Nontrivial L]
    (rank : X × L ↪ R) (k : ℕ) (D_tr D_te : Multiset (X × L)) (e : ℕ) :
    individualCertBound (knnNeighbors rank k) D_tr D_te e ≤
      certifiedAccuracy (knnPredict rank k) D_tr D_te e :=
  individual_certification_of_invariance (knnNeighbors rank k) (knnPredict rank k)
    (fun D_tr D_tr' x hS ↦ by
      rw [← knnPredict_eq_majorityVote]
      exact knn_certified_prediction rank k D_tr D_tr' x hS)
    D_tr D_te e

/-- **Theorem 2 (Individual Certification — rNN)** (`\label{theorem_of_ic_aggregate}`, Appendix B
of `arXiv:2012.03765`): lower bound on `CA(e)` for radius nearest neighbors with radius `r`. -/
theorem rnn_individual_certification {X L : Type*} [PseudoMetricSpace X]
    [Fintype L] [LinearOrder L] [Nontrivial L]
    (r : ℝ) (D_tr D_te : Multiset (X × L)) (e : ℕ) :
    individualCertBound (rnnNeighbors r) D_tr D_te e ≤
      certifiedAccuracy (rnnPredict r) D_tr D_te e :=
  individual_certification_of_invariance (rnnNeighbors r) (rnnPredict r)
    (fun D_tr D_tr' x hS ↦ by
      rw [← rnnPredict_eq_majorityVote]
      exact rnn_certified_prediction r D_tr D_tr' x hS)
    D_tr D_te e

end Papers.arxiv_2012_03765
