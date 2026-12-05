module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar El Housni, Vineet Goyal, David Shmoys,
   "On the Power of Static Assignment Policies for Robust Facility Location Problems",
   arXiv:2011.04925v1, https://arxiv.org/abs/2011.04925v1. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_04925.SoftCapacitatedPartition

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Static Assignment Policies for Soft-Capacitated Robust Facility Location

This module formalizes the per-class static assignment and cardinality bounds (Lemmas 2–4), the
$O(\log k / \log \log k)$-approximation guarantee of static assignment policies for `(LP-SCRFL)`
(Theorem 2) together with exact static optimality for $k = 1$ and constant-factor approximation
for $k = 2$, and the strict gap instance showing static policies are not optimal in general for
`(LP-SCRFL)`.

## Main declarations

- `lemma_C1`, `lemma_C2`, `lemma_C3`: per-class static assignment and cardinality bounds
  (Lemmas 2–4).
- `exists_static_scrfl_bound_of_alpha`, `exists_static_scrfl_log_approx`,
  `exists_static_scrfl_exact_of_le_one`: parameterized and $O(\log k / \log \log k)$ static
  approximation bounds (Theorem 2), plus exact static optimality for $k = 1$.
- `optStaticSCRFL_le_log_approx_optLPSCRFL`, `optStaticSCRFL_eq_optLPSCRFL_of_eq_one`,
  `optStaticSCRFL_le_const_optLPSCRFL_of_eq_two`: optimal objective value bounds comparing
  `(Static-SCRFL)` and `(LP-SCRFL)`.
- `exists_optLPSCRFL_lt_optStaticSCRFL`: concrete instance demonstrating that static assignment
  policies are strictly suboptimal in general for `(LP-SCRFL)`.

## Source correspondence

- `samplepaper.tex` (`arXiv:2011.04925v1`):
  - Section 1.1 (lines 197–199) and Section 3.2 (lines 759–787): Theorem 2.
  - Section 3.1 (line 522): strict suboptimality of static assignment policies for `(LP-SCRFL)`.
  - Section 3.2 (lines 655–691): Lemma 2.
  - Section 3.2 (lines 694–729): Lemma 3.
  - Section 3.2 (lines 733–748): Lemma 4.
-/

public section

namespace Papers.arxiv_2011_04925

open scoped BigOperators

section BallHelpers

private lemma mem_clientBallIn {C X : Type*} [PseudoMetricSpace X]
    {remC : Finset C} {locC : C → X} {r : ℝ} {j j' : C} {m : ℕ} :
    j' ∈ clientBallIn remC locC r j m ↔ j' ∈ remC ∧ distCC locC j j' ≤ (m : ℝ) * r := by
  classical rw [clientBallIn_def]; simp

private lemma mem_facBallIn {F C X : Type*} [PseudoMetricSpace X]
    {remF : Finset F} {locF : F → X} {locC : C → X} {r : ℝ} {j : C} {m : ℕ} {i : F} :
    i ∈ facBallIn remF locF locC r j m ↔ i ∈ remF ∧ distFC locF locC i j ≤ (m : ℝ) * r := by
  classical rw [facBallIn_def]; simp

end BallHelpers

section ClassLemmas

private lemma pairwise_getElem_disjoint {α β : Type*} {l : List α}
    {f : α → Finset β} (hpw : l.Pairwise (fun a b => Disjoint (f a) (f b)))
    {d : α} {t₁ t₂ : ℕ} (ht₁ : t₁ < l.length) (ht₂ : t₂ < l.length) (hne : t₁ ≠ t₂) :
    Disjoint (f (l[t₁]?.getD d)) (f (l[t₂]?.getD d)) := by
  simp only [List.getElem?_eq_getElem ht₁, List.getElem?_eq_getElem ht₂, Option.getD_some]
  have hpw' := List.pairwise_iff_getElem.1 hpw
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · exact hpw' t₁ t₂ ht₁ ht₂ hlt
  · exact absurd rfl hne
  · exact (hpw' t₂ t₁ ht₂ ht₁ hgt).symm

/-- Static assignment bound on $C_1$: every client in $C_1$ can be served statically using at most
$x^*_i / k$ supply per facility $i$ with assignment cost at most
$(20 \log_\alpha k + 31) \cdot (\mathrm{opt}_2 / k)$. -/
theorem lemma_C1 {F C X : Type*} [Fintype F] [Fintype C] [DecidableEq C] [PseudoMetricSpace X]
    {x : F → ℝ} {y : Finset C → F → C → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hy_cov : ∀ S : Finset C, S.card ≤ k → ∀ j ∈ S, 1 ≤ ∑ i : F, y S i j)
    (hy_cap : ∀ S : Finset C, S.card ≤ k → ∀ i : F, ∑ j ∈ S, y S i j ≤ x i)
    (hy_nn : ∀ S : Finset C, S.card ≤ k → ∀ i : F, ∀ j ∈ S, 0 ≤ y S i j)
    (locF : F → X) (locC : C → X) {α : ℝ} {part : SoftClientPartition F C}
    (hpart : IsValidSoftPartition x locF locC k α
      (5 * worstCaseAssignCost locF locC y k / (k : ℝ)) part) :
    ∃ y₁ : F → C → ℝ,
      (∀ i : F, ∀ j : C, 0 ≤ y₁ i j) ∧ (∀ j ∈ part.c1, 1 ≤ ∑ i : F, y₁ i j) ∧
      (∀ i : F, ∀ j ∈ part.c1, y₁ i j ≤ x i / (k : ℝ)) ∧
      (∀ j ∈ part.c1, clientStaticCost locF locC y₁ j ≤
        (20 * Real.logb α (k : ℝ) + 31) * (worstCaseAssignCost locF locC y k / (k : ℝ))) := by
  classical
  let r := 5 * worstCaseAssignCost locF locC y k / (k : ℝ)
  let opt₂ := worstCaseAssignCost locF locC y k
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hopt₂_nonneg : 0 ≤ opt₂ := by
    dsimp [opt₂]; rw [worstCaseAssignCost_def]
    exact worstCaseScenarioValue_nonneg fun S hS => scenarioAssignCost_nonneg locF locC (hy_nn S hS)
  have hex_j : ∀ j ∈ part.c1, ∃ yj : F → ℝ,
      (∀ i : F, 0 ≤ yj i) ∧ (1 ≤ ∑ i : F, yj i) ∧ (∀ i : F, yj i ≤ x i / (k : ℝ)) ∧
      (∑ i : F, distFC locF locC i j * yj i ≤
        (20 * Real.logb α (k : ℝ) + 31) * (opt₂ / (k : ℝ))) := by
    intro j hj
    rw [isValidSoftPartition_iff] at hpart
    obtain ⟨g, _, hjg, _, hℓ_ub, hk_le, hg_ball⟩ := hpart.2.2.2.2.1 j hj
    obtain ⟨S, hSg, hScard⟩ := Finset.exists_subset_card_eq hk_le
    have hS_le_k : S.card ≤ k := le_of_eq hScard
    let s : C → ℝ := fun p => ∑ i : F, y S i p
    have hs_ge1 : ∀ p ∈ S, 1 ≤ s p := fun p hp => hy_cov S hS_le_k p hp
    let ybar : F → C → ℝ := fun i p => y S i p / s p
    have hybar_nn : ∀ i : F, ∀ p ∈ S, 0 ≤ ybar i p := fun i p hp =>
      div_nonneg (hy_nn S hS_le_k i p hp) (le_trans zero_le_one (hs_ge1 p hp))
    have hybar_le : ∀ i : F, ∀ p ∈ S, ybar i p ≤ y S i p := fun i p hp =>
      div_le_self (hy_nn S hS_le_k i p hp) (hs_ge1 p hp)
    have hybar_sum1 : ∀ p ∈ S, ∑ i : F, ybar i p = 1 := fun p hp => by
      have hspos : s p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (hs_ge1 p hp))
      exact (mul_eq_right₀ hspos).1 (by
        simp only [ybar, Finset.sum_mul, div_mul_cancel₀ _ hspos, s])
    let yj : F → ℝ := fun i => (1 / (k : ℝ)) * ∑ p ∈ S, ybar i p
    refine ⟨yj,
      fun i => mul_nonneg (by positivity) (Finset.sum_nonneg fun p hp => hybar_nn i p hp), ?_,
      (fun i => by
        calc yj i ≤ (1 / (k : ℝ)) * ∑ p ∈ S, y S i p :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun p hp => hybar_le i p hp) (by positivity)
          _ ≤ (1 / (k : ℝ)) * x i := mul_le_mul_of_nonneg_left (hy_cap S hS_le_k i) (by positivity)
          _ = x i / (k : ℝ) := by ring), ?_⟩
    · calc (1 : ℝ) ≤ (1 / (k : ℝ)) * ∑ _p ∈ S, (1 : ℝ) := by
              simp [Finset.sum_const, hScard, ne_of_gt hkpos]
        _ = (1 / (k : ℝ)) * ∑ p ∈ S, ∑ i : F, ybar i p := by
              congr 1; exact Finset.sum_congr rfl fun p hp => (hybar_sum1 p hp).symm
        _ = ∑ i : F, yj i := by
              conv_rhs => simp only [yj, ← Finset.mul_sum]
              rw [Finset.sum_comm]
    · have hdiam : ∀ p ∈ S, distCC locC p j ≤ 2 * ((2 * g.level - 1 : ℕ) : ℝ) * r := fun p hp => by
        have hp_ball := (mem_clientBallIn.1 (hg_ball (hSg hp))).2
        have hj_ball := (mem_clientBallIn.1 (hg_ball hjg)).2
        have htri : distCC locC p j ≤ distCC locC g.center p + distCC locC g.center j := by
          simp only [distCC_def, dist_comm (locC g.center) (locC p)]; exact dist_triangle _ _ _
        linarith
      have hcost_S : ∑ p ∈ S, ∑ i : F, distFC locF locC i p * ybar i p ≤ opt₂ :=
        calc ∑ p ∈ S, ∑ i : F, distFC locF locC i p * ybar i p
            ≤ ∑ p ∈ S, ∑ i : F, distFC locF locC i p * y S i p :=
              Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun i _ =>
                mul_le_mul_of_nonneg_left (hybar_le i p hp) (distFC_nonneg locF locC i p)
          _ = scenarioAssignCost locF locC y S := by rw [scenarioAssignCost_def, Finset.sum_comm]
          _ ≤ opt₂ := by
              dsimp [opt₂]; rw [worstCaseAssignCost_def]
              exact le_worstCaseScenarioValue (scenarioAssignCost locF locC y) hS_le_k
      have hcast_level : ((2 * g.level - 1 : ℕ) : ℝ) = 2 * (g.level : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * g.level), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      calc ∑ i : F, distFC locF locC i j * yj i
          = (1 / (k : ℝ)) * ∑ p ∈ S, ∑ i : F, distFC locF locC i j * ybar i p := by
            simp only [yj, Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => by ring
        _ ≤ (1 / (k : ℝ)) * ∑ p ∈ S, ∑ i : F,
              (distFC locF locC i p + distCC locC p j) * ybar i p :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp =>
              Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
                (distFC_le_distFC_add_distCC locF locC i j p) (hybar_nn i p hp)) (by positivity)
        _ = (1 / (k : ℝ)) * ((∑ p ∈ S, ∑ i : F, distFC locF locC i p * ybar i p) +
              ∑ p ∈ S, distCC locC p j * ∑ i : F, ybar i p) := by
            congr 1; simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ (1 / (k : ℝ)) * (opt₂ + ∑ p ∈ S, 2 * ((2 * g.level - 1 : ℕ) : ℝ) * r) :=
            mul_le_mul_of_nonneg_left (add_le_add hcost_S
              (Finset.sum_le_sum fun p hp => by rw [hybar_sum1 p hp, mul_one]; exact hdiam p hp))
              (by positivity)
        _ = (1 + 10 * ((2 * g.level - 1 : ℕ) : ℝ)) * (opt₂ / (k : ℝ)) := by
            simp only [Finset.sum_const, hScard, nsmul_eq_mul, r, opt₂]
            field_simp [ne_of_gt hkpos]; ring
        _ ≤ (20 * Real.logb α (k : ℝ) + 31) * (opt₂ / (k : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hopt₂_nonneg (le_of_lt hkpos))
            rw [hcast_level]; linarith
  choose y_choice hy_nn hy_cov hy_cap hy_cost using hex_j
  refine ⟨fun i j => if hj : j ∈ part.c1 then y_choice j hj i else 0,
    fun i j => by
      dsimp only; split_ifs with hj
      · exact hy_nn j hj i
      · exact le_rfl,
    fun j hj => by simp [hj, hy_cov j hj], fun i j hj => by simp [hj, hy_cap j hj i],
    fun j hj => by rw [clientStaticCost_def]; simp only [hj, ↓reduceDIte]; exact hy_cost j hj⟩

private lemma disjoint_foldr_union {α : Type*} [DecidableEq α] (a : Finset α) :
    ∀ (t : List (Finset α)), (∀ b ∈ t, Disjoint a b) →
      Disjoint a (t.foldr (· ∪ ·) (∅ : Finset α))
  | [], _ => Finset.disjoint_empty_right a
  | b :: s, h => Finset.disjoint_union_right.2
      ⟨h b List.mem_cons_self, disjoint_foldr_union a s fun c hc => h c (List.mem_cons_of_mem _ hc)⟩

private lemma foldr_union_card_eq_sum {α : Type*} [DecidableEq α] :
    ∀ (l : List (Finset α)), l.Pairwise Disjoint →
      (l.foldr (· ∪ ·) (∅ : Finset α)).card = (l.map Finset.card).sum
  | [], _ => by simp
  | a :: t, hpw => by
    rw [List.pairwise_cons] at hpw
    simp only [List.foldr_cons, List.map_cons, List.sum_cons,
      Finset.card_union_of_disjoint (disjoint_foldr_union a t hpw.1),
      foldr_union_card_eq_sum t hpw.2]

private lemma foldr_union_biUnion_range {α : Type*} [DecidableEq α] (l : List (Finset α)) :
    l.foldr (· ∪ ·) (∅ : Finset α) = (Finset.range l.length).biUnion fun t => l[t]?.getD ∅ := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons, List.length_cons, ih]
    ext x; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range]; constructor
    · rintro (hxa | ⟨m, hm, hxm⟩)
      · exact ⟨0, Nat.zero_lt_succ _, by simpa using hxa⟩
      · exact ⟨m + 1, Nat.succ_lt_succ hm, by simpa using hxm⟩
    · rintro ⟨_ | m, hm, hxm⟩
      · exact Or.inl (by simpa using hxm)
      · exact Or.inr ⟨m, Nat.lt_of_succ_lt_succ hm, by simpa using hxm⟩

/-- Cardinality bound on $C_2$: the set $C_2$ constructed by the iterative ball-partition
procedure has cardinality at most $k$. -/
theorem lemma_C2 {F C X : Type*} [Fintype F] [Fintype C] [DecidableEq C] [PseudoMetricSpace X]
    {x : F → ℝ} {y : Finset C → F → C → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hx_nn : ∀ i : F, 0 ≤ x i)
    (hy_cov : ∀ S : Finset C, S.card ≤ k → ∀ j ∈ S, 1 ≤ ∑ i : F, y S i j)
    (hy_cap : ∀ S : Finset C, S.card ≤ k → ∀ i : F, ∑ j ∈ S, y S i j ≤ x i)
    (hy_nn : ∀ S : Finset C, S.card ≤ k → ∀ i : F, ∀ j ∈ S, 0 ≤ y S i j)
    (locF : F → X) (locC : C → X) {α : ℝ} {part : SoftClientPartition F C}
    (hpart : IsValidSoftPartition x locF locC k α
      (5 * worstCaseAssignCost locF locC y k / (k : ℝ)) part) :
    part.c2.card ≤ k := by
  classical
  by_contra hgt; push Not at hgt
  obtain ⟨c₀, _⟩ := Finset.card_pos.1 (by omega : 0 < part.c2.card)
  let r := 5 * worstCaseAssignCost locF locC y k / (k : ℝ)
  let opt₂ := worstCaseAssignCost locF locC y k
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hopt₂_nonneg : 0 ≤ opt₂ := by
    dsimp [opt₂]; rw [worstCaseAssignCost_def]
    exact worstCaseScenarioValue_nonneg fun S hS => scenarioAssignCost_nonneg locF locC (hy_nn S hS)
  have hr_nonneg : 0 ≤ r := div_nonneg (mul_nonneg (by norm_num) hopt₂_nonneg) (le_of_lt hkpos)
  rw [isValidSoftPartition_iff] at hpart
  obtain ⟨_, _, _, _, _, hc2_eq, hg2_pw, hg2_all, _, _, _, _⟩ := hpart
  let leCard : SoftGroupC2 F C → SoftGroupC2 F C → Bool :=
    fun g₁ g₂ => decide (g₂.clients.card ≤ g₁.clients.card)
  let L := part.groups2.mergeSort leCard
  have hperm : L.Perm part.groups2 := List.mergeSort_perm part.groups2 leCard
  have hL_sorted : L.Pairwise (fun g₁ g₂ => g₂.clients.card ≤ g₁.clients.card) :=
    (List.pairwise_mergeSort (le := leCard)
      (fun a b c hab hbc => by simp only [leCard, decide_eq_true_eq] at hab hbc ⊢; omega)
      (fun a b => by simp only [leCard, Bool.or_eq_true, decide_eq_true_eq]; omega)
      part.groups2).imp fun h => by simpa [leCard, decide_eq_true_eq] using h
  have hL_pw : L.Pairwise (fun g₁ g₂ => Disjoint g₁.clients g₂.clients) :=
    (hperm.pairwise_iff (fun h => h.symm)).2 hg2_pw
  have hL_mem : ∀ g ∈ L, g ∈ part.groups2 := fun g hg => hperm.mem_iff.1 hg
  have hsum_L : (L.map (fun g => g.clients.card)).sum = part.c2.card := by
    calc (L.map (fun g => g.clients.card)).sum
        = (part.groups2.map (fun g => g.clients.card)).sum :=
          (hperm.map (fun g => g.clients.card)).sum_eq
      _ = ((part.groups2.map (·.clients)).map Finset.card).sum := by simp [Function.comp_def]
      _ = ((part.groups2.map (·.clients)).foldr (· ∪ ·) (∅ : Finset C)).card :=
          (foldr_union_card_eq_sum _
            (hg2_pw.map (fun g : SoftGroupC2 F C => g.clients) fun _ _ h => h)).symm
      _ = part.c2.card := by rw [← hc2_eq]
  have hL_len_pos : 0 < L.length := by
    rcases L with _ | _
    · simp at hsum_L; omega
    · simp
  let defG : SoftGroupC2 F C := ⟨c₀, 1, ∅, ∅⟩
  let sz : ℕ → ℕ := fun t => (L[t]?.getD defG).clients.card
  let psum : ℕ → ℕ := fun m => ∑ t ∈ Finset.range m, sz t
  have hpsum_total : psum L.length = part.c2.card := by
    rw [← hsum_L]; dsimp [psum, sz]
    induction L with
    | nil => simp
    | cons a s ih =>
      simp only [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; linarith
  have hex_p : ∃ m : ℕ, m < L.length ∧ k ≤ psum (m + 1) :=
    ⟨L.length - 1, Nat.sub_lt hL_len_pos zero_lt_one,
      by rw [show L.length - 1 + 1 = L.length by omega, hpsum_total]; omega⟩
  let p := Nat.find hex_p
  have hp_lt : p < L.length := (Nat.find_spec hex_p).1
  have hp_ge : k ≤ psum (p + 1) := (Nat.find_spec hex_p).2
  have hp_pos : 1 ≤ p := by
    by_contra hp0
    have hpz : p = 0 := by omega
    simp only [hpz, zero_add] at hp_ge
    have h0mem : L[0]?.getD defG ∈ part.groups2 := by
      simp only [List.getElem?_eq_getElem hL_len_pos, Option.getD_some]
      exact hL_mem _ (List.getElem_mem hL_len_pos)
    have hsz0 : psum 1 < k := by
      simp only [psum, Finset.range_one, Finset.sum_singleton, sz]; exact (hg2_all _ h0mem).2.2.2.1
    omega
  have hp_prev_lt : psum p < k := by
    by_contra hge
    exact Nat.find_min hex_p (by omega : p - 1 < p)
      ⟨by omega, by rw [show p - 1 + 1 = p by omega]; exact not_lt.1 hge⟩
  have hsz_p : sz p = L[p].clients.card := by simp [sz, List.getElem?_eq_getElem hp_lt]
  have hremK_le : k - psum p ≤ L[p].clients.card := by
    have hp_sum_eq : psum (p + 1) = psum p + sz p := Finset.sum_range_succ sz p
    omega
  obtain ⟨Gbar, hGbar_sub, hGbar_card⟩ :=
    Finset.exists_subset_card_eq (s := L[p].clients) (n := k - psum p) hremK_le
  have hdisj_range : ∀ t₁ ∈ Finset.range (p + 1), ∀ t₂ ∈ Finset.range (p + 1),
      t₁ ≠ t₂ → Disjoint (L[t₁]?.getD defG).clients (L[t₂]?.getD defG).clients :=
    fun t₁ ht₁ t₂ ht₂ hne => pairwise_getElem_disjoint hL_pw
      (lt_of_lt_of_le (Finset.mem_range.1 ht₁) (by omega))
      (lt_of_lt_of_le (Finset.mem_range.1 ht₂) (by omega)) hne
  let prefSet : Finset C := (Finset.range p).biUnion fun t => (L[t]?.getD defG).clients
  have hpref_card : prefSet.card = psum p :=
    Finset.card_biUnion fun t₁ ht₁ t₂ ht₂ hne =>
      hdisj_range t₁ (Finset.mem_range.2 (by have := Finset.mem_range.1 ht₁; omega))
        t₂ (Finset.mem_range.2 (by have := Finset.mem_range.1 ht₂; omega)) hne
  have hpref_disj_Gbar : Disjoint prefSet Gbar :=
    Finset.disjoint_right.2 fun c hcG hcp => by
      obtain ⟨t, ht, hct⟩ := Finset.mem_biUnion.1 hcp
      have hdisj := hdisj_range t (Finset.mem_range.2 (by have := Finset.mem_range.1 ht; omega))
        p (Finset.mem_range.2 (Nat.lt_succ_self p)) (by have := Finset.mem_range.1 ht; omega)
      simp only [List.getElem?_eq_getElem hp_lt, Option.getD_some] at hdisj
      exact Finset.disjoint_left.1 hdisj hct (hGbar_sub hcG)
  let Shat : Finset C := prefSet ∪ Gbar
  have hShat_card : Shat.card ≤ k := by
    rw [Finset.card_union_of_disjoint hpref_disj_Gbar, hpref_card, hGbar_card]; omega
  have hk_le_two_psum : k ≤ 2 * psum p := by
    have hsp_le_0 : sz p ≤ sz 0 := by
      simp only [sz, List.getElem?_eq_getElem (lt_trans hp_pos hp_lt),
        List.getElem?_eq_getElem hp_lt, Option.getD_some]
      exact (List.pairwise_iff_getElem.1 hL_sorted) 0 p (lt_trans hp_pos hp_lt) hp_lt hp_pos
    have h0_le_psum : sz 0 ≤ psum p :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hp_pos)
    omega
  have hgroup_cost : ∀ t ∈ Finset.range p,
      (1 / 2 : ℝ) * r * (sz t : ℝ) ≤
        ∑ c ∈ (L[t]?.getD defG).clients, ∑ i : F, distFC locF locC i c * y Shat i c ∧
      (∀ (hr0 : r = 0), False) := by
    intro t ht
    have ht_lt : t < L.length := lt_trans (Finset.mem_range.1 ht) hp_lt
    have hgt_eq : L[t]?.getD defG = L[t] := by simp [List.getElem?_eq_getElem ht_lt]
    let g := L[t]
    obtain ⟨hℓ1, _, hg_ne, _, hg_ball, hg_sup, hg_far⟩ :=
      hg2_all g (hL_mem g (List.getElem_mem ht_lt))
    let Nt : Finset F := Finset.univ.filter fun i : F => ∃ c ∈ g.clients, distFC locF locC i c ≤ r
    have hNt_sub : Nt ⊆ facBallIn g.remFacs locF locC r g.center (2 * g.level) := by
      intro i hi; obtain ⟨c, hcg, hdic⟩ := (Finset.mem_filter.1 hi).2
      have hirem : i ∈ g.remFacs := by by_contra hnot; linarith [hg_far i hnot c hcg]
      have hcc := (mem_clientBallIn.1 (hg_ball hcg)).2
      refine mem_facBallIn.2 ⟨hirem, ?_⟩
      have htri := distFC_le_distFC_add_distCC locF locC i g.center c
      rw [distCC_comm] at htri
      have hcast : ((2 * g.level : ℕ) : ℝ) = ((2 * g.level - 1 : ℕ) : ℝ) + 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * g.level), Nat.cast_one]; ring
      rw [hcast]; linarith
    rw [ballSupply_def] at hg_sup
    have hNt_sup : ∑ i ∈ Nt, x i < (1 / 2 : ℝ) * (g.clients.card : ℝ) :=
      lt_of_le_of_lt (Finset.sum_le_sum_of_subset_of_nonneg hNt_sub fun i _ _ => hx_nn i) hg_sup
    have hg_sub_Shat : g.clients ⊆ Shat := fun c hc =>
      Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨t, ht, by simpa [hgt_eq] using hc⟩)
    have houtside : (1 / 2 : ℝ) * (g.clients.card : ℝ) <
        ∑ c ∈ g.clients, ∑ i ∈ Ntᶜ, y Shat i c := by
      have hcov_sum : (g.clients.card : ℝ) ≤
          ∑ c ∈ g.clients, ∑ i ∈ Nt, y Shat i c + ∑ c ∈ g.clients, ∑ i ∈ Ntᶜ, y Shat i c := by
        rw [← Finset.sum_add_distrib]
        calc (g.clients.card : ℝ) = ∑ _c ∈ g.clients, (1 : ℝ) := by simp
          _ ≤ ∑ c ∈ g.clients, ∑ i : F, y Shat i c :=
              Finset.sum_le_sum fun c hc => hy_cov Shat hShat_card c (hg_sub_Shat hc)
          _ = ∑ c ∈ g.clients, (∑ i ∈ Nt, y Shat i c + ∑ i ∈ Ntᶜ, y Shat i c) :=
              Finset.sum_congr rfl fun c _ =>
                (Finset.sum_add_sum_compl Nt (fun i => y Shat i c)).symm
      have hins_le : ∑ c ∈ g.clients, ∑ i ∈ Nt, y Shat i c ≤ ∑ i ∈ Nt, x i := by
        rw [Finset.sum_comm]
        exact Finset.sum_le_sum fun i _ => le_trans
          (Finset.sum_le_sum_of_subset_of_nonneg hg_sub_Shat fun c hc _ =>
            hy_nn Shat hShat_card i c hc) (hy_cap Shat hShat_card i)
      linarith
    have hfar_out : ∀ c ∈ g.clients, ∀ i ∈ Ntᶜ, r < distFC locF locC i c := by
      intro c hc i hi; by_contra hle; push Not at hle
      exact (Finset.mem_compl.1 hi) (Finset.mem_filter.2 ⟨Finset.mem_univ i, c, hc, hle⟩)
    refine ⟨?_, ?_⟩
    · simp only [sz, hgt_eq]
      calc (1 / 2 : ℝ) * r * (g.clients.card : ℝ)
          = r * ((1 / 2 : ℝ) * (g.clients.card : ℝ)) := by ring
        _ ≤ r * ∑ c ∈ g.clients, ∑ i ∈ Ntᶜ, y Shat i c :=
            mul_le_mul_of_nonneg_left (le_of_lt houtside) hr_nonneg
        _ = ∑ c ∈ g.clients, ∑ i ∈ Ntᶜ, r * y Shat i c := by simp only [Finset.mul_sum]
        _ ≤ ∑ c ∈ g.clients, ∑ i ∈ Ntᶜ, distFC locF locC i c * y Shat i c :=
            Finset.sum_le_sum fun c hc => Finset.sum_le_sum fun i hi =>
              mul_le_mul_of_nonneg_right (le_of_lt (hfar_out c hc i hi))
                (hy_nn Shat hShat_card i c (hg_sub_Shat hc))
        _ ≤ ∑ c ∈ g.clients, ∑ i : F, distFC locF locC i c * y Shat i c :=
            Finset.sum_le_sum fun c hc => Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.subset_univ _) fun i _ _ =>
                mul_nonneg (distFC_nonneg locF locC i c)
                  (hy_nn Shat hShat_card i c (hg_sub_Shat hc))
    · intro hr0
      have hopt0 : opt₂ = 0 := by
        dsimp [opt₂, r] at hr0 ⊢
        exact (mul_eq_zero.1 ((div_eq_zero_iff.1 hr0).resolve_right (ne_of_gt hkpos))).resolve_left
          (by norm_num)
      have hsc_le : scenarioAssignCost locF locC y Shat ≤ opt₂ := by
        dsimp [opt₂]; rw [worstCaseAssignCost_def]
        exact le_worstCaseScenarioValue (scenarioAssignCost locF locC y) hShat_card
      have hsc : scenarioAssignCost locF locC y Shat ≤ 0 := by linarith
      have hzero_sum : ∑ c ∈ g.clients, ∑ i ∈ Ntᶜ, y Shat i c = 0 := by
        refine Finset.sum_eq_zero fun c hc => Finset.sum_eq_zero fun i hi => ?_
        have hpos_d : 0 < distFC locF locC i c := by simpa [hr0] using hfar_out c hc i hi
        have hy_c := hy_nn Shat hShat_card i c (hg_sub_Shat hc)
        have hsingle : distFC locF locC i c * y Shat i c ≤ scenarioAssignCost locF locC y Shat := by
          rw [scenarioAssignCost_def, Finset.sum_comm]
          exact le_trans (Finset.single_le_sum (fun i' _ => mul_nonneg
            (distFC_nonneg locF locC i' c) (hy_nn Shat hShat_card i' c (hg_sub_Shat hc)))
            (Finset.mem_univ i)) (Finset.single_le_sum (fun c' hc' => Finset.sum_nonneg fun i' _ =>
            mul_nonneg (distFC_nonneg locF locC i' c') (hy_nn Shat hShat_card i' c' hc'))
            (hg_sub_Shat hc))
        nlinarith
      have hcard_pos : (0 : ℝ) < (g.clients.card : ℝ) := by exact_mod_cast hg_ne.card_pos
      linarith
  by_cases hr0 : r = 0
  · exact (hgroup_cost 0 (Finset.mem_range.2 hp_pos)).2 hr0
  · have hopt₂_pos : 0 < opt₂ := by
      by_contra hle; exact hr0 (by simp [r, opt₂, le_antisymm (not_lt.1 hle) hopt₂_nonneg])
    have hsum_bound : (1 / 2 : ℝ) * r * (psum p : ℝ) ≤ opt₂ :=
      calc (1 / 2 : ℝ) * r * (psum p : ℝ)
          = ∑ t ∈ Finset.range p, (1 / 2 : ℝ) * r * (sz t : ℝ) := by simp [psum, Finset.mul_sum]
        _ ≤ ∑ t ∈ Finset.range p, ∑ c ∈ (L[t]?.getD defG).clients,
              ∑ i : F, distFC locF locC i c * y Shat i c :=
            Finset.sum_le_sum fun t ht => (hgroup_cost t ht).1
        _ = ∑ c ∈ prefSet, ∑ i : F, distFC locF locC i c * y Shat i c :=
            (Finset.sum_biUnion fun t₁ ht₁ t₂ ht₂ hne =>
              hdisj_range t₁ (Finset.mem_range.2 (by have := Finset.mem_range.1 ht₁; omega))
                t₂ (Finset.mem_range.2 (by have := Finset.mem_range.1 ht₂; omega)) hne).symm
        _ ≤ ∑ c ∈ Shat, ∑ i : F, distFC locF locC i c * y Shat i c :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun c hc _ =>
              Finset.sum_nonneg fun i _ => mul_nonneg (distFC_nonneg locF locC i c)
                (hy_nn Shat hShat_card i c hc)
        _ = scenarioAssignCost locF locC y Shat := by rw [scenarioAssignCost_def, Finset.sum_comm]
        _ ≤ opt₂ := by
            dsimp [opt₂]; rw [worstCaseAssignCost_def]
            exact le_worstCaseScenarioValue (scenarioAssignCost locF locC y) hShat_card
    have hhalf_k : (k : ℝ) ≤ 2 * (psum p : ℝ) := by exact_mod_cast hk_le_two_psum
    have hcontra : (5 / 4 : ℝ) * opt₂ ≤ opt₂ :=
      calc (5 / 4 : ℝ) * opt₂
          = (1 / 2 : ℝ) * (5 * opt₂ / (k : ℝ)) * ((k : ℝ) / 2) := by
            field_simp [ne_of_gt hkpos]; ring
        _ ≤ (1 / 2 : ℝ) * r * (psum p : ℝ) := by dsimp [r, opt₂]; nlinarith
        _ ≤ opt₂ := hsum_bound
    linarith

/-- Static assignment bound on $C_3$: there exist first-stage supply $\hat{x}$ of cost at most
$2 \alpha \cdot \mathrm{opt}_1$ and a static assignment policy serving $C_3$ within $\hat{x}$ such
that each client in $C_3$ has assignment cost at most
$(20 \log_\alpha k + 45) \cdot (\mathrm{opt}_2 / k)$. -/
theorem lemma_C3 {F C X : Type*} [Fintype F] [Fintype C] [DecidableEq C] [PseudoMetricSpace X]
    {cost : F → ℝ} (hcost : ∀ i, 0 ≤ cost i)
    {x : F → ℝ} {y : Finset C → F → C → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hx_nn : ∀ i : F, 0 ≤ x i)
    (hy_nn : ∀ S : Finset C, S.card ≤ k → ∀ i : F, ∀ j ∈ S, 0 ≤ y S i j)
    (locF : F → X) (locC : C → X) {α : ℝ} (hα : 1 < α) {part : SoftClientPartition F C}
    (hpart : IsValidSoftPartition x locF locC k α
      (5 * worstCaseAssignCost locF locC y k / (k : ℝ)) part) :
    ∃ (xhat : F → ℝ) (y₃ : F → C → ℝ),
      (∀ i : F, 0 ≤ xhat i) ∧ (∀ i : F, ∀ j : C, 0 ≤ y₃ i j) ∧
      (∀ j ∈ part.c3, 1 ≤ ∑ i : F, y₃ i j) ∧
      (∀ i : F, ∑ j ∈ part.c3, y₃ i j ≤ xhat i) ∧
      firstStageCost cost xhat ≤ 2 * α * firstStageCost cost x ∧
      (∀ j ∈ part.c3, clientStaticCost locF locC y₃ j ≤
        (20 * Real.logb α (k : ℝ) + 45) * (worstCaseAssignCost locF locC y k / (k : ℝ))) := by
  classical
  let r := 5 * worstCaseAssignCost locF locC y k / (k : ℝ)
  let opt₂ := worstCaseAssignCost locF locC y k
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hα0 : 0 < α := lt_trans zero_lt_one hα
  have hopt₂_nonneg : 0 ≤ opt₂ := by
    dsimp [opt₂]; rw [worstCaseAssignCost_def]
    exact worstCaseScenarioValue_nonneg fun S hS => scenarioAssignCost_nonneg locF locC (hy_nn S hS)
  have hr_nonneg : 0 ≤ r := div_nonneg (mul_nonneg (by norm_num) hopt₂_nonneg) (le_of_lt hkpos)
  rw [isValidSoftPartition_iff] at hpart
  obtain ⟨_, _, _, _, _, _, _, _, hc3_eq, hg3_pw, hg3_fpw, hg3_all⟩ := hpart
  rcases hgrp3_eq : part.groups3 with _ | ⟨g₀, gs⟩
  · have hc3_empty : part.c3 = ∅ := by simp [hc3_eq, hgrp3_eq]
    refine ⟨0, 0, fun _ => le_rfl, fun _ _ => le_rfl, fun j hj => by simp [hc3_empty] at hj,
      fun _ => by simp [hc3_empty], ?_, fun j hj => by simp [hc3_empty] at hj⟩
    rw [firstStageCost_def]; simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    exact mul_nonneg (by positivity) (firstStageCost_nonneg hcost hx_nn)
  · have hrep : ∀ g ∈ part.groups3, ∃ i₀ ∈ g.medFacs, ∀ i ∈ g.medFacs, cost i₀ ≤ cost i := by
      intro g hg; obtain ⟨_, _, hg_ne, _, _, hsup⟩ := hg3_all g hg
      have hmed_ne : g.medFacs.Nonempty := by
        by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
        rw [hempty, Finset.sum_empty] at hsup
        have : (0 : ℝ) < (g.clients.card : ℝ) := by exact_mod_cast hg_ne.card_pos
        linarith [show (0 : ℝ) < (1 / (2 * α)) * (g.clients.card : ℝ) by positivity]
      exact Finset.exists_min_image g.medFacs cost hmed_ne
    choose rep hrep_mem hrep_min using hrep
    let idxSet := Finset.range part.groups3.length
    have hidx_mem : ∀ t ∈ idxSet, part.groups3[t]?.getD g₀ ∈ part.groups3 := fun t ht => by
      have ht' := Finset.mem_range.1 ht
      simp only [List.getElem?_eq_getElem ht', Option.getD_some]; exact List.getElem_mem ht'
    let i₀_def : F := rep g₀ (hgrp3_eq ▸ List.mem_cons_self)
    let repAt : ℕ → F := fun t =>
      if ht : t ∈ idxSet then rep (part.groups3[t]?.getD g₀) (hidx_mem t ht) else i₀_def
    have hrepAt_mem : ∀ t ∈ idxSet, repAt t ∈ (part.groups3[t]?.getD g₀).medFacs := fun t ht => by
      simp only [repAt, ht, ↓reduceDIte]; exact hrep_mem _ (hidx_mem t ht)
    have hdisj_c : ∀ t₁ ∈ idxSet, ∀ t₂ ∈ idxSet, t₁ ≠ t₂ →
        Disjoint (part.groups3[t₁]?.getD g₀).clients (part.groups3[t₂]?.getD g₀).clients :=
      fun t₁ ht₁ t₂ ht₂ hne => pairwise_getElem_disjoint hg3_pw
        (Finset.mem_range.1 ht₁) (Finset.mem_range.1 ht₂) hne
    have hdisj_f : ∀ t₁ ∈ idxSet, ∀ t₂ ∈ idxSet, t₁ ≠ t₂ →
        Disjoint (part.groups3[t₁]?.getD g₀).medFacs (part.groups3[t₂]?.getD g₀).medFacs :=
      fun t₁ ht₁ t₂ ht₂ hne => pairwise_getElem_disjoint hg3_fpw
        (Finset.mem_range.1 ht₁) (Finset.mem_range.1 ht₂) hne
    have hc3_biUnion : part.c3 = idxSet.biUnion fun t => (part.groups3[t]?.getD g₀).clients := by
      rw [hc3_eq, foldr_union_biUnion_range]
      ext c; simp only [idxSet, Finset.mem_biUnion, Finset.mem_range]; constructor
      · rintro ⟨t, ht, hct⟩; have ht' : t < part.groups3.length := by simpa using ht
        exact ⟨t, ht', by simpa [List.getElem?_eq_getElem ht'] using hct⟩
      · rintro ⟨t, ht, hct⟩
        exact ⟨t, by simpa using ht, by simpa [List.getElem?_eq_getElem ht] using hct⟩
    let xhat : F → ℝ := fun i =>
      ∑ t ∈ idxSet, if i = repAt t then
        2 * α * ∑ i' ∈ (part.groups3[t]?.getD g₀).medFacs, x i' else 0
    let y₃ : F → C → ℝ := fun i j =>
      ∑ t ∈ idxSet, if j ∈ (part.groups3[t]?.getD g₀).clients ∧ i = repAt t then 1 else 0
    have hy_single_of : ∀ {t₀ : ℕ}, t₀ ∈ idxSet → ∀ {j : C},
        j ∈ (part.groups3[t₀]?.getD g₀).clients → ∀ i : F,
        y₃ i j = if i = repAt t₀ then 1 else 0 := by
      intro t₀ ht₀ j hjt₀ i; dsimp [y₃]; rw [Finset.sum_eq_single t₀]
      · simp [hjt₀]
      · intro t ht hne
        have hnot : j ∉ (part.groups3[t]?.getD g₀).clients := fun hjt =>
          hne (by by_contra hne'; exact Finset.disjoint_left.1 (hdisj_c t ht t₀ ht₀ hne') hjt hjt₀)
        simp [hnot]
      · intro hnot; exact absurd ht₀ hnot
    refine ⟨xhat, y₃,
      fun i => Finset.sum_nonneg fun t _ => by
        split_ifs
        · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i' _ => hx_nn i')
        · exact le_rfl,
      fun i j => Finset.sum_nonneg fun t _ => by split_ifs <;> norm_num, ?_, ?_, ?_, ?_⟩
    · intro j hj; rw [hc3_biUnion] at hj; obtain ⟨t₀, ht₀, hjt₀⟩ := Finset.mem_biUnion.1 hj
      simp only [hy_single_of ht₀ hjt₀]; rw [Finset.sum_eq_single (repAt t₀)] <;> simp
    · intro i
      calc ∑ j ∈ part.c3, y₃ i j
          = ∑ t ∈ idxSet, ∑ j ∈ (part.groups3[t]?.getD g₀).clients, y₃ i j := by
            rw [hc3_biUnion, Finset.sum_biUnion hdisj_c]
        _ = ∑ t ∈ idxSet, if i = repAt t then
              ((part.groups3[t]?.getD g₀).clients.card : ℝ) else 0 :=
            Finset.sum_congr rfl fun t ht => by
              rw [Finset.sum_congr rfl fun j hj => hy_single_of ht hj i]
              split_ifs <;> simp [Finset.sum_const]
        _ ≤ xhat i := Finset.sum_le_sum fun t ht => by
            split_ifs with hi
            · obtain ⟨_, _, _, _, _, hsup⟩ := hg3_all _ (hidx_mem t ht)
              exact (div_le_iff₀' (by positivity : 0 < 2 * α)).1
                (by simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using hsup)
            · exact le_rfl
    · calc firstStageCost cost xhat
          = ∑ t ∈ idxSet, ∑ i : F, cost i * (if i = repAt t then
              2 * α * ∑ i' ∈ (part.groups3[t]?.getD g₀).medFacs, x i' else 0) := by
            rw [firstStageCost_def]; simp only [xhat, Finset.mul_sum]; rw [Finset.sum_comm]
        _ = ∑ t ∈ idxSet, cost (repAt t) *
              (2 * α * ∑ i' ∈ (part.groups3[t]?.getD g₀).medFacs, x i') :=
            Finset.sum_congr rfl fun t _ => by
              rw [Finset.sum_eq_single (repAt t)] <;> simp (config := { contextual := true })
        _ ≤ ∑ t ∈ idxSet, 2 * α *
              ∑ i' ∈ (part.groups3[t]?.getD g₀).medFacs, cost i' * x i' :=
            Finset.sum_le_sum fun t ht => by
              have hmin : ∀ i' ∈ (part.groups3[t]?.getD g₀).medFacs, cost (repAt t) ≤ cost i' := by
                simp only [repAt, ht, ↓reduceDIte]; exact hrep_min _ (hidx_mem t ht)
              calc cost (repAt t) * (2 * α * ∑ i' ∈ (part.groups3[t]?.getD g₀).medFacs, x i')
                  = 2 * α * ∑ i' ∈ (part.groups3[t]?.getD g₀).medFacs, cost (repAt t) * x i' := by
                    simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun i' _ => by ring
                _ ≤ 2 * α * ∑ i' ∈ (part.groups3[t]?.getD g₀).medFacs, cost i' * x i' :=
                    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i' hi' =>
                      mul_le_mul_of_nonneg_right (hmin i' hi') (hx_nn i')) (by positivity)
        _ = 2 * α * ∑ i' ∈ idxSet.biUnion (fun t => (part.groups3[t]?.getD g₀).medFacs),
              cost i' * x i' := by rw [← Finset.mul_sum, Finset.sum_biUnion hdisj_f]
        _ ≤ 2 * α * firstStageCost cost x := by
            rw [firstStageCost_def]
            exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.subset_univ _) fun i' _ _ => mul_nonneg (hcost i') (hx_nn i')) (by positivity)
    · intro j hj; rw [hc3_biUnion] at hj; obtain ⟨t₀, ht₀, hjt₀⟩ := Finset.mem_biUnion.1 hj
      let g := part.groups3[t₀]?.getD g₀
      obtain ⟨_, hℓ_ub, _, hg_ball, hf_ball, _⟩ := hg3_all g (hidx_mem t₀ ht₀)
      have hd_rep := (mem_facBallIn.1 (hf_ball (hrepAt_mem t₀ ht₀))).2
      have hd_j := (mem_clientBallIn.1 (hg_ball hjt₀)).2
      have hd_tri : distFC locF locC (repAt t₀) j ≤ ((4 * g.level + 1 : ℕ) : ℝ) * r := by
        have htri := distFC_le_distFC_add_distCC locF locC (repAt t₀) j g.center
        have hsum_cast : ((4 * g.level + 1 : ℕ) : ℝ) * r =
            ((2 * g.level : ℕ) : ℝ) * r + ((2 * g.level + 1 : ℕ) : ℝ) * r := by push_cast; ring
        linarith
      rw [clientStaticCost_def]; simp only [hy_single_of ht₀ hjt₀]
      rw [Finset.sum_eq_single (repAt t₀)]
      · simp only [↓reduceIte, mul_one]
        calc distFC locF locC (repAt t₀) j ≤ ((4 * g.level + 1 : ℕ) : ℝ) * r := hd_tri
          _ = (4 * (g.level : ℝ) + 1) * r := by push_cast; ring
          _ ≤ (4 * (Real.logb α (k : ℝ) + 2) + 1) * r :=
              mul_le_mul_of_nonneg_right (by linarith) hr_nonneg
          _ = (20 * Real.logb α (k : ℝ) + 45) * (opt₂ / (k : ℝ)) := by dsimp [r, opt₂]; ring
      · intro i _ hne; simp [hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot

end ClassLemmas

section MainApproximation

private lemma sum_three_way_split {C : Type*} [Fintype C] [DecidableEq C] {c1 c2 c3 : Finset C}
    (huniv : c1 ∪ c2 ∪ c3 = Finset.univ)
    (hd12 : Disjoint c1 c2) (hd13 : Disjoint c1 c3) (hd23 : Disjoint c2 c3)
    (S : Finset C) (f : C → ℝ) :
    ∑ j ∈ S, f j = (∑ j ∈ S ∩ c1, f j) + (∑ j ∈ S ∩ c2, f j) + (∑ j ∈ S ∩ c3, f j) := by
  have hS : S = (S ∩ c1) ∪ (S ∩ c2) ∪ (S ∩ c3) := by
    ext j; simp only [Finset.mem_union, Finset.mem_inter]
    have hm : j ∈ c1 ∪ c2 ∪ c3 := by rw [huniv]; exact Finset.mem_univ j
    simp only [Finset.mem_union] at hm; tauto
  have h12 : Disjoint (S ∩ c1) (S ∩ c2) :=
    hd12.mono Finset.inter_subset_right Finset.inter_subset_right
  have h123 : Disjoint ((S ∩ c1) ∪ (S ∩ c2)) (S ∩ c3) :=
    Finset.disjoint_union_left.2
      ⟨hd13.mono Finset.inter_subset_right Finset.inter_subset_right,
       hd23.mono Finset.inter_subset_right Finset.inter_subset_right⟩
  conv_lhs => rw [hS]
  rw [Finset.sum_union h123, Finset.sum_union h12]

/-- Parameterized static assignment construction: for any feasible `(x*, y*)` of `(LP-SCRFL)`,
$k \ge 1$, and $\alpha > 1$, there exists a static assignment policy `(x, y)` feasible for
`(Static-SCRFL)` whose objective is at most
$\max(2 + 2\alpha, 40 \log_\alpha k + 77)$ times the `(LP-SCRFL)` objective of `(x*, y*)`. -/
theorem exists_static_scrfl_bound_of_alpha {F C X : Type*} [Fintype F] [Fintype C]
    [PseudoMetricSpace X] {cost : F → ℝ} (hcost : ∀ i, 0 ≤ cost i)
    {x : F → ℝ} {y : Finset C → F → C → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hx_nn : ∀ i : F, 0 ≤ x i)
    (hy_cov : ∀ S : Finset C, S.card ≤ k → ∀ j ∈ S, 1 ≤ ∑ i : F, y S i j)
    (hy_cap : ∀ S : Finset C, S.card ≤ k → ∀ i : F, ∑ j ∈ S, y S i j ≤ x i)
    (hy_nn : ∀ S : Finset C, S.card ≤ k → ∀ i : F, ∀ j ∈ S, 0 ≤ y S i j)
    (locF : F → X) (locC : C → X) {α : ℝ} (hα : 1 < α) :
    ∃ (x_stat : F → ℝ) (y_stat : F → C → ℝ),
      (∀ j : C, 1 ≤ ∑ i : F, y_stat i j) ∧
      (∀ i : F, worstCaseScenarioValue k (fun S => ∑ j ∈ S, y_stat i j) ≤ x_stat i) ∧
      (∀ i : F, 0 ≤ x_stat i) ∧
      (∀ i : F, ∀ j : C, 0 ≤ y_stat i j) ∧
      firstStageCost cost x_stat + worstCaseStaticAssignCost locF locC y_stat k ≤
        max (2 + 2 * α) (40 * Real.logb α (k : ℝ) + 77) *
          (firstStageCost cost x + worstCaseAssignCost locF locC y k) := by
  classical
  let opt₁ := firstStageCost cost x
  let opt₂ := worstCaseAssignCost locF locC y k
  let r := 5 * opt₂ / (k : ℝ)
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hopt₁_nonneg : 0 ≤ opt₁ := firstStageCost_nonneg hcost hx_nn
  have hopt₂_nonneg : 0 ≤ opt₂ := by
    dsimp [opt₂]; rw [worstCaseAssignCost_def]
    exact worstCaseScenarioValue_nonneg fun S hS => scenarioAssignCost_nonneg locF locC (hy_nn S hS)
  have hr_nonneg : 0 ≤ r := div_nonneg (mul_nonneg (by norm_num) hopt₂_nonneg) (le_of_lt hkpos)
  obtain ⟨part, hpart⟩ := procedure1_partition x locF locC hk hα hr_nonneg
  obtain ⟨y₁, hy₁_nn, hy₁_cov, hy₁_cap, hy₁_cost⟩ :=
    lemma_C1 hk hy_cov hy_cap hy_nn locF locC hpart
  have hc2_le_k : part.c2.card ≤ k := lemma_C2 hk hx_nn hy_cov hy_cap hy_nn locF locC hpart
  obtain ⟨xhat, y₃, hxhat_nn, hy₃_nn, hy₃_cov, hy₃_cap, hxhat_cost, hy₃_cost⟩ :=
    lemma_C3 hcost hk hx_nn hy_nn locF locC hα hpart
  rw [isValidSoftPartition_iff] at hpart
  obtain ⟨huniv, hd12, hd13, hd23, _⟩ := hpart
  let x_stat : F → ℝ := fun i => 2 * x i + xhat i
  let y_stat : F → C → ℝ := fun i j =>
    if j ∈ part.c1 then y₁ i j else if j ∈ part.c2 then y part.c2 i j else y₃ i j
  have hy_stat_c1 : ∀ i, ∀ j ∈ part.c1, y_stat i j = y₁ i j := fun i j hj => by simp [y_stat, hj]
  have hy_stat_c2 : ∀ i, ∀ j ∈ part.c2, y_stat i j = y part.c2 i j := fun i j hj => by
    simp [y_stat, Finset.disjoint_right.1 hd12 hj, hj]
  have hy_stat_c3 : ∀ i, ∀ j ∈ part.c3, y_stat i j = y₃ i j := fun i j hj => by
    simp [y_stat, Finset.disjoint_right.1 hd13 hj, Finset.disjoint_right.1 hd23 hj]
  refine ⟨x_stat, y_stat, ?_, ?_,
    fun i => by dsimp [x_stat]; linarith [hx_nn i, hxhat_nn i], ?_, ?_⟩
  · intro j
    have hm : j ∈ part.c1 ∪ part.c2 ∪ part.c3 := by rw [huniv]; exact Finset.mem_univ j
    simp only [Finset.mem_union] at hm
    rcases hm with (hj | hj) | hj
    · simp only [hy_stat_c1 _ j hj]; exact hy₁_cov j hj
    · simp only [hy_stat_c2 _ j hj]; exact hy_cov part.c2 hc2_le_k j hj
    · simp only [hy_stat_c3 _ j hj]; exact hy₃_cov j hj
  · intro i
    rw [worstCaseScenarioValue_le_iff]; intro S hS
    rw [sum_three_way_split huniv hd12 hd13 hd23 S (y_stat i)]
    have h1 : ∑ j ∈ S ∩ part.c1, y_stat i j ≤ x i :=
      calc ∑ j ∈ S ∩ part.c1, y_stat i j
          = ∑ j ∈ S ∩ part.c1, y₁ i j :=
            Finset.sum_congr rfl fun j hj => hy_stat_c1 i j (Finset.mem_inter.1 hj).2
        _ ≤ ∑ _j ∈ S ∩ part.c1, (x i / (k : ℝ)) :=
            Finset.sum_le_sum fun j hj => hy₁_cap i j (Finset.mem_inter.1 hj).2
        _ = ((S ∩ part.c1).card : ℝ) * (x i / (k : ℝ)) := by simp [Finset.sum_const]
        _ ≤ (k : ℝ) * (x i / (k : ℝ)) := mul_le_mul_of_nonneg_right
            (by exact_mod_cast le_trans (Finset.card_le_card Finset.inter_subset_left) hS)
            (div_nonneg (hx_nn i) (le_of_lt hkpos))
        _ = x i := mul_div_cancel₀ _ (ne_of_gt hkpos)
    have h2 : ∑ j ∈ S ∩ part.c2, y_stat i j ≤ x i := by
      rw [Finset.sum_congr rfl fun j hj => hy_stat_c2 i j (Finset.mem_inter.1 hj).2]
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        fun j hj _ => hy_nn part.c2 hc2_le_k i j hj) (hy_cap part.c2 hc2_le_k i)
    have h3 : ∑ j ∈ S ∩ part.c3, y_stat i j ≤ xhat i := by
      rw [Finset.sum_congr rfl fun j hj => hy_stat_c3 i j (Finset.mem_inter.1 hj).2]
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        fun j _ _ => hy₃_nn i j) (hy₃_cap i)
    dsimp [x_stat]; linarith
  · intro i j; dsimp [y_stat]; split_ifs with hj1 hj2
    · exact hy₁_nn i j
    · exact hy_nn part.c2 hc2_le_k i j hj2
    · exact hy₃_nn i j
  · have h1st : firstStageCost cost x_stat ≤ (2 + 2 * α) * opt₁ := by
      have heq : firstStageCost cost x_stat = 2 * opt₁ + firstStageCost cost xhat := by
        simp only [firstStageCost_def, x_stat, opt₁, mul_add, Finset.sum_add_distrib]
        congr 1; simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [heq]; linarith
    have hlogb_nn : 0 ≤ Real.logb α (k : ℝ) := Real.logb_nonneg hα (by exact_mod_cast hk)
    have h2nd : worstCaseStaticAssignCost locF locC y_stat k ≤
        (40 * Real.logb α (k : ℝ) + 77) * opt₂ := by
      rw [worstCaseStaticAssignCost_def, worstCaseScenarioValue_le_iff]; intro S hS
      rw [sum_three_way_split huniv hd12 hd13 hd23 S (clientStaticCost locF locC y_stat)]
      have hc1_bound : ∑ j ∈ S ∩ part.c1, clientStaticCost locF locC y_stat j ≤
          (20 * Real.logb α (k : ℝ) + 31) * opt₂ :=
        calc ∑ j ∈ S ∩ part.c1, clientStaticCost locF locC y_stat j
            = ∑ j ∈ S ∩ part.c1, clientStaticCost locF locC y₁ j :=
              Finset.sum_congr rfl fun j hj => by
                simp [clientStaticCost_def, hy_stat_c1 _ j (Finset.mem_inter.1 hj).2]
          _ ≤ ∑ _j ∈ S ∩ part.c1, (20 * Real.logb α (k : ℝ) + 31) * (opt₂ / (k : ℝ)) :=
              Finset.sum_le_sum fun j hj => hy₁_cost j (Finset.mem_inter.1 hj).2
          _ ≤ (k : ℝ) * ((20 * Real.logb α (k : ℝ) + 31) * (opt₂ / (k : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right
                (by exact_mod_cast le_trans (Finset.card_le_card Finset.inter_subset_left) hS)
                (mul_nonneg (by linarith) (div_nonneg hopt₂_nonneg (le_of_lt hkpos)))
          _ = (20 * Real.logb α (k : ℝ) + 31) * opt₂ := by field_simp [ne_of_gt hkpos]
      have hc2_bound : ∑ j ∈ S ∩ part.c2, clientStaticCost locF locC y_stat j ≤ opt₂ :=
        calc ∑ j ∈ S ∩ part.c2, clientStaticCost locF locC y_stat j
            = ∑ j ∈ S ∩ part.c2, clientStaticCost locF locC (y part.c2) j :=
              Finset.sum_congr rfl fun j hj => by
                simp [clientStaticCost_def, hy_stat_c2 _ j (Finset.mem_inter.1 hj).2]
          _ ≤ ∑ j ∈ part.c2, clientStaticCost locF locC (y part.c2) j :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun j hj _ => by
                rw [clientStaticCost_def]
                exact Finset.sum_nonneg fun i _ =>
                  mul_nonneg (distFC_nonneg locF locC i j) (hy_nn part.c2 hc2_le_k i j hj)
          _ = scenarioAssignCost locF locC y part.c2 := by
              simp only [clientStaticCost_def, scenarioAssignCost_def]; rw [Finset.sum_comm]
          _ ≤ opt₂ := by
              dsimp [opt₂]; rw [worstCaseAssignCost_def]
              exact le_worstCaseScenarioValue (scenarioAssignCost locF locC y) hc2_le_k
      have hc3_bound : ∑ j ∈ S ∩ part.c3, clientStaticCost locF locC y_stat j ≤
          (20 * Real.logb α (k : ℝ) + 45) * opt₂ :=
        calc ∑ j ∈ S ∩ part.c3, clientStaticCost locF locC y_stat j
            = ∑ j ∈ S ∩ part.c3, clientStaticCost locF locC y₃ j :=
              Finset.sum_congr rfl fun j hj => by
                simp [clientStaticCost_def, hy_stat_c3 _ j (Finset.mem_inter.1 hj).2]
          _ ≤ ∑ _j ∈ S ∩ part.c3, (20 * Real.logb α (k : ℝ) + 45) * (opt₂ / (k : ℝ)) :=
              Finset.sum_le_sum fun j hj => hy₃_cost j (Finset.mem_inter.1 hj).2
          _ ≤ (k : ℝ) * ((20 * Real.logb α (k : ℝ) + 45) * (opt₂ / (k : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right
                (by exact_mod_cast le_trans (Finset.card_le_card Finset.inter_subset_left) hS)
                (mul_nonneg (by linarith) (div_nonneg hopt₂_nonneg (le_of_lt hkpos)))
          _ = (20 * Real.logb α (k : ℝ) + 45) * opt₂ := by field_simp [ne_of_gt hkpos]
      linarith
    let M := max (2 + 2 * α) (40 * Real.logb α (k : ℝ) + 77)
    calc firstStageCost cost x_stat + worstCaseStaticAssignCost locF locC y_stat k
        ≤ (2 + 2 * α) * opt₁ + (40 * Real.logb α (k : ℝ) + 77) * opt₂ := add_le_add h1st h2nd
      _ ≤ M * opt₁ + M * opt₂ := add_le_add
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hopt₁_nonneg)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hopt₂_nonneg)
      _ = M * (opt₁ + opt₂) := by ring

private lemma alpha_log_bounds {k : ℕ} (hk : 3 ≤ k) :
    let α := Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))
    1 < α ∧ Real.logb α (k : ℝ) ≤ 3 * α := by
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hexp_lt : Real.exp 1 < (k : ℝ) := lt_of_lt_of_le Real.exp_one_lt_three hk3
  have hL_gt1 : 1 < Real.log (k : ℝ) := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hexp_lt
  set L := Real.log (k : ℝ)
  have hL_pos : 0 < L := lt_trans zero_lt_one hL_gt1
  set u := Real.log L
  have hu_pos : 0 < u := Real.log_pos hL_gt1
  have hu_lt_L : u < L := by linarith [Real.log_le_sub_one_of_pos hL_pos]
  set α := L / u
  have hlogα_eq : Real.log α = u - Real.log u := Real.log_div (ne_of_gt hL_pos) (ne_of_gt hu_pos)
  have hlogα_ge_third : u / 3 ≤ Real.log α := by
    by_cases hu3 : u ≤ 3
    · linarith [Real.log_le_sub_one_of_pos hu_pos]
    · push Not at hu3
      have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < u / 3)
      have hdiv3 : Real.log (u / 3) = Real.log u - Real.log 3 :=
        Real.log_div (ne_of_gt hu_pos) (by norm_num)
      have hlog3_lt2 : Real.log 3 < 2 := by
        have h3_lt_e2 : (3 : ℝ) < Real.exp 2 := by
          have he2 := Real.exp_one_gt_two
          have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          nlinarith
        rw [← Real.log_exp 2]; exact Real.log_lt_log (by norm_num) h3_lt_e2
      linarith
  refine ⟨(one_lt_div hu_pos).2 hu_lt_L, ?_⟩
  rw [Real.logb]
  calc L / Real.log α ≤ L / (u / 3) :=
        div_le_div_of_nonneg_left (le_of_lt hL_pos) (by positivity) hlogα_ge_third
    _ = 3 * (L / u) := by ring

/-- Constructive static-assignment approximation: for $k \ge 3$ and any feasible `(x*, y*)` of
`(LP-SCRFL)`, there exists a static assignment policy `(x, y)` feasible for `(Static-SCRFL)` whose
cost is at most $197 \cdot (\log k / \log \log k)$ times the `(LP-SCRFL)` cost of `(x*, y*)`. -/
theorem exists_static_scrfl_log_approx {F C X : Type*} [Fintype F] [Fintype C]
    [PseudoMetricSpace X] {cost : F → ℝ} (hcost : ∀ i, 0 ≤ cost i)
    {x : F → ℝ} {y : Finset C → F → C → ℝ} {k : ℕ} (hk : 3 ≤ k)
    (hx_nn : ∀ i : F, 0 ≤ x i)
    (hy_cov : ∀ S : Finset C, S.card ≤ k → ∀ j ∈ S, 1 ≤ ∑ i : F, y S i j)
    (hy_cap : ∀ S : Finset C, S.card ≤ k → ∀ i : F, ∑ j ∈ S, y S i j ≤ x i)
    (hy_nn : ∀ S : Finset C, S.card ≤ k → ∀ i : F, ∀ j ∈ S, 0 ≤ y S i j)
    (locF : F → X) (locC : C → X) :
    ∃ (x_stat : F → ℝ) (y_stat : F → C → ℝ),
      (∀ j : C, 1 ≤ ∑ i : F, y_stat i j) ∧
      (∀ i : F, worstCaseScenarioValue k (fun S => ∑ j ∈ S, y_stat i j) ≤ x_stat i) ∧
      (∀ i : F, 0 ≤ x_stat i) ∧
      (∀ i : F, ∀ j : C, 0 ≤ y_stat i j) ∧
      firstStageCost cost x_stat + worstCaseStaticAssignCost locF locC y_stat k ≤
        197 * (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) *
          (firstStageCost cost x + worstCaseAssignCost locF locC y k) := by
  obtain ⟨hα, hlogb⟩ := alpha_log_bounds hk
  set α := Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))
  obtain ⟨x_stat, y_stat, hc1, hc2, hc3, hc4, hbound⟩ :=
    exists_static_scrfl_bound_of_alpha hcost (by omega : 1 ≤ k) hx_nn hy_cov hy_cap hy_nn
      locF locC hα
  refine ⟨x_stat, y_stat, hc1, hc2, hc3, hc4, ?_⟩
  have hM : max (2 + 2 * α) (40 * Real.logb α (k : ℝ) + 77) ≤ 197 * α :=
    max_le (by linarith) (by linarith)
  have hobj_nn : 0 ≤ firstStageCost cost x + worstCaseAssignCost locF locC y k := by
    refine add_nonneg (firstStageCost_nonneg hcost hx_nn) ?_
    rw [worstCaseAssignCost_def]
    exact worstCaseScenarioValue_nonneg fun S hS => scenarioAssignCost_nonneg locF locC (hy_nn S hS)
  exact le_trans hbound (mul_le_mul_of_nonneg_right hM hobj_nn)

/-- For $k = 1$, scenarios have size at most $1$, so any feasible `(LP-SCRFL)` solution admits
an exact static assignment policy of no greater cost. -/
theorem exists_static_scrfl_exact_of_le_one {F C X : Type*} [Fintype F] [Fintype C]
    [PseudoMetricSpace X] {x : F → ℝ} {y : Finset C → F → C → ℝ} {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ 1)
    (hx_nn : ∀ i : F, 0 ≤ x i)
    (hy_cov : ∀ S : Finset C, S.card ≤ k → ∀ j ∈ S, 1 ≤ ∑ i : F, y S i j)
    (hy_cap : ∀ S : Finset C, S.card ≤ k → ∀ i : F, ∑ j ∈ S, y S i j ≤ x i)
    (hy_nn : ∀ S : Finset C, S.card ≤ k → ∀ i : F, ∀ j ∈ S, 0 ≤ y S i j)
    (cost : F → ℝ) (locF : F → X) (locC : C → X) :
    ∃ y_stat : F → C → ℝ,
      (∀ j : C, 1 ≤ ∑ i : F, y_stat i j) ∧
      (∀ i : F, worstCaseScenarioValue k (fun S => ∑ j ∈ S, y_stat i j) ≤ x i) ∧
      (∀ i : F, ∀ j : C, 0 ≤ y_stat i j) ∧
      firstStageCost cost x + worstCaseStaticAssignCost locF locC y_stat k ≤
        firstStageCost cost x + worstCaseAssignCost locF locC y k := by
  classical
  let y_stat : F → C → ℝ := fun i j => y {j} i j
  have hsing_le : ∀ j : C, ({j} : Finset C).card ≤ k := fun j => by simpa using hk1
  refine ⟨y_stat,
    fun j => hy_cov {j} (hsing_le j) j (Finset.mem_singleton_self j), ?_,
    fun i j => hy_nn {j} (hsing_le j) i j (Finset.mem_singleton_self j),
    add_le_add le_rfl ?_⟩
  · intro i; rw [worstCaseScenarioValue_le_iff]; intro S hS
    rcases Finset.eq_empty_or_nonempty S with rfl | ⟨j, hj⟩
    · simp [hx_nn i]
    · have hcard1 : S.card = 1 := by have := Finset.card_pos.2 ⟨j, hj⟩; omega
      obtain ⟨j', hj'⟩ := Finset.card_eq_one.1 hcard1
      rw [hj'] at hj; obtain rfl := Finset.mem_singleton.1 hj; subst hj'
      simpa [y_stat] using hy_cap {j} hS i
  · rw [worstCaseStaticAssignCost_def, worstCaseScenarioValue_le_iff]; intro S hS
    rcases Finset.eq_empty_or_nonempty S with rfl | ⟨j, hj⟩
    · simp only [Finset.sum_empty]; rw [worstCaseAssignCost_def]
      exact worstCaseScenarioValue_nonneg fun S' hS' =>
        scenarioAssignCost_nonneg locF locC (hy_nn S' hS')
    · have hcard1 : S.card = 1 := by have := Finset.card_pos.2 ⟨j, hj⟩; omega
      obtain ⟨j', hj'⟩ := Finset.card_eq_one.1 hcard1
      rw [hj'] at hj; obtain rfl := Finset.mem_singleton.1 hj; subst hj'
      have heq : ∑ j'' ∈ ({j} : Finset C), clientStaticCost locF locC y_stat j'' =
          scenarioAssignCost locF locC y {j} := by
        simp [clientStaticCost_def, scenarioAssignCost_def, y_stat]
      rw [heq, worstCaseAssignCost_def]
      exact le_worstCaseScenarioValue (scenarioAssignCost locF locC y) hS

/-- Static-assignment approximation guarantee: for $k \ge 3$, the optimal static objective
`Static-SCRFL` is within $197 \cdot (\log k / \log \log k)$ of `(LP-SCRFL)`. -/
theorem optStaticSCRFL_le_log_approx_optLPSCRFL {F C X : Type*} [Fintype F] [Nonempty F]
    [Fintype C] [PseudoMetricSpace X] {cost : F → ℝ} (hcost : ∀ i, 0 ≤ cost i)
    (locF : F → X) (locC : C → X) {k : ℕ} (hk : 3 ≤ k) :
    optStaticSCRFL cost locF locC k ≤
      197 * (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) *
        optLPSCRFL cost locF locC k := by
  rw [optStaticSCRFL_def, optLPSCRFL_def]
  obtain ⟨x₀, y₀, h₀⟩ := exists_isStaticSCRFLFeasible (F := F) (C := C) k
  let S_st := { v : ℝ | ∃ x y,
    IsStaticSCRFLFeasible k x y ∧ v = staticScrflObj cost locF locC k x y }
  let S_lp := { v : ℝ | ∃ x y, IsLPSCRFLFeasible k x y ∧ v = lpScrflObj cost locF locC k x y }
  have hlp_ne : S_lp.Nonempty := ⟨lpScrflObj cost locF locC k x₀ (liftStaticPolicy y₀),
    x₀, liftStaticPolicy y₀, h₀.toLPSCRFL, rfl⟩
  have hst_bdd : BddBelow S_st :=
    ⟨0, fun _ ⟨_, _, hxy, hv⟩ => hv ▸ staticScrflObj_nonneg hcost locF locC k hxy⟩
  let M : ℝ := 197 * (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)))
  have hM_pos : 0 < M := by
    obtain ⟨hα, _⟩ := alpha_log_bounds hk
    have hα_pos : 0 < Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)) := lt_trans zero_lt_one hα
    dsimp only [M]; positivity
  have hdiv : sInf S_st / M ≤ sInf S_lp := by
    refine le_csInf hlp_ne ?_
    rintro v ⟨x, y, hfeas, rfl⟩
    rw [isLPSCRFLFeasible_iff] at hfeas
    obtain ⟨xs, ys, hs1, hs2, hs3, hs4, hbound⟩ :=
      exists_static_scrfl_log_approx hcost hk hfeas.1 hfeas.2.1 hfeas.2.2.1 hfeas.2.2.2 locF locC
    have hs_mem : staticScrflObj cost locF locC k xs ys ∈ S_st :=
      ⟨xs, ys, (isStaticSCRFLFeasible_iff k xs ys).2 ⟨hs1, hs2, hs3, hs4⟩, rfl⟩
    have hle_inf := csInf_le hst_bdd hs_mem
    rw [staticScrflObj_def] at hle_inf
    rw [lpScrflObj_def]
    exact (div_le_iff₀' hM_pos).2 (le_trans hle_inf hbound)
  exact (div_le_iff₀' hM_pos).1 hdiv

/-- For $k = 1$, `Static-SCRFL` equals `(LP-SCRFL)` exactly. -/
theorem optStaticSCRFL_eq_optLPSCRFL_of_eq_one {F C X : Type*} [Fintype F] [Nonempty F]
    [Fintype C] [PseudoMetricSpace X] {cost : F → ℝ} (hcost : ∀ i, 0 ≤ cost i)
    (locF : F → X) (locC : C → X) :
    optStaticSCRFL cost locF locC 1 = optLPSCRFL cost locF locC 1 := by
  refine le_antisymm ?_ (optLPSCRFL_le_optStaticSCRFL hcost locF locC 1)
  rw [optStaticSCRFL_def, optLPSCRFL_def]
  obtain ⟨x₀, y₀, h₀⟩ := exists_isStaticSCRFLFeasible (F := F) (C := C) 1
  let S_st := { v : ℝ | ∃ x y,
    IsStaticSCRFLFeasible 1 x y ∧ v = staticScrflObj cost locF locC 1 x y }
  let S_lp := { v : ℝ | ∃ x y, IsLPSCRFLFeasible 1 x y ∧ v = lpScrflObj cost locF locC 1 x y }
  have hlp_ne : S_lp.Nonempty := ⟨lpScrflObj cost locF locC 1 x₀ (liftStaticPolicy y₀),
    x₀, liftStaticPolicy y₀, h₀.toLPSCRFL, rfl⟩
  have hst_bdd : BddBelow S_st :=
    ⟨0, fun _ ⟨_, _, hxy, hv⟩ => hv ▸ staticScrflObj_nonneg hcost locF locC 1 hxy⟩
  refine le_csInf hlp_ne ?_
  rintro v ⟨x, y, hfeas, rfl⟩
  rw [isLPSCRFLFeasible_iff] at hfeas
  obtain ⟨ys, hs1, hs2, hs3, hbound⟩ :=
    exists_static_scrfl_exact_of_le_one le_rfl le_rfl
      hfeas.1 hfeas.2.1 hfeas.2.2.1 hfeas.2.2.2 cost locF locC
  have hs_mem : staticScrflObj cost locF locC 1 x ys ∈ S_st :=
    ⟨x, ys, (isStaticSCRFLFeasible_iff 1 x ys).2 ⟨hs1, hs2, hfeas.1, hs3⟩, rfl⟩
  have hle_inf := csInf_le hst_bdd hs_mem
  rw [staticScrflObj_def] at hle_inf
  rw [lpScrflObj_def]
  exact le_trans hle_inf hbound

/-- For $k = 2$, taking $\alpha = 2$ yields a constant-factor static assignment approximation
`optStaticSCRFL ≤ 117 * optLPSCRFL`. -/
theorem optStaticSCRFL_le_const_optLPSCRFL_of_eq_two {F C X : Type*} [Fintype F] [Nonempty F]
    [Fintype C] [PseudoMetricSpace X] {cost : F → ℝ} (hcost : ∀ i, 0 ≤ cost i)
    (locF : F → X) (locC : C → X) :
    optStaticSCRFL cost locF locC 2 ≤ 117 * optLPSCRFL cost locF locC 2 := by
  rw [optStaticSCRFL_def, optLPSCRFL_def]
  obtain ⟨x₀, y₀, h₀⟩ := exists_isStaticSCRFLFeasible (F := F) (C := C) 2
  let S_st := { v : ℝ | ∃ x y,
    IsStaticSCRFLFeasible 2 x y ∧ v = staticScrflObj cost locF locC 2 x y }
  let S_lp := { v : ℝ | ∃ x y, IsLPSCRFLFeasible 2 x y ∧ v = lpScrflObj cost locF locC 2 x y }
  have hlp_ne : S_lp.Nonempty := ⟨lpScrflObj cost locF locC 2 x₀ (liftStaticPolicy y₀),
    x₀, liftStaticPolicy y₀, h₀.toLPSCRFL, rfl⟩
  have hst_bdd : BddBelow S_st :=
    ⟨0, fun _ ⟨_, _, hxy, hv⟩ => hv ▸ staticScrflObj_nonneg hcost locF locC 2 hxy⟩
  have hdiv : sInf S_st / 117 ≤ sInf S_lp := by
    refine le_csInf hlp_ne ?_
    rintro v ⟨x, y, hfeas, rfl⟩
    rw [isLPSCRFLFeasible_iff] at hfeas
    obtain ⟨xs, ys, hs1, hs2, hs3, hs4, hbound⟩ :=
      exists_static_scrfl_bound_of_alpha hcost (by omega : 1 ≤ 2)
        hfeas.1 hfeas.2.1 hfeas.2.2.1 hfeas.2.2.2 locF locC (by norm_num : (1 : ℝ) < 2)
    have hlog2 : Real.logb 2 ((2 : ℕ) : ℝ) = 1 := by simp
    have hmax : max (2 + 2 * (2 : ℝ)) (40 * Real.logb 2 ((2 : ℕ) : ℝ) + 77) = 117 := by
      rw [hlog2]; norm_num
    rw [hmax] at hbound
    have hs_mem : staticScrflObj cost locF locC 2 xs ys ∈ S_st :=
      ⟨xs, ys, (isStaticSCRFLFeasible_iff 2 xs ys).2 ⟨hs1, hs2, hs3, hs4⟩, rfl⟩
    have hle_inf := csInf_le hst_bdd hs_mem
    rw [staticScrflObj_def] at hle_inf
    rw [lpScrflObj_def]
    exact (div_le_iff₀' (by norm_num : (0 : ℝ) < 117)).2 (le_trans hle_inf hbound)
  exact (div_le_iff₀' (by norm_num : (0 : ℝ) < 117)).1 hdiv

private lemma staticGap_optLPSCRFL_le :
    let cost : Bool → ℝ := fun _ => 1000
    let locF : Bool → ℝ := fun b => if b then 100 else 0
    let locC : Fin 3 → ℝ := fun j => if j = 2 then 100 else 0
    optLPSCRFL cost locF locC 2 ≤ 2000 + 200 / 3 := by
  intro cost locF locC
  let x₀ : Bool → ℝ := fun b => if b then 2 / 3 else 4 / 3
  let y₀ : Finset (Fin 3) → Bool → Fin 3 → ℝ := fun S i j =>
    if 0 ∈ S ∧ 1 ∈ S then
      if j = 0 then (if i = false then 1 else 0)
      else if j = 1 then (if i = false then 1 / 3 else 2 / 3)
      else 0
    else
      if j = 2 then (if i = false then 1 / 3 else 2 / 3)
      else (if i = false then 1 else 0)
  have hx₀_nn : ∀ i : Bool, 0 ≤ x₀ i := fun i => by cases i <;> norm_num [x₀]
  have hy₀_nn : ∀ S i j, 0 ≤ y₀ S i j := fun S i j => by
    dsimp only [y₀]; split_ifs <;> norm_num
  have hnot2 : ∀ S : Finset (Fin 3), S.card ≤ 2 → 0 ∈ S → 1 ∈ S → 2 ∉ S := by
    intro S hS h0 h1 h2
    have huniv : (Finset.univ : Finset (Fin 3)) ⊆ S := by
      intro x _; fin_cases x <;> assumption
    have hcard : 3 ≤ S.card := by
      simpa using Finset.card_le_card huniv
    omega
  have hfeas : IsLPSCRFLFeasible 2 x₀ y₀ := by
    rw [isLPSCRFLFeasible_iff]
    refine ⟨hx₀_nn, ?_, ?_, fun S _ i j _ => hy₀_nn S i j⟩
    · intro S hS j hj
      rw [Fintype.sum_bool]
      by_cases h01 : 0 ∈ S ∧ 1 ∈ S
      · fin_cases j
        · simp [y₀, h01]
        · simp [y₀, h01]; norm_num
        · exact absurd hj (hnot2 S hS h01.1 h01.2)
      · fin_cases j <;> simp [y₀, h01]; norm_num
    · intro S hS i
      by_cases h01 : 0 ∈ S ∧ 1 ∈ S
      · have hsub : S ⊆ ({0, 1} : Finset (Fin 3)) := by
          intro j hj; fin_cases j
          · simp
          · simp
          · exact absurd hj (hnot2 S hS h01.1 h01.2)
        calc ∑ j ∈ S, y₀ S i j
            ≤ ∑ j ∈ ({0, 1} : Finset (Fin 3)), y₀ S i j :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hy₀_nn S i j
          _ = y₀ S i 0 + y₀ S i 1 := Finset.sum_pair (by decide)
          _ ≤ x₀ i := by cases i <;> simp [y₀, h01, x₀]; norm_num
      · rcases not_and_or.1 h01 with h0 | h1
        · have hsub : S ⊆ ({1, 2} : Finset (Fin 3)) := by
            intro j hj; fin_cases j
            · exact absurd hj h0
            · simp
            · simp
          calc ∑ j ∈ S, y₀ S i j
              ≤ ∑ j ∈ ({1, 2} : Finset (Fin 3)), y₀ S i j :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hy₀_nn S i j
            _ = y₀ S i 1 + y₀ S i 2 := Finset.sum_pair (by decide)
            _ ≤ x₀ i := by cases i <;> simp [y₀, h01, x₀]; norm_num
        · have hsub : S ⊆ ({0, 2} : Finset (Fin 3)) := by
            intro j hj; fin_cases j
            · simp
            · exact absurd hj h1
            · simp
          calc ∑ j ∈ S, y₀ S i j
              ≤ ∑ j ∈ ({0, 2} : Finset (Fin 3)), y₀ S i j :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hy₀_nn S i j
            _ = y₀ S i 0 + y₀ S i 2 := Finset.sum_pair (by decide)
            _ ≤ x₀ i := by cases i <;> simp [y₀, h01, x₀]; norm_num
  have hwc : worstCaseAssignCost locF locC y₀ 2 ≤ 200 / 3 := by
    rw [worstCaseAssignCost_def, worstCaseScenarioValue_le_iff]
    intro S hS
    rw [scenarioAssignCost_def]
    have hterm_nn : ∀ (i : Bool) (j : Fin 3), 0 ≤ distFC locF locC i j * y₀ S i j :=
      fun i j => mul_nonneg (distFC_nonneg locF locC i j) (hy₀_nn S i j)
    by_cases h01 : 0 ∈ S ∧ 1 ∈ S
    · have hsub : S ⊆ ({0, 1} : Finset (Fin 3)) := by
        intro j hj; fin_cases j
        · simp
        · simp
        · exact absurd hj (hnot2 S hS h01.1 h01.2)
      calc ∑ i : Bool, ∑ j ∈ S, distFC locF locC i j * y₀ S i j
          ≤ ∑ i : Bool, ∑ j ∈ ({0, 1} : Finset (Fin 3)), distFC locF locC i j * y₀ S i j :=
            Finset.sum_le_sum fun i _ =>
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hterm_nn i j
        _ ≤ 200 / 3 := by
            rw [Fintype.sum_bool, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
            simp [locF, locC, y₀, h01, distFC_def]
            norm_num
    · rcases not_and_or.1 h01 with h0 | h1
      · have hsub : S ⊆ ({1, 2} : Finset (Fin 3)) := by
          intro j hj; fin_cases j
          · exact absurd hj h0
          · simp
          · simp
        calc ∑ i : Bool, ∑ j ∈ S, distFC locF locC i j * y₀ S i j
            ≤ ∑ i : Bool, ∑ j ∈ ({1, 2} : Finset (Fin 3)), distFC locF locC i j * y₀ S i j :=
              Finset.sum_le_sum fun i _ =>
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hterm_nn i j
          _ ≤ 200 / 3 := by
              rw [Fintype.sum_bool, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
              simp [locF, locC, y₀, h01, distFC_def]
              norm_num
      · have hsub : S ⊆ ({0, 2} : Finset (Fin 3)) := by
          intro j hj; fin_cases j
          · simp
          · exact absurd hj h1
          · simp
        calc ∑ i : Bool, ∑ j ∈ S, distFC locF locC i j * y₀ S i j
            ≤ ∑ i : Bool, ∑ j ∈ ({0, 2} : Finset (Fin 3)), distFC locF locC i j * y₀ S i j :=
              Finset.sum_le_sum fun i _ =>
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hterm_nn i j
          _ ≤ 200 / 3 := by
              rw [Fintype.sum_bool, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
              simp [locF, locC, y₀, h01, distFC_def]
              norm_num
  have hobj : lpScrflObj cost locF locC 2 x₀ y₀ ≤ 2000 + 200 / 3 := by
    rw [lpScrflObj_def, firstStageCost_def, Fintype.sum_bool]
    have h1st : cost true * x₀ true + cost false * x₀ false = 2000 := by
      norm_num [cost, x₀]
    linarith
  rw [optLPSCRFL_def]
  refine le_trans (csInf_le ⟨0, ?_⟩ ⟨x₀, y₀, hfeas, rfl⟩) hobj
  rintro w ⟨x', y', h', rfl⟩
  exact lpScrflObj_nonneg (fun _ => by norm_num [cost]) h'

private lemma staticGap_le_optStaticSCRFL :
    let cost : Bool → ℝ := fun _ => 1000
    let locF : Bool → ℝ := fun b => if b then 100 else 0
    let locC : Fin 3 → ℝ := fun j => if j = 2 then 100 else 0
    2100 ≤ optStaticSCRFL cost locF locC 2 := by
  intro cost locF locC
  obtain ⟨x₀, y₀, h₀⟩ := exists_isStaticSCRFLFeasible (F := Bool) (C := Fin 3) 2
  rw [optStaticSCRFL_def]
  refine le_csInf ⟨staticScrflObj cost locF locC 2 x₀ y₀, x₀, y₀, h₀, rfl⟩ ?_
  rintro v ⟨x, y, hfeas, rfl⟩
  rw [isStaticSCRFLFeasible_iff] at hfeas
  obtain ⟨hcov, hcap, _, _⟩ := hfeas
  have hc0 : 1 ≤ y false 0 + y true 0 := by
    have h := hcov 0; rw [Fintype.sum_bool] at h; linarith
  have hc1 : 1 ≤ y false 1 + y true 1 := by
    have h := hcov 1; rw [Fintype.sum_bool] at h; linarith
  have hc2 : 1 ≤ y false 2 + y true 2 := by
    have h := hcov 2; rw [Fintype.sum_bool] at h; linarith
  have hpair_cap : ∀ (i : Bool) {a b : Fin 3}, a ≠ b → y i a + y i b ≤ x i := by
    intro i a b hab
    have h := worstCaseScenarioValue_le_iff.1 (hcap i) ({a, b} : Finset (Fin 3))
      Finset.card_le_two
    rwa [Finset.sum_pair hab] at h
  have hf01 := hpair_cap false (by decide : (0 : Fin 3) ≠ 1)
  have hf02 := hpair_cap false (by decide : (0 : Fin 3) ≠ 2)
  have hf12 := hpair_cap false (by decide : (1 : Fin 3) ≠ 2)
  have ht01 := hpair_cap true (by decide : (0 : Fin 3) ≠ 1)
  have ht02 := hpair_cap true (by decide : (0 : Fin 3) ≠ 2)
  have ht12 := hpair_cap true (by decide : (1 : Fin 3) ≠ 2)
  have hcs0 : clientStaticCost locF locC y 0 = 100 * y true 0 := by
    rw [clientStaticCost_def, Fintype.sum_bool]
    simp [locF, locC, distFC_def]
  have hcs1 : clientStaticCost locF locC y 1 = 100 * y true 1 := by
    rw [clientStaticCost_def, Fintype.sum_bool]
    simp [locF, locC, distFC_def]
  have hcs2 : clientStaticCost locF locC y 2 = 100 * y false 2 := by
    rw [clientStaticCost_def, Fintype.sum_bool]
    simp [locF, locC, distFC_def]
  have hw02 : 100 * y true 0 + 100 * y false 2 ≤ worstCaseStaticAssignCost locF locC y 2 := by
    rw [worstCaseStaticAssignCost_def]
    have h := le_worstCaseScenarioValue
      (fun S => ∑ j ∈ S, clientStaticCost locF locC y j)
      (Finset.card_le_two : ({0, 2} : Finset (Fin 3)).card ≤ 2)
    rw [Finset.sum_pair (by decide), hcs0, hcs2] at h
    exact h
  have hw12 : 100 * y true 1 + 100 * y false 2 ≤ worstCaseStaticAssignCost locF locC y 2 := by
    rw [worstCaseStaticAssignCost_def]
    have h := le_worstCaseScenarioValue
      (fun S => ∑ j ∈ S, clientStaticCost locF locC y j)
      (Finset.card_le_two : ({1, 2} : Finset (Fin 3)).card ≤ 2)
    rw [Finset.sum_pair (by decide), hcs1, hcs2] at h
    exact h
  have h1st : firstStageCost cost x = 1000 * x false + 1000 * x true := by
    rw [firstStageCost_def, Fintype.sum_bool]; simp [cost]; ring
  rw [staticScrflObj_def, h1st]
  linarith

/-- Concrete separation instance showing that static assignment policies are strictly suboptimal
in general for `(LP-SCRFL)`: for `F = Bool`, `C = Fin 3`, `k = 2`, uniform supply costs `1000`,
and two client-facility clusters at distance `100`, `optLPSCRFL ≤ 2000 + 200 / 3 < 2100 ≤
optStaticSCRFL`. -/
theorem exists_optLPSCRFL_lt_optStaticSCRFL :
    ∃ (cost : Bool → ℝ) (locF : Bool → ℝ) (locC : Fin 3 → ℝ) (k : ℕ),
      (∀ i, 0 ≤ cost i) ∧
      optLPSCRFL cost locF locC k < optStaticSCRFL cost locF locC k := by
  let cost : Bool → ℝ := fun _ => 1000
  let locF : Bool → ℝ := fun b => if b then 100 else 0
  let locC : Fin 3 → ℝ := fun j => if j = 2 then 100 else 0
  have hcost : ∀ i : Bool, 0 ≤ cost i := fun _ => by norm_num [cost]
  have hle : optLPSCRFL cost locF locC 2 ≤ 2000 + 200 / 3 := staticGap_optLPSCRFL_le
  have hge : 2100 ≤ optStaticSCRFL cost locF locC 2 := staticGap_le_optStaticSCRFL
  exact ⟨cost, locF, locC, 2, hcost, by linarith⟩

end MainApproximation

end Papers.arxiv_2011_04925
end
