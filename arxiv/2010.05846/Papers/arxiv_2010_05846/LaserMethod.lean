module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Alman, Virginia Vassilevska Williams,
   "A Refined Laser Method and Faster Matrix Multiplication", arXiv:2010.05846,
   https://arxiv.org/abs/2010.05846, DOI: https://doi.org/10.46298/theoretics.24.21. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2010_05846.LaserAppendix
public import Papers.arxiv_2010_05846.TensorValue
public import Mathlib.Analysis.Real.Sqrt

import Papers.arxiv_2010_05846.Diagonalization
import Papers.arxiv_2010_05846.CoppersmithWinogradRank
import Papers.arxiv_2010_05846.LaserBlocks
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Refined Laser Method (Section 4)

This module proves the fixed-`n` Salem–Spencer hashing grid lower bound (`refined_laser_grid_step`)
and **Theorem 4.1 (`refined_laser_method`, `thm:main`)** from Alman and Vassilevska Williams
(arXiv:2010.05846), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2010_05846

open Filter Topology PaperLib PaperLib.PiTensorProduct
open scoped BigOperators

attribute [local instance] PPartitionedTensor.fintypeX PPartitionedTensor.fintypeY
  PPartitionedTensor.fintypeZ PPartitionedTensor.decEqX PPartitionedTensor.decEqY
  PPartitionedTensor.decEqZ

/-! ## Section 1: Fixed-`n` Grid Step and Proof of Theorem 4.1 (`thm:main`) -/

private noncomputable def sigmaBiUnionEquiv {U : Type*} {n₀ : ℕ} (I : Finset (Fin n₀))
    (PU : Fin n₀ → Set U) (hd : Pairwise fun a b ↦ Disjoint (PU a) (PU b)) :
    (Σ i : I, {u : U // u ∈ PU i.1}) ≃ {u : U // u ∈ ⋃ i ∈ I, PU i} where
  toFun := fun ⟨i, ⟨u, hu⟩⟩ ↦ ⟨u, Set.mem_biUnion i.2 hu⟩
  invFun := fun ⟨u, hu⟩ ↦
    let h := Set.mem_iUnion₂.mp hu
    ⟨⟨h.choose, h.choose_spec.choose⟩, ⟨u, h.choose_spec.choose_spec⟩⟩
  left_inv := fun ⟨⟨i, hi⟩, ⟨u, hu⟩⟩ ↦ by
    dsimp only
    have h := Set.mem_iUnion₂.mp (Set.mem_biUnion hi hu)
    have hi' : h.choose = i := by
      by_contra hne; exact Set.disjoint_left.mp (hd hne) h.choose_spec.choose_spec hu
    refine Sigma.ext (Subtype.ext hi') ?_; subst hi'; rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl

private def blockIdxSum {k₁ k₂ k₃ n : ℕ} (B : Fin n → Fin k₁ × Fin k₂ × Fin k₃) : ℕ :=
  (∑ l : Fin n, ((B l).1.1 + 1)) + (∑ l : Fin n, ((B l).2.1.1 + 1)) +
    (∑ l : Fin n, ((B l).2.2.1 + 1))

private def blockVecNat {k₁ k₂ k₃ n : ℕ} (B : Fin n → Fin k₁ × Fin k₂ × Fin k₃)
    (p : Fin n × Fin 3) : ℕ :=
  match p.2 with
  | ⟨0, _⟩ => (B p.1).1.1 + 1 | ⟨1, _⟩ => (B p.1).2.1.1 + 1 | ⟨2, _⟩ => (B p.1).2.2.1 + 1

private lemma blockVecNat_inj {k₁ k₂ k₃ n : ℕ} :
    Function.Injective (@blockVecNat k₁ k₂ k₃ n) := fun B₁ B₂ h ↦ funext fun l ↦ by
  have h0 := congrFun h (l, ⟨0, by decide⟩)
  have h1 := congrFun h (l, ⟨1, by decide⟩)
  have h2 := congrFun h (l, ⟨2, by decide⟩)
  dsimp [blockVecNat] at h0 h1 h2
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

private lemma sum_blockVecNat {k₁ k₂ k₃ n : ℕ} (B : Fin n → Fin k₁ × Fin k₂ × Fin k₃) :
    (∑ p : Fin n × Fin 3, blockVecNat B p) = blockIdxSum B := by
  rw [Fintype.sum_prod_type_right, Fin.sum_univ_three]; rfl

private lemma card_filter_map_prod3 {S T : Type*}
    (SeqM : Finset S) (e : T ≃ S × S × S) (Q : T → Prop) [DecidablePred Q]
    (p₁ p₂ p₃ : S → Prop) [DecidablePred p₁] [DecidablePred p₂] [DecidablePred p₃]
    (hiff : ∀ s₁ s₂ s₃, Q (e.symm (s₁, s₂, s₃)) ↔ p₁ s₁ ∧ p₂ s₂ ∧ p₃ s₃) :
    (((SeqM ×ˢ (SeqM ×ˢ SeqM)).map e.symm.toEmbedding).filter Q).card =
      (SeqM.filter p₁).card * ((SeqM.filter p₂).card * (SeqM.filter p₃).card) := by
  rw [← Finset.card_product, ← Finset.card_product]
  refine Finset.card_bij (fun t _ ↦ e t) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
  · intro t ht; rcases Finset.mem_filter.mp ht with ⟨htA, htQ⟩
    rcases Finset.mem_map.mp htA with ⟨⟨s₁, s₂, s₃⟩, hS, rfl⟩
    simp only [Equiv.coe_toEmbedding, Equiv.apply_symm_apply] at htQ ⊢
    rcases Finset.mem_product.mp hS with ⟨hs₁, hs₂₃⟩
    rcases Finset.mem_product.mp hs₂₃ with ⟨hs₂, hs₃⟩
    rcases (hiff s₁ s₂ s₃).mp htQ with ⟨h1, h2, h3⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hs₁, h1⟩,
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hs₂, h2⟩, Finset.mem_filter.mpr ⟨hs₃, h3⟩⟩⟩
  · rintro ⟨s₁, s₂, s₃⟩ hS
    rcases Finset.mem_product.mp hS with ⟨hs₁, hs₂₃⟩
    rcases Finset.mem_product.mp hs₂₃ with ⟨hs₂, hs₃⟩
    exact ⟨e.symm (s₁, s₂, s₃), Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨(s₁, s₂, s₃),
      Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hs₁).1, Finset.mem_product.mpr
        ⟨(Finset.mem_filter.mp hs₂).1, (Finset.mem_filter.mp hs₃).1⟩⟩, rfl⟩,
      (hiff s₁ s₂ s₃).mpr ⟨(Finset.mem_filter.mp hs₁).2, (Finset.mem_filter.mp hs₂).2,
        (Finset.mem_filter.mp hs₃).2⟩⟩, Equiv.apply_symm_apply _ _⟩

private lemma sum_card_filter_eq_if {L B C T : Type*} [Fintype L] [Fintype B] [Fintype C]
    [DecidableEq T] (s₀ : L → T) (mk : B → C → T)
    (Q : T → Prop) [DecidablePred Q] (hiff : ∀ t, Q t ↔ ∃ b c, t = mk b c)
    (hinj : ∀ b₁ c₁ b₂ c₂, mk b₁ c₁ = mk b₂ c₂ → b₁ = b₂ ∧ c₁ = c₂) :
    (∑ b : B, ∑ c : C, (Finset.univ.filter fun l ↦ s₀ l = mk b c).card) =
      (Finset.univ.filter fun l ↦ Q (s₀ l)).card := by
  simp_rw [Finset.card_filter]
  refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hQ : Q (s₀ l)
  · rcases (hiff (s₀ l)).mp hQ with ⟨b₀, c₀, heq⟩
    rw [ite_eq_left hQ, Finset.sum_eq_single b₀, Finset.sum_eq_single c₀, ite_eq_left heq]
    · intro c _ hc; exact ite_eq_right fun h ↦ hc (hinj _ _ _ _ (heq.symm.trans h)).2.symm
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hb; refine Finset.sum_eq_zero fun c _ ↦
        ite_eq_right fun h ↦ hb (hinj _ _ _ _ (heq.symm.trans h)).1.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hQ]
    exact Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun c _ ↦
      ite_eq_right fun h ↦ hQ ((hiff (s₀ l)).mpr ⟨b, c, h⟩)

private lemma fun_prod3_eq_iff {A B C : Type*} {n : ℕ}
    (f : Fin n → A) (g : Fin n → B) (k : Fin n → C) (M : Fin n → A × B × C) :
    (fun l ↦ (f l, g l, k l)) = M ↔
      f = (fun l ↦ (M l).1) ∧ g = (fun l ↦ (M l).2.1) ∧ k = (fun l ↦ (M l).2.2) :=
  ⟨fun h ↦ ⟨funext fun l ↦ congrArg Prod.fst (congrFun h l),
    funext fun l ↦ congrArg (fun p ↦ p.2.1) (congrFun h l),
    funext fun l ↦ congrArg (fun p ↦ p.2.2) (congrFun h l)⟩,
   fun ⟨e1, e2, e3⟩ ↦ funext fun l ↦ Prod.ext (congrFun e1 l)
     (Prod.ext (congrFun e2 l) (congrFun e3 l))⟩

private lemma fiber_card_const_classical {T B : Type*} [Finite T] [DecidableEq T]
    [Finite B] [DecidableEq B] {n : ℕ} (S : Finset T) (m : T → ℕ) (π : T → B) (c : B → ℕ)
    (hc : ∀ b, c b = ∑ t ∈ S.filter (fun t ↦ π t = b), m t)
    (SeqM : Finset (Fin n → T)) (HistB : Finset (Fin n → B))
    (fib : (Fin n → B) → Finset (Fin n → T))
    (hSeq : ∀ s, s ∈ SeqM ↔ (∀ l, s l ∈ S) ∧
      ∀ t ∈ S, (Finset.univ.filter fun l ↦ s l = t).card = m t)
    (hHist : ∀ u, u ∈ HistB ↔ ∀ b, (Finset.univ.filter fun l ↦ u l = b).card = c b)
    (hfib : ∀ u s, s ∈ fib u ↔ s ∈ SeqM ∧ (fun l ↦ π (s l)) = u) :
    (∀ s ∈ SeqM, (fun l ↦ π (s l)) ∈ HistB) ∧
    ∃ deg : ℕ, SeqM.card = HistB.card * deg ∧ ∀ u ∈ HistB, (fib u).card = deg := by
  let _ := Fintype.ofFinite T; let _ := Fintype.ofFinite B
  have h := fiber_card_const_of_proj (n := n) S m π c hc; dsimp only at h
  rcases h with ⟨hmap, deg, hmul, hdeg⟩
  refine ⟨fun s hs ↦ ?_, deg, ?_, fun u hu ↦ ?_⟩
  · refine (hHist _).mpr ?_
    have hm := hmap s (by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, (hSeq s).mp hs⟩)
    rw [Finset.mem_filter] at hm; exact hm.2
  · refine Eq.trans (congrArg Finset.card (Finset.ext fun s ↦ ?_))
      (hmul.trans (congrArg (· * deg) (congrArg Finset.card (Finset.ext fun u ↦ ?_))))
    · rw [hSeq s, Finset.mem_filter]; exact (and_iff_right (Finset.mem_univ _)).symm
    · rw [Finset.mem_filter, hHist u]; exact and_iff_right (Finset.mem_univ _)
  · refine Eq.trans (congrArg Finset.card (Finset.ext fun s ↦ ?_))
      (hdeg u (by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, (hHist u).mp hu⟩))
    rw [hfib u s, Finset.mem_filter, Finset.mem_filter, hSeq s]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨Finset.mem_univ _, h1⟩, h2⟩, fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Steps 1–2 of Theorem 4.1: multinomial block sets, uniform projection degree `R`, block value
lower bounds, and marginal-entropy bounds on `BxSet`, `AlphaTriples`, and `NonzeroTriples`. -/
private theorem grid_block_family_exists {F : Type*} [Field F] (P : PPartitionedTensor F)
    (τ : ℝ) {n : ℕ} (hn : 1 ≤ n) (m : Fin P.kX × Fin P.kY × Fin P.kZ → ℕ)
    (hm_out : ∀ t ∉ P.support, m t = 0) (hm_sum : ∑ t ∈ P.support, m t = n) :
    let α' : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ := fun t ↦ (m t : ℝ) / (n : ℝ)
    let V : Fin P.kX → Fin P.kY → Fin P.kZ → ℝ := fun i j k ↦ tauValue F (P.subtensor i j k) τ
    let K : ℕ := max P.kX (max P.kY P.kZ)
    ∃ (BxSet : Finset (BlockX P n)) (BySet : Finset (BlockY P n)) (BzSet : Finset (BlockZ P n))
      (AlphaTriples NonzeroTriples : Finset (BlockX P n × BlockY P n × BlockZ P n)) (R : ℕ),
      (1 ≤ BxSet.card ∧ 1 ≤ AlphaTriples.card ∧ 1 ≤ R ∧ R ≤ K ^ (9 * n)) ∧
      BxSet.card * R = AlphaTriples.card ∧
      AlphaTriples ⊆ NonzeroTriples ∧
      (∀ t, t ∈ NonzeroTriples ↔ t.1 ∈ BxSet ∧ t.2.1 ∈ BySet ∧ t.2.2 ∈ BzSet ∧
        triZeroOut (triTensorPow (symTensor P.T) n)
          {x | bMapX P x = t.1} {y | bMapY P y = t.2.1} {z | bMapZ P z = t.2.2} ≠ 0) ∧
      (∀ BX ∈ BxSet, (AlphaTriples.filter fun t ↦ t.1 = BX).card = R) ∧
      (∀ BY ∈ BySet, (AlphaTriples.filter fun t ↦ t.2.1 = BY).card = R) ∧
      (∀ BZ ∈ BzSet, (AlphaTriples.filter fun t ↦ t.2.2 = BZ).card = R) ∧
      (∀ B₁ ∈ BxSet, ∀ B₂ ∈ BxSet, blockIdxSum B₁ = blockIdxSum B₂) ∧
      (∀ B₁ ∈ BySet, ∀ B₂ ∈ BySet, blockIdxSum B₁ = blockIdxSum B₂) ∧
      (∀ t ∈ AlphaTriples, (P.alphaV V α') ^ (3 * n) ≤
        tauValue F (triRestrictSub (triTensorPow (symTensor P.T) n)
          {x | bMapX P x = t.1} {y | bMapY P y = t.2.1} {z | bMapZ P z = t.2.2}) τ) ∧
      (P.alphaB α') ^ (3 * n) / ((n : ℝ) + 1) ^ (P.kX + P.kY + P.kZ) ≤ (BxSet.card : ℝ) ∧
      (P.alphaN α') ^ (3 * n) / ((n : ℝ) + 1) ^ (3 * P.support.card) ≤ (AlphaTriples.card : ℝ) ∧
      ((max 1 NonzeroTriples.card : ℕ) : ℝ) ≤
        ((n : ℝ) + 1) ^ (3 * P.support.card) * (P.maxBetaN α') ^ (3 * n) := by
  classical
  let _ := P.fintypeX; let _ := P.fintypeY; let _ := P.fintypeZ
  intro α' V K
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hα' : P.IsDist α' := by
    refine (P.isDist_iff _).mpr
      ⟨fun t ↦ by dsimp [α']; positivity, fun t ht ↦ by simp [α', hm_out t ht], ?_⟩
    simp only [α', ← Finset.sum_div]
    rw [show ∑ t ∈ P.support, (m t : ℝ) = (n : ℝ) by exact_mod_cast hm_sum, div_self hn_pos.ne']
  let cX (i : Fin P.kX) : ℕ := ∑ j : Fin P.kY, ∑ k : Fin P.kZ, m (i, j, k)
  let cY (j : Fin P.kY) : ℕ := ∑ i : Fin P.kX, ∑ k : Fin P.kZ, m (i, j, k)
  let cZ (k : Fin P.kZ) : ℕ := ∑ i : Fin P.kX, ∑ j : Fin P.kY, m (i, j, k)
  have hm_univ : ∑ t : Fin P.kX × Fin P.kY × Fin P.kZ, m t = n :=
    (Finset.sum_subset (Finset.subset_univ _) fun t _ ht ↦ hm_out t ht).symm.trans hm_sum
  have hcX_sum : ∑ i : Fin P.kX, cX i = n := by
    rw [← hm_univ]; dsimp [cX]; rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Fintype.sum_prod_type]
  have hcY_sum : ∑ j : Fin P.kY, cY j = n := by
    rw [← hm_univ]; dsimp [cY]; rw [Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Fintype.sum_prod_type]
  have hcZ_sum : ∑ k : Fin P.kZ, cZ k = n := by
    rw [← hm_univ]; dsimp [cZ]; rw [Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hcX_real : ∀ i, (cX i : ℝ) / (n : ℝ) = P.xMarginal α' i := fun i ↦ by
    simp [cX, α', Finset.sum_div]
  have hcY_real : ∀ j, (cY j : ℝ) / (n : ℝ) = P.yMarginal α' j := fun j ↦ by
    simp [cY, α', Finset.sum_div]
  have hcZ_real : ∀ k, (cZ k : ℝ) / (n : ℝ) = P.zMarginal α' k := fun k ↦ by
    simp [cZ, α', Finset.sum_div]
  let HistX : Finset (Fin n → Fin P.kX) :=
    Finset.univ.filter fun u ↦ ∀ i, (Finset.univ.filter fun l ↦ u l = i).card = cX i
  let HistY : Finset (Fin n → Fin P.kY) :=
    Finset.univ.filter fun u ↦ ∀ j, (Finset.univ.filter fun l ↦ u l = j).card = cY j
  let HistZ : Finset (Fin n → Fin P.kZ) :=
    Finset.univ.filter fun u ↦ ∀ k, (Finset.univ.filter fun l ↦ u l = k).card = cZ k
  let SeqM : Finset (Fin n → Fin P.kX × Fin P.kY × Fin P.kZ) :=
    Finset.univ.filter fun s ↦ (∀ l, s l ∈ P.support) ∧
      ∀ t ∈ P.support, (Finset.univ.filter fun l ↦ s l = t).card = m t
  have hHistX_card : HistX.card = Nat.multinomial Finset.univ cX := by
    simpa [HistX] using card_fun_hist_eq_multinomial (Finset.univ : Finset (Fin P.kX)) cX hcX_sum
  have hHistY_card : HistY.card = Nat.multinomial Finset.univ cY := by
    simpa [HistY] using card_fun_hist_eq_multinomial (Finset.univ : Finset (Fin P.kY)) cY hcY_sum
  have hHistZ_card : HistZ.card = Nat.multinomial Finset.univ cZ := by
    simpa [HistZ] using card_fun_hist_eq_multinomial (Finset.univ : Finset (Fin P.kZ)) cZ hcZ_sum
  have hSeqM_card : SeqM.card = Nat.multinomial P.support m :=
    card_fun_hist_eq_multinomial P.support m hm_sum
  have hfilt_sub : ∀ (Q : Fin P.kX × Fin P.kY × Fin P.kZ → Prop) [DecidablePred Q],
      (∑ t : Fin P.kX × Fin P.kY × Fin P.kZ, if Q t then m t else 0) =
        ∑ t ∈ P.support.filter Q, m t := fun Q _ ↦ by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subset (fun t ht ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩) fun t ht hnot ↦
        hm_out t fun hs ↦ hnot (Finset.mem_filter.mpr ⟨hs, (Finset.mem_filter.mp ht).2⟩)).symm
  have hcX_filt : ∀ i : Fin P.kX, cX i = ∑ t ∈ P.support.filter (fun t ↦ t.1 = i), m t := fun i ↦ by
    rw [← hfilt_sub, Fintype.sum_prod_type, Finset.sum_eq_single i]
    · simp [cX, Fintype.sum_prod_type]
    · intro _ _ h; simp [h]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcY_filt : ∀ j : Fin P.kY, cY j = ∑ t ∈ P.support.filter (fun t ↦ t.2.1 = j), m t :=
    fun j ↦ by
      rw [← hfilt_sub]; dsimp [cY]; simp only [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]; simp
  have hcZ_filt : ∀ k : Fin P.kZ, cZ k = ∑ t ∈ P.support.filter (fun t ↦ t.2.2 = k), m t :=
    fun k ↦ by rw [← hfilt_sub]; dsimp [cZ]; simp [Fintype.sum_prod_type]
  obtain ⟨hmapX, degX, hdegX_mul, hdegX⟩ :=
    fiber_card_const_classical P.support m Prod.fst cX hcX_filt SeqM HistX
      (fun u ↦ SeqM.filter fun s ↦ (fun l ↦ (s l).1) = u)
      (fun s ↦ by simp [SeqM]) (fun u ↦ by simp [HistX]) (fun u s ↦ by simp)
  obtain ⟨hmapY, degY, hdegY_mul, hdegY⟩ :=
    fiber_card_const_classical P.support m (fun t ↦ t.2.1) cY hcY_filt SeqM HistY
      (fun u ↦ SeqM.filter fun s ↦ (fun l ↦ (s l).2.1) = u)
      (fun s ↦ by simp [SeqM]) (fun u ↦ by simp [HistY]) (fun u s ↦ by simp)
  obtain ⟨hmapZ, degZ, hdegZ_mul, hdegZ⟩ :=
    fiber_card_const_classical P.support m (fun t ↦ t.2.2) cZ hcZ_filt SeqM HistZ
      (fun u ↦ SeqM.filter fun s ↦ (fun l ↦ (s l).2.2) = u)
      (fun s ↦ by simp [SeqM]) (fun u ↦ by simp [HistZ]) (fun u s ↦ by simp)
  let BxSet : Finset (BlockX P n) :=
    Finset.univ.filter fun B ↦
      (fun l ↦ (B l).1) ∈ HistX ∧ (fun l ↦ (B l).2.1) ∈ HistY ∧ (fun l ↦ (B l).2.2) ∈ HistZ
  let BySet : Finset (BlockY P n) :=
    Finset.univ.filter fun B ↦
      (fun l ↦ (B l).1) ∈ HistY ∧ (fun l ↦ (B l).2.1) ∈ HistZ ∧ (fun l ↦ (B l).2.2) ∈ HistX
  let BzSet : Finset (BlockZ P n) :=
    Finset.univ.filter fun B ↦
      (fun l ↦ (B l).1) ∈ HistZ ∧ (fun l ↦ (B l).2.1) ∈ HistX ∧ (fun l ↦ (B l).2.2) ∈ HistY
  have hBx_card : BxSet.card = HistX.card * HistY.card * HistZ.card := by
    rw [mul_assoc, ← Finset.card_product, ← Finset.card_product]
    refine Finset.card_bij
      (fun B _ ↦ ((fun l ↦ (B l).1), (fun l ↦ (B l).2.1), (fun l ↦ (B l).2.2)))
      (fun B hB ↦ by
        rcases (Finset.mem_filter.mp hB).2 with ⟨h1, h2, h3⟩
        exact Finset.mem_product.mpr ⟨h1, Finset.mem_product.mpr ⟨h2, h3⟩⟩)
      (fun B₁ _ B₂ _ h ↦ funext fun l ↦ Prod.ext (congrFun (Prod.mk.inj h).1 l)
        (Prod.ext (congrFun (Prod.mk.inj (Prod.mk.inj h).2).1 l)
          (congrFun (Prod.mk.inj (Prod.mk.inj h).2).2 l)))
      (fun ⟨u, v, w⟩ h ↦ ⟨fun l ↦ (u l, v l, w l),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_product.mp h).1,
          (Finset.mem_product.mp (Finset.mem_product.mp h).2).1,
          (Finset.mem_product.mp (Finset.mem_product.mp h).2).2⟩, rfl⟩)
  let AlphaTriples : Finset (BlockX P n × BlockY P n × BlockZ P n) :=
    (SeqM ×ˢ (SeqM ×ˢ SeqM)).map blockToSeqs.symm.toEmbedding
  let NB : ℕ := BxSet.card
  let NAlpha : ℕ := AlphaTriples.card
  let R : ℕ := degX * degY * degZ
  have hNAlpha_card : NAlpha = SeqM.card ^ 3 := by
    dsimp [NAlpha, AlphaTriples]
    rw [Finset.card_map, Finset.card_product, Finset.card_product]; ring
  have hNBR : NB * R = NAlpha := by
    dsimp [NB, R]; rw [hBx_card, hNAlpha_card]
    calc (HistX.card * HistY.card * HistZ.card) * (degX * degY * degZ)
        = (HistX.card * degX) * (HistY.card * degY) * (HistZ.card * degZ) := by ring
      _ = SeqM.card ^ 3 := by rw [← hdegX_mul, ← hdegY_mul, ← hdegZ_mul]; ring
  have hAlpha_mem_blocks : ∀ t ∈ AlphaTriples, t.1 ∈ BxSet ∧ t.2.1 ∈ BySet ∧ t.2.2 ∈ BzSet := by
    intro t ht
    rcases Finset.mem_map.mp ht with ⟨⟨s₁, s₂, s₃⟩, hs, rfl⟩
    rcases Finset.mem_product.mp hs with ⟨hs₁, hs₂₃⟩
    rcases Finset.mem_product.mp hs₂₃ with ⟨hs₂, hs₃⟩
    simp only [Equiv.coe_toEmbedding]
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmapX s₁ hs₁, hmapY s₂ hs₂, hmapZ s₃ hs₃⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmapY s₁ hs₁, hmapZ s₂ hs₂, hmapX s₃ hs₃⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmapZ s₁ hs₁, hmapX s₂ hs₂, hmapY s₃ hs₃⟩⟩
  have hdeg_BX : ∀ BX ∈ BxSet, (AlphaTriples.filter fun t ↦ t.1 = BX).card = R := fun BX hBX ↦ by
    rcases (Finset.mem_filter.mp hBX).2 with ⟨h1, h2, h3⟩
    rw [card_filter_map_prod3 SeqM blockToSeqs (fun t ↦ t.1 = BX) _ _ _
      (fun s₁ s₂ s₃ ↦ fun_prod3_eq_iff (fun l ↦ (s₁ l).1) (fun l ↦ (s₂ l).2.1)
        (fun l ↦ (s₃ l).2.2) BX), hdegX _ h1, hdegY _ h2, hdegZ _ h3]; dsimp [R]; ring
  have hdeg_BY : ∀ BY ∈ BySet, (AlphaTriples.filter fun t ↦ t.2.1 = BY).card = R := fun BY hBY ↦ by
    rcases (Finset.mem_filter.mp hBY).2 with ⟨h1, h2, h3⟩
    rw [card_filter_map_prod3 SeqM blockToSeqs (fun t ↦ t.2.1 = BY) _ _ _
      (fun s₁ s₂ s₃ ↦ fun_prod3_eq_iff (fun l ↦ (s₁ l).2.1) (fun l ↦ (s₂ l).2.2)
        (fun l ↦ (s₃ l).1) BY), hdegY _ h1, hdegZ _ h2, hdegX _ h3]; dsimp [R]; ring
  have hdeg_BZ : ∀ BZ ∈ BzSet, (AlphaTriples.filter fun t ↦ t.2.2 = BZ).card = R := fun BZ hBZ ↦ by
    rcases (Finset.mem_filter.mp hBZ).2 with ⟨h1, h2, h3⟩
    rw [card_filter_map_prod3 SeqM blockToSeqs (fun t ↦ t.2.2 = BZ) _ _ _
      (fun s₁ s₂ s₃ ↦ fun_prod3_eq_iff (fun l ↦ (s₁ l).2.2) (fun l ↦ (s₂ l).1)
        (fun l ↦ (s₃ l).2.1) BZ), hdegZ _ h1, hdegX _ h2, hdegY _ h3]; dsimp [R]; ring
  have hNB_lower : (P.alphaB α') ^ (3 * n) / ((n : ℝ) + 1) ^ (P.kX + P.kY + P.kZ) ≤ (NB : ℝ) := by
    have hX := prod_entTerm_pow_div_le_multinomial (Finset.univ : Finset (Fin P.kX)) hn cX hcX_sum
    have hY := prod_entTerm_pow_div_le_multinomial (Finset.univ : Finset (Fin P.kY)) hn cY hcY_sum
    have hZ := prod_entTerm_pow_div_le_multinomial (Finset.univ : Finset (Fin P.kZ)) hn cZ hcZ_sum
    simp only [hcX_real, hcY_real, hcZ_real, Finset.card_univ, Fintype.card_fin] at hX hY hZ
    have hnnX : 0 ≤ (∏ i, entTerm (P.xMarginal α' i)) ^ n / ((n : ℝ) + 1) ^ P.kX :=
      div_nonneg (pow_nonneg (Finset.prod_nonneg fun _ _ ↦ (entTerm_pos _).le) _) (by positivity)
    have hnnY : 0 ≤ (∏ j, entTerm (P.yMarginal α' j)) ^ n / ((n : ℝ) + 1) ^ P.kY :=
      div_nonneg (pow_nonneg (Finset.prod_nonneg fun _ _ ↦ (entTerm_pos _).le) _) (by positivity)
    have hmul := mul_le_mul (mul_le_mul hX hY hnnY (Nat.cast_nonneg _))
      hZ (div_nonneg (pow_nonneg (Finset.prod_nonneg fun _ _ ↦ (entTerm_pos _).le) _)
        (by positivity)) (by positivity)
    have hlhs : ((∏ i, entTerm (P.xMarginal α' i)) ^ n / ((n : ℝ) + 1) ^ P.kX) *
        ((∏ j, entTerm (P.yMarginal α' j)) ^ n / ((n : ℝ) + 1) ^ P.kY) *
        ((∏ k, entTerm (P.zMarginal α' k)) ^ n / ((n : ℝ) + 1) ^ P.kZ) =
        (P.alphaB α') ^ (3 * n) / ((n : ℝ) + 1) ^ (P.kX + P.kY + P.kZ) := by
      rw [pow_mul, P.alphaB_pow_three α', mul_pow, mul_pow, pow_add, pow_add]; ring
    rw [hlhs] at hmul
    exact hmul.trans_eq (by
      dsimp [NB]; rw [hBx_card, hHistX_card, hHistY_card, hHistZ_card]; push_cast; rfl)
  have hNAlpha_lower : (P.alphaN α') ^ (3 * n) / ((n : ℝ) + 1) ^ (3 * P.support.card) ≤
      (NAlpha : ℝ) := by
    have hpow := pow_le_pow_left₀
      (div_nonneg (pow_nonneg (Finset.prod_nonneg fun _ _ ↦ (entTerm_pos _).le) _) (by positivity))
      (prod_entTerm_pow_div_le_multinomial P.support hn m hm_sum) 3
    have hlhs : ((∏ t ∈ P.support, entTerm ((m t : ℝ) / (n : ℝ))) ^ n /
        ((n : ℝ) + 1) ^ P.support.card) ^ 3 =
        (P.alphaN α') ^ (3 * n) / ((n : ℝ) + 1) ^ (3 * P.support.card) := by
      rw [P.alphaN_apply, div_pow, ← pow_mul, ← pow_mul, mul_comm n 3, mul_comm P.support.card 3]
    rw [hlhs] at hpow
    exact hpow.trans_eq (by rw [hNAlpha_card, hSeqM_card]; push_cast; rfl)
  have hNAlpha_pos : 1 ≤ NAlpha := Nat.succ_le_of_lt (Nat.cast_pos.mp
    (lt_of_lt_of_le (div_pos (pow_pos (P.alphaN_pos α') _) (by positivity)) hNAlpha_lower))
  have hR_pos : 1 ≤ R := by by_contra h0; rw [show R = 0 by omega, mul_zero] at hNBR; omega
  have hNB_pos : 1 ≤ NB := by by_contra h0; rw [show NB = 0 by omega, zero_mul] at hNBR; omega
  have hR_upper : R ≤ K ^ (9 * n) := by
    have hSeq_le : SeqM.card ≤ (K ^ 3) ^ n := by
      calc SeqM.card ≤ Fintype.card (Fin n → Fin P.kX × Fin P.kY × Fin P.kZ) :=
            Finset.card_le_univ _
        _ = (P.kX * P.kY * P.kZ) ^ n := by simp [Fintype.card_pi, Fintype.card_prod, mul_assoc]
        _ ≤ (K * K * K) ^ n := Nat.pow_le_pow_left
            (Nat.mul_le_mul (Nat.mul_le_mul (le_max_left _ _)
              (le_trans (le_max_left _ _) (le_max_right _ _)))
              (le_trans (le_max_right _ _) (le_max_right _ _))) n
        _ = (K ^ 3) ^ n := by ring
    calc R = 1 * R := (one_mul R).symm
      _ ≤ NB * R := Nat.mul_le_mul_right R hNB_pos
      _ = SeqM.card ^ 3 := hNBR.trans hNAlpha_card
      _ ≤ ((K ^ 3) ^ n) ^ 3 := Nat.pow_le_pow_left hSeq_le 3
      _ = K ^ (9 * n) := by ring
  let NonzeroTriples : Finset (BlockX P n × BlockY P n × BlockZ P n) :=
    (BxSet ×ˢ (BySet ×ˢ BzSet)).filter fun t ↦
      triZeroOut (triTensorPow (symTensor P.T) n)
        {x | bMapX P x = t.1} {y | bMapY P y = t.2.1} {z | bMapZ P z = t.2.2} ≠ 0
  have hNT_iff : ∀ t, t ∈ NonzeroTriples ↔ t.1 ∈ BxSet ∧ t.2.1 ∈ BySet ∧ t.2.2 ∈ BzSet ∧
      triZeroOut (triTensorPow (symTensor P.T) n)
        {x | bMapX P x = t.1} {y | bMapY P y = t.2.1} {z | bMapZ P z = t.2.2} ≠ 0 := by
    intro t; simp only [NonzeroTriples, Finset.mem_filter, Finset.mem_product, and_assoc]
  let SeqMarg : Finset (Fin n → Fin P.kX × Fin P.kY × Fin P.kZ) :=
    Finset.univ.filter fun s ↦ (∀ l, s l ∈ P.support) ∧
      (fun l ↦ (s l).1) ∈ HistX ∧ (fun l ↦ (s l).2.1) ∈ HistY ∧ (fun l ↦ (s l).2.2) ∈ HistZ
  have hNT_sub : NonzeroTriples ⊆
      (SeqMarg ×ˢ (SeqMarg ×ˢ SeqMarg)).map blockToSeqs.symm.toEmbedding := by
    intro t ht
    rcases (hNT_iff t).mp ht with ⟨htX, htY, htZ, htne⟩
    rcases (Finset.mem_filter.mp htX).2 with ⟨hx1, hx2, hx3⟩
    rcases (Finset.mem_filter.mp htY).2 with ⟨hy1, hy2, hy3⟩
    rcases (Finset.mem_filter.mp htZ).2 with ⟨hz1, hz2, hz3⟩
    have hsup := seqs_mem_support_of_block_ne_zero P htne
    exact Finset.mem_map.mpr ⟨blockToSeqs t, Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun l ↦ (hsup l).1, hx1, hy1, hz1⟩,
       Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun l ↦ (hsup l).2.1, hz2, hx2, hy2⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun l ↦ (hsup l).2.2, hy3, hz3, hx3⟩⟩⟩,
      Equiv.symm_apply_apply _ _⟩
  have hSeqMarg_bound : (SeqMarg.card : ℝ) ≤
      ((n : ℝ) + 1) ^ P.support.card * (P.maxBetaN α') ^ n := by
    let empHist (s : Fin n → Fin P.kX × Fin P.kY × Fin P.kZ) (t) : ℕ :=
      if t ∈ P.support then (Finset.univ.filter fun l ↦ s l = t).card else 0
    have hemp_mem : ∀ s ∈ SeqMarg, empHist s ∈ Finset.piAntidiag P.support n := by
      intro s hs; have hmem := (Finset.mem_filter.mp hs).2.1
      refine Finset.mem_piAntidiag.mpr ⟨?_, fun t hne ↦ by
        by_contra hnot; dsimp [empHist] at hne; rw [ite_eq_right hnot] at hne; exact hne rfl⟩
      have huniv : (Finset.univ : Finset (Fin n)) =
          P.support.biUnion fun t ↦ Finset.univ.filter fun l : Fin n ↦ s l = t := by
        ext l; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and,
          true_iff]; exact ⟨s l, hmem l, rfl⟩
      have hdisj : Set.PairwiseDisjoint (P.support : Set _)
          (fun t ↦ Finset.univ.filter fun l : Fin n ↦ s l = t) :=
        fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hcard := congrArg Finset.card huniv
      rw [Finset.card_fin, Finset.card_biUnion hdisj] at hcard
      exact (Finset.sum_congr rfl fun t ht ↦ by dsimp [empHist]; exact ite_eq_left ht).trans
        hcard.symm
    have hpart : SeqMarg ⊆ (Finset.piAntidiag P.support n).biUnion fun k ↦
        SeqMarg.filter fun s ↦ empHist s = k := fun s hs ↦
      Finset.mem_biUnion.mpr ⟨empHist s, hemp_mem s hs, Finset.mem_filter.mpr ⟨hs, rfl⟩⟩
    have hfib_le : ∀ k ∈ Finset.piAntidiag P.support n,
        ((SeqMarg.filter fun s ↦ empHist s = k).card : ℝ) ≤ (P.maxBetaN α') ^ n := by
      intro k hk
      by_cases hfib_ne : (SeqMarg.filter fun s ↦ empHist s = k).Nonempty
      · rcases hfib_ne with ⟨s₀, hs₀⟩
        rcases Finset.mem_filter.mp hs₀ with ⟨hs₀M, hs₀k⟩
        rcases (Finset.mem_filter.mp hs₀M).2 with ⟨hs₀_sup, hs₀X, hs₀Y, hs₀Z⟩
        let β : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ := fun t ↦ (k t : ℝ) / (n : ℝ)
        have hk_sum : ∑ t ∈ P.support, k t = n := (Finset.mem_piAntidiag.mp hk).1
        have hk_out : ∀ t ∉ P.support, k t = 0 := fun t ht ↦ by
          by_contra hne; exact ht ((Finset.mem_piAntidiag.mp hk).2 t hne)
        have hβ_dist : P.IsDist β := by
          refine (P.isDist_iff _).mpr
            ⟨fun t ↦ by dsimp [β]; positivity, fun t ht ↦ by simp [β, hk_out t ht], ?_⟩
          simp only [β, ← Finset.sum_div]
          rw [show ∑ t ∈ P.support, (k t : ℝ) =
            (n : ℝ) by exact_mod_cast hk_sum, div_self hn_pos.ne']
        have hk_all : ∀ t, k t = (Finset.univ.filter fun l ↦ s₀ l = t).card := fun t ↦ by
          rw [← hs₀k]; dsimp [empHist]; split_ifs with ht; · rfl
          symm; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro l _ h; exact ht (h ▸ hs₀_sup l)
        have hβ_same : β ∈ P.sameMarginals α' := by
          refine (P.mem_sameMarginals_iff _ _).mpr ⟨hβ_dist, ?_, ?_, ?_⟩
          · ext i; rw [← hcX_real i, P.xMarginal_apply]; simp only [β, ← Finset.sum_div]; congr 1
            rw [← (Finset.mem_filter.mp hs₀X).2 i]; simp_rw [hk_all]
            exact_mod_cast sum_card_filter_eq_if s₀ (fun j z ↦ (i, j, z)) (fun t ↦ t.1 = i)
              (fun t ↦ ⟨fun h ↦ ⟨t.2.1, t.2.2, Prod.ext h rfl⟩, fun ⟨_, _,
                h⟩ ↦ congrArg Prod.fst h⟩)
              (fun _ _ _ _ h ↦ Prod.mk.inj (Prod.mk.inj h).2)
          · ext j; rw [← hcY_real j, P.yMarginal_apply]; simp only [β, ← Finset.sum_div]; congr 1
            rw [← (Finset.mem_filter.mp hs₀Y).2 j]; simp_rw [hk_all]
            exact_mod_cast sum_card_filter_eq_if s₀ (fun i z ↦ (i, j, z)) (fun t ↦ t.2.1 = j)
              (fun t ↦ ⟨fun h ↦ ⟨t.1, t.2.2, Prod.ext rfl (Prod.ext h rfl)⟩,
                fun ⟨_, _, h⟩ ↦ congrArg (fun p ↦ p.2.1) h⟩)
              (fun _ _ _ _ h ↦ ⟨(Prod.mk.inj h).1, (Prod.mk.inj (Prod.mk.inj h).2).2⟩)
          · ext z; rw [← hcZ_real z, P.zMarginal_apply]; simp only [β, ← Finset.sum_div]; congr 1
            rw [← (Finset.mem_filter.mp hs₀Z).2 z]; simp_rw [hk_all]
            exact_mod_cast sum_card_filter_eq_if s₀ (fun i j ↦ (i, j, z)) (fun t ↦ t.2.2 = z)
              (fun t ↦ ⟨fun h ↦ ⟨t.1, t.2.1, Prod.ext rfl (Prod.ext rfl h)⟩,
                fun ⟨_, _, h⟩ ↦ congrArg (fun p ↦ p.2.2) h⟩)
              (fun _ _ _ _ h ↦ ⟨(Prod.mk.inj h).1, (Prod.mk.inj (Prod.mk.inj h).2).1⟩)
        have hsub_mult : SeqMarg.filter (fun s ↦ empHist s = k) ⊆
            Finset.univ.filter fun s : Fin n → Fin P.kX × Fin P.kY × Fin P.kZ ↦
              (∀ l, s l ∈ P.support) ∧
              ∀ t ∈ P.support, (Finset.univ.filter fun l ↦ s l = t).card = k t := fun s hs ↦ by
          rcases Finset.mem_filter.mp hs with ⟨hsM, hsk⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hsM).2.1,
            fun t ht ↦ ?_⟩
          have h := congrFun hsk t; dsimp [empHist] at h; rwa [ite_eq_left ht] at h
        calc ((SeqMarg.filter fun s ↦ empHist s = k).card : ℝ)
            ≤ (Nat.multinomial P.support k : ℝ) := by
              rw [← card_fun_hist_eq_multinomial P.support k hk_sum]
              exact_mod_cast Finset.card_le_card hsub_mult
          _ ≤ (P.alphaN β) ^ n :=
              (multinomial_le_prod_entTerm_pow P.support hn k hk_sum).trans_eq
                (by rw [P.alphaN_apply])
          _ ≤ (P.maxBetaN α') ^ n :=
              pow_le_pow_left₀ (P.alphaN_pos β).le (P.alphaN_le_maxBetaN hβ_same) n
      · rw [Finset.not_nonempty_iff_eq_empty.mp hfib_ne, Finset.card_empty, Nat.cast_zero]
        exact pow_nonneg (P.maxBetaN_pos hα').le n
    calc (SeqMarg.card : ℝ) ≤ ∑ k ∈ Finset.piAntidiag P.support n,
          ((SeqMarg.filter fun s ↦ empHist s = k).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hpart).trans Finset.card_biUnion_le
      _ ≤ ∑ _k ∈ Finset.piAntidiag P.support n, (P.maxBetaN α') ^ n := Finset.sum_le_sum hfib_le
      _ = ((Finset.piAntidiag P.support n).card : ℝ) * (P.maxBetaN α') ^ n := by simp
      _ ≤ ((n : ℝ) + 1) ^ P.support.card * (P.maxBetaN α') ^ n :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_piAntidiag_le P.support n)
            (pow_nonneg (P.maxBetaN_pos hα').le n)
  have hNT'_upper : ((max 1 NonzeroTriples.card : ℕ) : ℝ) ≤
      ((n : ℝ) + 1) ^ (3 * P.support.card) * (P.maxBetaN α') ^ (3 * n) := by
    have h1_le : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ (3 * P.support.card) * (P.maxBetaN α') ^ (3 * n) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith))
        (one_le_pow₀ (P.one_le_maxBetaN hα'))
    have hNT_le : (NonzeroTriples.card : ℝ) ≤
        ((n : ℝ) + 1) ^ (3 * P.support.card) * (P.maxBetaN α') ^ (3 * n) := by
      have hnat : NonzeroTriples.card ≤ SeqMarg.card ^ 3 :=
        (Finset.card_le_card hNT_sub).trans_eq (by
          rw [Finset.card_map, Finset.card_product, Finset.card_product]; ring)
      calc (NonzeroTriples.card : ℝ) ≤ (SeqMarg.card : ℝ) ^ 3 := by exact_mod_cast hnat
        _ ≤ (((n : ℝ) + 1) ^ P.support.card * (P.maxBetaN α') ^ n) ^ 3 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hSeqMarg_bound 3
        _ = ((n : ℝ) + 1) ^ (3 * P.support.card) * (P.maxBetaN α') ^ (3 * n) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm P.support.card 3, mul_comm n 3]
    rw [Nat.cast_max, Nat.cast_one]; exact max_le h1_le hNT_le
  have hAlpha_sup : ∀ t ∈ AlphaTriples, ∀ l : Fin n,
      (blockToSeqs t).1 l ∈ P.support ∧ (blockToSeqs t).2.1 l ∈ P.support ∧
      (blockToSeqs t).2.2 l ∈ P.support := by
    intro t ht l; rcases Finset.mem_map.mp ht with ⟨⟨s₁, s₂, s₃⟩, hS, rfl⟩
    simp only [Equiv.coe_toEmbedding, Equiv.apply_symm_apply]
    rcases Finset.mem_product.mp hS with ⟨hs₁, hs₂₃⟩
    rcases Finset.mem_product.mp hs₂₃ with ⟨hs₂, hs₃⟩
    exact ⟨(Finset.mem_filter.mp hs₁).2.1 l, (Finset.mem_filter.mp hs₂).2.1 l,
      (Finset.mem_filter.mp hs₃).2.1 l⟩
  have hsum_Bx : ∀ B₁ ∈ BxSet, ∀ B₂ ∈ BxSet, blockIdxSum B₁ = blockIdxSum B₂ := by
    intro B₁ hB₁ B₂ hB₂; dsimp [blockIdxSum]
    rcases (Finset.mem_filter.mp hB₁).2 with ⟨h1X, h1Y, h1Z⟩
    rcases (Finset.mem_filter.mp hB₂).2 with ⟨h2X, h2Y, h2Z⟩
    rw [sum_eq_of_same_hist_fin fun i ↦
        ((Finset.mem_filter.mp h1X).2 i).trans ((Finset.mem_filter.mp h2X).2 i).symm,
      sum_eq_of_same_hist_fin fun j ↦
        ((Finset.mem_filter.mp h1Y).2 j).trans ((Finset.mem_filter.mp h2Y).2 j).symm,
      sum_eq_of_same_hist_fin fun k ↦
        ((Finset.mem_filter.mp h1Z).2 k).trans ((Finset.mem_filter.mp h2Z).2 k).symm]
  have hsum_By : ∀ B₁ ∈ BySet, ∀ B₂ ∈ BySet, blockIdxSum B₁ = blockIdxSum B₂ := by
    intro B₁ hB₁ B₂ hB₂; dsimp [blockIdxSum]
    rcases (Finset.mem_filter.mp hB₁).2 with ⟨h1Y, h1Z, h1X⟩
    rcases (Finset.mem_filter.mp hB₂).2 with ⟨h2Y, h2Z, h2X⟩
    rw [sum_eq_of_same_hist_fin fun j ↦
        ((Finset.mem_filter.mp h1Y).2 j).trans ((Finset.mem_filter.mp h2Y).2 j).symm,
      sum_eq_of_same_hist_fin fun k ↦
        ((Finset.mem_filter.mp h1Z).2 k).trans ((Finset.mem_filter.mp h2Z).2 k).symm,
      sum_eq_of_same_hist_fin fun i ↦
        ((Finset.mem_filter.mp h1X).2 i).trans ((Finset.mem_filter.mp h2X).2 i).symm]
  have hV_nn : ∀ t ∈ P.support, 0 ≤ V t.1 t.2.1 t.2.2 := fun _ _ ↦ tauValue_nonneg F _ τ
  have hseq_val : ∀ s ∈ SeqM, (P.alphaV V α') ^ n ≤ tauValue F (seqSubtensorKron P s) τ := by
    intro s hs
    rcases (Finset.mem_filter.mp hs).2 with ⟨hmem, hhist⟩
    have hprod_eq : ∏ l : Fin n, V (s l).1 (s l).2.1 (s l).2.2 = (P.alphaV V α') ^ n := by
      rw [prod_seq_eq_prod_pow_of_hist P.support m (fun t ↦ V t.1 t.2.1 t.2.2) s hmem hhist,
        P.alphaV_apply, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun t ht ↦ ?_
      have hv_pos : 0 < V t.1 t.2.1 t.2.2 :=
        lt_of_lt_of_le zero_lt_one (one_le_tauValue_of_ne_zero F ((P.mem_support_iff t).mp ht) τ)
      rw [← Real.rpow_natCast (V t.1 t.2.1 t.2.2) (m t),
        ← Real.rpow_natCast (V t.1 t.2.1 t.2.2 ^ α' t) n, ← Real.rpow_mul hv_pos.le]
      congr 1; dsimp [α']; field_simp [hn_pos.ne']
    rw [← hprod_eq]; exact prod_tauValue_le_seqSubtensorKron P τ s
  have hdiag_val : ∀ t ∈ AlphaTriples, (P.alphaV V α') ^ (3 * n) ≤
      tauValue F (triRestrictSub (triTensorPow (symTensor P.T) n)
        {x | bMapX P x = t.1} {y | bMapY P y = t.2.1} {z | bMapZ P z = t.2.2}) τ := by
    intro t htA
    rcases Finset.mem_map.mp htA with ⟨⟨s₁, s₂, s₃⟩, hS, rfl⟩
    rcases Finset.mem_product.mp hS with ⟨hs₁, hs₂₃⟩
    rcases Finset.mem_product.mp hs₂₃ with ⟨hs₂, hs₃⟩
    simp only [Equiv.coe_toEmbedding]
    have hiso := triIso_block_subtensor P (blockToSeqs.symm (s₁, s₂, s₃)).1
      (blockToSeqs.symm (s₁, s₂, s₃)).2.1 (blockToSeqs.symm (s₁, s₂, s₃)).2.2
    rw [TriIso.tauValue_eq hiso τ,
      show blockToSeqs (blockToSeqs.symm (s₁, s₂, s₃)) = (s₁, s₂, s₃) from
        Equiv.apply_symm_apply _ _]
    have hnn := pow_nonneg (P.alphaV_nonneg hV_nn α') n
    have hv₂ : (P.alphaV V α') ^ n ≤ tauValue F (triRotate (seqSubtensorKron P s₂)) τ := by
      rw [tauValue_triRotate]; exact hseq_val s₂ hs₂
    have hv₃ : (P.alphaV V α') ^ n ≤
        tauValue F (triRotate (triRotate (seqSubtensorKron P s₃))) τ := by
      rw [tauValue_triRotate, tauValue_triRotate]; exact hseq_val s₃ hs₃
    have h23 := (mul_le_mul hv₂ hv₃ hnn (tauValue_nonneg F _ τ)).trans (tauValue_triKron_ge F _ _ τ)
    have h123 := (mul_le_mul (hseq_val s₁ hs₁) h23 (mul_nonneg hnn hnn)
      (tauValue_nonneg F _ τ)).trans (tauValue_triKron_ge F _ _ τ)
    rwa [show (P.alphaV V α') ^ n * ((P.alphaV V α') ^ n * (P.alphaV V α') ^ n) =
      (P.alphaV V α') ^ (3 * n) by rw [← pow_add, ← pow_add]; ring_nf] at h123
  have hV_pos : 0 < P.alphaV V α' := by
    rw [P.alphaV_apply]; exact Finset.prod_pos fun t ht ↦ Real.rpow_pos_of_pos
      (lt_of_lt_of_le zero_lt_one (one_le_tauValue_of_ne_zero F ((P.mem_support_iff t).mp ht) τ)) _
  have hAlpha_sub_NT : AlphaTriples ⊆ NonzeroTriples := fun t ht ↦ by
    have hB := hAlpha_mem_blocks t ht
    refine (hNT_iff t).mpr ⟨hB.1, hB.2.1, hB.2.2, fun hzero ↦ ?_⟩
    have hres_zero : triRestrictSub (triTensorPow (symTensor P.T) n)
        {x | bMapX P x = t.1} {y | bMapY P y = t.2.1} {z | bMapZ P z = t.2.2} = 0 := by
      ext ⟨x, y, z⟩; rw [triRestrictSub_apply]
      simpa [triZeroOut_apply_of_mem _ x.2 y.2 z.2] using congrFun hzero (x.1, y.1, z.1)
    have hge := hdiag_val t ht; rw [hres_zero, tauValue_zero F τ] at hge
    linarith [pow_pos hV_pos (3 * n)]
  exact ⟨BxSet, BySet, BzSet, AlphaTriples, NonzeroTriples, R,
    ⟨hNB_pos, hNAlpha_pos, hR_pos, hR_upper⟩, hNBR, hAlpha_sub_NT, hNT_iff,
    hdeg_BX, hdeg_BY, hdeg_BZ, hsum_Bx, hsum_By, hdiag_val,
    hNB_lower, hNAlpha_lower, hNT'_upper⟩

private lemma exists_omega_ratio_ge {W : Type*} [Fintype W] [Nonempty W]
    {n M R NAlpha NT' Acard : ℕ} (hn : 1 ≤ n) (hNA : 1 ≤ NAlpha) (hNT : 1 ≤ NT')
    (hA : 1 ≤ Acard) (hMR : 100 * R < M) (hW_card : Fintype.card W = M ^ (3 * n + 1))
    (c₁ p₂ c₃ : W → ℕ) (hc₁_le_c₃ : ∀ ω, c₁ ω ≤ c₃ ω)
    (hsum_c₁ : ∑ ω : W, c₁ ω = NAlpha * (Acard * M ^ (3 * n - 1)))
    (hsum_p₂ : ∑ ω : W, p₂ ω ≤ (3 * NAlpha * R) * (Acard * M ^ (3 * n - 2)))
    (hsum_c₃ : ∑ ω : W, c₃ ω ≤ NT' * (Acard * M ^ (3 * n - 1))) :
    ∃ ω₀ : W, 0 < max 0 ((c₁ ω₀ : ℝ) - (p₂ ω₀ : ℝ)) ∧
      (((1 / 2 : ℝ) * (NAlpha : ℝ) * (Acard : ℝ) / (M : ℝ) ^ 2) ^ ((3 : ℝ) / 2)) /
        (((NT' : ℝ) * (Acard : ℝ) / (M : ℝ) ^ 2) ^ ((1 : ℝ) / 2)) ≤
      (max 0 ((c₁ ω₀ : ℝ) - (p₂ ω₀ : ℝ))) ^ ((3 : ℝ) / 2) / (c₃ ω₀ : ℝ) ^ ((1 : ℝ) / 2) := by
  have hM_pos : 1 ≤ M := by omega
  have hM_pos_R : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  let a_fn (ω : W) : ℝ := max 0 ((c₁ ω : ℝ) - (p₂ ω : ℝ))
  let b_fn (ω : W) : ℝ := (c₃ ω : ℝ)
  let A_avg : ℝ := (1 / 2 : ℝ) * (NAlpha : ℝ) * (Acard : ℝ) / (M : ℝ) ^ 2
  let B_avg : ℝ := (NT' : ℝ) * (Acard : ℝ) / (M : ℝ) ^ 2
  have hA_avg_pos : 0 < A_avg := by dsimp [A_avg]; positivity
  have hB_avg_pos : 0 < B_avg := by dsimp [B_avg]; positivity
  have hpow_M1 : (M : ℝ) ^ (3 * n - 2) * (M : ℝ) = (M : ℝ) ^ (3 * n - 1) := by
    rw [← pow_succ]; congr 1; omega
  have hpow_M2 : (M : ℝ) ^ (3 * n + 1) / (M : ℝ) ^ 2 = (M : ℝ) ^ (3 * n - 1) := by
    rw [div_eq_iff (pow_pos hM_pos_R 2).ne', ← pow_add]; congr 1; omega
  have hsum_a_ge : (Fintype.card W : ℝ) * A_avg ≤ ∑ ω : W, a_fn ω := by
    have hge1 : ∑ ω : W, ((c₁ ω : ℝ) - (p₂ ω : ℝ)) ≤ ∑ ω : W, a_fn ω :=
      Finset.sum_le_sum fun ω _ ↦ le_max_right 0 _
    rw [Finset.sum_sub_distrib] at hge1
    have hc₁R : ∑ ω : W, (c₁ ω : ℝ) =
        (NAlpha : ℝ) * ((Acard : ℝ) * (M : ℝ) ^ (3 * n - 1)) := by exact_mod_cast hsum_c₁
    have hp₂R : ∑ ω : W, (p₂ ω : ℝ) ≤
        (3 * (NAlpha : ℝ) * (R : ℝ)) * ((Acard : ℝ) * (M : ℝ) ^ (3 * n - 2)) := by
      exact_mod_cast hsum_p₂
    have hRM : 3 * (R : ℝ) ≤ (1 / 2 : ℝ) * (M : ℝ) := by
      have : (100 * R : ℝ) < (M : ℝ) := by exact_mod_cast hMR
      linarith
    have hp₂_half : ∑ ω : W, (p₂ ω : ℝ) ≤
        (1 / 2 : ℝ) * ((NAlpha : ℝ) * ((Acard : ℝ) * (M : ℝ) ^ (3 * n - 1))) := by
      calc ∑ ω : W, (p₂ ω : ℝ)
          ≤ (3 * (R : ℝ)) * ((NAlpha : ℝ) * (Acard : ℝ) * (M : ℝ) ^ (3 * n - 2)) :=
            hp₂R.trans_eq (by ring)
        _ ≤ ((1 / 2 : ℝ) * (M : ℝ)) *
              ((NAlpha : ℝ) * (Acard : ℝ) * (M : ℝ) ^ (3 * n - 2)) :=
            mul_le_mul_of_nonneg_right hRM (by positivity)
        _ = (1 / 2 : ℝ) * ((NAlpha : ℝ) * ((Acard : ℝ) *
              ((M : ℝ) ^ (3 * n - 2) * (M : ℝ)))) := by ring
        _ = (1 / 2 : ℝ) * ((NAlpha : ℝ) * ((Acard : ℝ) * (M : ℝ) ^ (3 * n - 1))) := by
            rw [hpow_M1]
    have hW_A : (Fintype.card W : ℝ) * A_avg =
        (1 / 2 : ℝ) * ((NAlpha : ℝ) * ((Acard : ℝ) * (M : ℝ) ^ (3 * n - 1))) := by
      rw [hW_card]; dsimp [A_avg]; push_cast
      calc (M : ℝ) ^ (3 * n + 1) * ((1 / 2 : ℝ) * (NAlpha : ℝ) * (Acard : ℝ) / (M : ℝ) ^ 2)
          = (1 / 2 : ℝ) * ((NAlpha : ℝ) * ((Acard : ℝ) *
              ((M : ℝ) ^ (3 * n + 1) / (M : ℝ) ^ 2))) := by ring
        _ = (1 / 2 : ℝ) * ((NAlpha : ℝ) * ((Acard : ℝ) * (M : ℝ) ^ (3 * n - 1))) := by
            rw [hpow_M2]
    linarith
  have hsum_b_le : ∑ ω : W, b_fn ω ≤ (Fintype.card W : ℝ) * B_avg := by
    have hc₃R : ∑ ω : W, (c₃ ω : ℝ) ≤
        (NT' : ℝ) * ((Acard : ℝ) * (M : ℝ) ^ (3 * n - 1)) := by exact_mod_cast hsum_c₃
    have hW_B : (Fintype.card W : ℝ) * B_avg =
        (NT' : ℝ) * ((Acard : ℝ) * (M : ℝ) ^ (3 * n - 1)) := by
      rw [hW_card]; dsimp [B_avg]; push_cast
      calc (M : ℝ) ^ (3 * n + 1) * ((NT' : ℝ) * (Acard : ℝ) / (M : ℝ) ^ 2)
          = (NT' : ℝ) * ((Acard : ℝ) * ((M : ℝ) ^ (3 * n + 1) / (M : ℝ) ^ 2)) := by ring
        _ = (NT' : ℝ) * ((Acard : ℝ) * (M : ℝ) ^ (3 * n - 1)) := by rw [hpow_M2]
    dsimp [b_fn]; linarith
  have hab_zero : ∀ ω : W, b_fn ω = 0 → a_fn ω = 0 := fun ω hb0 ↦ by
    dsimp [b_fn] at hb0
    have hc₃0 : c₃ ω = 0 := by exact_mod_cast hb0
    have hc₁0 : c₁ ω = 0 := Nat.eq_zero_of_le_zero ((hc₁_le_c₃ ω).trans hc₃0.le)
    simp [a_fn, hc₁0]
  obtain ⟨ω₀, ha_pos, _, hratio_ge⟩ := exists_ratio_rpow_ge_of_sum_le hA_avg_pos hB_avg_pos
    (fun _ ↦ le_max_left 0 _) (fun _ ↦ Nat.cast_nonneg _) hab_zero hsum_a_ge hsum_b_le
  exact ⟨ω₀, ha_pos, hratio_ge⟩

/-- Step 3 + Appendix B + pair pruning: Salem–Spencer hashing modulo a Bertrand prime `M` produces
a pairwise block-disjoint subset `S_clean ⊆ AlphaTriples` achieving the probabilistic ratio bound
against the surviving nonzero triples `surv_NZ`. -/
private theorem salem_spencer_clean_subset_exists {F : Type*} [Field F] (P : PPartitionedTensor F)
    {C_SS : ℝ}
    (hSS : ∀ M : ℕ, 1 ≤ M → ∃ A : Finset (ZMod M), IsSalemSpencer A ∧
      (M : ℝ) * Real.exp (-C_SS * Real.sqrt (Real.log (M : ℝ))) ≤ (A.card : ℝ))
    {n R : ℕ} (hn : 1 ≤ n) (hR_pos : 1 ≤ R)
    (BxSet : Finset (BlockX P n)) (BySet : Finset (BlockY P n)) (BzSet : Finset (BlockZ P n))
    (AlphaTriples NonzeroTriples : Finset (BlockX P n × BlockY P n × BlockZ P n))
    (hNAlpha_pos : 1 ≤ AlphaTriples.card)
    (hAlpha_sub_NT : AlphaTriples ⊆ NonzeroTriples)
    (hNT_iff : ∀ t, t ∈ NonzeroTriples ↔ t.1 ∈ BxSet ∧ t.2.1 ∈ BySet ∧ t.2.2 ∈ BzSet ∧
      triZeroOut (triTensorPow (symTensor P.T) n)
        {x | bMapX P x = t.1} {y | bMapY P y = t.2.1} {z | bMapZ P z = t.2.2} ≠ 0)
    (hdeg_BX : ∀ BX ∈ BxSet, (AlphaTriples.filter fun t ↦ t.1 = BX).card = R)
    (hdeg_BY : ∀ BY ∈ BySet, (AlphaTriples.filter fun t ↦ t.2.1 = BY).card = R)
    (hdeg_BZ : ∀ BZ ∈ BzSet, (AlphaTriples.filter fun t ↦ t.2.2 = BZ).card = R)
    (hsum_Bx : ∀ B₁ ∈ BxSet, ∀ B₂ ∈ BxSet, blockIdxSum B₁ = blockIdxSum B₂)
    (hsum_By : ∀ B₁ ∈ BySet, ∀ B₂ ∈ BySet, blockIdxSum B₁ = blockIdxSum B₂) :
    let K : ℕ := max P.kX (max P.kY P.kZ)
    let K₀ : ℕ := 2 * K ^ 2 + 3
    ∃ (M A_card : ℕ) (S_clean surv_NZ : Finset (BlockX P n × BlockY P n × BlockZ P n)),
      1 ≤ M ∧ M ≤ 200 * K₀ * R ∧ 1 ≤ A_card ∧
      (M : ℝ) * Real.exp (-C_SS * Real.sqrt (Real.log (M : ℝ))) ≤ (A_card : ℝ) ∧
      S_clean ⊆ AlphaTriples ∧ 0 < S_clean.card ∧ surv_NZ ⊆ NonzeroTriples ∧
      (∀ t₁ ∈ S_clean, ∀ t₂ ∈ S_clean, t₁ ≠ t₂ →
        t₁.1 ≠ t₂.1 ∧ t₁.2.1 ≠ t₂.2.1 ∧ t₁.2.2 ≠ t₂.2.2) ∧
      (∀ t₁ ∈ S_clean, ∀ t₂ ∈ S_clean, ∀ t₃ ∈ S_clean,
        (t₁.1, t₂.2.1, t₃.2.2) ∈ NonzeroTriples → (t₁.1, t₂.2.1, t₃.2.2) ∈ surv_NZ) ∧
      (((1 / 2 : ℝ) * (AlphaTriples.card : ℝ) * (A_card : ℝ) / (M : ℝ) ^ 2) ^ ((3 : ℝ) / 2)) /
        (((max 1 NonzeroTriples.card : ℕ) : ℝ) * (A_card : ℝ) / (M : ℝ) ^ 2) ^ ((1 : ℝ) / 2) ≤
        (S_clean.card : ℝ) ^ ((3 : ℝ) / 2) / (surv_NZ.card : ℝ) ^ ((1 : ℝ) / 2) := by
  classical
  let _ := P.fintypeX; let _ := P.fintypeY; let _ := P.fintypeZ
  intro K K₀
  have hK_pos : 1 ≤ K := le_trans P.hkX (le_max_left _ _)
  have hK₀_pos : 5 ≤ K₀ := by have := Nat.one_le_pow 2 K hK_pos; dsimp [K₀]; omega
  let M_base : ℕ := max (100 * R) K₀
  obtain ⟨M, hM_prime, hM_gt, hM_le⟩ := Nat.exists_prime_lt_and_le_two_mul M_base (by
    have : 5 ≤ M_base := le_trans hK₀_pos (le_max_right _ _); omega)
  have : Fact M.Prime := ⟨hM_prime⟩
  have hM_gt_R : 100 * R < M := lt_of_le_of_lt (le_max_left _ _) hM_gt
  have hM_gt_K₀ : K₀ < M := lt_of_le_of_lt (le_max_right _ _) hM_gt
  have hM_gt_2K2 : 2 * K ^ 2 < M := by dsimp [K₀] at hM_gt_K₀; omega
  have hM_pos : 1 ≤ M := by omega
  have hM_pos_R : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hM_le_prod : M ≤ 200 * K₀ * R := by
    have hbase_le : M_base ≤ 100 * K₀ * R := max_le (Nat.mul_le_mul_right R (by omega))
      ((by omega : K₀ ≤ 100 * K₀).trans (Nat.le_mul_of_pos_right _ hR_pos))
    calc M ≤ 2 * M_base := hM_le
      _ ≤ 2 * (100 * K₀ * R) := Nat.mul_le_mul_left 2 hbase_le
      _ = 200 * K₀ * R := by ring
  have h2_ne_zero : (2 : ZMod M) ≠ 0 := fun h2 ↦ by
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 2 M).mp (by simpa using h2)); omega
  obtain ⟨A, hA_SS, hA_card⟩ := hSS M hM_pos
  have hA_pos : 1 ≤ A.card := Nat.succ_le_of_lt (Nat.cast_pos.mp
    (lt_of_lt_of_le (mul_pos hM_pos_R (Real.exp_pos _)) hA_card))
  let V_vec := Fin n × Fin 3
  have hV_card : Fintype.card V_vec = 3 * n := by simp [V_vec, mul_comm]
  have : Nonempty V_vec := ⟨(⟨0, hn⟩, 0)⟩
  let uX_nat (BX : BlockX P n) (p : V_vec) : ℕ := blockVecNat BX p
  let uY_nat (BY : BlockY P n) (p : V_vec) : ℕ := blockVecNat BY p
  let uZ_vec (BZ : BlockZ P n) (p : V_vec) : ZMod M :=
    (P.P : ZMod M) - (blockVecNat BZ p : ZMod M)
  have huX_bounds : ∀ BX p, 1 ≤ uX_nat BX p ∧ uX_nat BX p ≤ K := by
    intro BX ⟨l, r⟩; match r with
    | ⟨0, _⟩ => exact ⟨by dsimp [uX_nat, blockVecNat]; omega,
        (Nat.succ_le_of_lt (BX l).1.2).trans (le_max_left _ _)⟩
    | ⟨1, _⟩ => exact ⟨by dsimp [uX_nat, blockVecNat]; omega,
        (Nat.succ_le_of_lt (BX l).2.1.2).trans (le_trans (le_max_left _ _) (le_max_right _ _))⟩
    | ⟨2, _⟩ => exact ⟨by dsimp [uX_nat, blockVecNat]; omega,
        (Nat.succ_le_of_lt (BX l).2.2.2).trans (le_trans (le_max_right _ _) (le_max_right _ _))⟩
  have huY_bounds : ∀ BY p, 1 ≤ uY_nat BY p ∧ uY_nat BY p ≤ K := by
    intro BY ⟨l, r⟩; match r with
    | ⟨0, _⟩ => exact ⟨by dsimp [uY_nat, blockVecNat]; omega,
        (Nat.succ_le_of_lt (BY l).1.2).trans (le_trans (le_max_left _ _) (le_max_right _ _))⟩
    | ⟨1, _⟩ => exact ⟨by dsimp [uY_nat, blockVecNat]; omega,
        (Nat.succ_le_of_lt (BY l).2.1.2).trans (le_trans (le_max_right _ _) (le_max_right _ _))⟩
    | ⟨2, _⟩ => exact ⟨by dsimp [uY_nat, blockVecNat]; omega,
        (Nat.succ_le_of_lt (BY l).2.2.2).trans (le_max_left _ _)⟩
  let W := (V_vec → ZMod M) × ZMod M
  have hW_card : Fintype.card W = M ^ (3 * n + 1) := by
    simp [W, Fintype.card_prod, ZMod.card M, hV_card, pow_succ]
  let hX (ω : W) (BX : BlockX P n) : ZMod M := dotZMod ω.1 (fun p ↦ (uX_nat BX p : ZMod M))
  let hY (ω : W) (BY : BlockY P n) : ZMod M := ω.2 + dotZMod ω.1 (fun p ↦ (uY_nat BY p : ZMod M))
  let hZ (ω : W) (BZ : BlockZ P n) : ZMod M := (2 : ZMod M)⁻¹ * (ω.2 + dotZMod ω.1 (uZ_vec BZ))
  have hhash_ap : ∀ (t : BlockX P n × BlockY P n × BlockZ P n),
      (∀ l : Fin n, (blockToSeqs t).1 l ∈ P.support ∧ (blockToSeqs t).2.1 l ∈ P.support ∧
        (blockToSeqs t).2.2 l ∈ P.support) →
      ∀ ω : W, hX ω t.1 + hY ω t.2.1 = 2 * hZ ω t.2.2 := by
    intro ⟨BX, BY, BZ⟩ hsup ω
    have h2inv : (2 : ZMod M) * ((2 : ZMod M)⁻¹ * (ω.2 + dotZMod ω.1 (uZ_vec BZ))) =
        ω.2 + dotZMod ω.1 (uZ_vec BZ) := by
      rw [← mul_assoc, mul_inv_cancel₀ h2_ne_zero, one_mul]
    dsimp [hX, hY, hZ]; rw [h2inv]
    suffices hdot : dotZMod ω.1 (fun p ↦ (uX_nat BX p : ZMod M)) +
        dotZMod ω.1 (fun p ↦ (uY_nat BY p : ZMod M)) = dotZMod ω.1 (uZ_vec BZ) by
      linear_combination hdot
    rw [dotZMod_apply, dotZMod_apply, dotZMod_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ⟨l, r⟩ _ ↦ ?_
    rw [← mul_add]; congr 1
    match r with
    | ⟨0, _⟩ =>
      have hs := P.sum_indices_eq_P (hsup l).1; rw [blockToSeqs_fst_apply] at hs
      dsimp [uX_nat, uY_nat, uZ_vec, blockVecNat]; rw [← hs]; push_cast; ring
    | ⟨1, _⟩ =>
      have hs := P.sum_indices_eq_P (hsup l).2.1; rw [blockToSeqs_snd_fst_apply] at hs
      dsimp [uX_nat, uY_nat, uZ_vec, blockVecNat]; rw [← hs]; push_cast; ring
    | ⟨2, _⟩ =>
      have hs := P.sum_indices_eq_P (hsup l).2.2; rw [blockToSeqs_snd_snd_apply] at hs
      dsimp [uX_nat, uY_nat, uZ_vec, blockVecNat]; rw [← hs]; push_cast; ring
  let survives (ω : W) (t : BlockX P n × BlockY P n × BlockZ P n) : Prop :=
    hX ω t.1 ∈ A ∧ hY ω t.2.1 ∈ A ∧ hZ ω t.2.2 ∈ A
  have hsurv_iff : ∀ (t : BlockX P n × BlockY P n × BlockZ P n),
      (∀ l : Fin n, (blockToSeqs t).1 l ∈ P.support ∧ (blockToSeqs t).2.1 l ∈ P.support ∧
        (blockToSeqs t).2.2 l ∈ P.support) →
      ∀ ω : W, survives ω t ↔ ∃ a ∈ A, hX ω t.1 = a ∧ hY ω t.2.1 = a := by
    intro t hsup ω; constructor
    · rintro ⟨hx, hy, hz⟩
      obtain ⟨hxy, _⟩ := (isSalemSpencer_iff A).mp hA_SS _ hx _ hy _ hz (hhash_ap t hsup ω)
      exact ⟨hX ω t.1, hx, rfl, hxy.symm⟩
    · rintro ⟨a, ha, hx, hy⟩
      have hap := hhash_ap t hsup ω
      rw [hx, hy, show a + a = 2 * a by ring] at hap
      exact ⟨hx ▸ ha, hy ▸ ha, ((mul_right_inj' h2_ne_zero).mp hap.symm) ▸ ha⟩
  have huX_p0_ne : ∀ BX : BlockX P n, (uX_nat BX (⟨0, hn⟩, 0) : ZMod M) ≠ 0 := fun BX hz ↦ by
    obtain ⟨hlo, hhi⟩ := huX_bounds BX (⟨0, hn⟩, 0)
    have hK_le : K ≤ 2 * K ^ 2 := by
      calc K = 1 * (K * 1) := by ring
        _ ≤ 2 * (K * K) := Nat.mul_le_mul (by decide) (Nat.mul_le_mul_left K hK_pos)
        _ = 2 * K ^ 2 := by ring
    have hltM : uX_nat BX (⟨0, hn⟩, 0) < M := lt_of_le_of_lt (hhi.trans hK_le) hM_gt_2K2
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ M).mp hz); omega
  have hcard_surv_single : ∀ (t : BlockX P n × BlockY P n × BlockZ P n),
      (∀ l : Fin n, (blockToSeqs t).1 l ∈ P.support ∧ (blockToSeqs t).2.1 l ∈ P.support ∧
        (blockToSeqs t).2.2 l ∈ P.support) →
      (Finset.univ.filter fun ω : W ↦ survives ω t).card = A.card * M ^ (3 * n - 1) := by
    intro t hsup
    have hbi : (Finset.univ.filter fun ω : W ↦ survives ω t) =
        A.biUnion fun a ↦ Finset.univ.filter fun ω : W ↦ hX ω t.1 = a ∧ hY ω t.2.1 = a := by
      ext ω; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and,
        hsurv_iff t hsup ω]
    have hdisj : Set.PairwiseDisjoint (A : Set (ZMod M))
        (fun a ↦ Finset.univ.filter fun ω : W ↦ hX ω t.1 = a ∧ hY ω t.2.1 = a) :=
      fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
        hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
    rw [hbi, Finset.card_biUnion hdisj]
    have heach : ∀ a ∈ A,
        (Finset.univ.filter fun ω : W ↦ hX ω t.1 = a ∧ hY ω t.2.1 = a).card =
        M ^ (3 * n - 1) := fun a _ ↦ by
      have hp0 : (fun p : V_vec ↦ (uX_nat t.1 p : ZMod M)) (⟨0, hn⟩, 0) ≠ 0 := huX_p0_ne t.1
      simpa only [hX, hY, hV_card] using
        card_one_eq_zmod (v := fun p ↦ (uY_nat t.2.1 p : ZMod M)) hp0 a
    rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul]
  let SharePairs := (AlphaTriples ×ˢ AlphaTriples).filter fun q ↦
    q.1 ≠ q.2 ∧ (q.1.1 = q.2.1 ∨ q.1.2.1 = q.2.2.1 ∨ q.1.2.2 = q.2.2.2)
  have hAlpha_mem_blocks : ∀ t ∈ AlphaTriples, t.1 ∈ BxSet ∧ t.2.1 ∈ BySet ∧ t.2.2 ∈ BzSet :=
    fun t ht ↦ by
      rcases (hNT_iff t).mp (hAlpha_sub_NT ht) with ⟨h1, h2, h3, _⟩
      exact ⟨h1, h2, h3⟩
  have hAlpha_sup : ∀ t ∈ AlphaTriples, ∀ l : Fin n,
      (blockToSeqs t).1 l ∈ P.support ∧ (blockToSeqs t).2.1 l ∈ P.support ∧
      (blockToSeqs t).2.2 l ∈ P.support := fun t ht ↦
    seqs_mem_support_of_block_ne_zero P ((hNT_iff t).mp (hAlpha_sub_NT ht)).2.2.2
  have hsum_uX_eq : ∀ B₁ ∈ BxSet, ∀ B₂ ∈ BxSet,
      ∑ p : V_vec, uX_nat B₁ p = ∑ p : V_vec, uX_nat B₂ p := fun B₁ hB₁ B₂ hB₂ ↦ by
    dsimp [uX_nat, V_vec]; rw [sum_blockVecNat, sum_blockVecNat, hsum_Bx B₁ hB₁ B₂ hB₂]
  have hsum_uY_eq : ∀ B₁ ∈ BySet, ∀ B₂ ∈ BySet,
      ∑ p : V_vec, uY_nat B₁ p = ∑ p : V_vec, uY_nat B₂ p := fun B₁ hB₁ B₂ hB₂ ↦ by
    dsimp [uY_nat, V_vec]; rw [sum_blockVecNat, sum_blockVecNat, hsum_By B₁ hB₁ B₂ hB₂]
  have hcard_surv_pair : ∀ q ∈ SharePairs,
      (Finset.univ.filter fun ω : W ↦ survives ω q.1 ∧ survives ω q.2).card ≤
      A.card * M ^ (3 * n - 2) := by
    rintro ⟨t₁, t₂⟩ hq
    rcases Finset.mem_filter.mp hq with ⟨hqprod, hne, hover⟩
    rcases Finset.mem_product.mp hqprod with ⟨ht₁, ht₂⟩
    have hB₁ := hAlpha_mem_blocks t₁ ht₁; have hB₂ := hAlpha_mem_blocks t₂ ht₂
    have hs₁ := hAlpha_sup t₁ ht₁; have hs₂ := hAlpha_sup t₂ ht₂
    rcases hover with hX_eq | hYZ
    · have hY_ne : t₁.2.1 ≠ t₂.2.1 := fun hy ↦
        hne (free_property_of_seqs_mem_support P hs₁ hs₂ (Or.inl ⟨hX_eq, hy⟩))
      obtain ⟨p₁, p₂, hp, hdet⟩ := exists_det_ne_zero_zmod hM_gt_2K2
        (fun p ↦ (huX_bounds t₁.1 p).1) (fun p ↦ (huX_bounds t₁.1 p).2)
        (fun p ↦ (huY_bounds t₁.2.1 p).1) (fun p ↦ (huY_bounds t₁.2.1 p).2)
        (fun p ↦ (huY_bounds t₂.2.1 p).1) (fun p ↦ (huY_bounds t₂.2.1 p).2)
        (fun hu ↦ hY_ne (blockVecNat_inj hu)) (hsum_uY_eq _ hB₁.2.1 _ hB₂.2.1)
      let dvec : V_vec → ZMod M := fun p ↦ (uY_nat t₂.2.1 p : ZMod M) - (uY_nat t₁.2.1 p : ZMod M)
      have hsub_bi : (Finset.univ.filter fun ω : W ↦ survives ω t₁ ∧ survives ω t₂) ⊆
          A.biUnion fun a ↦ Finset.univ.filter fun ω : W ↦
            dotZMod ω.1 (fun p ↦ (uX_nat t₁.1 p : ZMod M)) = a ∧
            dotZMod ω.1 dvec = 0 ∧
            ω.2 + dotZMod ω.1 (fun p ↦ (uY_nat t₁.2.1 p : ZMod M)) = a := by
        intro ω hω
        rcases (Finset.mem_filter.mp hω).2 with ⟨hω₁, hω₂⟩
        rcases (hsurv_iff t₁ hs₁ ω).mp hω₁ with ⟨a₁, ha₁, hx₁, hy₁⟩
        rcases (hsurv_iff t₂ hs₂ ω).mp hω₂ with ⟨a₂, _, hx₂, hy₂⟩
        have ha_eq : a₂ = a₁ := by rw [← hx₂, ← hX_eq, hx₁]
        rw [ha_eq] at hy₂
        refine Finset.mem_biUnion.mpr
          ⟨a₁, ha₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₁, ?_, hy₁⟩⟩
        dsimp [dvec]; rw [dotZMod_sub]; dsimp [hY] at hy₁ hy₂; linear_combination hy₂ - hy₁
      calc (Finset.univ.filter fun ω : W ↦ survives ω t₁ ∧ survives ω t₂).card
          ≤ _ := Finset.card_le_card hsub_bi
        _ ≤ ∑ a ∈ A, _ := Finset.card_biUnion_le
        _ ≤ ∑ _a ∈ A, M ^ (3 * n - 2) := Finset.sum_le_sum fun a _ ↦ by
            simpa [hV_card] using card_two_eq_zmod_le hp hdet a
        _ = A.card * M ^ (3 * n - 2) := by simp
    · have hX_ne : t₁.1 ≠ t₂.1 := fun hx ↦ hne <| by
        rcases hYZ with hY_eq | hZ_eq
        · exact free_property_of_seqs_mem_support P hs₁ hs₂ (Or.inl ⟨hx, hY_eq⟩)
        · exact free_property_of_seqs_mem_support P hs₁ hs₂ (Or.inr (Or.inr ⟨hx, hZ_eq⟩))
      obtain ⟨p₁, p₂, hp, hdet⟩ := exists_det_ne_zero_zmod hM_gt_2K2
        (fun p ↦ (huX_bounds t₁.1 p).1) (fun p ↦ (huX_bounds t₁.1 p).2)
        (fun p ↦ (huX_bounds t₁.1 p).1) (fun p ↦ (huX_bounds t₁.1 p).2)
        (fun p ↦ (huX_bounds t₂.1 p).1) (fun p ↦ (huX_bounds t₂.1 p).2)
        (fun hu ↦ hX_ne (blockVecNat_inj hu)) (hsum_uX_eq _ hB₁.1 _ hB₂.1)
      let dvec : V_vec → ZMod M := fun p ↦ (uX_nat t₂.1 p : ZMod M) - (uX_nat t₁.1 p : ZMod M)
      have hsub_bi : (Finset.univ.filter fun ω : W ↦ survives ω t₁ ∧ survives ω t₂) ⊆
          A.biUnion fun a ↦ Finset.univ.filter fun ω : W ↦
            dotZMod ω.1 (fun p ↦ (uX_nat t₁.1 p : ZMod M)) = a ∧
            dotZMod ω.1 dvec = 0 ∧
            ω.2 + dotZMod ω.1 (fun p ↦ (uY_nat t₁.2.1 p : ZMod M)) = a := by
        intro ω hω
        rcases (Finset.mem_filter.mp hω).2 with ⟨hω₁, hω₂⟩
        rcases (hsurv_iff t₁ hs₁ ω).mp hω₁ with ⟨a₁, ha₁, hx₁, hy₁⟩
        rcases (hsurv_iff t₂ hs₂ ω).mp hω₂ with ⟨a₂, _, hx₂, hy₂⟩
        have ha_eq : a₂ = a₁ := by
          rcases hYZ with hY_eq | hZ_eq
          · rw [← hy₂, ← hY_eq, hy₁]
          · have hz₁ : hZ ω t₁.2.2 = a₁ := by
              have hap := hhash_ap t₁ hs₁ ω; rw [hx₁, hy₁, show a₁ + a₁ = 2 * a₁ by ring] at hap
              exact (mul_right_inj' h2_ne_zero).mp hap.symm
            have hz₂ : hZ ω t₂.2.2 = a₂ := by
              have hap := hhash_ap t₂ hs₂ ω; rw [hx₂, hy₂, show a₂ + a₂ = 2 * a₂ by ring] at hap
              exact (mul_right_inj' h2_ne_zero).mp hap.symm
            rw [← hz₂, ← hZ_eq, hz₁]
        rw [ha_eq] at hx₂
        refine Finset.mem_biUnion.mpr
          ⟨a₁, ha₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₁, ?_, hy₁⟩⟩
        dsimp [dvec]; rw [dotZMod_sub]; dsimp [hX] at hx₁ hx₂; linear_combination hx₂ - hx₁
      calc (Finset.univ.filter fun ω : W ↦ survives ω t₁ ∧ survives ω t₂).card
          ≤ _ := Finset.card_le_card hsub_bi
        _ ≤ ∑ a ∈ A, _ := Finset.card_biUnion_le
        _ ≤ ∑ _a ∈ A, M ^ (3 * n - 2) := Finset.sum_le_sum fun a _ ↦ by
            simpa [hV_card] using card_two_eq_zmod_le hp hdet a
        _ = A.card * M ^ (3 * n - 2) := by simp
  let NAlpha := AlphaTriples.card
  let NT' := max 1 NonzeroTriples.card
  have hSharePairs_card : SharePairs.card ≤ 3 * NAlpha * R := by
    have hcov : SharePairs ⊆ AlphaTriples.biUnion fun t ↦
        ((AlphaTriples.filter fun t' ↦ t'.1 = t.1) ∪
         ((AlphaTriples.filter fun t' ↦ t'.2.1 = t.2.1) ∪
          (AlphaTriples.filter fun t' ↦ t'.2.2 = t.2.2))).image (fun t' ↦ (t, t')) := by
      rintro ⟨t, t'⟩ hq
      rcases Finset.mem_filter.mp hq with ⟨hqprod, _, hover⟩
      rcases Finset.mem_product.mp hqprod with ⟨ht, ht'⟩
      refine Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_image.mpr ⟨t', ?_, rfl⟩⟩
      rcases hover with h1 | h2 | h3
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht', h1.symm⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht', h2.symm⟩))
      · exact Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht', h3.symm⟩))
    calc SharePairs.card
        ≤ _ := Finset.card_le_card hcov
      _ ≤ ∑ t ∈ AlphaTriples, _ := Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ AlphaTriples, 3 * R := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          have hB := hAlpha_mem_blocks t ht
          refine Finset.card_image_le.trans ((Finset.card_union_le _ _).trans ?_)
          have h23 := Finset.card_union_le
            (AlphaTriples.filter fun t' ↦ t'.2.1 = t.2.1)
            (AlphaTriples.filter fun t' ↦ t'.2.2 = t.2.2)
          rw [hdeg_BY _ hB.2.1, hdeg_BZ _ hB.2.2] at h23
          rw [hdeg_BX _ hB.1]; omega
      _ = 3 * NAlpha * R := by rw [Finset.sum_const, smul_eq_mul]; dsimp [NAlpha]; ring
  let S₁_fn (ω : W) := AlphaTriples.filter fun t ↦ survives ω t
  let surv_fn (ω : W) := NonzeroTriples.filter fun t ↦ survives ω t
  let c₁ (ω : W) : ℕ := (S₁_fn ω).card
  let p₂ (ω : W) : ℕ := (SharePairs.filter fun q ↦ survives ω q.1 ∧ survives ω q.2).card
  let c₃ (ω : W) : ℕ := (surv_fn ω).card
  have hc₁_le_c₃ : ∀ ω : W, c₁ ω ≤ c₃ ω := fun ω ↦
    Finset.card_le_card (Finset.filter_subset_filter _ hAlpha_sub_NT)
  have hsum_c₁ : ∑ ω : W, c₁ ω = NAlpha * (A.card * M ^ (3 * n - 1)) := by
    dsimp [c₁, S₁_fn]
    have hswap : ∑ ω : W, (AlphaTriples.filter fun t ↦ survives ω t).card =
        ∑ t ∈ AlphaTriples, (Finset.univ.filter fun ω : W ↦ survives ω t).card := by
      simp_rw [Finset.card_filter]; exact Finset.sum_comm
    rw [hswap, Finset.sum_congr rfl fun t ht ↦ hcard_surv_single t (hAlpha_sup t ht),
      Finset.sum_const, smul_eq_mul]
  have hsum_p₂ : ∑ ω : W, p₂ ω ≤ (3 * NAlpha * R) * (A.card * M ^ (3 * n - 2)) := by
    dsimp [p₂]
    have hswap : ∑ ω : W, (SharePairs.filter fun q ↦ survives ω q.1 ∧ survives ω q.2).card =
        ∑ q ∈ SharePairs,
          (Finset.univ.filter fun ω : W ↦ survives ω q.1 ∧ survives ω q.2).card := by
      simp_rw [Finset.card_filter]; exact Finset.sum_comm
    rw [hswap]
    exact (Finset.sum_le_sum hcard_surv_pair).trans
      ((by simp : _ = SharePairs.card * _).trans_le (Nat.mul_le_mul_right _ hSharePairs_card))
  have hsum_c₃ : ∑ ω : W, c₃ ω ≤ NT' * (A.card * M ^ (3 * n - 1)) := by
    dsimp [c₃, surv_fn]
    have hswap : ∑ ω : W, (NonzeroTriples.filter fun t ↦ survives ω t).card =
        ∑ t ∈ NonzeroTriples, (Finset.univ.filter fun ω : W ↦ survives ω t).card := by
      simp_rw [Finset.card_filter]; exact Finset.sum_comm
    rw [hswap, Finset.sum_congr rfl fun t ht ↦
      hcard_surv_single t (seqs_mem_support_of_block_ne_zero P ((hNT_iff t).mp ht).2.2.2),
      Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (le_max_right 1 _)
  have : Nonempty W := ⟨(fun _ ↦ 0, 0)⟩
  obtain ⟨ω₀, ha_pos, hratio_ge⟩ := exists_omega_ratio_ge hn hNAlpha_pos (le_max_left 1 _)
    hA_pos hM_gt_R hW_card c₁ p₂ c₃ hc₁_le_c₃ hsum_c₁ hsum_p₂ hsum_c₃
  let S₁ := S₁_fn ω₀
  have hPairs_sub : ((S₁ ×ˢ S₁).filter fun q ↦ q.1 ≠ q.2 ∧
      (q.1.1 = q.2.1 ∨ q.1.2.1 = q.2.2.1 ∨ q.1.2.2 = q.2.2.2)) ⊆
      SharePairs.filter fun q ↦ survives ω₀ q.1 ∧ survives ω₀ q.2 := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqprod, hqcond⟩
    rcases Finset.mem_product.mp hqprod with ⟨h1, h2⟩
    rcases Finset.mem_filter.mp h1 with ⟨ht1, hs1⟩
    rcases Finset.mem_filter.mp h2 with ⟨ht2, hs2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨ht1, ht2⟩, hqcond⟩, hs1, hs2⟩
  obtain ⟨S_clean, hS_clean_sub, hS_clean_card, hS_clean_disj⟩ :=
    prune_block_overlapping S₁.card S₁ le_rfl
  have ha_le_clean : max 0 ((c₁ ω₀ : ℝ) - (p₂ ω₀ : ℝ)) ≤ (S_clean.card : ℝ) := by
    have hnat : c₁ ω₀ ≤ S_clean.card + p₂ ω₀ :=
      hS_clean_card.trans (Nat.add_le_add_left
        ((congrArg Finset.card (Finset.ext fun _ ↦ by simp only [Finset.mem_filter])).trans_le
          (Finset.card_le_card hPairs_sub)) _)
    have hreal : (c₁ ω₀ : ℝ) ≤ (S_clean.card : ℝ) + (p₂ ω₀ : ℝ) := by exact_mod_cast hnat
    exact max_le (Nat.cast_nonneg _) (by linarith)
  have hclean_pos : 0 < S_clean.card := by exact_mod_cast (lt_of_lt_of_le ha_pos ha_le_clean)
  refine ⟨M, A.card, S_clean, surv_fn ω₀, hM_pos, hM_le_prod, hA_pos, hA_card,
    hS_clean_sub.trans (Finset.filter_subset _ _), hclean_pos, Finset.filter_subset _ _,
    hS_clean_disj, ?_, ?_⟩
  · intro t₁ ht₁ t₂ ht₂ t₃ ht₃ hmem
    have hs₁ := (Finset.mem_filter.mp (hS_clean_sub ht₁)).2
    have hs₂ := (Finset.mem_filter.mp (hS_clean_sub ht₂)).2
    have hs₃ := (Finset.mem_filter.mp (hS_clean_sub ht₃)).2
    exact Finset.mem_filter.mpr ⟨hmem, hs₁.1, hs₂.2.1, hs₃.2.2⟩
  · exact hratio_ge.trans (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow ha_pos.le ha_le_clean (by norm_num))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))

/-- Step 4 + final algebra: block diagonalization of `S_clean` via
`exists_diagonal_subset_unrestricted` yields the fixed-`n` grid lower bound on `(V_τ(T))^(3n)`. -/
private theorem refined_laser_grid_step {F : Type*} [Field F] (P : PPartitionedTensor F)
    (τ : ℝ) {C_SS : ℝ} (hC_SS_pos : 0 < C_SS)
    (hSS : ∀ M : ℕ, 1 ≤ M → ∃ A : Finset (ZMod M), IsSalemSpencer A ∧
      (M : ℝ) * Real.exp (-C_SS * Real.sqrt (Real.log (M : ℝ))) ≤ (A.card : ℝ))
    {n : ℕ} (hn : 1 ≤ n) (m : Fin P.kX × Fin P.kY × Fin P.kZ → ℕ)
    (hm_out : ∀ t ∉ P.support, m t = 0) (hm_sum : ∑ t ∈ P.support, m t = n) :
    let α' : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ := fun t ↦ (m t : ℝ) / (n : ℝ)
    let V : Fin P.kX → Fin P.kY → Fin P.kZ → ℝ := fun i j k ↦ tauValue F (P.subtensor i j k) τ
    let K : ℕ := max P.kX (max P.kY P.kZ)
    let K₀ : ℕ := 2 * K ^ 2 + 3
    let c₀ : ℝ := (2 / (3 * Real.sqrt 3)) * ((1 / 2 : ℝ) ^ ((3 : ℝ) / 2)) *
      (1 / (200 * (K₀ : ℝ)))
    let D : ℕ := P.kX + P.kY + P.kZ + 3 * P.support.card
    c₀ * Real.exp (-C_SS * Real.sqrt (Real.log (200 * (K₀ : ℝ) * ((K : ℝ) ^ 9) ^ n))) /
        ((n : ℝ) + 1) ^ D *
        (P.alphaV V α' * P.alphaB α' * Real.sqrt (P.alphaN α' / P.maxBetaN α')) ^ (3 * n) ≤
      (tauValue F P.T τ) ^ (3 * n) := by
  classical
  let _ := P.fintypeX; let _ := P.fintypeY; let _ := P.fintypeZ
  intro α' V K K₀ c₀ D
  obtain ⟨BxSet, BySet, BzSet, AlphaTriples, NonzeroTriples, R,
      ⟨hNB_pos, hNAlpha_pos, hR_pos, hR_upper⟩, hNBR, hAlpha_sub_NT, hNT_iff,
      hdeg_BX, hdeg_BY, hdeg_BZ, hsum_Bx, hsum_By, hdiag_val,
      hNB_lower, hNAlpha_lower, hNT'_upper⟩ :=
    grid_block_family_exists P τ hn m hm_out hm_sum
  obtain ⟨M, A_card, S_clean, surv_NZ, hM_pos, hM_le_prod, hA_pos, hA_card,
      hS_clean_sub, hn₀_pos, hsurv_sub, hS_clean_disj, hsurv_prod, hratio_ge⟩ :=
    salem_spencer_clean_subset_exists P hSS hn hR_pos BxSet BySet BzSet AlphaTriples
      NonzeroTriples hNAlpha_pos hAlpha_sub_NT hNT_iff hdeg_BX hdeg_BY hdeg_BZ hsum_Bx hsum_By
  set n₀ := S_clean.card
  let eClean : Fin n₀ ≃ S_clean := S_clean.equivFin.symm
  let PX (i : Fin n₀) : Set (Fin n → P.X × P.Y × P.Z) := {x | bMapX P x = (eClean i).1.1}
  let PY (i : Fin n₀) : Set (Fin n → P.Y × P.Z × P.X) := {y | bMapY P y = (eClean i).1.2.1}
  let PZ (i : Fin n₀) : Set (Fin n → P.Z × P.X × P.Y) := {z | bMapZ P z = (eClean i).1.2.2}
  have hPX_disj : Pairwise fun i j : Fin n₀ ↦ Disjoint (PX i) (PX j) := fun i j hij ↦
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ (hS_clean_disj _ (eClean i).2 _ (eClean j).2
      (fun h ↦ hij (eClean.injective (Subtype.ext h)))).1 (hx1.symm.trans hx2)
  have hPY_disj : Pairwise fun i j : Fin n₀ ↦ Disjoint (PY i) (PY j) := fun i j hij ↦
    Set.disjoint_left.mpr fun _ hy1 hy2 ↦ (hS_clean_disj _ (eClean i).2 _ (eClean j).2
      (fun h ↦ hij (eClean.injective (Subtype.ext h)))).2.1 (hy1.symm.trans hy2)
  have hPZ_disj : Pairwise fun i j : Fin n₀ ↦ Disjoint (PZ i) (PZ j) := fun i j hij ↦
    Set.disjoint_left.mpr fun _ hz1 hz2 ↦ (hS_clean_disj _ (eClean i).2 _ (eClean j).2
      (fun h ↦ hij (eClean.injective (Subtype.ext h)))).2.2 (hz1.symm.trans hz2)
  let S_block := blockSupport (triTensorPow (symTensor P.T) n) PX PY PZ
  have hS_block_diag : ∀ i : Fin n₀, (i, i, i) ∈ S_block := fun i ↦
    mem_blockSupport.mpr
      ((hNT_iff _).mp (hAlpha_sub_NT (hS_clean_sub (eClean i).2))).2.2.2
  have hS_block_map_surv : ∀ i j k : Fin n₀, (i, j, k) ∈ S_block →
      ((eClean i).1.1, (eClean j).1.2.1, (eClean k).1.2.2) ∈ surv_NZ := by
    intro i j k hmem
    have hiA := (hNT_iff _).mp (hAlpha_sub_NT (hS_clean_sub (eClean i).2))
    have hjA := (hNT_iff _).mp (hAlpha_sub_NT (hS_clean_sub (eClean j).2))
    have hkA := (hNT_iff _).mp (hAlpha_sub_NT (hS_clean_sub (eClean k).2))
    exact hsurv_prod _ (eClean i).2 _ (eClean j).2 _ (eClean k).2
      ((hNT_iff _).mpr ⟨hiA.1, hjA.2.1, hkA.2.2.1, mem_blockSupport.mp hmem⟩)
  have hS_block_card_le : S_block.card ≤ surv_NZ.card := by
    let f_emb (q : Fin n₀ × Fin n₀ × Fin n₀) :=
      ((eClean q.1).1.1, (eClean q.2.1).1.2.1, (eClean q.2.2).1.2.2)
    have hinj : Function.Injective f_emb := by
      rintro ⟨i₁, j₁, k₁⟩ ⟨i₂, j₂, k₂⟩ heq
      dsimp only [f_emb] at heq
      have h1 := (Prod.mk.inj heq).1
      have h2 := (Prod.mk.inj (Prod.mk.inj heq).2).1
      have h3 := (Prod.mk.inj (Prod.mk.inj heq).2).2
      refine Prod.ext (by by_contra hne; exact (hS_clean_disj _ (eClean i₁).2 _ (eClean i₂).2
        (fun h ↦ hne (eClean.injective (Subtype.ext h)))).1 h1) (Prod.ext
        (by by_contra hne; exact (hS_clean_disj _ (eClean j₁).2 _ (eClean j₂).2
          (fun h ↦ hne (eClean.injective (Subtype.ext h)))).2.1 h2)
        (by by_contra hne; exact (hS_clean_disj _ (eClean k₁).2 _ (eClean k₂).2
          (fun h ↦ hne (eClean.injective (Subtype.ext h)))).2.2 h3))
    calc S_block.card = (S_block.image f_emb).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ surv_NZ.card := Finset.card_le_card fun x hx ↦ by
          rcases Finset.mem_image.mp hx with ⟨⟨i, j, k⟩, hmem, rfl⟩
          exact hS_block_map_surv i j k hmem
  have hS_block_off : ∀ i j k : Fin n₀, (i, j, k) ∈ S_block →
      (i = j ∧ j = k) ∨ (i ≠ j ∧ j ≠ k ∧ k ≠ i) := by
    intro i j k hmem
    have hsup_ijk := seqs_mem_support_of_block_ne_zero P (mem_blockSupport.mp hmem)
    have hi_sup := seqs_mem_support_of_block_ne_zero P
      ((hNT_iff _).mp (hAlpha_sub_NT (hS_clean_sub (eClean i).2))).2.2.2
    have hj_sup := seqs_mem_support_of_block_ne_zero P
      ((hNT_iff _).mp (hAlpha_sub_NT (hS_clean_sub (eClean j).2))).2.2.2
    have hk_sup := seqs_mem_support_of_block_ne_zero P
      ((hNT_iff _).mp (hAlpha_sub_NT (hS_clean_sub (eClean k).2))).2.2.2
    by_cases hij : i = j
    · subst hij
      have heqB := free_property_of_seqs_mem_support P hsup_ijk hi_sup (Or.inl ⟨rfl, rfl⟩)
      exact Or.inl ⟨rfl, by
        by_contra hne_ik
        exact (hS_clean_disj _ (eClean k).2 _ (eClean i).2
          (fun h ↦ hne_ik (eClean.injective (Subtype.ext h)).symm)).2.2
          (Prod.mk.inj (Prod.mk.inj heqB).2).2⟩
    · by_cases hjk : j = k
      · subst hjk
        have heqB := free_property_of_seqs_mem_support P hsup_ijk hj_sup
          (Or.inr (Or.inl ⟨rfl, rfl⟩))
        exact absurd (Prod.mk.inj heqB).1
          (hS_clean_disj _ (eClean i).2 _ (eClean j).2
            (fun h ↦ hij (eClean.injective (Subtype.ext h)))).1
      · by_cases hki : k = i
        · subst hki
          have heqB := free_property_of_seqs_mem_support P hsup_ijk hk_sup
            (Or.inr (Or.inr ⟨rfl, rfl⟩))
          exact absurd (Prod.mk.inj (Prod.mk.inj heqB).2).1
            (hS_clean_disj _ (eClean j).2 _ (eClean k).2
              (fun h ↦ hjk (eClean.injective (Subtype.ext h)))).2.1
        · exact Or.inr ⟨hij, hjk, hki⟩
  have hn₀_le_c₃ : (n₀ : ℝ) ≤ (surv_NZ.card : ℝ) := by
    have hsub_diag : (Finset.univ.image fun i : Fin n₀ ↦ (i, i, i)) ⊆ S_block := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hS_block_diag i
    have hcard_diag : (Finset.univ.image fun i : Fin n₀ ↦ (i, i, i)).card = n₀ := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_fin]
    have hle_nat : n₀ ≤ surv_NZ.card := by
      calc n₀ = (Finset.univ.image fun i : Fin n₀ ↦ (i, i, i)).card := hcard_diag.symm
        _ ≤ S_block.card := Finset.card_le_card hsub_diag
        _ ≤ surv_NZ.card := hS_block_card_le
    exact_mod_cast hle_nat
  obtain ⟨I, hI_card, hI_clean⟩ := exists_diagonal_subset_unrestricted hn₀_pos S_block
    hS_block_diag hS_block_off (by exact_mod_cast hS_block_card_le) hn₀_le_c₃
  have hzero_off_I : ∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I, ¬(i = j ∧ j = k) →
      ∀ x ∈ PX i, ∀ y ∈ PY j, ∀ z ∈ PZ k,
        triTensorPow (symTensor P.T) n (x, y, z) = 0 := by
    intro i hi j hj k hk hne x hx y hy z hz
    have hnot : (i, j, k) ∉ S_block := fun hm ↦ hne (hI_clean i hi j hj k hk hm)
    rw [mem_blockSupport, not_not] at hnot
    simpa [triZeroOut_apply_of_mem _ hx hy hz] using congrFun hnot (x, y, z)
  have hres_I : TriRestrictsTo F
      (triSigmaDirectSum fun i : I ↦
        triRestrictSub (triTensorPow (symTensor P.T) n) (PX i.1) (PY i.1) (PZ i.1))
      (triTensorPow (symTensor P.T) n) := by
    have hiso : TriIso
        (triSigmaDirectSum fun i : I ↦
          triRestrictSub (triTensorPow (symTensor P.T) n) (PX i.1) (PY i.1) (PZ i.1))
        (triRestrictSub (triTensorPow (symTensor P.T) n)
          (⋃ i ∈ I, PX i) (⋃ i ∈ I, PY i) (⋃ i ∈ I, PZ i)) := by
      rw [triIso_iff]
      refine ⟨sigmaBiUnionEquiv I PX hPX_disj, sigmaBiUnionEquiv I PY hPY_disj,
        sigmaBiUnionEquiv I PZ hPZ_disj, ?_⟩
      rintro ⟨i, ⟨x, hx⟩⟩ ⟨j, ⟨y, hy⟩⟩ ⟨k, ⟨z, hz⟩⟩
      simp only [sigmaBiUnionEquiv, Equiv.coe_fn_mk]; rw [triRestrictSub_apply]
      by_cases hij : i = j
      · subst hij
        by_cases hjk : i = k
        · subst hjk; rw [triSigmaDirectSum_same, triRestrictSub_apply]
        · rw [hzero_off_I i.1 i.2 i.1 i.2 k.1 k.2 (fun h ↦ hjk (Subtype.ext h.2)) x hx y hy z hz,
            triSigmaDirectSum_of_ne _ _ _ _ (fun h ↦ hjk h.2)]
      · rw [hzero_off_I i.1 i.2 j.1 j.2 k.1 k.2 (fun h ↦ hij (Subtype.ext h.1)) x hx y hy z hz,
          triSigmaDirectSum_of_ne _ _ _ _ (fun h ↦ hij h.1)]
    exact hiso.triRestrictsTo.trans (triRestrictsTo_triRestrictSub F _ _ _ _)
  have hV_nn : ∀ t ∈ P.support, 0 ≤ V t.1 t.2.1 t.2.2 := fun _ _ ↦ tauValue_nonneg F _ τ
  have htau_ge_I : (I.card : ℝ) * (P.alphaV V α') ^ (3 * n) ≤ (tauValue F P.T τ) ^ (3 * n) := by
    rw [pow_mul (tauValue F P.T τ) 3 n, ← tauValue_symTensor_eq F P.T τ,
      ← tauValue_triTensorPow F (symTensor P.T) hn τ]
    calc (I.card : ℝ) * (P.alphaV V α') ^ (3 * n)
        = ∑ _i : I, (P.alphaV V α') ^ (3 * n) := by simp
      _ ≤ ∑ i : I, tauValue F
            (triRestrictSub (triTensorPow (symTensor P.T) n) (PX i.1) (PY i.1) (PZ i.1)) τ :=
          Finset.sum_le_sum fun i _ ↦ hdiag_val _ (hS_clean_sub (eClean i.1).2)
      _ ≤ tauValue F (triSigmaDirectSum fun i : I ↦
            triRestrictSub (triTensorPow (symTensor P.T) n) (PX i.1) (PY i.1) (PZ i.1)) τ :=
          tauValue_triSigmaDirectSum_ge F _ τ
      _ ≤ tauValue F (triTensorPow (symTensor P.T) n) τ :=
          tauValue_le_of_triRestrictsTo F hres_I τ
  suffices hI_alg :
      c₀ * Real.exp (-C_SS * Real.sqrt (Real.log (200 * (K₀ : ℝ) * ((K : ℝ) ^ 9) ^ n))) /
        ((n : ℝ) + 1) ^ D *
        (P.alphaB α' * Real.sqrt (P.alphaN α' / P.maxBetaN α')) ^ (3 * n) ≤ (I.card : ℝ) by
    have hmul := mul_le_mul_of_nonneg_right hI_alg
      (pow_nonneg (P.alphaV_nonneg hV_nn α') (3 * n))
    have hlhs_eq :
        c₀ * Real.exp (-C_SS * Real.sqrt (Real.log (200 * (K₀ : ℝ) * ((K : ℝ) ^ 9) ^ n))) /
          ((n : ℝ) + 1) ^ D *
          (P.alphaB α' * Real.sqrt (P.alphaN α' / P.maxBetaN α')) ^ (3 * n) *
          (P.alphaV V α') ^ (3 * n) =
        c₀ * Real.exp (-C_SS * Real.sqrt (Real.log (200 * (K₀ : ℝ) * ((K : ℝ) ^ 9) ^ n))) /
          ((n : ℝ) + 1) ^ D *
          (P.alphaV V α' * P.alphaB α' * Real.sqrt (P.alphaN α' / P.maxBetaN α')) ^ (3 * n) := by
      rw [mul_assoc (P.alphaV V α'), mul_pow]; ring
    exact (hlhs_eq ▸ hmul).trans htau_ge_I
  let NB := BxSet.card
  let NAlpha := AlphaTriples.card
  let NT' := max 1 NonzeroTriples.card
  let A_avg : ℝ := (1 / 2 : ℝ) * (NAlpha : ℝ) * (A_card : ℝ) / (M : ℝ) ^ 2
  let B_avg : ℝ := (NT' : ℝ) * (A_card : ℝ) / (M : ℝ) ^ 2
  have hM_pos_R : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hI_step1 : (2 / (3 * Real.sqrt 3)) * (A_avg ^ ((3 : ℝ) / 2) / B_avg ^ ((1 : ℝ) / 2)) ≤
      (I.card : ℝ) := by
    calc (2 / (3 * Real.sqrt 3)) * (A_avg ^ ((3 : ℝ) / 2) / B_avg ^ ((1 : ℝ) / 2))
        ≤ (2 / (3 * Real.sqrt 3)) *
            ((n₀ : ℝ) ^ ((3 : ℝ) / 2) / (surv_NZ.card : ℝ) ^ ((1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hratio_ge (by positivity)
      _ = (2 / (3 * Real.sqrt 3)) * (n₀ : ℝ) ^ ((3 : ℝ) / 2) /
            (surv_NZ.card : ℝ) ^ ((1 : ℝ) / 2) := (mul_div_assoc _ _ _).symm
      _ ≤ (I.card : ℝ) := hI_card
  have hAB_simp : A_avg ^ ((3 : ℝ) / 2) / B_avg ^ ((1 : ℝ) / 2) =
      ((1 / 2 : ℝ) ^ ((3 : ℝ) / 2)) *
        ((NB : ℝ) * (R : ℝ) * Real.sqrt ((NAlpha : ℝ) / (NT' : ℝ))) *
        ((A_card : ℝ) / (M : ℝ) ^ 2) := by
    have hq_pos : 0 < (A_card : ℝ) / (M : ℝ) ^ 2 := by positivity
    have hA_fac : A_avg = (1 / 2 : ℝ) * (NAlpha : ℝ) * ((A_card : ℝ) / (M : ℝ) ^ 2) := by
      dsimp [A_avg]; ring
    have hB_fac : B_avg = (NT' : ℝ) * ((A_card : ℝ) / (M : ℝ) ^ 2) := by dsimp [B_avg]; ring
    have hrpow32 : ∀ {x : ℝ}, 0 < x → x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := fun {x} hx ↦ by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hx.le (by norm_num)]; congr 1; norm_num
    have hNA_pos : (0 : ℝ) < (NAlpha : ℝ) := Nat.cast_pos.mpr hNAlpha_pos
    rw [hA_fac, hB_fac, Real.mul_rpow (by positivity) hq_pos.le,
      Real.mul_rpow (by norm_num) (Nat.cast_nonneg NAlpha),
      Real.mul_rpow (Nat.cast_nonneg NT') hq_pos.le,
      hrpow32 hNA_pos, hrpow32 hq_pos,
      ← Real.sqrt_eq_rpow (NT' : ℝ), ← Real.sqrt_eq_rpow ((A_card : ℝ) / (M : ℝ) ^ 2),
      Real.sqrt_div (Nat.cast_nonneg NAlpha)]
    have hNBR_real : (NAlpha : ℝ) = (NB : ℝ) * (R : ℝ) := by exact_mod_cast hNBR.symm
    have hsq_ne : Real.sqrt ((A_card : ℝ) / (M : ℝ) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
    have hNT_ne : Real.sqrt (NT' : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (by have : 1 ≤ NT' := le_max_left 1 _; positivity)).ne'
    nth_rw 1 [hNBR_real]; field_simp [hsq_ne, hNT_ne]
  have hM_le_exp : (M : ℝ) ≤ 200 * (K₀ : ℝ) * ((K : ℝ) ^ 9) ^ n := by
    have hnat : M ≤ 200 * K₀ * (K ^ 9) ^ n := by
      rw [← pow_mul]; exact hM_le_prod.trans (Nat.mul_le_mul_left _ hR_upper)
    exact_mod_cast hnat
  have hK₀_pos : 1 ≤ K₀ := by dsimp [K₀]; omega
  have hAM_lower : (R : ℝ) * ((A_card : ℝ) / (M : ℝ) ^ 2) ≥
      (1 / (200 * (K₀ : ℝ))) *
        Real.exp (-C_SS * Real.sqrt (Real.log (200 * (K₀ : ℝ) * ((K : ℝ) ^ 9) ^ n))) := by
    have hlog_mono := Real.sqrt_le_sqrt (Real.log_le_log hM_pos_R hM_le_exp)
    have hexp_mono :
        Real.exp (-C_SS * Real.sqrt (Real.log (200 * (K₀ : ℝ) * ((K : ℝ) ^ 9) ^ n))) ≤
        Real.exp (-C_SS * Real.sqrt (Real.log (M : ℝ))) :=
      Real.exp_le_exp.mpr (by
        have := mul_le_mul_of_nonneg_left hlog_mono hC_SS_pos.le
        linarith)
    have hRM_ge : (1 / (200 * (K₀ : ℝ))) ≤ (R : ℝ) / (M : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hM_pos_R, one_mul, mul_comm (R : ℝ)]
      exact_mod_cast hM_le_prod
    calc (1 / (200 * (K₀ : ℝ))) *
          Real.exp (-C_SS * Real.sqrt (Real.log (200 * (K₀ : ℝ) * ((K : ℝ) ^ 9) ^ n)))
        ≤ ((R : ℝ) / (M : ℝ)) * Real.exp (-C_SS * Real.sqrt (Real.log (M : ℝ))) :=
          mul_le_mul hRM_ge hexp_mono (by positivity) (by positivity)
      _ = (R : ℝ) *
            ((M : ℝ) * Real.exp (-C_SS * Real.sqrt (Real.log (M : ℝ))) / (M : ℝ) ^ 2) := by
          field_simp [hM_pos_R.ne']
      _ ≤ (R : ℝ) * ((A_card : ℝ) / (M : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hA_card (by positivity)) (by positivity)
  have hα' : P.IsDist α' := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    refine (P.isDist_iff _).mpr
      ⟨fun t ↦ by dsimp [α']; positivity, fun t ht ↦ by simp [α', hm_out t ht], ?_⟩
    simp only [α', ← Finset.sum_div]
    rw [show ∑ t ∈ P.support, (m t : ℝ) = (n : ℝ) by exact_mod_cast hm_sum, div_self hn_pos.ne']
  have hAN_pos : 0 < P.alphaN α' := P.alphaN_pos α'
  have hMB_pos : 0 < P.maxBetaN α' := P.maxBetaN_pos hα'
  have hAB_pos : 0 < P.alphaB α' := P.alphaB_pos α'
  have hsqrt_NAlpha_NT :
      (Real.sqrt (P.alphaN α' / P.maxBetaN α')) ^ (3 * n) /
        ((n : ℝ) + 1) ^ (3 * P.support.card) ≤
      Real.sqrt ((NAlpha : ℝ) / (NT' : ℝ)) := by
    have hNT_pos : (0 : ℝ) < (NT' : ℝ) := by have : 1 ≤ NT' := le_max_left 1 _; positivity
    have hquot : ((P.alphaN α' / P.maxBetaN α') ^ (3 * n)) /
        (((n : ℝ) + 1) ^ (3 * P.support.card)) ^ 2 ≤ (NAlpha : ℝ) / (NT' : ℝ) := by
      calc ((P.alphaN α' / P.maxBetaN α') ^ (3 * n)) /
            (((n : ℝ) + 1) ^ (3 * P.support.card)) ^ 2
          = ((P.alphaN α') ^ (3 * n) / ((n : ℝ) + 1) ^ (3 * P.support.card)) /
              (((n : ℝ) + 1) ^ (3 * P.support.card) * (P.maxBetaN α') ^ (3 * n)) := by
            rw [div_pow]; field_simp
        _ ≤ (NAlpha : ℝ) /
              (((n : ℝ) + 1) ^ (3 * P.support.card) * (P.maxBetaN α') ^ (3 * n)) :=
            div_le_div_of_nonneg_right hNAlpha_lower (by positivity)
        _ ≤ (NAlpha : ℝ) / (NT' : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hNT_pos hNT'_upper
    have hsq_pow : Real.sqrt ((P.alphaN α' / P.maxBetaN α') ^ (3 * n)) =
        (Real.sqrt (P.alphaN α' / P.maxBetaN α')) ^ (3 * n) := by
      calc Real.sqrt ((P.alphaN α' / P.maxBetaN α') ^ (3 * n))
          = ((P.alphaN α' / P.maxBetaN α') ^ ((3 * n : ℕ) : ℝ)) ^ ((1 : ℝ) / 2) := by
            rw [Real.sqrt_eq_rpow, Real.rpow_natCast]
        _ = ((P.alphaN α' / P.maxBetaN α') ^ ((1 : ℝ) / 2)) ^ ((3 * n : ℕ) : ℝ) := by
            rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), mul_comm]
        _ = (Real.sqrt (P.alphaN α' / P.maxBetaN α')) ^ (3 * n) := by
            rw [← Real.sqrt_eq_rpow, Real.rpow_natCast]
    have hsq := Real.sqrt_le_sqrt hquot
    rwa [Real.sqrt_div (by positivity), hsq_pow, Real.sqrt_sq (by positivity)] at hsq
  have hprod_ent :
      (P.alphaB α' * Real.sqrt (P.alphaN α' / P.maxBetaN α')) ^ (3 * n) / ((n : ℝ) + 1) ^ D ≤
      (NB : ℝ) * Real.sqrt ((NAlpha : ℝ) / (NT' : ℝ)) := by
    have hlhs : (P.alphaB α' * Real.sqrt (P.alphaN α' / P.maxBetaN α')) ^ (3 * n) /
        ((n : ℝ) + 1) ^ D =
        ((P.alphaB α') ^ (3 * n) / ((n : ℝ) + 1) ^ (P.kX + P.kY + P.kZ)) *
        ((Real.sqrt (P.alphaN α' / P.maxBetaN α')) ^ (3 * n) /
          ((n : ℝ) + 1) ^ (3 * P.support.card)) := by
      dsimp [D]; rw [mul_pow, pow_add]; ring
    rw [hlhs]; exact mul_le_mul hNB_lower hsqrt_NAlpha_NT (by positivity) (by positivity)
  calc c₀ * Real.exp (-C_SS * Real.sqrt (Real.log (200 * (K₀ : ℝ) * ((K : ℝ) ^ 9) ^ n))) /
        ((n : ℝ) + 1) ^ D *
        (P.alphaB α' * Real.sqrt (P.alphaN α' / P.maxBetaN α')) ^ (3 * n)
      = (2 / (3 * Real.sqrt 3)) * ((1 / 2 : ℝ) ^ ((3 : ℝ) / 2)) *
          ((1 / (200 * (K₀ : ℝ))) *
            Real.exp (-C_SS * Real.sqrt (Real.log (200 * (K₀ : ℝ) * ((K : ℝ) ^ 9) ^ n)))) *
          ((P.alphaB α' * Real.sqrt (P.alphaN α' / P.maxBetaN α')) ^ (3 * n) /
            ((n : ℝ) + 1) ^ D) := by dsimp [c₀]; ring
    _ ≤ (2 / (3 * Real.sqrt 3)) * ((1 / 2 : ℝ) ^ ((3 : ℝ) / 2)) *
          ((R : ℝ) * ((A_card : ℝ) / (M : ℝ) ^ 2)) *
          ((NB : ℝ) * Real.sqrt ((NAlpha : ℝ) / (NT' : ℝ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hAM_lower (by positivity))
          hprod_ent (by positivity) (by positivity)
    _ = (2 / (3 * Real.sqrt 3)) * (A_avg ^ ((3 : ℝ) / 2) / B_avg ^ ((1 : ℝ) / 2)) := by
        rw [hAB_simp]; ring
    _ ≤ (I.card : ℝ) := hI_step1

/-- **Theorem 4.1 (`thm:main`, The Refined Laser Method)** of Alman and Vassilevska Williams:
for any `P`-partitioned tensor `P` over a field `F`, any probability distribution `α` supported on
`P.support`, and any real `τ`,
`α_V * α_B * √(α_N / max_{β ∈ D_α} β_N) ≤ V_τ(T)`,
where `V_τ(T_{ijk}) = tauValue F (P.subtensor i j k) τ`. -/
theorem refined_laser_method {F : Type*} [Field F] (P : PPartitionedTensor F)
    {α : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ} (hα : P.IsDist α) (τ : ℝ) :
    P.alphaV (fun i j k ↦ tauValue F (P.subtensor i j k) τ) α * P.alphaB α *
        Real.sqrt (P.alphaN α / P.maxBetaN α) ≤
      tauValue F P.T τ := by
  classical
  let _ := P.fintypeX; let _ := P.fintypeY; let _ := P.fintypeZ
  obtain ⟨C_SS, hC_SS_pos, hSS⟩ := exists_threeAPFree_zmod_exp_sqrt_log
  let V : Fin P.kX → Fin P.kY → Fin P.kZ → ℝ := fun i j k ↦ tauValue F (P.subtensor i j k) τ
  have hV_nn : ∀ t ∈ P.support, 0 ≤ V t.1 t.2.1 t.2.2 := fun _ _ ↦ tauValue_nonneg F _ τ
  have hex_grid : ∀ n : ℕ, ∃ α' : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ,
      ∃ m : Fin P.kX × Fin P.kY × Fin P.kZ → ℕ,
        (1 ≤ n → P.IsDist α' ∧ (∀ t, α' t = (m t : ℝ) / (n : ℝ)) ∧
          (∀ t ∉ P.support, m t = 0) ∧ (∑ t ∈ P.support, m t = n) ∧
          (∀ t ∈ P.support, |α t - α' t| < 1 / (n : ℝ)) ∧
          (∀ t ∈ P.support, α t = 0 → α' t = 0)) := by
    intro n; by_cases hn : 1 ≤ n
    · obtain ⟨α', hdist, hgrid, hclose, hzero⟩ := P.exists_grid_rounding hα n hn
      let m : Fin P.kX × Fin P.kY × Fin P.kZ → ℕ := fun t ↦
        if ht : t ∈ P.support then (hgrid t ht).choose else 0
      have hm_eq : ∀ t, α' t = (m t : ℝ) / (n : ℝ) := fun t ↦ by
        by_cases ht : t ∈ P.support
        · simp only [m, ht, ↓reduceDIte]; exact (hgrid t ht).choose_spec
        · simp only [m, ht, ↓reduceDIte, hdist.eq_zero_of_not_mem ht, Nat.cast_zero, zero_div]
      have hm_sum : ∑ t ∈ P.support, m t = n := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hsumR : (∑ t ∈ P.support, (m t : ℝ)) / (n : ℝ) = 1 := by
          rw [Finset.sum_div]
          exact (Finset.sum_congr rfl fun t _ ↦ (hm_eq t).symm).trans hdist.sum_support_eq_one
        exact_mod_cast (div_eq_one_iff_eq hn_pos.ne').mp hsumR
      exact ⟨α', m, fun _ ↦ ⟨hdist, hm_eq, fun t ht ↦ by simp only [m, ht, ↓reduceDIte],
        hm_sum, hclose, hzero⟩⟩
    · exact ⟨α, fun _ ↦ 0, fun h ↦ absurd h hn⟩
  choose α_seq m_seq hseq using hex_grid
  let K : ℕ := max P.kX (max P.kY P.kZ)
  let K₀ : ℕ := 2 * K ^ 2 + 3
  let c₀ : ℝ := (2 / (3 * Real.sqrt 3)) * ((1 / 2 : ℝ) ^ ((3 : ℝ) / 2)) *
    (1 / (200 * (K₀ : ℝ)))
  let D : ℕ := P.kX + P.kY + P.kZ + 3 * P.support.card
  have hK_pos : 1 ≤ K := le_trans P.hkX (le_max_left _ _)
  have hK₀_pos : 5 ≤ K₀ := by have := Nat.one_le_pow 2 K hK_pos; dsimp [K₀]; omega
  have hK₀_5 : (5 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hK₀_pos
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  let loss (n : ℕ) : ℝ :=
    (c₀ * Real.exp (-C_SS * Real.sqrt (Real.log (200 * (K₀ : ℝ) * ((K : ℝ) ^ 9) ^ n))) /
      ((n : ℝ) + 1) ^ D) ^ (1 / (3 * (n : ℝ)))
  let obj (n : ℕ) : ℝ :=
    P.alphaV V (α_seq n) * P.alphaB (α_seq n) *
      Real.sqrt (P.alphaN (α_seq n) / P.maxBetaN (α_seq n))
  have hstep_root : ∀ n : ℕ, 1 ≤ n → loss n * obj n ≤ tauValue F P.T τ := fun n hn ↦ by
    obtain ⟨_, hm_eq, hm_out, hm_sum, _, _⟩ := hseq n hn
    have hgrid := refined_laser_grid_step P τ hC_SS_pos hSS hn (m_seq n) hm_out hm_sum
    dsimp only at hgrid; rw [← (funext hm_eq : α_seq n = _)] at hgrid
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hobj_nn : 0 ≤ obj n :=
      mul_nonneg (mul_nonneg (P.alphaV_nonneg hV_nn _) (P.alphaB_pos _).le) (Real.sqrt_nonneg _)
    have hbase_nn : 0 ≤
        c₀ * Real.exp (-C_SS * Real.sqrt (Real.log (200 * (K₀ : ℝ) * ((K : ℝ) ^ 9) ^ n))) /
          ((n : ℝ) + 1) ^ D :=
            div_nonneg (mul_nonneg hc₀_pos.le (Real.exp_pos _).le) (by positivity)
    have hpow := Real.rpow_le_rpow (mul_nonneg hbase_nn (pow_nonneg hobj_nn _)) hgrid
      (by positivity : (0 : ℝ) ≤ 1 / (3 * (n : ℝ)))
    have hexp1 : ((3 * n : ℕ) : ℝ) * (1 / (3 * (n : ℝ))) = 1 := by push_cast; field_simp
    rwa [Real.mul_rpow hbase_nn (pow_nonneg hobj_nn _), ← Real.rpow_natCast (obj n) (3 * n),
      ← Real.rpow_mul hobj_nn, hexp1, Real.rpow_one,
      ← Real.rpow_natCast (tauValue F P.T τ) (3 * n),
      ← Real.rpow_mul (tauValue_nonneg F P.T τ), hexp1, Real.rpow_one] at hpow
  have htend_c0 : Tendsto (fun n : ℕ ↦ c₀ ^ (1 / (3 * (n : ℝ)))) atTop (𝓝 1) := by
    have hexp : Tendsto (fun n : ℕ ↦ 1 / (3 * (n : ℝ))) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 3) tendsto_natCast_atTop_atTop)
    simpa only [Function.comp_def, Real.rpow_zero] using
      (Real.continuousAt_const_rpow hc₀_pos.ne' (b := (0 : ℝ))).tendsto.comp hexp
  have htend_exp : Tendsto (fun n : ℕ ↦
      (Real.exp (-C_SS * Real.sqrt (Real.log (200 * (K₀ : ℝ) * ((K : ℝ) ^ 9) ^ n)))) ^
        (1 / (3 * (n : ℝ)))) atTop (𝓝 1) := by
    let A_c : ℝ := Real.log (200 * (K₀ : ℝ)) + 9 * Real.log (K : ℝ)
    have hA_pos : 0 < A_c := add_pos_of_pos_of_nonneg (Real.log_pos (by linarith))
      (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hK_pos)))
    have hexp_arg : Tendsto (fun n : ℕ ↦
        -C_SS * Real.sqrt (Real.log (200 * (K₀ : ℝ) * ((K : ℝ) ^ 9) ^ n)) / (3 * (n : ℝ)))
        atTop (𝓝 0) := by
      have hlo : Tendsto (fun n : ℕ ↦
          -(C_SS * Real.sqrt A_c / 3) * (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) := by
        simpa only [Function.comp_def, mul_zero] using
          (tendsto_const_nhds (x := -(C_SS * Real.sqrt A_c / 3))).mul
            (tendsto_inv_atTop_zero.comp
              (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hlog_le : Real.log (200 * (K₀ : ℝ) * ((K : ℝ) ^ 9) ^ n) ≤ A_c * (n : ℝ) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
          have hmul1 : Real.log (200 * (K₀ : ℝ)) ≤ Real.log (200 * (K₀ : ℝ)) * (n : ℝ) :=
            le_mul_of_one_le_right (Real.log_nonneg (by linarith)) (by exact_mod_cast hn)
          dsimp [A_c]; linarith
        have hsq_le : Real.sqrt (Real.log (200 * (K₀ : ℝ) * ((K : ℝ) ^ 9) ^ n)) ≤
            Real.sqrt A_c * Real.sqrt (n : ℝ) :=
          (Real.sqrt_le_sqrt hlog_le).trans_eq (Real.sqrt_mul hA_pos.le _)
        have hsr_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
        have hdiv_eq : -(C_SS * (Real.sqrt A_c * Real.sqrt (n : ℝ))) / (3 * (n : ℝ)) =
            -(C_SS * Real.sqrt A_c / 3) * (Real.sqrt (n : ℝ))⁻¹ := by
          have hsq_n : (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
            (Real.mul_self_sqrt hn_pos.le).symm
          calc -(C_SS * (Real.sqrt A_c * Real.sqrt (n : ℝ))) / (3 * (n : ℝ))
              = -(C_SS * (Real.sqrt A_c * Real.sqrt (n : ℝ))) /
                  (3 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ))) := by rw [← hsq_n]
            _ = -(C_SS * Real.sqrt A_c / 3) * (Real.sqrt (n : ℝ))⁻¹ := by field_simp [hsr_ne]
        rw [← hdiv_eq]
        have hnum_le := mul_le_mul_of_nonneg_left hsq_le hC_SS_pos.le
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      · filter_upwards [eventually_ge_atTop 1] with n _
        have hprod_nn := mul_nonneg hC_SS_pos.le
          (Real.sqrt_nonneg (Real.log (200 * (K₀ : ℝ) * ((K : ℝ) ^ 9) ^ n)))
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    have hcomp := Real.continuous_exp.continuousAt.tendsto.comp hexp_arg
    rw [Real.exp_zero] at hcomp
    refine hcomp.congr' ?_; filter_upwards [eventually_ge_atTop 1] with n _
    dsimp only [Function.comp_def]; rw [← Real.exp_mul]; congr 1; ring
  have htend_poly : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1) ^ D) ^ (1 / (3 * (n : ℝ))))
      atTop (𝓝 1) := by
    have h1 := (Real.continuousAt_rpow_const 1 ((D : ℝ) / 3) (Or.inl one_ne_zero)).tendsto.comp
      tendsto_add_one_rpow_inv
    rw [Real.one_rpow] at h1; refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [Function.comp_def]
    rw [← Real.rpow_mul (by positivity), ← Real.rpow_natCast ((n : ℝ) + 1) D,
      ← Real.rpow_mul (by positivity)]; congr 1; field_simp [hn_ne]
  have htend_loss : Tendsto loss atTop (𝓝 1) := by
    have h := (htend_c0.mul htend_exp).div htend_poly one_ne_zero
    simp only [mul_one, div_one] at h; refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    dsimp only [loss, Pi.div_apply]; rw [Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow hc₀_pos.le (Real.exp_pos _).le]
  have hdist_ev : ∀ᶠ n : ℕ in atTop, P.IsDist (α_seq n) :=
    (eventually_ge_atTop 1).mono fun n hn ↦ (hseq n hn).1
  have hclose_ev : ∀ᶠ n : ℕ in atTop, ∀ t ∈ P.support, |α t - α_seq n t| < 1 / (n : ℝ) :=
    (eventually_ge_atTop 1).mono fun n hn ↦ (hseq n hn).2.2.2.2.1
  have hzero_ev : ∀ᶠ n : ℕ in atTop, ∀ t ∈ P.support, α t = 0 → α_seq n t = 0 :=
    (eventually_ge_atTop 1).mono fun n hn ↦ (hseq n hn).2.2.2.2.2
  have htend_obj : Tendsto obj atTop
      (𝓝 (P.alphaV V α * P.alphaB α * Real.sqrt (P.alphaN α / P.maxBetaN α))) :=
    ((P.tendsto_alphaV_of_approx V hV_nn hα α_seq hdist_ev hclose_ev hzero_ev).mul
      (P.tendsto_alphaB_of_approx hα α_seq hdist_ev hclose_ev)).mul
      (Real.continuous_sqrt.continuousAt.tendsto.comp
        ((P.tendsto_alphaN_of_approx hα α_seq hdist_ev hclose_ev).div
          (P.tendsto_maxBetaN_of_approx hα α_seq hdist_ev hclose_ev hzero_ev)
          (P.maxBetaN_pos hα).ne'))
  have htend_prod := htend_loss.mul htend_obj; rw [one_mul] at htend_prod
  exact le_of_tendsto htend_prod (eventually_atTop.mpr ⟨1, hstep_root⟩)

end Papers.arxiv_2010_05846
