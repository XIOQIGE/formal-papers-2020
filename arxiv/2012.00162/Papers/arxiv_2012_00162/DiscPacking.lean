module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
David Hruška, "A note on directional Lipschitz continuity in the Euclidean plane",
arXiv:2012.00162 (v1), https://arxiv.org/abs/2012.00162 (Real Anal. Exchange 46(2): 441-450, 2021,
DOI 10.14321/realanalexch.46.2.0441). Original paper copyright (c) 2020 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Dense Non-Touching Disc Packings in Open Planar Domains

This module formalizes Step 1 of the proof of Theorem 2 (`\label{thm2}`) in Hruška's note
(`arXiv:2012.00162v1`): for every nonempty open subset $G \subseteq \mathbb{R}^2$, we construct a
countable family $\mathcal{S}(G) = \{B_i : i \in \mathbb{N}\}$ of open discs contained in $G$
whose closures are pairwise disjoint, whose union is dense in $G$, whose radii decay
exponentially ($r_i \le \min(1, \tfrac{1}{2}\mathrm{diam}\,G) / 4^{i+1}$), whose enlarged closed
discs $\mathcal{E}(G) = \{\overline{2^{i+1} * B_i} : i \in \mathbb{N}\}$ have finite total
Lebesgue measure, and which cover strictly less than half the area of any open disc $B$.

## Main declarations

- `Papers.arxiv_2012_00162.DiscSystem`: a bundled countable family of open discs
  `{B(center i, radius i) : i ∈ ℕ}` inside a nonempty open set `G ⊆ ℝ²`.
- `Papers.arxiv_2012_00162.exists_discSystem`: existence of `DiscSystem G` for every nonempty open
  `G ⊆ ℝ²`.
- `Papers.arxiv_2012_00162.DiscSystem.enlargedBall`: enlarged closed disc
  $\overline{2^{i+1} * B_i}$.
- `Papers.arxiv_2012_00162.DiscSystem.tsum_volume_enlargedBall_lt_top`: finiteness of
  $\sum_i |\overline{2^{i+1} * B_i}|$ (`\label{finite_measure}`).
- `Papers.arxiv_2012_00162.DiscSystem.volume_iUnion_ball_le_half`,
  `DiscSystem.volume_diff_iUnion_pos`: area bound $|\bigcup \mathcal{S}(B)| \le
  \tfrac{1}{2}|B|$ and positivity of $|B \setminus \bigcup \mathcal{S}(B)|$
  (`\label{small_measure}`, `\label{small_measure_cor}`).
- `Papers.arxiv_2012_00162.DiscSystem.exists_ball_subset_ball`: for every
  $x \in G \setminus \bigcup \mathcal{S}(G)$ and $\varepsilon > 0$, some disc of $\mathcal{S}(G)$
  is contained in $B(x, \varepsilon)$.

## Source correspondence

- Source file: `main.tex` (`arXiv:2012.00162v1`):
  - Step 1 of Theorem `\label{thm2}` (`\label{prvni_polomer}`–`\label{small_measure_cor}`).
-/

public section

noncomputable section

open Filter Metric Set Topology MeasureTheory
open scoped ENNReal

namespace Papers.arxiv_2012_00162

/-- A countable system of open discs `B(center i, radius i)` packed densely inside an open set
`G ⊆ ℝ²` with non-touching closures and rapid radius decay. -/
@[ext]
structure DiscSystem (G : Set (EuclideanSpace ℝ (Fin 2))) where
  /-- Centers of the discs in `𝒮(G)`. -/
  center : ℕ → EuclideanSpace ℝ (Fin 2)
  /-- Positive radii of the discs in `𝒮(G)`. -/
  radius : ℕ → ℝ
  /-- Every disc radius is strictly positive. -/
  radius_pos : ∀ i, 0 < radius i
  /-- Every closed disc is contained in `G`. -/
  closedBall_subset : ∀ i, closedBall (center i) (radius i) ⊆ G
  /-- Distinct closed discs are pairwise disjoint (the open discs do not touch). -/
  pairwise_disjoint_closed : Pairwise fun i j ↦
    Disjoint (closedBall (center i) (radius i)) (closedBall (center j) (radius j))
  /-- The union of the open discs is dense in `G`. -/
  dense_union : G ⊆ closure (⋃ i, ball (center i) (radius i))
  /-- Exponential radius bound `radius i ≤ 1 / 4 ^ (i + 1)`. -/
  radius_le_pow : ∀ i, radius i ≤ (1 : ℝ) / 4 ^ (i + 1)
  /-- When `G ⊆ ball c R` (`R > 0`), `radius i ≤ R / 4 ^ (i + 1)`. -/
  radius_le_of_subset_ball : ∀ (c : EuclideanSpace ℝ (Fin 2)) (R : ℝ), 0 < R →
    G ⊆ ball c R → ∀ i, radius i ≤ R / 4 ^ (i + 1)

/-- Auxiliary recursive state for constructing `DiscSystem G`: the first `k` centers and radii. -/
private structure DiscPrefix (G : Set (EuclideanSpace ℝ (Fin 2))) (k : ℕ) where
  c : Fin k → EuclideanSpace ℝ (Fin 2)
  r : Fin k → ℝ
  hr_pos : ∀ i, 0 < r i
  hsub : ∀ i, closedBall (c i) (r i) ⊆ G
  hdisj : Pairwise fun i j ↦ Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j))
  hr_pow : ∀ i, r i ≤ (1 : ℝ) / 4 ^ ((i : ℕ) + 1)
  hr_ball : ∀ (x₀ : EuclideanSpace ℝ (Fin 2)) (R : ℝ), 0 < R → G ⊆ ball x₀ R →
    ∀ i, r i ≤ R / 4 ^ ((i : ℕ) + 1)

/-- In a connected unbounded space `ℝ²`, a finite union `K` of closed balls inside a nonempty open
set `G` cannot cover `G`; hence any dense sequence in `G` has a term outside `K`. -/
private lemma exists_notMem_iUnion_closedBall {G : Set (EuclideanSpace ℝ (Fin 2))}
    (hG_open : IsOpen G) (hG_ne : G.Nonempty)
    {seq : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hseq_dense : G ⊆ closure (range seq))
    {k : ℕ} (p : DiscPrefix G k) :
    ∃ n : ℕ, seq n ∉ ⋃ i : Fin k, closedBall (p.c i) (p.r i) := by
  set K : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ i : Fin k, closedBall (p.c i) (p.r i)
  have hK_closed : IsClosed K := isClosed_iUnion_of_finite fun _ ↦ isClosed_closedBall
  have hK_sub : K ⊆ G := iUnion_subset p.hsub
  have hK_bdd : Bornology.IsBounded K :=
    Bornology.isBounded_iUnion.2 fun _ ↦ isBounded_closedBall
  have hG_diff_ne : (G \ K).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, sdiff_eq_empty] at hemp
    have hEq : G = K := subset_antisymm hemp hK_sub
    have hclopen : IsClopen G := ⟨hEq ▸ hK_closed, hG_open⟩
    rcases isClopen_iff.1 hclopen with hG0 | hGuniv
    · exact hG_ne.ne_empty hG0
    · rw [hGuniv] at hEq
      have huniv_bdd : Bornology.IsBounded (univ : Set (EuclideanSpace ℝ (Fin 2))) :=
        hEq ▸ hK_bdd
      rcases huniv_bdd.subset_closedBall 0 with ⟨R, hR⟩
      let pt : EuclideanSpace ℝ (Fin 2) := (|R| + 1) • EuclideanSpace.single 0 1
      have hpt : pt ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) R := hR (mem_univ pt)
      have hnorm_e0 : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
        simp
      rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity), hnorm_e0, mul_one] at hpt
      linarith [le_abs_self R]
  have hopen_diff : IsOpen (G \ K) := hG_open.sdiff hK_closed
  rcases hG_diff_ne with ⟨x, hxG, hxnotK⟩
  have hx_cl : x ∈ closure (range seq) := hseq_dense hxG
  obtain ⟨_, hn, n, rfl⟩ := (_root_.mem_closure_iff.1 hx_cl) (G \ K) hopen_diff ⟨hxG, hxnotK⟩
  exact ⟨n, hn.2⟩

/-- Effective radius scale `min 1 (diam G / 2)` for bounded `G`, and `1` for unbounded `G`. -/
private def scaleBound (G : Set (EuclideanSpace ℝ (Fin 2))) : ℝ := by
  classical
  exact if Bornology.IsBounded G then min 1 (Metric.diam G / 2) else 1

private lemma scaleBound_pos {G : Set (EuclideanSpace ℝ (Fin 2))}
    (hG_open : IsOpen G) (hG_ne : G.Nonempty) : 0 < scaleBound G := by
  classical
  unfold scaleBound
  split_ifs with hbdd
  · refine lt_min zero_lt_one (half_pos ?_)
    rcases hG_ne with ⟨x, hx⟩
    rcases Metric.isOpen_iff.1 hG_open x hx with ⟨ρ, hρ, hball⟩
    let y : EuclideanSpace ℝ (Fin 2) := x + (ρ / 2) • EuclideanSpace.single 0 1
    have hnorm_e0 : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      simp
    have hyG : y ∈ G := by
      apply hball
      rw [mem_ball, dist_eq_norm]
      have : y - x = (ρ / 2) • EuclideanSpace.single 0 1 := by simp [y]
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hρ), hnorm_e0, mul_one]
      exact half_lt_self hρ
    have hdist : dist x y = ρ / 2 := by
      rw [dist_comm, dist_eq_norm]
      have : y - x = (ρ / 2) • EuclideanSpace.single 0 1 := by simp [y]
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hρ), hnorm_e0, mul_one]
    have hle := Metric.dist_le_diam_of_mem hbdd hx hyG
    linarith [half_pos hρ]
  · exact zero_lt_one

private lemma scaleBound_le_one (G : Set (EuclideanSpace ℝ (Fin 2))) :
    scaleBound G ≤ 1 := by
  classical
  unfold scaleBound
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

private lemma scaleBound_le_of_subset_ball {G : Set (EuclideanSpace ℝ (Fin 2))}
    {c : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (hR : 0 < R) (hsub : G ⊆ ball c R) :
    scaleBound G ≤ R := by
  classical
  have hbdd : Bornology.IsBounded G := isBounded_ball.subset hsub
  unfold scaleBound
  rw [ite_eq_left hbdd]
  refine (min_le_right _ _).trans ?_
  have hdiam : Metric.diam G ≤ 2 * R := by
    calc
      Metric.diam G ≤ Metric.diam (ball c R) := Metric.diam_mono hsub isBounded_ball
      _ ≤ 2 * R := Metric.diam_ball hR.le
  linarith

/-- One inductive step extending a `DiscPrefix G k` to `DiscPrefix G (k + 1)` by choosing the
smallest index `n` with `seq n ∉ ⋃ i, closedBall (p.c i) (p.r i)`. -/
private def extendDiscPrefix {G : Set (EuclideanSpace ℝ (Fin 2))}
    (hG_open : IsOpen G) (hG_ne : G.Nonempty)
    {seq : ℕ → EuclideanSpace ℝ (Fin 2)} (hseq_mem : ∀ n, seq n ∈ G)
    (hseq_dense : G ⊆ closure (range seq))
    {k : ℕ} (p : DiscPrefix G k) : DiscPrefix G (k + 1) := by
  classical
  have hex := exists_notMem_iUnion_closedBall hG_open hG_ne hseq_dense p
  let n : ℕ := Nat.find hex
  have hn_not : seq n ∉ ⋃ i : Fin k, closedBall (p.c i) (p.r i) := Nat.find_spec hex
  have hn_memG : seq n ∈ G := hseq_mem n
  set K : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ i : Fin k, closedBall (p.c i) (p.r i)
  have hopen_diff : IsOpen (G \ K) :=
    hG_open.sdiff (isClosed_iUnion_of_finite fun _ ↦ isClosed_closedBall)
  have hρ_ex : ∃ ρ : ℝ, 0 < ρ ∧ ball (seq n) ρ ⊆ G \ K :=
    Metric.isOpen_iff.1 hopen_diff (seq n) ⟨hn_memG, hn_not⟩
  let ρ : ℝ := Classical.choose hρ_ex
  have hρ_pos : 0 < ρ := (Classical.choose_spec hρ_ex).1
  have hρ_sub : ball (seq n) ρ ⊆ G \ K := (Classical.choose_spec hρ_ex).2
  let rNew : ℝ := min (scaleBound G / 4 ^ (k + 1)) (ρ / 2)
  have hrNew_pos : 0 < rNew :=
    lt_min (div_pos (scaleBound_pos hG_open hG_ne) (by positivity)) (half_pos hρ_pos)
  have hrNew_lt_ρ : rNew < ρ :=
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self hρ_pos)
  have hcb_sub_ball : closedBall (seq n) rNew ⊆ ball (seq n) ρ :=
    closedBall_subset_ball hrNew_lt_ρ
  have hcb_sub_G : closedBall (seq n) rNew ⊆ G :=
    hcb_sub_ball.trans (hρ_sub.trans sdiff_subset)
  have hcb_disj_K : Disjoint (closedBall (seq n) rNew) K := by
    rw [Set.disjoint_left]
    intro z hz hzK
    exact (hρ_sub (hcb_sub_ball hz)).2 hzK
  refine
    { c := Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin 2)) p.c (seq n)
      r := Fin.snoc (α := fun _ ↦ ℝ) p.r rNew
      hr_pos := fun i ↦
        Fin.lastCases (by simpa using hrNew_pos) (fun j ↦ by simpa using p.hr_pos j) i
      hsub := fun i ↦
        Fin.lastCases (by simpa using hcb_sub_G) (fun j ↦ by simpa using p.hsub j) i
      hdisj := ?_
      hr_pow := fun i ↦ Fin.lastCases ?_ ?_ i
      hr_ball := fun x₀ R hR hsubB i ↦ Fin.lastCases ?_ ?_ i }
  · intro i j
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · refine Fin.lastCases (fun h ↦ (h rfl).elim) (fun j' _ ↦ ?_) j
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
      exact hcb_disj_K.mono_right (subset_iUnion (fun l : Fin k ↦ closedBall (p.c l) (p.r l)) j')
    · refine Fin.lastCases (fun _ ↦ ?_) (fun j' hij' ↦ ?_) j
      · simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exact (hcb_disj_K.mono_right
          (subset_iUnion (fun l : Fin k ↦ closedBall (p.c l) (p.r l)) i')).symm
      · simp only [Fin.snoc_castSucc]
        exact p.hdisj (fun h ↦ hij' (congrArg Fin.castSucc h))
  · simp only [Fin.snoc_last, Fin.val_last]
    refine (min_le_left _ _).trans ?_
    exact div_le_div_of_nonneg_right (scaleBound_le_one G) (by positivity)
  · intro i'
    simpa [Fin.snoc_castSucc, Fin.val_castSucc] using p.hr_pow i'
  · simp only [Fin.snoc_last, Fin.val_last]
    refine (min_le_left _ _).trans ?_
    exact div_le_div_of_nonneg_right (scaleBound_le_of_subset_ball hR hsubB) (by positivity)
  · intro i'
    simpa [Fin.snoc_castSucc, Fin.val_castSucc] using p.hr_ball x₀ R hR hsubB i'

/-- For any nonempty open set `G ⊆ ℝ²`, there exists a `DiscSystem G`. -/
theorem exists_discSystem {G : Set (EuclideanSpace ℝ (Fin 2))}
    (hG_open : IsOpen G) (hG_ne : G.Nonempty) : Nonempty (DiscSystem G) := by
  classical
  have : Nonempty G := hG_ne.to_subtype
  obtain ⟨seqSub, hseqSub_dense⟩ := TopologicalSpace.exists_dense_seq G
  let seq : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ (seqSub n).val
  have hseq_mem : ∀ n, seq n ∈ G := fun n ↦ (seqSub n).property
  have hseq_dense : G ⊆ closure (range seq) := by
    intro x hx
    rw [_root_.mem_closure_iff]
    intro U hU hxU
    have hU_sub : IsOpen (((↑) : G → EuclideanSpace ℝ (Fin 2)) ⁻¹' U) :=
      hU.preimage continuous_subtype_val
    have hne : (((↑) : G → EuclideanSpace ℝ (Fin 2)) ⁻¹' U).Nonempty := ⟨⟨x, hx⟩, hxU⟩
    obtain ⟨y, hyU, n, rfl⟩ := hseqSub_dense.inter_open_nonempty _ hU_sub hne
    exact ⟨seq n, hyU, ⟨n, rfl⟩⟩
  let emptyPref : DiscPrefix G 0 :=
    { c := Fin.elim0
      r := Fin.elim0
      hr_pos := fun i ↦ i.elim0
      hsub := fun i ↦ i.elim0
      hdisj := fun i ↦ i.elim0
      hr_pow := fun i ↦ i.elim0
      hr_ball := fun _ _ _ _ i ↦ i.elim0 }
  let pref : ∀ k : ℕ, DiscPrefix G k := fun k ↦
    Nat.rec emptyPref (fun _ p ↦ extendDiscPrefix hG_open hG_ne hseq_mem hseq_dense p) k
  have hpref_c_succ : ∀ k (i : Fin k),
      (pref (k + 1)).c i.castSucc = (pref k).c i := by
    intro k i
    change Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin 2)) (pref k).c _ i.castSucc = (pref k).c i
    exact Fin.snoc_castSucc _ _ i
  have hpref_r_succ : ∀ k (i : Fin k),
      (pref (k + 1)).r i.castSucc = (pref k).r i := by
    intro k i
    change Fin.snoc (α := fun _ ↦ ℝ) (pref k).r _ i.castSucc = (pref k).r i
    exact Fin.snoc_castSucc _ _ i
  have hpref_c_le : ∀ {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (i : Fin k₁),
      (pref k₂).c (Fin.castLE h i) = (pref k₁).c i := by
    intro k₁ k₂ h
    induction h with
    | refl => intro i; rfl
    | @step m hm ih =>
      intro i
      have hcast : Fin.castLE (Nat.le_succ_of_le hm) i = (Fin.castLE hm i).castSucc := rfl
      rw [hcast, hpref_c_succ, ih]
  have hpref_r_le : ∀ {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (i : Fin k₁),
      (pref k₂).r (Fin.castLE h i) = (pref k₁).r i := by
    intro k₁ k₂ h
    induction h with
    | refl => intro i; rfl
    | @step m hm ih =>
      intro i
      have hcast : Fin.castLE (Nat.le_succ_of_le hm) i = (Fin.castLE hm i).castSucc := rfl
      rw [hcast, hpref_r_succ, ih]
  let center : ℕ → EuclideanSpace ℝ (Fin 2) := fun i ↦ (pref (i + 1)).c (Fin.last i)
  let radius : ℕ → ℝ := fun i ↦ (pref (i + 1)).r (Fin.last i)
  have hcenter_eq : ∀ {k : ℕ} (i : Fin k), (pref k).c i = center i := by
    intro k i
    have hi : (i : ℕ) + 1 ≤ k := i.isLt
    have h1 := hpref_c_le hi (Fin.last (i : ℕ))
    have hfin : Fin.castLE hi (Fin.last (i : ℕ)) = i := Fin.ext rfl
    rw [hfin] at h1
    exact h1
  have hradius_eq : ∀ {k : ℕ} (i : Fin k), (pref k).r i = radius i := by
    intro k i
    have hi : (i : ℕ) + 1 ≤ k := i.isLt
    have h1 := hpref_r_le hi (Fin.last (i : ℕ))
    have hfin : Fin.castLE hi (Fin.last (i : ℕ)) = i := Fin.ext rfl
    rw [hfin] at h1
    exact h1
  have hseq_covered : ∀ m : ℕ, seq m ∈ ⋃ i : ℕ, closedBall (center i) (radius i) := by
    intro m
    by_contra hnot
    have hnot_k : ∀ k : ℕ, seq m ∉ ⋃ i : Fin k, closedBall ((pref k).c i) ((pref k).r i) := by
      intro k hmem
      apply hnot
      rw [mem_iUnion] at hmem ⊢
      rcases hmem with ⟨i, hi⟩
      rw [hcenter_eq i, hradius_eq i] at hi
      exact ⟨(i : ℕ), hi⟩
    let idx : ℕ → ℕ := fun k ↦
      Nat.find (exists_notMem_iUnion_closedBall hG_open hG_ne hseq_dense (pref k))
    have hidx_le : ∀ k : ℕ, idx k ≤ m := fun k ↦ Nat.find_min' _ (hnot_k k)
    have hcenter_idx : ∀ k : ℕ, center k = seq (idx k) := by
      intro k
      change Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin 2)) (pref k).c (seq (idx k))
        (Fin.last k) = seq (idx k)
      exact Fin.snoc_last _ _
    have hidx_inj : Function.Injective idx := by
      intro j k hjk
      by_contra hne
      wlog hlt : j < k generalizing j k
      · exact this hjk.symm (Ne.symm hne) (by omega)
      have hspec : seq (idx k) ∉ ⋃ i : Fin k, closedBall ((pref k).c i) ((pref k).r i) :=
        Nat.find_spec (exists_notMem_iUnion_closedBall hG_open hG_ne hseq_dense (pref k))
      apply hspec
      rw [mem_iUnion]
      refine ⟨⟨j, hlt⟩, ?_⟩
      rw [hcenter_eq ⟨j, hlt⟩, hradius_eq ⟨j, hlt⟩, ← hjk, ← hcenter_idx j]
      exact mem_closedBall_self ((pref (j + 1)).hr_pos (Fin.last j)).le
    let fFin : Fin (m + 2) → Fin (m + 1) := fun k ↦ ⟨idx k, Nat.lt_succ_of_le (hidx_le k)⟩
    have hfFin_inj : Function.Injective fFin := fun a b hab ↦
      Fin.ext (hidx_inj (congrArg Fin.val hab))
    have hcard := Fintype.card_le_of_injective fFin hfFin_inj
    simp at hcard
  have hdense_union : G ⊆ closure (⋃ i, ball (center i) (radius i)) := by
    refine hseq_dense.trans (closure_minimal ?_ isClosed_closure)
    rintro _ ⟨m, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hseq_covered m)
    have hri : 0 < radius i := (pref (i + 1)).hr_pos (Fin.last i)
    have hcl_ball : closedBall (center i) (radius i) = closure (ball (center i) (radius i)) :=
      (closure_ball (center i) hri.ne').symm
    rw [hcl_ball] at hi
    exact closure_mono (subset_iUnion (fun j ↦ ball (center j) (radius j)) i) hi
  refine ⟨⟨center, radius,
    fun i ↦ (pref (i + 1)).hr_pos (Fin.last i),
    fun i ↦ (pref (i + 1)).hsub (Fin.last i),
    ?_,
    hdense_union,
    fun i ↦ (pref (i + 1)).hr_pow (Fin.last i),
    fun x₀ R hR hsubB i ↦ (pref (i + 1)).hr_ball x₀ R hR hsubB (Fin.last i)⟩⟩
  intro i j hij
  let k : ℕ := max i j + 1
  have hi : i < k := by omega
  have hj : j < k := by omega
  have hneFin : (⟨i, hi⟩ : Fin k) ≠ ⟨j, hj⟩ := fun h ↦ hij (congrArg Fin.val h)
  have hd : Disjoint (closedBall ((pref k).c ⟨i, hi⟩) ((pref k).r ⟨i, hi⟩))
      (closedBall ((pref k).c ⟨j, hj⟩) ((pref k).r ⟨j, hj⟩)) :=
    (pref k).hdisj hneFin
  rwa [hcenter_eq ⟨i, hi⟩, hradius_eq ⟨i, hi⟩, hcenter_eq ⟨j, hj⟩, hradius_eq ⟨j, hj⟩] at hd

/-- Enlarged closed discs `ℰ(G)_i = closedBall (center i) (2 ^ (i + 1) * radius i)`. -/
def DiscSystem.enlargedBall {G : Set (EuclideanSpace ℝ (Fin 2))} (S : DiscSystem G) (i : ℕ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  closedBall (S.center i) (2 ^ (i + 1) * S.radius i)

/-- Defining formula for `Papers.arxiv_2012_00162.DiscSystem.enlargedBall`. -/
theorem DiscSystem.enlargedBall_def {G : Set (EuclideanSpace ℝ (Fin 2))} (S : DiscSystem G)
    (i : ℕ) :
    S.enlargedBall i = closedBall (S.center i) (2 ^ (i + 1) * S.radius i) :=
  (rfl)

/-- The sum of the Lebesgue measures of the enlarged closed discs in `ℰ(G)` is finite. -/
theorem DiscSystem.tsum_volume_enlargedBall_lt_top {G : Set (EuclideanSpace ℝ (Fin 2))}
    (S : DiscSystem G) :
    ∑' i : ℕ, volume (S.enlargedBall i) < ∞ := by
  have hle : ∀ i : ℕ, volume (S.enlargedBall i) ≤
      ENNReal.ofReal Real.pi * ((1 / 4 : ℝ≥0∞) ^ (i + 1)) := by
    intro i
    rw [DiscSystem.enlargedBall_def, EuclideanSpace.volume_closedBall_fin_two]
    have hr_le : 2 ^ (i + 1) * S.radius i ≤ (1 / 2 : ℝ) ^ (i + 1) := by
      have h1 := S.radius_le_pow i
      have h2 : (2 : ℝ) ^ (i + 1) * ((1 : ℝ) / 4 ^ (i + 1)) = (1 / 2 : ℝ) ^ (i + 1) := by
        rw [div_pow, one_pow, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
        field_simp
      calc
        2 ^ (i + 1) * S.radius i ≤ 2 ^ (i + 1) * ((1 : ℝ) / 4 ^ (i + 1)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (1 / 2 : ℝ) ^ (i + 1) := h2
    have hpow_le : ENNReal.ofReal (2 ^ (i + 1) * S.radius i) ^ 2 ≤ (1 / 4 : ℝ≥0∞) ^ (i + 1) := by
      have h12_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (i + 1) := by positivity
      have h14_nn : (0 : ℝ) ≤ (1 / 4 : ℝ) := by norm_num
      calc
        ENNReal.ofReal (2 ^ (i + 1) * S.radius i) ^ 2
          ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (i + 1)) ^ 2 := by gcongr
        _ = ENNReal.ofReal (((1 / 2 : ℝ) ^ (i + 1)) ^ 2) := (ENNReal.ofReal_pow h12_nn 2).symm
        _ = ENNReal.ofReal ((1 / 4 : ℝ) ^ (i + 1)) := by
            congr 1
            rw [← pow_mul, mul_comm, pow_mul]
            norm_num
        _ = (ENNReal.ofReal (1 / 4 : ℝ)) ^ (i + 1) := ENNReal.ofReal_pow h14_nn (i + 1)
        _ = (1 / 4 : ℝ≥0∞) ^ (i + 1) := by
            congr 1
            rw [ENNReal.ofReal_div_of_pos (by norm_num)]
            simp
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hpow_le zero_le
  have h14_lt1 : (1 / 4 : ℝ≥0∞) < 1 := by
    rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  have hsum_le : ∑' i : ℕ, volume (S.enlargedBall i) ≤
      ENNReal.ofReal Real.pi * ∑' i : ℕ, (1 / 4 : ℝ≥0∞) ^ i := by
    calc
      ∑' i : ℕ, volume (S.enlargedBall i)
        ≤ ∑' i : ℕ, (ENNReal.ofReal Real.pi * (1 / 4 : ℝ≥0∞) ^ (i + 1)) :=
          tsum_le_tsum hle
      _ = ENNReal.ofReal Real.pi * ∑' i : ℕ, (1 / 4 : ℝ≥0∞) ^ (i + 1) :=
          ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal Real.pi * ∑' i : ℕ, (1 / 4 : ℝ≥0∞) ^ i := by
          refine mul_le_mul_of_nonneg_left (tsum_le_tsum fun i ↦ ?_) zero_le
          exact pow_le_pow_right_of_le_one' h14_lt1.le (Nat.le_succ i)
  have hgeom : ∑' i : ℕ, (1 / 4 : ℝ≥0∞) ^ i < ∞ := by
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_lt_top.2 (tsub_pos_of_lt h14_lt1)
  exact hsum_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgeom)

/-- For an open disc `B = ball c R` (`R > 0`), the union of `𝒮(B)` has measure at most half the
measure of `B`. -/
theorem DiscSystem.volume_iUnion_ball_le_half {c : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (hR : 0 < R)
    (S : DiscSystem (ball c R)) :
    volume (⋃ i : ℕ, ball (S.center i) (S.radius i)) ≤ (1 / 2 : ℝ≥0∞) * volume (ball c R) := by
  have hstep : ∀ i : ℕ, volume (ball (S.center i) (S.radius i)) ≤
      (1 / 16 : ℝ≥0∞) ^ (i + 1) * volume (ball c R) := by
    intro i
    rw [EuclideanSpace.volume_ball_fin_two, EuclideanSpace.volume_ball_fin_two]
    have hr_le := S.radius_le_of_subset_ball c R hR subset_rfl i
    have hpow : ENNReal.ofReal (S.radius i) ^ 2 ≤
        (1 / 16 : ℝ≥0∞) ^ (i + 1) * ENNReal.ofReal R ^ 2 := by
      have hdiv_nn : (0 : ℝ) ≤ R / 4 ^ (i + 1) := by positivity
      have h16_nn : (0 : ℝ) ≤ (1 / 16 : ℝ) := by norm_num
      calc
        ENNReal.ofReal (S.radius i) ^ 2
          ≤ ENNReal.ofReal (R / 4 ^ (i + 1)) ^ 2 := by gcongr
        _ = ENNReal.ofReal ((R / 4 ^ (i + 1)) ^ 2) := (ENNReal.ofReal_pow hdiv_nn 2).symm
        _ = ENNReal.ofReal ((1 / 16 : ℝ) ^ (i + 1) * R ^ 2) := by
            congr 1
            rw [div_pow, div_pow, one_pow, ← pow_mul, mul_comm (i + 1) 2, pow_mul]
            norm_num
            ring
        _ = ENNReal.ofReal ((1 / 16 : ℝ) ^ (i + 1)) * ENNReal.ofReal (R ^ 2) :=
            ENNReal.ofReal_mul (by positivity)
        _ = (1 / 16 : ℝ≥0∞) ^ (i + 1) * ENNReal.ofReal R ^ 2 := by
            rw [ENNReal.ofReal_pow h16_nn (i + 1), ENNReal.ofReal_pow hR.le 2,
              ENNReal.ofReal_div_of_pos (by norm_num)]
            simp
    calc
      ENNReal.ofReal (S.radius i) ^ 2 * ENNReal.ofReal Real.pi
        ≤ ((1 / 16 : ℝ≥0∞) ^ (i + 1) * ENNReal.ofReal R ^ 2) * ENNReal.ofReal Real.pi :=
          mul_le_mul_of_nonneg_right hpow zero_le
      _ = (1 / 16 : ℝ≥0∞) ^ (i + 1) * (ENNReal.ofReal R ^ 2 * ENNReal.ofReal Real.pi) :=
          mul_assoc _ _ _
  have hsum : ∑' i : ℕ, (1 / 16 : ℝ≥0∞) ^ (i + 1) ≤ (1 / 2 : ℝ≥0∞) := by
    have hfac : (∑' i : ℕ, (1 / 16 : ℝ≥0∞) ^ (i + 1)) =
        (1 / 16 : ℝ≥0∞) * ∑' i : ℕ, (1 / 16 : ℝ≥0∞) ^ i := by
      simp_rw [pow_succ']
      exact ENNReal.tsum_mul_left
    rw [hfac, ENNReal.tsum_geometric]
    have h1 : (1 - (1 / 16 : ℝ≥0∞)) = 15 / 16 := by
      refine ENNReal.sub_eq_of_eq_add (by finiteness) ?_
      rw [← ENNReal.add_div, show (15 : ℝ≥0∞) + 1 = 16 by norm_num,
        ENNReal.div_self (by norm_num) (by norm_num)]
    rw [h1, ENNReal.inv_div (Or.inr (by norm_num)) (Or.inr (by norm_num))]
    have hmul : (1 / 16 : ℝ≥0∞) * (16 / 15 : ℝ≥0∞) = 1 / 15 := by
      rw [one_div, div_eq_mul_inv, ← mul_assoc,
        ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul, one_div]
    rw [hmul]
    exact ENNReal.div_le_div_left (by norm_num) 1
  calc
    volume (⋃ i : ℕ, ball (S.center i) (S.radius i))
      ≤ ∑' i : ℕ, volume (ball (S.center i) (S.radius i)) := measure_iUnion_le _
    _ ≤ ∑' i : ℕ, ((1 / 16 : ℝ≥0∞) ^ (i + 1) * volume (ball c R)) :=
        tsum_le_tsum hstep
    _ = (∑' i : ℕ, (1 / 16 : ℝ≥0∞) ^ (i + 1)) * volume (ball c R) :=
        ENNReal.tsum_mul_right
    _ ≤ (1 / 2 : ℝ≥0∞) * volume (ball c R) := mul_le_mul_of_nonneg_right hsum zero_le

/-- For an open disc `B = ball c R` (`R > 0`), `B \ ⋃ 𝒮(B)` has strictly positive measure. -/
theorem DiscSystem.volume_diff_iUnion_pos {c : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (hR : 0 < R)
    (S : DiscSystem (ball c R)) :
    0 < volume (ball c R \ ⋃ i : ℕ, ball (S.center i) (S.radius i)) := by
  have hsub : (⋃ i : ℕ, ball (S.center i) (S.radius i)) ⊆ ball c R :=
    iUnion_subset fun i ↦ ball_subset_closedBall.trans (S.closedBall_subset i)
  have hmeas : MeasurableSet (⋃ i : ℕ, ball (S.center i) (S.radius i)) :=
    MeasurableSet.iUnion fun _ ↦ measurableSet_ball
  have hfin : volume (⋃ i : ℕ, ball (S.center i) (S.radius i)) ≠ ∞ :=
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hsub)
  rw [measure_sdiff hsub hmeas.nullMeasurableSet hfin]
  have hvol_pos : 0 < volume (ball c R) := by
    rw [EuclideanSpace.volume_ball_fin_two]
    exact ENNReal.mul_pos (pow_ne_zero 2 (ENNReal.ofReal_pos.2 hR).ne')
      (ENNReal.ofReal_pos.2 Real.pi_pos).ne'
  have hhalf_lt1 : (1 / 2 : ℝ≥0∞) < 1 := by
    rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  have hhalf_lt : (1 / 2 : ℝ≥0∞) * volume (ball c R) < volume (ball c R) := by
    calc
      (1 / 2 : ℝ≥0∞) * volume (ball c R) = volume (ball c R) * (1 / 2 : ℝ≥0∞) := mul_comm _ _
      _ < volume (ball c R) * 1 :=
        ENNReal.mul_lt_mul_right hvol_pos.ne' measure_ball_lt_top.ne hhalf_lt1
      _ = volume (ball c R) := mul_one _
  exact tsub_pos_of_lt ((S.volume_iUnion_ball_le_half hR).trans_lt hhalf_lt)

/-- For any `DiscSystem G`, any `x ∈ G \ ⋃ i, ball (S.center i) (S.radius i)`, and any `ε > 0`,
there exists an index `i` such that `ball (S.center i) (S.radius i) ⊆ ball x ε`. -/
theorem DiscSystem.exists_ball_subset_ball {G : Set (EuclideanSpace ℝ (Fin 2))}
    (hG_open : IsOpen G) (S : DiscSystem G)
    {x : EuclideanSpace ℝ (Fin 2)} (hxG : x ∈ G)
    (hx_not : x ∉ ⋃ i : ℕ, ball (S.center i) (S.radius i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ i : ℕ, ball (S.center i) (S.radius i) ⊆ ball x ε := by
  rcases Metric.isOpen_iff.1 hG_open x hxG with ⟨ρ, hρ, hρ_sub⟩
  let ε₁ : ℝ := min (ε / 2) ρ
  have hε₁_pos : 0 < ε₁ := lt_min (half_pos hε) hρ
  have hε₁_le : ε₁ ≤ ε / 2 := min_le_left _ _
  have hball_sub_G : ball x ε₁ ⊆ G := (ball_subset_ball (min_le_right _ _)).trans hρ_sub
  have htend : Tendsto (fun n : ℕ ↦ (1 : ℝ) / 4 ^ (n + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((1 / 4 : ℝ) ^ n)) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h2 : (fun n : ℕ ↦ (1 : ℝ) / 4 ^ (n + 1)) = fun n ↦ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ n := by
      ext n; rw [pow_succ', one_div, div_pow, one_pow]; ring
    rw [h2]
    simpa using h1.const_mul (1 / 4 : ℝ)
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend (ε / 4) (by positivity)
  have hrad_small : ∀ i ≥ N, 2 * S.radius i < ε / 2 := by
    intro i hi
    have h1 := hN i hi
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h1
    linarith [S.radius_le_pow i]
  have hopen_nonempty :
      (ball x ε₁ \ ⋃ i : Fin N, closedBall (S.center i) (S.radius i)).Nonempty := by
    by_cases hxF : ∃ i₀ : Fin N, x ∈ closedBall (S.center i₀) (S.radius i₀)
    · rcases hxF with ⟨i₀, hi₀_cb⟩
      have hi₀_not_ball : x ∉ ball (S.center i₀) (S.radius i₀) := fun hb ↦
        hx_not (mem_iUnion.2 ⟨i₀, hb⟩)
      have hdist_eq : ‖x - S.center i₀‖ = S.radius i₀ := by
        have hle : ‖x - S.center i₀‖ ≤ S.radius i₀ := by
          simpa [mem_closedBall, dist_eq_norm] using hi₀_cb
        have hge : S.radius i₀ ≤ ‖x - S.center i₀‖ := by
          simpa [mem_ball, dist_eq_norm, not_lt] using hi₀_not_ball
        linarith
      let K' : Set (EuclideanSpace ℝ (Fin 2)) :=
        ⋃ (j : Fin N) (_ : j ≠ i₀), closedBall (S.center j) (S.radius j)
      have hK'_closed : IsClosed K' :=
        isClosed_iUnion_of_finite fun _ ↦ isClosed_iUnion_of_finite fun _ ↦ isClosed_closedBall
      have hx_not_K' : x ∉ K' := by
        intro hmem
        simp only [K', mem_iUnion] at hmem
        rcases hmem with ⟨j, hjne, hjcb⟩
        have hne_nat : (j : ℕ) ≠ (i₀ : ℕ) := fun h ↦ hjne (Fin.ext h)
        exact Set.disjoint_left.1 (S.pairwise_disjoint_closed hne_nat) hjcb hi₀_cb
      rcases Metric.isOpen_iff.1 hK'_closed.isOpen_compl x hx_not_K' with ⟨η, hη, hη_sub⟩
      let t : ℝ := min (ε₁ / 2) (η / 2)
      have ht_pos : 0 < t := lt_min (half_pos hε₁_pos) (half_pos hη)
      have hr0_pos : 0 < S.radius i₀ := S.radius_pos i₀
      let v : EuclideanSpace ℝ (Fin 2) := (S.radius i₀)⁻¹ • (x - S.center i₀)
      have hv_norm : ‖v‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr0_pos), hdist_eq,
          inv_mul_cancel₀ hr0_pos.ne']
      let x' : EuclideanSpace ℝ (Fin 2) := x + t • v
      refine ⟨x', ?_, ?_⟩
      · rw [mem_ball, dist_eq_norm]
        have : x' - x = t • v := by simp [x']
        rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, hv_norm, mul_one]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₁_pos)
      · intro hmem
        rcases mem_iUnion.1 hmem with ⟨j, hj⟩
        by_cases hji : j = i₀
        · subst hji
          rw [mem_closedBall, dist_eq_norm] at hj
          have hvec : x' - S.center j = (1 + t * (S.radius j)⁻¹) • (x - S.center j) := by
            simp only [x', v, add_smul, one_smul, smul_smul]
            abel
          have hnorm_x' : ‖x' - S.center j‖ = S.radius j + t := by
            rw [hvec, norm_smul, Real.norm_eq_abs,
              abs_of_pos (by positivity : 0 < 1 + t * (S.radius j)⁻¹), hdist_eq]
            field_simp [hr0_pos.ne']
          linarith
        · have hx'_η : x' ∈ ball x η := by
            rw [mem_ball, dist_eq_norm]
            have : x' - x = t • v := by simp [x']
            rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, hv_norm, mul_one]
            exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hη)
          exact hη_sub hx'_η (mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨hji, hj⟩⟩)
    · push Not at hxF
      exact ⟨x, mem_ball_self hε₁_pos, by simpa only [mem_iUnion, not_exists] using hxF⟩
  set U : Set (EuclideanSpace ℝ (Fin 2)) :=
    ball x ε₁ \ ⋃ i : Fin N, closedBall (S.center i) (S.radius i)
  have hU_open : IsOpen U :=
    isOpen_ball.sdiff (isClosed_iUnion_of_finite fun _ ↦ isClosed_closedBall)
  rcases hopen_nonempty with ⟨y, hyU⟩
  have hyG : y ∈ G := hball_sub_G hyU.1
  have hy_cl : y ∈ closure (⋃ i : ℕ, ball (S.center i) (S.radius i)) := S.dense_union hyG
  obtain ⟨z, hzU, hz_union⟩ := (_root_.mem_closure_iff.1 hy_cl) U hU_open hyU
  rcases mem_iUnion.1 hz_union with ⟨i, hzi⟩
  have hiN : N ≤ i := by
    by_contra hlt
    push Not at hlt
    exact hzU.2 (mem_iUnion.2 ⟨⟨i, hlt⟩, ball_subset_closedBall hzi⟩)
  refine ⟨i, fun w hw ↦ ?_⟩
  rw [mem_ball, dist_eq_norm] at hw ⊢
  have hzx : ‖z - x‖ < ε₁ := by simpa [mem_ball, dist_eq_norm] using hzU.1
  have hzc : ‖z - S.center i‖ < S.radius i := by simpa [mem_ball, dist_eq_norm] using hzi
  have hwc : ‖w - S.center i‖ < S.radius i := hw
  have htri : ‖w - x‖ ≤ ‖w - S.center i‖ + ‖z - S.center i‖ + ‖z - x‖ := by
    have h1 : w - x = (w - S.center i) + (S.center i - z) + (z - x) := by abel
    rw [h1]
    have h2 : ‖(w - S.center i) + (S.center i - z)‖ ≤ ‖w - S.center i‖ + ‖S.center i - z‖ :=
      norm_add_le _ _
    have h3 : ‖(w - S.center i) + (S.center i - z) + (z - x)‖ ≤
        ‖(w - S.center i) + (S.center i - z)‖ + ‖z - x‖ := norm_add_le _ _
    rw [norm_sub_rev (S.center i) z] at h2
    linarith
  have hsmall := hrad_small i hiN
  linarith

end Papers.arxiv_2012_00162

end
end
