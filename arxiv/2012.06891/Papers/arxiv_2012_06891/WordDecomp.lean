module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Mansour, Reza Rastegar, "Fixed
   points of a random restricted growth sequence", arXiv:2012.06891v1,
   https://arxiv.org/abs/2012.06891. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_06891.Basic

/-!
# Word Decomposition of Restricted Growth Sequences by Fixed Points

This module formalizes the combinatorial word decomposition of $\mathcal{R}_{n,k}$ according to
the fixed-point count $\mathcal{F}_\pi = i$ ($1 \le i \le k$) from Section 2 of Toufik Mansour and
Reza Rastegar, *Fixed points of a random restricted growth sequence* (`arXiv:2012.06891v1`),
together with the diagonal and block-insertion counting identities needed for the block generating
functions $Q_k(X; q)$.

## Main declarations

- `Papers.arxiv_2012_06891.rgsWordEval`,
  `Papers.arxiv_2012_06891.rgsWordEval_zero`,
  `Papers.arxiv_2012_06891.rgsWordEval_succ`:
  concatenated $0$-based word attached to a tuple of block-bounded suffix words.
- `Papers.arxiv_2012_06891.card_rgsWithBlocks_filter_numFixedPoints_eq_self`:
  $|\{\pi \in \mathcal{R}_{n,k} : \mathcal{F}_\pi = k\}| = k^{n-k}$ for $1 \le k \le n$.
- `Papers.arxiv_2012_06891.mem_rgsWithBlocks_and_numFixedPoints_eq_self_iff`,
  `Papers.arxiv_2012_06891.mem_rgsWithBlocks_and_numFixedPoints_iff_wordDecomp`:
  exact word characterization of $\pi \in \mathcal{R}_{n,k}$ with $\mathcal{F}_\pi = i$.
- `Papers.arxiv_2012_06891.rgsWithBlocks_diag_eq_singleton`,
  `Papers.arxiv_2012_06891.card_rgsWithBlocks_filter_succ_blocks`:
  diagonal singleton identity $\mathcal{R}_{k,k} = \{\mathrm{id}_k\}$ and recursive block
  count formula for $|\{\pi \in \mathcal{R}_{m+1,k+1} : \mathcal{F}_\pi = i\}|$.

## Source correspondence

Source file: `main.tex` (`arXiv:2012.06891v1`):
- Lines 318–326: case decomposition of $\mathcal{R}_{n,k}$ by $\mathcal{F}_\pi = i$, exact
  count $k^{n-k}$ for $\mathcal{F}_\pi = k$, and block-by-block word factorization for
  $1 \le i < k$.
-/

public section

open scoped Finset Nat ENNReal

namespace Papers.arxiv_2012_06891

open Combinatorics

/-! ### Combinatorial Word Decomposition of $\mathcal{R}_{n,k}$ by $\mathcal{F}_\pi = i$ -/

/-- Concatenated $0$-based word $0\,1\cdots(i-1)\,\pi^{(i)}\,i\,\pi^{(i+1)}\cdots(i+m-1)\,
\pi^{(i+m)}$ attached to a tuple of words `w` where `w t` has alphabet `Fin (i + t.1)`. -/
def rgsWordEval (i : ℕ) : ∀ {m : ℕ}, ((t : Fin (m + 1)) → List (Fin (i + t.1))) → List ℕ
  | 0, w => List.range i ++ (w 0).map Fin.val
  | m + 1, w =>
      rgsWordEval i (fun t ↦ w ⟨t.1, Nat.lt_succ_of_lt t.2⟩) ++
        ((i + m) :: (w ⟨m + 1, Nat.lt_succ_self _⟩).map Fin.val)

@[simp]
theorem rgsWordEval_zero (i : ℕ) (w : (t : Fin 1) → List (Fin (i + t.1))) :
    rgsWordEval i w = List.range i ++ (w 0).map Fin.val := by rfl

@[simp]
theorem rgsWordEval_succ (i m : ℕ) (w : (t : Fin (m + 2)) → List (Fin (i + t.1))) :
    rgsWordEval i w =
      rgsWordEval i (fun t ↦ w ⟨t.1, Nat.lt_succ_of_lt t.2⟩) ++
        ((i + m) :: (w ⟨m + 1, Nat.lt_succ_self _⟩).map Fin.val) := by rfl

private lemma forall_lt_of_mem_rgsWordEval (i : ℕ) :
    ∀ {m : ℕ} (w : (t : Fin (m + 1)) → List (Fin (i + t.1))) {x : ℕ},
      x ∈ rgsWordEval i w → x < i + m
  | 0, w, x, hx => by
      simp only [rgsWordEval_zero, List.mem_append, List.mem_range, List.mem_map] at hx
      rcases hx with hlt | ⟨a, _, rfl⟩ <;> [omega; exact a.2]
  | m + 1, w, x, hx => by
      simp only [rgsWordEval_succ, List.mem_append, List.mem_cons, List.mem_map] at hx
      rcases hx with hinit | rfl | ⟨a, _, rfl⟩
      · have := forall_lt_of_mem_rgsWordEval i _ hinit; omega
      · omega
      · exact a.2

private lemma list_append_cons_inj {c : ℕ} {l₁ r₁ l₂ r₂ : List ℕ}
    (h₁ : c ∉ l₁) (h₂ : c ∉ l₂) (heq : l₁ ++ c :: r₁ = l₂ ++ c :: r₂) :
    l₁ = l₂ ∧ r₁ = r₂ := by
  have hlen : l₁.length = l₂.length := by
    rcases lt_trichotomy l₁.length l₂.length with hlt | heql | hgt
    · have hget := congrArg (·[l₁.length]?) heq
      rw [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
        List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt] at hget
      exact absurd (Option.some.inj hget ▸ List.getElem_mem hlt) h₂
    · exact heql
    · have hget := congrArg (·[l₂.length]?) heq
      rw [List.getElem?_append_left hgt, List.getElem?_eq_getElem hgt,
        List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hget
      exact absurd (Option.some.inj hget.symm ▸ List.getElem_mem hgt) h₁
  exact ⟨(List.append_inj heq hlen).1, (List.cons_eq_cons.1 (List.append_inj heq hlen).2).2⟩

private lemma rgsWordEval_injective (i : ℕ) : ∀ {m : ℕ}, Function.Injective (@rgsWordEval i m)
  | 0, _, _, h => by
      simp only [rgsWordEval_zero, List.append_cancel_left_eq] at h
      funext t; rcases Fin.eq_zero t with rfl
      exact List.map_injective_iff.2 Fin.val_injective h
  | m + 1, _, _, h => by
      simp only [rgsWordEval_succ] at h
      obtain ⟨hinit, hlast⟩ := list_append_cons_inj
        (fun hm ↦ (forall_lt_of_mem_rgsWordEval i _ hm).ne rfl)
        (fun hm ↦ (forall_lt_of_mem_rgsWordEval i _ hm).ne rfl) h
      have hinit' := rgsWordEval_injective i hinit
      have hlast' := List.map_injective_iff.2 Fin.val_injective hlast
      funext ⟨t, ht⟩
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 ht) with rfl | hlt
      · exact hlast'
      · exact congrFun hinit' ⟨t, hlt⟩

private def rgsOfSuffixWord {n k : ℕ} (hk : 1 ≤ k) (hnk : k ≤ n)
    (w : Fin (n - k) → Fin k) : RestrictedGrowthSeq n :=
  let g : Fin n → ℕ := fun r ↦ if _ : r.1 < k then r.1 else (w ⟨r.1 - k, by omega⟩).1
  { toFun := g
    isRestrictedGrowth' := fun r ↦ by
      rcases Nat.eq_zero_or_pos r.1 with hr0 | hrpos
      · have hgr : g r = 0 := by simp [g, hr0, show 0 < k by omega]
        rw [hgr]
        exact Nat.zero_le _
      · let prev : Fin n := ⟨min (r.1 - 1) (k - 1), by omega⟩
        have hmem : prev ∈ Finset.univ.filter (· < r) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ prev, by rw [Fin.lt_def]; dsimp [prev]; omega⟩
        have hle : prev.1 + 1 ≤ (Finset.univ.filter (· < r)).sup (fun j : Fin n ↦ g j + 1) := by
          have h1 := Finset.le_sup (f := fun j : Fin n ↦ g j + 1) hmem
          have hp : prev.1 < k := by dsimp [prev]; omega
          have hg : g prev = prev.1 := by dsimp [g]; simp [hp]
          omega
        refine le_trans ?_ hle
        dsimp [g, prev]
        split_ifs with hlt
        · omega
        · have hw := (w ⟨r.1 - k, by omega⟩).2; omega }

private lemma rgsOfSuffixWord_apply {n k : ℕ} (hk : 1 ≤ k) (hnk : k ≤ n)
    (w : Fin (n - k) → Fin k) (r : Fin n) :
    rgsOfSuffixWord hk hnk w r =
      if _ : r.1 < k then r.1 else (w ⟨r.1 - k, by omega⟩).1 := by
  rfl

private lemma rgsOfSuffixWord_mem {n k : ℕ} (hk : 1 ≤ k) (hnk : k ≤ n)
    (w : Fin (n - k) → Fin k) :
    rgsOfSuffixWord hk hnk w ∈
      (rgsWithBlocks n k).filter (fun π ↦ numFixedPoints π = k) := by
  set π := rgsOfSuffixWord hk hnk w
  have himg : Finset.univ.image π = Finset.range k := by
    ext m; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
    refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun hm ↦ ?_⟩
    · rw [← hr, rgsOfSuffixWord_apply]; split_ifs with hlt <;> [exact hlt; exact (w _).2]
    · exact ⟨⟨m, by omega⟩, by simp [π, rgsOfSuffixWord_apply, hm]⟩
  have hblk : π.numBlocks = k := by
    simpa using congrArg Finset.card (π.image_eq_range_numBlocks.symm.trans himg)
  have hfp : numFixedPoints π = k :=
    le_antisymm ((numFixedPoints_le_numBlocks π).trans_eq hblk) <| by
      have hlt := (apply_eq_coe_iff_lt_numFixedPoints π ⟨k - 1, by omega⟩).1
        (by simp [π, rgsOfSuffixWord_apply, show k - 1 < k by omega])
      dsimp at hlt; omega
  exact Finset.mem_filter.2 ⟨mem_rgsWithBlocks.2 hblk, hfp⟩

private lemma ofFn_rgsOfSuffixWord {n k : ℕ} (hk : 1 ≤ k) (hnk : k ≤ n)
    (w : Fin (n - k) → Fin k) :
    List.ofFn (rgsOfSuffixWord hk hnk w) = List.range k ++ (List.ofFn w).map Fin.val := by
  refine List.ext_getElem (by simp; omega) fun r hr₁ hr₂ ↦ ?_
  rw [List.getElem_ofFn, rgsOfSuffixWord_apply]
  by_cases hlt : r < k
  · rw [List.getElem_append_left (by simp [hlt])]; simp [hlt]
  · rw [List.getElem_append_right (by simp; omega)]; simp [hlt]

/-- For $k \ge 1$ and $n \ge k$, the number of restricted growth sequences in $\mathcal{R}_{n,k}$
with $k$ fixed points equals $k^{n - k}$. -/
theorem card_rgsWithBlocks_filter_numFixedPoints_eq_self {n k : ℕ} (hk : 1 ≤ k) (hnk : k ≤ n) :
    #((rgsWithBlocks n k).filter fun π ↦ numFixedPoints π = k) = k ^ (n - k) := by
  classical
  rw [show k ^ (n - k) = Fintype.card (Fin (n - k) → Fin k) by simp, ← Finset.card_univ]
  symm
  refine Finset.card_bij (fun w _ ↦ rgsOfSuffixWord hk hnk w)
    (fun w _ ↦ rgsOfSuffixWord_mem hk hnk w) ?_ ?_
  · intro w₁ _ w₂ _ h
    funext t
    have hr := DFunLike.congr_fun h ⟨k + t.1, by omega⟩
    simp only [rgsOfSuffixWord_apply, show ¬ (k + t.1 < k) by omega, ↓reduceDIte,
      Nat.add_sub_cancel_left] at hr
    exact Fin.ext hr
  · intro π hπ
    obtain ⟨hblk, hfp⟩ := Finset.mem_filter.1 hπ
    have hblk' : π.numBlocks = k := mem_rgsWithBlocks.1 hblk
    refine ⟨fun t ↦ ⟨π ⟨k + t.1, by omega⟩, hblk' ▸ π.apply_lt_numBlocks _⟩, Finset.mem_univ _,
      DFunLike.ext _ _ fun r ↦ ?_⟩
    rw [rgsOfSuffixWord_apply]; split_ifs with hlt
    · exact ((apply_eq_coe_iff_lt_numFixedPoints π r).2 (hfp ▸ hlt)).symm
    · dsimp; congr 1; ext; dsimp; omega

/-- Word characterization of $\pi \in \mathcal{R}_{n,k}$ with $\mathcal{F}_\pi = k$: $\pi$ has
a unique decomposition as the prefix $0\,1\cdots(k-1)$ followed by a word over `Fin k`. -/
theorem mem_rgsWithBlocks_and_numFixedPoints_eq_self_iff {n k : ℕ} (hk : 1 ≤ k)
    (π : RestrictedGrowthSeq n) :
    π ∈ rgsWithBlocks n k ∧ numFixedPoints π = k ↔
      ∃! w : List (Fin k), List.ofFn π = List.range k ++ w.map Fin.val := by
  constructor
  · rintro ⟨hblk, hfp⟩
    have hblk' : π.numBlocks = k := mem_rgsWithBlocks.1 hblk
    have hnk : k ≤ n := hblk' ▸ π.numBlocks_le
    let wf : Fin (n - k) → Fin k := fun t ↦ ⟨π ⟨k + t.1, by omega⟩, hblk' ▸ π.apply_lt_numBlocks _⟩
    have hπeq : π = rgsOfSuffixWord hk hnk wf := DFunLike.ext _ _ fun r ↦ by
      rw [rgsOfSuffixWord_apply]; split_ifs with hlt
      · exact (apply_eq_coe_iff_lt_numFixedPoints π r).2 (hfp ▸ hlt)
      · dsimp [wf]; congr 1; ext; dsimp; omega
    refine ⟨List.ofFn wf, hπeq ▸ ofFn_rgsOfSuffixWord hk hnk wf, fun w' hw' ↦ ?_⟩
    rw [hπeq, ofFn_rgsOfSuffixWord, List.append_cancel_left_eq] at hw'
    exact List.map_injective_iff.2 Fin.val_injective hw'.symm
  · rintro ⟨w, hw, _⟩
    have hlen := congrArg List.length hw
    simp only [List.length_ofFn, List.length_append, List.length_range, List.length_map] at hlen
    have hnk : k ≤ n := by omega
    let wf : Fin (n - k) → Fin k := fun t ↦ w[t.1]'(by omega)
    have hwf : List.ofFn wf = w := List.ext_getElem (by simp; omega) fun r _ _ ↦ by simp [wf]
    have hπeq : π = rgsOfSuffixWord hk hnk wf := DFunLike.coe_injective <|
      List.ofFn_injective (by rw [hw, ofFn_rgsOfSuffixWord, hwf])
    exact hπeq ▸ Finset.mem_filter.1 (rgsOfSuffixWord_mem hk hnk wf)

/-- On the diagonal $n = k$, $\mathcal{R}_{k,k}$ is the singleton `{identityRGS k}`. -/
theorem rgsWithBlocks_diag_eq_singleton (k : ℕ) :
    rgsWithBlocks k k = {identityRGS k} := by
  have hmem : identityRGS k ∈ rgsWithBlocks k k := mem_rgsWithBlocks.2 (numBlocks_identityRGS k)
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1
    (by rw [card_rgsWithBlocks, Nat.stirlingSecond_self] : #(rgsWithBlocks k k) = 1)
  rw [ha] at hmem ⊢; rw [Finset.mem_singleton.1 hmem]

private def prefixRGS {n : ℕ} (π : RestrictedGrowthSeq n) (p : Fin n) :
    RestrictedGrowthSeq p.1 where
  toFun r := π ⟨r.1, r.2.trans p.2⟩
  isRestrictedGrowth' r := (π.isRestrictedGrowth ⟨r.1, r.2.trans p.2⟩).trans <|
    Finset.sup_le fun j hj ↦ by
      have hjlt : j.1 < r.1 := Fin.lt_def.1 (Finset.mem_filter.1 hj).2
      have hmem : (⟨j.1, hjlt.trans r.2⟩ : Fin p.1) ∈ Finset.univ.filter (· < r) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.lt_def.2 hjlt⟩
      exact Finset.le_sup (f := fun s : Fin p.1 ↦ π ⟨s.1, s.2.trans p.2⟩ + 1) hmem

private def snocBlock {n k p : ℕ} (hk : 1 ≤ k) (hp : p < n) (π' : RestrictedGrowthSeq p)
    (hπ' : π'.numBlocks = k) (u : Fin (n - 1 - p) → Fin (k + 1)) : RestrictedGrowthSeq n :=
  let g : Fin n → ℕ := fun r ↦
    if h1 : r.1 < p then π' ⟨r.1, h1⟩
    else if h2 : r.1 = p then k else (u ⟨r.1 - 1 - p, by omega⟩).1
  { toFun := g
    isRestrictedGrowth' := fun r ↦ by
      by_cases h1 : r.1 < p
      · have hgr : g r = π' ⟨r.1, h1⟩ := by dsimp [g]; simp [h1]
        rw [hgr]
        refine (π'.isRestrictedGrowth ⟨r.1, h1⟩).trans (Finset.sup_le fun j hj ↦ ?_)
        have hjlt : j.1 < r.1 := Fin.lt_def.1 (Finset.mem_filter.1 hj).2
        have hmem : (⟨j.1, hjlt.trans (h1.trans hp)⟩ : Fin n) ∈ Finset.univ.filter (· < r) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [Fin.lt_def]; exact hjlt⟩
        have hle := Finset.le_sup (f := fun s : Fin n ↦ g s + 1) hmem
        have hgj : g ⟨j.1, hjlt.trans (h1.trans hp)⟩ = π' ⟨j.1, hjlt.trans h1⟩ := by
          dsimp [g]; simp [hjlt.trans h1]
        simpa [hgj] using hle
      · by_cases h2 : r.1 = p
        · have hgr : g r = k := by dsimp [g]; simp [h2]
          rw [hgr]
          have hmem : k - 1 ∈ Finset.univ.image π' := by
            rw [π'.image_eq_range_numBlocks, hπ']; exact Finset.mem_range.2 (by omega)
          obtain ⟨j, _, hjval⟩ := Finset.mem_image.1 hmem
          have hmem' : (⟨j.1, j.2.trans hp⟩ : Fin n) ∈ Finset.univ.filter (· < r) :=
            Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [Fin.lt_def]; dsimp; omega⟩
          have hle := Finset.le_sup (f := fun s : Fin n ↦ g s + 1) hmem'
          have hgj : g ⟨j.1, j.2.trans hp⟩ = π' j := by
            dsimp [g]; simp only [j.2, ↓reduceDIte]
          rw [hgj, hjval] at hle; omega
        · have hgr : g r = (u ⟨r.1 - 1 - p, by omega⟩).1 := by dsimp [g]; simp [h1, h2]
          rw [hgr]
          have hmem : (⟨p, hp⟩ : Fin n) ∈ Finset.univ.filter (· < r) :=
            Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [Fin.lt_def]; dsimp; omega⟩
          have hle := Finset.le_sup (f := fun s : Fin n ↦ g s + 1) hmem
          have hgp : g ⟨p, hp⟩ = k := by dsimp [g]; simp
          rw [hgp] at hle
          have := (u ⟨r.1 - 1 - p, by omega⟩).2; omega }

private lemma snocBlock_apply {n k p : ℕ} (hk : 1 ≤ k) (hp : p < n) (π' : RestrictedGrowthSeq p)
    (hπ' : π'.numBlocks = k) (u : Fin (n - 1 - p) → Fin (k + 1)) (r : Fin n) :
    snocBlock hk hp π' hπ' u r =
      if h1 : r.1 < p then π' ⟨r.1, h1⟩
      else if h2 : r.1 = p then k else (u ⟨r.1 - 1 - p, by omega⟩).1 := by rfl

private lemma ofFn_snocBlock {n k p : ℕ} (hk : 1 ≤ k) (hp : p < n) (π' : RestrictedGrowthSeq p)
    (hπ' : π'.numBlocks = k) (u : Fin (n - 1 - p) → Fin (k + 1)) :
    List.ofFn (snocBlock hk hp π' hπ' u) = List.ofFn π' ++ (k :: (List.ofFn u).map Fin.val) := by
  refine List.ext_getElem (by simp; omega) fun r hr₁ hr₂ ↦ ?_
  rw [List.getElem_ofFn, snocBlock_apply]
  by_cases h1 : r < p
  · rw [List.getElem_append_left (by simp [h1])]; simp [h1]
  · rw [List.getElem_append_right (by simp; omega)]
    by_cases h2 : r = p
    · subst h2; simp
    · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show r - p ≠ 0 by omega)
      simp only [h1, ↓reduceDIte, h2, List.length_ofFn, hd, List.getElem_cons_succ,
        List.getElem_map, List.getElem_ofFn]
      exact congrArg Fin.val (congrArg u (Fin.ext (by dsimp; omega)))

private lemma snocBlock_numBlocks {n k p : ℕ} (hk : 1 ≤ k) (hp : p < n) (π' : RestrictedGrowthSeq p)
    (hπ' : π'.numBlocks = k) (u : Fin (n - 1 - p) → Fin (k + 1)) :
    (snocBlock hk hp π' hπ' u).numBlocks = k + 1 := by
  set π := snocBlock hk hp π' hπ' u
  have himg : Finset.univ.image π = Finset.range (k + 1) := by
    ext m; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
    refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun hm ↦ ?_⟩
    · rw [← hr, snocBlock_apply]; split_ifs with h1 h2
      · have := π'.apply_lt_numBlocks ⟨r.1, h1⟩; omega
      · omega
      · exact (u _).2
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hm) with rfl | hlt
      · exact ⟨⟨p, hp⟩, by simp [π, snocBlock_apply]⟩
      · obtain ⟨j, _, hj⟩ := Finset.mem_image.1
          (by rw [π'.image_eq_range_numBlocks, hπ']; exact Finset.mem_range.2 hlt)
        exact ⟨⟨j.1, j.2.trans hp⟩, by simp [π, snocBlock_apply, j.2, hj]⟩
  simpa using congrArg Finset.card (π.image_eq_range_numBlocks.symm.trans himg)

private lemma snocBlock_numFixedPoints_of_gt {n k p : ℕ} (hk : 1 ≤ k) (hp : p < n) (hkp : k < p)
    (π' : RestrictedGrowthSeq p) (hπ' : π'.numBlocks = k) (u : Fin (n - 1 - p) → Fin (k + 1)) :
    numFixedPoints (snocBlock hk hp π' hπ' u) = numFixedPoints π' := by
  set π := snocBlock hk hp π' hπ' u; set i := numFixedPoints π'
  have hi_pos : 1 ≤ i := one_le_numFixedPoints (by omega) π'
  have hi_lt : i < p := lt_of_le_of_lt (hπ' ▸ numFixedPoints_le_numBlocks π') hkp
  refine le_antisymm ?_ ?_
  · by_contra hgt
    have hfix := (apply_eq_coe_iff_lt_numFixedPoints π ⟨i, hi_lt.trans hp⟩).2 (by dsimp; omega)
    simp only [π, snocBlock_apply, hi_lt, ↓reduceDIte] at hfix
    have hfix' := (apply_eq_coe_iff_lt_numFixedPoints π' ⟨i, hi_lt⟩).1 hfix; dsimp at hfix'; omega
  · have hp_lt : i - 1 < p := by omega
    have hprev : π ⟨i - 1, hp_lt.trans hp⟩ = i - 1 := by
      simp only [π, snocBlock_apply, hp_lt, ↓reduceDIte]
      exact (apply_eq_coe_iff_lt_numFixedPoints π' ⟨i - 1, hp_lt⟩).2 (by dsimp; omega)
    have hlt := (apply_eq_coe_iff_lt_numFixedPoints π ⟨i - 1, hp_lt.trans hp⟩).1 hprev
    dsimp at hlt; omega

private lemma snocBlock_numFixedPoints_of_eq {n k : ℕ} (hk : 1 ≤ k) (hp : k < n)
    (π' : RestrictedGrowthSeq k) (hπ' : π'.numBlocks = k) (u : Fin (n - 1 - k) → Fin (k + 1)) :
    numFixedPoints (snocBlock hk hp π' hπ' u) = k + 1 :=
  le_antisymm
      ((numFixedPoints_le_numBlocks _).trans_eq (snocBlock_numBlocks hk hp π' hπ' u)) <| by
    have hlt := (apply_eq_coe_iff_lt_numFixedPoints (snocBlock hk hp π' hπ' u) ⟨k, hp⟩).1
      (by simp [snocBlock_apply])
    dsimp at hlt; omega

private lemma snocBlock_inj {n k p₁ p₂ : ℕ} (hk : 1 ≤ k) (hp₁ : p₁ < n) (hp₂ : p₂ < n)
    {π₁ : RestrictedGrowthSeq p₁} {hπ₁ : π₁.numBlocks = k} {u₁ : Fin (n - 1 - p₁) → Fin (k + 1)}
    {π₂ : RestrictedGrowthSeq p₂} {hπ₂ : π₂.numBlocks = k} {u₂ : Fin (n - 1 - p₂) → Fin (k + 1)}
    (heq : snocBlock hk hp₁ π₁ hπ₁ u₁ = snocBlock hk hp₂ π₂ hπ₂ u₂) :
    p₁ = p₂ ∧ HEq π₁ π₂ ∧ HEq u₁ u₂ := by
  have hp_eq : p₁ = p₂ := by
    rcases lt_trichotomy p₁ p₂ with hlt | heqp | hgt
    · have hr := DFunLike.congr_fun heq ⟨p₁, hp₁⟩
      simp only [snocBlock_apply, lt_irrefl, ↓reduceDIte, hlt] at hr
      have := π₂.apply_lt_numBlocks ⟨p₁, hlt⟩; omega
    · exact heqp
    · have hr := DFunLike.congr_fun heq ⟨p₂, hp₂⟩
      simp only [snocBlock_apply, hgt, ↓reduceDIte, lt_irrefl] at hr
      have := π₁.apply_lt_numBlocks ⟨p₂, hgt⟩; omega
  subst hp_eq
  refine ⟨rfl, heq_of_eq (DFunLike.ext _ _ fun r ↦ ?_), heq_of_eq (funext fun t ↦ ?_)⟩
  · simpa [snocBlock_apply, r.2] using DFunLike.congr_fun heq ⟨r.1, r.2.trans hp₁⟩
  · have hr := DFunLike.congr_fun heq ⟨p₁ + 1 + t.1, by omega⟩
    simp only [snocBlock_apply, show ¬ (p₁ + 1 + t.1 < p₁) by omega, ↓reduceDIte,
      show p₁ + 1 + t.1 ≠ p₁ by omega] at hr
    have hidx : (⟨p₁ + 1 + t.1 - 1 - p₁, by omega⟩ : Fin (n - 1 - p₁)) = t := by
      ext; dsimp; omega
    rw [hidx] at hr
    exact Fin.ext hr

private lemma exists_snocBlock_of_numBlocks_succ {n k : ℕ} (hk : 1 ≤ k)
    {π : RestrictedGrowthSeq n} (hπ : π.numBlocks = k + 1) :
    ∃ p : Fin n, k ≤ p.1 ∧ ∃ hpre : (prefixRGS π p).numBlocks = k,
      ∃ u : Fin (n - 1 - p.1) → Fin (k + 1), π = snocBlock hk p.2 (prefixRGS π p) hpre u := by
  obtain ⟨r₀, _, hr₀⟩ := Finset.mem_image.1
    (by rw [π.image_eq_range_numBlocks, hπ]; exact Finset.mem_range.2 (Nat.lt_succ_self k))
  let S := Finset.univ.filter fun r : Fin n ↦ π r = k
  have hS : S.Nonempty := ⟨r₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hr₀⟩⟩
  let p : Fin n := S.min' hS
  have hp_val : π p = k := (Finset.mem_filter.1 (Finset.min'_mem S hS)).2
  have hp_lt : ∀ r : Fin n, r < p → π r < k := fun r hr ↦ by
    have hne : π r ≠ k := fun heq ↦ (Fin.lt_def.1 hr).not_ge
      (Fin.le_def.1 (Finset.min'_le S r (Finset.mem_filter.2 ⟨Finset.mem_univ _, heq⟩)))
    have := π.apply_lt_numBlocks r; omega
  have hpre : (prefixRGS π p).numBlocks = k := by
    have himg : Finset.univ.image (prefixRGS π p) = Finset.range k := by
      ext m; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
      refine ⟨fun ⟨r, hr⟩ ↦ hr ▸ hp_lt ⟨r.1, r.2.trans p.2⟩ (Fin.lt_def.2 r.2), fun hm ↦ ?_⟩
      obtain ⟨j, hjlt, hjval⟩ := π.exists_lt_apply_eq_of_lt p (hp_val ▸ hm)
      exact ⟨⟨j.1, Fin.lt_def.1 hjlt⟩, hjval⟩
    simpa using congrArg Finset.card ((prefixRGS π p).image_eq_range_numBlocks.symm.trans himg)
  refine ⟨p, hp_val ▸ π.apply_le_coe p, hpre,
    fun t ↦ ⟨π ⟨p.1 + 1 + t.1, by omega⟩, hπ ▸ π.apply_lt_numBlocks _⟩,
    DFunLike.ext _ _ fun r ↦ ?_⟩
  rw [snocBlock_apply]; split_ifs with h1 h2
  · rfl
  · rw [Fin.ext h2, hp_val]
  · dsimp; congr 1; ext; dsimp; omega

private lemma exists_wordDecomp_aux (i : ℕ) (hi : 1 ≤ i) :
    ∀ (m n : ℕ) (π : RestrictedGrowthSeq n),
      π ∈ rgsWithBlocks n (i + m) ∧ numFixedPoints π = i ↔
        ∃ w : (t : Fin (m + 1)) → List (Fin (i + t.1)),
          (0 < m → w 0 ≠ []) ∧ List.ofFn π = rgsWordEval i w
  | 0, n, π => by
      rw [Nat.add_zero, mem_rgsWithBlocks_and_numFixedPoints_eq_self_iff hi]
      exact ⟨fun ⟨w₀, hw₀, _⟩ ↦ ⟨fun t ↦ Fin.eq_zero t ▸ w₀, fun h ↦ absurd h (lt_irrefl 0),
          by simpa using hw₀⟩,
        fun ⟨w, _, hw⟩ ↦ ⟨w 0, hw, fun w' hw' ↦ List.map_injective_iff.2 Fin.val_injective
          (List.append_cancel_left (hw'.symm.trans hw))⟩⟩
  | m + 1, n, π => by
      have hk' : 1 ≤ i + m := by omega
      constructor
      · rintro ⟨hblk, hfp⟩
        obtain ⟨p, hkp, hpre, u, hπeq⟩ := exists_snocBlock_of_numBlocks_succ hk'
          (show π.numBlocks = (i + m) + 1 by have := mem_rgsWithBlocks.1 hblk; omega)
        have hkp_lt : i + m < p.1 := by
          rcases eq_or_lt_of_le hkp with heq | hlt
          · exfalso; rcases p with ⟨pv, hpv⟩; dsimp at heq; subst heq
            have hfp_eq := snocBlock_numFixedPoints_of_eq hk' hpv _ hpre u
            rw [← hπeq] at hfp_eq; omega
          · exact hlt
        have hfp_pre : numFixedPoints (prefixRGS π p) = i := by
          have hs := snocBlock_numFixedPoints_of_gt hk' p.2 hkp_lt _ hpre u
          rw [← hπeq] at hs; exact hs.symm.trans hfp
        obtain ⟨w', hw'0, hw'eval⟩ := (exists_wordDecomp_aux i hi m p.1 (prefixRGS π p)).1
          ⟨mem_rgsWithBlocks.2 hpre, hfp_pre⟩
        have hw'0_ne : w' 0 ≠ [] := by
          rcases Nat.eq_zero_or_pos m with rfl | hmpos
          · intro hemp; have hlen := congrArg List.length hw'eval; simp [hemp] at hlen; omega
          · exact hw'0 hmpos
        let w : (t : Fin (m + 2)) → List (Fin (i + t.1)) := fun t ↦
          if hlt : t.1 < m + 1 then w' ⟨t.1, hlt⟩
          else (show i + m + 1 = i + t.1 by omega) ▸ List.ofFn u
        refine ⟨w, fun _ ↦ by simpa [w] using hw'0_ne, ?_⟩
        have hinit : (fun t : Fin (m + 1) ↦ w ⟨t.1, Nat.lt_succ_of_lt t.2⟩) = w' :=
          funext fun t ↦ by simp only [w, t.isLt, ↓reduceDIte]
        have hlast : w ⟨m + 1, Nat.lt_succ_self _⟩ = List.ofFn u := by simp [w]
        rw [rgsWordEval_succ, hinit, hlast, hπeq, ofFn_snocBlock, hw'eval]; rfl
      · rintro ⟨w, hw0, hofFn⟩
        let w_init : (t : Fin (m + 1)) → List (Fin (i + t.1)) :=
          fun t ↦ w ⟨t.1, Nat.lt_succ_of_lt t.2⟩
        let w_last : List (Fin (i + m + 1)) := w ⟨m + 1, Nat.lt_succ_self _⟩
        have hw_eval :
            rgsWordEval i w = rgsWordEval i w_init ++ ((i + m) :: w_last.map Fin.val) := rfl
        rw [hw_eval] at hofFn
        set p := (rgsWordEval i w_init).length
        have hlen := congrArg List.length hofFn
        simp only [List.length_ofFn, List.length_append, List.length_cons,
          List.length_map] at hlen
        have hp : p < n := by omega
        let π' : RestrictedGrowthSeq p := prefixRGS π ⟨p, hp⟩
        have hofFn_pre : List.ofFn π' = rgsWordEval i w_init := by
          refine List.ext_getElem (by simp [π', p]) fun r hr₁ hr₂ ↦ ?_
          have hr_n : r < n := (by simpa [π'] using hr₁ : r < p).trans hp
          have hget := congrArg (·[r]?) hofFn
          rw [List.getElem?_ofFn, List.getElem?_append_left hr₂,
            List.getElem?_eq_getElem hr₂] at hget
          simp only [hr_n, ↓reduceDIte, Option.some.injEq] at hget
          rw [List.getElem_ofFn]; exact hget
        have hw0_ne : w_init 0 ≠ [] := hw0 (Nat.succ_pos m)
        obtain ⟨hblk', hfp'⟩ := (exists_wordDecomp_aux i hi m p π').2
          ⟨w_init, fun _ ↦ hw0_ne, hofFn_pre⟩
        have hblk'' : π'.numBlocks = i + m := mem_rgsWithBlocks.1 hblk'
        let u : Fin (n - 1 - p) → Fin (i + m + 1) := fun t ↦ w_last[t.1]'(by omega)
        have hu : List.ofFn u = w_last := List.ext_getElem (by simp; omega) fun _ _ _ ↦ by simp [u]
        have hπeq : π = snocBlock hk' hp π' hblk'' u := DFunLike.coe_injective <|
          List.ofFn_injective (by rw [hofFn, ofFn_snocBlock, hofFn_pre, hu])
        have hkp_lt : i + m < p := by
          rcases Nat.eq_zero_or_pos m with rfl | hmpos
          · have hl0 := congrArg List.length hofFn_pre
            have hwpos : 1 ≤ (w_init 0).length := List.length_pos_iff.2 hw0_ne
            simp [rgsWordEval_zero] at hl0; omega
          · rcases eq_or_lt_of_le (hblk'' ▸ π'.numBlocks_le) with heq | hlt
            · exfalso
              have hm : π' ∈ rgsWithBlocks p p := mem_rgsWithBlocks.2 (hblk''.trans heq)
              rw [rgsWithBlocks_diag_eq_singleton, Finset.mem_singleton] at hm
              simp [hm] at hfp'; omega
            · exact hlt
        rw [hπeq, ← Nat.add_assoc]
        exact ⟨mem_rgsWithBlocks.2 (snocBlock_numBlocks hk' hp π' hblk'' u),
          (snocBlock_numFixedPoints_of_gt hk' hp hkp_lt π' hblk'' u).trans hfp'⟩

/-- Exact combinatorial word decomposition for $1 \le i < k$: a sequence $\pi$ of length $n$
belongs to $\mathcal{R}_{n,k}$ with $\mathcal{F}_\pi = i$ if and only if it decomposes uniquely
as $0\,1\cdots(i-1)\,\pi^{(i)}\,i\,\pi^{(i+1)}\cdots(k-1)\,\pi^{(k)}$ with $\pi^{(j)}$ over
`Fin j` and $\pi^{(i)}$ nonempty. -/
theorem mem_rgsWithBlocks_and_numFixedPoints_iff_wordDecomp {n k i : ℕ}
    (hi : 1 ≤ i) (hik : i < k) (π : RestrictedGrowthSeq n) :
    π ∈ rgsWithBlocks n k ∧ numFixedPoints π = i ↔
      ∃! w : (t : Fin (k - i + 1)) → List (Fin (i + t.1)),
        w ⟨0, Nat.succ_pos _⟩ ≠ [] ∧ List.ofFn π = rgsWordEval i w := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, k = i + (d + 1) := ⟨k - i - 1, by omega⟩
  have hsub : i + (d + 1) - i = d + 1 := by omega
  revert hsub; generalize i + (d + 1) - i = m; rintro rfl
  rw [exists_wordDecomp_aux i hi (d + 1) n π]
  exact ⟨fun ⟨w, hw0, heval⟩ ↦ ⟨w, ⟨hw0 (Nat.succ_pos d), heval⟩,
      fun w' ⟨_, heval'⟩ ↦ rgsWordEval_injective i (heval'.symm.trans heval)⟩,
    fun ⟨w, ⟨hw0, heval⟩, _⟩ ↦ ⟨w, fun _ ↦ hw0, heval⟩⟩

/-- Recursive block-insertion count formula for $|\{\pi \in \mathcal{R}_{m+1,k+1} :
\mathcal{F}_\pi = i\}|$ when $1 \le k$ and $i \le k$. -/
theorem card_rgsWithBlocks_filter_succ_blocks {m k i : ℕ} (hk : 1 ≤ k) (hi : i ≤ k) :
    #((rgsWithBlocks (m + 1) (k + 1)).filter fun π ↦ numFixedPoints π = i) =
      ∑ p ∈ Finset.Ioo k (m + 1),
        #((rgsWithBlocks p k).filter fun π' ↦ numFixedPoints π' = i) * (k + 1) ^ (m - p) := by
  classical
  let T := (Finset.Ioo k (m + 1)).sigma fun p ↦
    ((rgsWithBlocks p k).filter fun π' ↦ numFixedPoints π' = i).sigma fun _ ↦
      (Finset.univ : Finset (Fin (m - p) → Fin (k + 1)))
  have hT : ∑ p ∈ Finset.Ioo k (m + 1),
      #((rgsWithBlocks p k).filter fun π' ↦ numFixedPoints π' = i) *
        (k + 1) ^ (m - p) = #T := by
    simp [T, Finset.card_sigma]
  rw [hT]
  symm
  refine Finset.card_bij
    (fun (x : Σ p : ℕ, Σ _ : RestrictedGrowthSeq p, Fin (m - p) → Fin (k + 1)) _ ↦
      if hp : x.1 < m + 1 then
        if hblk : x.2.1.numBlocks = k then snocBlock hk hp x.2.1 hblk x.2.2
        else constZeroRGS (m + 1)
      else constZeroRGS (m + 1)) ?_ ?_ ?_
  · intro ⟨p, π', u⟩ hx
    simp only [T, Finset.mem_sigma, Finset.mem_Ioo, Finset.mem_filter, mem_rgsWithBlocks,
      Finset.mem_univ, and_true] at hx
    obtain ⟨⟨hkp, hpm⟩, ⟨hblk, hfp⟩⟩ := hx; simp only [hpm, ↓reduceDIte, hblk]
    exact Finset.mem_filter.2 ⟨mem_rgsWithBlocks.2 (snocBlock_numBlocks hk hpm π' hblk u),
      (snocBlock_numFixedPoints_of_gt hk hpm hkp π' hblk u).trans hfp⟩
  · intro ⟨p₁, π₁, u₁⟩ hx₁ ⟨p₂, π₂, u₂⟩ hx₂ heq
    simp only [T, Finset.mem_sigma, Finset.mem_Ioo, Finset.mem_filter, mem_rgsWithBlocks,
      Finset.mem_univ, and_true] at hx₁ hx₂
    obtain ⟨⟨_, hpm₁⟩, ⟨hblk₁, _⟩⟩ := hx₁; obtain ⟨⟨_, hpm₂⟩, ⟨hblk₂, _⟩⟩ := hx₂
    simp only [hpm₁, ↓reduceDIte, hblk₁, hpm₂, hblk₂] at heq
    obtain ⟨hp_eq, hπ_eq, hu_eq⟩ := snocBlock_inj hk hpm₁ hpm₂ heq
    subst hp_eq; rcases eq_of_heq hπ_eq with rfl; rcases eq_of_heq hu_eq with rfl; rfl
  · intro π hπ
    obtain ⟨hblk, hfp⟩ := Finset.mem_filter.1 hπ
    obtain ⟨p, hkp, hpre, u, hπeq⟩ :=
      exists_snocBlock_of_numBlocks_succ hk (mem_rgsWithBlocks.1 hblk)
    have hkp_lt : k < p.1 := by
      rcases eq_or_lt_of_le hkp with heq | hlt
      · exfalso; rcases p with ⟨pv, hpv⟩; dsimp at heq; subst heq
        have hfp_eq := snocBlock_numFixedPoints_of_eq hk hpv _ hpre u; rw [← hπeq] at hfp_eq; omega
      · exact hlt
    have hfp_pre : numFixedPoints (prefixRGS π p) = i := by
      have hs := snocBlock_numFixedPoints_of_gt hk p.2 hkp_lt _ hpre u
      rw [← hπeq] at hs; exact hs.symm.trans hfp
    refine ⟨⟨p.1, prefixRGS π p, u⟩, ?_, by simp only [p.2, ↓reduceDIte, hpre]; exact hπeq.symm⟩
    simp [T, hkp_lt, p.2, hpre, hfp_pre]

end Papers.arxiv_2012_06891
