module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noriki Fujisato, Yuto Nakashima, Shunsuke
   Inenaga, Hideo Bannai, Masayuki Takeda, "The Parameterized Suffix Tray", arXiv:2012.10092,
   https://arxiv.org/abs/2012.10092. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_10092.SuffixTree
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parameterized Suffix Trays and Space Bounds (`arXiv:2012.10092`, Section 3)

This module formalizes Definitions 9–10 and Lemmas 1–2 of Fujisato et al.,
*"The Parameterized Suffix Tray"* (`arXiv:2012.10092`), together with the counterexample family
demonstrating that the total number of p-nodes (as opposed to *branching* p-nodes) is not
`O(n / (σ + π))` (relevant to Section 5, `main.tex:605`).

## Main definitions

* `Papers.arxiv_2012_10092.TrayTree`, `ValidPArray`, `ValidUniquePChild`: augmented suffix-tree
  carrier and p-array specification (Definition 9, `main.tex:383-391`).
* `Papers.arxiv_2012_10092.PSTray`, `PSTray.spaceWords`: parameterized suffix tray
  (Definition 10, `main.tex:404-406`) and explicit word-space accounting.
* `Papers.arxiv_2012_10092.buildPSTrayRef`: reference construction of `PSTray(T)`.

## Main results

* `Papers.arxiv_2012_10092.lemma1_branchingPNodes_bound`: Lemma 1 (`main.tex:412-415`).
* `Papers.arxiv_2012_10092.lemma2_pstray_space_linear`: Lemma 2 (`main.tex:417-420`).
* `Papers.arxiv_2012_10092.lemma7_all_pnodes_unbounded_ratio`: counterexample family for the
  all-p-nodes count claim in `main.tex:605`.
-/

public section

namespace Papers.arxiv_2012_10092

/-! ## Lemma 1 (`main.tex:412-415`) and Section 5 All-P-Nodes Counterexample (`main.tex:605`) -/

section Lemma1AndCounterexample

variable {α β : Type*} [DecidableEq α] [LinearOrder β]

/-- **Lemma 1 (`main.tex:412-415`)**:
For any `$`-terminated p-string `T` of length `n` over `Σ ∪ Π`, the number of branching p-nodes
in `PSTree(T)` satisfies
`branchingPNodes * max σ π ≤ n` and `branchingPNodes * (π + σ) ≤ 2 * n`,
i.e., `branchingPNodes = O(n / (π + σ))` with explicit constant `2`. -/
theorem lemma1_branchingPNodes_bound {T : List (PSym α β)} {dollar : β}
    (hend : HasEndMarker T dollar) :
    let B := (psTree T).branchingPNodeCount (max (sigma T) (pi T))
    B * max (sigma T) (pi T) ≤ T.length ∧
    B * (pi T + sigma T) ≤ 2 * T.length ∧
    B ≤ 2 * T.length / (pi T + sigma T) := by
  intro B
  have hv := validPSTree_psTree hend
  have hlc : (psTree T).leafCount = T.length := by
    simpa only [Nat.sub_zero] using hv.leafCount_eq
  have h1 : B * max (sigma T) (pi T) ≤ T.length := by
    rw [← hlc]
    exact CompactTrie.branchingPNodeCount_mul_le_leafCount _ _
  have h2 : B * (pi T + sigma T) ≤ 2 * T.length := by
    have hmax : pi T + sigma T ≤ 2 * max (sigma T) (pi T) := by omega
    calc B * (pi T + sigma T)
        ≤ B * (2 * max (sigma T) (pi T)) := Nat.mul_le_mul_left B hmax
      _ = 2 * (B * max (sigma T) (pi T)) := by ring_nf
      _ ≤ 2 * T.length := Nat.mul_le_mul_left 2 h1
  have hpos : 0 < pi T + sigma T := by
    have := sigma_pos_of_hasEndMarker hend; omega
  exact ⟨h1, h2, (Nat.le_div_iff_mul_le hpos).mpr h2⟩

/-- Counterexample text `T_k = a^{2k} x_0 x_1 ... x_{k-1} $` of length `3k + 1` with `σ = 2`
and `π = k`, exhibiting `≥ k` p-nodes in `PSTree(T_k)` while `n / (σ + π) < 3`. -/
def caterpillarText (k : ℕ) : List (PSym (Fin k) (Fin 2)) :=
  List.replicate (2 * k) (.static 0) ++
    (List.finRange k).map PSym.param ++ [.static 1]

private theorem caterpillarText_length (k : ℕ) :
    (caterpillarText k).length = 3 * k + 1 := by
  simp [caterpillarText]; omega

private theorem caterpillarText_hasEndMarker (k : ℕ) :
    HasEndMarker (caterpillarText k) 1 where
  dollar_max c := Fin.le_def.mpr (Nat.le_of_lt_succ c.isLt)
  nonempty := by rw [caterpillarText_length]; omega
  last_eq := by
    simp only [caterpillarText, List.length_append, List.length_replicate, List.length_map,
      List.length_finRange, List.length_singleton]
    rw [List.getElem_append_right (by simp)]
    simp
  unique_at_end j hj := by
    have hjlt : j < 3 * k := by rw [caterpillarText_length] at hj; omega
    simp only [caterpillarText]
    rw [List.getElem_append_left (by simp; omega)]
    by_cases h2k : j < 2 * k
    · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
      intro h; cases h
    · rw [List.getElem_append_right (by simp; omega), List.getElem_map]
      intro h; cases h

private theorem caterpillarText_sigma {k : ℕ} (hk : 1 ≤ k) :
    sigma (caterpillarText k) = 2 := by
  rw [← card_staticChars]
  have hsub : staticChars (caterpillarText k) = Finset.univ := by
    ext c
    simp only [Finset.mem_univ, iff_true, mem_staticChars_iff, caterpillarText, List.mem_append,
      List.mem_replicate, List.mem_singleton]
    rcases (by omega : c.val = 0 ∨ c.val = 1) with h0 | h1
    · left; left
      exact ⟨by omega, congrArg PSym.static (Fin.ext h0)⟩
    · right
      exact congrArg PSym.static (Fin.ext h1)
  rw [hsub, Finset.card_univ, Fintype.card_fin]

private theorem caterpillarText_pi (k : ℕ) :
    pi (caterpillarText k) = k := by
  rw [← card_paramChars]
  have hsub : paramChars (caterpillarText k) = Finset.univ := by
    ext x
    simp only [Finset.mem_univ, iff_true, mem_paramChars_iff, caterpillarText, List.mem_append,
      List.mem_map, List.mem_finRange, true_and]
    left; right; exact ⟨x, rfl⟩
  rw [hsub, Finset.card_univ, Fintype.card_fin]

/-- Helper: every suffix `j < 2k` of `caterpillarText k` starts with `2k - j` copies of `.static 0`
followed by `.dist 0`. -/
private theorem prevEncode_caterpillar_drop_prefix {k j : ℕ} (hj : j < 2 * k) :
    let T := caterpillarText k
    (prevEncode (T.drop j)).take (2 * k - j) = List.replicate (2 * k - j) (.static 0) ∧
    (2 * k - j < (prevEncode (T.drop j)).length) ∧
    (prevEncode (T.drop j))[2 * k - j]'(by
      rw [length_prevEncode, List.length_drop, caterpillarText_length]; omega) =
      if k = 0 then .static 1 else .dist 0 := by
  intro T
  have hTlen : T.length = 3 * k + 1 := caterpillarText_length k
  have hdrop_get : ∀ t (ht : t < 2 * k - j), (T.drop j)[t]'(by
      rw [List.length_drop, hTlen]; omega) = .static 0 := by
    intro t ht
    rw [List.getElem_drop]
    simp only [T, caterpillarText]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
      List.getElem_replicate]
  refine ⟨?_, ?_, ?_⟩
  · apply List.ext_getElem
    · simp only [List.length_take, length_prevEncode, List.length_drop, hTlen,
        List.length_replicate]; omega
    · intro t ht1 ht2
      simp only [List.length_take, length_prevEncode, List.length_drop] at ht1
      have ht : t < 2 * k - j := lt_of_lt_of_le ht1 (min_le_left _ _)
      rw [List.getElem_take, getElem_prevEncode, prevSymAt_static _ _ (hdrop_get t ht),
        List.getElem_replicate]
  · rw [length_prevEncode, List.length_drop, hTlen]; omega
  · have hkpos : 0 < k := by omega
    rw [ite_eq_right_iff.mpr (by omega), getElem_prevEncode]
    have hidx : (T.drop j)[2 * k - j]'(by
        rw [List.length_drop, hTlen]; omega) = .param ⟨0, hkpos⟩ := by
      rw [List.getElem_drop]
      simp only [T, caterpillarText]
      rw [List.getElem_append_left (by simp; omega),
        List.getElem_append_right (by simp; omega), List.getElem_map]
      simp [show j + (2 * k - j) - 2 * k = 0 by omega]
    have hnone : lastParamPosBefore (T.drop j) ⟨0, hkpos⟩ (2 * k - j) = none := by
      rw [lastParamPosBefore_eq_none_iff]
      intro t ht htl
      rw [hdrop_get t ht]
      intro h; cases h
    exact prevSymAt_param_none _ _ hidx hnone

/-- Helper: in any valid `PSTree`, a node whose subtree has `m` suffixes starting with
`a^r ++ [0]` (`r = 1, ..., m`) has at least `m - θ + 1` p-nodes. -/
private theorem pNodeCount_ge_chain
    {T : List (PSym α β)} {p : List ℕ} {lo hi θ : ℕ}
    {u : CompactTrie β} (hv : ValidPSTree T p lo hi u)
    {a : β} {m : ℕ}
    (hchain : ∀ r, 1 ≤ r → r ≤ m →
      ∃ idx, lo ≤ idx ∧ idx < hi ∧
        (prevEncode (T.drop p[idx]!)).take r = List.replicate r (.static a) ∧
        (prevEncode (T.drop p[idx]!))[r]? = some (.dist 0))
    (hd_le : u.depth ≤ 1)
    (hθ : 1 ≤ θ) (hm : θ ≤ m) :
    m - θ + 1 ≤ u.pNodeCount θ := by
  -- Induct on `(m - θ + 1) - d₀` walking down the chain `a^j`.
  suffices hgen : ∀ (d₀ : ℕ) {lo' hi' : ℕ} (v : CompactTrie β),
      ValidPSTree T p lo' hi' v →
      v.depth ≤ d₀ →
      (∀ r, d₀ ≤ r → r ≤ m →
        ∃ idx, lo' ≤ idx ∧ idx < hi' ∧
          (prevEncode (T.drop p[idx]!)).take r = List.replicate r (.static a) ∧
          (prevEncode (T.drop p[idx]!))[r]? = some (.dist 0)) →
      (∀ t, lo' ≤ t → t < hi' →
        (prevEncode (T.drop p[t]!)).take v.depth = List.replicate v.depth (.static a)) →
      d₀ ≤ m - θ + 1 →
      (m - θ + 1) - d₀ + 1 ≤ v.pNodeCount θ by
    have hpref_u : ∀ t, lo ≤ t → t < hi →
        (prevEncode (T.drop p[t]!)).take u.depth = List.replicate u.depth (.static a) := by
      intro t ht1 ht2
      obtain ⟨idx, hidx1, hidx2, htake1, _⟩ := hchain 1 (le_refl 1) (by omega)
      have hc1 := (hv.common_prefix t ht1 ht2).2
      have hc2 := (hv.common_prefix idx hidx1 hidx2).2
      have htake_u : (prevEncode (T.drop p[idx]!)).take u.depth =
          List.replicate u.depth (.static a) := by
        have := congrArg (List.take u.depth) htake1
        rw [List.take_take, Nat.min_eq_left hd_le, List.take_replicate,
          Nat.min_eq_left hd_le] at this
        exact this
      exact hc1.trans (hc2.symm.trans htake_u)
    have := hgen 1 u hv hd_le hchain hpref_u (by omega)
    omega
  intro d₀
  induction hrem : (m - θ + 1) - d₀ using Nat.strong_induction_on generalizing d₀ with
  | ind rem ih =>
    intro lo' hi' v hv' hvd hch' hpref' hd0_le
    -- First, `v` has at least `m - d₀ + 1 ≥ θ` distinct suffixes (one for each `r ∈ [d₀, m]`).
    have hcard_ge : m - d₀ + 1 ≤ hi' - lo' := by
      -- Map each `r ∈ [d₀, m]` injectively to its witness index `idx ∈ [lo', hi')`.
      have hfin : ∀ r ∈ Finset.Icc d₀ m, ∃ idx ∈ Finset.Ico lo' hi',
          (prevEncode (T.drop p[idx]!)).take r = List.replicate r (.static a) ∧
          (prevEncode (T.drop p[idx]!))[r]? = some (.dist 0) := by
        intro r hr
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hr
        obtain ⟨idx, hi1, hi2, ht, hg⟩ := hch' r h1 h2
        exact ⟨idx, Finset.mem_Ico.mpr ⟨hi1, hi2⟩, ht, hg⟩
      choose f hf using hfin
      have hinj : Set.InjOn (fun r => if h : r ∈ Finset.Icc d₀ m then f r h else 0)
          (Finset.Icc d₀ m : Set ℕ) := by
        intro r₁ hr₁ r₂ hr₂ heq
        have hr₁' : r₁ ∈ Finset.Icc d₀ m := hr₁
        have hr₂' : r₂ ∈ Finset.Icc d₀ m := hr₂
        dsimp only at heq
        rw [dite_eq_left_of_eq_true (eq_true hr₁'),
          dite_eq_left_of_eq_true (eq_true hr₂')] at heq
        obtain ⟨_, ht₁, hg₁⟩ := hf r₁ hr₁'
        obtain ⟨_, ht₂, hg₂⟩ := hf r₂ hr₂'
        rw [heq] at ht₁ hg₁
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 := congrArg (fun l => l[r₁]?) ht₂
          rw [List.getElem?_take_of_lt hlt, List.getElem?_replicate,
            ite_eq_left_iff.mpr (fun h => absurd hlt h)] at h1
          rw [hg₁] at h1; cases h1
        · have h1 := congrArg (fun l => l[r₂]?) ht₁
          rw [List.getElem?_take_of_lt hgt, List.getElem?_replicate,
            ite_eq_left_iff.mpr (fun h => absurd hgt h)] at h1
          rw [hg₂] at h1; cases h1
      have hmaps : Set.MapsTo (fun r => if h : r ∈ Finset.Icc d₀ m then f r h else 0)
          (Finset.Icc d₀ m : Set ℕ) (Finset.Ico lo' hi' : Set ℕ) := by
        intro r hr
        have hr' : r ∈ Finset.Icc d₀ m := hr
        dsimp only
        rw [dite_eq_left_of_eq_true (eq_true hr')]
        exact (hf r hr').1
      have hle := Finset.card_le_card_of_injOn _ hmaps hinj
      simp only [Nat.card_Icc, Nat.card_Ico] at hle
      omega
    have hv_pnode : v.isPNode θ = true := by
      simp only [CompactTrie.isPNode_eq_decide, decide_eq_true_eq, hv'.leafCount_eq]
      omega
    rcases Nat.eq_zero_or_pos rem with hrem0 | hrem_pos
    · subst hrem0
      cases v with
      | leaf _ _ _ => simp [CompactTrie.pNodeCount_leaf, hv_pnode]
      | internal _ _ _ _ _ => simp [CompactTrie.pNodeCount_internal, hv_pnode]
    · -- Inductive case: `d₀ < m - θ + 1 ≤ m`, so `hi' - lo' ≥ 2` and `v` is internal.
      cases v with
      | leaf pos lo'' d =>
        have := hv'.children_valid.1
        omega
      | internal d rep lo'' hi'' cs =>
        -- All witnesses for `r ∈ [d₀ + 1, m]` have `(prev(T[p[idx]:]))[d] = .static a`.
        have hd_lt_m : d₀ < m := by omega
        obtain ⟨idx_next, hidx1, hidx2, htake_next, _⟩ := hch' (d₀ + 1) (by omega) (by omega)
        obtain ⟨hpair, hch_v, hhead_v, hlast_v, hchain_v⟩ := hv'.children_valid
        -- Find the child of `v` whose range contains `idx_next`.
        have hex_child : ∀ l : List (PrevSym β × CompactTrie β),
            l ≠ [] →
            l.IsChain (fun x y => x.2.psaHi = y.2.psaLo) →
            ∀ a_l b_l, l.head?.map (fun x => x.2.psaLo) = some a_l →
              l.getLast?.map (fun x => x.2.psaHi) = some b_l →
              ∀ idx, a_l ≤ idx → idx < b_l →
                ∃ pair ∈ l, pair.2.psaLo ≤ idx ∧ idx < pair.2.psaHi := by
          intro l
          induction l with
          | nil => intro h; exact absurd rfl h
          | cons x xs ihx =>
            intro _ hcl a_l b_l hh hl idx h1 h2
            simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hh
            subst hh
            cases xs with
            | nil =>
              simp only [List.getLast?_singleton, Option.map_some, Option.some.injEq] at hl
              subst hl
              exact ⟨x, List.mem_cons_self, h1, h2⟩
            | cons y ys =>
              obtain ⟨hxy, hrest⟩ := List.isChain_cons_cons.mp hcl
              by_cases hx : idx < x.2.psaHi
              · exact ⟨x, List.mem_cons_self, h1, hx⟩
              · have hl' : (y :: ys).getLast?.map (fun z => z.2.psaHi) = some b_l := by
                  simpa [List.getLast?_cons_cons] using hl
                obtain ⟨pair, hpm, hp1, hp2⟩ :=
                  ihx (by simp) hrest y.2.psaLo b_l (by simp) hl' idx (by omega) h2
                exact ⟨pair, List.mem_cons_of_mem _ hpm, hp1, hp2⟩
        have hcs_ne : cs ≠ [] := by
          intro h
          have h2 := (CompactTrie.isCompact_internal_iff.mp hv'.compact).1
          rw [h] at h2; simp at h2
        obtain ⟨pair, hpair_mem, hplo, hphi⟩ :=
          hex_child cs hcs_ne hchain_v lo' hi' hhead_v hlast_v idx_next hidx1 hidx2
        obtain ⟨hd_gt, hv_child, hsym_child⟩ := hch_v pair hpair_mem
        -- The child's first edge character is `.static a`.
        have hpair_fst : pair.1 = .static a := by
          have h1 := hsym_child idx_next hplo hphi
          have h2 := congrArg (fun l => l[d]?) htake_next
          have hd_lt : d < d₀ + 1 := by simp only [CompactTrie.depth_internal] at hvd; omega
          rw [List.getElem?_take_of_lt hd_lt, List.getElem?_replicate,
            ite_eq_left_iff.mpr (fun h => absurd hd_lt h)] at h2
          exact Option.some.inj (h1.symm.trans h2)
        -- Every witness for `r ∈ [d₀ + 1, m]` lies in `pair.2`'s range.
        have hmem_pair : ∀ r, d₀ + 1 ≤ r → r ≤ m →
            ∃ idx, pair.2.psaLo ≤ idx ∧ idx < pair.2.psaHi ∧
              (prevEncode (T.drop p[idx]!)).take r = List.replicate r (.static a) ∧
              (prevEncode (T.drop p[idx]!))[r]? = some (.dist 0) := by
          intro r hr1 hr2
          obtain ⟨idx, h1, h2, ht, hg⟩ := hch' r (by omega) hr2
          obtain ⟨pair', hpair'_mem, hp'1, hp'2⟩ :=
            hex_child cs hcs_ne hchain_v lo' hi' hhead_v hlast_v idx h1 h2
          obtain ⟨_, _, hsym_pair'⟩ := hch_v pair' hpair'_mem
          have hpair'_fst : pair'.1 = .static a := by
            have ha1 := hsym_pair' idx hp'1 hp'2
            have ha2 := congrArg (fun l => l[d]?) ht
            have hd_lt : d < r := by simp only [CompactTrie.depth_internal] at hvd; omega
            rw [List.getElem?_take_of_lt hd_lt, List.getElem?_replicate,
              ite_eq_left_iff.mpr (fun h => absurd hd_lt h)] at ha2
            exact Option.some.inj (ha1.symm.trans ha2)
          have heq_pair : pair' = pair := by
            have hnd : (cs.map Prod.fst).Nodup := hpair.imp (fun h => ne_of_lt h)
            obtain ⟨i₁, hi₁, hget₁⟩ := List.mem_iff_getElem.mp hpair'_mem
            obtain ⟨i₂, hi₂, hget₂⟩ := List.mem_iff_getElem.mp hpair_mem
            have hfst_eq : (cs.map Prod.fst)[i₁]'(by simpa using hi₁) =
                (cs.map Prod.fst)[i₂]'(by simpa using hi₂) := by
              simp only [List.getElem_map, hget₁, hget₂, hpair'_fst, hpair_fst]
            have hi_eq := hnd.getElem_inj_iff.mp hfst_eq
            subst hi_eq
            exact hget₁.symm.trans hget₂
          subst heq_pair
          exact ⟨idx, hp'1, hp'2, ht, hg⟩
        have hchild_pnode_le :
            pair.2.pNodeCount θ ≤ (cs.map fun p => p.2.pNodeCount θ).sum := by
          have hsum_mem : ∀ (l : List (PrevSym β × CompactTrie β)) (q : PrevSym β × CompactTrie β),
              q ∈ l → q.2.pNodeCount θ ≤ (l.map fun p => p.2.pNodeCount θ).sum := by
            intro l q hq
            induction l with
            | nil => cases hq
            | cons x xs ihg =>
              simp only [List.map_cons, List.sum_cons]
              rcases List.mem_cons.mp hq with rfl | hm
              · omega
              · have := ihg hm; omega
          exact hsum_mem cs pair hpair_mem
        by_cases hd2 : d₀ + 2 ≤ m
        · -- Both `r = d₀ + 1` and `r = d₀ + 2` are in `pair.2`, forcing `pair.2.depth ≤ d₀ + 1`.
          have hchild_depth : pair.2.depth ≤ d₀ + 1 := by
            by_contra hgt
            push Not at hgt
            obtain ⟨i₁, hi₁_1, hi₁_2, _, hg₁⟩ := hmem_pair (d₀ + 1) (le_refl _) (by omega)
            obtain ⟨i₂, hi₂_1, hi₂_2, ht₂, _⟩ := hmem_pair (d₀ + 2) (by omega) hd2
            have hc₁ := (hv_child.common_prefix i₁ hi₁_1 hi₁_2).2
            have hc₂ := (hv_child.common_prefix i₂ hi₂_1 hi₂_2).2
            have heq_take := hc₁.trans hc₂.symm
            have hget_c := congrArg (fun l => l[d₀ + 1]?) heq_take
            rw [List.getElem?_take_of_lt hgt, List.getElem?_take_of_lt hgt, hg₁] at hget_c
            have hget2 := congrArg (fun l => l[d₀ + 1]?) ht₂
            rw [List.getElem?_take_of_lt (Nat.lt_succ_self _), List.getElem?_replicate,
              ite_eq_left_iff.mpr (fun h => absurd (Nat.lt_succ_self _) h)] at hget2
            rw [hget2] at hget_c
            cases hget_c
          have hpref_child : ∀ t, pair.2.psaLo ≤ t → t < pair.2.psaHi →
              (prevEncode (T.drop p[t]!)).take pair.2.depth =
                List.replicate pair.2.depth (.static a) := by
            intro t ht1 ht2
            obtain ⟨i₂, hi₂_1, hi₂_2, ht₂, _⟩ := hmem_pair (d₀ + 2) (by omega) hd2
            have hc1 := (hv_child.common_prefix t ht1 ht2).2
            have hc2 := (hv_child.common_prefix i₂ hi₂_1 hi₂_2).2
            have htake2 := congrArg (List.take pair.2.depth) ht₂
            rw [List.take_take, Nat.min_eq_left (by omega), List.take_replicate,
              Nat.min_eq_left (by omega)] at htake2
            exact hc1.trans (hc2.symm.trans htake2)
          have hrec := ih ((m - θ + 1) - (d₀ + 1)) (by omega) (d₀ + 1) rfl pair.2 hv_child
            hchild_depth hmem_pair hpref_child (by omega)
          rw [CompactTrie.pNodeCount_internal, hv_pnode]
          simp only [↓reduceIte]
          omega
        · -- `d₀ + 1 = m` (so `θ = 1` and `rem = 1`): `pair.2` is a p-node with `≥ 1` leaf.
          have hchild_pnode : pair.2.isPNode θ = true := by
            simp only [CompactTrie.isPNode_eq_decide, decide_eq_true_eq, hv_child.leafCount_eq]
            have := hv_child.range_valid.1; omega
          have hchild_ge1 : 1 ≤ pair.2.pNodeCount θ := by
            cases hc : pair.2 with
            | leaf _ _ _ => simp [CompactTrie.pNodeCount_leaf, hc ▸ hchild_pnode]
            | internal _ _ _ _ _ => simp [CompactTrie.pNodeCount_internal, hc ▸ hchild_pnode]
          rw [CompactTrie.pNodeCount_internal, hv_pnode]
          simp only [↓reduceIte]
          omega

/-- **Counterexample family for Section 5 (`main.tex:605`)**:
For every `k ≥ 2`, the `$`-terminated p-string `T_k = a^{2k} x_0 ... x_{k-1} $` has length
`n = 3k + 1`, `σ = 2`, `π = k`, and at least `k + 1` p-nodes in `PSTree(T_k)`.
Consequently, there is no constant `C` such that `pNodeCount ≤ C * n / (σ + π)` across all
`$`-terminated texts (and `pNodeCount * π ≥ k * (k + 1) = Ω(n²)`), showing why Section 5's
`O(n)` radix-sort bound applies to *branching* p-nodes (Definitions 9–10, Lemma 1) rather than
all p-nodes. -/
theorem lemma7_all_pnodes_unbounded_ratio :
    (∀ k ≥ 2,
      let T := caterpillarText k
      HasEndMarker T 1 ∧
      T.length = 3 * k + 1 ∧
      sigma T = 2 ∧
      pi T = k ∧
      k + 1 ≤ (psTree T).pNodeCount (max (sigma T) (pi T))) ∧
    ¬ ∃ C : ℕ, ∀ (k : ℕ) (_ : 2 ≤ k),
      let T := caterpillarText k
      (psTree T).pNodeCount (max (sigma T) (pi T)) * (sigma T + pi T) ≤ C * T.length := by
  have hfam : ∀ k ≥ 2,
      let T := caterpillarText k
      HasEndMarker T 1 ∧
      T.length = 3 * k + 1 ∧
      sigma T = 2 ∧
      pi T = k ∧
      k + 1 ≤ (psTree T).pNodeCount (max (sigma T) (pi T)) := by
    intro k hk T
    have hend := caterpillarText_hasEndMarker k
    have hsig := caterpillarText_sigma (by omega : 1 ≤ k)
    have hpi := caterpillarText_pi k
    have hmax : max (sigma T) (pi T) = k := by rw [hsig, hpi]; exact max_eq_right hk
    refine ⟨hend, caterpillarText_length k, hsig, hpi, ?_⟩
    rw [hmax]
    have hv := validPSTree_psTree hend
    have hp := isPSA_psa T
    -- Root depth is `0` since suffix `T.length - 1` starts with `$` and suffix `0` with `a`.
    have hroot_d : (psTree T).depth ≤ 1 := by
      have h1_idx :=
        hp.exists_getElem_eq (i := T.length - 1) (by rw [caterpillarText_length]; omega)
      obtain ⟨r_end, hr_end_lt, hr_end_eq⟩ := h1_idx
      have h2_idx := hp.exists_getElem_eq (i := 0) (by rw [caterpillarText_length]; omega)
      obtain ⟨r_zero, hr_zero_lt, hr_zero_eq⟩ := h2_idx
      have hle_end :=
        (hv.common_prefix r_end (Nat.zero_le _) (by rwa [hp.length_eq] at hr_end_lt)).2
      have hle_zero :=
        (hv.common_prefix r_zero (Nat.zero_le _) (by rwa [hp.length_eq] at hr_zero_lt)).2
      have heq_take := hle_end.trans hle_zero.symm
      rw [getElem!_pos (psa T) _ hr_end_lt, hr_end_eq,
        getElem!_pos (psa T) _ hr_zero_lt, hr_zero_eq] at heq_take
      by_contra hgt
      push Not at hgt
      dsimp only [T] at hgt
      have h0get := congrArg (fun l => l[0]?) heq_take
      have hlen_end : 0 < (prevEncode (T.drop (T.length - 1))).length := by
        rw [length_prevEncode, List.length_drop, caterpillarText_length]; omega
      have hlen_zero : 0 < (prevEncode (T.drop 0)).length := by
        rw [length_prevEncode, List.length_drop, caterpillarText_length]; omega
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
        List.getElem?_eq_getElem hlen_end, List.getElem?_eq_getElem hlen_zero,
        Option.some.injEq, getElem_prevEncode, getElem_prevEncode] at h0get
      have hlast : (T.drop (T.length - 1))[0]'(by simpa [length_prevEncode] using hlen_end) =
          .static 1 := by
        simp only [List.getElem_drop, Nat.add_zero]; exact hend.last_eq
      have hfirst : (T.drop 0)[0]'(by simpa [length_prevEncode] using hlen_zero) = .static 0 := by
        simp only [List.getElem_drop, Nat.zero_add, T, caterpillarText]
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_replicate]
      rw [prevSymAt_static _ _ hlast, prevSymAt_static _ _ hfirst] at h0get
      cases h0get
    have hchain : ∀ r, 1 ≤ r → r ≤ 2 * k →
        ∃ idx, 0 ≤ idx ∧ idx < T.length ∧
          (prevEncode (T.drop (psa T)[idx]!)).take r = List.replicate r (.static 0) ∧
          (prevEncode (T.drop (psa T)[idx]!))[r]? = some (.dist 0) := by
      intro r hr1 hr2
      have hj_lt : 2 * k - r < T.length := by rw [caterpillarText_length]; omega
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := hp.exists_getElem_eq hj_lt
      have hidx_T : idx < T.length := by rwa [hp.length_eq] at hidx_lt
      refine ⟨idx, Nat.zero_le _, hidx_T, ?_, ?_⟩
      · rw [getElem!_pos (psa T) _ hidx_lt, hidx_eq]
        have hpr := (prevEncode_caterpillar_drop_prefix (k := k) (j := 2 * k - r) (by omega)).1
        simpa only [show 2 * k - (2 * k - r) = r by omega] using hpr
      · rw [getElem!_pos (psa T) _ hidx_lt, hidx_eq]
        have ⟨_, hlen_r, hget_r⟩ :=
          prevEncode_caterpillar_drop_prefix (k := k) (j := 2 * k - r) (by omega)
        have hr_eq : 2 * k - (2 * k - r) = r := by omega
        simp only [hr_eq] at hlen_r hget_r
        rw [List.getElem?_eq_getElem hlen_r, hget_r, ite_eq_right_iff.mpr (by omega)]
    have hres := pNodeCount_ge_chain hv (a := 0) (m := 2 * k) (θ := k)
      hchain hroot_d (by omega) (by omega)
    dsimp only [T] at hres ⊢
    omega
  refine ⟨hfam, ?_⟩
  rintro ⟨C, hC⟩
  let k := 4 * C + 2
  have hk : 2 ≤ k := by omega
  obtain ⟨_, hlen, hsig, hpi, hpcount⟩ := hfam k hk
  have hbound := hC k hk
  dsimp only at hbound
  rw [hlen, hsig, hpi] at hbound
  have h1 : (k + 1) * (2 + k) ≤ (psTree (caterpillarText k)).pNodeCount (max 2 k) * (2 + k) :=
    Nat.mul_le_mul_right _ (by simpa [hsig, hpi] using hpcount)
  have h2 : (k + 1) * (2 + k) ≤ C * (3 * k + 1) := le_trans h1 hbound
  -- `(4C + 3) * (4C + 4) = 16C² + 28C + 12 > 12C² + 7C = C * (12C + 7)`.
  have h3 : C * (3 * k + 1) < (k + 1) * (2 + k) := by
    dsimp only [k]
    nlinarith
  omega

end Lemma1AndCounterexample

/-! ## Definitions 9 & 10: P-Array, `PSTray(T)`, and Lemma 2 (`main.tex:383-420`) -/

section PSTrayDef

variable {α β : Type*}

/-- Augmented compact trie node for `PSTray(T)` (`main.tex:404-406, 432-434`).
Branching p-nodes store a p-array of length `σ + π`; non-branching p-nodes store a pointer
to their unique p-node child (if any) and no p-array. -/
inductive TrayTree (β : Type*) where
  /-- Leaf storing suffix position, PSA rank, and depth. -/
  | leaf (suffixPos : ℕ) (psaLo : ℕ) (depth : ℕ) : TrayTree β
  /-- Internal node with PSA range `[psaLo, psaHi)`, p-node flags, optional p-array (only at
  branching p-nodes), optional unique p-node child edge (for non-branching p-nodes), and
  child edges. -/
  | internal (depth : ℕ) (repLeaf : ℕ) (psaLo psaHi : ℕ)
      (isPNode : Bool) (isBranching : Bool)
      (pArray : Option (Array (Option ℕ)))
      (uniquePChild : Option (PrevSym β × ℕ))
      (children : List (PrevSym β × TrayTree β)) : TrayTree β
  deriving Repr

namespace TrayTree

/-- Forget the tray annotations to recover the underlying `CompactTrie`. -/
def toCompactTrie : TrayTree β → CompactTrie β
  | .leaf pos lo d => .leaf pos lo d
  | .internal d rep lo hi _ _ _ _ cs => .internal d rep lo hi (go cs)
where
  /-- Map `toCompactTrie` over child edges. -/
  go : List (PrevSym β × TrayTree β) → List (PrevSym β × CompactTrie β)
    | [] => []
    | (s, c) :: rest => (s, toCompactTrie c) :: go rest

/-- Explicit word-space accounting for a `TrayTree`:
each leaf uses `3` words; each internal node uses `7 + children.length` words plus the size of
its p-array (when present). -/
def spaceWords : TrayTree β → ℕ
  | .leaf _ _ _ => 3
  | .internal _ _ _ _ _ _ pArr _ cs =>
    7 + cs.length + (pArr.map Array.size).getD 0 + go cs
where
  /-- Sum of `spaceWords` over child subtrees. -/
  go : List (PrevSym β × TrayTree β) → ℕ
    | [] => 0
    | (_, c) :: rest => spaceWords c + go rest

/-- Validity of `TrayTree` annotations relative to threshold `θ` and alphabet size `W = π + σ`. -/
def ValidAnnotations (θ W : ℕ) : TrayTree β → Prop
  | .leaf _ _ _ => True
  | .internal d rep lo hi isP isBr pArr _ cs =>
    let ct := (TrayTree.internal d rep lo hi isP isBr pArr none cs).toCompactTrie
    isP = ct.isPNode θ ∧
    isBr = ct.isBranchingPNode θ ∧
    (isBr = true → ∃ arr, pArr = some arr ∧ arr.size = W) ∧
    (isBr = false → pArr = none) ∧
    ∀ p ∈ cs, ValidAnnotations θ W p.2
termination_by t => sizeOf t
decreasing_by
  have hmem : sizeOf p < sizeOf cs := List.sizeOf_lt_of_mem ‹_›
  have h2lt : sizeOf p.2 < sizeOf p := by cases p; simp
  simp_wf; omega

/-- Stronger inductive bound: `spaceWords t + 1 ≤ 9 * nodeCount + branchingPNodeCount * W`,
where the `+ 1` pays for the incoming parent-to-child edge slot. -/
private theorem spaceWords_add_one_le (θ W : ℕ) :
    ∀ t : TrayTree β, t.ValidAnnotations θ W →
      t.spaceWords + 1 ≤
        9 * t.toCompactTrie.nodeCount + t.toCompactTrie.branchingPNodeCount θ * W
  | .leaf pos lo d, _ => by
    simp [spaceWords, toCompactTrie, CompactTrie.nodeCount_leaf,
      CompactTrie.branchingPNodeCount_leaf]
  | .internal d rep lo hi isP isBr pArr uChild cs, hval => by
    rw [ValidAnnotations] at hval
    obtain ⟨_, hisBr, hbr_some, hbr_none, hch⟩ := hval
    have hsum : ∀ l : List (PrevSym β × TrayTree β),
        (∀ p ∈ l, p.2.spaceWords + 1 ≤
          9 * p.2.toCompactTrie.nodeCount + p.2.toCompactTrie.branchingPNodeCount θ * W) →
        spaceWords.go l + l.length ≤
          9 * ((toCompactTrie.go l).map fun p => p.2.nodeCount).sum +
          ((toCompactTrie.go l).map fun p => p.2.branchingPNodeCount θ).sum * W := by
      intro l hl
      induction l with
      | nil => simp [spaceWords.go, toCompactTrie.go]
      | cons p rest ih =>
        rcases p with ⟨s, c⟩
        have hc : c.spaceWords + 1 ≤
            9 * c.toCompactTrie.nodeCount + c.toCompactTrie.branchingPNodeCount θ * W :=
          hl (s, c) List.mem_cons_self
        have hr := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
        simp only [spaceWords.go, toCompactTrie.go, List.map_cons, List.sum_cons,
          List.length_cons, Nat.mul_add, Nat.add_mul] at hr ⊢
        omega
    have hcs_sum := hsum cs fun p hp => spaceWords_add_one_le θ W p.2 (hch p hp)
    have hpArr_le : (pArr.map Array.size).getD 0 ≤
        (if ((CompactTrie.internal d rep lo hi (toCompactTrie.go cs)).isBranchingPNode θ)
          then 1 else 0) * W := by
      have hct_eq : (TrayTree.internal d rep lo hi isP isBr pArr none cs).toCompactTrie =
          CompactTrie.internal d rep lo hi (toCompactTrie.go cs) := rfl
      rw [← hct_eq, ← hisBr]
      cases hbr : isBr with
      | true =>
        obtain ⟨arr, rfl, hsz⟩ := hbr_some hbr
        simp [hsz]
      | false =>
        rw [hbr_none hbr]
        simp
    rw [spaceWords, toCompactTrie, CompactTrie.nodeCount_internal,
      CompactTrie.branchingPNodeCount_internal, Nat.mul_add, Nat.add_mul]
    omega
termination_by t => sizeOf t
decreasing_by
  have hmem : sizeOf p < sizeOf cs := List.sizeOf_lt_of_mem hp
  have h2lt : sizeOf p.2 < sizeOf p := by cases p; simp
  simp_wf; omega

/-- Total space of a valid `TrayTree` is bounded by
`9 * nodeCount + branchingPNodeCount * W`. -/
theorem spaceWords_le (θ W : ℕ) (t : TrayTree β) (hval : t.ValidAnnotations θ W) :
    t.spaceWords ≤
      9 * t.toCompactTrie.nodeCount + t.toCompactTrie.branchingPNodeCount θ * W := by
  have := spaceWords_add_one_le θ W t hval
  omega

end TrayTree

/-- **Definition 9 (`main.tex:383-391`)**: specification of the p-array `A(prev(v))` of length
`π + σ` at a branching p-node `u` of `PSTree(T)`.
Slots `0 .. π - 1` correspond to the `π` smallest elements of `Π` (the possible parameterized
symbols in `spe(P)`); slots `π .. π + σ - 1` correspond to `Σ_T` in lexicographical order.
Each entry stores the child index `k < u.children.length` whose first edge symbol equals
`prev(spe(v) ++ [x])[|v|]` (if such a child exists) and `none` otherwise. -/
def ValidPArray [Fintype α] [LinearOrder α] [LinearOrder β] (T : List (PSym α β))
    (u : CompactTrie β) (arr : Array (Option ℕ)) : Prop :=
  let v := (T.drop u.repLeaf).take u.depth
  ∃ hsz : arr.size = pi T + sigma T,
    (∀ (r : ℕ) (hr : r < pi T) (hcard : r < Fintype.card α),
      let nextSym := (prevEncode (speEncode v ++ [.param (nthParam r hcard)]))[u.depth]?
      match arr[r]'(by omega) with
      | none => ∀ pair ∈ u.children, some pair.1 ≠ nextSym
      | some k => ∃ hk : k < u.children.length, some u.children[k].1 = nextSym) ∧
    (∀ (s : ℕ) (hs : s < sigma T),
      let c := (sortedStatics T)[s]'(by rw [length_sortedStatics]; exact hs)
      match arr[pi T + s]'(by omega) with
      | none => ∀ pair ∈ u.children, pair.1 ≠ .static c
      | some k => ∃ hk : k < u.children.length, u.children[k].1 = .static c)

/-- Specification of the unique p-node child pointer stored at each non-branching p-node
(`main.tex:433-434`). -/
def ValidUniquePChild (θ : ℕ) (u : CompactTrie β)
    (ptr : Option (PrevSym β × ℕ)) : Prop :=
  (u.isPNode θ = true ∧ u.isBranchingPNode θ = false) →
    match ptr with
    | none => ∀ pair ∈ u.children, pair.2.isPNode θ = false
    | some (sym, k) =>
      ∃ hk : k < u.children.length,
        u.children[k].1 = sym ∧
        u.children[k].2.isPNode θ = true ∧
        ∀ j (hj : j < u.children.length), u.children[j].2.isPNode θ = true → j = k

/-- Full semantic validity of a `TrayTree` for text `T` (Definitions 9–10, `main.tex:383-406`). -/
def TrayTree.ValidFor [Fintype α] [LinearOrder α] [LinearOrder β] (T : List (PSym α β)) :
    TrayTree β → Prop
  | .leaf _ _ _ => True
  | .internal d rep lo hi isP isBr pArr uChild cs =>
    let ct := (TrayTree.internal d rep lo hi isP isBr pArr uChild cs).toCompactTrie
    let θ := max (sigma T) (pi T)
    isP = ct.isPNode θ ∧
    isBr = ct.isBranchingPNode θ ∧
    (isBr = true → ∃ arr, pArr = some arr ∧ ValidPArray T ct arr) ∧
    (isBr = false → pArr = none) ∧
    ValidUniquePChild θ ct uChild ∧
    ∀ p ∈ cs, p.2.ValidFor T
termination_by t => sizeOf t
decreasing_by
  have hmem : sizeOf p < sizeOf cs := List.sizeOf_lt_of_mem ‹_›
  have h2lt : sizeOf p.2 < sizeOf p := by cases p; simp
  simp_wf; omega

theorem TrayTree.ValidFor.toValidAnnotations [Fintype α] [LinearOrder α] [LinearOrder β]
    {T : List (PSym α β)} :
    ∀ {t : TrayTree β}, t.ValidFor T →
      t.ValidAnnotations (max (sigma T) (pi T)) (pi T + sigma T)
  | .leaf _ _ _, _ => by rw [ValidAnnotations]; trivial
  | .internal d rep lo hi isP isBr pArr uChild cs, hval => by
    rw [ValidFor] at hval
    rw [ValidAnnotations]
    obtain ⟨hisP, hisBr, hbr_some, hbr_none, _, hch⟩ := hval
    refine ⟨hisP, hisBr, fun hb => ?_, hbr_none, fun p hp => (hch p hp).toValidAnnotations⟩
    obtain ⟨arr, harr, hvp⟩ := hbr_some hb
    exact ⟨arr, harr, hvp.1⟩
termination_by t => sizeOf t
decreasing_by
  have hmem : sizeOf p < sizeOf cs := List.sizeOf_lt_of_mem hp
  have h2lt : sizeOf p.2 < sizeOf p := by cases p; simp
  simp_wf; omega

/-- **Definition 10 (`main.tex:404-406`)**: the Parameterized Suffix Tray `PSTray(T)`,
combining `PSA(T)`, `PLCP(T)`, `prev(T)`, and `PSTree(T)` augmented with p-arrays at branching
p-nodes and unique p-node child pointers at non-branching p-nodes. -/
structure PSTray (α β : Type*) [Fintype α] [LinearOrder α] [LinearOrder β]
    (T : List (PSym α β)) where
  /-- Precomputed `prev(T)` array of length `n` enabling `O(1)` access to `prev(T[i:])[k]`. -/
  prevT : Array (PrevSym β)
  /-- Parameterized suffix array `PSA(T)` of length `n`. -/
  psaArr : Array ℕ
  /-- Parameterized LCP array `PLCP(T)` of length `n`. -/
  plcpArr : Array ℕ
  /-- Augmented parameterized suffix tree `PSTree(T)` with p-arrays at branching p-nodes. -/
  tree : TrayTree β
  /-- `prevT` equals `prevEncode T`. -/
  prevT_eq : prevT.toList = prevEncode T
  /-- `psaArr` is `PSA(T)`. -/
  isPSA : IsPSA T psaArr.toList
  /-- `plcpArr` is `PLCP(T)`. -/
  plcp_eq : plcpArr.toList = plcp T psaArr.toList
  /-- Underlying compact trie is a valid `PSTree(T)`. -/
  validTree : ValidPSTree T psaArr.toList 0 T.length tree.toCompactTrie
  /-- Every branching p-node stores a valid p-array and every non-branching p-node stores its
  unique p-node child pointer. -/
  validTray : tree.ValidFor T

/-- Explicit word-space accounting of `PSTray(T)`:
`prevT` (`n`), `psaArr` (`n`), `plcpArr` (`n`), plus `tree.spaceWords`. -/
def PSTray.spaceWords [Fintype α] [LinearOrder α] [LinearOrder β] {T : List (PSym α β)}
    (tray : PSTray α β T) : ℕ :=
  tray.prevT.size + tray.psaArr.size + tray.plcpArr.size + tray.tree.spaceWords

/-- **Lemma 2 (`main.tex:417-420`)**:
For any `$`-terminated p-string `T` of length `n`, `PSTray(T)` occupies `O(n)` words of space
(explicitly `≤ 23 * n` words). -/
theorem lemma2_pstray_space_linear [Fintype α] [LinearOrder α] [LinearOrder β]
    {T : List (PSym α β)} {dollar : β} (hend : HasEndMarker T dollar)
    (tray : PSTray α β T) :
    tray.spaceWords ≤ 23 * T.length := by
  have hprev : tray.prevT.size = T.length := by
    rw [← Array.length_toList, tray.prevT_eq, length_prevEncode]
  have hpsa : tray.psaArr.size = T.length := by
    rw [← Array.length_toList, tray.isPSA.length_eq]
  have hplcp : tray.plcpArr.size = T.length := by
    rw [← Array.length_toList, tray.plcp_eq, length_plcp, tray.isPSA.length_eq]
  have hnodes : tray.tree.toCompactTrie.nodeCount ≤ 2 * T.length - 1 := by
    have h1 := CompactTrie.nodeCount_le_two_mul_leafCount_sub_one
      tray.tree.toCompactTrie tray.validTree.compact
    have hlc : tray.tree.toCompactTrie.leafCount = T.length := by
      simpa only [Nat.sub_zero] using tray.validTree.leafCount_eq
    rwa [hlc] at h1
  have hbr_mul : tray.tree.toCompactTrie.branchingPNodeCount (max (sigma T) (pi T)) *
      (pi T + sigma T) ≤ 2 * T.length := by
    have hlc : tray.tree.toCompactTrie.leafCount = T.length := by
      simpa only [Nat.sub_zero] using tray.validTree.leafCount_eq
    have h1 := CompactTrie.branchingPNodeCount_mul_le_leafCount (max (sigma T) (pi T))
      tray.tree.toCompactTrie
    rw [hlc] at h1
    have hmax : pi T + sigma T ≤ 2 * max (sigma T) (pi T) := by omega
    calc tray.tree.toCompactTrie.branchingPNodeCount (max (sigma T) (pi T)) * (pi T + sigma T)
        ≤ tray.tree.toCompactTrie.branchingPNodeCount (max (sigma T) (pi T)) *
            (2 * max (sigma T) (pi T)) := Nat.mul_le_mul_left _ hmax
      _ = 2 * (tray.tree.toCompactTrie.branchingPNodeCount (max (sigma T) (pi T)) *
            max (sigma T) (pi T)) := by ring_nf
      _ ≤ 2 * T.length := Nat.mul_le_mul_left 2 h1
  have htree := tray.tree.spaceWords_le (max (sigma T) (pi T)) (pi T + sigma T)
    tray.validTray.toValidAnnotations
  have hpos := hend.nonempty
  unfold PSTray.spaceWords
  omega

/-- Construct a `TrayTree` with valid p-arrays and unique p-node child pointers from any valid
`CompactTrie` (non-asymptotic reference construction; `O(n)` RAM construction from `PSTree(T)`
is proved in `Construction.lean`). -/
def buildTrayTreeRef [Fintype α] [LinearOrder α] [LinearOrder β] (T : List (PSym α β)) :
    CompactTrie β → TrayTree β
  | .leaf pos lo d => .leaf pos lo d
  | .internal d rep lo hi cs =>
    let ct := CompactTrie.internal d rep lo hi cs
    let θ := max (sigma T) (pi T)
    let isP := ct.isPNode θ
    let isBr := ct.isBranchingPNode θ
    let pArr : Option (Array (Option ℕ)) :=
      if isBr then
        let v := (T.drop rep).take d
        let pSlots := (List.range (pi T)).map fun r =>
          if hcard : r < Fintype.card α then
            let nextSym := (prevEncode (speEncode v ++ [.param (nthParam r hcard)]))[d]?
            cs.findIdx? fun pair => some pair.1 == nextSym
          else none
        let sSlots := (sortedStatics T).map fun c =>
          cs.findIdx? fun pair => pair.1 == .static c
        some (pSlots ++ sSlots).toArray
      else none
    let uChild : Option (PrevSym β × ℕ) :=
      if isP && !isBr then
        match cs.findIdx? fun pair => pair.2.isPNode θ with
        | none => none
        | some idx =>
          if h : idx < cs.length then some (cs[idx].1, idx) else none
      else none
    .internal d rep lo hi isP isBr pArr uChild (go cs)
where
  /-- Recursively annotate child subtrees. -/
  go : List (PrevSym β × CompactTrie β) → List (PrevSym β × TrayTree β)
    | [] => []
    | (s, c) :: rest => (s, buildTrayTreeRef T c) :: go rest

theorem toCompactTrie_buildTrayTreeRef [Fintype α] [LinearOrder α] [LinearOrder β]
    (T : List (PSym α β)) :
    ∀ u : CompactTrie β, (buildTrayTreeRef T u).toCompactTrie = u
  | .leaf _ _ _ => rfl
  | .internal d rep lo hi cs => by
    have hgo : ∀ l : List (PrevSym β × CompactTrie β),
        (∀ p ∈ l, (buildTrayTreeRef T p.2).toCompactTrie = p.2) →
        TrayTree.toCompactTrie.go (buildTrayTreeRef.go T l) = l := by
      intro l hl
      induction l with
      | nil => rfl
      | cons p rest ih =>
        rcases p with ⟨s, c⟩
        simp [buildTrayTreeRef.go, TrayTree.toCompactTrie.go, hl (s, c) List.mem_cons_self,
          ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))]
    simp only [buildTrayTreeRef, TrayTree.toCompactTrie]
    congr 1
    exact hgo cs fun p hp => toCompactTrie_buildTrayTreeRef T p.2
termination_by u => sizeOf u
decreasing_by
  have hmem : sizeOf p < sizeOf cs := List.sizeOf_lt_of_mem hp
  have h2lt : sizeOf p.2 < sizeOf p := by cases p; simp
  simp_wf; omega

private theorem findIdx?_spec {γ : Type*} (p : γ → Bool) (l : List γ) :
    match l.findIdx? p with
    | none => ∀ x ∈ l, p x = false
    | some k => ∃ hk : k < l.length, p l[k] = true ∧
        ∀ j (hj : j < k), p (l[j]'(lt_trans hj hk)) = false := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.findIdx?_cons]
    cases hpa : p a with
    | true =>
      simp only [↓reduceIte]
      exact ⟨Nat.zero_lt_succ _, hpa, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hfl : l.findIdx? p with
      | none =>
        rw [hfl] at ih
        simp only [Option.map_none]
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hm
        · exact hpa
        · exact ih x hm
      | some k =>
        rw [hfl] at ih
        obtain ⟨hk, hpk, hbefore⟩ := ih
        simp only [Option.map_some]
        refine ⟨Nat.succ_lt_succ hk, hpk, fun j hj => ?_⟩
        cases j with
        | zero => exact hpa
        | succ j => exact hbefore j (Nat.lt_of_succ_lt_succ hj)

/-- `buildTrayTreeRef T u` satisfies `TrayTree.ValidFor T` whenever `u` is a valid `PSTree`. -/
theorem validFor_buildTrayTreeRef [Fintype α] [LinearOrder α] [LinearOrder β]
    (T : List (PSym α β)) :
    ∀ u : CompactTrie β, (buildTrayTreeRef T u).ValidFor T
  | .leaf _ _ _ => by rw [buildTrayTreeRef, TrayTree.ValidFor]; trivial
  | .internal d rep lo hi cs => by
    have hct : (buildTrayTreeRef T (.internal d rep lo hi cs)).toCompactTrie =
        .internal d rep lo hi cs := toCompactTrie_buildTrayTreeRef T _
    set ct := CompactTrie.internal d rep lo hi cs
    set θ := max (sigma T) (pi T)
    rw [buildTrayTreeRef, TrayTree.ValidFor]
    have hct' : (TrayTree.internal d rep lo hi (ct.isPNode θ) (ct.isBranchingPNode θ)
        (if ct.isBranchingPNode θ = true then _ else none)
        (if (ct.isPNode θ && !ct.isBranchingPNode θ) = true then _ else none)
        (buildTrayTreeRef.go T cs)).toCompactTrie = ct := hct
    rw [hct']
    refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
    · intro hbr
      rw [hbr]; simp only [↓reduceIte]
      refine ⟨_, rfl, ?_⟩
      unfold ValidPArray
      refine ⟨by simp [length_sortedStatics], ?_, ?_⟩
      · intro r hr hcard
        simp only [CompactTrie.repLeaf_internal, CompactTrie.depth_internal,
          CompactTrie.children_internal, ct]
        rw [List.getElem_toArray,
          List.getElem_append_left (by simp only [List.length_map, List.length_range]; exact hr),
          List.getElem_map, List.getElem_range, dite_eq_left_of_eq_true (eq_true hcard)]
        have hspec := findIdx?_spec
          (fun pair : PrevSym β × CompactTrie β =>
            some pair.1 == (prevEncode (speEncode ((T.drop rep).take d) ++
              [.param (nthParam r hcard)]))[d]?) cs
        cases hfind : cs.findIdx? (fun pair =>
            some pair.1 == (prevEncode (speEncode ((T.drop rep).take d) ++
              [.param (nthParam r hcard)]))[d]?) with
        | none =>
          rw [hfind] at hspec
          intro pair hpm
          have hf := hspec pair hpm
          simpa using hf
        | some k =>
          rw [hfind] at hspec
          obtain ⟨hk, hpk, _⟩ := hspec
          exact ⟨hk, by simpa using hpk⟩
      · intro s hs
        simp only [CompactTrie.children_internal, ct]
        rw [List.getElem_toArray,
          List.getElem_append_right (by simp only [List.length_map, List.length_range]; omega)]
        simp only [List.length_map, List.length_range, Nat.add_sub_cancel_left, List.getElem_map]
        have hspec := findIdx?_spec
          (fun pair : PrevSym β × CompactTrie β =>
            pair.1 == .static ((sortedStatics T)[s]'(by rw [length_sortedStatics]; exact hs))) cs
        cases hfind : cs.findIdx? (fun pair =>
            pair.1 == .static ((sortedStatics T)[s]'(by rw [length_sortedStatics]; exact hs))) with
        | none =>
          rw [hfind] at hspec
          intro pair hpm
          have hf := hspec pair hpm
          simpa using hf
        | some k =>
          rw [hfind] at hspec
          obtain ⟨hk, hpk, _⟩ := hspec
          exact ⟨hk, by simpa using hpk⟩
    · intro hbr
      simp [hbr]
    · intro ⟨hisP, hisBr⟩
      have hcond : (ct.isPNode θ && !ct.isBranchingPNode θ) = true := by
        simp [θ, hisP, hisBr]
      rw [hcond]; simp only [↓reduceIte]
      have hlt2 : (cs.filter fun p => p.2.isPNode θ).length < 2 := by
        simp only [CompactTrie.isBranchingPNode_eq_decide, hisP, Bool.true_and,
          CompactTrie.pNodeChildCount_eq_filter_length, CompactTrie.children_internal, ct] at hisBr
        have hnot := of_decide_eq_false hisBr
        dsimp only [θ]
        omega
      have hspec := findIdx?_spec (fun pair : PrevSym β × CompactTrie β => pair.2.isPNode θ) cs
      cases hfind : cs.findIdx? (fun pair => pair.2.isPNode θ) with
      | none =>
        rw [hfind] at hspec
        simpa [CompactTrie.children_internal, ct] using hspec
      | some idx =>
        rw [hfind] at hspec
        obtain ⟨hidx, hpidx, hbefore⟩ := hspec
        dsimp only
        rw [dite_eq_left_of_eq_true (eq_true hidx)]
        refine ⟨hidx, rfl, hpidx, fun j hj hpj => ?_⟩
        by_contra hne
        have hlt_j : idx < j := by
          rcases lt_or_gt_of_ne hne with h1 | h2
          · exfalso
            have hbf := hbefore j h1
            simp only [CompactTrie.children_internal, ct] at hpj
            exact absurd (hbf.symm.trans hpj) (by decide)
          · exact h2
        -- Two distinct indices `idx < j` both satisfy `isPNode`, contradicting `hlt2`.
        have hge2 : ∀ (l : List (PrevSym β × CompactTrie β)) (p : PrevSym β × CompactTrie β → Bool)
            (a b : ℕ) (hab : a < b) (hb : b < l.length),
            p (l[a]'(by omega)) = true → p l[b] = true → 2 ≤ (l.filter p).length := by
          intro l p
          induction l with
          | nil => intro _ _ _ hb; simp at hb
          | cons x xs ihl =>
            intro a b hab hb ha hb'
            cases a with
            | zero =>
              cases b with
              | zero => omega
              | succ b =>
                simp only [List.getElem_cons_zero] at ha
                simp only [List.getElem_cons_succ] at hb'
                simp only [List.filter_cons, ha, ↓reduceIte, List.length_cons]
                have hmem : xs[b]'(by simpa using hb) ∈ xs.filter p :=
                  List.mem_filter.mpr ⟨List.getElem_mem _, hb'⟩
                have hpos := List.length_pos_of_mem hmem
                omega
            | succ a =>
              cases b with
              | zero => omega
              | succ b =>
                have hrec := ihl a b (by omega) (by simpa using hb) ha hb'
                simp only [List.filter_cons]
                split_ifs <;> simp <;> omega
        have := hge2 cs (fun pair => pair.2.isPNode θ) idx j hlt_j hj hpidx hpj
        omega
    · intro p hp
      have hmem_go : ∀ l : List (PrevSym β × CompactTrie β),
          (∀ q ∈ l, (buildTrayTreeRef T q.2).ValidFor T) →
          ∀ q ∈ buildTrayTreeRef.go T l, q.2.ValidFor T := by
        intro l hl
        induction l with
        | nil => intro _ hq; cases hq
        | cons x xs ihg =>
          rcases x with ⟨s, c⟩
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hm
          · exact hl (s, c) List.mem_cons_self
          · exact ihg (fun y hy => hl y (List.mem_cons_of_mem _ hy)) q hm
      exact hmem_go cs (fun q hq => validFor_buildTrayTreeRef T q.2) p hp
termination_by u => sizeOf u
decreasing_by
  have hmem : sizeOf q < sizeOf cs := List.sizeOf_lt_of_mem hq
  have h2lt : sizeOf q.2 < sizeOf q := by cases q; simp
  simp_wf; omega

/-- Construct the canonical `PSTray(T)` for any `$`-terminated text `T`. -/
def buildPSTrayRef [Fintype α] [LinearOrder α] [LinearOrder β] {T : List (PSym α β)} {dollar : β}
    (hend : HasEndMarker T dollar) : PSTray α β T where
  prevT := (prevEncode T).toArray
  psaArr := (psa T).toArray
  plcpArr := (plcp T (psa T)).toArray
  tree := buildTrayTreeRef T (psTree T)
  prevT_eq := by simp
  isPSA := by simpa using isPSA_psa T
  plcp_eq := by simp
  validTree := by
    rw [toCompactTrie_buildTrayTreeRef]
    simpa using validPSTree_psTree hend
  validTray := validFor_buildTrayTreeRef T (psTree T)

/-! ### Public Semantic API Lemmas for `TrayTree` and `PSTray` -/

theorem TrayTree.toCompactTrie_leaf (pos lo d : ℕ) :
    (TrayTree.leaf pos lo d : TrayTree β).toCompactTrie = .leaf pos lo d := by
  rw [TrayTree.toCompactTrie]

theorem TrayTree.toCompactTrie_internal (d rep lo hi : ℕ) (isP isBr : Bool)
    (pArr : Option (Array (Option ℕ))) (uChild : Option (PrevSym β × ℕ))
    (cs : List (PrevSym β × TrayTree β)) :
    (TrayTree.internal d rep lo hi isP isBr pArr uChild cs).toCompactTrie =
      .internal d rep lo hi (cs.map fun p => (p.1, p.2.toCompactTrie)) := by
  have hgo : ∀ l : List (PrevSym β × TrayTree β),
      TrayTree.toCompactTrie.go l = l.map fun p => (p.1, p.2.toCompactTrie) := by
    intro l
    induction l with
    | nil => rfl
    | cons p rest ih => rcases p with ⟨s, c⟩; simp [TrayTree.toCompactTrie.go, ih]
  rw [TrayTree.toCompactTrie, hgo]

theorem TrayTree.spaceWords_leaf (pos lo d : ℕ) :
    (TrayTree.leaf pos lo d : TrayTree β).spaceWords = 3 := by
  rw [TrayTree.spaceWords]

theorem TrayTree.spaceWords_internal (d rep lo hi : ℕ) (isP isBr : Bool)
    (pArr : Option (Array (Option ℕ))) (uChild : Option (PrevSym β × ℕ))
    (cs : List (PrevSym β × TrayTree β)) :
    (TrayTree.internal d rep lo hi isP isBr pArr uChild cs).spaceWords =
      7 + cs.length + (pArr.map Array.size).getD 0 + (cs.map fun p => p.2.spaceWords).sum := by
  have hgo : ∀ l : List (PrevSym β × TrayTree β),
      TrayTree.spaceWords.go l = (l.map fun p => p.2.spaceWords).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons p rest ih => rcases p with ⟨s, c⟩; simp [TrayTree.spaceWords.go, ih]
  rw [TrayTree.spaceWords, hgo]

theorem validPArray_iff [Fintype α] [LinearOrder α] [LinearOrder β] (T : List (PSym α β))
    (u : CompactTrie β) (arr : Array (Option ℕ)) :
    ValidPArray T u arr ↔
      let v := (T.drop u.repLeaf).take u.depth
      ∃ hsz : arr.size = pi T + sigma T,
        (∀ (r : ℕ) (hr : r < pi T) (hcard : r < Fintype.card α),
          let nextSym := (prevEncode (speEncode v ++ [.param (nthParam r hcard)]))[u.depth]?
          match arr[r]'(by omega) with
          | none => ∀ pair ∈ u.children, some pair.1 ≠ nextSym
          | some k => ∃ hk : k < u.children.length, some u.children[k].1 = nextSym) ∧
        (∀ (s : ℕ) (hs : s < sigma T),
          let c := (sortedStatics T)[s]'(by rw [length_sortedStatics]; exact hs)
          match arr[pi T + s]'(by omega) with
          | none => ∀ pair ∈ u.children, pair.1 ≠ .static c
          | some k => ∃ hk : k < u.children.length, u.children[k].1 = .static c) := by
  unfold ValidPArray; exact Iff.rfl

theorem validUniquePChild_iff (θ : ℕ) (u : CompactTrie β)
    (ptr : Option (PrevSym β × ℕ)) :
    ValidUniquePChild θ u ptr ↔
      ((u.isPNode θ = true ∧ u.isBranchingPNode θ = false) →
        match ptr with
        | none => ∀ pair ∈ u.children, pair.2.isPNode θ = false
        | some (sym, k) =>
          ∃ hk : k < u.children.length,
            u.children[k].1 = sym ∧
            u.children[k].2.isPNode θ = true ∧
            ∀ j (hj : j < u.children.length), u.children[j].2.isPNode θ = true → j = k) := by
  unfold ValidUniquePChild; exact Iff.rfl

theorem TrayTree.validFor_leaf [Fintype α] [LinearOrder α] [LinearOrder β]
    (T : List (PSym α β)) (pos lo d : ℕ) :
    (TrayTree.leaf pos lo d : TrayTree β).ValidFor T := by
  rw [TrayTree.ValidFor]; trivial

theorem TrayTree.validFor_internal_iff [Fintype α] [LinearOrder α] [LinearOrder β]
    (T : List (PSym α β)) (d rep lo hi : ℕ) (isP isBr : Bool)
    (pArr : Option (Array (Option ℕ))) (uChild : Option (PrevSym β × ℕ))
    (cs : List (PrevSym β × TrayTree β)) :
    (TrayTree.internal d rep lo hi isP isBr pArr uChild cs).ValidFor T ↔
      let ct := (TrayTree.internal d rep lo hi isP isBr pArr uChild cs).toCompactTrie
      let θ := max (sigma T) (pi T)
      isP = ct.isPNode θ ∧
      isBr = ct.isBranchingPNode θ ∧
      (isBr = true → ∃ arr, pArr = some arr ∧ ValidPArray T ct arr) ∧
      (isBr = false → pArr = none) ∧
      ValidUniquePChild θ ct uChild ∧
      ∀ p ∈ cs, p.2.ValidFor T := by
  rw [TrayTree.ValidFor]

theorem PSTray.spaceWords_eq [Fintype α] [LinearOrder α] [LinearOrder β] {T : List (PSym α β)}
    (tray : PSTray α β T) :
    tray.spaceWords =
      tray.prevT.size + tray.psaArr.size + tray.plcpArr.size + tray.tree.spaceWords := by
  rw [PSTray.spaceWords]

end PSTrayDef

end Papers.arxiv_2012_10092
