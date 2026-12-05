module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ji-Hwan Jung, Suh-Ryung Kim, Hyesun Yoon,
"On competition indices and periods of multipartite tournaments", arXiv:2012.08147 (v1),
https://arxiv.org/abs/2012.08147v1. Original paper copyright (c) 2020 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.MultipartiteTournament
public import PaperLib.Combinatorics.Digraph.Tournament

/-!
# Cycle Existence and Vertex-Pancyclicity in Strongly Connected Multipartite Tournaments

This helper module provides the indexed-cycle manipulation machinery and complete Lean proofs of
Bondy's cycle theorem and Volkmann's vertex-pancyclicity theorem for strongly connected
$k$-partite tournaments, supporting `Papers.arxiv_2012_08147.PrimitiveMultipartite`:

1. **Indexed-cycle transformations**:
   `castIndexedCycle`, `reverseIndexedCycle`, `rotateIndexedCycle`, `shortcutIndexedCycle`,
   `spliceIndexedCycle`, `insertIndexedCycle`, and shortest-path prefix extraction.
2. **Bondy's theorem (1976)**:
   every finite strongly connected $k$-partite tournament ($k \ge 3$) contains simple directed
   cycles of every length $3 \le m \le k$
   (`exists_isCycle_of_isMultipartiteTournament_of_isStronglyConnected`).
3. **Volkmann's theorem (2007) for longest cycle length $k$**:
   when no directed cycle exceeds length $k$, every vertex belongs to a simple directed cycle of
   every length $3 \le m \le k$ (`exists_isCycle_at_vertex_of_longest_cycle_eq_card`).

## Main declarations

- `Papers.arxiv_2012_08147.castIndexedCycle`, `Papers.arxiv_2012_08147.reverseIndexedCycle`,
  `Papers.arxiv_2012_08147.range_reverseIndexedCycle`
- `Papers.arxiv_2012_08147.exists_isCycle_of_isMultipartiteTournament_of_isStronglyConnected`
- `Papers.arxiv_2012_08147.exists_isCycle_at_vertex_of_longest_cycle_eq_card`

## Source correspondence

- `main.tex` (`arXiv:2012.08147v1`):
  - Section 4, lines 948–956 (Bondy's theorem, 1976):
    `exists_isCycle_of_isMultipartiteTournament_of_isStronglyConnected`.
  - Section 4, lines 956–962 (Volkmann's theorem, 2007, for longest cycle length $k$):
    `exists_isCycle_at_vertex_of_longest_cycle_eq_card`.

## Source discrepancy

None.
-/

@[expose] public section

open Function Relation

namespace Papers.arxiv_2012_08147

section CycleMachinery

variable {V : Type*}

private lemma three_le_length_of_isCycle_of_isOriented {D : Digraph V} (hor : D.IsOriented)
    {v : V} {c : TauCeti.ArrowWalk D.AdjHom v v} (hc : c.IsCycle) : 3 ≤ c.length := by
  have h2 : 2 ≤ c.length := hor.isLoopless.two_le_length_of_isCycle hc
  by_contra hlt
  have hc2 : c.length = 2 := by omega
  obtain ⟨C⟩ := (Digraph.exists_isCycle_length_eq_iff_nonempty_indexedCycle (by omega)).mp
    ⟨v, c, hc, hc2⟩
  exact hor.not_adj_symm (C.adj_step 0) (C.adj_step 1)

private lemma add_mod_eq_add_mod_imp {m s i j : ℕ} (hi : i < m) (hj : j < m)
    (h : (s + i) % m = (s + j) % m) : i = j := by
  have hs_lt : s % m < m := Nat.mod_lt _ (by omega)
  have h1 : (s % m + i) % m = (s % m + j) % m := by
    have ha : (s % m + i) % m = (s + i) % m := by rw [Nat.add_mod s i m, Nat.mod_eq_of_lt hi]
    have hb : (s % m + j) % m = (s + j) % m := by rw [Nat.add_mod s j m, Nat.mod_eq_of_lt hj]
    exact ha.trans (h.trans hb.symm)
  by_cases hsi : s % m + i < m <;> by_cases hsj : s % m + j < m
  · rw [Nat.mod_eq_of_lt hsi, Nat.mod_eq_of_lt hsj] at h1; omega
  · have hm_j : m ≤ s % m + j := by omega
    have hj_lt : s % m + j - m < m := by omega
    rw [Nat.mod_eq_of_lt hsi, Nat.mod_eq_sub_mod hm_j, Nat.mod_eq_of_lt hj_lt] at h1; omega
  · have hm_i : m ≤ s % m + i := by omega
    have hi_lt : s % m + i - m < m := by omega
    rw [Nat.mod_eq_sub_mod hm_i, Nat.mod_eq_of_lt hi_lt, Nat.mod_eq_of_lt hsj] at h1; omega
  · have hm_i : m ≤ s % m + i := by omega
    have hm_j : m ≤ s % m + j := by omega
    have hi_lt : s % m + i - m < m := by omega
    have hj_lt : s % m + j - m < m := by omega
    rw [Nat.mod_eq_sub_mod hm_i, Nat.mod_eq_of_lt hi_lt,
      Nat.mod_eq_sub_mod hm_j, Nat.mod_eq_of_lt hj_lt] at h1; omega

/-- Reindex an `IndexedCycle` along a propositional length equality `m = n`. -/
def castIndexedCycle {D : Digraph V} {m n : ℕ} (h : m = n) (C : D.IndexedCycle m) :
    D.IndexedCycle n := h ▸ C

/-- Reindexing an `IndexedCycle` along a length equality preserves its vertex range. -/
lemma range_castIndexedCycle {D : Digraph V} {m n : ℕ} (h : m = n) (C : D.IndexedCycle m) :
    Set.range (castIndexedCycle h C).vertex = Set.range C.vertex := by
  cases h; rfl

/-- Reverse an `IndexedCycle` in `D` into an `IndexedCycle` of the same length in `D.reverse`. -/
def reverseIndexedCycle {D : Digraph V} {m : ℕ} (C : D.IndexedCycle m) :
    D.reverse.IndexedCycle m where
  vertex i := C.vertex ⟨m - 1 - i.val, by have := i.isLt; omega⟩
  injective i j hij := by
    have h := congrArg Fin.val (C.injective hij)
    have := i.isLt; have := j.isLt; ext; dsimp at h; omega
  adj_step i := by
    rw [Digraph.reverse_adj]; have hi := i.isLt
    by_cases hlast : i.val + 1 < m
    · have h1 : (⟨m - 1 - (i.val + 1) % m, by omega⟩ : Fin m) =
          ⟨m - 1 - (i.val + 1), by omega⟩ := Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt hlast])
      have h2 : (⟨(m - 1 - (i.val + 1) + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
          ⟨m - 1 - i.val, by omega⟩ := Fin.ext (by
        dsimp; rw [show m - 1 - (i.val + 1) + 1 = m - 1 - i.val by omega,
          Nat.mod_eq_of_lt (by omega)])
      simpa [h1, h2] using C.adj_step ⟨m - 1 - (i.val + 1), by omega⟩
    · have h1 : (⟨m - 1 - (i.val + 1) % m, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ :=
        Fin.ext (by dsimp; rw [show i.val + 1 = m by omega, Nat.mod_self]; omega)
      have h2 : (⟨(m - 1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
          ⟨m - 1 - i.val, by omega⟩ :=
        Fin.ext (by dsimp; rw [show m - 1 + 1 = m by omega, Nat.mod_self]; omega)
      simpa [h1, h2] using C.adj_step ⟨m - 1, by omega⟩

/-- Reversing an `IndexedCycle` preserves its underlying set of vertices. -/
lemma range_reverseIndexedCycle {D : Digraph V} {m : ℕ} (C : D.IndexedCycle m) :
    Set.range (reverseIndexedCycle C).vertex = Set.range C.vertex := by
  ext x
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨⟨m - 1 - i.val, by have := i.isLt; omega⟩, hi⟩, fun ⟨j, hj⟩ ↦ ?_⟩
  refine ⟨⟨m - 1 - j.val, by have := j.isLt; omega⟩, ?_⟩
  simpa [reverseIndexedCycle, show m - 1 - (m - 1 - j.val) = j.val by have := j.isLt; omega]
    using hj

private def rotateIndexedCycle {D : Digraph V} {m : ℕ} (C : D.IndexedCycle m) (s : Fin m) :
    D.IndexedCycle m where
  vertex i := C.vertex ⟨(s.val + i.val) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt s.isLt)⟩
  injective i j hij :=
    Fin.ext (add_mod_eq_add_mod_imp i.isLt j.isLt (congrArg Fin.val (C.injective hij)))
  adj_step i := by
    have hstep := C.adj_step ⟨(s.val + i.val) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt s.isLt)⟩
    have heq : (⟨(s.val + (i.val + 1) % m) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt s.isLt)⟩ :
        Fin m) = ⟨((s.val + i.val) % m + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt s.isLt)⟩ := by
      ext; dsimp
      rw [Nat.add_mod s.val ((i.val + 1) % m) m, Nat.mod_mod, ← Nat.add_mod,
        Nat.add_mod ((s.val + i.val) % m) 1 m, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    exact heq ▸ hstep

private lemma range_rotateIndexedCycle {D : Digraph V} {m : ℕ} (C : D.IndexedCycle m) (s : Fin m) :
    Set.range (rotateIndexedCycle C s).vertex = Set.range C.vertex := by
  ext x
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨⟨(s.val + i.val) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt s.isLt)⟩, hi⟩,
    fun ⟨j, hj⟩ ↦ ?_⟩
  have hs := s.isLt; have hj' := j.isLt
  refine ⟨⟨(j.val + m - s.val) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt hs)⟩, ?_⟩
  rw [← hj]; dsimp [rotateIndexedCycle]
  have heq : (⟨(s.val + (j.val + m - s.val) % m) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt hs)⟩ :
      Fin m) = j := Fin.ext (by
    dsimp; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show s.val + (j.val + m - s.val) = j.val + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hj'])
  rw [heq]

private def shortcutIndexedCycle {D : Digraph V} {r d : ℕ} (C : D.IndexedCycle r)
    (hd : d + 2 ≤ r) (hadj : D.Adj (C.vertex ⟨0, by omega⟩) (C.vertex ⟨d + 1, by omega⟩)) :
    D.IndexedCycle (r - d) where
  vertex i := if i.val = 0 then C.vertex ⟨0, by omega⟩
    else C.vertex ⟨i.val + d, by have := i.isLt; omega⟩
  injective i j hij := by
    dsimp at hij; have := i.isLt; have := j.isLt
    split_ifs at hij with hi0 hj0 hj0
    · ext; omega
    · have := congrArg Fin.val (C.injective hij); dsimp at this; omega
    · have := congrArg Fin.val (C.injective hij); dsimp at this; omega
    · have := congrArg Fin.val (C.injective hij); dsimp at this; ext; omega
  adj_step i := by
    have hi := i.isLt; dsimp
    by_cases hi0 : i.val = 0
    · have hmod : (i.val + 1) % (r - d) = 1 := by
        rw [hi0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      simp only [hi0, ↓reduceIte]
      split_ifs with h0
      · have hmod0 : (0 + 1) % (r - d) = 1 := Nat.mod_eq_of_lt (by omega)
        omega
      · have h1 : (⟨(0 + 1) % (r - d) + d, by
            have hlt : (0 + 1) % (r - d) < r - d := Nat.mod_lt _ (by omega)
            omega⟩ : Fin r) = ⟨d + 1, by omega⟩ :=
          Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)
        exact h1 ▸ hadj
    · by_cases hlast : i.val + 1 < r - d
      · have hmod : (i.val + 1) % (r - d) = i.val + 1 := Nat.mod_eq_of_lt hlast
        have hnz : (i.val + 1) % (r - d) ≠ 0 := by rw [hmod]; omega
        simp only [hi0, ↓reduceIte]
        split_ifs with h2
        · exfalso; exact hnz h2
        · have hidx : (⟨(i.val + d + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) =
              ⟨(i.val + 1) % (r - d) + d, by omega⟩ :=
            Fin.ext (by dsimp; rw [hmod, Nat.mod_eq_of_lt (by omega)]; omega)
          exact hidx ▸ C.adj_step ⟨i.val + d, by omega⟩
      · have hieq : i.val + 1 = r - d := by omega
        have hmod : (i.val + 1) % (r - d) = 0 := by rw [hieq, Nat.mod_self]
        simp only [hi0, hmod, ↓reduceIte]
        have h1' : (⟨i.val + d, by omega⟩ : Fin r) = ⟨r - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have h2' : (⟨(r - 1 + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = ⟨0, by omega⟩ :=
          Fin.ext (by dsimp; rw [show r - 1 + 1 = r by omega, Nat.mod_self])
        have hstep := C.adj_step ⟨r - 1, by omega⟩
        have hstep' : D.Adj (C.vertex ⟨r - 1, by omega⟩) (C.vertex ⟨0, by omega⟩) :=
          h2' ▸ hstep
        exact h1'.symm ▸ hstep'

private def spliceIndexedCycle {D : Digraph V} {m a : ℕ} (C : D.IndexedCycle m)
    (ha1 : 1 ≤ a) (ham : a ≤ m) (xs : List V) (hxs_ne : xs ≠ []) (hxs_nodup : xs.Nodup)
    (hdisj : ∀ w ∈ xs, ∀ i : ℕ, (hi : i < a) → w ≠ C.vertex ⟨i, Nat.lt_of_lt_of_le hi ham⟩)
    (hstart : D.Adj (C.vertex ⟨a - 1, by omega⟩) (xs.head hxs_ne))
    (hchain : xs.IsChain D.Adj)
    (hend : D.Adj (xs.getLast hxs_ne) (C.vertex ⟨0, by omega⟩)) :
    D.IndexedCycle (a + xs.length) where
  vertex idx :=
    if hlt : idx.val < a then C.vertex ⟨idx.val, Nat.lt_of_lt_of_le hlt ham⟩
    else xs[idx.val - a]'(by have := idx.isLt; omega)
  injective i j hij := by
    dsimp at hij
    split_ifs at hij with hi hj hj
    · have hfin : (⟨i.val, Nat.lt_of_lt_of_le hi ham⟩ : Fin m) =
          ⟨j.val, Nat.lt_of_lt_of_le hj ham⟩ := C.injective hij
      exact Fin.ext (by simpa using congrArg Fin.val hfin)
    · exact absurd hij.symm (hdisj _ (List.getElem_mem _) i.val hi)
    · exact absurd hij (hdisj _ (List.getElem_mem _) j.val hj)
    · exact Fin.ext (by have := (List.Nodup.getElem_inj_iff hxs_nodup).mp hij; omega)
  adj_step idx := by
    have hidx := idx.isLt; have hb_pos : 0 < xs.length := List.length_pos_iff.mpr hxs_ne
    dsimp
    by_cases h1 : idx.val + 1 < a
    · have hmod : (idx.val + 1) % (a + xs.length) = idx.val + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hmod, show idx.val < a by omega, h1, ↓reduceDIte]
      have heq : (⟨(idx.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
          ⟨idx.val + 1, Nat.lt_of_lt_of_le h1 ham⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
      exact heq ▸ C.adj_step ⟨idx.val, by omega⟩
    · by_cases h2 : idx.val < a
      · have heq : idx.val = a - 1 := by omega
        have hmod : (idx.val + 1) % (a + xs.length) = a := by
          rw [show idx.val + 1 = a by omega, Nat.mod_eq_of_lt (by omega)]
        simp only [h2, hmod, lt_irrefl, ↓reduceDIte, Nat.sub_self,
          ← List.head_eq_getElem_zero hxs_ne]
        exact (show (⟨idx.val, Nat.lt_of_lt_of_le h2 ham⟩ : Fin m) = ⟨a - 1, by omega⟩ from
          Fin.ext heq) ▸ hstart
      · by_cases h3 : idx.val + 1 < a + xs.length
        · have hmod : (idx.val + 1) % (a + xs.length) = idx.val + 1 := Nat.mod_eq_of_lt h3
          simp only [h2, hmod, h1, ↓reduceDIte, show idx.val + 1 - a = idx.val - a + 1 by omega]
          exact (List.isChain_iff_getElem.mp hchain) (idx.val - a) (by omega)
        · have heq : idx.val + 1 = a + xs.length := by omega
          have hmod : (idx.val + 1) % (a + xs.length) = 0 := by rw [heq, Nat.mod_self]
          simp only [h2, hmod, show 0 < a by omega, ↓reduceDIte,
            show idx.val - a = xs.length - 1 by omega, ← List.getLast_eq_getElem hxs_ne]
          exact hend

private lemma mem_range_spliceIndexedCycle_left {D : Digraph V} {m a : ℕ} (C : D.IndexedCycle m)
    (ha1 : 1 ≤ a) (ham : a ≤ m) (xs : List V) (hxs_ne : xs ≠ []) (hxs_nodup : xs.Nodup)
    (hdisj : ∀ w ∈ xs, ∀ i : ℕ, (hi : i < a) → w ≠ C.vertex ⟨i, Nat.lt_of_lt_of_le hi ham⟩)
    (hstart : D.Adj (C.vertex ⟨a - 1, by omega⟩) (xs.head hxs_ne)) (hchain : xs.IsChain D.Adj)
    (hend : D.Adj (xs.getLast hxs_ne) (C.vertex ⟨0, by omega⟩)) {i : ℕ} (hi : i < a) :
    C.vertex ⟨i, Nat.lt_of_lt_of_le hi ham⟩ ∈ Set.range
      (spliceIndexedCycle C ha1 ham xs hxs_ne hxs_nodup hdisj hstart hchain hend).vertex := by
  refine ⟨⟨i, Nat.lt_of_lt_of_le hi (Nat.le_add_right a xs.length)⟩, ?_⟩
  simp only [spliceIndexedCycle, hi, ↓reduceDIte]

private lemma mem_range_spliceIndexedCycle_right {D : Digraph V} {m a : ℕ} (C : D.IndexedCycle m)
    (ha1 : 1 ≤ a) (ham : a ≤ m) (xs : List V) (hxs_ne : xs ≠ []) (hxs_nodup : xs.Nodup)
    (hdisj : ∀ w ∈ xs, ∀ i : ℕ, (hi : i < a) → w ≠ C.vertex ⟨i, Nat.lt_of_lt_of_le hi ham⟩)
    (hstart : D.Adj (C.vertex ⟨a - 1, by omega⟩) (xs.head hxs_ne)) (hchain : xs.IsChain D.Adj)
    (hend : D.Adj (xs.getLast hxs_ne) (C.vertex ⟨0, by omega⟩)) {w : V} (hw : w ∈ xs) :
    w ∈ Set.range
      (spliceIndexedCycle C ha1 ham xs hxs_ne hxs_nodup hdisj hstart hchain hend).vertex := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
  refine ⟨⟨a + i, Nat.add_lt_add_left hi a⟩, ?_⟩
  simp only [spliceIndexedCycle, show ¬ a + i < a by omega, ↓reduceDIte,
    show a + i - a = i by omega]

private lemma range_spliceIndexedCycle_subset {D : Digraph V} {m a : ℕ} (C : D.IndexedCycle m)
    (ha1 : 1 ≤ a) (ham : a ≤ m) (xs : List V) (hxs_ne : xs ≠ []) (hxs_nodup : xs.Nodup)
    (hdisj : ∀ w ∈ xs, ∀ i : ℕ, (hi : i < a) → w ≠ C.vertex ⟨i, Nat.lt_of_lt_of_le hi ham⟩)
    (hstart : D.Adj (C.vertex ⟨a - 1, by omega⟩) (xs.head hxs_ne)) (hchain : xs.IsChain D.Adj)
    (hend : D.Adj (xs.getLast hxs_ne) (C.vertex ⟨0, by omega⟩)) :
    Set.range (spliceIndexedCycle C ha1 ham xs hxs_ne hxs_nodup hdisj hstart hchain hend).vertex ⊆
      Set.range C.vertex ∪ {w | w ∈ xs} := by
  rintro x ⟨idx, rfl⟩; dsimp [spliceIndexedCycle]
  split_ifs with hlt
  · exact .inl ⟨⟨idx.val, Nat.lt_of_lt_of_le hlt ham⟩, rfl⟩
  · exact .inr (List.getElem_mem _)

private def insertIndexedCycle {D : Digraph V} {m : ℕ} (C : D.IndexedCycle m) (r : Fin m)
    {x : V} (hx : x ∉ Set.range C.vertex) (h1 : D.Adj (C.vertex r) x)
    (h2 : D.Adj x (C.vertex ⟨(r.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)⟩)) :
    D.IndexedCycle (m + 1) := by
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by have := r.isLt; omega)
  let s : Fin m := ⟨(r.val + 1) % m, Nat.mod_lt _ hm⟩
  let C' := rotateIndexedCycle C s
  have hlast : C'.vertex ⟨m - 1, by omega⟩ = C.vertex r := by
    dsimp [C', rotateIndexedCycle, s]; congr 1; ext; dsimp
    rw [Nat.mod_add_mod, show r.val + 1 + (m - 1) = r.val + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt r.isLt]
  have hfirst : C'.vertex ⟨0, hm⟩ = C.vertex s := by
    dsimp [C', rotateIndexedCycle, s]; congr 1; ext; dsimp; exact Nat.mod_eq_of_lt s.isLt
  exact spliceIndexedCycle C' hm le_rfl [x] (by simp) (List.nodup_singleton x)
    (fun w hw i _ heq ↦ hx (by
      rw [← range_rotateIndexedCycle C s]
      exact ⟨⟨i, by omega⟩, (List.mem_singleton.mp hw ▸ heq).symm⟩))
    (by simpa [hlast] using h1) (List.isChain_singleton x) (by simpa [hfirst] using h2)

private lemma prefixWalk_of_isPath {D : Digraph V} {a b : V} (p : TauCeti.ArrowWalk D.AdjHom a b)
    (hp : p.IsPath) (s : ℕ) (hs : s ≤ p.length) :
    ∃ q : TauCeti.ArrowWalk D.AdjHom a (p.vertices[s]'(by
      have hvl : p.vertices.length = p.length + 1 :=
        @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ a b p
      exact hvl ▸ Nat.lt_succ_of_le hs)),
      q.IsPath ∧ q.length = s := by
  have hvl : p.vertices.length = p.length + 1 :=
    @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ a b p
  change p.vertices.length = p.length + 1 at hvl
  have hnodup : p.vertices.Nodup := (TauCeti.ArrowWalk.isPath_def p).mp hp
  have hchain : p.vertices.IsChain D.Adj := Digraph.isChain_vertices p
  have h0 : p.vertices[0]'(by omega) = a := @Quiver.Path.getElem_vertices_zero V ⟨D.AdjHom⟩ a b p
  let ls := p.vertices.take (s + 1)
  have hls_ne : ls ≠ [] := by
    simp only [ls, ne_eq, List.take_eq_nil_iff, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      false_or]
    intro hnil; have : p.vertices.length = 0 := by simp [hnil]
    omega
  have hls_len : ls.length = s + 1 := by rw [List.length_take]; omega
  have hls_head : ls.head? = some a := by
    rw [List.head?_eq_some_head hls_ne, List.head_eq_getElem_zero hls_ne]; simp [ls, h0]
  have hls_last : ls.getLast? = some (p.vertices[s]'(by omega)) := by
    rw [List.getLast?_eq_some_getLast hls_ne, List.getLast_eq_getElem hls_ne]; simp [ls, hls_len]
  let q : TauCeti.ArrowWalk D.AdjHom a (p.vertices[s]'(by omega)) :=
    (D.arrowWalkEquiv a _).symm ⟨ls, hchain.take (s + 1), hls_head, hls_last⟩
  have hqv : q.vertices = ls := Digraph.vertices_arrowWalkEquiv_symm_apply _
  have hqlen_v : q.vertices.length = q.length + 1 :=
    @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ a (p.vertices[s]'(by omega)) q
  change q.vertices.length = q.length + 1 at hqlen_v
  refine ⟨q, (TauCeti.ArrowWalk.isPath_def q).mpr
    (hqv ▸ hnodup.sublist (List.take_sublist _ _)), ?_⟩
  rw [hqv, hls_len] at hqlen_v
  have hq_succ : q.length + 1 = s + 1 := hqlen_v.symm
  exact Nat.succ.inj hq_succ

private lemma forall_adj_or_forall_adj_of_not_mem_parts {ι : Type*} {part : V → ι}
    {D : Digraph V} (hmp : D.IsMultipartiteTournament part) {m : ℕ} (hm : 1 ≤ m)
    (C : D.IndexedCycle m) (hno : ¬ Nonempty (D.IndexedCycle (m + 1))) {x : V}
    (hpart : ∀ u ∈ Set.range C.vertex, part x ≠ part u) :
    (∀ u ∈ Set.range C.vertex, D.Adj u x) ∨ (∀ u ∈ Set.range C.vertex, D.Adj x u) := by
  have hx_notMem : x ∉ Set.range C.vertex := fun hx ↦ hpart x hx rfl
  have hstep : ∀ i : Fin m, D.Adj (C.vertex i) x →
      D.Adj (C.vertex ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩) x := fun i hix ↦ by
    let i' : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩
    rcases hmp.adj_or_adj_of_ne_part (hpart _ ⟨i', rfl⟩) with hxi' | hi'x
    · exact (hno ⟨insertIndexedCycle C i hx_notMem hix hxi'⟩).elim
    · exact hi'x
  by_cases h0 : D.Adj (C.vertex ⟨0, hm⟩) x
  · refine .inl ?_
    have hall : ∀ k : ℕ, (hk : k < m) → D.Adj (C.vertex ⟨k, hk⟩) x := fun k ↦ by
      induction k with
      | zero => exact fun _ ↦ h0
      | succ k ih => intro hk; simpa [Nat.mod_eq_of_lt hk] using hstep ⟨k, by omega⟩ (ih (by omega))
    rintro _ ⟨i, rfl⟩; exact hall i.val i.isLt
  · refine .inr ?_
    rintro _ ⟨i, rfl⟩
    refine (hmp.adj_or_adj_of_ne_part (hpart _ ⟨i, rfl⟩)).resolve_right fun hix ↦ h0 ?_
    have hall : ∀ d : ℕ, D.Adj (C.vertex ⟨(i.val + d) % m, Nat.mod_lt _ hm⟩) x := fun d ↦ by
      induction d with
      | zero => simpa [Nat.mod_eq_of_lt i.isLt] using hix
      | succ d ih =>
        have hprev := hstep ⟨(i.val + d) % m, Nat.mod_lt _ hm⟩ ih
        have hidx : (⟨((i.val + d) % m + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) =
            ⟨(i.val + (d + 1)) % m, Nat.mod_lt _ hm⟩ :=
          Fin.ext (by dsimp; rw [Nat.mod_add_mod, Nat.add_assoc])
        exact hidx ▸ hprev
    have hmod0 : (⟨(i.val + (m - i.val)) % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨0, hm⟩ :=
      Fin.ext (by dsimp; rw [show i.val + (m - i.val) = m by have := i.isLt; omega, Nat.mod_self])
    exact hmod0 ▸ hall (m - i.val)

private lemma min_path_tail_facts {E : Digraph V} {m : ℕ} (hm : 3 ≤ m)
    {C : E.IndexedCycle m} {z₀ v_end : V} (hC0 : C.vertex ⟨0, by omega⟩ = v_end)
    {d : ℕ} (hd : 2 ≤ d) (p : TauCeti.ArrowWalk E.AdjHom z₀ v_end) (hp_len : p.length = d) :
    let t := d - 1
    let hvl : p.vertices.length = d + 1 := by
      have h : p.vertices.length = p.length + 1 :=
        @Quiver.Path.vertices_length V ⟨E.AdjHom⟩ z₀ v_end p
      exact hp_len ▸ h
    E.Adj (p.vertices[t - 1]'(by omega)) (p.vertices[t]'(by omega)) ∧
      E.Adj (p.vertices[t]'(by omega)) (C.vertex ⟨0, by omega⟩) := by
  intro t hvl
  have hl_chain : p.vertices.IsChain E.Adj := Digraph.isChain_vertices p
  have hl_last : p.vertices[d]'(by omega) = C.vertex ⟨0, by omega⟩ := by
    have hne : p.vertices ≠ [] := @Quiver.Path.vertices_ne_nil V ⟨E.AdjHom⟩ z₀ v_end p
    have hgl := @Quiver.Path.vertices_getLast V ⟨E.AdjHom⟩ z₀ v_end p hne
    rw [List.getLast_eq_getElem] at hgl
    change p.vertices[p.vertices.length - 1]'(by omega) = v_end at hgl
    rw [hC0]; convert hgl using 2; omega
  refine ⟨?_, ?_⟩
  · simpa [t, show t - 1 + 1 = t by omega] using
      (List.isChain_iff_getElem.mp hl_chain) (t - 1) (by omega)
  · simpa [t, show t + 1 = d by omega, hl_last] using
      (List.isChain_iff_getElem.mp hl_chain) t (by omega)

end CycleMachinery

section BondyTheorem

variable {V : Type*}

private lemma egirth_ne_top_of_isMultipartiteTournament_of_isStronglyConnected
    {ι : Type*} {part : V → ι} {D : Digraph V} (hmp : D.IsMultipartiteTournament part)
    (hstrong : D.IsStronglyConnected) : D.egirth ≠ ⊤ := by
  obtain ⟨v⟩ := hmp.nonempty; obtain ⟨w, hpw⟩ := hmp.exists_ne_part v
  have hex_arc : ∃ a b : V, D.Adj a b := by
    rcases hmp.adj_or_adj_of_ne_part hpw with hwv | hvw
    exacts [⟨w, v, hwv⟩, ⟨v, w, hvw⟩]
  obtain ⟨a, b, hab⟩ := hex_arc
  obtain ⟨p⟩ := D.nonempty_arrowWalk_iff_reflTransGen.mpr (hstrong.reflTransGen b a)
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top (p.cons ⟨hab⟩).length)
    (D.egirth_le_length_of_closed_walk (p.cons ⟨hab⟩) (Nat.succ_pos _))

private lemma refute_bipartite_four_cycle_out {ι : Type*} {part : V → ι} {E : Digraph V}
    (hmpE : E.IsMultipartiteTournament part) (hscE : E.IsStronglyConnected)
    (hnotE : ∀ {x y z : V}, E.Adj x y → E.Adj y z → ¬ E.Adj z x)
    {A B : ι} (hAB : A ≠ B) (a₀ b₀ a₁ b₁ z₀ : V)
    (ha₀ : part a₀ = A) (hb₀ : part b₀ = B) (ha₁ : part a₁ = A) (hb₁ : part b₁ = B)
    (hab₀ : E.Adj a₀ b₀) (hba₀ : E.Adj b₀ a₁) (hab₁ : E.Adj a₁ b₁) (hba₁ : E.Adj b₁ a₀)
    (hz₀A : part z₀ ≠ A) (hz₀B : part z₀ ≠ B)
    (ha₀z : E.Adj a₀ z₀) (hb₀z : E.Adj b₀ z₀) (ha₁z : E.Adj a₁ z₀) (hb₁z : E.Adj b₁ z₀) :
    False := by
  have hdichR : ∀ w : V, part w ≠ A → part w ≠ B →
      (E.Adj a₀ w ∧ E.Adj b₀ w ∧ E.Adj a₁ w ∧ E.Adj b₁ w) ∨
        (E.Adj w a₀ ∧ E.Adj w b₀ ∧ E.Adj w a₁ ∧ E.Adj w b₁) := fun w hwA hwB ↦ by
    by_cases haw : E.Adj a₀ w
    · have hbw₁ := (hmpE.adj_iff_not_adj (hb₁ ▸ hwB.symm)).mpr (hnotE hba₁ haw)
      have haw₁ := (hmpE.adj_iff_not_adj (ha₁ ▸ hwA.symm)).mpr (hnotE hab₁ hbw₁)
      have hbw₀ := (hmpE.adj_iff_not_adj (hb₀ ▸ hwB.symm)).mpr (hnotE hba₀ haw₁)
      exact .inl ⟨haw, hbw₀, haw₁, hbw₁⟩
    · have hwa₀ := (hmpE.adj_iff_not_adj (ha₀ ▸ hwA)).mpr haw
      have hwb₀ := (hmpE.adj_iff_not_adj (hb₀ ▸ hwB)).mpr (hnotE hwa₀ hab₀)
      have hwa₁ := (hmpE.adj_iff_not_adj (ha₁ ▸ hwA)).mpr (hnotE hwb₀ hba₀)
      have hwb₁ := (hmpE.adj_iff_not_adj (hb₁ ▸ hwB)).mpr (hnotE hwa₁ hab₁)
      exact .inr ⟨hwa₀, hwb₀, hwa₁, hwb₁⟩
  let Rout : Set V := {z : V | part z ≠ A ∧ part z ≠ B ∧
    E.Adj a₀ z ∧ E.Adj b₀ z ∧ E.Adj a₁ z ∧ E.Adj b₁ z}
  let Aout : Set V := {u : V | part u = A ∧ (∃ z ∈ Rout, E.Adj z u) ∧ E.Adj b₀ u ∧ E.Adj b₁ u}
  let Bout : Set V := {u : V | part u = B ∧ (∃ z ∈ Rout, E.Adj z u) ∧ E.Adj a₀ u ∧ E.Adj a₁ u}
  let S : Set V := Rout ∪ Aout ∪ Bout
  have hz₀S : z₀ ∈ S := Or.inl (Or.inl ⟨hz₀A, hz₀B, ha₀z, hb₀z, ha₁z, hb₁z⟩)
  have ha₀_notS : a₀ ∉ S := by
    rintro ((hz | huA) | huB)
    · exact hz.1 ha₀
    · exact hmpE.isOriented.not_adj_symm hab₀ huA.2.2.1
    · exact hAB (ha₀.symm.trans huB.1)
  have hS_ne_univ : S ≠ Set.univ := fun hS_univ ↦ ha₀_notS (by rw [hS_univ]; exact Set.mem_univ a₀)
  obtain ⟨u, huS, w, hw_notS, huw⟩ := hscE.exists_adj_mem_notMem ⟨z₀, hz₀S⟩ hS_ne_univ
  apply hw_notS
  by_cases hwA : part w = A
  · refine Or.inl (Or.inr ⟨hwA, ?_⟩)
    rcases huS with (huR | huA) | huB
    · exact ⟨⟨u, huR, huw⟩,
        (hmpE.adj_iff_not_adj (hb₀ ▸ hwA ▸ hAB.symm)).mpr (hnotE huR.2.2.2.1 huw),
        (hmpE.adj_iff_not_adj (hb₁ ▸ hwA ▸ hAB.symm)).mpr (hnotE huR.2.2.2.2.2 huw)⟩
    · exact (hmpE.not_adj_of_part_eq (huA.1.trans hwA.symm) huw).elim
    · obtain ⟨z, hzR, hzu⟩ := huB.2.1
      have hzw := (hmpE.adj_iff_not_adj (hwA ▸ hzR.1)).mpr (hnotE hzu huw)
      exact ⟨⟨z, hzR, hzw⟩,
        (hmpE.adj_iff_not_adj (hb₀ ▸ hwA ▸ hAB.symm)).mpr (hnotE hzR.2.2.2.1 hzw),
        (hmpE.adj_iff_not_adj (hb₁ ▸ hwA ▸ hAB.symm)).mpr (hnotE hzR.2.2.2.2.2 hzw)⟩
  · by_cases hwB : part w = B
    · refine Or.inr ⟨hwB, ?_⟩
      rcases huS with (huR | huA) | huB
      · exact ⟨⟨u, huR, huw⟩,
          (hmpE.adj_iff_not_adj (ha₀ ▸ hwB ▸ hAB)).mpr (hnotE huR.2.2.1 huw),
          (hmpE.adj_iff_not_adj (ha₁ ▸ hwB ▸ hAB)).mpr (hnotE huR.2.2.2.2.1 huw)⟩
      · obtain ⟨z, hzR, hzu⟩ := huA.2.1
        have hzw := (hmpE.adj_iff_not_adj (hwB ▸ hzR.2.1)).mpr (hnotE hzu huw)
        exact ⟨⟨z, hzR, hzw⟩,
          (hmpE.adj_iff_not_adj (ha₀ ▸ hwB ▸ hAB)).mpr (hnotE hzR.2.2.1 hzw),
          (hmpE.adj_iff_not_adj (ha₁ ▸ hwB ▸ hAB)).mpr (hnotE hzR.2.2.2.2.1 hzw)⟩
      · exact (hmpE.not_adj_of_part_eq (huB.1.trans hwB.symm) huw).elim
    · refine Or.inl (Or.inl ⟨hwA, hwB, ?_⟩)
      rcases hdichR w hwA hwB with hC_w | hw_C
      · exact hC_w
      · rcases huS with (huR | huA) | huB
        · exact (hnotE huR.2.2.1 huw hw_C.1).elim
        · exact (hnotE huA.2.2.1 huw hw_C.2.1).elim
        · exact (hnotE huB.2.2.1 huw hw_C.1).elim

private lemma exists_indexedCycle_three_of_isStronglyConnected [Finite V] {ι : Type*}
    {part : V → ι} {D : Digraph V} (hmp : D.IsMultipartiteTournament part)
    (hstrong : D.IsStronglyConnected) (hk : 3 ≤ Nat.card ι) :
    Nonempty (D.IndexedCycle 3) := by
  have : Finite ι := Finite.of_surjective part hmp.surjective
  obtain ⟨v₀, c₀, hc₀, hlen_eg⟩ := D.exists_isCycle_length_eq_egirth_of_ne_top
    (egirth_ne_top_of_isMultipartiteTournament_of_isStronglyConnected hmp hstrong)
  set r := c₀.length
  have hr3 : 3 ≤ r := three_le_length_of_isCycle_of_isOriented hmp.isOriented hc₀
  have hmin : ∀ {t : ℕ}, 1 ≤ t → Nonempty (D.IndexedCycle t) → r ≤ t := fun ht ⟨Ct⟩ ↦ by
    obtain ⟨_, ct, hct, hct_len⟩ :=
      (Digraph.exists_isCycle_length_eq_iff_nonempty_indexedCycle ht).mpr ⟨Ct⟩
    exact hct_len ▸ Nat.cast_le.mp (hlen_eg ▸ D.egirth_le_length_of_isCycle hct)
  obtain ⟨C⟩ := (Digraph.exists_isCycle_length_eq_iff_nonempty_indexedCycle (by omega)).mp
    ⟨v₀, c₀, hc₀, rfl⟩
  by_cases hr_eq : r = 3
  · exact hr_eq ▸ ⟨C⟩
  exfalso
  have hr4 : 4 ≤ r := by omega
  have hC_step : ∀ i : ℕ, (hi : i + 1 < r) →
      D.Adj (C.vertex ⟨i, by omega⟩) (C.vertex ⟨i + 1, hi⟩) := fun i hi ↦ by
    have hidx : (⟨(i + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = ⟨i + 1, hi⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hi)
    exact hidx ▸ C.adj_step ⟨i, by omega⟩
  have hno_chord02 : part (C.vertex ⟨0, by omega⟩) = part (C.vertex ⟨2, by omega⟩) := by
    by_contra hne
    rcases hmp.adj_or_adj_of_ne_part hne with h02 | h20
    · exact absurd (hmin (t := r - 1) (by omega)
        ⟨shortcutIndexedCycle C (d := 1) (by omega) h02⟩) (by omega)
    · let C3 : D.IndexedCycle 3 :=
        { vertex := fun i ↦ C.vertex ⟨i.val, by have := i.isLt; omega⟩
          injective := fun i j hij ↦ by
            have hfin : (⟨i.val, by have := i.isLt; omega⟩ : Fin r) =
                ⟨j.val, by have := j.isLt; omega⟩ := C.injective hij
            exact Fin.ext (by simpa using congrArg Fin.val hfin)
          adj_step := fun i ↦ by
            fin_cases i
            · exact hC_step 0 (by omega)
            · exact hC_step 1 (by omega)
            · exact h20 }
      exact absurd (hmin (t := 3) (by omega) ⟨C3⟩) (by omega)
  have hr_eq4 : r = 4 := by
    by_contra hr_ne4
    have hr5 : 5 ≤ r := by omega
    have hno_chord03 : part (C.vertex ⟨0, by omega⟩) = part (C.vertex ⟨3, by omega⟩) := by
      by_contra hne
      rcases hmp.adj_or_adj_of_ne_part hne with h03 | h30
      · exact absurd (hmin (t := r - 2) (by omega)
          ⟨shortcutIndexedCycle C (d := 2) (by omega) h03⟩) (by omega)
      · let C4 : D.IndexedCycle 4 :=
          { vertex := fun i ↦ C.vertex ⟨i.val, by have := i.isLt; omega⟩
            injective := fun i j hij ↦ by
              have hfin : (⟨i.val, by have := i.isLt; omega⟩ : Fin r) =
                  ⟨j.val, by have := j.isLt; omega⟩ := C.injective hij
              exact Fin.ext (by simpa using congrArg Fin.val hfin)
            adj_step := fun i ↦ by
              fin_cases i
              · exact hC_step 0 (by omega)
              · exact hC_step 1 (by omega)
              · exact hC_step 2 (by omega)
              · exact h30 }
        exact absurd (hmin (t := 4) (by omega) ⟨C4⟩) (by omega)
    exact hmp.not_adj_of_part_eq (hno_chord02.symm.trans hno_chord03) (hC_step 2 (by omega))
  have hno3 : ¬ Nonempty (D.IndexedCycle 3) := fun h3 ↦ by
    have := hmin (t := 3) (by omega) h3; omega
  let C4 := castIndexedCycle hr_eq4 C
  have hC4_eq : ∀ i : Fin 4, C4.vertex i = C.vertex ⟨i.val, by omega⟩ := fun i ↦ by
    have hcast : ∀ {n : ℕ} (hn : n = 4) (C' : D.IndexedCycle n) (j : Fin 4),
        (castIndexedCycle hn C').vertex j = C'.vertex ⟨j.val, hn ▸ j.isLt⟩ := by
      rintro n rfl C' j; rfl
    exact hcast hr_eq4 C i
  have hp02 : part (C4.vertex 0) = part (C4.vertex 2) := by
    rw [hC4_eq 0, hC4_eq 2]; exact hno_chord02
  have hnot_tri : ∀ {x y z : V}, D.Adj x y → D.Adj y z → ¬ D.Adj z x := fun {x y z} hxy hyz hzx ↦
    hno3 ⟨{
      vertex := ![x, y, z]
      injective := by
        intro i j hij
        fin_cases i <;> fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two] at hij ⊢
        all_goals exact absurd hij (by
          first
          | exact hmp.isLoopless.ne_of_adj hxy
          | exact (hmp.isLoopless.ne_of_adj hzx).symm
          | exact (hmp.isLoopless.ne_of_adj hxy).symm
          | exact hmp.isLoopless.ne_of_adj hyz
          | exact hmp.isLoopless.ne_of_adj hzx
          | exact (hmp.isLoopless.ne_of_adj hyz).symm)
      adj_step := fun i ↦ by fin_cases i <;> assumption }⟩
  have hp13 : part (C4.vertex 1) = part (C4.vertex 3) := by
    by_contra hne
    rcases hmp.adj_or_adj_of_ne_part hne with h13 | h31
    · exact hnot_tri h13 (by simpa using C4.adj_step 3) (by simpa using C4.adj_step 0)
    · exact hnot_tri (by simpa using C4.adj_step 1) (by simpa using C4.adj_step 2) h31
  set A := part (C4.vertex 0); set B := part (C4.vertex 1)
  have hAB : A ≠ B := hmp.ne_part_of_adj (by simpa using C4.adj_step 0)
  have hex_third : ∃ x₀ : V, part x₀ ≠ A ∧ part x₀ ≠ B := by
    by_contra hall; push Not at hall
    have hsub : (Set.univ : Set ι) ⊆ ({A, B} : Set ι) := fun q _ ↦ by
      obtain ⟨x, rfl⟩ := hmp.surjective q
      by_cases hxA : part x = A; exacts [.inl hxA, .inr (hall x hxA)]
    have hle2 : Nat.card ι ≤ 2 := by
      rw [← Set.ncard_univ]
      calc (Set.univ : Set ι).ncard ≤ ({A, B} : Set ι).ncard :=
            Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ 2 := (Set.ncard_insert_le A {B}).trans (by simp)
    omega
  obtain ⟨x₀, hx₀A, hx₀B⟩ := hex_third
  by_cases hx₀_in : D.Adj (C4.vertex 0) x₀
  · have hb₁ := (hmp.adj_iff_not_adj (hp13 ▸ hx₀B.symm)).mpr
      (hnot_tri (by simpa using C4.adj_step 3) hx₀_in)
    have ha₁ := (hmp.adj_iff_not_adj (hp02 ▸ hx₀A.symm)).mpr
      (hnot_tri (by simpa using C4.adj_step 2) hb₁)
    have hb₀ := (hmp.adj_iff_not_adj hx₀B.symm).mpr
      (hnot_tri (by simpa using C4.adj_step 1) ha₁)
    exact refute_bipartite_four_cycle_out hmp hstrong hnot_tri hAB
      (C4.vertex 0) (C4.vertex 1) (C4.vertex 2) (C4.vertex 3) x₀
      rfl rfl hp02.symm hp13.symm (by simpa using C4.adj_step 0) (by simpa using C4.adj_step 1)
      (by simpa using C4.adj_step 2) (by simpa using C4.adj_step 3) hx₀A hx₀B hx₀_in hb₀ ha₁ hb₁
  · have hx₀_0 := (hmp.adj_iff_not_adj hx₀A).mpr hx₀_in
    have hx₀_1 := (hmp.adj_iff_not_adj hx₀B).mpr (hnot_tri hx₀_0 (by simpa using C4.adj_step 0))
    have hx₀_2 := (hmp.adj_iff_not_adj (hp02 ▸ hx₀A)).mpr
      (hnot_tri hx₀_1 (by simpa using C4.adj_step 1))
    have hx₀_3 := (hmp.adj_iff_not_adj (hp13 ▸ hx₀B)).mpr
      (hnot_tri hx₀_2 (by simpa using C4.adj_step 2))
    exact refute_bipartite_four_cycle_out hmp.reverse hstrong.reverse
      (fun hxy hyz hzx ↦ hnot_tri hzx hyz hxy) hAB
      (C4.vertex 0) (C4.vertex 3) (C4.vertex 2) (C4.vertex 1) x₀
      rfl hp13.symm hp02.symm rfl (by simpa using C4.adj_step 3) (by simpa using C4.adj_step 2)
      (by simpa using C4.adj_step 1) (by simpa using C4.adj_step 0) hx₀A hx₀B
      hx₀_0 hx₀_3 hx₀_2 hx₀_1

private lemma exists_replace_of_mid {ι : Type*} {part : V → ι} {D : Digraph V}
    (hmp : D.IsMultipartiteTournament part) {m : ℕ} (hm : 3 ≤ m) (C : D.IndexedCycle m)
    (hno : ¬ Nonempty (D.IndexedCycle (m + 1))) {x : V} (hx_not : x ∉ Set.range C.vertex)
    (hin : ∃ i : Fin m, D.Adj (C.vertex i) x) (hout : ∃ j : Fin m, D.Adj x (C.vertex j)) :
    ∃ C' : D.IndexedCycle m, x ∈ Set.range C'.vertex ∧
      Set.range C'.vertex ⊆ Set.range C.vertex ∪ {x} ∧
      (∃ y : V, y ∈ Set.range C.vertex ∧ y ∈ Set.range C'.vertex) ∧
      part '' Set.range C'.vertex ⊆ part '' Set.range C.vertex := by
  classical
  obtain ⟨i₀, hi₀⟩ := hin; obtain ⟨j₀, hj₀⟩ := hout
  let C₁ := rotateIndexedCycle C i₀
  have hC₁_range : Set.range C₁.vertex = Set.range C.vertex := range_rotateIndexedCycle C i₀
  have h0_in : D.Adj (C₁.vertex ⟨0, by omega⟩) x := by
    simpa [C₁, rotateIndexedCycle, Nat.mod_eq_of_lt i₀.isLt] using hi₀
  have hex_out : ∃ k : ℕ, ∃ hk : k < m, D.Adj x (C₁.vertex ⟨k, hk⟩) := by
    obtain ⟨j₁, hj₁⟩ : C.vertex j₀ ∈ Set.range C₁.vertex := hC₁_range ▸ ⟨j₀, rfl⟩
    exact ⟨j₁.val, j₁.isLt, hj₁ ▸ hj₀⟩
  set q := Nat.find hex_out
  obtain ⟨hq_lt, hxq⟩ := Nat.find_spec hex_out
  have hq_min : ∀ k < q, (hk : k < m) → ¬ D.Adj x (C₁.vertex ⟨k, hk⟩) :=
    fun k hk_lt hk_m hxk ↦ Nat.find_min hex_out hk_lt ⟨hk_m, hxk⟩
  have hq_ne0 : q ≠ 0 := fun h0 ↦
    hmp.isOriented.not_adj_symm h0_in ((Fin.ext h0 : (⟨q, hq_lt⟩ : Fin m) = ⟨0, by omega⟩) ▸ hxq)
  have hnot_qm1_x : ¬ D.Adj (C₁.vertex ⟨q - 1, by omega⟩) x := fun hqm1 ↦ by
    have hsucc : (⟨(q - 1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨q, hq_lt⟩ :=
      Fin.ext (by dsimp; rw [show q - 1 + 1 = q by omega, Nat.mod_eq_of_lt hq_lt])
    exact hno ⟨insertIndexedCycle C₁ ⟨q - 1, by omega⟩ (hC₁_range ▸ hx_not) hqm1 (hsucc ▸ hxq)⟩
  have hpart_qm1 : part (C₁.vertex ⟨q - 1, by omega⟩) = part x := by
    by_contra hne
    exact (hmp.adj_or_adj_of_ne_part hne).elim hnot_qm1_x (hq_min (q - 1) (by omega) (by omega))
  have hq_ge2 : 2 ≤ q := by
    by_contra hlt2
    have h0_eq : (⟨q - 1, by omega⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
    exact hmp.not_adj_of_part_eq (h0_eq ▸ hpart_qm1) h0_in
  have hpart_qm2_ne : part (C₁.vertex ⟨q - 2, by omega⟩) ≠ part x := by
    have hsucc : (⟨(q - 2 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨q - 1, by omega⟩ :=
      Fin.ext (by dsimp; rw [show q - 2 + 1 = q - 1 by omega, Nat.mod_eq_of_lt (by omega)])
    exact hpart_qm1 ▸ hmp.ne_part_of_adj (hsucc ▸ C₁.adj_step ⟨q - 2, by omega⟩)
  have hqm2_x : D.Adj (C₁.vertex ⟨q - 2, by omega⟩) x :=
    (hmp.adj_or_adj_of_ne_part hpart_qm2_ne).resolve_right (hq_min (q - 2) (by omega) (by omega))
  let C₂ := rotateIndexedCycle C₁ ⟨q, hq_lt⟩
  have hC₂_range : Set.range C₂.vertex = Set.range C.vertex :=
    (range_rotateIndexedCycle C₁ ⟨q, hq_lt⟩).trans hC₁_range
  have hC₂_0 : C₂.vertex ⟨0, by omega⟩ = C₁.vertex ⟨q, hq_lt⟩ := by
    dsimp [C₂, rotateIndexedCycle]; congr 1; ext; dsimp; exact Nat.mod_eq_of_lt hq_lt
  have hC₂_m2 : C₂.vertex ⟨m - 2, by omega⟩ = C₁.vertex ⟨q - 2, by omega⟩ := by
    dsimp [C₂, rotateIndexedCycle]; congr 1; ext; dsimp
    rw [show q + (m - 2) = (q - 2) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  let Cs := spliceIndexedCycle C₂ (a := m - 1) (by omega) (by omega) [x] (by simp)
    (List.nodup_singleton x)
    (fun w hw i _ heq ↦ hx_not (by
      rw [← hC₂_range]; exact ⟨⟨i, by omega⟩, (List.mem_singleton.mp hw ▸ heq).symm⟩))
    (by simpa [show m - 1 - 1 = m - 2 by omega, hC₂_m2] using hqm2_x)
    (List.isChain_singleton x) (by simpa [hC₂_0] using hxq)
  have hlen_eq : m - 1 + [x].length = m := by simp; omega
  let C' := castIndexedCycle hlen_eq Cs
  have hrange_eq : Set.range C'.vertex = Set.range Cs.vertex := range_castIndexedCycle hlen_eq Cs
  refine ⟨C', hrange_eq ▸ mem_range_spliceIndexedCycle_right _ _ _ _ _ _ _ _ _ _ (by simp),
    ?_, ?_, ?_⟩
  · rw [hrange_eq]; intro w hw
    rcases range_spliceIndexedCycle_subset _ _ _ _ _ _ _ _ _ _ hw with hwC₂ | hwx
    · exact .inl (hC₂_range ▸ hwC₂)
    · exact .inr (by simpa using hwx)
  · refine ⟨C₂.vertex ⟨0, by omega⟩, ?_, ?_⟩
    · rw [← hC₂_range]; exact ⟨⟨0, by omega⟩, rfl⟩
    · rw [hrange_eq]; exact mem_range_spliceIndexedCycle_left _ _ _ _ _ _ _ _ _ _ (by omega)
  · rw [hrange_eq]; rintro p ⟨w, hw, rfl⟩
    rcases range_spliceIndexedCycle_subset _ _ _ _ _ _ _ _ _ _ hw with hwC₂ | hwx
    · exact ⟨w, hC₂_range ▸ hwC₂, rfl⟩
    · rw [Set.mem_ofPred_eq, List.mem_singleton] at hwx; subst hwx
      refine ⟨C₁.vertex ⟨q - 1, by omega⟩, ?_, hpart_qm1⟩
      rw [← hC₁_range]; exact ⟨⟨q - 1, by omega⟩, rfl⟩

private lemma alternating_parts_of_not_splice_two {ι : Type*} {part : V → ι} {E : Digraph V}
    (hmpE : E.IsMultipartiteTournament part) {m : ℕ} (hm : 3 ≤ m) (C : E.IndexedCycle m)
    {ut1 ut : V} (hadj_ut1_ut : E.Adj ut1 ut) (hadj_ut_C0 : E.Adj ut (C.vertex ⟨0, by omega⟩))
    (hsub2a : ∀ j : Fin m,
      part (C.vertex ⟨(j.val + (m - 2)) % m, Nat.mod_lt _ (by omega)⟩) = part ut1 ∨
        part (C.vertex j) = part ut) :
    4 ≤ m ∧ m % 2 = 0 ∧ part ut1 ≠ part ut ∧
      (∀ k : ℕ, (hk : 2 * k < m) → part (C.vertex ⟨2 * k, hk⟩) = part ut1) ∧
      (∀ k : ℕ, (hk : 2 * k + 1 < m) → part (C.vertex ⟨2 * k + 1, hk⟩) = part ut) := by
  set A := part ut1; set B := part ut
  have hAB : A ≠ B := hmpE.ne_part_of_adj hadj_ut1_ut
  have hp0_ne_B : part (C.vertex ⟨0, by omega⟩) ≠ B := (hmpE.ne_part_of_adj hadj_ut_C0).symm
  have hpm2_eq_A : part (C.vertex ⟨m - 2, by omega⟩) = A := by
    simpa [Nat.mod_eq_of_lt (by omega : m - 2 < m), hp0_ne_B] using hsub2a ⟨0, by omega⟩
  have hpm1_ne_A : part (C.vertex ⟨m - 1, by omega⟩) ≠ A := by
    have hsucc : (⟨(m - 2 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨m - 1, by omega⟩ :=
      Fin.ext (by dsimp; rw [show m - 2 + 1 = m - 1 by omega, Nat.mod_eq_of_lt (by omega)])
    exact (hpm2_eq_A ▸ hmpE.ne_part_of_adj (hsucc ▸ C.adj_step ⟨m - 2, by omega⟩)).symm
  have hp1_eq_B : part (C.vertex ⟨1, by omega⟩) = B := by
    have h := hsub2a ⟨1, by omega⟩
    have hmod : (⟨(1 + (m - 2)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨m - 1, by omega⟩ :=
      Fin.ext (by dsimp; rw [show 1 + (m - 2) = m - 1 by omega, Nat.mod_eq_of_lt (by omega)])
    rw [hmod] at h; exact h.resolve_left hpm1_ne_A
  have hm_ge4 : 4 ≤ m := by
    by_contra hm_lt4
    have h12 : (⟨1, by omega⟩ : Fin m) = ⟨m - 2, by omega⟩ := Fin.ext (by dsimp; omega)
    exact hAB (hpm2_eq_A.symm.trans (h12 ▸ hp1_eq_B))
  have hodd_B : ∀ k : ℕ, (hk : 2 * k + 1 < m) → part (C.vertex ⟨2 * k + 1, hk⟩) = B := by
    intro k; induction k with
    | zero => intro _; exact hp1_eq_B
    | succ k ih =>
      intro hk; have h := hsub2a ⟨2 * (k + 1) + 1, hk⟩
      have hmod : (⟨(2 * (k + 1) + 1 + (m - 2)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
          ⟨2 * k + 1, by omega⟩ := Fin.ext (by
        dsimp; rw [show 2 * (k + 1) + 1 + (m - 2) = (2 * k + 1) + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
      rw [hmod, ih (by omega)] at h; exact h.resolve_left hAB.symm
  have hm_even : m % 2 = 0 := by
    by_contra hm_odd
    have hidx : (⟨2 * ((m - 3) / 2) + 1, by omega⟩ : Fin m) = ⟨m - 2, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    exact hAB (hpm2_eq_A.symm.trans (hidx ▸ hodd_B ((m - 3) / 2) (by omega)))
  have heven_A : ∀ k : ℕ, (hk : 2 * k < m) → part (C.vertex ⟨2 * k, hk⟩) = A := fun k hk ↦ by
    have hdesc : ∀ r : ℕ, (hr : m - 2 - 2 * r < m) → 2 * r ≤ m - 2 →
        part (C.vertex ⟨m - 2 - 2 * r, hr⟩) = A := fun r ↦ by
      induction r with
      | zero => intro _ _; simpa using hpm2_eq_A
      | succ r ih =>
        intro hr hle; have h := hsub2a ⟨m - 2 - 2 * r, by omega⟩
        have hmod : (⟨(m - 2 - 2 * r + (m - 2)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
            ⟨m - 2 - 2 * (r + 1), hr⟩ := Fin.ext (by
          dsimp; rw [show m - 2 - 2 * r + (m - 2) = (m - 2 - 2 * (r + 1)) + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
        rw [hmod] at h; exact h.resolve_right ((ih (by omega) (by omega)) ▸ hAB)
    have hidx : (⟨m - 2 - 2 * ((m - 2 - 2 * k) / 2), by omega⟩ : Fin m) = ⟨2 * k, hk⟩ :=
      Fin.ext (by dsimp; omega)
    exact hidx ▸ hdesc ((m - 2 - 2 * k) / 2) (by omega) (by omega)
  exact ⟨hm_ge4, hm_even, hAB, heven_A, hodd_B⟩

private lemma bondy_even_ut2_B_step {ι : Type*} {part : V → ι} {E : Digraph V}
    (hmpE : E.IsMultipartiteTournament part) {m : ℕ} (hm_ge4 : 4 ≤ m) (hm_even : m % 2 = 0)
    (hnoE : ¬ Nonempty (E.IndexedCycle (m + 1))) (z₀ : V) (P : Set ι) (hz₀P : part z₀ ∉ P)
    {C : E.IndexedCycle m} (hCP : part '' Set.range C.vertex ⊆ P)
    (hCz₀ : ∀ u ∈ Set.range C.vertex, E.Adj u z₀) {d : ℕ} {v_end : V}
    {p : TauCeti.ArrowWalk E.AdjHom z₀ v_end} (hp_path : p.IsPath)
    (hp_vl : p.vertices.length = d + 1) {t : ℕ} (ht3 : 3 ≤ t) (htd : t = d - 1)
    {ut2 ut1 ut : V} (hut2_eq : ut2 = p.vertices[t - 2]'(by omega))
    (hut2_notC : ut2 ∉ Set.range C.vertex) (hut1_notC : ut1 ∉ Set.range C.vertex)
    (hut_notC : ut ∉ Set.range C.vertex) (hnodup3 : [ut2, ut1, ut].Nodup)
    (hchain3 : ([ut2, ut1, ut] : List V).IsChain E.Adj)
    (hadj_ut_C0 : E.Adj ut (C.vertex ⟨0, by omega⟩))
    (hno_m4_ut2 : ¬ E.Adj ut2 (C.vertex ⟨m - 4, by omega⟩))
    {A B : ι} (hAB : A ≠ B) (hut2_B : part ut2 = B) (hut1_A : part ut1 = A) (hut_B : part ut = B)
    (heven_A : ∀ k : ℕ, (hk : 2 * k < m) → part (C.vertex ⟨2 * k, hk⟩) = A)
    (hodd_B : ∀ k : ℕ, (hk : 2 * k + 1 < m) → part (C.vertex ⟨2 * k + 1, hk⟩) = B) :
    ∃ (C' : E.IndexedCycle m) (w : V) (q : TauCeti.ArrowWalk E.AdjHom z₀ w),
      q.length < d - 1 ∧ part '' Set.range C'.vertex ⊆ P ∧
        (∀ u ∈ Set.range C'.vertex, E.Adj u z₀) ∧ w ∈ Set.range C'.vertex ∧ q.IsPath := by
  have hm4_even : part (C.vertex ⟨m - 4, by omega⟩) = A := by
    have hidx : (⟨2 * ((m - 4) / 2), by omega⟩ : Fin m) = ⟨m - 4, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    exact hidx ▸ heven_A ((m - 4) / 2) (by omega)
  have hadj_m4_ut2 : E.Adj (C.vertex ⟨m - 4, by omega⟩) ut2 :=
    (hmpE.adj_iff_not_adj (by rw [hm4_even, hut2_B]; exact hAB)).mpr hno_m4_ut2
  let C_new := spliceIndexedCycle C (a := m - 3) (by omega) (by omega) [ut2, ut1, ut]
    (by simp) hnodup3
    (fun w hw i _ heq ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact hut2_notC ⟨⟨i, by omega⟩, heq.symm⟩
      · exact hut1_notC ⟨⟨i, by omega⟩, heq.symm⟩
      · exact hut_notC ⟨⟨i, by omega⟩, heq.symm⟩)
    (by simpa [show m - 3 - 1 = m - 4 by omega] using hadj_m4_ut2)
    hchain3 hadj_ut_C0
  have hlen_new : m - 3 + ([ut2, ut1, ut] : List V).length = m := by simp; omega
  let C' := castIndexedCycle hlen_new C_new
  have hrange_eq : Set.range C'.vertex = Set.range C_new.vertex :=
    range_castIndexedCycle hlen_new C_new
  have hC'P : part '' Set.range C'.vertex ⊆ P := by
    rw [hrange_eq]; rintro q ⟨w, hw, rfl⟩
    rcases range_spliceIndexedCycle_subset _ _ _ _ _ _ _ _ _ _ hw with hwC | hwx
    · exact hCP ⟨w, hwC, rfl⟩
    · simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hwx
      rcases hwx with rfl | rfl | rfl
      · rw [hut2_B, ← hodd_B 0 (by omega)]
        exact hCP ⟨C.vertex ⟨1, by omega⟩, ⟨⟨1, by omega⟩, rfl⟩, rfl⟩
      · rw [hut1_A, ← heven_A 0 (by omega)]
        exact hCP ⟨C.vertex ⟨0, by omega⟩, ⟨⟨0, by omega⟩, rfl⟩, rfl⟩
      · rw [hut_B, ← hodd_B 0 (by omega)]
        exact hCP ⟨C.vertex ⟨1, by omega⟩, ⟨⟨1, by omega⟩, rfl⟩, rfl⟩
  have hC'0 : C.vertex ⟨0, by omega⟩ ∈ Set.range C'.vertex :=
    hrange_eq ▸ mem_range_spliceIndexedCycle_left _ _ _ _ _ _ _ _ _ _ (by omega)
  have hC'z₀ : ∀ u ∈ Set.range C'.vertex, E.Adj u z₀ := by
    rcases forall_adj_or_forall_adj_of_not_mem_parts hmpE (by omega) C' hnoE
        (fun u hu heq ↦ hz₀P (heq ▸ hC'P ⟨u, hu, rfl⟩)) with h | h
    · exact h
    · exact (hmpE.isOriented.not_adj_symm (hCz₀ _ ⟨⟨0, by omega⟩, rfl⟩) (h _ hC'0)).elim
  have hplen : p.length = d := by
    have h : p.vertices.length = p.length + 1 :=
      @Quiver.Path.vertices_length V ⟨E.AdjHom⟩ z₀ v_end p
    omega
  obtain ⟨q, hq_path, hq_len⟩ := prefixWalk_of_isPath p hp_path (t - 2) (by omega)
  refine ⟨C', p.vertices[t - 2]'(by omega), q, by omega, hC'P, hC'z₀, ?_, hq_path⟩
  rw [← hut2_eq, hrange_eq]
  exact mem_range_spliceIndexedCycle_right _ _ _ _ _ _ _ _ _ _ (by simp)

private lemma bondy_even_tail_step {ι : Type*} {part : V → ι} {E : Digraph V}
    (hmpE : E.IsMultipartiteTournament part) {m : ℕ} (hm : 3 ≤ m) (hm_ge4 : 4 ≤ m)
    (hm_even : m % 2 = 0) (hnoE : ¬ Nonempty (E.IndexedCycle (m + 1))) (z₀ : V) (P : Set ι)
    (hz₀P : part z₀ ∉ P) {C : E.IndexedCycle m} (hCP : part '' Set.range C.vertex ⊆ P)
    (hCz₀ : ∀ u ∈ Set.range C.vertex, E.Adj u z₀) {d : ℕ} (hd_ge2 : 2 ≤ d)
    {v_end : V} (hC0 : C.vertex ⟨0, by omega⟩ = v_end)
    {p : TauCeti.ArrowWalk E.AdjHom z₀ v_end} (hp_path : p.IsPath) (hp_len : p.length = d)
    (hnot_mem_C : ∀ (s : ℕ) (hs : s < d),
      p.vertices[s]'(by
        have hvl : p.vertices.length = p.length + 1 :=
          @Quiver.Path.vertices_length V ⟨E.AdjHom⟩ z₀ v_end p
        omega) ∉ Set.range C.vertex)
    (hno_arc_to_C : ∀ (s : ℕ) (hs : s < d - 1) (i : Fin m),
      ¬ E.Adj (p.vertices[s]'(by
        have hvl : p.vertices.length = p.length + 1 :=
          @Quiver.Path.vertices_length V ⟨E.AdjHom⟩ z₀ v_end p
        omega)) (C.vertex i))
    {A B : ι} (hAB : A ≠ B)
    (heven_A : ∀ k : ℕ, (hk : 2 * k < m) → part (C.vertex ⟨2 * k, hk⟩) = A)
    (hodd_B : ∀ k : ℕ, (hk : 2 * k + 1 < m) → part (C.vertex ⟨2 * k + 1, hk⟩) = B)
    (hut1_eqA : part (p.vertices[d - 2]'(by
      have hvl : p.vertices.length = p.length + 1 :=
        @Quiver.Path.vertices_length V ⟨E.AdjHom⟩ z₀ v_end p
      omega)) = A)
    (hut_eqB : part (p.vertices[d - 1]'(by
      have hvl : p.vertices.length = p.length + 1 :=
        @Quiver.Path.vertices_length V ⟨E.AdjHom⟩ z₀ v_end p
      omega)) = B) :
    ∃ (C' : E.IndexedCycle m) (w : V) (q : TauCeti.ArrowWalk E.AdjHom z₀ w),
      q.length < d - 1 ∧ part '' Set.range C'.vertex ⊆ P ∧
        (∀ u ∈ Set.range C'.vertex, E.Adj u z₀) ∧ w ∈ Set.range C'.vertex ∧ q.IsPath := by
  have hvl : p.vertices.length = d + 1 := by
    have h : p.vertices.length = p.length + 1 :=
      @Quiver.Path.vertices_length V ⟨E.AdjHom⟩ z₀ v_end p
    exact hp_len ▸ h
  have hl_nodup : p.vertices.Nodup := (TauCeti.ArrowWalk.isPath_def p).mp hp_path
  have hl_chain : p.vertices.IsChain E.Adj := Digraph.isChain_vertices p
  have hl_0 : p.vertices[0]'(by omega) = z₀ :=
    @Quiver.Path.getElem_vertices_zero V ⟨E.AdjHom⟩ z₀ v_end p
  set t := d - 1
  have ht_lt : t < p.vertices.length := by omega
  have ht1_lt : t - 1 < p.vertices.length := by omega
  let ut := p.vertices[t]'ht_lt; let ut1 := p.vertices[t - 1]'ht1_lt
  have hut_notC := hnot_mem_C t (by omega); have hut1_notC := hnot_mem_C (t - 1) (by omega)
  obtain ⟨hadj_ut1_ut, hadj_ut_C0⟩ := min_path_tail_facts hm hC0 hd_ge2 p hp_len
  have hut1_ut_ne : ut1 ≠ ut := hmpE.isLoopless.ne_of_adj hadj_ut1_ut
  have hchain_two : ([ut1, ut] : List V).IsChain E.Adj :=
    List.isChain_cons_cons.mpr ⟨hadj_ut1_ut, List.isChain_singleton ut⟩
  have hut1_eqA' : part ut1 = A := by
    have hidx : ut1 = p.vertices[d - 2]'(by omega) := by
      simp only [ut1, t]; congr 1
    exact hidx ▸ hut1_eqA
  have hut_eqB' : part ut = B := hut_eqB
  have ht_ge2 : 2 ≤ t := by
    by_contra ht_lt2
    have hut1_eq : ut1 = z₀ := by
      have hidx : p.vertices[t - 1]'ht1_lt = p.vertices[0]'(by omega) := by congr 1; omega
      exact hidx.trans hl_0
    exact hz₀P ((hut1_eq ▸ hut1_eqA') ▸ heven_A 0 (by omega) ▸
      hCP ⟨C.vertex ⟨0, by omega⟩, ⟨⟨0, by omega⟩, rfl⟩, rfl⟩)
  by_cases ht2 : t = 2
  · have h01' : z₀ ≠ ut1 := fun h ↦ by
      have h' : p.vertices[0]'(by omega) = p.vertices[1]'(by omega) := by
        simpa [hl_0, ut1, ht2] using h
      exact absurd ((List.Nodup.getElem_inj_iff hl_nodup).mp h') (by omega)
    have h02' : z₀ ≠ ut := fun h ↦ by
      have h' : p.vertices[0]'(by omega) = p.vertices[2]'(by omega) := by
        simpa [hl_0, ut, ht2] using h
      exact absurd ((List.Nodup.getElem_inj_iff hl_nodup).mp h') (by omega)
    let C_big := spliceIndexedCycle C (a := m - 2) (by omega) (by omega) [z₀, ut1, ut]
      (by simp) (by simp [h01', h02', hut1_ut_ne])
      (fun w hw i _ heq ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl
        · exact hz₀P (heq ▸ hCP ⟨C.vertex ⟨i, by omega⟩, ⟨⟨i, by omega⟩, rfl⟩, rfl⟩)
        · exact hut1_notC ⟨⟨i, by omega⟩, heq.symm⟩
        · exact hut_notC ⟨⟨i, by omega⟩, heq.symm⟩)
      (hCz₀ _ ⟨⟨m - 3, by omega⟩, rfl⟩)
      (List.isChain_cons_cons.mpr ⟨by
        simpa [hl_0, ut1, ht2] using (List.isChain_iff_getElem.mp hl_chain) 0 (by omega),
        hchain_two⟩)
      hadj_ut_C0
    exact (hnoE ⟨castIndexedCycle (by simp; omega) C_big⟩).elim
  · have ht3 : 3 ≤ t := by omega
    have ht2_lt : t - 2 < p.vertices.length := by omega
    let ut2 := p.vertices[t - 2]'ht2_lt
    have hut2_notC := hnot_mem_C (t - 2) (by omega)
    have hadj_ut2_ut1 : E.Adj ut2 ut1 := by
      simpa [ut2, ut1, show t - 2 + 1 = t - 1 by omega] using
        (List.isChain_iff_getElem.mp hl_chain) (t - 2) (by omega)
    have hnodup3 : [ut2, ut1, ut].Nodup := by
      have ha : ut2 ≠ ut1 := fun h ↦ absurd ((List.Nodup.getElem_inj_iff hl_nodup).mp h) (by omega)
      have hb : ut2 ≠ ut := fun h ↦ absurd ((List.Nodup.getElem_inj_iff hl_nodup).mp h) (by omega)
      simp [ha, hb, hut1_ut_ne]
    have hchain3 : ([ut2, ut1, ut] : List V).IsChain E.Adj :=
      List.isChain_cons_cons.mpr ⟨hadj_ut2_ut1, hchain_two⟩
    by_cases hut2_B : part ut2 = B
    · exact bondy_even_ut2_B_step hmpE hm_ge4 hm_even hnoE z₀ P hz₀P hCP hCz₀ hp_path hvl ht3
        rfl rfl hut2_notC hut1_notC hut_notC hnodup3 hchain3 hadj_ut_C0
        (hno_arc_to_C (t - 2) (by omega) ⟨m - 4, by omega⟩) hAB hut2_B hut1_eqA' hut_eqB'
        heven_A hodd_B
    · have hm3_odd : part (C.vertex ⟨m - 3, by omega⟩) = B := by
        have hidx : (⟨2 * ((m - 4) / 2) + 1, by omega⟩ : Fin m) = ⟨m - 3, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        exact hidx ▸ hodd_B ((m - 4) / 2) (by omega)
      have hadj_m3_ut2 : E.Adj (C.vertex ⟨m - 3, by omega⟩) ut2 :=
        (hmpE.adj_iff_not_adj (by rw [hm3_odd]; exact Ne.symm hut2_B)).mpr
          (hno_arc_to_C (t - 2) (by omega) ⟨m - 3, by omega⟩)
      let C_big := spliceIndexedCycle C (a := m - 2) (by omega) (by omega) [ut2, ut1, ut]
        (by simp) hnodup3
        (fun w hw i _ heq ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl
          · exact hut2_notC ⟨⟨i, by omega⟩, heq.symm⟩
          · exact hut1_notC ⟨⟨i, by omega⟩, heq.symm⟩
          · exact hut_notC ⟨⟨i, by omega⟩, heq.symm⟩)
        (by simpa [show m - 2 - 1 = m - 3 by omega] using hadj_m3_ut2)
        hchain3 hadj_ut_C0
      exact (hnoE ⟨castIndexedCycle (by simp; omega) C_big⟩).elim

private lemma refute_bondy_min_walk {ι : Type*} {part : V → ι} {E : Digraph V}
    (hmpE : E.IsMultipartiteTournament part) (hscE : E.IsStronglyConnected)
    {m : ℕ} (hm : 3 ≤ m) (hnoE : ¬ Nonempty (E.IndexedCycle (m + 1)))
    (z₀ : V) (P : Set ι) (hz₀P : part z₀ ∉ P) (Ci : E.IndexedCycle m)
    (hCiP : part '' Set.range Ci.vertex ⊆ P) (hCiz₀ : ∀ u ∈ Set.range Ci.vertex, E.Adj u z₀) :
    False := by
  classical
  have hex_d : ∃ d : ℕ, ∃ (C : E.IndexedCycle m) (v : V) (p : TauCeti.ArrowWalk E.AdjHom z₀ v),
      part '' Set.range C.vertex ⊆ P ∧ (∀ u ∈ Set.range C.vertex, E.Adj u z₀) ∧
        v ∈ Set.range C.vertex ∧ p.IsPath ∧ p.length = d := by
    have hed := E.edist_ne_top_iff_reflTransGen.mpr
      (hscE.reflTransGen z₀ (Ci.vertex ⟨0, by omega⟩))
    obtain ⟨p₀, hp₀⟩ := E.exists_arrowWalk_length_eq_edist_of_ne_top hed
    obtain ⟨p, hp_path, _⟩ := E.edist_le_iff_exists_isPath.mp hp₀.symm.le
    exact ⟨p.length, Ci, Ci.vertex ⟨0, by omega⟩, p, hCiP, hCiz₀, ⟨⟨0, by omega⟩, rfl⟩,
      hp_path, rfl⟩
  set d := Nat.find hex_d
  obtain ⟨C_raw, v_end, p, hCP_raw, hCz₀_raw, hv_mem, hp_path, hp_len⟩ := Nat.find_spec hex_d
  have hd_min : ∀ d' < d, ¬ ∃ (C' : E.IndexedCycle m) (v' : V)
      (p' : TauCeti.ArrowWalk E.AdjHom z₀ v'),
      part '' Set.range C'.vertex ⊆ P ∧ (∀ u ∈ Set.range C'.vertex, E.Adj u z₀) ∧
        v' ∈ Set.range C'.vertex ∧ p'.IsPath ∧ p'.length = d' :=
    fun d' hd' ↦ Nat.find_min hex_d hd'
  obtain ⟨s₀, hs₀⟩ := hv_mem
  let C := rotateIndexedCycle C_raw s₀
  have hC_range : Set.range C.vertex = Set.range C_raw.vertex := range_rotateIndexedCycle C_raw s₀
  have hCP : part '' Set.range C.vertex ⊆ P := hC_range.symm ▸ hCP_raw
  have hCz₀ : ∀ u ∈ Set.range C.vertex, E.Adj u z₀ := hC_range.symm ▸ hCz₀_raw
  have hC0 : C.vertex ⟨0, by omega⟩ = v_end := by
    simpa [C, rotateIndexedCycle, Nat.mod_eq_of_lt s₀.isLt] using hs₀
  have hl_len : p.vertices.length = d + 1 := by
    have hvl : p.vertices.length = p.length + 1 :=
      @Quiver.Path.vertices_length V ⟨E.AdjHom⟩ z₀ v_end p
    omega
  have hl_chain : p.vertices.IsChain E.Adj := Digraph.isChain_vertices p
  have hl_0 : p.vertices[0]'(by omega) = z₀ :=
    @Quiver.Path.getElem_vertices_zero V ⟨E.AdjHom⟩ z₀ v_end p
  have hl_last : p.vertices[d]'(by omega) = C.vertex ⟨0, by omega⟩ := by
    have hne : p.vertices ≠ [] := @Quiver.Path.vertices_ne_nil V ⟨E.AdjHom⟩ z₀ v_end p
    have hgl := @Quiver.Path.vertices_getLast V ⟨E.AdjHom⟩ z₀ v_end p hne
    rw [List.getLast_eq_getElem] at hgl
    change p.vertices[p.vertices.length - 1]'(by omega) = v_end at hgl
    rw [hC0]; convert hgl using 2; omega
  have hnot_mem_C : ∀ (s : ℕ) (hs : s < d), p.vertices[s]'(by omega) ∉ Set.range C.vertex :=
    fun s hs hmem ↦ by
      obtain ⟨q, hq_path, hq_len⟩ := prefixWalk_of_isPath p hp_path s (by omega)
      exact hd_min s hs ⟨C, p.vertices[s]'(by omega), q, hCP, hCz₀, hmem, hq_path, hq_len⟩
  have hd_ge2 : 2 ≤ d := by
    by_contra hd_lt2; rcases (by omega : d = 0 ∨ d = 1) with hd0 | hd1
    · have hz0_eq : z₀ = C.vertex ⟨0, by omega⟩ := by simpa [hd0, hl_0] using hl_last
      exact hmpE.isLoopless.not_adj_self z₀ (hz0_eq ▸ hCz₀ _ ⟨⟨0, by omega⟩, rfl⟩)
    · have hc0 := (List.isChain_iff_getElem.mp hl_chain) 0 (by omega)
      have h1_eq : p.vertices[1]'(by omega) = C.vertex ⟨0, by omega⟩ := by
        convert hl_last using 2; omega
      exact hmpE.isOriented.not_adj_symm (hCz₀ _ ⟨⟨0, by omega⟩, rfl⟩)
        (by simpa [hl_0, h1_eq] using hc0)
  set t := d - 1; have ht_ge1 : 1 ≤ t := by omega
  have hno_arc_to_C : ∀ (s : ℕ) (hs : s < t) (i : Fin m),
      ¬ E.Adj (p.vertices[s]'(by omega)) (C.vertex i) := fun s hs i hadj_si ↦ by
    obtain ⟨q, _, hq_len⟩ := prefixWalk_of_isPath p hp_path s (by omega)
    obtain ⟨q'', hq''_path, hq''_le⟩ :=
      E.edist_le_iff_exists_isPath.mp (E.edist_le_length (q.cons ⟨hadj_si⟩))
    have hq''_lt : q''.length ≤ q.length + 1 := hq''_le
    exact hd_min q''.length (by omega) ⟨C, C.vertex i, q'', hCP, hCz₀, ⟨i, rfl⟩, hq''_path, rfl⟩
  let ut := p.vertices[t]'(by omega); let ut1 := p.vertices[t - 1]'(by omega)
  have hut_notC := hnot_mem_C t (by omega); have hut1_notC := hnot_mem_C (t - 1) (by omega)
  obtain ⟨hadj_ut1_ut, hadj_ut_C0⟩ := min_path_tail_facts hm hC0 hd_ge2 p hp_len
  have hut1_out : ∀ i : Fin m, part (C.vertex i) ≠ part ut1 → E.Adj (C.vertex i) ut1 :=
    fun i hne ↦ (hmpE.adj_or_adj_of_ne_part hne).resolve_right (hno_arc_to_C (t - 1) (by omega) i)
  by_cases hut_mid : ∃ i : Fin m, E.Adj (C.vertex i) ut
  · obtain ⟨C', hut_mem', _, ⟨y_share, hyC, hyC'⟩, hC'P⟩ :=
      exists_replace_of_mid hmpE hm C hnoE hut_notC hut_mid ⟨⟨0, by omega⟩, hadj_ut_C0⟩
    have hC'P_sub : part '' Set.range C'.vertex ⊆ P := hC'P.trans hCP
    have hC'z₀ : ∀ u ∈ Set.range C'.vertex, E.Adj u z₀ := by
      rcases forall_adj_or_forall_adj_of_not_mem_parts hmpE (by omega) C' hnoE
          (fun u hu heq ↦ hz₀P (heq ▸ hC'P_sub ⟨u, hu, rfl⟩)) with h | h
      · exact h
      · exact (hmpE.isOriented.not_adj_symm (hCz₀ y_share hyC) (h y_share hyC')).elim
    obtain ⟨q, hq_path, hq_len⟩ := prefixWalk_of_isPath p hp_path t (by omega)
    exact hd_min t (by omega) ⟨C', ut, q, hC'P_sub, hC'z₀, hut_mem', hq_path, hq_len⟩
  · push Not at hut_mid
    set A := part ut1; set B := part ut
    have hut1_ut_ne : ut1 ≠ ut := hmpE.isLoopless.ne_of_adj hadj_ut1_ut
    have hnodup_two : [ut1, ut].Nodup := by simp [hut1_ut_ne]
    have hchain_two : ([ut1, ut] : List V).IsChain E.Adj :=
      List.isChain_cons_cons.mpr ⟨hadj_ut1_ut, List.isChain_singleton ut⟩
    by_cases hsub2a : ∃ j : Fin m,
        part (C.vertex ⟨(j.val + (m - 2)) % m, Nat.mod_lt _ (by omega)⟩) ≠ A ∧
          part (C.vertex j) ≠ B
    · obtain ⟨j, hj2, hj0⟩ := hsub2a
      let C₁ := rotateIndexedCycle C j
      have hC₁_range : Set.range C₁.vertex = Set.range C.vertex := range_rotateIndexedCycle C j
      have hC₁_0 : C₁.vertex ⟨0, by omega⟩ = C.vertex j := by
        dsimp [C₁, rotateIndexedCycle]; congr 1; ext; dsimp; exact Nat.mod_eq_of_lt j.isLt
      have hC₁_m2 : C₁.vertex ⟨m - 2, by omega⟩ =
          C.vertex ⟨(j.val + (m - 2)) % m, Nat.mod_lt _ (by omega)⟩ := rfl
      let C_big := spliceIndexedCycle C₁ (a := m - 1) (by omega) (by omega) [ut1, ut]
        (by simp) hnodup_two
        (fun w hw i _ heq ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl
          · exact hut1_notC (by rw [← hC₁_range]; exact ⟨⟨i, by omega⟩, heq.symm⟩)
          · exact hut_notC (by rw [← hC₁_range]; exact ⟨⟨i, by omega⟩, heq.symm⟩))
        (by simpa [show m - 1 - 1 = m - 2 by omega, hC₁_m2] using
          hut1_out ⟨(j.val + (m - 2)) % m, Nat.mod_lt _ (by omega)⟩ hj2)
        hchain_two (by rw [hC₁_0]; exact (hmpE.adj_iff_not_adj hj0.symm).mpr (hut_mid j))
      exact hnoE ⟨castIndexedCycle (by simp; omega) C_big⟩
    · push Not at hsub2a
      have hsub2a' : ∀ j : Fin m,
          part (C.vertex ⟨(j.val + (m - 2)) % m, Nat.mod_lt _ (by omega)⟩) = A ∨
            part (C.vertex j) = B := fun j ↦ by
        by_cases h1 : part (C.vertex ⟨(j.val + (m - 2)) % m, Nat.mod_lt _ (by omega)⟩) = A
        exacts [.inl h1, .inr (hsub2a j h1)]
      obtain ⟨hm_ge4, hm_even, hAB, heven_A, hodd_B⟩ :=
        alternating_parts_of_not_splice_two hmpE hm C hadj_ut1_ut hadj_ut_C0 hsub2a'
      obtain ⟨C', w, q, hq_lt, hC'P, hC'z₀, hw_mem, hq_path⟩ :=
        bondy_even_tail_step hmpE hm hm_ge4 hm_even hnoE z₀ P hz₀P hCP hCz₀ hd_ge2 hC0
          hp_path hp_len hnot_mem_C hno_arc_to_C hAB heven_A hodd_B rfl rfl
      exact hd_min q.length (by omega) ⟨C', w, q, hC'P, hC'z₀, hw_mem, hq_path, rfl⟩

private lemma image_part_range_eq_univ_of_not_indexedCycle_succ {ι : Type*}
    {part : V → ι} {D : Digraph V} (hmp : D.IsMultipartiteTournament part)
    (hstrong : D.IsStronglyConnected) {m : ℕ} (hm : 3 ≤ m) (C₀ : D.IndexedCycle m)
    (hno : ¬ Nonempty (D.IndexedCycle (m + 1))) :
    part '' Set.range C₀.vertex = Set.univ := by
  classical
  by_contra hnu
  let P : Set ι := part '' Set.range C₀.vertex
  have hex_z₀ : ∃ z₀ : V, part z₀ ∉ P := by
    by_contra hall; push Not at hall; apply hnu; ext q; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    obtain ⟨z, rfl⟩ := hmp.surjective q; exact hall z
  obtain ⟨z₀, hz₀P⟩ := hex_z₀
  by_cases hz₀_in : D.Adj (C₀.vertex ⟨0, by omega⟩) z₀
  · have hC₀z₀ : ∀ u ∈ Set.range C₀.vertex, D.Adj u z₀ := by
      rcases forall_adj_or_forall_adj_of_not_mem_parts hmp (by omega) C₀ hno
          (fun u hu heq ↦ hz₀P (heq ▸ ⟨u, hu, rfl⟩)) with h | h
      · exact h
      · exact (hmp.isOriented.not_adj_symm hz₀_in (h _ ⟨⟨0, by omega⟩, rfl⟩)).elim
    exact refute_bondy_min_walk hmp hstrong hm hno z₀ P hz₀P C₀ Set.Subset.rfl hC₀z₀
  · have hz₀_out : D.Adj z₀ (C₀.vertex ⟨0, by omega⟩) :=
      (hmp.adj_iff_not_adj fun heq ↦
        hz₀P ⟨C₀.vertex ⟨0, by omega⟩, ⟨⟨0, by omega⟩, rfl⟩, heq.symm⟩).mpr hz₀_in
    let C₀rev := reverseIndexedCycle C₀
    have hC₀rev_range : Set.range C₀rev.vertex = Set.range C₀.vertex := range_reverseIndexedCycle C₀
    have hno_rev : ¬ Nonempty (D.reverse.IndexedCycle (m + 1)) := fun ⟨Crev⟩ ↦
      hno ⟨reverseIndexedCycle Crev⟩
    have hC₀rev_z₀ : ∀ u ∈ Set.range C₀rev.vertex, D.reverse.Adj u z₀ := by
      rcases forall_adj_or_forall_adj_of_not_mem_parts hmp.reverse (by omega) C₀rev hno_rev
          (fun u hu heq ↦ hz₀P (heq ▸ ⟨u, hC₀rev_range ▸ hu, rfl⟩)) with h | h
      · exact h
      · exact (hmp.isOriented.not_adj_symm hz₀_out
          (h _ (hC₀rev_range ▸ ⟨⟨0, by omega⟩, rfl⟩))).elim
    exact refute_bondy_min_walk hmp.reverse hstrong.reverse hm hno_rev z₀ P hz₀P C₀rev
      (by rw [hC₀rev_range]) hC₀rev_z₀

/-- **Bondy's theorem (1976)**: every finite strongly connected `k`-partite tournament with
`3 ≤ k` contains a simple directed cycle of length `m` for every integer `3 ≤ m ≤ k`. -/
theorem exists_isCycle_of_isMultipartiteTournament_of_isStronglyConnected [Finite V]
    {ι : Type*} {part : V → ι} {D : Digraph V} (hmp : D.IsMultipartiteTournament part)
    (hstrong : D.IsStronglyConnected) {m : ℕ} (hm : 3 ≤ m) (hmk : m ≤ Nat.card ι) :
    ∃ (v : V) (c : TauCeti.ArrowWalk D.AdjHom v v), c.IsCycle ∧ c.length = m := by
  have : Finite ι := Finite.of_surjective part hmp.surjective
  rw [Digraph.exists_isCycle_length_eq_iff_nonempty_indexedCycle (by omega)]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm; clear hm
  induction d with
  | zero => exact exists_indexedCycle_three_of_isStronglyConnected hmp hstrong (by omega)
  | succ d ih =>
    obtain ⟨C⟩ := ih (by omega)
    by_contra hno
    have hP_univ := image_part_range_eq_univ_of_not_indexedCycle_succ hmp hstrong (by omega) C hno
    have hcard_le : Nat.card ι ≤ 3 + d := by
      rw [← Set.ncard_univ, ← hP_univ]
      calc (part '' Set.range C.vertex).ncard ≤ (Set.range C.vertex).ncard :=
            Set.ncard_image_le (Set.toFinite _)
        _ ≤ 3 + d := by
          have := Set.ncard_image_le (s := (Set.univ : Set (Fin (3 + d)))) (f := C.vertex)
            (Set.toFinite _)
          simpa [Set.image_univ, Set.ncard_univ, Nat.card_fin] using this
    omega

end BondyTheorem

section VolkmannTheorem

variable {V : Type*}

private lemma volkmann_mid_step {ι : Type*} {part : V → ι} {E : Digraph V}
    (hmpE : E.IsMultipartiteTournament part) {k : ℕ} (hk : 3 ≤ k)
    (hno_kp1 : ¬ Nonempty (E.IndexedCycle (k + 1))) (v ut : V)
    (hno_v : ¬ ∃ C : E.IndexedCycle k, v ∈ Set.range C.vertex)
    {C : E.IndexedCycle k}
    (hC_out_v : ∀ j : Fin k, part (C.vertex j) ≠ part v → E.Adj (C.vertex j) v)
    (hut_notC : ut ∉ Set.range C.vertex)
    (hut_mid : ∃ j : Fin k, E.Adj (C.vertex j) ut) (hut_C0 : E.Adj ut (C.vertex ⟨0, by omega⟩))
    (hall_parts_inj : ∀ C' : E.IndexedCycle k, Injective (part ∘ C'.vertex)) :
    ∃ C' : E.IndexedCycle k, ut ∈ Set.range C'.vertex ∧ v ∉ Set.range C'.vertex ∧
      ∀ j : Fin k, part (C'.vertex j) ≠ part v → E.Adj (C'.vertex j) v := by
  obtain ⟨C', hut_mem', hC'_sub, _, -⟩ :=
    exists_replace_of_mid hmpE hk C hno_kp1 hut_notC hut_mid ⟨⟨0, by omega⟩, hut_C0⟩
  have hv_notC' : v ∉ Set.range C'.vertex := fun hv_mem' ↦ hno_v ⟨C', hv_mem'⟩
  have hC'v_aux : ∀ w ∈ Set.range C'.vertex, part w ≠ part v → w ≠ ut → E.Adj w v :=
    fun w hw hne hw_ut ↦ by
      rcases hC'_sub hw with ⟨j, hj⟩ | hwu
      · exact hj ▸ hC_out_v j (hj.symm ▸ hne)
      · exact absurd hwu hw_ut
  by_cases hpart_ut_v : part ut = part v
  · exact ⟨C', hut_mem', hv_notC', fun j hne ↦
      hC'v_aux (C'.vertex j) ⟨j, rfl⟩ hne (fun heq ↦ hne (heq ▸ hpart_ut_v))⟩
  · by_cases hut_v : E.Adj ut v
    · exact ⟨C', hut_mem', hv_notC', fun j hne ↦ by
        by_cases hj_ut : C'.vertex j = ut
        · exact hj_ut ▸ hut_v
        · exact hC'v_aux (C'.vertex j) ⟨j, rfl⟩ hne hj_ut⟩
    · exfalso
      have hv_ut : E.Adj v ut := (hmpE.adj_iff_not_adj (Ne.symm hpart_ut_v)).mpr hut_v
      obtain ⟨j_ut, hj_ut⟩ := hut_mem'
      let j1 : Fin k := ⟨(j_ut.val + 1) % k, Nat.mod_lt _ (by omega)⟩
      let j2 : Fin k := ⟨(j_ut.val + 2) % k, Nat.mod_lt _ (by omega)⟩
      have hj1_ne : j1 ≠ j_ut := fun h ↦ by
        have hv : (j_ut.val + 1) % k = (j_ut.val + 0) % k := by
          simpa [j1, Nat.mod_eq_of_lt j_ut.isLt] using congrArg Fin.val h
        exact absurd (add_mod_eq_add_mod_imp (by omega) (by omega) hv) (by omega)
      have hj2_ne : j2 ≠ j_ut := fun h ↦ by
        have hv : (j_ut.val + 2) % k = (j_ut.val + 0) % k := by
          simpa [j2, Nat.mod_eq_of_lt j_ut.isLt] using congrArg Fin.val h
        exact absurd (add_mod_eq_add_mod_imp (by omega) (by omega) hv) (by omega)
      have hj12 : j1 ≠ j2 := fun h ↦
        absurd (add_mod_eq_add_mod_imp (by omega) (by omega) (congrArg Fin.val h)) (by omega)
      have hex_j₀ : ∃ j₀ : Fin k, j₀ ≠ j_ut ∧ part (C'.vertex j₀) ≠ part v := by
        by_cases hp1 : part (C'.vertex j1) = part v
        · exact ⟨j2, hj2_ne, fun hp2 ↦ hj12 (hall_parts_inj C' (hp1.trans hp2.symm))⟩
        · exact ⟨j1, hj1_ne, hp1⟩
      obtain ⟨j₀, hj₀_ne, hj₀_part⟩ := hex_j₀
      have hw₀_v : E.Adj (C'.vertex j₀) v := hC'v_aux (C'.vertex j₀) ⟨j₀, rfl⟩ hj₀_part
        (fun heq ↦ hj₀_ne (C'.injective (heq.trans hj_ut.symm)))
      obtain ⟨C'', hv_mem'', -⟩ := exists_replace_of_mid hmpE hk C' hno_kp1 hv_notC'
        ⟨j₀, hw₀_v⟩ ⟨j_ut, hj_ut ▸ hv_ut⟩
      exact hno_v ⟨C'', hv_mem''⟩

private lemma exists_indexedCycle_card_mem_of_isOutOf [Finite V] {ι : Type*} {part : V → ι}
    (hk : 3 ≤ Nat.card ι) (v : V) :
    ∀ {E : Digraph V}, E.IsMultipartiteTournament part → E.IsStronglyConnected →
      (∀ t : ℕ, Nat.card ι < t → ¬ Nonempty (E.IndexedCycle t)) →
      (∃ C : E.IndexedCycle (Nat.card ι), v ∉ Set.range C.vertex ∧
        ∀ j : Fin (Nat.card ι), part (C.vertex j) ≠ part v → E.Adj (C.vertex j) v) →
      ∃ C : E.IndexedCycle (Nat.card ι), v ∈ Set.range C.vertex := by
  classical
  intro E hmpE hscE hnogtE hC_out
  set k := Nat.card ι
  have hfinι : Finite ι := Finite.of_surjective part hmpE.surjective
  have hno_kp1 : ¬ Nonempty (E.IndexedCycle (k + 1)) := hnogtE (k + 1) (by omega)
  have hall_parts_inj : ∀ C : E.IndexedCycle k,
      part '' Set.range C.vertex = Set.univ ∧ Injective (part ∘ C.vertex) := fun C ↦ by
    have hP := image_part_range_eq_univ_of_not_indexedCycle_succ hmpE hscE hk C hno_kp1
    have hsurj : Surjective (part ∘ C.vertex) := fun q ↦ by
      obtain ⟨w, ⟨i, rfl⟩, rfl⟩ := hP ▸ Set.mem_univ q; exact ⟨i, rfl⟩
    let hftι : Fintype ι := Fintype.ofFinite ι
    have hcard_eq : Fintype.card (Fin k) = @Fintype.card ι hftι := by
      rw [Fintype.card_fin]; exact (@Nat.card_eq_fintype_card ι hftι)
    exact ⟨hP, (@Fintype.bijective_iff_surjective_and_card (Fin k) ι _ hftι _).mpr
      ⟨hsurj, hcard_eq⟩ |>.1⟩
  by_contra hno_v
  have hex_d : ∃ d : ℕ, ∃ (C : E.IndexedCycle k) (v_end : V)
      (p : TauCeti.ArrowWalk E.AdjHom v v_end),
      (v ∉ Set.range C.vertex ∧
        ∀ j : Fin k, part (C.vertex j) ≠ part v → E.Adj (C.vertex j) v) ∧
        v_end ∈ Set.range C.vertex ∧ p.IsPath ∧ p.length = d := by
    obtain ⟨Ci, hCi⟩ := hC_out
    obtain ⟨p₀, hp₀⟩ := E.exists_arrowWalk_length_eq_edist_of_ne_top
      (E.edist_ne_top_iff_reflTransGen.mpr (hscE.reflTransGen v (Ci.vertex ⟨0, by omega⟩)))
    obtain ⟨p, hp_path, _⟩ := E.edist_le_iff_exists_isPath.mp hp₀.symm.le
    exact ⟨p.length, Ci, Ci.vertex ⟨0, by omega⟩, p, hCi, ⟨⟨0, by omega⟩, rfl⟩, hp_path, rfl⟩
  set d := Nat.find hex_d
  obtain ⟨C_raw, v_end, p, hC_out_raw, hv_mem, hp_path, hp_len⟩ := Nat.find_spec hex_d
  have hd_min : ∀ d' < d, ¬ ∃ (C' : E.IndexedCycle k) (v' : V)
      (p' : TauCeti.ArrowWalk E.AdjHom v v'),
      (v ∉ Set.range C'.vertex ∧
        ∀ j : Fin k, part (C'.vertex j) ≠ part v → E.Adj (C'.vertex j) v) ∧
        v' ∈ Set.range C'.vertex ∧ p'.IsPath ∧ p'.length = d' :=
    fun d' hd' ↦ Nat.find_min hex_d hd'
  obtain ⟨s₀, hs₀⟩ := hv_mem
  let C := rotateIndexedCycle C_raw s₀
  have hC_range : Set.range C.vertex = Set.range C_raw.vertex := range_rotateIndexedCycle C_raw s₀
  have hv_notC : v ∉ Set.range C.vertex := hC_range ▸ hC_out_raw.1
  have hC_out_v : ∀ j : Fin k, part (C.vertex j) ≠ part v → E.Adj (C.vertex j) v := fun j hne ↦ by
    obtain ⟨j', hj'⟩ : C.vertex j ∈ Set.range C_raw.vertex := hC_range ▸ ⟨j, rfl⟩
    exact hj' ▸ hC_out_raw.2 j' (hj'.symm ▸ hne)
  have hC0 : C.vertex ⟨0, by omega⟩ = v_end := by
    simpa [C, rotateIndexedCycle, Nat.mod_eq_of_lt s₀.isLt] using hs₀
  have hl_len : p.vertices.length = d + 1 := by
    have hvl : p.vertices.length = p.length + 1 :=
      @Quiver.Path.vertices_length V ⟨E.AdjHom⟩ v v_end p
    omega
  have hl_chain : p.vertices.IsChain E.Adj := Digraph.isChain_vertices p
  have hl_0 : p.vertices[0]'(by omega) = v :=
    @Quiver.Path.getElem_vertices_zero V ⟨E.AdjHom⟩ v v_end p
  have hl_last : p.vertices[d]'(by omega) = C.vertex ⟨0, by omega⟩ := by
    have hne : p.vertices ≠ [] := @Quiver.Path.vertices_ne_nil V ⟨E.AdjHom⟩ v v_end p
    have hgl := @Quiver.Path.vertices_getLast V ⟨E.AdjHom⟩ v v_end p hne
    rw [List.getLast_eq_getElem] at hgl
    change p.vertices[p.vertices.length - 1]'(by omega) = v_end at hgl
    rw [hC0]; convert hgl using 2; omega
  have hnot_mem_C : ∀ (s : ℕ) (hs : s < d), p.vertices[s]'(by omega) ∉ Set.range C.vertex :=
    fun s hs hmem ↦ by
      obtain ⟨q, hq_path, hq_len⟩ := prefixWalk_of_isPath p hp_path s (by omega)
      exact hd_min s hs ⟨C, p.vertices[s]'(by omega), q, ⟨hv_notC, hC_out_v⟩, hmem, hq_path, hq_len⟩
  have hd_ge2 : 2 ≤ d := by
    by_contra hd_lt2; rcases (by omega : d = 0 ∨ d = 1) with hd0 | hd1
    · exact hv_notC ((by simpa [hd0, hl_0] using hl_last : v = C.vertex ⟨0, by omega⟩) ▸
        ⟨⟨0, by omega⟩, rfl⟩)
    · have hc0 := (List.isChain_iff_getElem.mp hl_chain) 0 (by omega)
      have h1_eq : p.vertices[1]'(by omega) = C.vertex ⟨0, by omega⟩ := by
        convert hl_last using 2; omega
      have hadj01 : E.Adj v (C.vertex ⟨0, by omega⟩) := by simpa [hl_0, h1_eq] using hc0
      exact hmpE.isOriented.not_adj_symm
        (hC_out_v ⟨0, by omega⟩ (hmpE.ne_part_of_adj hadj01).symm) hadj01
  set t := d - 1; have ht_ge1 : 1 ≤ t := by omega
  have hno_arc_to_C : ∀ (s : ℕ) (hs : s < t) (j : Fin k),
      ¬ E.Adj (p.vertices[s]'(by omega)) (C.vertex j) := fun s hs j hadj_sj ↦ by
    obtain ⟨q, _, hq_len⟩ := prefixWalk_of_isPath p hp_path s (by omega)
    obtain ⟨q'', hq''_path, hq''_le⟩ :=
      E.edist_le_iff_exists_isPath.mp (E.edist_le_length (q.cons ⟨hadj_sj⟩))
    have hq''_lt : q''.length ≤ q.length + 1 := hq''_le
    exact hd_min q''.length (by omega)
      ⟨C, C.vertex j, q'', ⟨hv_notC, hC_out_v⟩, ⟨j, rfl⟩, hq''_path, rfl⟩
  let ut := p.vertices[t]'(by omega); let ut1 := p.vertices[t - 1]'(by omega)
  have hut_notC := hnot_mem_C t (by omega); have hut1_notC := hnot_mem_C (t - 1) (by omega)
  obtain ⟨hadj_ut1_ut, hadj_ut_C0⟩ := min_path_tail_facts hk hC0 hd_ge2 p hp_len
  by_cases hut_mid : ∃ j : Fin k, E.Adj (C.vertex j) ut
  · obtain ⟨C', hut_mem', hv_notC', hC'_out⟩ := volkmann_mid_step hmpE hk hno_kp1 v ut hno_v
      hC_out_v hut_notC hut_mid hadj_ut_C0 fun C' ↦ (hall_parts_inj C').2
    obtain ⟨q, hq_path, hq_len⟩ := prefixWalk_of_isPath p hp_path t (by omega)
    exact hd_min t (by omega) ⟨C', ut, q, ⟨hv_notC', hC'_out⟩, hut_mem', hq_path, hq_len⟩
  · push Not at hut_mid
    obtain ⟨w, ⟨i_ut, rfl⟩, hi_ut⟩ := (hall_parts_inj C).1 ▸ Set.mem_univ (part ut)
    have hut1_ut_ne : ut1 ≠ ut := hmpE.isLoopless.ne_of_adj hadj_ut1_ut
    have hadj_iut_ut1 : E.Adj (C.vertex i_ut) ut1 :=
      (hmpE.adj_iff_not_adj (hi_ut ▸ (hmpE.ne_part_of_adj hadj_ut1_ut).symm)).mpr
        (hno_arc_to_C (t - 1) (by omega) i_ut)
    let i_next : Fin k := ⟨(i_ut.val + 1) % k, Nat.mod_lt _ (by omega)⟩
    have hadj_ut_next : E.Adj ut (C.vertex i_next) :=
      (hmpE.adj_iff_not_adj (hi_ut ▸ (hmpE.ne_part_of_adj (C.adj_step i_ut)).symm).symm).mpr
        (hut_mid i_next)
    let C₁ := rotateIndexedCycle C i_next
    have hC₁_range : Set.range C₁.vertex = Set.range C.vertex := range_rotateIndexedCycle C i_next
    have hC₁_0 : C₁.vertex ⟨0, by omega⟩ = C.vertex i_next := by
      dsimp [C₁, rotateIndexedCycle]; congr 1; ext; dsimp; exact Nat.mod_eq_of_lt i_next.isLt
    have hC₁_last : C₁.vertex ⟨k - 1, by omega⟩ = C.vertex i_ut := by
      dsimp [C₁, rotateIndexedCycle]; congr 1; ext; dsimp
      rw [Nat.mod_add_mod, show i_ut.val + 1 + (k - 1) = i_ut.val + k by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i_ut.isLt]
    let C_big := spliceIndexedCycle C₁ (a := k) (by omega) le_rfl [ut1, ut] (by simp)
      (by simp [hut1_ut_ne])
      (fun w hw i _ heq ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact hut1_notC (by rw [← hC₁_range]; exact ⟨⟨i, by omega⟩, heq.symm⟩)
        · exact hut_notC (by rw [← hC₁_range]; exact ⟨⟨i, by omega⟩, heq.symm⟩))
      (by simpa [hC₁_last] using hadj_iut_ut1)
      (List.isChain_cons_cons.mpr ⟨hadj_ut1_ut, List.isChain_singleton ut⟩)
      (by simpa [hC₁_0] using hadj_ut_next)
    exact hnogtE (k + 2) (by omega) ⟨C_big⟩

/-- **Volkmann's theorem (2007) for longest cycle length $k$**: if `D` is a finite strongly
connected `k`-partite tournament (`3 ≤ k`) whose longest directed cycle has length `k`, then every
vertex `v : V` belongs to a simple directed cycle of length `m` for each integer `3 ≤ m ≤ k`. -/
theorem exists_isCycle_at_vertex_of_longest_cycle_eq_card [Finite V] {ι : Type*}
    {part : V → ι} {D : Digraph V} (hmp : D.IsMultipartiteTournament part)
    (hstrong : D.IsStronglyConnected) (hk : 3 ≤ Nat.card ι)
    (hmax : ∀ (w : V) (c : TauCeti.ArrowWalk D.AdjHom w w), c.IsCycle → c.length ≤ Nat.card ι)
    (v : V) {m : ℕ} (hm3 : 3 ≤ m) (hmk : m ≤ Nat.card ι) :
    ∃ c : TauCeti.ArrowWalk D.AdjHom v v, c.IsCycle ∧ c.length = m := by
  classical
  have hfinι : Finite ι := Finite.of_surjective part hmp.surjective
  set k := Nat.card ι
  have hnogt : ∀ t : ℕ, k < t → ¬ Nonempty (D.IndexedCycle t) := fun t ht ⟨Ct⟩ ↦ by
    obtain ⟨w, c, hc, _⟩ :=
      (Digraph.exists_isCycle_length_eq_iff_nonempty_indexedCycle (by omega)).mpr ⟨Ct⟩
    have := hmax w c hc; omega
  have hnogt_rev : ∀ t : ℕ, k < t → ¬ Nonempty (D.reverse.IndexedCycle t) := fun t ht ⟨Crev⟩ ↦
    hnogt t ht ⟨reverseIndexedCycle Crev⟩
  obtain ⟨v₀, c₀, hc₀, hlen₀⟩ :=
    exists_isCycle_of_isMultipartiteTournament_of_isStronglyConnected hmp hstrong (m := k) hk le_rfl
  obtain ⟨C₀⟩ := (Digraph.exists_isCycle_length_eq_iff_nonempty_indexedCycle (by omega)).mp
    ⟨v₀, c₀, hc₀, hlen₀⟩
  have hC_mem : ∃ C : D.IndexedCycle k, v ∈ Set.range C.vertex := by
    by_cases hv₀ : v ∈ Set.range C₀.vertex
    · exact ⟨C₀, hv₀⟩
    · by_cases hmid : (∃ i : Fin k, D.Adj (C₀.vertex i) v) ∧ (∃ j : Fin k, D.Adj v (C₀.vertex j))
      · obtain ⟨C', hv', -⟩ :=
          exists_replace_of_mid hmp hk C₀ (hnogt (k + 1) (by omega)) hv₀ hmid.1 hmid.2
        exact ⟨C', hv'⟩
      · rw [not_and_or] at hmid
        rcases hmid with hno_in | hno_out
        · push Not at hno_in
          let C₀rev := reverseIndexedCycle C₀
          have hv₀_rev : v ∉ Set.range C₀rev.vertex := (range_reverseIndexedCycle C₀) ▸ hv₀
          have hC₀rev_out : ∀ j : Fin k, part (C₀rev.vertex j) ≠ part v →
              D.reverse.Adj (C₀rev.vertex j) v := fun j hne ↦ by
            rw [Digraph.reverse_adj]
            exact (hmp.adj_iff_not_adj hne.symm).mpr
              (hno_in ⟨k - 1 - j.val, by have := j.isLt; omega⟩)
          obtain ⟨Crev, hv_rev⟩ := exists_indexedCycle_card_mem_of_isOutOf hk v
            hmp.reverse hstrong.reverse hnogt_rev ⟨C₀rev, hv₀_rev, hC₀rev_out⟩
          exact ⟨reverseIndexedCycle Crev, (range_reverseIndexedCycle Crev).symm ▸ hv_rev⟩
        · push Not at hno_out
          exact exists_indexedCycle_card_mem_of_isOutOf hk v hmp hstrong hnogt ⟨C₀, hv₀,
            fun j hne ↦ (hmp.adj_iff_not_adj hne).mpr (hno_out j)⟩
  obtain ⟨C, i_v, hi_v⟩ := hC_mem
  have hP : part '' Set.range C.vertex = Set.univ :=
    image_part_range_eq_univ_of_not_indexedCycle_succ hmp hstrong hk C (hnogt (k + 1) (by omega))
  let hftι : Fintype ι := Fintype.ofFinite ι
  have hsurj : Surjective (part ∘ C.vertex) := fun q ↦ by
    obtain ⟨w, ⟨i, rfl⟩, rfl⟩ := hP ▸ Set.mem_univ q; exact ⟨i, rfl⟩
  have hcard_eq : Fintype.card (Fin k) = @Fintype.card ι hftι := by
    rw [Fintype.card_fin]; exact (@Nat.card_eq_fintype_card ι hftι)
  have hinj : Injective (part ∘ C.vertex) :=
    (@Fintype.bijective_iff_surjective_and_card (Fin k) ι _ hftι _).mpr ⟨hsurj, hcard_eq⟩ |>.1
  let D_fin : Digraph (Fin k) := ⟨fun i j ↦ D.Adj (C.vertex i) (C.vertex j)⟩
  have hT_tourn : D_fin.IsTournament := by
    rw [Digraph.isTournament_iff_isLoopless_and_forall_ne]
    exact ⟨fun i hi ↦ hmp.isLoopless.not_adj_self _ hi,
      fun i j hij ↦ hmp.adj_iff_not_adj (fun heq ↦ hij (hinj heq))⟩
  have hT_strong : @Quiver.IsStronglyConnected (Fin k) ⟨D_fin.AdjHom⟩ := by
    rw [@Quiver.isStronglyConnected_iff (Fin k) ⟨D_fin.AdjHom⟩]
    intro ix iy
    have hreach : ∀ d : ℕ, Nonempty (TauCeti.ArrowWalk D_fin.AdjHom ix
        ⟨(ix.val + d) % k, Nat.mod_lt _ (by omega)⟩) := fun d ↦ by
      induction d with
      | zero =>
        have hmod : ix = ⟨(ix.val + 0) % k, Nat.mod_lt _ (by omega)⟩ :=
          Fin.ext (by dsimp; simp [Nat.mod_eq_of_lt ix.isLt])
        exact ⟨hmod ▸ @Quiver.Path.nil (Fin k) ⟨D_fin.AdjHom⟩ ix⟩
      | succ d ih =>
        obtain ⟨w⟩ := ih
        have hstep : D_fin.Adj ⟨(ix.val + d) % k, Nat.mod_lt _ (by omega)⟩
            ⟨(ix.val + (d + 1)) % k, Nat.mod_lt _ (by omega)⟩ := by
          have hidx : (⟨((ix.val + d) % k + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
              ⟨(ix.val + (d + 1)) % k, Nat.mod_lt _ (by omega)⟩ :=
            Fin.ext (by dsimp; rw [Nat.mod_add_mod, Nat.add_assoc])
          exact hidx ▸ C.adj_step ⟨(ix.val + d) % k, Nat.mod_lt _ (by omega)⟩
        exact ⟨w.cons ⟨hstep⟩⟩
    have hd_mod : (⟨(ix.val + ((iy.val + k - ix.val) % k)) % k, Nat.mod_lt _ (by omega)⟩ :
        Fin k) = iy := Fin.ext (by
      dsimp; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show ix.val + (iy.val + k - ix.val) = iy.val + k by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt iy.isLt])
    obtain ⟨w⟩ := hreach ((iy.val + k - ix.val) % k)
    exact ⟨hd_mod ▸ w⟩
  obtain ⟨cS, hcS, hcS_len⟩ :=
    hT_tourn.exists_isCycle_of_isStronglyConnected (by simp [hk]) hT_strong i_v hm3 (by simp [hmk])
  let f : D_fin.Hom D := ⟨C.vertex, fun hadj ↦ hadj⟩
  refine ⟨hi_v ▸ f.mapArrowWalk cS, ?_, ?_⟩
  · rw [TauCeti.ArrowWalk.isCycle_def] at hcS ⊢
    refine ⟨?_, ?_⟩
    · cases hi_v; rw [f.length_mapArrowWalk]; exact hcS.1
    · cases hi_v; rw [f.vertices_mapArrowWalk, ← List.map_tail]; exact hcS.2.map C.injective
  · cases hi_v; exact (f.length_mapArrowWalk cS).trans hcS_len

end VolkmannTheorem

end Papers.arxiv_2012_08147
