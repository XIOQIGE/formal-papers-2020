module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. N. Trahtman, "Reducing the time
   complexity of testing for local threshold testability", arXiv:2011.06262,
   https://arxiv.org/abs/2011.06262. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_06262.Defs

/-!
# De Bruijn Graphs, Eulerian Walks, and Circulation Decomposition

Combinatorial graph infrastructure supporting the unconditional proof of Theorem 1
(Beauquier–Pin 1989) in `BeauquierPin.lean`:
* De Bruijn vertices `DBVertex α M` (length-`M` words), edges `DBEdge α M` (length-`(M + 1)` words),
  and walks `DBWalk α M u v`,
* Exact bijection between `DBWalk.edgeCount` and `factorOccurrences`,
* Hierholzer / Euler theorem for balanced edge-count functions on de Bruijn multigraphs,
* Signed residual cycle extraction for integer circulations,
* Nonnegative circulation decomposition into simple directed cycles,
* Cut-based strong connectivity for heavy-edge subgraphs.

## Main results

* `dbWalk_edgeCount_eq_factorOccurrences`
* `exists_dbWalk_of_word`
* `exists_dbWalk_of_balanced`
* `exists_signed_cycle_of_int_circulation`
* `exists_cycle_decomp_of_nat_circulation`
* `exists_simple_path_of_big_subgraph`
-/

public section

namespace Papers.arxiv_2011_06262

/-! ### De Bruijn vertices, edges, and walks -/

/-- A vertex of the de Bruijn graph `B_{M+1}`: a word of length `M`. -/
@[ext] structure DBVertex (α : Type*) (M : ℕ) where
  /-- Underlying list of length `M`. -/
  val : List α
  /-- Length invariant. -/
  len : val.length = M

/-- An edge of the de Bruijn graph `B_{M+1}`: a word of length `M + 1`. -/
@[ext] structure DBEdge (α : Type*) (M : ℕ) where
  /-- Underlying list of length `M + 1`. -/
  val : List α
  /-- Length invariant. -/
  len : val.length = M + 1

instance instDecidableEqDBVertex {α : Type*} [DecidableEq α] {M : ℕ} :
    DecidableEq (DBVertex α M) := fun a b =>
  decidable_of_iff (a.val = b.val) ⟨fun h => DBVertex.ext h, fun h => congrArg DBVertex.val h⟩

instance instDecidableEqDBEdge {α : Type*} [DecidableEq α] {M : ℕ} :
    DecidableEq (DBEdge α M) := fun a b =>
  decidable_of_iff (a.val = b.val) ⟨fun h => DBEdge.ext h, fun h => congrArg DBEdge.val h⟩

/-- Source vertex (prefix of length `M`) of a de Bruijn edge. -/
@[expose] def dbSrc {α : Type*} {M : ℕ} (e : DBEdge α M) : DBVertex α M :=
  ⟨e.val.take M, by simp [e.len]⟩

/-- Target vertex (suffix of length `M`) of a de Bruijn edge. -/
@[expose] def dbTgt {α : Type*} {M : ℕ} (e : DBEdge α M) : DBVertex α M :=
  ⟨e.val.drop 1, by simp [e.len]⟩

/-- Last character of a de Bruijn edge. -/
@[expose] def dbLastChar {α : Type*} {M : ℕ} (e : DBEdge α M) : α :=
  e.val[M]'(by rw [e.len]; exact Nat.lt_succ_self M)

/-- First character of a de Bruijn edge. -/
@[expose] def dbFirstChar {α : Type*} {M : ℕ} (e : DBEdge α M) : α :=
  e.val[0]'(by rw [e.len]; exact Nat.succ_pos M)

theorem dbEdge_eq_src_append_last {α : Type*} {M : ℕ} (e : DBEdge α M) :
    e.val = (dbSrc e).val ++ [dbLastChar e] := by
  have helen : e.val.length = M + 1 := e.len
  apply List.ext_getElem
  · simp [dbSrc, helen]
  · intro i hi1 hi2
    simp only [dbSrc, dbLastChar, List.getElem_append, List.length_take, helen,
      Nat.min_eq_left (Nat.le_succ M)]
    split_ifs with hlt
    · simp
    · have hiM : i = M := by omega
      subst hiM
      simp

theorem dbEdge_eq_first_cons_tgt {α : Type*} {M : ℕ} (e : DBEdge α M) :
    e.val = dbFirstChar e :: (dbTgt e).val := by
  have helen : e.val.length = M + 1 := e.len
  cases h : e.val with
  | nil => rw [h] at helen; simp at helen
  | cons a t =>
    simp [dbFirstChar, dbTgt, h]

instance instFintypeDBVertex {α : Type*} [Fintype α] (M : ℕ) :
    Fintype (DBVertex α M) := by
  refine Fintype.ofEquiv (Fin M → α)
    { toFun := fun f => ⟨List.ofFn f, List.length_ofFn⟩
      invFun := fun v i => v.val[i.1]'(by rw [v.len]; exact i.2)
      left_inv := fun f => by ext i; simp
      right_inv := fun v => by
        apply DBVertex.ext
        apply List.ext_getElem (by simp [v.len])
        intro i hi1 hi2
        simp }

instance instFintypeDBEdge {α : Type*} [Fintype α] (M : ℕ) :
    Fintype (DBEdge α M) :=
  Fintype.ofEquiv (DBVertex α (M + 1))
    { toFun := fun v => ⟨v.val, v.len⟩
      invFun := fun e => ⟨e.val, e.len⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- A directed walk in the de Bruijn graph `B_{M+1}` from `u` to `v`. -/
inductive DBWalk (α : Type*) (M : ℕ) : DBVertex α M → DBVertex α M → Type _
  | nil (v : DBVertex α M) : DBWalk α M v v
  | cons {u v w : DBVertex α M} (e : DBEdge α M) (hs : dbSrc e = u) (ht : dbTgt e = v)
      (rest : DBWalk α M v w) : DBWalk α M u w

namespace DBWalk

variable {α : Type*} {M : ℕ}

/-- Number of edges in a walk. -/
@[expose] def length : ∀ {u v : DBVertex α M}, DBWalk α M u v → ℕ
  | _, _, nil _ => 0
  | _, _, cons _ _ _ rest => rest.length + 1

/-- Characters appended after the starting vertex along a walk. -/
@[expose] def suffixChars : ∀ {u v : DBVertex α M}, DBWalk α M u v → List α
  | _, _, nil _ => []
  | _, _, cons e _ _ rest => dbLastChar e :: rest.suffixChars

/-- Underlying word of a walk `u → v` (length `M + p.length`). -/
@[expose] def word {u v : DBVertex α M} (p : DBWalk α M u v) : List α :=
  u.val ++ p.suffixChars

/-- Concatenation of two walks `u → v` and `v → w`. -/
@[expose] def append : ∀ {u v w : DBVertex α M},
    DBWalk α M u v → DBWalk α M v w → DBWalk α M u w
  | _, _, _, nil _, q => q
  | _, _, _, cons e hs ht rest, q => cons e hs ht (rest.append q)

/-- Number of times edge `e` occurs in walk `p`. -/
@[expose] def edgeCount [DecidableEq α] (e : DBEdge α M) :
    ∀ {u v : DBVertex α M}, DBWalk α M u v → ℕ
  | _, _, nil _ => 0
  | _, _, cons e' _ _ rest => (if e' = e then 1 else 0) + rest.edgeCount e

/-- List of vertices visited by a walk (including endpoints). -/
@[expose] def vertices : ∀ {u v : DBVertex α M}, DBWalk α M u v → List (DBVertex α M)
  | _, _, nil v => [v]
  | u, _, cons _ _ _ rest => u :: rest.vertices

@[simp] theorem length_nil (v : DBVertex α M) : (nil v).length = 0 := rfl

@[simp] theorem length_cons {u v w : DBVertex α M} (e : DBEdge α M)
    (hs : dbSrc e = u) (ht : dbTgt e = v) (rest : DBWalk α M v w) :
    (cons e hs ht rest).length = rest.length + 1 := rfl

@[simp] theorem suffixChars_nil (v : DBVertex α M) : (nil v).suffixChars = [] := rfl

@[simp] theorem append_nil {u v : DBVertex α M} (q : DBWalk α M u v) :
    (nil u).append q = q := rfl

@[simp] theorem append_cons {u v w z : DBVertex α M} (e : DBEdge α M)
    (hs : dbSrc e = u) (ht : dbTgt e = v) (rest : DBWalk α M v w) (q : DBWalk α M w z) :
    (cons e hs ht rest).append q = cons e hs ht (rest.append q) := rfl

@[simp] theorem edgeCount_nil [DecidableEq α] (e : DBEdge α M) (v : DBVertex α M) :
    (nil v).edgeCount e = 0 := rfl

@[simp] theorem edgeCount_cons [DecidableEq α] (e e' : DBEdge α M) {u v w : DBVertex α M}
    (hs : dbSrc e' = u) (ht : dbTgt e' = v) (rest : DBWalk α M v w) :
    (cons e' hs ht rest).edgeCount e = (if e' = e then 1 else 0) + rest.edgeCount e := rfl

@[simp] theorem vertices_nil (v : DBVertex α M) : (nil v).vertices = [v] := rfl

@[simp] theorem vertices_cons {u v w : DBVertex α M} (e : DBEdge α M)
    (hs : dbSrc e = u) (ht : dbTgt e = v) (rest : DBWalk α M v w) :
    (cons e hs ht rest).vertices = u :: rest.vertices := rfl

@[simp] theorem length_append {u v w : DBVertex α M}
    (p : DBWalk α M u v) (q : DBWalk α M v w) :
    (p.append q).length = p.length + q.length := by
  induction p with
  | nil _ => simp [append]
  | cons _ _ _ _ ih => simp [append, ih]; omega

@[simp] theorem length_suffixChars {u v : DBVertex α M} (p : DBWalk α M u v) :
    p.suffixChars.length = p.length := by
  induction p with
  | nil _ => rfl
  | cons _ _ _ _ ih => simp [suffixChars, ih]

@[simp] theorem suffixChars_append {u v w : DBVertex α M}
    (p : DBWalk α M u v) (q : DBWalk α M v w) :
    (p.append q).suffixChars = p.suffixChars ++ q.suffixChars := by
  induction p with
  | nil _ => rfl
  | cons _ _ _ _ ih => simp [append, suffixChars, ih]

@[simp] theorem length_word {u v : DBVertex α M} (p : DBWalk α M u v) :
    p.word.length = M + p.length := by
  simp [word, u.len]

theorem word_cons {u v w : DBVertex α M} (e : DBEdge α M)
    (hs : dbSrc e = u) (ht : dbTgt e = v) (rest : DBWalk α M v w) :
    (cons e hs ht rest).word = dbFirstChar e :: rest.word := by
  have h1 : u.val ++ dbLastChar e :: rest.suffixChars =
      (u.val ++ [dbLastChar e]) ++ rest.suffixChars := by simp
  have h2 : u.val ++ [dbLastChar e] = e.val := by
    rw [← hs]; exact (dbEdge_eq_src_append_last e).symm
  have h3 : e.val = dbFirstChar e :: v.val := by
    rw [← ht]; exact dbEdge_eq_first_cons_tgt e
  simp only [word, suffixChars]
  rw [h1, h2, h3, List.cons_append]

theorem word_take_start {u v : DBVertex α M} (p : DBWalk α M u v) :
    p.word.take M = u.val := by
  simp [word, List.take_append_of_le_length (le_of_eq u.len.symm), u.len]

theorem word_drop_end {u v : DBVertex α M} (p : DBWalk α M u v) :
    p.word.drop p.length = v.val := by
  induction p with
  | nil v => simp [word, suffixChars]
  | cons e hs ht rest ih =>
    rw [word_cons, length_cons, List.drop_succ_cons]
    exact ih

theorem word_append {u v w : DBVertex α M} (p : DBWalk α M u v) (q : DBWalk α M v w) :
    (p.append q).word = p.word ++ q.suffixChars := by
  simp [word, suffixChars_append, List.append_assoc]

theorem word_append_prefix {u v w : DBVertex α M} (p : DBWalk α M u v) (q : DBWalk α M v w) :
    (p.append q).word = p.word.take p.length ++ q.word := by
  calc
    (p.append q).word = p.word ++ q.suffixChars := word_append p q
    _ = (p.word.take p.length ++ p.word.drop p.length) ++ q.suffixChars := by
      rw [List.take_append_drop]
    _ = (p.word.take p.length ++ v.val) ++ q.suffixChars := by rw [word_drop_end p]
    _ = p.word.take p.length ++ q.word := by rw [List.append_assoc]; rfl

@[simp] theorem edgeCount_append [DecidableEq α] (e : DBEdge α M) {u v w : DBVertex α M}
    (p : DBWalk α M u v) (q : DBWalk α M v w) :
    (p.append q).edgeCount e = p.edgeCount e + q.edgeCount e := by
  induction p with
  | nil _ => simp [append, edgeCount]
  | cons _ _ _ _ ih => simp [append, edgeCount, ih, Nat.add_assoc]

@[simp] theorem start_mem_vertices {u v : DBVertex α M} (p : DBWalk α M u v) :
    u ∈ p.vertices := by
  cases p <;> simp [vertices]

@[simp] theorem end_mem_vertices {u v : DBVertex α M} (p : DBWalk α M u v) :
    v ∈ p.vertices := by
  induction p with
  | nil _ => simp [vertices]
  | cons _ _ _ _ ih => simp [vertices, ih]

theorem mem_vertices_append {u v w x : DBVertex α M}
    (p : DBWalk α M u v) (q : DBWalk α M v w) :
    x ∈ (p.append q).vertices ↔ x ∈ p.vertices ∨ x ∈ q.vertices := by
  induction p with
  | nil _ =>
    simp only [append, vertices, List.mem_singleton]
    exact ⟨Or.inr, fun h => h.elim (fun heq => heq ▸ q.start_mem_vertices) id⟩
  | cons _ _ _ _ ih =>
    simp only [append, vertices, List.mem_cons, ih, or_assoc]

/-- Exact equality between `edgeCount` of a de Bruijn walk and `factorOccurrences` of its word. -/
theorem edgeCount_eq_factorOccurrences [DecidableEq α] (e : DBEdge α M)
    {u v : DBVertex α M} (p : DBWalk α M u v) :
    p.edgeCount e = factorOccurrences e.val p.word := by
  induction p with
  | nil v =>
    simp only [edgeCount]
    symm
    exact factorOccurrences_eq_zero_of_lt (by simp [word, suffixChars, v.len, e.len])
  | cons e' hs ht rest ih =>
    rw [edgeCount, ih, word_cons]
    rw [factorOccurrences_eq_ncard, factorOccurrences_eq_ncard]
    have htake0 : (dbFirstChar e' :: rest.word).take (M + 1) = e'.val := by
      have htake_rest : rest.word.take M = (dbTgt e').val := by
        rw [ht]; exact rest.word_take_start
      rw [List.take_succ_cons, htake_rest]
      exact (dbEdge_eq_first_cons_tgt e').symm
    have hset : factorOccSet e.val (dbFirstChar e' :: rest.word) =
        (if e' = e then {0} else ∅) ∪ (· + 1) '' factorOccSet e.val rest.word := by
      ext i
      simp only [mem_factorOccSet_iff, e.len, Set.mem_union, Set.mem_image, List.length_cons]
      cases i with
      | zero =>
        simp only [Nat.zero_add, List.drop_zero, htake0, add_eq_zero, one_ne_zero, and_false,
          exists_false, or_false]
        split_ifs with heq
        · subst heq
          simp only [Set.mem_singleton_iff, iff_true, and_true]
          have : rest.word.length = M + rest.length := rest.length_word
          omega
        · simp only [Set.mem_empty_iff_false, iff_false, not_and]
          intro _ hEq
          exact heq (DBEdge.ext hEq)
      | succ j =>
        have hnot0 : j + 1 ∉ (if e' = e then ({0} : Set ℕ) else ∅) := by
          split_ifs <;> simp
        simp only [hnot0, false_or, Nat.add_right_cancel_iff, exists_eq_right, List.drop_succ_cons]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    have hdisj : Disjoint (if e' = e then ({0} : Set ℕ) else ∅)
        ((· + 1) '' factorOccSet e.val rest.word) := by
      rw [Set.disjoint_left]
      intro i hi1 hi2
      rcases hi2 with ⟨j, _, rfl⟩
      split_ifs at hi1 <;> simp at hi1
    have hfin1 : (if e' = e then ({0} : Set ℕ) else ∅).Finite := by
      split_ifs <;> simp
    rw [hset, Set.ncard_union_eq hdisj hfin1 ((factorOccSet_finite e.val rest.word).image _),
      Set.ncard_image_of_injective _ (add_left_injective 1)]
    split_ifs <;> simp

private theorem dbWalk_cast_end {M : ℕ} {u v₁ v₂ : DBVertex α M} (h : v₁ = v₂)
    (p : DBWalk α M u v₁) : ∃ q : DBWalk α M u v₂, q.word = p.word := by
  subst h
  exact ⟨p, rfl⟩

/-- Every word `w` of length `≥ M` is `p.word` for a de Bruijn walk `p` from its length-`M` prefix
to its length-`M` suffix. -/
theorem exists_dbWalk_of_word (M : ℕ) (w : List α) (hw : M ≤ w.length) :
    ∃ p : DBWalk α M ⟨w.take M, by simp [hw]⟩ ⟨w.drop (w.length - M), by simp; omega⟩,
      p.word = w := by
  suffices h : ∀ (d : ℕ) (w : List α) (hw : M ≤ w.length), w.length - M = d →
      ∃ p : DBWalk α M ⟨w.take M, by simp [hw]⟩ ⟨w.drop (w.length - M), by simp; omega⟩,
        p.word = w from
    h (w.length - M) w hw rfl
  intro d
  induction d with
  | zero =>
    intro w hw hd
    have hlen : w.length = M := by omega
    have h1 : w.take M = w := List.take_of_length_le (le_of_eq hlen)
    have h2 : w.drop (w.length - M) = w := by rw [hd, List.drop_zero]
    have hveq : (⟨w.take M, by simp [hw]⟩ : DBVertex α M) =
        ⟨w.drop (w.length - M), by simp; omega⟩ := DBVertex.ext (h1.trans h2.symm)
    obtain ⟨q, hq⟩ := dbWalk_cast_end hveq (nil ⟨w.take M, by simp [hw]⟩)
    exact ⟨q, hq.trans (by simp [word, suffixChars, h1])⟩
  | succ d ih =>
    intro w hw hd
    cases w with
    | nil => simp at hd
    | cons a t =>
      have ht_ge : M ≤ t.length := by simp at hw hd; omega
      have htd : t.length - M = d := by simp at hd; omega
      obtain ⟨rest, hrest⟩ := ih t ht_ge htd
      let e : DBEdge α M := ⟨(a :: t).take (M + 1), by simp; omega⟩
      have hsrc : dbSrc e = ⟨(a :: t).take M, by simp; omega⟩ := by
        apply DBVertex.ext
        change ((a :: t).take (M + 1)).take M = (a :: t).take M
        rw [List.take_take]
        simp
      have htgt : dbTgt e = ⟨t.take M, by simp [ht_ge]⟩ := by
        apply DBVertex.ext
        change ((a :: t).take (M + 1)).tail = t.take M
        simp
      have hend : (⟨t.drop (t.length - M), by simp; omega⟩ : DBVertex α M) =
          ⟨(a :: t).drop ((a :: t).length - M), by simp; omega⟩ := by
        apply DBVertex.ext
        change t.drop (t.length - M) = (a :: t).drop ((a :: t).length - M)
        have hsub : (a :: t).length - M = (t.length - M) + 1 := by simp; omega
        rw [hsub, List.drop_succ_cons]
      obtain ⟨rest', hrest'⟩ := dbWalk_cast_end hend rest
      refine ⟨cons e hsrc htgt rest', ?_⟩
      rw [word_cons, hrest', hrest]
      simp [dbFirstChar, e]

/-- Splitting a walk at any visited vertex `x ∈ p.vertices`. -/
theorem split_at_vertex {u v x : DBVertex α M} (p : DBWalk α M u v) (hx : x ∈ p.vertices) :
    ∃ (p₁ : DBWalk α M u x) (p₂ : DBWalk α M x v), p = p₁.append p₂ := by
  induction p with
  | nil w =>
    simp only [vertices, List.mem_singleton] at hx
    subst hx
    exact ⟨nil _, nil _, rfl⟩
  | cons e hs ht rest ih =>
    simp only [vertices, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact ⟨nil _, cons e hs ht rest, rfl⟩
    · obtain ⟨p₁, p₂, hp⟩ := ih hx'
      exact ⟨cons e hs ht p₁, p₂, by rw [hp]; rfl⟩

/-- Splitting a walk at an occurring edge `e` (`0 < p.edgeCount e`). -/
theorem split_at_edge [DecidableEq α] {u v : DBVertex α M} (p : DBWalk α M u v)
    {e : DBEdge α M} (he : 0 < p.edgeCount e) :
    ∃ (p₁ : DBWalk α M u (dbSrc e)) (p₂ : DBWalk α M (dbTgt e) v),
      p = p₁.append (cons e rfl rfl p₂) := by
  induction p with
  | nil _ => simp [edgeCount] at he
  | cons e' hs ht rest ih =>
    simp only [edgeCount] at he
    by_cases heq : e' = e
    · subst heq
      cases hs; cases ht
      exact ⟨nil _, rest, rfl⟩
    · simp only [heq, ↓reduceIte, Nat.zero_add] at he
      obtain ⟨p₁, p₂, hp⟩ := ih he
      exact ⟨cons e' hs ht p₁, p₂, by rw [hp]; rfl⟩

/-- If an edge occurs in `p`, both its endpoints lie in `p.vertices`. -/
theorem src_mem_vertices_of_edgeCount_pos [DecidableEq α] {u v : DBVertex α M}
    (p : DBWalk α M u v) {e : DBEdge α M} (he : 0 < p.edgeCount e) :
    dbSrc e ∈ p.vertices := by
  obtain ⟨p₁, p₂, rfl⟩ := split_at_edge p he
  rw [mem_vertices_append]
  exact Or.inl p₁.end_mem_vertices

/-- If a walk `p : x → y` leaves a vertex set `U` (`x ∈ U`, `y ∉ U`), then `p` contains an edge
from `U` to `Uᶜ`. -/
theorem exists_exit_edge [DecidableEq α] {u v : DBVertex α M} (p : DBWalk α M u v)
    (U : Set (DBVertex α M)) (hu : u ∈ U) (hv : v ∉ U) :
    ∃ e : DBEdge α M, 0 < p.edgeCount e ∧ dbSrc e ∈ U ∧ dbTgt e ∉ U := by
  induction p with
  | nil w => exact absurd hu hv
  | cons e hs ht rest ih =>
    rename_i u₀ v₀ w₀
    by_cases hv₀ : v₀ ∈ U
    · obtain ⟨e', he', hsrc, htgt⟩ := ih hv₀ hv
      refine ⟨e', ?_, hsrc, htgt⟩
      simp only [edgeCount]
      omega
    · refine ⟨e, ?_, hs.symm ▸ hu, ht.symm ▸ hv₀⟩
      simp [edgeCount]

/-- Removing cycles from a walk yields a simple walk (`Nodup` vertices) using a subset of edges. -/
theorem exists_simple_subwalk [DecidableEq α] {u v : DBVertex α M} (p : DBWalk α M u v) :
    ∃ q : DBWalk α M u v, q.vertices.Nodup ∧ ∀ e, q.edgeCount e ≤ p.edgeCount e := by
  generalize hn : p.length = n
  induction n using Nat.strongRecOn generalizing u v p with
  | ind n ih =>
    cases p with
    | nil _ => exact ⟨nil u, by simp [vertices], fun _ => le_rfl⟩
    | cons e hs ht rest =>
      simp only [length_cons] at hn
      by_cases hmem : u ∈ rest.vertices
      · obtain ⟨r₁, r₂, hr⟩ := rest.split_at_vertex hmem
        have hr2_lt : r₂.length < n := by
          have : rest.length = r₁.length + r₂.length := by rw [hr, length_append]
          omega
        obtain ⟨q, hnd, hle⟩ := ih r₂.length hr2_lt r₂ rfl
        refine ⟨q, hnd, fun e' => ?_⟩
        have hcount : (cons e hs ht rest).edgeCount e' =
            (if e = e' then 1 else 0) + r₁.edgeCount e' + r₂.edgeCount e' := by
          rw [edgeCount, hr, edgeCount_append]; omega
        have := hle e'
        omega
      · obtain ⟨q, hnd, hle⟩ := ih rest.length (by omega) rest rfl
        have hu_notin_q : u ∉ q.vertices := by
          intro hu_q
          have hq_sub : ∀ {a b : DBVertex α M} (r : DBWalk α M a b),
              (∀ e'', r.edgeCount e'' ≤ rest.edgeCount e'') → a ∈ rest.vertices →
              ∀ z ∈ r.vertices, z ∈ rest.vertices := by
            intro a b r hle_r ha z hz
            induction r with
            | nil _ => simp only [vertices, List.mem_singleton] at hz; exact hz ▸ ha
            | cons e1 hs1 ht1 r1 ihr1 =>
              simp only [vertices, List.mem_cons] at hz
              rcases hz with rfl | hz'
              · exact ha
              · have he1 : 0 < rest.edgeCount e1 := by
                  have := hle_r e1
                  simp only [edgeCount, ↓reduceIte] at this
                  omega
                obtain ⟨s₁, s₂, hrest_eq⟩ := rest.split_at_edge he1
                have hv1 : dbTgt e1 ∈ rest.vertices := by
                  rw [hrest_eq, mem_vertices_append]
                  right
                  simp [vertices]
                exact ihr1 (fun e'' => le_trans (by simp [edgeCount]) (hle_r e''))
                  (ht1 ▸ hv1) hz'
          exact hmem (hq_sub q hle rest.start_mem_vertices u hu_q)
        refine ⟨cons e hs ht q, ?_, fun e' => ?_⟩
        · simp [vertices, hu_notin_q, hnd]
        · simp only [edgeCount]
          have := hle e'
          omega

/-- A simple walk visits every edge at most once. -/
theorem edgeCount_le_one_of_nodup_vertices [DecidableEq α] {u v : DBVertex α M}
    (p : DBWalk α M u v) (hnd : p.vertices.Nodup) (e : DBEdge α M) :
    p.edgeCount e ≤ 1 := by
  induction p with
  | nil _ => simp [edgeCount]
  | cons e' hs ht rest ih =>
    simp only [vertices, List.nodup_cons] at hnd
    simp only [edgeCount]
    split_ifs with heq
    · subst heq
      have h0 : rest.edgeCount e' = 0 := by
        by_contra hpos
        have hsrc : dbSrc e' ∈ rest.vertices :=
          rest.src_mem_vertices_of_edgeCount_pos (Nat.pos_of_ne_zero hpos)
        rw [hs] at hsrc
        exact hnd.1 hsrc
      omega
    · simp only [Nat.zero_add]
      exact ih hnd.2

end DBWalk

/-! ### Balanced counts, Euler's theorem, and circulations on de Bruijn graphs -/

section EulerAndCirculations

variable {α : Type*} [Fintype α] [DecidableEq α] {M : ℕ}

/-- Out-degree of vertex `v` under edge-count function `c`. -/
@[expose] def outDeg (c : DBEdge α M → ℕ) (v : DBVertex α M) : ℕ :=
  ∑ e ∈ Finset.univ.filter (fun e => dbSrc e = v), c e

/-- In-degree of vertex `v` under edge-count function `c`. -/
@[expose] def inDeg (c : DBEdge α M → ℕ) (v : DBVertex α M) : ℕ :=
  ∑ e ∈ Finset.univ.filter (fun e => dbTgt e = v), c e

theorem outDeg_eq_sum (c : DBEdge α M → ℕ) (v : DBVertex α M) :
    outDeg c v = ∑ e ∈ Finset.univ.filter (fun e => dbSrc e = v), c e := rfl

theorem inDeg_eq_sum (c : DBEdge α M → ℕ) (v : DBVertex α M) :
    inDeg c v = ∑ e ∈ Finset.univ.filter (fun e => dbTgt e = v), c e := rfl

/-- Total number of edges in `c`. -/
@[expose] def totalEdges (c : DBEdge α M → ℕ) : ℕ :=
  ∑ e : DBEdge α M, c e

/-- Edge count `c` is balanced for a walk from `x` to `y`. -/
@[expose] def IsBalanced (c : DBEdge α M → ℕ) (x y : DBVertex α M) : Prop :=
  ∀ v : DBVertex α M, outDeg c v + (if v = y then 1 else 0) = inDeg c v + (if v = x then 1 else 0)

/-- Nonnegative circulation: `outDeg c v = inDeg c v` for every vertex `v`. -/
@[expose] def IsNatCirculation (c : DBEdge α M → ℕ) : Prop :=
  ∀ v : DBVertex α M, outDeg c v = inDeg c v

/-- Integer circulation on `DBEdge α M`. -/
@[expose] def IsIntCirculation (d : DBEdge α M → ℤ) : Prop :=
  ∀ v : DBVertex α M,
    ∑ e ∈ Finset.univ.filter (fun e => dbSrc e = v), d e =
    ∑ e ∈ Finset.univ.filter (fun e => dbTgt e = v), d e

theorem isBalanced_edgeCount {x y : DBVertex α M} (p : DBWalk α M x y) :
    IsBalanced (fun e => p.edgeCount e) x y := by
  induction p with
  | nil w =>
    intro v
    simp [outDeg, inDeg, DBWalk.edgeCount]
  | cons e hs ht rest ih =>
    rename_i u₀ v₀ w₀
    intro v
    have hout : outDeg (fun e' => (DBWalk.cons e hs ht rest).edgeCount e') v =
        (if v = u₀ then 1 else 0) + outDeg (fun e' => rest.edgeCount e') v := by
      simp only [outDeg, DBWalk.edgeCount, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_ite_eq]
      simp [hs, eq_comm]
    have hin : inDeg (fun e' => (DBWalk.cons e hs ht rest).edgeCount e') v =
        (if v = v₀ then 1 else 0) + inDeg (fun e' => rest.edgeCount e') v := by
      simp only [inDeg, DBWalk.edgeCount, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_ite_eq]
      simp [ht, eq_comm]
    have hih := ih v
    rw [hout, hin]
    split_ifs at hih ⊢ <;> omega

theorem isNatCirculation_of_closed_walk {x : DBVertex α M} (p : DBWalk α M x x) :
    IsNatCirculation (fun e => p.edgeCount e) := by
  intro v
  have h := isBalanced_edgeCount p v
  omega

/-- Single-edge decrement function `c - 1_{e₀}`. -/
private def decEdge (c : DBEdge α M → ℕ) (e₀ : DBEdge α M) : DBEdge α M → ℕ :=
  fun e => if e = e₀ then c e - 1 else c e

private theorem outDeg_decEdge {c : DBEdge α M → ℕ} {e₀ : DBEdge α M} (hpos : 0 < c e₀)
    (v : DBVertex α M) :
    outDeg (decEdge c e₀) v + (if v = dbSrc e₀ then 1 else 0) = outDeg c v := by
  simp only [outDeg, decEdge]
  by_cases h : v = dbSrc e₀
  · subst h
    have hmem : e₀ ∈ Finset.univ.filter (fun e => dbSrc e = dbSrc e₀) := by simp
    simp only [↓reduceIte]
    rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
    simp only [↓reduceIte]
    have hrest : ∑ x ∈ (Finset.univ.filter (fun e => dbSrc e = dbSrc e₀)).erase e₀,
        (if x = e₀ then c x - 1 else c x) =
        ∑ x ∈ (Finset.univ.filter (fun e => dbSrc e = dbSrc e₀)).erase e₀, c x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      simp [Finset.ne_of_mem_erase hx]
    rw [hrest]
    omega
  · simp only [h, ↓reduceIte, Nat.add_zero]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxv : dbSrc x = v := (Finset.mem_filter.mp hx).2
    have hne : x ≠ e₀ := fun heq => h (hxv.symm.trans (congrArg dbSrc heq))
    simp [hne]

private theorem inDeg_decEdge {c : DBEdge α M → ℕ} {e₀ : DBEdge α M} (hpos : 0 < c e₀)
    (v : DBVertex α M) :
    inDeg (decEdge c e₀) v + (if v = dbTgt e₀ then 1 else 0) = inDeg c v := by
  simp only [inDeg, decEdge]
  by_cases h : v = dbTgt e₀
  · subst h
    have hmem : e₀ ∈ Finset.univ.filter (fun e => dbTgt e = dbTgt e₀) := by simp
    simp only [↓reduceIte]
    rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
    simp only [↓reduceIte]
    have hrest : ∑ x ∈ (Finset.univ.filter (fun e => dbTgt e = dbTgt e₀)).erase e₀,
        (if x = e₀ then c x - 1 else c x) =
        ∑ x ∈ (Finset.univ.filter (fun e => dbTgt e = dbTgt e₀)).erase e₀, c x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      simp [Finset.ne_of_mem_erase hx]
    rw [hrest]
    omega
  · simp only [h, ↓reduceIte, Nat.add_zero]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxv : dbTgt x = v := (Finset.mem_filter.mp hx).2
    have hne : x ≠ e₀ := fun heq => h (hxv.symm.trans (congrArg dbTgt heq))
    simp [hne]

private theorem totalEdges_decEdge {c : DBEdge α M → ℕ} {e₀ : DBEdge α M} (hpos : 0 < c e₀) :
    totalEdges (decEdge c e₀) + 1 = totalEdges c := by
  simp only [totalEdges, decEdge]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ e₀)]
  simp only [↓reduceIte]
  have hrest : ∑ x ∈ Finset.univ.erase e₀, (if x = e₀ then c x - 1 else c x) =
      ∑ x ∈ Finset.univ.erase e₀, c x := by
    refine Finset.sum_congr rfl fun x hx => by simp [Finset.ne_of_mem_erase hx]
  rw [hrest]
  omega

/-- Greedy walk extraction from a balanced count `c` for `x → y`: produces a walk `p : x → y`
with `p.edgeCount ≤ c` and positive length whenever `x = y` and `0 < outDeg c x`. -/
private theorem exists_greedy_walk (c : DBEdge α M → ℕ) (x y : DBVertex α M)
    (hbal : IsBalanced c x y) :
    ∃ p : DBWalk α M x y,
      (∀ e, p.edgeCount e ≤ c e) ∧
      (x = y → 0 < outDeg c x → 0 < p.length) := by
  generalize hn : totalEdges c = n
  induction n using Nat.strongRecOn generalizing c x with
  | ind n ih =>
    by_cases hout : 0 < outDeg c x
    · have hex : ∃ e ∈ Finset.univ.filter (fun e => dbSrc e = x), 0 < c e := by
        by_contra hall
        push Not at hall
        have : outDeg c x = 0 := Finset.sum_eq_zero fun e he => Nat.eq_zero_of_le_zero (hall e he)
        omega
      obtain ⟨e₀, he₀_mem, he₀_pos⟩ := hex
      have hsrc : dbSrc e₀ = x := (Finset.mem_filter.mp he₀_mem).2
      let c' := decEdge c e₀
      have hbal' : IsBalanced c' (dbTgt e₀) y := by
        intro v
        have h0 := hbal v
        have ho := outDeg_decEdge he₀_pos v
        have hi := inDeg_decEdge he₀_pos v
        rw [hsrc] at ho
        change outDeg (decEdge c e₀) v + (if v = y then 1 else 0) =
          inDeg (decEdge c e₀) v + (if v = dbTgt e₀ then 1 else 0)
        split_ifs at h0 ho hi ⊢ <;> omega
      have htot' : totalEdges c' < n := by
        have := totalEdges_decEdge he₀_pos
        dsimp only [c']
        omega
      obtain ⟨rest, hle, _⟩ := ih (totalEdges c') htot' c' (dbTgt e₀) hbal' rfl
      refine ⟨DBWalk.cons e₀ hsrc rfl rest, fun e => ?_, fun _ _ => Nat.succ_pos _⟩
      simp only [DBWalk.edgeCount]
      have hle' := hle e
      simp only [c', decEdge] at hle'
      by_cases heq : e₀ = e
      · subst heq; simp only [↓reduceIte] at hle' ⊢; omega
      · have heq' : e ≠ e₀ := Ne.symm heq
        simp only [heq, heq', ↓reduceIte, Nat.zero_add] at hle' ⊢
        exact hle'
    · have hxy : x = y := by
        have h0 := hbal x
        by_contra hne
        simp only [hne, ↓reduceIte, Nat.add_zero] at h0
        omega
      subst hxy
      exact ⟨DBWalk.nil x, fun _ => Nat.zero_le _, fun _ hpos => absurd hpos hout⟩

/-- **Euler / Hierholzer Theorem**: if `c` is balanced for `x → y` and every edge `e` with
`0 < c e` is reachable from `x` in the support of `c`, then there is a walk `p : x → y`
with exact edge multiplicities `c`. -/
theorem exists_dbWalk_of_balanced (c : DBEdge α M → ℕ) (x y : DBVertex α M)
    (hbal : IsBalanced c x y)
    (hconn : ∀ e : DBEdge α M, 0 < c e →
      ∃ r : DBWalk α M x (dbSrc e), ∀ e', 0 < r.edgeCount e' → 0 < c e') :
    ∃ p : DBWalk α M x y, ∀ e, p.edgeCount e = c e := by
  -- Start with a greedy walk `p₀ : x → y` with `p₀.edgeCount ≤ c`, then splice closed cycles
  obtain ⟨p₀, hle₀, _⟩ := exists_greedy_walk c x y hbal
  -- Induct on leftover edge count `totalEdges (fun e => c e - p.edgeCount e)`
  suffices h : ∀ (m : ℕ) (p : DBWalk α M x y),
      (∀ e, p.edgeCount e ≤ c e) →
      totalEdges (fun e => c e - p.edgeCount e) = m →
      ∃ q : DBWalk α M x y, ∀ e, q.edgeCount e = c e from
    h _ p₀ hle₀ rfl
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro p hle hm
    by_cases hm0 : m = 0
    · refine ⟨p, fun e => ?_⟩
      have hsum0 : ∑ e' : DBEdge α M, (c e' - p.edgeCount e') = 0 := hm.trans hm0
      have hzero : c e - p.edgeCount e = 0 :=
        Finset.sum_eq_zero_iff.mp hsum0 e (Finset.mem_univ e)
      have := hle e
      omega
    · let rem : DBEdge α M → ℕ := fun e => c e - p.edgeCount e
      have hbal_rem : IsNatCirculation rem := by
        intro v
        have h1 := hbal v
        have h2 := isBalanced_edgeCount p v
        have hout_rem : outDeg rem v + outDeg (fun e => p.edgeCount e) v = outDeg c v := by
          simp only [outDeg, rem, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun e _ => Nat.sub_add_cancel (hle e)
        have hin_rem : inDeg rem v + inDeg (fun e => p.edgeCount e) v = inDeg c v := by
          simp only [inDeg, rem, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun e _ => Nat.sub_add_cancel (hle e)
        omega
      -- Find an edge `e₁` with `0 < rem e₁`
      have hex_rem : ∃ e₁ : DBEdge α M, 0 < rem e₁ := by
        by_contra hall
        push Not at hall
        have : totalEdges rem = 0 := Finset.sum_eq_zero fun e _ => Nat.eq_zero_of_le_zero (hall e)
        exact hm0 (hm.symm.trans this)
      obtain ⟨e₁, he₁_pos⟩ := hex_rem
      -- Find a vertex `v ∈ p.vertices` with `0 < outDeg rem v`
      have hex_v : ∃ v ∈ p.vertices, 0 < outDeg rem v := by
        have hc_e₁ : 0 < c e₁ := by have := hle e₁; simp only [rem] at he₁_pos; omega
        obtain ⟨r, hr_supp⟩ := hconn e₁ hc_e₁
        -- If `dbSrc e₁ ∈ p.vertices`, done; else `r` exits `{v | v ∈ p.vertices}`
        by_cases hmem : dbSrc e₁ ∈ p.vertices
        · refine ⟨dbSrc e₁, hmem, ?_⟩
          have he₁_in : e₁ ∈ Finset.univ.filter (fun e => dbSrc e = dbSrc e₁) := by simp
          exact lt_of_lt_of_le he₁_pos (Finset.single_le_sum (fun _ _ => Nat.zero_le _) he₁_in)
        · obtain ⟨e₂, he₂_r, hsrc₂, htgt₂⟩ :=
            r.exists_exit_edge { v | v ∈ p.vertices } p.start_mem_vertices hmem
          have hc_e₂ : 0 < c e₂ := hr_supp e₂ he₂_r
          -- `e₂` cannot occur in `p` since `dbTgt e₂ ∉ p.vertices`!
          have hp_e₂ : p.edgeCount e₂ = 0 := by
            by_contra hp_pos
            obtain ⟨s₁, s₂, hp_eq⟩ := p.split_at_edge (Nat.pos_of_ne_zero hp_pos)
            have ht_mem : dbTgt e₂ ∈ p.vertices := by
              rw [hp_eq, DBWalk.mem_vertices_append]
              right; simp [DBWalk.vertices]
            exact htgt₂ ht_mem
          have hrem_e₂ : 0 < rem e₂ := by simp only [rem, hp_e₂, Nat.sub_zero]; exact hc_e₂
          refine ⟨dbSrc e₂, hsrc₂, ?_⟩
          have he₂_in : e₂ ∈ Finset.univ.filter (fun e => dbSrc e = dbSrc e₂) := by simp
          exact lt_of_lt_of_le hrem_e₂ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) he₂_in)
      obtain ⟨v, hv_mem, hv_out⟩ := hex_v
      have hbal_v : IsBalanced rem v v := fun w => by
        have := hbal_rem w; omega
      obtain ⟨cyc, hcyc_le, hcyc_pos⟩ := exists_greedy_walk rem v v hbal_v
      have hcyc_len : 0 < cyc.length := hcyc_pos rfl hv_out
      obtain ⟨p₁, p₂, hp_eq⟩ := p.split_at_vertex hv_mem
      let p' := (p₁.append cyc).append p₂
      have hp'_count : ∀ e, p'.edgeCount e = p.edgeCount e + cyc.edgeCount e := by
        intro e
        have h1 : p.edgeCount e = p₁.edgeCount e + p₂.edgeCount e := by
          rw [hp_eq, DBWalk.edgeCount_append]
        simp only [p', DBWalk.edgeCount_append]
        omega
      have hp'_le : ∀ e, p'.edgeCount e ≤ c e := by
        intro e
        have h1 := hcyc_le e
        have h2 := hle e
        rw [hp'_count e]
        simp only [rem] at h1
        omega
      have hcyc_sum_pos : 0 < totalEdges (fun e => cyc.edgeCount e) := by
        cases cyc with
        | nil _ => simp at hcyc_len
        | cons e₀ hs₀ ht₀ rest =>
          have : 0 < (DBWalk.cons e₀ hs₀ ht₀ rest).edgeCount e₀ := by simp [DBWalk.edgeCount]
          exact lt_of_lt_of_le this (Finset.single_le_sum
            (f := fun e => (DBWalk.cons e₀ hs₀ ht₀ rest).edgeCount e)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ e₀))
      have hm'_lt : totalEdges (fun e => c e - p'.edgeCount e) < m := by
        have hsum_eq : totalEdges (fun e => c e - p'.edgeCount e) +
            totalEdges (fun e => cyc.edgeCount e) = m := by
          rw [← hm]
          simp only [totalEdges, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ => ?_
          have h1 := hp'_count e
          have h2 := hp'_le e
          omega
        omega
      exact ih _ hm'_lt p' hp'_le rfl

omit [Fintype α] [DecidableEq α] in
private theorem vertices_nodup_right_of_append {u v w : DBVertex α M}
    (p₁ : DBWalk α M u v) (p₂ : DBWalk α M v w) (h : (p₁.append p₂).vertices.Nodup) :
    p₂.vertices.Nodup := by
  induction p₁ with
  | nil _ => exact h
  | cons _ _ _ _ ih => exact ih p₂ (List.nodup_cons.mp h).2

/-- Any nonzero nonnegative circulation contains a nonempty simple closed walk in its support. -/
theorem exists_simple_cycle_of_nat_circulation (f : DBEdge α M → ℕ)
    (hcirc : IsNatCirculation f) (hne : ∃ e, 0 < f e) :
    ∃ (v : DBVertex α M) (D : DBWalk α M v v),
      0 < D.length ∧ (∀ e, D.edgeCount e ≤ 1) ∧ (∀ e, 0 < D.edgeCount e → 0 < f e) := by
  obtain ⟨e₀, he₀⟩ := hne
  have hbal : IsBalanced f (dbSrc e₀) (dbSrc e₀) := fun v => by
    have := hcirc v; omega
  have hout : 0 < outDeg f (dbSrc e₀) :=
    lt_of_lt_of_le he₀ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (by simp))
  obtain ⟨w, hw_le, hw_pos⟩ := exists_greedy_walk f (dbSrc e₀) (dbSrc e₀) hbal
  have hw_len : 0 < w.length := hw_pos rfl hout
  -- Shrink `w` to a minimal-length nonempty closed walk (hence every edge occurs ≤ 1 time!)
  suffices h : ∀ (n : ℕ) (x : DBVertex α M) (p : DBWalk α M x x),
      p.length = n → 0 < n → (∀ e, 0 < p.edgeCount e → 0 < f e) →
      ∃ (v : DBVertex α M) (D : DBWalk α M v v),
        0 < D.length ∧ (∀ e, D.edgeCount e ≤ 1) ∧ (∀ e, 0 < D.edgeCount e → 0 < f e) from
    h w.length (dbSrc e₀) w rfl hw_len (fun e he => lt_of_lt_of_le he (hw_le e))
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x p hn hpos hsupp
    cases p with
    | nil _ => simp at hn; omega
    | cons e hs ht rest =>
      simp only [DBWalk.length_cons] at hn
      -- Obtain a simple walk `r : v → x` from `rest`, then close it with `e`
      obtain ⟨r, hr_nd, hr_le⟩ := rest.exists_simple_subwalk
      refine ⟨x, DBWalk.cons e hs ht r, Nat.succ_pos _, fun e' => ?_, fun e' he' => ?_⟩
      · simp only [DBWalk.edgeCount]
        split_ifs with heq
        · subst heq
          have h0 : r.edgeCount e = 0 := by
            by_contra hr_pos
            obtain ⟨r₁, r₂, hr_eq⟩ := r.split_at_edge (Nat.pos_of_ne_zero hr_pos)
            have hnd2 : (r₁.append (DBWalk.cons e rfl rfl r₂)).vertices.Nodup := hr_eq ▸ hr_nd
            have hcons_nd : (DBWalk.cons e rfl rfl r₂).vertices.Nodup :=
              vertices_nodup_right_of_append r₁ (DBWalk.cons e rfl rfl r₂) hnd2
            simp only [DBWalk.vertices, List.nodup_cons] at hcons_nd
            have hend : dbSrc e ∈ r₂.vertices := hs.symm ▸ r₂.end_mem_vertices
            exact hcons_nd.1 hend
          omega
        · simp only [Nat.zero_add]
          exact r.edgeCount_le_one_of_nodup_vertices hr_nd e'
      · apply hsupp e'
        simp only [DBWalk.edgeCount] at he' ⊢
        have := hr_le e'
        split_ifs at he' ⊢ <;> omega

/-- Every nonnegative circulation `f` decomposes into a list of simple directed cycles supported on
`supp(f)`. -/
theorem exists_cycle_decomp_of_nat_circulation (f : DBEdge α M → ℕ)
    (hcirc : IsNatCirculation f) :
    ∃ cycles : List (Σ v : DBVertex α M, DBWalk α M v v),
      (∀ c ∈ cycles, 0 < c.2.length ∧ (∀ e, c.2.edgeCount e ≤ 1) ∧
        (∀ e, 0 < c.2.edgeCount e → 0 < f e)) ∧
      (∀ e, f e = (cycles.map fun c => c.2.edgeCount e).sum) := by
  generalize hn : totalEdges f = n
  induction n using Nat.strongRecOn generalizing f with
  | ind n ih =>
    by_cases h0 : n = 0
    · refine ⟨[], by simp, fun e => ?_⟩
      simp only [List.map_nil, List.sum_nil]
      have hsum : ∑ e' : DBEdge α M, f e' = 0 := hn.trans h0
      exact Finset.sum_eq_zero_iff.mp hsum e (Finset.mem_univ e)
    · have hne : ∃ e, 0 < f e := by
        by_contra hall
        push Not at hall
        exact h0 (hn.symm.trans (Finset.sum_eq_zero fun e _ => Nat.eq_zero_of_le_zero (hall e)))
      obtain ⟨v, D, hDlen, hD1, hDsupp⟩ := exists_simple_cycle_of_nat_circulation f hcirc hne
      have hDle : ∀ e, D.edgeCount e ≤ f e := fun e => by
        by_cases h : D.edgeCount e = 0
        · omega
        · have := hD1 e
          have := hDsupp e (Nat.pos_of_ne_zero h)
          omega
      let f' : DBEdge α M → ℕ := fun e => f e - D.edgeCount e
      have hcirc' : IsNatCirculation f' := by
        intro w
        have h1 := hcirc w
        have h2 := isNatCirculation_of_closed_walk D w
        have ho : outDeg f' w + outDeg (fun e => D.edgeCount e) w = outDeg f w := by
          simp only [outDeg, f', ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun e _ => Nat.sub_add_cancel (hDle e)
        have hi : inDeg f' w + inDeg (fun e => D.edgeCount e) w = inDeg f w := by
          simp only [inDeg, f', ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun e _ => Nat.sub_add_cancel (hDle e)
        omega
      have hDsum_pos : 0 < totalEdges (fun e => D.edgeCount e) := by
        cases D with
        | nil _ => simp at hDlen
        | cons e₀ hs₀ ht₀ rest =>
          have : 0 < (DBWalk.cons e₀ hs₀ ht₀ rest).edgeCount e₀ := by simp [DBWalk.edgeCount]
          exact lt_of_lt_of_le this (Finset.single_le_sum
            (f := fun e => (DBWalk.cons e₀ hs₀ ht₀ rest).edgeCount e)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ e₀))
      have hlt : totalEdges f' < n := by
        have hadd : totalEdges f' + totalEdges (fun e => D.edgeCount e) = n := by
          rw [← hn]
          simp only [totalEdges, f', ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun e _ => Nat.sub_add_cancel (hDle e)
        omega
      obtain ⟨rest, hrest_ok, hrest_sum⟩ := ih (totalEdges f') hlt f' hcirc' rfl
      refine ⟨⟨v, D⟩ :: rest, ?_, fun e => ?_⟩
      · intro c hc
        simp only [List.mem_cons] at hc
        rcases hc with rfl | hc'
        · exact ⟨hDlen, hD1, hDsupp⟩
        · obtain ⟨h1, h2, h3⟩ := hrest_ok c hc'
          exact ⟨h1, h2, fun e he => lt_of_lt_of_le (h3 e he) (Nat.sub_le _ _)⟩
      · simp only [List.map_cons, List.sum_cons]
        have h1 := hrest_sum e
        have h2 := hDle e
        simp only [f'] at h1
        omega

/-- Residual-edge step for integer circulations: `(e, true)` follows `e` when `d e > 0`, and
`(e, false)` reverses `e` when `d e < 0`. -/
private def resSrc (r : DBEdge α M × Bool) : DBVertex α M :=
  if r.2 then dbSrc r.1 else dbTgt r.1

private def resTgt (r : DBEdge α M × Bool) : DBVertex α M :=
  if r.2 then dbTgt r.1 else dbSrc r.1

private def resActive (d : DBEdge α M → ℤ) (r : DBEdge α M × Bool) : Prop :=
  if r.2 then 0 < d r.1 else d r.1 < 0

/-- For any nonzero integer circulation `d`, there exist disjoint edge sets `C⁺, C⁻` (not both
empty) with `d > 0` on `C⁺`, `d < 0` on `C⁻`, such that `1_{C⁺} - 1_{C⁻}` is an integer
circulation. -/
theorem exists_signed_cycle_of_int_circulation (d : DBEdge α M → ℤ)
    (hcirc : IsIntCirculation d) (hne : ∃ e, d e ≠ 0) :
    ∃ (Cpos Cneg : Finset (DBEdge α M)),
      Disjoint Cpos Cneg ∧
      (Cpos.Nonempty ∨ Cneg.Nonempty) ∧
      (∀ e ∈ Cpos, 0 < d e) ∧
      (∀ e ∈ Cneg, d e < 0) ∧
      IsIntCirculation (fun e => (if e ∈ Cpos then (1 : ℤ) else 0) -
        (if e ∈ Cneg then (1 : ℤ) else 0)) := by
  classical
  -- Every vertex with an incoming active residual edge has an outgoing active residual edge!
  have hout_of_in : ∀ r₀ : DBEdge α M × Bool, resActive d r₀ →
      ∃ r₁ : DBEdge α M × Bool, resActive d r₁ ∧ resSrc r₁ = resTgt r₀ := by
    intro r₀ hr₀
    set v := resTgt r₀
    by_contra hno
    push Not at hno
    -- If no active residual edge leaves `v`, then:
    -- every `e` with `dbSrc e = v` has `d e ≤ 0`, and every `e` with `dbTgt e = v` has `d e ≥ 0`
    have hsrc_le : ∀ e : DBEdge α M, dbSrc e = v → d e ≤ 0 := by
      intro e he
      by_contra hgt
      push Not at hgt
      exact hno (e, true) hgt (by simp [resSrc, he])
    have htgt_ge : ∀ e : DBEdge α M, dbTgt e = v → 0 ≤ d e := by
      intro e he
      by_contra hlt
      push Not at hlt
      exact hno (e, false) hlt (by simp [resSrc, he])
    have hsum_le : ∑ e ∈ Finset.univ.filter (fun e => dbSrc e = v), d e ≤ 0 :=
      Finset.sum_nonpos fun e he => hsrc_le e (Finset.mem_filter.mp he).2
    have hsum_ge : 0 ≤ ∑ e ∈ Finset.univ.filter (fun e => dbTgt e = v), d e :=
      Finset.sum_nonneg fun e he => htgt_ge e (Finset.mem_filter.mp he).2
    -- Yet `r₀` itself enters `v` with strictly nonzero contribution!
    cases hb : r₀.2 with
    | true =>
      have hpos : 0 < d r₀.1 := by simpa [resActive, hb] using hr₀
      have htgt : dbTgt r₀.1 = v := by simp [v, resTgt, hb]
      have hmem : r₀.1 ∈ Finset.univ.filter (fun e => dbTgt e = v) := by simp [htgt]
      have hstrict : 0 < ∑ e ∈ Finset.univ.filter (fun e => dbTgt e = v), d e := by
        rw [← Finset.add_sum_erase _ _ hmem]
        have hrest := Finset.sum_nonneg fun e (he : e ∈ (Finset.univ.filter _).erase r₀.1) =>
          htgt_ge e (Finset.mem_filter.mp (Finset.mem_of_mem_erase he)).2
        linarith
      have heq := hcirc v
      linarith
    | false =>
      have hneg : d r₀.1 < 0 := by simpa [resActive, hb] using hr₀
      have hsrc : dbSrc r₀.1 = v := by simp [v, resTgt, hb]
      have hmem : r₀.1 ∈ Finset.univ.filter (fun e => dbSrc e = v) := by simp [hsrc]
      have hstrict : ∑ e ∈ Finset.univ.filter (fun e => dbSrc e = v), d e < 0 := by
        rw [← Finset.add_sum_erase _ _ hmem]
        have hrest := Finset.sum_nonpos fun e (he : e ∈ (Finset.univ.filter _).erase r₀.1) =>
          hsrc_le e (Finset.mem_filter.mp (Finset.mem_of_mem_erase he)).2
        linarith
      have heq := hcirc v
      linarith
  -- Start from an active residual edge and walk until repeating a vertex!
  obtain ⟨e₀, he₀⟩ := hne
  let r_init : DBEdge α M × Bool := if 0 < d e₀ then (e₀, true) else (e₀, false)
  have hr_init : resActive d r_init := by
    simp only [r_init]
    split_ifs with h
    · exact h
    · simp only [resActive, Bool.false_eq_true, ↓reduceIte]; omega
  -- Build a sequence of active residual edges by recursion
  let nextEdge : { r : DBEdge α M × Bool // resActive d r } →
      { r : DBEdge α M × Bool // resActive d r } :=
    fun r =>
      let h := hout_of_in r.1 r.2
      ⟨h.choose, h.choose_spec.1⟩
  let seq : ℕ → { r : DBEdge α M × Bool // resActive d r } := fun k =>
    nextEdge^[k] ⟨r_init, hr_init⟩
  have hchain : ∀ k : ℕ, resSrc (seq (k + 1)).1 = resTgt (seq k).1 := by
    intro k
    have hstep : seq (k + 1) = nextEdge (seq k) := Function.iterate_succ_apply' nextEdge k _
    rw [hstep]
    exact (hout_of_in (seq k).1 (seq k).2).choose_spec.2
  -- Vertices `vseq k := resSrc (seq k).1` must repeat by pigeonhole
  let vseq : ℕ → DBVertex α M := fun k => resSrc (seq k).1
  obtain ⟨i, j, hij_ne, hij_eq⟩ := Finite.exists_ne_map_eq_of_infinite vseq
  wlog hlt : i < j generalizing i j
  · exact this j i hij_ne.symm hij_eq.symm (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) hij_ne.symm)
  -- Pick minimal `L > 0` with `vseq a = vseq (a + L)` so the `L` vertices are pairwise distinct
  let P : ℕ → Prop := fun len => 0 < len ∧ ∃ a : ℕ, vseq a = vseq (a + len)
  have hexP : ∃ len, P len := ⟨j - i, Nat.sub_pos_of_lt hlt, i, by
    rw [Nat.add_sub_cancel' hlt.le]; exact hij_eq⟩
  let L := Nat.find hexP
  have hL_spec : P L := Nat.find_spec hexP
  have hL_pos : 0 < L := hL_spec.1
  obtain ⟨a, ha_eq⟩ := hL_spec.2
  have hmin : ∀ m < L, 0 < m → ∀ b : ℕ, vseq b ≠ vseq (b + m) := by
    intro m hm hmp b hbm
    exact Nat.find_min hexP hm ⟨hmp, b, hbm⟩
  -- Hence the `L` vertices `vseq (a + k)` (`k < L`) are pairwise distinct
  have hv_inj : ∀ k₁ k₂, k₁ < L → k₂ < L → vseq (a + k₁) = vseq (a + k₂) → k₁ = k₂ := by
    intro k₁ k₂ hk₁ hk₂ heq
    by_contra hne_k
    wlog hlt_k : k₁ < k₂ generalizing k₁ k₂
    · exact this k₂ k₁ hk₂ hk₁ heq.symm (Ne.symm hne_k)
        (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt_k) (Ne.symm hne_k))
    have hdiff_pos : 0 < k₂ - k₁ := Nat.sub_pos_of_lt hlt_k
    have hdiff_lt : k₂ - k₁ < L := by omega
    have : vseq (a + k₁) = vseq ((a + k₁) + (k₂ - k₁)) := by
      rw [show (a + k₁) + (k₂ - k₁) = a + k₂ by omega]; exact heq
    exact hmin (k₂ - k₁) hdiff_lt hdiff_pos (a + k₁) this
  -- Also the `L` edges `(seq (a + k)).1` (`k < L`) have pairwise distinct underlying `DBEdge`s
  have he_inj : ∀ k₁ k₂, k₁ < L → k₂ < L → (seq (a + k₁)).1.1 = (seq (a + k₂)).1.1 → k₁ = k₂ := by
    intro k₁ k₂ hk₁ hk₂ heq
    have hb_eq : (seq (a + k₁)).1.2 = (seq (a + k₂)).1.2 := by
      have ha1 := (seq (a + k₁)).2
      have ha2 := (seq (a + k₂)).2
      simp only [resActive] at ha1 ha2
      rw [heq] at ha1
      cases h1 : (seq (a + k₁)).1.2 <;> cases h2 : (seq (a + k₂)).1.2 <;>
        simp [h1, h2] at ha1 ha2 ⊢ <;> omega
    have hsrc_eq : vseq (a + k₁) = vseq (a + k₂) := by
      simp only [vseq, resSrc, heq, hb_eq]
    exact hv_inj k₁ k₂ hk₁ hk₂ hsrc_eq
  -- Collect `Cpos` and `Cneg` from `{a + k | k < L}`
  let idxSet := Finset.range L
  let Cpos : Finset (DBEdge α M) :=
    (idxSet.filter fun k => (seq (a + k)).1.2 = true).image fun k => (seq (a + k)).1.1
  let Cneg : Finset (DBEdge α M) :=
    (idxSet.filter fun k => (seq (a + k)).1.2 = false).image fun k => (seq (a + k)).1.1
  have hpos_spec : ∀ e ∈ Cpos, 0 < d e := by
    intro e he
    simp only [Cpos, Finset.mem_image, Finset.mem_filter, Finset.mem_range, idxSet] at he
    obtain ⟨k, ⟨_, htrue⟩, rfl⟩ := he
    simpa [resActive, htrue] using (seq (a + k)).2
  have hneg_spec : ∀ e ∈ Cneg, d e < 0 := by
    intro e he
    simp only [Cneg, Finset.mem_image, Finset.mem_filter, Finset.mem_range, idxSet] at he
    obtain ⟨k, ⟨_, hfalse⟩, rfl⟩ := he
    simpa [resActive, hfalse] using (seq (a + k)).2
  have hdisj : Disjoint Cpos Cneg := Finset.disjoint_left.mpr fun e hp hn => by
    have h1 := hpos_spec e hp
    have h2 := hneg_spec e hn
    omega
  have hnonemp : Cpos.Nonempty ∨ Cneg.Nonempty := by
    cases hb : (seq (a + 0)).1.2 with
    | true =>
      left
      refine ⟨(seq (a + 0)).1.1, ?_⟩
      simp only [Cpos, Finset.mem_image, Finset.mem_filter, Finset.mem_range, idxSet]
      exact ⟨0, ⟨hL_pos, hb⟩, rfl⟩
    | false =>
      right
      refine ⟨(seq (a + 0)).1.1, ?_⟩
      simp only [Cneg, Finset.mem_image, Finset.mem_filter, Finset.mem_range, idxSet]
      exact ⟨0, ⟨hL_pos, hb⟩, rfl⟩
  -- Prove `1_{Cpos} - 1_{Cneg}` is an integer circulation by summing over `k ∈ range L`!
  have hcirc_out : IsIntCirculation (fun e => (if e ∈ Cpos then (1 : ℤ) else 0) -
      (if e ∈ Cneg then (1 : ℤ) else 0)) := by
    intro v
    -- Rewrite the `Cpos` and `Cneg` sums as sums over `k < L`!
    have hsum_pos : ∀ P : DBEdge α M → Prop, ∀ [DecidablePred P],
        ∑ e ∈ Finset.univ.filter P, (if e ∈ Cpos then (1 : ℤ) else 0) =
        ∑ k ∈ idxSet, (if (seq (a + k)).1.2 = true ∧ P (seq (a + k)).1.1 then (1 : ℤ) else 0) := by
      intro P _
      have h1 : ∑ e ∈ Finset.univ.filter P, (if e ∈ Cpos then (1 : ℤ) else 0) =
          ((Cpos.filter P).card : ℤ) := by
        rw [Finset.sum_boole, Finset.filter_filter]
        congr 2
        ext e; simp [and_comm]
      have h2 : ∑ k ∈ idxSet,
          (if (seq (a + k)).1.2 = true ∧ P (seq (a + k)).1.1 then (1 : ℤ) else 0) =
          ((idxSet.filter fun k => (seq (a + k)).1.2 = true ∧ P (seq (a + k)).1.1).card : ℤ) := by
        rw [Finset.sum_boole]
      rw [h1, h2]
      congr 1
      have himg : Cpos.filter P =
          (idxSet.filter fun k => (seq (a + k)).1.2 = true ∧ P (seq (a + k)).1.1).image
            (fun k => (seq (a + k)).1.1) := by
        ext e
        simp only [Cpos, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨k, ⟨hk1, hk2⟩, rfl⟩, hP⟩
          exact ⟨k, ⟨hk1, hk2, hP⟩, rfl⟩
        · rintro ⟨k, ⟨hk1, hk2, hP⟩, rfl⟩
          exact ⟨⟨k, ⟨hk1, hk2⟩, rfl⟩, hP⟩
      rw [himg, Finset.card_image_of_injOn]
      intro k₁ hk₁ k₂ hk₂ heq
      exact he_inj k₁ k₂ (Finset.mem_range.mp (Finset.mem_filter.mp hk₁).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp hk₂).1) heq
    have hsum_neg : ∀ P : DBEdge α M → Prop, ∀ [DecidablePred P],
        ∑ e ∈ Finset.univ.filter P, (if e ∈ Cneg then (1 : ℤ) else 0) =
        ∑ k ∈ idxSet, (if (seq (a + k)).1.2 = false ∧ P (seq (a + k)).1.1 then (1 : ℤ) else 0) := by
      intro P _
      have h1 : ∑ e ∈ Finset.univ.filter P, (if e ∈ Cneg then (1 : ℤ) else 0) =
          ((Cneg.filter P).card : ℤ) := by
        rw [Finset.sum_boole, Finset.filter_filter]
        congr 2
        ext e; simp [and_comm]
      have h2 : ∑ k ∈ idxSet,
          (if (seq (a + k)).1.2 = false ∧ P (seq (a + k)).1.1 then (1 : ℤ) else 0) =
          ((idxSet.filter fun k => (seq (a + k)).1.2 = false ∧ P (seq (a + k)).1.1).card : ℤ) := by
        rw [Finset.sum_boole]
      rw [h1, h2]
      congr 1
      have himg : Cneg.filter P =
          (idxSet.filter fun k => (seq (a + k)).1.2 = false ∧ P (seq (a + k)).1.1).image
            (fun k => (seq (a + k)).1.1) := by
        ext e
        simp only [Cneg, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨k, ⟨hk1, hk2⟩, rfl⟩, hP⟩
          exact ⟨k, ⟨hk1, hk2, hP⟩, rfl⟩
        · rintro ⟨k, ⟨hk1, hk2, hP⟩, rfl⟩
          exact ⟨⟨k, ⟨hk1, hk2⟩, rfl⟩, hP⟩
      rw [himg, Finset.card_image_of_injOn]
      intro k₁ hk₁ k₂ hk₂ heq
      exact he_inj k₁ k₂ (Finset.mem_range.mp (Finset.mem_filter.mp hk₁).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp hk₂).1) heq
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      hsum_pos (fun e => dbSrc e = v), hsum_neg (fun e => dbSrc e = v),
      hsum_pos (fun e => dbTgt e = v), hsum_neg (fun e => dbTgt e = v)]
    -- Rearrange: LHS - RHS = ∑ k ∈ range L, ([resSrc (seq (a+k)) = v] - [resTgt (seq (a+k)) = v])!
    have htele : ∑ k ∈ idxSet,
        ((if resSrc (seq (a + k)).1 = v then (1 : ℤ) else 0) -
         (if resTgt (seq (a + k)).1 = v then (1 : ℤ) else 0)) = 0 := by
      have hrewrite : ∀ k : ℕ, resTgt (seq (a + k)).1 = vseq (a + k + 1) := fun k =>
        (hchain (a + k)).symm
      have hsrc_v : ∀ k : ℕ, resSrc (seq (a + k)).1 = vseq (a + k) := fun _ => rfl
      simp_rw [hsrc_v, hrewrite]
      -- Telescoping sum over `range L`
      have htel : ∀ n : ℕ,
          ∑ k ∈ Finset.range n,
            ((if vseq (a + k) = v then (1 : ℤ) else 0) -
             (if vseq (a + k + 1) = v then (1 : ℤ) else 0)) =
          (if vseq a = v then (1 : ℤ) else 0) -
          (if vseq (a + n) = v then (1 : ℤ) else 0) := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn =>
          rw [Finset.sum_range_succ, ihn]
          have : a + n + 1 = a + (n + 1) := by omega
          rw [this]
          ring
      rw [htel L, ha_eq, sub_self]
    -- Match each summand `k` between `(pos_src - neg_src) - (pos_tgt - neg_tgt)` and residual ends
    have hpoint : ∀ k : ℕ,
        ((if (seq (a + k)).1.2 = true ∧ dbSrc (seq (a + k)).1.1 = v then (1 : ℤ) else 0) -
         (if (seq (a + k)).1.2 = false ∧ dbSrc (seq (a + k)).1.1 = v then (1 : ℤ) else 0)) -
        ((if (seq (a + k)).1.2 = true ∧ dbTgt (seq (a + k)).1.1 = v then (1 : ℤ) else 0) -
         (if (seq (a + k)).1.2 = false ∧ dbTgt (seq (a + k)).1.1 = v then (1 : ℤ) else 0)) =
        (if resSrc (seq (a + k)).1 = v then (1 : ℤ) else 0) -
        (if resTgt (seq (a + k)).1 = v then (1 : ℤ) else 0) := by
      intro k
      cases hb : (seq (a + k)).1.2 <;> simp [resSrc, resTgt, hb]
      ring
    have hdiff :
        (∑ k ∈ idxSet,
          (if (seq (a + k)).1.2 = true ∧ dbSrc (seq (a + k)).1.1 = v then (1 : ℤ) else 0) -
         ∑ k ∈ idxSet,
          (if (seq (a + k)).1.2 = false ∧ dbSrc (seq (a + k)).1.1 = v then (1 : ℤ) else 0)) -
        (∑ k ∈ idxSet,
          (if (seq (a + k)).1.2 = true ∧ dbTgt (seq (a + k)).1.1 = v then (1 : ℤ) else 0) -
         ∑ k ∈ idxSet,
          (if (seq (a + k)).1.2 = false ∧ dbTgt (seq (a + k)).1.1 = v then (1 : ℤ) else 0))
          = 0 := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      rw [Finset.sum_congr rfl fun k _ => hpoint k]
      exact htele
    linarith
  exact ⟨Cpos, Cneg, hdisj, hnonemp, hpos_spec, hneg_spec, hcirc_out⟩

/-- **Cut-based strong connectivity of heavy edges**:
If `p : x → y` is a walk such that every edge has either `p.edgeCount e < L` (small) or
`U ≤ p.edgeCount e` (big), with `Fintype.card (DBEdge α M) * L + 2 ≤ U`, then for every big
edge `e₀`, there is a simple walk `R : dbTgt e₀ → dbSrc e₀` using only big edges. -/
theorem exists_simple_return_of_big_edge {x y : DBVertex α M} (p : DBWalk α M x y)
    {L U : ℕ} (hgap : ∀ e : DBEdge α M, p.edgeCount e < L ∨ U ≤ p.edgeCount e)
    (hU : Fintype.card (DBEdge α M) * L + 2 ≤ U)
    {e₀ : DBEdge α M} (he₀ : U ≤ p.edgeCount e₀) :
    ∃ R : DBWalk α M (dbTgt e₀) (dbSrc e₀),
      R.vertices.Nodup ∧ ∀ e, 0 < R.edgeCount e → U ≤ p.edgeCount e := by
  classical
  -- Let `ReachBig` be the set of vertices reachable from `dbTgt e₀` using only big edges
  let ReachBig : Finset (DBVertex α M) := Finset.univ.filter fun v =>
    ∃ r : DBWalk α M (dbTgt e₀) v, ∀ e, 0 < r.edgeCount e → U ≤ p.edgeCount e
  have hmem_src : dbSrc e₀ ∈ ReachBig := by
    by_contra hnot
    have hmem_tgt : dbTgt e₀ ∈ ReachBig := by
      simp only [ReachBig, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨DBWalk.nil _, fun e he => by simp [DBWalk.edgeCount] at he⟩
    -- No big edge leaves `ReachBig`
    have hno_big_out : ∀ e : DBEdge α M, dbSrc e ∈ ReachBig → dbTgt e ∉ ReachBig →
        p.edgeCount e < L := by
      intro e h1 h2
      rcases hgap e with hlt | hge
      · exact hlt
      · exfalso
        apply h2
        simp only [ReachBig, Finset.mem_filter, Finset.mem_univ, true_and] at h1 ⊢
        obtain ⟨r, hr⟩ := h1
        refine ⟨r.append (DBWalk.cons e rfl rfl (DBWalk.nil _)), fun e' he' => ?_⟩
        rw [DBWalk.edgeCount_append] at he'
        simp only [DBWalk.edgeCount, Nat.add_zero] at he'
        by_cases heq : e = e'
        · exact heq ▸ hge
        · simp only [heq, ↓reduceIte, Nat.add_zero] at he'
          exact hr e' he'
    -- Sum balance over `v ∈ ReachBig`: `flow_in(ReachBig) ≤ flow_out(ReachBig) + 1`!
    have hbal_sum :
        (∑ v ∈ ReachBig, outDeg (fun e => p.edgeCount e) v) +
          (∑ v ∈ ReachBig, if v = y then 1 else 0) =
        (∑ v ∈ ReachBig, inDeg (fun e => p.edgeCount e) v) +
          (∑ v ∈ ReachBig, if v = x then 1 else 0) := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => isBalanced_edgeCount p v
    have hout_eq : ∑ v ∈ ReachBig, outDeg (fun e => p.edgeCount e) v =
        ∑ e ∈ Finset.univ.filter (fun e => dbSrc e ∈ ReachBig), p.edgeCount e := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun e => dbSrc e ∈ ReachBig))
        (t := ReachBig) (g := dbSrc) (fun e he => (Finset.mem_filter.mp he).2)]
      refine Finset.sum_congr rfl fun v hv => ?_
      simp only [outDeg]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun heq => ⟨heq.symm ▸ hv, heq⟩, And.right⟩
    have hin_eq : ∑ v ∈ ReachBig, inDeg (fun e => p.edgeCount e) v =
        ∑ e ∈ Finset.univ.filter (fun e => dbTgt e ∈ ReachBig), p.edgeCount e := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun e => dbTgt e ∈ ReachBig))
        (t := ReachBig) (g := dbTgt) (fun e he => (Finset.mem_filter.mp he).2)]
      refine Finset.sum_congr rfl fun v hv => ?_
      simp only [inDeg]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun heq => ⟨heq.symm ▸ hv, heq⟩, And.right⟩
    -- Split `src ∈ ReachBig` and `tgt ∈ ReachBig` by whether the other endpoint is in `ReachBig`
    have hout_split : ∑ e ∈ Finset.univ.filter (fun e => dbSrc e ∈ ReachBig), p.edgeCount e =
        (∑ e ∈ Finset.univ.filter (fun e => dbSrc e ∈ ReachBig ∧ dbTgt e ∈ ReachBig),
          p.edgeCount e) +
        (∑ e ∈ Finset.univ.filter (fun e => dbSrc e ∈ ReachBig ∧ dbTgt e ∉ ReachBig),
          p.edgeCount e) := by
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun e => dbTgt e ∈ ReachBig)]
      simp only [Finset.filter_filter]
    have hin_split : ∑ e ∈ Finset.univ.filter (fun e => dbTgt e ∈ ReachBig), p.edgeCount e =
        (∑ e ∈ Finset.univ.filter (fun e => dbSrc e ∈ ReachBig ∧ dbTgt e ∈ ReachBig),
          p.edgeCount e) +
        (∑ e ∈ Finset.univ.filter (fun e => dbSrc e ∉ ReachBig ∧ dbTgt e ∈ ReachBig),
          p.edgeCount e) := by
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun e => dbSrc e ∈ ReachBig)]
      simp only [Finset.filter_filter]
      congr 1 <;> exact Finset.sum_congr (by ext e; simp [and_comm]) fun _ _ => rfl
    have hflow_out_le :
        ∑ e ∈ Finset.univ.filter (fun e => dbSrc e ∈ ReachBig ∧ dbTgt e ∉ ReachBig),
          p.edgeCount e ≤ Fintype.card (DBEdge α M) * L := by
      calc
        ∑ e ∈ Finset.univ.filter (fun e => dbSrc e ∈ ReachBig ∧ dbTgt e ∉ ReachBig),
            p.edgeCount e
            ≤ ∑ _e ∈ Finset.univ.filter (fun e => dbSrc e ∈ ReachBig ∧ dbTgt e ∉ ReachBig), L := by
              refine Finset.sum_le_sum fun e he => ?_
              have hf := (Finset.mem_filter.mp he).2
              exact Nat.le_of_lt (hno_big_out e hf.1 hf.2)
        _ = (Finset.univ.filter (fun e => dbSrc e ∈ ReachBig ∧ dbTgt e ∉ ReachBig)).card * L := by
              simp
        _ ≤ Fintype.card (DBEdge α M) * L :=
              Nat.mul_le_mul_right L (Finset.card_filter_le _ _)
    have hflow_in_ge :
        U ≤ ∑ e ∈ Finset.univ.filter (fun e => dbSrc e ∉ ReachBig ∧ dbTgt e ∈ ReachBig),
          p.edgeCount e := by
      have he₀_in : e₀ ∈ Finset.univ.filter (fun e => dbSrc e ∉ ReachBig ∧ dbTgt e ∈ ReachBig) := by
        simp [hnot, hmem_tgt]
      exact le_trans he₀ (Finset.single_le_sum (f := fun e => p.edgeCount e)
        (fun _ _ => Nat.zero_le _) he₀_in)
    have hy_le : (∑ v ∈ ReachBig, if v = y then 1 else 0) ≤ 1 := by
      rw [Finset.sum_ite_eq']
      split_ifs <;> omega
    have hx_le : (∑ v ∈ ReachBig, if v = x then 1 else 0) ≤ 1 := by
      rw [Finset.sum_ite_eq']
      split_ifs <;> omega
    rw [hout_eq, hin_eq, hout_split, hin_split] at hbal_sum
    omega
  simp only [ReachBig, Finset.mem_filter, Finset.mem_univ, true_and] at hmem_src
  obtain ⟨r, hr⟩ := hmem_src
  obtain ⟨R, hR_nd, hR_le⟩ := r.exists_simple_subwalk
  exact ⟨R, hR_nd, fun e he => hr e (lt_of_lt_of_le he (hR_le e))⟩

end EulerAndCirculations

end Papers.arxiv_2011_06262
