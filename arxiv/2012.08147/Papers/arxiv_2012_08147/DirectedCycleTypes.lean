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

public import PaperLib.Combinatorics.Digraph.MultipartiteTournament
public import PaperLib.Combinatorics.Digraph.SinkSequence

/-!
# Three-Cycles, Four-Holes, and Walk Classification in Multipartite Tournaments

This module develops the cycle-structure and walk-type classification infrastructure for Section 3
of `arXiv:2012.08147v1` (Ji-Hwan Jung, Suh-Ryung Kim, and Hyesun Yoon, *On competition indices and
periods of multipartite tournaments*):

1. **Goddard–Kubicki–Oellermann–Tian three-cycle theorem**:
   a multipartite tournament contains a directed `3`-cycle if and only if it contains a directed
   cycle visiting at least three distinct partite sets
   (`exists_three_cycle_mem_vertices_of_isCycle_three_parts`,
   `exists_indexedCycle_three_iff_exists_isCycle_three_parts`,
   `exists_isCycle_three_iff_exists_isCycle_three_parts`).
2. **Directed holes and walk types**:
   `IsDirectedHole`, `IsFourHole`, `isFourHole_iff_of_isMultipartiteTournament`,
   `exists_isDirectedHole_length_four_iff_isFourHole`, `IsWalkTypeOne`, and `IsWalkTypeTwo`.
3. **Walk classification**:
   every directed walk of length at least `|V|` in a finite multipartite tournament is of Type 1
   or Type 2 (`isWalkTypeOne_or_isWalkTypeTwo_of_length_ge_ncard`,
   `isWalkTypeOne_or_isWalkTypeTwo_of_length_ge_card`).

## Main declarations

- `Papers.arxiv_2012_08147.exists_three_cycle_mem_vertices_of_isCycle_three_parts`
- `Papers.arxiv_2012_08147.exists_indexedCycle_three_iff_exists_isCycle_three_parts`
- `Papers.arxiv_2012_08147.exists_isCycle_three_iff_exists_isCycle_three_parts`
- `Papers.arxiv_2012_08147.IsDirectedHole`, `Papers.arxiv_2012_08147.IsFourHole`
- `Papers.arxiv_2012_08147.isFourHole_iff_of_isMultipartiteTournament`
- `Papers.arxiv_2012_08147.exists_isDirectedHole_length_four_iff_isFourHole`
- `Papers.arxiv_2012_08147.IsWalkTypeOne`, `Papers.arxiv_2012_08147.IsWalkTypeTwo`
- `Papers.arxiv_2012_08147.isWalkTypeOne_or_isWalkTypeTwo_of_length_ge_ncard`
- `Papers.arxiv_2012_08147.isWalkTypeOne_or_isWalkTypeTwo_of_length_ge_card`
- Walk helpers: `Papers.arxiv_2012_08147.arrowWalk_length_comp`,
  `Papers.arxiv_2012_08147.exists_mem_comp_split`,
  `Papers.arxiv_2012_08147.mem_comp_left`, `Papers.arxiv_2012_08147.mem_comp_right`,
  `Papers.arxiv_2012_08147.mem_cons_left`

## Source correspondence

- `main.tex` (`arXiv:2012.08147v1`), Section 3:
  -  (lines 460–463):
    `exists_indexedCycle_three_iff_exists_isCycle_three_parts`,
    `exists_isCycle_three_iff_exists_isCycle_three_parts`.
  - Lines 465–470: `IsDirectedHole`, `IsFourHole`,
    `isFourHole_iff_of_isMultipartiteTournament`,
    `exists_isDirectedHole_length_four_iff_isFourHole`, `IsWalkTypeOne`, `IsWalkTypeTwo`.
  -  (lines 471–492):
    `isWalkTypeOne_or_isWalkTypeTwo_of_length_ge_ncard`,
    `isWalkTypeOne_or_isWalkTypeTwo_of_length_ge_card`.

## Source discrepancy

None.
-/

@[expose] public section

open Function Relation

namespace Papers.arxiv_2012_08147

/-! ### Cycle Indexing, Walk Helpers, and Goddard–Kubicki–Oellermann–Tian Theorem -/

section CycleAndWalkHelpers

variable {V : Type*}

private lemma three_le_of_indexedCycle_of_isOriented {D : Digraph V} (hor : D.IsOriented) {t : ℕ}
    (ht : 0 < t) (C : D.IndexedCycle t) : 3 ≤ t := by
  have h2 : 2 ≤ t := hor.isLoopless.two_le_of_indexedCycle ht C
  by_contra hlt
  have ht2 : t = 2 := by omega
  subst ht2
  exact hor.not_adj_symm (C.adj_step 0) (C.adj_step 1)

private lemma three_le_length_of_isCycle_of_isOriented {D : Digraph V} (hor : D.IsOriented) {v : V}
    {c : TauCeti.ArrowWalk D.AdjHom v v} (hc : c.IsCycle) : 3 ≤ c.length := by
  have hpos : 1 ≤ c.length := ((TauCeti.ArrowWalk.isCycle_def c).mp hc).1
  obtain ⟨C⟩ := (Digraph.exists_isCycle_length_eq_iff_nonempty_indexedCycle hpos).mp
    ⟨v, c, hc, rfl⟩
  exact three_le_of_indexedCycle_of_isOriented hor hpos C

private lemma indexedCycle_adj_succ {D : Digraph V} {t : ℕ} (C : D.IndexedCycle t)
    {a b : ℕ} (ha : a < t) (hb : b < t) (hab : (a + 1) % t = b) :
    D.Adj (C.vertex ⟨a, ha⟩) (C.vertex ⟨b, hb⟩) := by
  have hstep := C.adj_step ⟨a, ha⟩
  rwa [show (⟨(a + 1) % t, Nat.mod_lt _ (by omega)⟩ : Fin t) = ⟨b, hb⟩ from Fin.ext hab] at hstep

private def indexedCycleOfIsCycle {D : Digraph V} {v : V}
    {c : TauCeti.ArrowWalk D.AdjHom v v} (hc : c.IsCycle) :
    D.IndexedCycle c.length :=
  let hclen : c.vertices.length = c.length + 1 :=
    @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ v v c
  have htlen : c.vertices.tail.length = c.length := by rw [List.length_tail, hclen]; omega
  let hnodup := ((TauCeti.ArrowWalk.isCycle_def c).mp hc).2
  let hchain := List.isChain_iff_getElem.mp (Digraph.isChain_vertices c)
  { vertex := fun i ↦ c.vertices.tail[i.val]'(by omega)
    injective := fun i j hij ↦ Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hij)
    adj_step := fun i ↦ by
      have hi : i.val < c.length := i.isLt
      simp only [List.getElem_tail]
      by_cases hlast : i.val + 1 < c.length
      · simpa only [Nat.mod_eq_of_lt hlast] using hchain (i.val + 1) (by omega)
      · have hieq : i.val + 1 = c.length := by omega
        have hmod : (i.val + 1) % c.length = 0 := by rw [hieq, Nat.mod_self]
        have hne : c.vertices ≠ [] := @Quiver.Path.vertices_ne_nil V ⟨D.AdjHom⟩ v v c
        have h0 : c.vertices[0]'(by omega) = v :=
          @Quiver.Path.getElem_vertices_zero V ⟨D.AdjHom⟩ v v c
        have hlastv : c.vertices[c.length]'(by omega) = v := by
          have hgl := @Quiver.Path.vertices_getLast V ⟨D.AdjHom⟩ v v c hne
          rw [List.getLast_eq_getElem] at hgl; simpa [hclen] using hgl
        have h01 : D.Adj v (c.vertices[1]'(by omega)) := by
          have := hchain 0 (by omega); rwa [h0] at this
        have hidx1 : c.vertices[i.val + 1]'(by omega) = v := by simpa only [hieq] using hlastv
        have hidx2 : c.vertices[(i.val + 1) % c.length + 1]'(by omega) =
            c.vertices[1]'(by omega) := by simp only [hmod, Nat.zero_add]
        rw [hidx1, hidx2]; exact h01 }

private lemma indexedCycleOfIsCycle_mem {D : Digraph V} {v : V}
    {c : TauCeti.ArrowWalk D.AdjHom v v} (hc : c.IsCycle) (i : Fin c.length) :
    (indexedCycleOfIsCycle hc).vertex i ∈ c.vertices :=
  List.mem_of_mem_tail (List.getElem_mem _)

/-- Directed `3`-cycle walk `x₀ → x₁ → x₂ → x₀`. -/
def cycle3Walk {D : Digraph V} {x₀ x₁ x₂ : V}
    (h01 : D.Adj x₀ x₁) (h12 : D.Adj x₁ x₂) (h20 : D.Adj x₂ x₀) :
    TauCeti.ArrowWalk D.AdjHom x₀ x₀ :=
  (((TauCeti.ArrowWalk.nil x₀).cons ⟨h01⟩).cons ⟨h12⟩).cons ⟨h20⟩

/-- Length of `cycle3Walk` is `3`. -/
lemma cycle3Walk_length {D : Digraph V} {x₀ x₁ x₂ : V}
    (h01 : D.Adj x₀ x₁) (h12 : D.Adj x₁ x₂) (h20 : D.Adj x₂ x₀) :
    (cycle3Walk h01 h12 h20).length = 3 := rfl

/-- Vertices `x₀, x₁, x₂` lie on `cycle3Walk`. -/
lemma cycle3Walk_mem {D : Digraph V} {x₀ x₁ x₂ : V}
    (h01 : D.Adj x₀ x₁) (h12 : D.Adj x₁ x₂) (h20 : D.Adj x₂ x₀) :
    x₀ ∈ (cycle3Walk h01 h12 h20).vertices ∧
    x₁ ∈ (cycle3Walk h01 h12 h20).vertices ∧
    x₂ ∈ (cycle3Walk h01 h12 h20).vertices := by
  have hv : (cycle3Walk h01 h12 h20).vertices = [x₀, x₁, x₂, x₀] := by
    simp [cycle3Walk, List.concat_eq_append]
  rw [hv]
  exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self,
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

/-- Directed `4`-cycle walk `x₀ → x₁ → x₂ → x₃ → x₀`. -/
def cycle4Walk {D : Digraph V} {x₀ x₁ x₂ x₃ : V}
    (h01 : D.Adj x₀ x₁) (h12 : D.Adj x₁ x₂) (h23 : D.Adj x₂ x₃) (h30 : D.Adj x₃ x₀) :
    TauCeti.ArrowWalk D.AdjHom x₀ x₀ :=
  ((((TauCeti.ArrowWalk.nil x₀).cons ⟨h01⟩).cons ⟨h12⟩).cons ⟨h23⟩).cons ⟨h30⟩

/-- Length of `cycle4Walk` is `4`. -/
lemma cycle4Walk_length {D : Digraph V} {x₀ x₁ x₂ x₃ : V}
    (h01 : D.Adj x₀ x₁) (h12 : D.Adj x₁ x₂) (h23 : D.Adj x₂ x₃) (h30 : D.Adj x₃ x₀) :
    (cycle4Walk h01 h12 h23 h30).length = 4 := rfl

/-- Vertices `x₀, x₁, x₂, x₃` lie on `cycle4Walk`. -/
lemma cycle4Walk_mem {D : Digraph V} {x₀ x₁ x₂ x₃ : V}
    (h01 : D.Adj x₀ x₁) (h12 : D.Adj x₁ x₂) (h23 : D.Adj x₂ x₃) (h30 : D.Adj x₃ x₀) :
    x₀ ∈ (cycle4Walk h01 h12 h23 h30).vertices ∧
    x₁ ∈ (cycle4Walk h01 h12 h23 h30).vertices ∧
    x₂ ∈ (cycle4Walk h01 h12 h23 h30).vertices ∧
    x₃ ∈ (cycle4Walk h01 h12 h23 h30).vertices := by
  have hv : (cycle4Walk h01 h12 h23 h30).vertices = [x₀, x₁, x₂, x₃, x₀] := by
    simp [cycle4Walk, List.concat_eq_append]
  rw [hv]
  exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self,
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩

/-- `m`-fold concatenation of a closed walk `c`. -/
def iterClosedWalk {D : Digraph V} {x : V} (c : TauCeti.ArrowWalk D.AdjHom x x) :
    ℕ → TauCeti.ArrowWalk D.AdjHom x x
  | 0 => TauCeti.ArrowWalk.nil x
  | m + 1 => (iterClosedWalk c m).comp c

/-- Length of a concatenated `ArrowWalk`. -/
lemma arrowWalk_length_comp {D : Digraph V} {a b c : V}
    (p : TauCeti.ArrowWalk D.AdjHom a b) (q : TauCeti.ArrowWalk D.AdjHom b c) :
    (TauCeti.ArrowWalk.comp p q).length = p.length + q.length :=
  @Quiver.Path.length_comp V ⟨D.AdjHom⟩ a b p c q

/-- Length of `iterClosedWalk c m` is `c.length * m`. -/
lemma length_iterClosedWalk {D : Digraph V} {x : V} (c : TauCeti.ArrowWalk D.AdjHom x x)
    (m : ℕ) : (iterClosedWalk c m).length = c.length * m := by
  induction m with
  | zero => simp [iterClosedWalk]
  | succ m ih =>
    change (TauCeti.ArrowWalk.comp (iterClosedWalk c m) c).length = c.length * (m + 1)
    rw [arrowWalk_length_comp, ih]; ring

/-- Splitting vertex membership across `TauCeti.ArrowWalk.comp`. -/
lemma exists_mem_comp_split {D : Digraph V} {u x v w : V}
    (p₁ : TauCeti.ArrowWalk D.AdjHom u x) (p₂ : TauCeti.ArrowWalk D.AdjHom x v)
    (hw : w ∈ (TauCeti.ArrowWalk.comp p₁ p₂).vertices) :
    w ∈ p₁.vertices ∨ w ∈ p₂.vertices := by
  rw [TauCeti.ArrowWalk.vertices_comp, List.mem_append] at hw
  exact hw.imp List.mem_of_mem_dropLast id

/-- Lifting vertex membership from the left factor of `TauCeti.ArrowWalk.comp`. -/
lemma mem_comp_left {D : Digraph V} {u x v w : V}
    (p₁ : TauCeti.ArrowWalk D.AdjHom u x) (p₂ : TauCeti.ArrowWalk D.AdjHom x v)
    (hw : w ∈ p₁.vertices) :
    w ∈ (TauCeti.ArrowWalk.comp p₁ p₂).vertices := by
  have hend : p₁.vertices.dropLast ++ [x] = p₁.vertices :=
    @Quiver.Path.dropLast_append_end_eq V ⟨D.AdjHom⟩ u x p₁
  rw [TauCeti.ArrowWalk.vertices_comp, List.mem_append]
  rw [← hend, List.mem_append, List.mem_singleton] at hw
  rcases hw with hl | rfl
  · exact .inl hl
  · exact .inr (@Quiver.Path.start_mem_vertices V ⟨D.AdjHom⟩ w v p₂)

/-- Lifting vertex membership from the right factor of `TauCeti.ArrowWalk.comp`. -/
lemma mem_comp_right {D : Digraph V} {u x v w : V}
    (p₁ : TauCeti.ArrowWalk D.AdjHom u x) (p₂ : TauCeti.ArrowWalk D.AdjHom x v)
    (hw : w ∈ p₂.vertices) :
    w ∈ (TauCeti.ArrowWalk.comp p₁ p₂).vertices := by
  rw [TauCeti.ArrowWalk.vertices_comp, List.mem_append]; exact .inr hw

/-- Lifting vertex membership across `TauCeti.ArrowWalk.cons`. -/
lemma mem_cons_left {D : Digraph V} {a b c x : V}
    (p : TauCeti.ArrowWalk D.AdjHom a b) (e : D.AdjHom b c) (hx : x ∈ p.vertices) :
    x ∈ (TauCeti.ArrowWalk.cons p e).vertices := by
  rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append]; exact List.mem_append_left _ hx

/-- Splitting a walk at an ordered pair of visited vertices `a` and `b`. -/
lemma exists_ordered_pair_on_walk {D : Digraph V} {u v a b : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) (ha : a ∈ p.vertices) (hb : b ∈ p.vertices) :
    (∃ (p₁ : TauCeti.ArrowWalk D.AdjHom u a) (p₂ : TauCeti.ArrowWalk D.AdjHom a b)
       (p₃ : TauCeti.ArrowWalk D.AdjHom b v),
      p = TauCeti.ArrowWalk.comp (TauCeti.ArrowWalk.comp p₁ p₂) p₃) ∨
    (∃ (p₁ : TauCeti.ArrowWalk D.AdjHom u b) (p₂ : TauCeti.ArrowWalk D.AdjHom b a)
       (p₃ : TauCeti.ArrowWalk D.AdjHom a v),
      p = TauCeti.ArrowWalk.comp (TauCeti.ArrowWalk.comp p₁ p₂) p₃) := by
  obtain ⟨q₁, q₂, hq⟩ := @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨D.AdjHom⟩ u v p a ha
  let q₁' : TauCeti.ArrowWalk D.AdjHom u a := q₁
  let q₂' : TauCeti.ArrowWalk D.AdjHom a v := q₂
  have hcomp : p = TauCeti.ArrowWalk.comp q₁' q₂' := hq
  rcases exists_mem_comp_split q₁' q₂' (hcomp ▸ hb) with hb1 | hb2
  · obtain ⟨r₁, r₂, hr⟩ := @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨D.AdjHom⟩ u a q₁' b hb1
    exact .inr ⟨r₁, r₂, q₂', hcomp.trans (congrArg (fun x ↦ TauCeti.ArrowWalk.comp x q₂') hr)⟩
  · obtain ⟨r₁, r₂, hr⟩ := @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨D.AdjHom⟩ a v q₂' b hb2
    refine .inl ⟨q₁', r₁, r₂, ?_⟩
    rw [hcomp, show q₂' = TauCeti.ArrowWalk.comp r₁ r₂ from hr]
    exact (@Quiver.Path.comp_assoc V ⟨D.AdjHom⟩ u a b v q₁' r₁ r₂).symm

private lemma indexedCycle_three_of_adj {D : Digraph V} (hor : D.IsOriented) {a b c : V}
    (hab : D.Adj a b) (hbc : D.Adj b c) (hca : D.Adj c a) :
    Nonempty (D.IndexedCycle 3) := by
  have hne_ab : a ≠ b := hor.isLoopless.ne_of_adj hab
  have hne_bc : b ≠ c := hor.isLoopless.ne_of_adj hbc
  have hne_ca : c ≠ a := hor.isLoopless.ne_of_adj hca
  refine ⟨⟨![a, b, c], ?_, ?_⟩⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [hne_ab.symm, hne_bc.symm, hne_ca.symm]
  · intro i; fin_cases i <;> simpa using ‹_›

private lemma mod_sub_add_mod {t : ℕ} (ht : 0 < t) {u : ℕ} (hu : u < t) (s : ℕ) :
    ((u + s) % t + (t - s % t)) % t = u := by
  have hs : s % t < t := Nat.mod_lt s ht
  calc ((u + s) % t + (t - s % t)) % t
      = (u % t + s % t + (t - s % t)) % t := by rw [Nat.add_mod u s t, Nat.mod_add_mod]
    _ = (u + t) % t := by rw [Nat.mod_eq_of_lt hu, show u + s % t + (t - s % t) = u + t by omega]
    _ = u := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hu]

private lemma mod_add_sub_mod {t : ℕ} (ht : 0 < t) {u : ℕ} (hu : u < t) (s : ℕ) :
    ((u + (t - s % t)) % t + s) % t = u := by
  have hs : s % t < t := Nat.mod_lt s ht
  calc ((u + (t - s % t)) % t + s) % t
      = ((u + (t - s % t)) % t + s % t) % t := by rw [← Nat.add_mod_mod]
    _ = (u + (t - s % t) + s % t) % t := Nat.mod_add_mod _ _ _
    _ = (u + t) % t := by rw [show u + (t - s % t) + s % t = u + t by omega]
    _ = u := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hu]

private def rotateIndexedCycle {D : Digraph V} {t : ℕ} (ht : 0 < t) (C : D.IndexedCycle t)
    (s : ℕ) : D.IndexedCycle t where
  vertex i := C.vertex ⟨(i.val + s) % t, Nat.mod_lt _ ht⟩
  injective i j hij := by
    have hval := Fin.mk.inj (C.injective hij)
    have hsub := congrArg (fun x ↦ (x + (t - s % t)) % t) hval
    rw [mod_sub_add_mod ht i.isLt s, mod_sub_add_mod ht j.isLt s] at hsub
    exact Fin.ext hsub
  adj_step i := indexedCycle_adj_succ C (Nat.mod_lt _ ht) (Nat.mod_lt _ ht)
    (by rw [Nat.mod_add_mod, Nat.mod_add_mod, show i.val + s + 1 = i.val + 1 + s by omega])

private def shortcutCycle {D : Digraph V} {t : ℕ} (C : D.IndexedCycle t)
    {a r : ℕ} (har : a < r) (hr : r + 1 < t)
    (hadj_ar : D.Adj (C.vertex ⟨a, by omega⟩) (C.vertex ⟨r, by omega⟩))
    (hadj_last : D.Adj (C.vertex ⟨t - 1, by omega⟩) (C.vertex ⟨a, by omega⟩)) :
    D.IndexedCycle (t - r + 1) :=
  let m := t - r + 1
  let f : Fin m → Fin t := fun i ↦ if i.val = 0 then ⟨a, by omega⟩ else ⟨r + i.val - 1, by omega⟩
  have hf0 : ∀ i : Fin m, i.val = 0 → f i = ⟨a, by omega⟩ := fun i hi ↦ ite_eq_left hi
  have hfp : ∀ i : Fin m, i.val ≠ 0 → f i = ⟨r + i.val - 1, by omega⟩ :=
    fun i hi ↦ ite_eq_right hi
  have hfinj : Injective f := fun i j hij ↦ by
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · exact Fin.ext (hi.trans hj.symm)
    · rw [hf0 i hi, hfp j hj] at hij; have := Fin.mk.inj hij; omega
    · rw [hfp i hi, hf0 j hj] at hij; have := Fin.mk.inj hij; omega
    · rw [hfp i hi, hfp j hj] at hij; have := Fin.mk.inj hij; ext; omega
  { vertex := fun i ↦ C.vertex (f i)
    injective := C.injective.comp hfinj
    adj_step := fun i ↦ by
      let nxt : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
      change D.Adj (C.vertex (f i)) (C.vertex (f nxt))
      by_cases hi0 : i.val = 0
      · have hnxt : nxt.val = 1 := by
          dsimp [nxt]; rw [hi0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        have hfn : f nxt = ⟨r, by omega⟩ := by rw [hfp nxt (by omega)]; ext; dsimp; omega
        rw [hf0 i hi0, hfn]; exact hadj_ar
      · by_cases hil : i.val + 1 = m
        · have hnxt : nxt.val = 0 := by dsimp [nxt]; rw [hil, Nat.mod_self]
          have hfi : f i = ⟨t - 1, by omega⟩ := by rw [hfp i hi0]; ext; dsimp; omega
          rw [hfi, hf0 nxt hnxt]; exact hadj_last
        · have hnxt : nxt.val = i.val + 1 := by
            dsimp [nxt]; exact Nat.mod_eq_of_lt (by have := i.isLt; omega)
          have hfn : f nxt = ⟨r + i.val, by omega⟩ := by rw [hfp nxt (by omega)]; ext; dsimp; omega
          rw [hfp i hi0, hfn]
          exact indexedCycle_adj_succ C (by omega) (by omega)
            (by rw [show r + i.val - 1 + 1 = r + i.val by omega, Nat.mod_eq_of_lt (by omega)]) }

private lemma shortcutCycle_vertex_pos {D : Digraph V} {t : ℕ} (C : D.IndexedCycle t)
    {a r : ℕ} (har : a < r) (hr : r + 1 < t)
    (hadj_ar : D.Adj (C.vertex ⟨a, by omega⟩) (C.vertex ⟨r, by omega⟩))
    (hadj_last : D.Adj (C.vertex ⟨t - 1, by omega⟩) (C.vertex ⟨a, by omega⟩))
    {k : ℕ} (hk0 : k ≠ 0) (hkm : k < t - r + 1) :
    (shortcutCycle C har hr hadj_ar hadj_last).vertex ⟨k, hkm⟩ =
      C.vertex ⟨r + k - 1, by omega⟩ := by
  change C.vertex (if k = 0 then _ else _) = _; rw [ite_eq_right hk0]

private lemma exists_outside_two_parts_of_three_parts {ι : Type*} {part : V → ι} {D : Digraph V}
    {t : ℕ} (C : D.IndexedCycle t) (x y : Fin t)
    (hparts : ∃ a b c : Fin t, part (C.vertex a) ≠ part (C.vertex b) ∧
      part (C.vertex b) ≠ part (C.vertex c) ∧ part (C.vertex a) ≠ part (C.vertex c)) :
    ∃ k : ℕ, ∃ hkt : k < t,
      part (C.vertex ⟨k, hkt⟩) ≠ part (C.vertex x) ∧
      part (C.vertex ⟨k, hkt⟩) ≠ part (C.vertex y) := by
  obtain ⟨a, b, c, hab, hbc, hac⟩ := hparts
  by_contra hall
  push Not at hall
  have hin : ∀ z : Fin t, part (C.vertex z) = part (C.vertex x) ∨
      part (C.vertex z) = part (C.vertex y) := fun z ↦
    or_iff_not_imp_left.mpr fun hzx ↦ hall z.val z.isLt hzx
  rcases hin a with ha0 | ha1 <;> rcases hin b with hb0 | hb1 <;> rcases hin c with hc0 | hc1
  · exact hab (ha0.trans hb0.symm)
  · exact hab (ha0.trans hb0.symm)
  · exact hac (ha0.trans hc0.symm)
  · exact hbc (hb1.trans hc1.symm)
  · exact hbc (hb0.trans hc0.symm)
  · exact hac (ha1.trans hc1.symm)
  · exact hab (ha1.trans hb1.symm)
  · exact hab (ha1.trans hb1.symm)

private lemma exists_indexedCycle_three_of_same_skip2 {ι : Type*} {part : V → ι} {D : Digraph V}
    (hmp : D.IsMultipartiteTournament part) {t : ℕ} (ht4 : 4 ≤ t) (C' : D.IndexedCycle t)
    (hno3 : ¬ Nonempty (D.IndexedCycle 3))
    (ih : ∀ m < t, 3 ≤ m → ∀ D' : D.IndexedCycle m,
      (∃ a b c : Fin m, part (D'.vertex a) ≠ part (D'.vertex b) ∧
        part (D'.vertex b) ≠ part (D'.vertex c) ∧ part (D'.vertex a) ≠ part (D'.vertex c)) →
      Nonempty (D.IndexedCycle 3))
    (hC'02 : part (C'.vertex ⟨0, by omega⟩) = part (C'.vertex ⟨2, by omega⟩))
    (hparts : ∃ a b c : Fin t, part (C'.vertex a) ≠ part (C'.vertex b) ∧
      part (C'.vertex b) ≠ part (C'.vertex c) ∧ part (C'.vertex a) ≠ part (C'.vertex c)) :
    False := by
  classical
  have ht0 : 0 < t := by omega
  have hC'01 : part (C'.vertex ⟨0, ht0⟩) ≠ part (C'.vertex ⟨1, by omega⟩) :=
    hmp.ne_part_of_adj (indexedCycle_adj_succ C' ht0 (by omega) (Nat.mod_eq_of_lt (by omega)))
  have hex_out := exists_outside_two_parts_of_three_parts C' ⟨0, ht0⟩ ⟨1, by omega⟩ hparts
  set r := Nat.find hex_out with hr_def
  obtain ⟨hrt, hr0, hr1⟩ := show ∃ hrt : r < t,
      part (C'.vertex ⟨r, hrt⟩) ≠ part (C'.vertex ⟨0, ht0⟩) ∧
      part (C'.vertex ⟨r, hrt⟩) ≠ part (C'.vertex ⟨1, by omega⟩) from hr_def ▸ Nat.find_spec hex_out
  have hr_ge3 : 3 ≤ r := by
    by_contra hlt3
    interval_cases r
    · exact hr0 rfl
    · exact hr1 rfl
    · exact hr0 hC'02.symm
  have hprev_in : ∀ j (hj : j < r),
      part (C'.vertex ⟨j, by omega⟩) = part (C'.vertex ⟨0, ht0⟩) ∨
      part (C'.vertex ⟨j, by omega⟩) = part (C'.vertex ⟨1, by omega⟩) := by
    intro j hj
    have hmin := Nat.find_min hex_out hj
    push Not at hmin
    by_cases hj0 : part (C'.vertex ⟨j, by omega⟩) = part (C'.vertex ⟨0, ht0⟩)
    · exact .inl hj0
    · exact .inr (hmin (by omega) hj0)
  have hall_to_r : ∀ d < r, D.Adj (C'.vertex ⟨r - 1 - d, by omega⟩) (C'.vertex ⟨r, hrt⟩) := by
    intro d hd
    induction d with
    | zero =>
      exact indexedCycle_adj_succ C' (by omega) hrt
        (by rw [Nat.sub_zero, show r - 1 + 1 = r by omega, Nat.mod_eq_of_lt hrt])
    | succ d ihd =>
      have hij := ihd (by omega)
      let idx : Fin t := ⟨r - 1 - (d + 1), by omega⟩
      have hidx_ne : part (C'.vertex idx) ≠ part (C'.vertex ⟨r, hrt⟩) := by
        rcases hprev_in idx.val (by dsimp [idx]; omega) with h0 | h1
        · exact fun heq ↦ hr0 (heq.symm.trans h0)
        · exact fun heq ↦ hr1 (heq.symm.trans h1)
      rcases hmp.adj_or_adj_of_ne_part hidx_ne with hadj | hrev
      · exact hadj
      · have hstep : D.Adj (C'.vertex idx) (C'.vertex ⟨r - 1 - d, by omega⟩) :=
          indexedCycle_adj_succ C' idx.isLt (by omega) (by
            dsimp [idx]
            rw [show r - 1 - (d + 1) + 1 = r - 1 - d by omega, Nat.mod_eq_of_lt (by omega)])
        exact (hno3 (indexedCycle_three_of_adj hmp.isOriented hstep hij hrev)).elim
  have h0r : D.Adj (C'.vertex ⟨0, ht0⟩) (C'.vertex ⟨r, hrt⟩) := by
    have h := hall_to_r (r - 1) (by omega)
    rwa [show (⟨r - 1 - (r - 1), by omega⟩ : Fin t) = ⟨0, ht0⟩ from Fin.ext (by dsimp; omega)]
      at h
  have h1r : D.Adj (C'.vertex ⟨1, by omega⟩) (C'.vertex ⟨r, hrt⟩) := by
    have h := hall_to_r (r - 2) (by omega)
    rwa [show (⟨r - 1 - (r - 2), by omega⟩ : Fin t) = ⟨1, by omega⟩ from Fin.ext (by dsimp; omega)]
      at h
  have hlast0 : D.Adj (C'.vertex ⟨t - 1, by omega⟩) (C'.vertex ⟨0, ht0⟩) :=
    indexedCycle_adj_succ C' (by omega) ht0 (by rw [show t - 1 + 1 = t by omega, Nat.mod_self])
  have hr_lt_last : r + 1 < t := by
    by_contra hge
    rw [show (⟨t - 1, by omega⟩ : Fin t) = ⟨r, hrt⟩ from Fin.ext (by dsimp; omega)] at hlast0
    exact hmp.isOriented.not_adj_symm h0r hlast0
  let m := t - r + 1
  have hm3 : 3 ≤ m := by omega
  have hmt : m < t := by omega
  let D0 : D.IndexedCycle m := shortcutCycle C' (by omega) hr_lt_last h0r hlast0
  have hD0_0 : D0.vertex ⟨0, by omega⟩ = C'.vertex ⟨0, ht0⟩ := rfl
  have hD0_1 : D0.vertex ⟨1, by omega⟩ = C'.vertex ⟨r, hrt⟩ :=
    shortcutCycle_vertex_pos C' (by omega) hr_lt_last h0r hlast0 one_ne_zero (by omega)
  have hD0_2 : D0.vertex ⟨2, by omega⟩ = C'.vertex ⟨r + 1, by omega⟩ :=
    shortcutCycle_vertex_pos C' (by omega) hr_lt_last h0r hlast0 (by decide) (by omega)
  have hD0_last : D0.vertex ⟨m - 1, by omega⟩ = C'.vertex ⟨t - 1, by omega⟩ := by
    rw [shortcutCycle_vertex_pos C' (by omega) hr_lt_last h0r hlast0 (by omega) (by omega)]
    congr 1; exact Fin.ext (by dsimp; omega)
  by_cases hD0_3 : ∃ x y z : Fin m, part (D0.vertex x) ≠ part (D0.vertex y) ∧
      part (D0.vertex y) ≠ part (D0.vertex z) ∧ part (D0.vertex x) ≠ part (D0.vertex z)
  · exact hno3 (ih m hmt hm3 D0 hD0_3)
  · push Not at hD0_3
    have hlast_part : part (C'.vertex ⟨t - 1, by omega⟩) = part (C'.vertex ⟨r, hrt⟩) := by
      have heq := hD0_3 ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨m - 1, by omega⟩
        (by rw [hD0_1, hD0_0]; exact hr0)
        (by rw [hD0_0, hD0_last]; exact (hmp.ne_part_of_adj hlast0).symm)
      rw [hD0_1, hD0_last] at heq; exact heq.symm
    have hr1_part : part (C'.vertex ⟨r + 1, by omega⟩) = part (C'.vertex ⟨0, ht0⟩) := by
      have hne_r := hmp.ne_part_of_adj (indexedCycle_adj_succ C' hrt (by omega)
        (Nat.mod_eq_of_lt (by omega)))
      have heq := hD0_3 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
        (by rw [hD0_0, hD0_1]; exact hr0.symm) (by rw [hD0_1, hD0_2]; exact hne_r)
      rw [hD0_0, hD0_2] at heq; exact heq.symm
    have h1_last_ne : part (C'.vertex ⟨1, by omega⟩) ≠ part (C'.vertex ⟨t - 1, by omega⟩) := by
      rw [hlast_part]; exact hr1.symm
    rcases hmp.adj_or_adj_of_ne_part h1_last_ne with h1last | hlast1
    · have h01 : D.Adj (C'.vertex ⟨0, ht0⟩) (C'.vertex ⟨1, by omega⟩) :=
        indexedCycle_adj_succ C' ht0 (by omega) (Nat.mod_eq_of_lt (by omega))
      exact hno3 (indexedCycle_three_of_adj hmp.isOriented h1last hlast0 h01)
    · let D1 : D.IndexedCycle m := shortcutCycle C' (by omega) hr_lt_last h1r hlast1
      have hD1_0 : D1.vertex ⟨0, by omega⟩ = C'.vertex ⟨1, by omega⟩ := rfl
      have hD1_1 : D1.vertex ⟨1, by omega⟩ = C'.vertex ⟨r, hrt⟩ :=
        shortcutCycle_vertex_pos C' (by omega) hr_lt_last h1r hlast1 one_ne_zero (by omega)
      have hD1_2 : D1.vertex ⟨2, by omega⟩ = C'.vertex ⟨r + 1, by omega⟩ :=
        shortcutCycle_vertex_pos C' (by omega) hr_lt_last h1r hlast1 (by decide) (by omega)
      exact hno3 (ih m hmt hm3 D1 ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩,
        by rw [hD1_0, hD1_1]; exact hr1.symm,
        by rw [hD1_1, hD1_2, hr1_part]; exact hr0,
        by rw [hD1_0, hD1_2, hr1_part]; exact hC'01.symm⟩)

private lemma exists_indexedCycle_three_of_indexedCycle_three_parts {ι : Type*} {part : V → ι}
    {D : Digraph V} (hmp : D.IsMultipartiteTournament part) :
    ∀ t : ℕ, 3 ≤ t → ∀ C : D.IndexedCycle t,
      (∃ a b c : Fin t, part (C.vertex a) ≠ part (C.vertex b) ∧
        part (C.vertex b) ≠ part (C.vertex c) ∧ part (C.vertex a) ≠ part (C.vertex c)) →
      Nonempty (D.IndexedCycle 3) := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro ht3 C hparts
    by_cases ht3eq : t = 3
    · subst ht3eq; exact ⟨C⟩
    have ht4 : 4 ≤ t := by omega
    have ht0 : 0 < t := by omega
    by_contra hno3
    have hchord2 : ∀ s : ℕ,
        part (C.vertex ⟨s % t, Nat.mod_lt _ ht0⟩) ≠
          part (C.vertex ⟨(s + 2) % t, Nat.mod_lt _ ht0⟩) →
        D.Adj (C.vertex ⟨s % t, Nat.mod_lt _ ht0⟩)
          (C.vertex ⟨(s + 2) % t, Nat.mod_lt _ ht0⟩) := fun s hne ↦ by
      rcases hmp.adj_or_adj_of_ne_part hne with hadj | hrev
      · exact hadj
      · have h01 : D.Adj (C.vertex ⟨s % t, Nat.mod_lt _ ht0⟩)
            (C.vertex ⟨(s + 1) % t, Nat.mod_lt _ ht0⟩) :=
          indexedCycle_adj_succ C (Nat.mod_lt _ ht0) (Nat.mod_lt _ ht0) (Nat.mod_add_mod s t 1)
        have h12 : D.Adj (C.vertex ⟨(s + 1) % t, Nat.mod_lt _ ht0⟩)
            (C.vertex ⟨(s + 2) % t, Nat.mod_lt _ ht0⟩) :=
          indexedCycle_adj_succ C (Nat.mod_lt _ ht0) (Nat.mod_lt _ ht0)
            (by rw [Nat.mod_add_mod, Nat.add_assoc])
        exact (hno3 (indexedCycle_three_of_adj hmp.isOriented h01 h12 hrev)).elim
    by_cases hsame : ∃ s : ℕ,
        part (C.vertex ⟨s % t, Nat.mod_lt _ ht0⟩) =
          part (C.vertex ⟨(s + 2) % t, Nat.mod_lt _ ht0⟩)
    · obtain ⟨s, hs⟩ := hsame
      let C' := rotateIndexedCycle ht0 C s
      have hC'02 : part (C'.vertex ⟨0, ht0⟩) = part (C'.vertex ⟨2, by omega⟩) := by
        dsimp [C', rotateIndexedCycle]
        rw [show (⟨(0 + s) % t, Nat.mod_lt _ ht0⟩ : Fin t) = ⟨s % t, Nat.mod_lt _ ht0⟩ from
            Fin.ext (by simp),
          show (⟨(2 + s) % t, Nat.mod_lt _ ht0⟩ : Fin t) = ⟨(s + 2) % t, Nat.mod_lt _ ht0⟩ from
            Fin.ext (Nat.add_comm 2 s ▸ rfl)]
        exact hs
      have hparts' : ∃ a b c : Fin t, part (C'.vertex a) ≠ part (C'.vertex b) ∧
          part (C'.vertex b) ≠ part (C'.vertex c) ∧ part (C'.vertex a) ≠ part (C'.vertex c) := by
        obtain ⟨a, b, c, hab, hbc, hac⟩ := hparts
        have hsurj : ∀ i : Fin t, ∃ k : Fin t, C'.vertex k = C.vertex i := fun i ↦
          ⟨⟨(i.val + (t - s % t)) % t, Nat.mod_lt _ ht0⟩, by
            dsimp [C', rotateIndexedCycle]; congr 1; exact Fin.ext (mod_add_sub_mod ht0 i.isLt s)⟩
        obtain ⟨ka, hka⟩ := hsurj a; obtain ⟨kb, hkb⟩ := hsurj b; obtain ⟨kc, hkc⟩ := hsurj c
        exact ⟨ka, kb, kc, by rwa [hka, hkb], by rwa [hkb, hkc], by rwa [hka, hkc]⟩
      exact exists_indexedCycle_three_of_same_skip2 hmp ht4 C' hno3 ih hC'02 hparts'
    · push Not at hsame
      by_cases ht4eq : t = 4
      · subst ht4eq
        exact hmp.isOriented.not_adj_symm (hchord2 0 (hsame 0)) (hchord2 2 (hsame 2))
      · have ht5 : 5 ≤ t := by omega
        have h02 : D.Adj (C.vertex ⟨0, ht0⟩) (C.vertex ⟨2, by omega⟩) := by
          have h := hchord2 0 (hsame 0)
          rwa [show (⟨0 % t, Nat.mod_lt _ ht0⟩ : Fin t) = ⟨0, ht0⟩ from Fin.ext (Nat.zero_mod t),
            show (⟨(0 + 2) % t, Nat.mod_lt _ ht0⟩ : Fin t) = ⟨2, by omega⟩ from
              Fin.ext (Nat.mod_eq_of_lt (by omega))] at h
        have hlast0 : D.Adj (C.vertex ⟨t - 1, by omega⟩) (C.vertex ⟨0, ht0⟩) :=
          indexedCycle_adj_succ C (by omega) ht0 (by rw [show t - 1 + 1 = t by omega, Nat.mod_self])
        let Dg : D.IndexedCycle (t - 2 + 1) := shortcutCycle C (by omega) (by omega) h02 hlast0
        have hDg1 : Dg.vertex ⟨1, by omega⟩ = C.vertex ⟨2, by omega⟩ :=
          shortcutCycle_vertex_pos C (by omega) (by omega) h02 hlast0 one_ne_zero (by omega)
        have hDg2 : Dg.vertex ⟨2, by omega⟩ = C.vertex ⟨3, by omega⟩ :=
          shortcutCycle_vertex_pos C (by omega) (by omega) h02 hlast0 (by decide) (by omega)
        have hDg3 : Dg.vertex ⟨3, by omega⟩ = C.vertex ⟨4, by omega⟩ :=
          shortcutCycle_vertex_pos C (by omega) (by omega) h02 hlast0 (by decide) (by omega)
        refine hno3 (ih (t - 2 + 1) (by omega) (by omega) Dg ⟨⟨1, by omega⟩, ⟨2, by omega⟩,
          ⟨3, by omega⟩, ?_, ?_, ?_⟩)
        · rw [hDg1, hDg2]
          exact hmp.ne_part_of_adj (indexedCycle_adj_succ C (by omega) (by omega)
            (Nat.mod_eq_of_lt (by omega)))
        · rw [hDg2, hDg3]
          exact hmp.ne_part_of_adj (indexedCycle_adj_succ C (by omega) (by omega)
            (Nat.mod_eq_of_lt (by omega)))
        · rw [hDg1, hDg3]
          have h2 : (⟨2, by omega⟩ : Fin t) = ⟨2 % t, Nat.mod_lt _ ht0⟩ :=
            Fin.ext (Nat.mod_eq_of_lt (by omega)).symm
          have h4 : (⟨4, by omega⟩ : Fin t) = ⟨(2 + 2) % t, Nat.mod_lt _ ht0⟩ :=
            Fin.ext (Nat.mod_eq_of_lt (by omega)).symm
          rw [h2, h4]; exact hsame 2

/-- Stronger vertex-subset form of Goddard–Kubicki–Oellermann–Tian: if a directed cycle `c` in a
multipartite tournament visits vertices from at least three distinct partite sets, then there
exist three vertices **on `c`** that form a directed `3`-cycle in `D`. -/
theorem exists_three_cycle_mem_vertices_of_isCycle_three_parts {ι : Type*} {part : V → ι}
    {D : Digraph V} (hmp : D.IsMultipartiteTournament part) {v : V}
    {c : TauCeti.ArrowWalk D.AdjHom v v} (hc : c.IsCycle)
    (hparts : ∃ x ∈ c.vertices, ∃ y ∈ c.vertices, ∃ z ∈ c.vertices,
      part x ≠ part y ∧ part y ≠ part z ∧ part x ≠ part z) :
    ∃ v₀ ∈ c.vertices, ∃ v₁ ∈ c.vertices, ∃ v₂ ∈ c.vertices,
      D.Adj v₀ v₁ ∧ D.Adj v₁ v₂ ∧ D.Adj v₂ v₀ := by
  classical
  obtain ⟨x, hx, y, hy, z, hz, hxy, hyz, hxz⟩ := hparts
  let S : Set V := {u : V | u ∈ c.vertices}
  let partS : S → Set.range (fun u : S ↦ part u.1) := fun u ↦ ⟨part u.1, u, rfl⟩
  have hmpS : (D.induce S).IsMultipartiteTournament partS :=
    { isOriented := by
        rw [Digraph.isOriented_iff]
        exact fun a b hab hba ↦ hmp.isOriented.not_adj_symm (Digraph.induce_adj.mp hab)
          (Digraph.induce_adj.mp hba)
      adj_or_adj_iff := fun a b ↦ by
        rw [Digraph.induce_adj, Digraph.induce_adj, ne_eq, Subtype.ext_iff]
        exact @hmp.adj_or_adj_iff a.1 b.1
      surjective := fun ⟨_, u, hu⟩ ↦ ⟨u, Subtype.ext hu⟩
      nontrivial := ⟨⟨part x, ⟨x, hx⟩, rfl⟩, ⟨part y, ⟨y, hy⟩, rfl⟩,
        fun heq ↦ hxy (Subtype.mk.inj heq)⟩ }
  have h3len : 3 ≤ c.length := three_le_length_of_isCycle_of_isOriented hmp.isOriented hc
  let C_raw := indexedCycleOfIsCycle hc
  let CS : (D.induce S).IndexedCycle c.length :=
    { vertex := fun i ↦ ⟨C_raw.vertex i, indexedCycleOfIsCycle_mem hc i⟩
      injective := fun i j hij ↦ C_raw.injective (Subtype.mk.inj hij)
      adj_step := fun i ↦ Digraph.induce_adj.mpr (C_raw.adj_step i) }
  have hclen : c.vertices.length = c.length + 1 :=
    @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ v v c
  have htlen : c.vertices.tail.length = c.length := by rw [List.length_tail, hclen]; omega
  have htail_mem : ∀ u ∈ c.vertices, u ∈ c.vertices.tail := fun u hu ↦ by
    have hcons : c.vertices = v :: c.vertices.tail :=
      List.eq_cons_of_mem_head? (@Quiver.Path.vertices_head? V ⟨D.AdjHom⟩ v v c)
    rw [hcons, List.mem_cons] at hu
    rcases hu with rfl | htail
    · have hlast := TauCeti.ArrowWalk.vertices_getLast? c
      cases htail_eq : c.vertices.tail with
      | nil => rw [hcons, htail_eq] at hclen; dsimp at hclen; omega
      | cons hd tl =>
        rw [hcons, htail_eq, List.getLast?_cons_cons] at hlast
        exact List.mem_of_getLast? hlast
    · exact htail
  obtain ⟨ix, hix, hxeq⟩ := List.mem_iff_getElem.mp (htail_mem x hx)
  obtain ⟨iy, hiy, hyeq⟩ := List.mem_iff_getElem.mp (htail_mem y hy)
  obtain ⟨iz, hiz, hzeq⟩ := List.mem_iff_getElem.mp (htail_mem z hz)
  have hCS_parts : ∃ a b d : Fin c.length,
      partS (CS.vertex a) ≠ partS (CS.vertex b) ∧
      partS (CS.vertex b) ≠ partS (CS.vertex d) ∧
      partS (CS.vertex a) ≠ partS (CS.vertex d) := by
    refine ⟨⟨ix, htlen ▸ hix⟩, ⟨iy, htlen ▸ hiy⟩, ⟨iz, htlen ▸ hiz⟩, ?_, ?_, ?_⟩
    · intro heq
      have h1 : part ((CS.vertex ⟨ix, htlen ▸ hix⟩).1) = part ((CS.vertex ⟨iy, htlen ▸ hiy⟩).1) :=
        congrArg Subtype.val heq
      change part (c.vertices.tail[ix]'hix) = part (c.vertices.tail[iy]'hiy) at h1
      rw [hxeq, hyeq] at h1; exact hxy h1
    · intro heq
      have h1 : part ((CS.vertex ⟨iy, htlen ▸ hiy⟩).1) = part ((CS.vertex ⟨iz, htlen ▸ hiz⟩).1) :=
        congrArg Subtype.val heq
      change part (c.vertices.tail[iy]'hiy) = part (c.vertices.tail[iz]'hiz) at h1
      rw [hyeq, hzeq] at h1; exact hyz h1
    · intro heq
      have h1 : part ((CS.vertex ⟨ix, htlen ▸ hix⟩).1) = part ((CS.vertex ⟨iz, htlen ▸ hiz⟩).1) :=
        congrArg Subtype.val heq
      change part (c.vertices.tail[ix]'hix) = part (c.vertices.tail[iz]'hiz) at h1
      rw [hxeq, hzeq] at h1; exact hxz h1
  obtain ⟨C3⟩ := exists_indexedCycle_three_of_indexedCycle_three_parts hmpS c.length h3len CS
    hCS_parts
  exact ⟨(C3.vertex 0).1, (C3.vertex 0).2, (C3.vertex 1).1, (C3.vertex 1).2,
    (C3.vertex 2).1, (C3.vertex 2).2,
    Digraph.induce_adj.mp (C3.adj_step 0),
    Digraph.induce_adj.mp (C3.adj_step 1),
    Digraph.induce_adj.mp (C3.adj_step 2)⟩

/-- **Goddard–Kubicki–Oellermann–Tian theorem (`IndexedCycle` form)**: a multipartite tournament
`D` contains a directed cycle of length `3` if and only if it contains a directed cycle visiting
vertices from at least three distinct partite sets. -/
theorem exists_indexedCycle_three_iff_exists_isCycle_three_parts {ι : Type*} {part : V → ι}
    {D : Digraph V} (hmp : D.IsMultipartiteTournament part) :
    Nonempty (D.IndexedCycle 3) ↔
      ∃ (v : V) (c : TauCeti.ArrowWalk D.AdjHom v v), c.IsCycle ∧
        ∃ x ∈ c.vertices, ∃ y ∈ c.vertices, ∃ z ∈ c.vertices,
          part x ≠ part y ∧ part y ≠ part z ∧ part x ≠ part z := by
  constructor
  · rintro ⟨C3⟩
    obtain ⟨v, c, hc, hlen⟩ :=
      (Digraph.exists_isCycle_length_eq_iff_nonempty_indexedCycle (by decide : 1 ≤ 3)).mpr ⟨C3⟩
    have hclen : c.vertices.length = 4 := by
      have hvl : c.vertices.length = c.length + 1 :=
        @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ v v c
      omega
    have hchain := List.isChain_iff_getElem.mp (Digraph.isChain_vertices c)
    have h0 : c.vertices[0]'(by omega) = v := @Quiver.Path.getElem_vertices_zero V ⟨D.AdjHom⟩ v v c
    have h3 : c.vertices[3]'(by omega) = v := by
      have hgl := @Quiver.Path.vertices_getLast V ⟨D.AdjHom⟩ v v c
        (@Quiver.Path.vertices_ne_nil V ⟨D.AdjHom⟩ v v c)
      rw [List.getLast_eq_getElem] at hgl; simpa [hclen] using hgl
    have hadj20 : D.Adj (c.vertices[2]'(by omega)) (c.vertices[0]'(by omega)) := by
      have h23 := hchain 2 (by omega); rwa [h3.trans h0.symm] at h23
    exact ⟨v, c, hc, c.vertices[0]'(by omega), List.getElem_mem _,
      c.vertices[1]'(by omega), List.getElem_mem _, c.vertices[2]'(by omega), List.getElem_mem _,
      hmp.ne_part_of_adj (hchain 0 (by omega)), hmp.ne_part_of_adj (hchain 1 (by omega)),
      (hmp.ne_part_of_adj hadj20).symm⟩
  · rintro ⟨v, c, hc, hparts⟩
    obtain ⟨v₀, -, v₁, -, v₂, -, h01, h12, h20⟩ :=
      exists_three_cycle_mem_vertices_of_isCycle_three_parts hmp hc hparts
    exact indexedCycle_three_of_adj hmp.isOriented h01 h12 h20

/-- **Goddard–Kubicki–Oellermann–Tian theorem (`ArrowWalk.IsCycle` form)**: a multipartite
tournament `D` contains a directed cycle of length `3` if and only if it contains a directed cycle
visiting vertices from at least three distinct partite sets. -/
theorem exists_isCycle_three_iff_exists_isCycle_three_parts {ι : Type*} {part : V → ι}
    {D : Digraph V} (hmp : D.IsMultipartiteTournament part) :
    (∃ (v : V) (c : TauCeti.ArrowWalk D.AdjHom v v), c.IsCycle ∧ c.length = 3) ↔
      ∃ (v : V) (c : TauCeti.ArrowWalk D.AdjHom v v), c.IsCycle ∧
        ∃ x ∈ c.vertices, ∃ y ∈ c.vertices, ∃ z ∈ c.vertices,
          part x ≠ part y ∧ part y ≠ part z ∧ part x ≠ part z :=
  (Digraph.exists_isCycle_length_eq_iff_nonempty_indexedCycle (by decide : 1 ≤ 3)).trans
    (exists_indexedCycle_three_iff_exists_isCycle_three_parts hmp)

end CycleAndWalkHelpers

/-! ### Directed Holes, Walk Types, and Walk Classification -/

section DirectedHolesAndWalkTypes

variable {V : Type*}

/-- A directed cycle `c` in `D` is a *directed hole* if it has length at least `4` and is an
induced subdigraph of `D` (every arc of `D` between vertices of `c` is an arc of `c`). -/
def IsDirectedHole (D : Digraph V) {v : V} (c : TauCeti.ArrowWalk D.AdjHom v v) : Prop :=
  c.IsCycle ∧ 4 ≤ c.length ∧
    ∀ ⦃x y : V⦄, x ∈ c.vertices → y ∈ c.vertices →
      (D.Adj x y ↔ ∃ e : D.AdjHom x y, ⟨x, y, e⟩ ∈ c.arrows)

/-- Definitional unfolding of `IsDirectedHole`. -/
lemma isDirectedHole_def (D : Digraph V) {v : V} (c : TauCeti.ArrowWalk D.AdjHom v v) :
    IsDirectedHole D c =
      (c.IsCycle ∧ 4 ≤ c.length ∧
        ∀ ⦃x y : V⦄, x ∈ c.vertices → y ∈ c.vertices →
          (D.Adj x y ↔ ∃ e : D.AdjHom x y, ⟨x, y, e⟩ ∈ c.arrows)) :=
  rfl

/-- Characterization of `IsDirectedHole`. -/
@[grind =]
theorem isDirectedHole_iff {D : Digraph V} {v : V} {c : TauCeti.ArrowWalk D.AdjHom v v} :
    IsDirectedHole D c ↔
      c.IsCycle ∧ 4 ≤ c.length ∧
        ∀ ⦃x y : V⦄, x ∈ c.vertices → y ∈ c.vertices →
          (D.Adj x y ↔ ∃ e : D.AdjHom x y, ⟨x, y, e⟩ ∈ c.arrows) :=
  .rfl

/-- Four vertices `v₀, v₁, v₂, v₃` form a *directed hole of length `4`* in `D` if `v₀ ≠ v₂`,
`v₁ ≠ v₃`, `v₀ → v₁ → v₂ → v₃ → v₀` are arcs of `D`, and `D` has no self-loops on
`{v₀, v₁, v₂, v₃}`, no reverse cycle arcs, and no diagonal chords between `{v₀, v₂}` or
`{v₁, v₃}`. -/
def IsFourHole (D : Digraph V) (v₀ v₁ v₂ v₃ : V) : Prop :=
  v₀ ≠ v₂ ∧ v₁ ≠ v₃ ∧
    D.Adj v₀ v₁ ∧ D.Adj v₁ v₂ ∧ D.Adj v₂ v₃ ∧ D.Adj v₃ v₀ ∧
    ¬ D.Adj v₁ v₀ ∧ ¬ D.Adj v₂ v₁ ∧ ¬ D.Adj v₃ v₂ ∧ ¬ D.Adj v₀ v₃ ∧
    ¬ D.Adj v₀ v₂ ∧ ¬ D.Adj v₂ v₀ ∧ ¬ D.Adj v₁ v₃ ∧ ¬ D.Adj v₃ v₁ ∧
    ¬ D.Adj v₀ v₀ ∧ ¬ D.Adj v₁ v₁ ∧ ¬ D.Adj v₂ v₂ ∧ ¬ D.Adj v₃ v₃

/-- Definitional unfolding of `IsFourHole`. -/
lemma isFourHole_def (D : Digraph V) (v₀ v₁ v₂ v₃ : V) :
    IsFourHole D v₀ v₁ v₂ v₃ =
      (v₀ ≠ v₂ ∧ v₁ ≠ v₃ ∧
        D.Adj v₀ v₁ ∧ D.Adj v₁ v₂ ∧ D.Adj v₂ v₃ ∧ D.Adj v₃ v₀ ∧
        ¬ D.Adj v₁ v₀ ∧ ¬ D.Adj v₂ v₁ ∧ ¬ D.Adj v₃ v₂ ∧ ¬ D.Adj v₀ v₃ ∧
        ¬ D.Adj v₀ v₂ ∧ ¬ D.Adj v₂ v₀ ∧ ¬ D.Adj v₁ v₃ ∧ ¬ D.Adj v₃ v₁ ∧
        ¬ D.Adj v₀ v₀ ∧ ¬ D.Adj v₁ v₁ ∧ ¬ D.Adj v₂ v₂ ∧ ¬ D.Adj v₃ v₃) :=
  rfl

/-- Characterization of `IsFourHole` in a multipartite tournament: four vertices `v₀, v₁, v₂, v₃`
form a directed hole of length `4` if and only if `v₀ ≠ v₂`, `v₁ ≠ v₃`,
`v₀ → v₁ → v₂ → v₃ → v₀`, `part v₀ = part v₂`, and `part v₁ = part v₃`. -/
theorem isFourHole_iff_of_isMultipartiteTournament {ι : Type*} {part : V → ι} {D : Digraph V}
    (hmp : D.IsMultipartiteTournament part) {v₀ v₁ v₂ v₃ : V} :
    IsFourHole D v₀ v₁ v₂ v₃ ↔
      v₀ ≠ v₂ ∧ v₁ ≠ v₃ ∧
        D.Adj v₀ v₁ ∧ D.Adj v₁ v₂ ∧ D.Adj v₂ v₃ ∧ D.Adj v₃ v₀ ∧
        part v₀ = part v₂ ∧ part v₁ = part v₃ := by
  rw [isFourHole_def]
  constructor
  · rintro ⟨hne02, hne13, h01, h12, h23, h30, -, -, -, -, hn02, hn20, hn13, hn31, -⟩
    exact ⟨hne02, hne13, h01, h12, h23, h30,
      by by_contra h; exact (hmp.adj_or_adj_of_ne_part h).elim hn02 hn20,
      by by_contra h; exact (hmp.adj_or_adj_of_ne_part h).elim hn13 hn31⟩
  · rintro ⟨hne02, hne13, h01, h12, h23, h30, hp02, hp13⟩
    exact ⟨hne02, hne13, h01, h12, h23, h30,
      hmp.isOriented.not_adj_symm h01, hmp.isOriented.not_adj_symm h12,
      hmp.isOriented.not_adj_symm h23, hmp.isOriented.not_adj_symm h30,
      hmp.not_adj_of_part_eq hp02, hmp.not_adj_of_part_eq hp02.symm,
      hmp.not_adj_of_part_eq hp13, hmp.not_adj_of_part_eq hp13.symm,
      hmp.isLoopless v₀, hmp.isLoopless v₁, hmp.isLoopless v₂, hmp.isLoopless v₃⟩

/-- Cyclic rotation of `IsFourHole`. -/
theorem IsFourHole.rotate {D : Digraph V} {v₀ v₁ v₂ v₃ : V} (h : IsFourHole D v₀ v₁ v₂ v₃) :
    IsFourHole D v₁ v₂ v₃ v₀ := by
  rcases h with ⟨hne02, hne13, h01, h12, h23, h30, hn10, hn21, hn32, hn03,
    hn02, hn20, hn13, hn31, h00, h11, h22, h33⟩
  exact ⟨hne13, hne02.symm, h12, h23, h30, h01, hn21, hn32, hn03, hn10,
    hn13, hn31, hn20, hn02, h11, h22, h33, h00⟩

private lemma isFourHole_of_isDirectedHole_four {D : Digraph V} {v₀ v₁ v₂ v₃ : V}
    (h01 : D.Adj v₀ v₁) (h12_e : D.Adj v₁ v₂) (h23_e : D.Adj v₂ v₃) (h30_e : D.Adj v₃ v₀)
    (hcyc : (cycle4Walk h01 h12_e h23_e h30_e).IsCycle)
    (hind : ∀ ⦃x y : V⦄, x ∈ (cycle4Walk h01 h12_e h23_e h30_e).vertices →
      y ∈ (cycle4Walk h01 h12_e h23_e h30_e).vertices →
      (D.Adj x y ↔ ∃ e : D.AdjHom x y, ⟨x, y, e⟩ ∈ (cycle4Walk h01 h12_e h23_e h30_e).arrows)) :
    IsFourHole D v₀ v₁ v₂ v₃ := by
  let c₄ := cycle4Walk h01 h12_e h23_e h30_e
  have hverts : c₄.vertices = [v₀, v₁, v₂, v₃, v₀] := by
    simp [c₄, cycle4Walk, List.concat_eq_append]
  have harrows : c₄.arrows =
      [⟨v₀, v₁, ⟨h01⟩⟩, ⟨v₁, v₂, ⟨h12_e⟩⟩, ⟨v₂, v₃, ⟨h23_e⟩⟩, ⟨v₃, v₀, ⟨h30_e⟩⟩] := by
    simp [c₄, cycle4Walk]
  have hnodup : [v₁, v₂, v₃, v₀].Nodup := by
    have h := ((TauCeti.ArrowWalk.isCycle_def c₄).mp hcyc).2
    rwa [hverts, List.tail_cons] at h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at hnodup
  obtain ⟨⟨h12', h13', h10'⟩, ⟨h23', h20'⟩, h30'⟩ := hnodup
  have h12 : v₁ ≠ v₂ := h12'
  have h13 : v₁ ≠ v₃ := h13'
  have h10 : v₁ ≠ v₀ := h10'
  have h23 : v₂ ≠ v₃ := h23'
  have h20 : v₂ ≠ v₀ := h20'
  have h30s : v₃ ≠ v₀ := h30'
  obtain ⟨hm0, hm1, hm2, hm3⟩ := cycle4Walk_mem h01 h12_e h23_e h30_e
  have hno : ∀ {x y : V}, x ∈ c₄.vertices → y ∈ c₄.vertices →
      (x ≠ v₀ ∨ y ≠ v₁) → (x ≠ v₁ ∨ y ≠ v₂) → (x ≠ v₂ ∨ y ≠ v₃) → (x ≠ v₃ ∨ y ≠ v₀) →
      ¬ D.Adj x y := fun hx hy h1 h2 h3 h4 hadj ↦ by
    obtain ⟨e, he⟩ := (hind hx hy).mp hadj
    have hp := List.mem_map_of_mem (f := fun a : Σ x y, D.AdjHom x y ↦ (a.1, a.2.1)) he
    rw [harrows] at hp
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1.elim (· rfl) (· rfl)
    · exact h2.elim (· rfl) (· rfl)
    · exact h3.elim (· rfl) (· rfl)
    · exact h4.elim (· rfl) (· rfl)
  exact ⟨h20.symm, h13, h01, h12_e, h23_e, h30_e,
    hno hm1 hm0 (.inl h10) (.inr h20.symm) (.inl h12) (.inl h13),
    hno hm2 hm1 (.inl h20) (.inl h12.symm) (.inr h13) (.inl h23),
    hno hm3 hm2 (.inl h30s) (.inl h13.symm) (.inl h23.symm) (.inr h20),
    hno hm0 hm3 (.inr h13.symm) (.inl h10.symm) (.inl h20.symm) (.inl h30s.symm),
    hno hm0 hm2 (.inr h12.symm) (.inl h10.symm) (.inl h20.symm) (.inl h30s.symm),
    hno hm2 hm0 (.inl h20) (.inl h12.symm) (.inr h30s.symm) (.inl h23),
    hno hm1 hm3 (.inl h10) (.inr h23.symm) (.inl h12) (.inl h13),
    hno hm3 hm1 (.inl h30s) (.inl h13.symm) (.inl h23.symm) (.inr h10),
    hno hm0 hm0 (.inr h10.symm) (.inl h10.symm) (.inl h20.symm) (.inl h30s.symm),
    hno hm1 hm1 (.inl h10) (.inr h12) (.inl h12) (.inl h13),
    hno hm2 hm2 (.inl h20) (.inl h12.symm) (.inr h23) (.inl h23),
    hno hm3 hm3 (.inl h30s) (.inl h13.symm) (.inl h23.symm) (.inr h30s)⟩

/-- Equivalence between `IsDirectedHole D c ∧ c.length = 4` and `IsFourHole` on `c`'s vertices. -/
theorem exists_isDirectedHole_length_four_iff_isFourHole {D : Digraph V} {S : Set V} :
    (∃ v ∈ S, ∃ c : TauCeti.ArrowWalk D.AdjHom v v,
      (∀ x ∈ c.vertices, x ∈ S) ∧ IsDirectedHole D c ∧ c.length = 4) ↔
      ∃ v₀ ∈ S, ∃ v₁ ∈ S, ∃ v₂ ∈ S, ∃ v₃ ∈ S, IsFourHole D v₀ v₁ v₂ v₃ := by
  constructor
  · rintro ⟨v, -, c, hsub, ⟨hc, -, hind⟩, hlen⟩
    cases c with | nil => simp at hlen | @cons v₃ _ q₃ e₃ =>
    cases q₃ with | nil => simp at hlen | @cons v₂ _ q₂ e₂ =>
    cases q₂ with | nil => simp at hlen | @cons v₁ _ q₁ e₁ =>
    cases q₁ with | nil => simp at hlen | @cons v₀ _ q₀ e₀ =>
    have hq₀ : TauCeti.ArrowWalk.length q₀ = 0 := by
      change TauCeti.ArrowWalk.length q₀ + 1 + 1 + 1 + 1 = 4 at hlen; omega
    cases q₀ with | cons _ _ => simp at hq₀ | nil =>
    obtain ⟨hm0, hm1, hm2, hm3⟩ := cycle4Walk_mem e₀.down e₁.down e₂.down e₃.down
    exact ⟨v, hsub v hm0, v₁, hsub v₁ hm1, v₂, hsub v₂ hm2, v₃, hsub v₃ hm3,
      isFourHole_of_isDirectedHole_four e₀.down e₁.down e₂.down e₃.down hc hind⟩
  · rintro ⟨v₀, hv₀, v₁, hv₁, v₂, hv₂, v₃, hv₃, h4⟩
    rcases h4 with ⟨hne02, hne13, h01, h12, h23, h30, hn10, hn21, hn32, hn03,
      hn02, hn20, hn13, hn31, h00, h11, h22, h33⟩
    let c := cycle4Walk h01 h12 h23 h30
    have hverts : c.vertices = [v₀, v₁, v₂, v₃, v₀] := by
      simp [c, cycle4Walk, List.concat_eq_append]
    have harrows : c.arrows =
        [⟨v₀, v₁, ⟨h01⟩⟩, ⟨v₁, v₂, ⟨h12⟩⟩, ⟨v₂, v₃, ⟨h23⟩⟩, ⟨v₃, v₀, ⟨h30⟩⟩] := by
      simp [c, cycle4Walk]
    have hcyc : c.IsCycle := by
      rw [TauCeti.ArrowWalk.isCycle_def, cycle4Walk_length, hverts]
      refine ⟨Nat.zero_lt_succ 3, ?_⟩
      simp only [List.tail_cons, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        not_or, List.nodup_nil, and_true, not_false_eq_true]
      exact ⟨⟨fun h ↦ h11 (h ▸ h12), hne13, fun h ↦ h00 (h ▸ h01)⟩,
        ⟨fun h ↦ h22 (h ▸ h23), hne02.symm⟩, fun h ↦ h33 (h ▸ h30)⟩
    refine ⟨v₀, hv₀, c, fun x hx ↦ ?_, ⟨hcyc, by rw [cycle4Walk_length], fun x y hx hy ↦ ?_⟩, rfl⟩
    · rw [hverts] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hv₀
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact hv₁
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact hv₂
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact hv₃
            · rw [List.mem_singleton.mp hx]; exact hv₀
    · rw [hverts] at hx hy; rw [harrows]
      refine ⟨fun hadj ↦ ?_, fun ⟨e, _⟩ ↦ e.down⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl
      all_goals first
        | exact ⟨⟨h01⟩, by simp⟩ | exact ⟨⟨h12⟩, by simp⟩
        | exact ⟨⟨h23⟩, by simp⟩ | exact ⟨⟨h30⟩, by simp⟩
        | exact (h00 hadj).elim | exact (h11 hadj).elim
        | exact (h22 hadj).elim | exact (h33 hadj).elim
        | exact (hn10 hadj).elim | exact (hn21 hadj).elim
        | exact (hn32 hadj).elim | exact (hn03 hadj).elim
        | exact (hn02 hadj).elim | exact (hn20 hadj).elim
        | exact (hn13 hadj).elim | exact (hn31 hadj).elim

/-- A directed walk `p` in `D` is of *Type 1* if `p` contains three vertices that induce a directed
cycle of length `3` in `D` (in an oriented digraph, three vertices `v₀, v₁, v₂` with
`v₀ → v₁ → v₂ → v₀` and no reverse or loop arcs). -/
def IsWalkTypeOne (D : Digraph V) {u v : V} (p : TauCeti.ArrowWalk D.AdjHom u v) : Prop :=
  ∃ v₀ ∈ p.vertices, ∃ v₁ ∈ p.vertices, ∃ v₂ ∈ p.vertices,
    D.Adj v₀ v₁ ∧ D.Adj v₁ v₂ ∧ D.Adj v₂ v₀ ∧
    ¬ D.Adj v₁ v₀ ∧ ¬ D.Adj v₂ v₁ ∧ ¬ D.Adj v₀ v₂ ∧
    ¬ D.Adj v₀ v₀ ∧ ¬ D.Adj v₁ v₁ ∧ ¬ D.Adj v₂ v₂

/-- Definitional unfolding of `IsWalkTypeOne`. -/
lemma isWalkTypeOne_def (D : Digraph V) {u v : V} (p : TauCeti.ArrowWalk D.AdjHom u v) :
    IsWalkTypeOne D p =
      (∃ v₀ ∈ p.vertices, ∃ v₁ ∈ p.vertices, ∃ v₂ ∈ p.vertices,
        D.Adj v₀ v₁ ∧ D.Adj v₁ v₂ ∧ D.Adj v₂ v₀ ∧
        ¬ D.Adj v₁ v₀ ∧ ¬ D.Adj v₂ v₁ ∧ ¬ D.Adj v₀ v₂ ∧
        ¬ D.Adj v₀ v₀ ∧ ¬ D.Adj v₁ v₁ ∧ ¬ D.Adj v₂ v₂) :=
  rfl

/-- In an oriented digraph (such as any multipartite tournament), `IsWalkTypeOne D p` holds if and
only if `p` visits three vertices forming a directed `3`-cycle `v₀ → v₁ → v₂ → v₀`. -/
theorem isWalkTypeOne_iff_of_isOriented {D : Digraph V} (hor : D.IsOriented) {u v : V}
    {p : TauCeti.ArrowWalk D.AdjHom u v} :
    IsWalkTypeOne D p ↔
      ∃ v₀ ∈ p.vertices, ∃ v₁ ∈ p.vertices, ∃ v₂ ∈ p.vertices,
        D.Adj v₀ v₁ ∧ D.Adj v₁ v₂ ∧ D.Adj v₂ v₀ := by
  rw [isWalkTypeOne_def]
  exact ⟨fun ⟨v₀, h0, v₁, h1, v₂, h2, a, b, c, _⟩ ↦ ⟨v₀, h0, v₁, h1, v₂, h2, a, b, c⟩,
    fun ⟨v₀, h0, v₁, h1, v₂, h2, a, b, c⟩ ↦ ⟨v₀, h0, v₁, h1, v₂, h2, a, b, c,
      hor.not_adj_symm a, hor.not_adj_symm b, hor.not_adj_symm c,
      hor.isLoopless v₀, hor.isLoopless v₁, hor.isLoopless v₂⟩⟩

/-- A directed walk `p` in `D` is of *Type 2* if `p` contains four vertices that induce a directed
hole of length `4` in `D`. -/
def IsWalkTypeTwo (D : Digraph V) {u v : V} (p : TauCeti.ArrowWalk D.AdjHom u v) : Prop :=
  ∃ v₀ ∈ p.vertices, ∃ v₁ ∈ p.vertices, ∃ v₂ ∈ p.vertices, ∃ v₃ ∈ p.vertices,
    IsFourHole D v₀ v₁ v₂ v₃

/-- Definitional unfolding of `IsWalkTypeTwo`. -/
lemma isWalkTypeTwo_def (D : Digraph V) {u v : V} (p : TauCeti.ArrowWalk D.AdjHom u v) :
    IsWalkTypeTwo D p =
      (∃ v₀ ∈ p.vertices, ∃ v₁ ∈ p.vertices, ∃ v₂ ∈ p.vertices, ∃ v₃ ∈ p.vertices,
        IsFourHole D v₀ v₁ v₂ v₃) :=
  rfl

/-- `IsWalkTypeTwo D p` holds if and only if `D` contains a directed hole `c` of length `4` whose
vertices all lie on `p`. -/
theorem isWalkTypeTwo_iff_exists_isDirectedHole {D : Digraph V} {u v : V}
    {p : TauCeti.ArrowWalk D.AdjHom u v} :
    IsWalkTypeTwo D p ↔
      ∃ w ∈ p.vertices, ∃ c : TauCeti.ArrowWalk D.AdjHom w w,
        (∀ x ∈ c.vertices, x ∈ p.vertices) ∧ IsDirectedHole D c ∧ c.length = 4 :=
  (exists_isDirectedHole_length_four_iff_isFourHole (S := {x | x ∈ p.vertices})).symm

/-- Monotonicity of `IsWalkTypeOne` under walk vertex inclusion. -/
theorem IsWalkTypeOne.of_vertices_subset {D : Digraph V} {u₁ v₁ u₂ v₂ : V}
    {p : TauCeti.ArrowWalk D.AdjHom u₁ v₁} {q : TauCeti.ArrowWalk D.AdjHom u₂ v₂}
    (h : IsWalkTypeOne D p) (hsub : ∀ x ∈ p.vertices, x ∈ q.vertices) :
    IsWalkTypeOne D q := by
  obtain ⟨v₀, h0, w₁, h1, w₂, h2, rest⟩ := h
  exact ⟨v₀, hsub v₀ h0, w₁, hsub w₁ h1, w₂, hsub w₂ h2, rest⟩

/-- Monotonicity of `IsWalkTypeTwo` under walk vertex inclusion. -/
theorem IsWalkTypeTwo.of_vertices_subset {D : Digraph V} {u₁ v₁ u₂ v₂ : V}
    {p : TauCeti.ArrowWalk D.AdjHom u₁ v₁} {q : TauCeti.ArrowWalk D.AdjHom u₂ v₂}
    (h : IsWalkTypeTwo D p) (hsub : ∀ x ∈ p.vertices, x ∈ q.vertices) :
    IsWalkTypeTwo D q := by
  obtain ⟨v₀, h0, w₁, h1, w₂, h2, w₃, h3, rest⟩ := h
  exact ⟨v₀, hsub v₀ h0, w₁, hsub w₁ h1, w₂, hsub w₂ h2, w₃, hsub w₃ h3, rest⟩

private lemma exists_closed_subwalk_of_not_nodup {D : Digraph V} {u v : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) (hnot : ¬ p.vertices.Nodup) :
    ∃ x ∈ p.vertices, ∃ c : TauCeti.ArrowWalk D.AdjHom x x,
      c.IsCycle ∧ ∀ y ∈ c.vertices, y ∈ p.vertices := by
  induction p with
  | nil => exact (hnot (List.nodup_singleton u)).elim
  | @cons y z q e ih =>
    let q' : TauCeti.ArrowWalk D.AdjHom u y := q
    let e' : D.AdjHom y z := e
    let p' : TauCeti.ArrowWalk D.AdjHom u z := TauCeti.ArrowWalk.cons q' e'
    have hverts : p'.vertices = q'.vertices ++ [z] := by
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append]
    by_cases hq : q'.vertices.Nodup
    · have hz : z ∈ q'.vertices := by
        by_contra hnz
        exact hnot (hverts ▸ hq.append (List.nodup_singleton z) (List.disjoint_singleton.mpr hnz))
      obtain ⟨q₁, q₂, hcomp⟩ := @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨D.AdjHom⟩ u y q' z hz
      let q₁' : TauCeti.ArrowWalk D.AdjHom u z := q₁
      let q₂' : TauCeti.ArrowWalk D.AdjHom z y := q₂
      let cl : TauCeti.ArrowWalk D.AdjHom z z := TauCeti.ArrowWalk.cons q₂' e'
      obtain ⟨c, hc, hsub⟩ := cl.exists_isCycle_arrows_subset (Nat.succ_pos q₂'.length)
      refine ⟨z, hverts ▸ List.mem_append_right _ (List.mem_singleton_self z), c, hc, fun w hw ↦ ?_⟩
      rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows] at hw
      rcases List.mem_cons.mp hw with rfl | hmap
      · exact hverts ▸ List.mem_append_right _ (List.mem_singleton_self w)
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hmap
        have ha_cl := hsub ha
        rw [TauCeti.ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha_cl
        rcases ha_cl with ha_q2 | rfl
        · have ha_q' : a ∈ q'.arrows := by
            rw [show q' = TauCeti.ArrowWalk.comp q₁' q₂' from hcomp, TauCeti.ArrowWalk.arrows_comp]
            exact List.mem_append_right _ ha_q2
          rw [hverts]; refine List.mem_append_left _ ?_
          rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows]
          exact List.mem_cons_of_mem _ (List.mem_map_of_mem ha_q')
        · exact hverts ▸ List.mem_append_right _ (List.mem_singleton_self _)
    · obtain ⟨x, hx, c, hc, hsub⟩ := ih hq
      exact ⟨x, hverts ▸ List.mem_append_left _ hx, c, hc,
        fun w hw ↦ hverts ▸ List.mem_append_left _ (hsub w hw)⟩

private lemma exists_fourHole_of_indexedCycle_two_parts {ι : Type*} {part : V → ι}
    {D : Digraph V} (hmp : D.IsMultipartiteTournament part) {t : ℕ} (ht3 : 3 ≤ t)
    (C : D.IndexedCycle t)
    (h2parts : ∀ a b d : Fin t, part (C.vertex a) ≠ part (C.vertex b) →
      part (C.vertex b) ≠ part (C.vertex d) → part (C.vertex a) = part (C.vertex d)) :
    ∃ a b d e : Fin t, IsFourHole D (C.vertex a) (C.vertex b) (C.vertex d) (C.vertex e) := by
  classical
  have ht0 : 0 < t := by omega
  have hp01 : part (C.vertex ⟨0, ht0⟩) ≠ part (C.vertex ⟨1, by omega⟩) :=
    hmp.ne_part_of_adj (indexedCycle_adj_succ C ht0 (by omega) (Nat.mod_eq_of_lt (by omega)))
  have halt : ∀ k (hk : k < t),
      if k % 2 = 0 then part (C.vertex ⟨k, hk⟩) = part (C.vertex ⟨0, ht0⟩)
      else part (C.vertex ⟨k, hk⟩) = part (C.vertex ⟨1, by omega⟩) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have ihk := ih (by omega)
      have hne_step : part (C.vertex ⟨k, by omega⟩) ≠ part (C.vertex ⟨k + 1, hk⟩) :=
        hmp.ne_part_of_adj (indexedCycle_adj_succ C (by omega) hk (Nat.mod_eq_of_lt hk))
      by_cases hk2 : k % 2 = 0
      · rw [ite_eq_left hk2] at ihk; rw [ite_eq_right (by omega)]
        exact (h2parts ⟨1, by omega⟩ ⟨0, ht0⟩ ⟨k + 1, hk⟩ hp01.symm (ihk ▸ hne_step)).symm
      · rw [ite_eq_right hk2] at ihk; rw [ite_eq_left (by omega)]
        exact (h2parts ⟨0, ht0⟩ ⟨1, by omega⟩ ⟨k + 1, hk⟩ hp01 (ihk ▸ hne_step)).symm
  have hwrap : D.Adj (C.vertex ⟨t - 1, by omega⟩) (C.vertex ⟨0, ht0⟩) :=
    indexedCycle_adj_succ C (by omega) ht0 (by rw [show t - 1 + 1 = t by omega, Nat.mod_self])
  have ht_even : t % 2 = 0 := by
    have halt_last := halt (t - 1) (by omega)
    by_contra hodd
    rw [ite_eq_left (by omega)] at halt_last
    exact hmp.ne_part_of_adj hwrap halt_last
  have ht4 : 4 ≤ t := by omega
  have hex_i : ∃ i : ℕ, 1 ≤ i ∧ i < t / 2 ∧
      D.Adj (C.vertex ⟨i % t, Nat.mod_lt _ ht0⟩)
        (C.vertex ⟨(t - i - 1) % t, Nat.mod_lt _ ht0⟩) :=
    ⟨t / 2 - 1, by omega, by omega,
      indexedCycle_adj_succ C (Nat.mod_lt _ ht0) (Nat.mod_lt _ ht0) (by
        rw [Nat.mod_eq_of_lt (by omega : t / 2 - 1 < t),
          Nat.mod_eq_of_lt (by omega : t / 2 - 1 + 1 < t),
          Nat.mod_eq_of_lt (by omega : t - (t / 2 - 1) - 1 < t)]; omega)⟩
  set i := Nat.find hex_i with hi_def
  obtain ⟨hi1, hilt, hi_adj_mod⟩ := hi_def ▸ Nat.find_spec hex_i
  have hi_adj : D.Adj (C.vertex ⟨i, by omega⟩) (C.vertex ⟨t - i - 1, by omega⟩) := by
    rwa [show (⟨i % t, Nat.mod_lt _ ht0⟩ : Fin t) = ⟨i, by omega⟩ from
        Fin.ext (Nat.mod_eq_of_lt (by omega)),
      show (⟨(t - i - 1) % t, Nat.mod_lt _ ht0⟩ : Fin t) = ⟨t - i - 1, by omega⟩ from
        Fin.ext (Nat.mod_eq_of_lt (by omega))] at hi_adj_mod
  have hli_adj : D.Adj (C.vertex ⟨t - i, by omega⟩) (C.vertex ⟨i - 1, by omega⟩) := by
    by_cases hi_eq1 : i = 1
    · rw [show (⟨t - i, by omega⟩ : Fin t) = ⟨t - 1, by omega⟩ from Fin.ext (by dsimp; omega),
        show (⟨i - 1, by omega⟩ : Fin t) = ⟨0, ht0⟩ from Fin.ext (by dsimp; omega)]
      exact hwrap
    · have hmin := Nat.find_min hex_i (m := i - 1) (by omega)
      push Not at hmin
      have hnot_fwd := hmin (by omega) (by omega)
      have hpart_ne : part (C.vertex ⟨t - i, by omega⟩) ≠ part (C.vertex ⟨i - 1, by omega⟩) := by
        have ha1 := halt (t - i) (by omega); have ha2 := halt (i - 1) (by omega)
        by_cases hpar : (i - 1) % 2 = 0
        · rw [ite_eq_left hpar] at ha2; rw [ite_eq_right (by omega)] at ha1
          rw [ha1, ha2]; exact hp01.symm
        · rw [ite_eq_right hpar] at ha2; rw [ite_eq_left (by omega)] at ha1
          rw [ha1, ha2]; exact hp01
      rcases hmp.adj_or_adj_of_ne_part hpart_ne with hadj | hrev
      · exact hadj
      · rw [show (⟨(i - 1) % t, Nat.mod_lt _ ht0⟩ : Fin t) = ⟨i - 1, by omega⟩ from
            Fin.ext (Nat.mod_eq_of_lt (by omega)),
          show (⟨(t - (i - 1) - 1) % t, Nat.mod_lt _ ht0⟩ : Fin t) = ⟨t - i, by omega⟩ from
            Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)] at hnot_fwd
        exact (hnot_fwd hrev).elim
  have hpar_eq : ∀ {a b : ℕ} (ha : a < t) (hb : b < t), a % 2 = b % 2 →
      part (C.vertex ⟨a, ha⟩) = part (C.vertex ⟨b, hb⟩) := fun {a} {b} ha hb hab ↦ by
    have ha1 := halt a ha; have ha2 := halt b hb
    by_cases hpar : a % 2 = 0
    · rw [ite_eq_left hpar] at ha1; rw [ite_eq_left (hab ▸ hpar)] at ha2; exact ha1.trans ha2.symm
    · rw [ite_eq_right hpar] at ha1; rw [ite_eq_right (hab ▸ hpar)] at ha2; exact ha1.trans ha2.symm
  refine ⟨⟨i - 1, by omega⟩, ⟨i, by omega⟩, ⟨t - i - 1, by omega⟩, ⟨t - i, by omega⟩,
    (isFourHole_iff_of_isMultipartiteTournament hmp).mpr ⟨?_, ?_, ?_, hi_adj, ?_, hli_adj, ?_, ?_⟩⟩
  · intro heq; have := Fin.mk.inj (C.injective heq); omega
  · intro heq; have := Fin.mk.inj (C.injective heq); omega
  · exact indexedCycle_adj_succ C (by omega) (by omega)
      (by rw [show i - 1 + 1 = i by omega, Nat.mod_eq_of_lt (by omega)])
  · exact indexedCycle_adj_succ C (by omega) (by omega)
      (by rw [show t - i - 1 + 1 = t - i by omega, Nat.mod_eq_of_lt (by omega)])
  · exact hpar_eq (by omega) (by omega) (by omega)
  · exact hpar_eq (by omega) (by omega) (by omega)

/-- Any directed walk in a finite multipartite tournament `D` of length at least
`(Set.univ : Set V).ncard` is of Type 1 or Type 2. -/
theorem isWalkTypeOne_or_isWalkTypeTwo_of_length_ge_ncard [Finite V] {ι : Type*} {part : V → ι}
    {D : Digraph V} (hmp : D.IsMultipartiteTournament part) {u v : V}
    {q : TauCeti.ArrowWalk D.AdjHom u v} (hq : (Set.univ : Set V).ncard ≤ q.length) :
    IsWalkTypeOne D q ∨ IsWalkTypeTwo D q := by
  classical
  have hnot_nodup : ¬ q.vertices.Nodup := fun hnodup ↦ by
    have hvlen : q.vertices.length = q.length + 1 := @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ u v q
    have hcard := List.toFinset_card_of_nodup hnodup
    have hle : q.vertices.toFinset.card ≤ (Set.univ : Set V).ncard := by
      rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    omega
  obtain ⟨x₀, -, c, hc, hsub⟩ := exists_closed_subwalk_of_not_nodup q hnot_nodup
  by_cases h3parts : ∃ a ∈ c.vertices, ∃ b ∈ c.vertices, ∃ d ∈ c.vertices,
      part a ≠ part b ∧ part b ≠ part d ∧ part a ≠ part d
  · obtain ⟨v₀, h0, v₁, h1, v₂, h2, ha, hb, hd⟩ :=
      exists_three_cycle_mem_vertices_of_isCycle_three_parts hmp hc h3parts
    exact .inl ((isWalkTypeOne_iff_of_isOriented hmp.isOriented).mpr
      ⟨v₀, hsub v₀ h0, v₁, hsub v₁ h1, v₂, hsub v₂ h2, ha, hb, hd⟩)
  · push Not at h3parts
    let C := indexedCycleOfIsCycle hc
    have hC_mem := indexedCycleOfIsCycle_mem hc
    obtain ⟨a, b, d, e, h4⟩ := exists_fourHole_of_indexedCycle_two_parts hmp
      (three_le_length_of_isCycle_of_isOriented hmp.isOriented hc) C
      fun a b d hab hbd ↦ h3parts _ (hC_mem a) _ (hC_mem b) _ (hC_mem d) hab hbd
    exact .inr ⟨C.vertex a, hsub _ (hC_mem a), C.vertex b, hsub _ (hC_mem b),
      C.vertex d, hsub _ (hC_mem d), C.vertex e, hsub _ (hC_mem e), h4⟩

/-- `Fintype.card` version of walk-type classification: any directed walk of length at least
`Fintype.card V` in a finite multipartite tournament `D` is of Type 1 or Type 2. -/
theorem isWalkTypeOne_or_isWalkTypeTwo_of_length_ge_card [Fintype V] {ι : Type*} {part : V → ι}
    {D : Digraph V} (hmp : D.IsMultipartiteTournament part) {u v : V}
    {q : TauCeti.ArrowWalk D.AdjHom u v} (hq : Fintype.card V ≤ q.length) :
    IsWalkTypeOne D q ∨ IsWalkTypeTwo D q :=
  isWalkTypeOne_or_isWalkTypeTwo_of_length_ge_ncard hmp (by simpa [Set.ncard_univ] using hq)

end DirectedHolesAndWalkTypes

end Papers.arxiv_2012_08147
