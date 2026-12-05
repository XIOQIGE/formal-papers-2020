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

public import Papers.arxiv_2012_08147.DirectedCycleTypes
public import Mathlib.NumberTheory.FrobeniusNumber

/-!
# Modular Walk Pumping in Multipartite Tournaments

This module develops the walk-pumping lemmas of Section 3 of `arXiv:2012.08147v1` (Ji-Hwan Jung,
Suh-Ryung Kim, and Hyesun Yoon, *On competition indices and periods of multipartite tournaments*):

1. **Type 1 walk pumping**:
   `exists_arrowWalk_length_add_three_mul_of_isWalkTypeOne` pumps any Type 1 walk by arbitrary
   multiples of `3`.
2. **Type 2 walk pumping**:
   `exists_arrowWalk_length_add_two_mul_of_isWalkTypeTwo` pumps any Type 2 walk satisfying either
   hypothesis (i) `w ∈ ⋃ i < k, D.sinkLayer i` or hypothesis (ii) `w` lies outside the two partite
   sets of a `4`-hole on the walk by all sufficiently large multiples of `2`.
3. **Frobenius number and mixed Type 1 + Type 2 pumping**:
   `frobeniusNumber_two_three` ($F(2, 3) = 1$),
   `exists_arrowWalk_length_add_of_isWalkTypeOne_and_isWalkTypeTwo` (reaching all sufficiently
   large walk lengths $\ell + m$), and
   `exists_uniform_arrowWalk_length_of_isWalkTypeOne_and_isWalkTypeTwo` (a single threshold `N ≥ 1`
   uniform over all `w ∈ ⋃ i < k, D.sinkLayer i`).

## Main declarations

- `Papers.arxiv_2012_08147.exists_arrowWalk_length_add_three_mul_of_isWalkTypeOne`
- `Papers.arxiv_2012_08147.exists_arrowWalk_length_add_two_mul_of_isWalkTypeTwo`
- `Papers.arxiv_2012_08147.frobeniusNumber_two_three`
- `Papers.arxiv_2012_08147.exists_arrowWalk_length_add_of_isWalkTypeOne_and_isWalkTypeTwo`
- `Papers.arxiv_2012_08147.exists_uniform_arrowWalk_length_of_isWalkTypeOne_and_isWalkTypeTwo`

## Source correspondence

- `main.tex` (`arXiv:2012.08147v1`), Section 3:
  -  (lines 500–511): `exists_arrowWalk_length_add_three_mul_of_isWalkTypeOne`.
  -  (lines 515–574): `exists_arrowWalk_length_add_two_mul_of_isWalkTypeTwo`.
  - Lines 670–676: `frobeniusNumber_two_three`.
  -  (lines 678–725):
    `exists_arrowWalk_length_add_of_isWalkTypeOne_and_isWalkTypeTwo`.
  -  (lines 728–748):
    `exists_uniform_arrowWalk_length_of_isWalkTypeOne_and_isWalkTypeTwo`.

## Source discrepancy

None.
-/

@[expose] public section

open Function Relation

namespace Papers.arxiv_2012_08147

/-! ### Walk Pumping Lemmas and Frobenius Number $F(2, 3) = 1$ -/

section WalkPumping

variable {V : Type*}

/-- **Walk pumping along a Type 1 walk**: if `p` is a `(u, v)`-directed walk of Type 1 of length
`ℓ`, then for every `m : ℕ` there exists a `(u, v)`-directed walk of length `ℓ + 3 * m`. -/
theorem exists_arrowWalk_length_add_three_mul_of_isWalkTypeOne {D : Digraph V} {u v : V}
    {p : TauCeti.ArrowWalk D.AdjHom u v} (hp : IsWalkTypeOne D p) (m : ℕ) :
    ∃ q : TauCeti.ArrowWalk D.AdjHom u v, q.length = p.length + 3 * m := by
  obtain ⟨v₀, hv₀, v₁, -, v₂, -, h01, h12, h20, -⟩ := hp
  obtain ⟨p₁, p₂, hcomp⟩ := @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨D.AdjHom⟩ u v p v₀ hv₀
  let c₃ := cycle3Walk h01 h12 h20
  refine ⟨TauCeti.ArrowWalk.comp (TauCeti.ArrowWalk.comp p₁ (iterClosedWalk c₃ m)) p₂, ?_⟩
  rw [arrowWalk_length_comp, arrowWalk_length_comp, length_iterClosedWalk, cycle3Walk_length,
    show p = TauCeti.ArrowWalk.comp p₁ p₂ from hcomp, arrowWalk_length_comp]
  ring

private lemma adj_of_mem_closed_walk_of_mem_sinkLayer {ι : Type*} {part : V → ι} {D : Digraph V}
    (hmp : D.IsMultipartiteTournament part) {v₀ : V} {c : TauCeti.ArrowWalk D.AdjHom v₀ v₀}
    (hc : 0 < c.length) {x w : V} (hx : x ∈ c.vertices) {i : ℕ} (hw : w ∈ D.sinkLayer i)
    (hne : part x ≠ part w) : D.Adj x w := by
  rcases hmp.adj_or_adj_of_ne_part hne with hxw | hwx
  · exact hxw
  · exfalso
    exact Digraph.adj_notMem_sinkStageVerts_of_mem_sinkLayer hw hwx
      (Digraph.mem_sinkStageVerts_of_mem_closed_walk hc i hx)

/-- Every vertex on a directed `4`-cycle dominates every vertex in `D.sinkLayer i` of a distinct
part in a multipartite tournament. -/
lemma adj_of_four_cycle_of_mem_sinkLayer {ι : Type*} {part : V → ι} {D : Digraph V}
    (hmp : D.IsMultipartiteTournament part) {v₀ v₁ v₂ v₃ w : V}
    (h01 : D.Adj v₀ v₁) (h12 : D.Adj v₁ v₂) (h23 : D.Adj v₂ v₃) (h30 : D.Adj v₃ v₀)
    {i : ℕ} (hw : w ∈ D.sinkLayer i) {x : V}
    (hx : x = v₀ ∨ x = v₁ ∨ x = v₂ ∨ x = v₃) (hne : part x ≠ part w) : D.Adj x w := by
  obtain ⟨m0, m1, m2, m3⟩ := cycle4Walk_mem h01 h12 h23 h30
  have hmem : x ∈ (cycle4Walk h01 h12 h23 h30).vertices := by
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  exact adj_of_mem_closed_walk_of_mem_sinkLayer hmp (by rw [cycle4Walk_length]; omega) hmem hw hne

/-- Every vertex on a directed `3`-cycle dominates every vertex in `D.sinkLayer i` of a distinct
part in a multipartite tournament. -/
lemma adj_of_three_cycle_of_mem_sinkLayer {ι : Type*} {part : V → ι} {D : Digraph V}
    (hmp : D.IsMultipartiteTournament part) {v₀ v₁ v₂ w : V}
    (h01 : D.Adj v₀ v₁) (h12 : D.Adj v₁ v₂) (h20 : D.Adj v₂ v₀)
    {i : ℕ} (hw : w ∈ D.sinkLayer i) {x : V}
    (hx : x = v₀ ∨ x = v₁ ∨ x = v₂) (hne : part x ≠ part w) : D.Adj x w := by
  obtain ⟨m0, m1, m2⟩ := cycle3Walk_mem h01 h12 h20
  have hmem : x ∈ (cycle3Walk h01 h12 h20).vertices := by
    rcases hx with rfl | rfl | rfl <;> assumption
  exact adj_of_mem_closed_walk_of_mem_sinkLayer hmp (by rw [cycle3Walk_length]; omega) hmem hw hne

private lemma exists_last_mem_four_set_split {D : Digraph V} {u z v₀ v₁ v₂ v₃ : V}
    (p : TauCeti.ArrowWalk D.AdjHom u z) (hu : u = v₀ ∨ u = v₁ ∨ u = v₂ ∨ u = v₃) :
    ∃ (h : V) (_ : h = v₀ ∨ h = v₁ ∨ h = v₂ ∨ h = v₃)
      (p₁ : TauCeti.ArrowWalk D.AdjHom u h) (p₂ : TauCeti.ArrowWalk D.AdjHom h z),
      p = TauCeti.ArrowWalk.comp p₁ p₂ ∧
      ∀ w ∈ p₂.vertices.tail, w ≠ v₀ ∧ w ≠ v₁ ∧ w ≠ v₂ ∧ w ≠ v₃ := by
  induction p with
  | nil => exact ⟨u, hu, TauCeti.ArrowWalk.nil u, TauCeti.ArrowWalk.nil u, rfl, by simp⟩
  | @cons x y q e ih =>
    let q' : TauCeti.ArrowWalk D.AdjHom u x := q
    let e' : D.AdjHom x y := e
    let p' : TauCeti.ArrowWalk D.AdjHom u y := TauCeti.ArrowWalk.cons q' e'
    classical
    by_cases hy : y = v₀ ∨ y = v₁ ∨ y = v₂ ∨ y = v₃
    · exact ⟨y, hy, p', TauCeti.ArrowWalk.nil y, rfl, by simp⟩
    · obtain ⟨h, hh, p₁, p₂, hq_eq, htail⟩ := ih
      push Not at hy
      refine ⟨h, hh, p₁, TauCeti.ArrowWalk.cons p₂ e', by rw [hq_eq]; rfl, fun w hw ↦ ?_⟩
      have hne : p₂.vertices ≠ [] := @Quiver.Path.vertices_ne_nil V ⟨D.AdjHom⟩ h x p₂
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
        List.tail_append_of_ne_nil hne, List.mem_append, List.mem_singleton] at hw
      exact hw.elim (htail w) fun hwy ↦ hwy ▸ hy

private lemma isPath_three_step_of_four_cycle {D : Digraph V} (hloop : D.IsLoopless)
    {x₀ x₁ x₂ x₃ : V} (e₁ : D.Adj x₀ x₁) (e₂ : D.Adj x₁ x₂) (e₃ : D.Adj x₂ x₃)
    (e₄ : D.Adj x₃ x₀) (h02 : x₀ ≠ x₂) (h13 : x₁ ≠ x₃) :
    let r_H : TauCeti.ArrowWalk D.AdjHom x₀ x₃ :=
      (((TauCeti.ArrowWalk.nil x₀).cons ⟨e₁⟩).cons ⟨e₂⟩).cons ⟨e₃⟩
    r_H.IsPath ∧ 1 ≤ r_H.length ∧
      ∀ w ∈ r_H.vertices, w = x₀ ∨ w = x₁ ∨ w = x₂ ∨ w = x₃ := by
  let r_H : TauCeti.ArrowWalk D.AdjHom x₀ x₃ :=
    (((TauCeti.ArrowWalk.nil x₀).cons ⟨e₁⟩).cons ⟨e₂⟩).cons ⟨e₃⟩
  have hverts : r_H.vertices = [x₀, x₁, x₂, x₃] := by simp [r_H, List.concat_eq_append]
  refine ⟨?_, Nat.zero_lt_succ 2, fun w hw ↦ ?_⟩
  · rw [TauCeti.ArrowWalk.isPath_def, hverts]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true]
    exact ⟨⟨hloop.ne_of_adj e₁, h02, (hloop.ne_of_adj e₄).symm⟩,
      ⟨hloop.ne_of_adj e₂, h13⟩, hloop.ne_of_adj e₃⟩
  · rw [hverts] at hw; simpa only [List.mem_cons, List.not_mem_nil, or_false] using hw

private lemma exists_three_cycle_from_escape_path {ι : Type*} {part : V → ι}
    {D : Digraph V} (hmp : D.IsMultipartiteTournament part) {v₀ v₁ v₂ v₃ h z hn : V}
    (hp02 : part v₀ = part v₂) (hp13 : part v₁ = part v₃)
    (hz0 : part z ≠ part v₀) (hz1 : part z ≠ part v₁)
    {p₂ : TauCeti.ArrowWalk D.AdjHom h z} (hp₂_path : p₂.IsPath)
    (htail : ∀ w ∈ p₂.vertices.tail, w ≠ v₀ ∧ w ≠ v₁ ∧ w ≠ v₂ ∧ w ≠ v₃)
    (eadj : D.Adj z hn) {r_H : TauCeti.ArrowWalk D.AdjHom hn h}
    (hr_path : r_H.IsPath) (hr_len : 1 ≤ r_H.length)
    (hr_sub : ∀ w ∈ r_H.vertices, w = v₀ ∨ w = v₁ ∨ w = v₂ ∨ w = v₃) :
    ∃ a b c : V,
      (a ∈ p₂.vertices ∨ a = v₀ ∨ a = v₁ ∨ a = v₂ ∨ a = v₃) ∧
      D.Adj a b ∧ D.Adj b c ∧ D.Adj c a := by
  let cyc : TauCeti.ArrowWalk D.AdjHom h h :=
    TauCeti.ArrowWalk.comp (TauCeti.ArrowWalk.cons p₂ ⟨eadj⟩) r_H
  have hcyc_pos : 0 < cyc.length := by
    rw [arrowWalk_length_comp]
    have : (TauCeti.ArrowWalk.cons p₂ ⟨eadj⟩).length = p₂.length + 1 := rfl; omega
  have hcyc_isCycle : cyc.IsCycle := by
    rw [TauCeti.ArrowWalk.isCycle_def]
    refine ⟨hcyc_pos, ?_⟩
    have hv_cons : (TauCeti.ArrowWalk.cons p₂ ⟨eadj⟩).vertices.dropLast = p₂.vertices := by
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
        List.dropLast_append_of_ne_nil (List.cons_ne_nil hn []),
        List.dropLast_singleton, List.append_nil]
    have hv_cyc : cyc.vertices = p₂.vertices ++ r_H.vertices := by
      rw [TauCeti.ArrowWalk.vertices_comp, hv_cons]
    have hp₂_ne : p₂.vertices ≠ [] := @Quiver.Path.vertices_ne_nil V ⟨D.AdjHom⟩ h z p₂
    rw [hv_cyc, List.tail_append_of_ne_nil hp₂_ne, List.nodup_append]
    refine ⟨((TauCeti.ArrowWalk.isPath_def p₂).mp hp₂_path).tail,
      (TauCeti.ArrowWalk.isPath_def r_H).mp hr_path, fun w₁ hw1 w₂ hw2 heq ↦ ?_⟩
    subst heq
    obtain ⟨hne0, hne1, hne2, hne3⟩ := htail w₁ hw1
    rcases hr_sub w₁ hw2 with rfl | rfl | rfl | rfl
    · exact hne0 rfl
    · exact hne1 rfl
    · exact hne2 rfl
    · exact hne3 rfl
  have hcyc_sub : ∀ w ∈ cyc.vertices,
      w ∈ p₂.vertices ∨ w = v₀ ∨ w = v₁ ∨ w = v₂ ∨ w = v₃ := fun w hw ↦ by
    rcases exists_mem_comp_split (TauCeti.ArrowWalk.cons p₂ ⟨eadj⟩) r_H hw with hw1 | hw2
    · rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
        List.mem_singleton] at hw1
      rcases hw1 with hwp2 | hwhn
      · exact .inl hwp2
      · rw [hwhn]; exact .inr (hr_sub hn (@Quiver.Path.start_mem_vertices V ⟨D.AdjHom⟩ hn h r_H))
    · exact .inr (hr_sub w hw2)
  have hz_mem : z ∈ cyc.vertices :=
    mem_comp_left (TauCeti.ArrowWalk.cons p₂ ⟨eadj⟩) r_H
      (mem_cons_left p₂ ⟨eadj⟩ (@Quiver.Path.end_mem_vertices V ⟨D.AdjHom⟩ h z p₂))
  have hr_vlen : 2 ≤ r_H.vertices.length := by
    have hv := @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ hn h r_H
    change r_H.vertices.length = r_H.length + 1 at hv; omega
  let x₀ := r_H.vertices[0]'(by omega)
  let x₁ := r_H.vertices[1]'(by omega)
  have hx₀_adj : D.Adj x₀ x₁ :=
    (List.isChain_iff_getElem.mp (Digraph.isChain_vertices r_H)) 0 (by omega)
  have hpart : ∀ x ∈ r_H.vertices, part x = part v₀ ∨ part x = part v₁ := fun x hx ↦ by
    rcases hr_sub x hx with rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
    · exact .inl hp02.symm
    · exact .inr hp13.symm
  have h3p : ∃ a ∈ cyc.vertices, ∃ b ∈ cyc.vertices, ∃ d ∈ cyc.vertices,
      part a ≠ part b ∧ part b ≠ part d ∧ part a ≠ part d :=
    ⟨z, hz_mem, x₀, mem_comp_right _ r_H (List.getElem_mem _),
      x₁, mem_comp_right _ r_H (List.getElem_mem _),
      (hpart x₀ (List.getElem_mem _)).elim (fun h0 ↦ h0 ▸ hz0) (fun h1 ↦ h1 ▸ hz1),
      hmp.ne_part_of_adj hx₀_adj,
      (hpart x₁ (List.getElem_mem _)).elim (fun h0 ↦ h0 ▸ hz0) (fun h1 ↦ h1 ▸ hz1)⟩
  obtain ⟨a, ha, b, -, c, -, hab, hbc, hca⟩ :=
    exists_three_cycle_mem_vertices_of_isCycle_three_parts hmp hcyc_isCycle h3p
  exact ⟨a, b, c, hcyc_sub a ha, hab, hbc, hca⟩

private lemma exists_three_cycle_on_four_hole_and_walk_to_outside {ι : Type*} {part : V → ι}
    {D : Digraph V} (hmp : D.IsMultipartiteTournament part) {v₀ v₁ v₂ v₃ z : V}
    (h4 : IsFourHole D v₀ v₁ v₂ v₃) (hz0 : part z ≠ part v₀) (hz1 : part z ≠ part v₁)
    (hnot_all : ¬ (D.Adj v₀ z ∧ D.Adj v₁ z ∧ D.Adj v₂ z ∧ D.Adj v₃ z))
    (z₃ : TauCeti.ArrowWalk D.AdjHom v₀ z) :
    ∃ a b c : V,
      (a ∈ z₃.vertices ∨ a = v₀ ∨ a = v₁ ∨ a = v₂ ∨ a = v₃) ∧
      D.Adj a b ∧ D.Adj b c ∧ D.Adj c a := by
  obtain ⟨hne02, hne13, h01, h12, h23, h30, hp02, hp13⟩ :=
    (isFourHole_iff_of_isMultipartiteTournament hmp).mp h4
  have hz2 : part z ≠ part v₂ := hp02 ▸ hz0
  have hz3 : part z ≠ part v₃ := hp13 ▸ hz1
  by_cases hz_all : D.Adj z v₀ ∧ D.Adj z v₁ ∧ D.Adj z v₂ ∧ D.Adj z v₃
  · obtain ⟨hzv0, hzv1, hzv2, hzv3⟩ := hz_all
    obtain ⟨p, hp_path, hp_sub⟩ := z₃.exists_isPath_arrows_subset
    have hp_mem_z₃ : ∀ w ∈ p.vertices, w ∈ z₃.vertices := fun w hw ↦ by
      rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows] at hw
      rcases List.mem_cons.mp hw with rfl | hmap
      · exact @Quiver.Path.start_mem_vertices V ⟨D.AdjHom⟩ w z z₃
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hmap
        rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows]
        exact List.mem_cons_of_mem _ (List.mem_map_of_mem (hp_sub ha))
    obtain ⟨h, hh, p₁, p₂, hp_eq, htail⟩ := exists_last_mem_four_set_split p (.inl rfl)
    have hp₂_path : p₂.IsPath := by have hp' := hp_path; rw [hp_eq] at hp'; exact hp'.of_comp_right
    have lift_res : ∀ {a b c : V},
        ((a ∈ p₂.vertices ∨ a = v₀ ∨ a = v₁ ∨ a = v₂ ∨ a = v₃) ∧
          D.Adj a b ∧ D.Adj b c ∧ D.Adj c a) →
        ∃ a b c : V, (a ∈ z₃.vertices ∨ a = v₀ ∨ a = v₁ ∨ a = v₂ ∨ a = v₃) ∧
          D.Adj a b ∧ D.Adj b c ∧ D.Adj c a :=
      fun ⟨hsrc, hab, hbc, hca⟩ ↦
        ⟨_, _, _, hsrc.imp (fun hw ↦ hp_mem_z₃ _ (hp_eq ▸ mem_comp_right p₁ p₂ hw)) id,
          hab, hbc, hca⟩
    rcases hh with rfl | rfl | rfl | rfl
    · obtain ⟨hp1, hl1, hs1⟩ :=
        isPath_three_step_of_four_cycle hmp.isLoopless h12 h23 h30 h01 hne13 hne02.symm
      obtain ⟨_, _, _, hres⟩ := exists_three_cycle_from_escape_path hmp hp02 hp13 hz0 hz1
        hp₂_path htail hzv1 hp1 hl1 fun w hw ↦ by
          rcases hs1 w hw with rfl | rfl | rfl | rfl
          · exact .inr (.inl rfl)
          · exact .inr (.inr (.inl rfl))
          · exact .inr (.inr (.inr rfl))
          · exact .inl rfl
      exact lift_res hres
    · obtain ⟨hp1, hl1, hs1⟩ :=
        isPath_three_step_of_four_cycle hmp.isLoopless h23 h30 h01 h12 hne02.symm hne13.symm
      obtain ⟨_, _, _, hres⟩ := exists_three_cycle_from_escape_path hmp hp02 hp13 hz0 hz1
        hp₂_path htail hzv2 hp1 hl1 fun w hw ↦ by
          rcases hs1 w hw with rfl | rfl | rfl | rfl
          · exact .inr (.inr (.inl rfl))
          · exact .inr (.inr (.inr rfl))
          · exact .inl rfl
          · exact .inr (.inl rfl)
      exact lift_res hres
    · obtain ⟨hp1, hl1, hs1⟩ :=
        isPath_three_step_of_four_cycle hmp.isLoopless h30 h01 h12 h23 hne13.symm hne02
      obtain ⟨_, _, _, hres⟩ := exists_three_cycle_from_escape_path hmp hp02 hp13 hz0 hz1
        hp₂_path htail hzv3 hp1 hl1 fun w hw ↦ by
          rcases hs1 w hw with rfl | rfl | rfl | rfl
          · exact .inr (.inr (.inr rfl))
          · exact .inl rfl
          · exact .inr (.inl rfl)
          · exact .inr (.inr (.inl rfl))
      exact lift_res hres
    · obtain ⟨hp1, hl1, hs1⟩ :=
        isPath_three_step_of_four_cycle hmp.isLoopless h01 h12 h23 h30 hne02 hne13
      obtain ⟨_, _, _, hres⟩ := exists_three_cycle_from_escape_path hmp hp02 hp13 hz0 hz1
        hp₂_path htail hzv0 hp1 hl1 hs1
      exact lift_res hres
  · by_cases h0 : D.Adj z v₀
    · by_cases h1 : D.Adj z v₁
      · by_cases h2 : D.Adj z v₂
        · have h3 : ¬ D.Adj z v₃ := fun h3 ↦ hz_all ⟨h0, h1, h2, h3⟩
          exact ⟨v₂, v₃, z, .inr (.inr (.inr (.inl rfl))),
            h23, (hmp.adj_or_adj_of_ne_part hz3).resolve_left h3, h2⟩
        · exact ⟨v₁, v₂, z, .inr (.inr (.inl rfl)),
            h12, (hmp.adj_or_adj_of_ne_part hz2).resolve_left h2, h1⟩
      · exact ⟨v₀, v₁, z, .inr (.inl rfl),
          h01, (hmp.adj_or_adj_of_ne_part hz1).resolve_left h1, h0⟩
    · have hv0z := (hmp.adj_or_adj_of_ne_part hz0).resolve_left h0
      by_cases h3 : D.Adj z v₃
      · exact ⟨v₃, v₀, z, .inr (.inr (.inr (.inr rfl))), h30, hv0z, h3⟩
      · have hv3z := (hmp.adj_or_adj_of_ne_part hz3).resolve_left h3
        by_cases h2 : D.Adj z v₂
        · exact ⟨v₂, v₃, z, .inr (.inr (.inr (.inl rfl))), h23, hv3z, h2⟩
        · have hv2z := (hmp.adj_or_adj_of_ne_part hz2).resolve_left h2
          by_cases h1 : D.Adj z v₁
          · exact ⟨v₁, v₂, z, .inr (.inr (.inl rfl)), h12, hv2z, h1⟩
          · exact (hnot_all ⟨hv0z, (hmp.adj_or_adj_of_ne_part hz1).resolve_left h1,
              hv2z, hv3z⟩).elim

private lemma exists_walk_all_lengths_from_four_cycle_to_outside {ι : Type*} {part : V → ι}
    {D : Digraph V} (hmp : D.IsMultipartiteTournament part) {v₀ v₁ v₂ v₃ z : V}
    (h4 : IsFourHole D v₀ v₁ v₂ v₃) (hz0 : part z ≠ part v₀) (hz1 : part z ≠ part v₁)
    (z₃ : TauCeti.ArrowWalk D.AdjHom v₀ z) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ β ≥ B, ∃ q : TauCeti.ArrowWalk D.AdjHom v₀ z, q.length = β := by
  obtain ⟨-, -, h01, h12, h23, h30, hp02, hp13⟩ :=
    (isFourHole_iff_of_isMultipartiteTournament hmp).mp h4
  have hz2 : part z ≠ part v₂ := hp02 ▸ hz0
  have hz3 : part z ≠ part v₃ := hp13 ▸ hz1
  let c₄ := cycle4Walk h01 h12 h23 h30
  by_cases hall_to_z : D.Adj v₀ z ∧ D.Adj v₁ z ∧ D.Adj v₂ z ∧ D.Adj v₃ z
  · obtain ⟨hv0z, hv1z, hv2z, hv3z⟩ := hall_to_z
    refine ⟨1, le_rfl, fun β hβ ↦ ?_⟩
    let k := (β - 1) / 4
    let r := (β - 1) % 4
    have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by dsimp [r]; omega
    rcases hr with hr0 | hr1 | hr2 | hr3
    · refine ⟨(iterClosedWalk c₄ k).cons ⟨hv0z⟩, ?_⟩
      change (iterClosedWalk c₄ k).length + 1 = β
      rw [length_iterClosedWalk, cycle4Walk_length]; dsimp [k]; dsimp [r] at hr0; omega
    · refine ⟨((iterClosedWalk c₄ k).cons ⟨h01⟩).cons ⟨hv1z⟩, ?_⟩
      change (iterClosedWalk c₄ k).length + 1 + 1 = β
      rw [length_iterClosedWalk, cycle4Walk_length]; dsimp [k]; dsimp [r] at hr1; omega
    · refine ⟨(((iterClosedWalk c₄ k).cons ⟨h01⟩).cons ⟨h12⟩).cons ⟨hv2z⟩, ?_⟩
      change (iterClosedWalk c₄ k).length + 1 + 1 + 1 = β
      rw [length_iterClosedWalk, cycle4Walk_length]; dsimp [k]; dsimp [r] at hr2; omega
    · refine ⟨((((iterClosedWalk c₄ k).cons ⟨h01⟩).cons ⟨h12⟩).cons ⟨h23⟩).cons ⟨hv3z⟩, ?_⟩
      change (iterClosedWalk c₄ k).length + 1 + 1 + 1 + 1 = β
      rw [length_iterClosedWalk, cycle4Walk_length]; dsimp [k]; dsimp [r] at hr3; omega
  · have hex_zv : ∃ r : TauCeti.ArrowWalk D.AdjHom z v₀, True := by
      by_cases h0 : D.Adj v₀ z
      · by_cases h1 : D.Adj v₁ z
        · by_cases h2 : D.Adj v₂ z
          · have h3 : ¬ D.Adj v₃ z := fun h3 ↦ hall_to_z ⟨h0, h1, h2, h3⟩
            let e := (hmp.adj_or_adj_of_ne_part hz3).resolve_right h3
            exact ⟨((TauCeti.ArrowWalk.nil z).cons ⟨e⟩).cons ⟨h30⟩, trivial⟩
          · let e := (hmp.adj_or_adj_of_ne_part hz2).resolve_right h2
            exact ⟨(((TauCeti.ArrowWalk.nil z).cons ⟨e⟩).cons ⟨h23⟩).cons ⟨h30⟩, trivial⟩
        · let e := (hmp.adj_or_adj_of_ne_part hz1).resolve_right h1
          exact ⟨((((TauCeti.ArrowWalk.nil z).cons ⟨e⟩).cons ⟨h12⟩).cons ⟨h23⟩).cons ⟨h30⟩,
            trivial⟩
      · exact ⟨(TauCeti.ArrowWalk.nil z).cons ⟨(hmp.adj_or_adj_of_ne_part hz0).resolve_right h0⟩,
          trivial⟩
    obtain ⟨r_walk, -⟩ := hex_zv
    obtain ⟨a, b, c, ha_src, hab, hbc, hca⟩ :=
      exists_three_cycle_on_four_hole_and_walk_to_outside hmp h4 hz0 hz1 hall_to_z z₃
    have hex_v0_a : ∃ (_ : TauCeti.ArrowWalk D.AdjHom v₀ a)
        (_ : TauCeti.ArrowWalk D.AdjHom a v₀), True := by
      rcases ha_src with ha_z3 | ha0 | ha1 | ha2 | ha3
      · obtain ⟨q₁, q₂, _⟩ :=
          @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨D.AdjHom⟩ v₀ z z₃ a ha_z3
        exact ⟨q₁, TauCeti.ArrowWalk.comp q₂ r_walk, trivial⟩
      · subst ha0; exact ⟨TauCeti.ArrowWalk.nil a, TauCeti.ArrowWalk.nil a, trivial⟩
      · subst ha1; exact ⟨(TauCeti.ArrowWalk.nil v₀).cons ⟨h01⟩,
          (((TauCeti.ArrowWalk.nil a).cons ⟨h12⟩).cons ⟨h23⟩).cons ⟨h30⟩, trivial⟩
      · subst ha2; exact ⟨((TauCeti.ArrowWalk.nil v₀).cons ⟨h01⟩).cons ⟨h12⟩,
          ((TauCeti.ArrowWalk.nil a).cons ⟨h23⟩).cons ⟨h30⟩, trivial⟩
      · subst ha3; exact ⟨(((TauCeti.ArrowWalk.nil v₀).cons ⟨h01⟩).cons ⟨h12⟩).cons ⟨h23⟩,
          (TauCeti.ArrowWalk.nil a).cons ⟨h30⟩, trivial⟩
    obtain ⟨p_to_a, p_from_a, -⟩ := hex_v0_a
    let c₃_a := cycle3Walk hab hbc hca
    let L_loop : ℕ := p_to_a.length + p_from_a.length
    refine ⟨L_loop + z₃.length + 6, by omega, fun β hβ ↦ ?_⟩
    let t := β - L_loop - z₃.length
    have hex_rk : ∃ r k : ℕ, 3 * r + 4 * k = t := by
      have hrem : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
      rcases hrem with h0 | h1 | h2 | h3
      · exact ⟨0, t / 4, by omega⟩
      · exact ⟨3, (t - 9) / 4, by omega⟩
      · exact ⟨2, (t - 6) / 4, by omega⟩
      · exact ⟨1, (t - 3) / 4, by omega⟩
    obtain ⟨r, k, hrk⟩ := hex_rk
    let loop_a : TauCeti.ArrowWalk D.AdjHom v₀ v₀ :=
      TauCeti.ArrowWalk.comp (TauCeti.ArrowWalk.comp p_to_a (iterClosedWalk c₃_a r)) p_from_a
    refine ⟨TauCeti.ArrowWalk.comp (TauCeti.ArrowWalk.comp loop_a (iterClosedWalk c₄ k)) z₃, ?_⟩
    rw [arrowWalk_length_comp, arrowWalk_length_comp, arrowWalk_length_comp, arrowWalk_length_comp,
      length_iterClosedWalk, length_iterClosedWalk, cycle3Walk_length, cycle4Walk_length]
    dsimp [L_loop] at hrk hβ ⊢; omega

private lemma parity_length_of_two_parts_walk {ι : Type*} {part : V → ι} {D : Digraph V}
    (hmp : D.IsMultipartiteTournament part) {X Y : ι} {u w : V}
    (hu : part u = X) (p : TauCeti.ArrowWalk D.AdjHom u w)
    (hsub : ∀ z ∈ p.vertices, part z = X ∨ part z = Y) :
    if p.length % 2 = 0 then part w = X else part w = Y := by
  induction p with
  | nil => simp [hu]
  | @cons x y q e ih =>
    let q' : TauCeti.ArrowWalk D.AdjHom u x := q
    let e' : D.AdjHom x y := e
    let p' : TauCeti.ArrowWalk D.AdjHom u y := TauCeti.ArrowWalk.cons q' e'
    have hq_sub : ∀ z ∈ q'.vertices, part z = X ∨ part z = Y :=
      fun z hz ↦ hsub z (mem_cons_left q' e' hz)
    have hy_mem : part y = X ∨ part y = Y :=
      hsub y (by
        rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append]
        exact List.mem_append_right _ (List.mem_singleton_self y))
    have ihq := ih hq_sub
    have hxy : part x ≠ part y := hmp.ne_part_of_adj e'.down
    have hplen : p'.length = q'.length + 1 := rfl
    by_cases hq2 : q'.length % 2 = 0
    · have hp2 : p'.length % 2 ≠ 0 := by omega
      rw [ite_eq_left hq2] at ihq; rw [ite_eq_right hp2]
      exact hy_mem.resolve_left (ihq ▸ hxy.symm)
    · have hp2 : p'.length % 2 = 0 := by omega
      rw [ite_eq_right hq2] at ihq; rw [ite_eq_left hp2]
      exact hy_mem.resolve_right (ihq ▸ hxy.symm)

/-- **Walk pumping along a Type 2 walk**: let `D` be a multipartite tournament and `Z` be a
`(u, w)`-directed walk of Type 2 of length `ℓ` such that either
(i) `w ∈ ⋃ i < k, D.sinkLayer i` (for instance `k = D.sinkElimIndex` when `1 ≤ D.sinkElimIndex`), or
(ii) there exists a directed hole of length `4` on `Z` whose two partite sets do not contain `w`.
Then there exists a positive integer `N ≥ 1` such that for every `m ≥ N`, there is a
`(u, w)`-directed walk of length `ℓ + 2 * m`. -/
theorem exists_arrowWalk_length_add_two_mul_of_isWalkTypeTwo {ι : Type*} {part : V → ι}
    {D : Digraph V} (hmp : D.IsMultipartiteTournament part) {k : ℕ} {u w : V}
    {Z : TauCeti.ArrowWalk D.AdjHom u w} (hZ : IsWalkTypeTwo D Z)
    (hw_cond : (w ∈ ⋃ i < k, D.sinkLayer i) ∨
      (∃ v₀ ∈ Z.vertices, ∃ v₁ ∈ Z.vertices, ∃ v₂ ∈ Z.vertices, ∃ v₃ ∈ Z.vertices,
        IsFourHole D v₀ v₁ v₂ v₃ ∧ part w ≠ part v₀ ∧ part w ≠ part v₁)) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ m ≥ N, ∃ q : TauCeti.ArrowWalk D.AdjHom u w,
      q.length = Z.length + 2 * m := by
  classical
  have hex_H : ∃ v₀ ∈ Z.vertices, ∃ v₁ ∈ Z.vertices, ∃ v₂ ∈ Z.vertices, ∃ v₃ ∈ Z.vertices,
      IsFourHole D v₀ v₁ v₂ v₃ ∧
      ((w ∈ ⋃ i < k, D.sinkLayer i) ∨ (part w ≠ part v₀ ∧ part w ≠ part v₁)) := by
    rcases hw_cond with hw_sink | ⟨v₀, h0, v₁, h1, v₂, h2, v₃, h3, h4, hw0, hw1⟩
    · obtain ⟨v₀, h0, v₁, h1, v₂, h2, v₃, h3, h4⟩ := hZ
      exact ⟨v₀, h0, v₁, h1, v₂, h2, v₃, h3, h4, .inl hw_sink⟩
    · exact ⟨v₀, h0, v₁, h1, v₂, h2, v₃, h3, h4, .inr ⟨hw0, hw1⟩⟩
  obtain ⟨v₀, hv₀, v₁, -, v₂, -, v₃, -, h4, hcond⟩ := hex_H
  obtain ⟨-, -, h01, h12, h23, h30, hp02, hp13⟩ :=
    (isFourHole_iff_of_isMultipartiteTournament hmp).mp h4
  obtain ⟨z₁_r, z₂_r, hZ_eq⟩ :=
    @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨D.AdjHom⟩ u w Z v₀ hv₀
  let Z₁ : TauCeti.ArrowWalk D.AdjHom u v₀ := z₁_r
  let Z₂ : TauCeti.ArrowWalk D.AdjHom v₀ w := z₂_r
  have hZ_len : Z.length = Z₁.length + Z₂.length := by
    rw [show Z = TauCeti.ArrowWalk.comp Z₁ Z₂ from hZ_eq, arrowWalk_length_comp]
  by_cases hout : ∃ z ∈ Z₂.vertices, part z ≠ part v₀ ∧ part z ≠ part v₁
  · obtain ⟨z, hz_mem, hz0, hz1⟩ := hout
    obtain ⟨z₃_r, z₄_r, hZ₂_eq⟩ :=
      @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨D.AdjHom⟩ v₀ w Z₂ z hz_mem
    let Z₃ : TauCeti.ArrowWalk D.AdjHom v₀ z := z₃_r
    let Z₄ : TauCeti.ArrowWalk D.AdjHom z w := z₄_r
    have hZ₂_len : Z₂.length = Z₃.length + Z₄.length := by
      rw [show Z₂ = TauCeti.ArrowWalk.comp Z₃ Z₄ from hZ₂_eq, arrowWalk_length_comp]
    obtain ⟨B, hB1, hB⟩ := exists_walk_all_lengths_from_four_cycle_to_outside hmp h4 hz0 hz1 Z₃
    refine ⟨B + 1, by omega, fun m hm ↦ ?_⟩
    obtain ⟨q_mid, hq_mid⟩ := hB (Z₃.length + 2 * m) (by omega)
    refine ⟨TauCeti.ArrowWalk.comp (TauCeti.ArrowWalk.comp Z₁ q_mid) Z₄, ?_⟩
    rw [arrowWalk_length_comp, arrowWalk_length_comp, hq_mid, hZ_len, hZ₂_len]; omega
  · push Not at hout
    have hZ₂_sub : ∀ z ∈ Z₂.vertices, part z = part v₀ ∨ part z = part v₁ := fun z hz ↦
      or_iff_not_imp_left.mpr (hout z hz)
    have hw_in_XY := hZ₂_sub w (@Quiver.Path.end_mem_vertices V ⟨D.AdjHom⟩ v₀ w Z₂)
    obtain ⟨_, -, hwi⟩ :=
      Set.mem_iUnion₂.mp (hcond.resolve_right fun ⟨hw0, hw1⟩ ↦ hw_in_XY.elim hw0 hw1)
    have hpar_Z₂ := parity_length_of_two_parts_walk hmp rfl Z₂ hZ₂_sub
    have hp01 : part v₀ ≠ part v₁ := hmp.ne_part_of_adj h01
    let c₄ := cycle4Walk h01 h12 h23 h30
    rcases hw_in_XY with hwX | hwY
    · have hZ₂_even : Z₂.length % 2 = 0 := by
        by_contra hodd; rw [ite_eq_right hodd] at hpar_Z₂; exact hp01 (hwX.symm.trans hpar_Z₂)
      have hv1w := adj_of_four_cycle_of_mem_sinkLayer hmp h01 h12 h23 h30 hwi
        (.inr (.inl rfl)) (hwX ▸ hp01.symm)
      have hv3w := adj_of_four_cycle_of_mem_sinkLayer hmp h01 h12 h23 h30 hwi
        (.inr (.inr (.inr rfl))) (by rw [← hp13, hwX]; exact hp01.symm)
      refine ⟨1, le_rfl, fun m hm ↦ ?_⟩
      let S := Z₂.length + 2 * m
      let q_idx := (S - 2) / 4
      by_cases hmod4 : (S - 2) % 4 = 0
      · let tail_w : TauCeti.ArrowWalk D.AdjHom v₀ w :=
          ((iterClosedWalk c₄ q_idx).cons ⟨h01⟩).cons ⟨hv1w⟩
        refine ⟨TauCeti.ArrowWalk.comp Z₁ tail_w, ?_⟩
        rw [arrowWalk_length_comp,
          show tail_w.length = (iterClosedWalk c₄ q_idx).length + 2 from rfl,
          length_iterClosedWalk, cycle4Walk_length, hZ_len]; omega
      · let tail_w : TauCeti.ArrowWalk D.AdjHom v₀ w :=
          ((((iterClosedWalk c₄ q_idx).cons ⟨h01⟩).cons ⟨h12⟩).cons ⟨h23⟩).cons ⟨hv3w⟩
        refine ⟨TauCeti.ArrowWalk.comp Z₁ tail_w, ?_⟩
        rw [arrowWalk_length_comp,
          show tail_w.length = (iterClosedWalk c₄ q_idx).length + 4 from rfl,
          length_iterClosedWalk, cycle4Walk_length, hZ_len]; omega
    · have hZ₂_odd : Z₂.length % 2 = 1 := by
        by_contra hnot1; rw [ite_eq_left (by omega)] at hpar_Z₂; exact hp01 (hpar_Z₂.symm.trans hwY)
      have hv0w := adj_of_four_cycle_of_mem_sinkLayer hmp h01 h12 h23 h30 hwi (.inl rfl)
        (hwY ▸ hp01)
      have hv2w := adj_of_four_cycle_of_mem_sinkLayer hmp h01 h12 h23 h30 hwi
        (.inr (.inr (.inl rfl))) (by rw [← hp02, hwY]; exact hp01)
      refine ⟨1, le_rfl, fun m hm ↦ ?_⟩
      let S := Z₂.length + 2 * m
      let q_idx := (S - 1) / 4
      by_cases hmod4 : (S - 1) % 4 = 0
      · let tail_w : TauCeti.ArrowWalk D.AdjHom v₀ w := (iterClosedWalk c₄ q_idx).cons ⟨hv0w⟩
        refine ⟨TauCeti.ArrowWalk.comp Z₁ tail_w, ?_⟩
        rw [arrowWalk_length_comp,
          show tail_w.length = (iterClosedWalk c₄ q_idx).length + 1 from rfl,
          length_iterClosedWalk, cycle4Walk_length, hZ_len]; omega
      · let tail_w : TauCeti.ArrowWalk D.AdjHom v₀ w :=
          (((iterClosedWalk c₄ q_idx).cons ⟨h01⟩).cons ⟨h12⟩).cons ⟨hv2w⟩
        refine ⟨TauCeti.ArrowWalk.comp Z₁ tail_w, ?_⟩
        rw [arrowWalk_length_comp,
          show tail_w.length = (iterClosedWalk c₄ q_idx).length + 3 from rfl,
          length_iterClosedWalk, cycle4Walk_length, hZ_len]; omega

/-- The Frobenius number of `{2, 3}` is `1` ($F(2, 3) = 1$). -/
theorem frobeniusNumber_two_three : FrobeniusNumber 1 {2, 3} := by
  simpa using frobeniusNumber_pair (m := 2) (n := 3) (by decide) (by decide) (by decide)

private lemma exists_three_two_combination (t : ℕ) :
    ∃ m₁ m₂ : ℕ, 3 * m₁ + 2 * m₂ = t + 2 := by
  by_cases hev : t % 2 = 0
  · exact ⟨0, t / 2 + 1, by omega⟩
  · exact ⟨1, (t - 1) / 2, by omega⟩

/-- From any directed `3`-cycle in a multipartite tournament, at least one vertex lies outside
any two given partite sets `X` and `Y`. -/
lemma exists_mem_three_cycle_not_in_two_parts {ι : Type*} {part : V → ι} {D : Digraph V}
    (hmp : D.IsMultipartiteTournament part) {c₀ c₁ c₂ : V}
    (hc01 : D.Adj c₀ c₁) (hc12 : D.Adj c₁ c₂) (hc20 : D.Adj c₂ c₀) (X Y : ι) :
    ∃ y b d : V, (y = c₀ ∨ y = c₁ ∨ y = c₂) ∧
      D.Adj y b ∧ D.Adj b d ∧ D.Adj d y ∧ part y ≠ X ∧ part y ≠ Y := by
  have hp01 : part c₀ ≠ part c₁ := hmp.ne_part_of_adj hc01
  have hp12 : part c₁ ≠ part c₂ := hmp.ne_part_of_adj hc12
  have hp20 : part c₂ ≠ part c₀ := hmp.ne_part_of_adj hc20
  by_cases h0 : part c₀ ≠ X ∧ part c₀ ≠ Y
  · exact ⟨c₀, c₁, c₂, .inl rfl, hc01, hc12, hc20, h0.1, h0.2⟩
  · by_cases h1 : part c₁ ≠ X ∧ part c₁ ≠ Y
    · exact ⟨c₁, c₂, c₀, .inr (.inl rfl), hc12, hc20, hc01, h1.1, h1.2⟩
    · refine ⟨c₂, c₀, c₁, .inr (.inr rfl), hc20, hc01, hc12, ?_⟩
      by_contra h2
      have h0i : part c₀ = X ∨ part c₀ = Y :=
        or_iff_not_imp_left.mpr fun hx ↦ Classical.not_not.mp fun hy ↦ h0 ⟨hx, hy⟩
      have h1i : part c₁ = X ∨ part c₁ = Y :=
        or_iff_not_imp_left.mpr fun hx ↦ Classical.not_not.mp fun hy ↦ h1 ⟨hx, hy⟩
      have h2i : part c₂ = X ∨ part c₂ = Y :=
        or_iff_not_imp_left.mpr fun hx ↦ Classical.not_not.mp fun hy ↦ h2 ⟨hx, hy⟩
      rcases h0i with h0x | h0y <;> rcases h1i with h1x | h1y
      · exact hp01 (h0x.trans h1x.symm)
      · rcases h2i with h2x | h2y
        · exact hp20 (h2x.trans h0x.symm)
        · exact hp12 (h1y.trans h2y.symm)
      · rcases h2i with h2x | h2y
        · exact hp12 (h1x.trans h2x.symm)
        · exact hp20 (h2y.trans h0y.symm)
      · exact hp01 (h0y.trans h1y.symm)

/-- **Frobenius walk pumping**: let `D` be a multipartite tournament and `Z` be a `(u, w)`-directed
walk of length `ℓ` to `w ∈ ⋃ i < k, D.sinkLayer i` such that `Z` contains both a directed `3`-cycle
and a directed `4`-hole (`IsWalkTypeOne D Z ∧ IsWalkTypeTwo D Z`). Then there exists `N ≥ 1` such
that for every `m ≥ N`, there is a `(u, w)`-directed walk of length `ℓ + m`. -/
theorem exists_arrowWalk_length_add_of_isWalkTypeOne_and_isWalkTypeTwo {ι : Type*} {part : V → ι}
    {D : Digraph V} (hmp : D.IsMultipartiteTournament part) {k : ℕ} {u w : V}
    {Z : TauCeti.ArrowWalk D.AdjHom u w}
    (h1 : IsWalkTypeOne D Z) (h2 : IsWalkTypeTwo D Z)
    (hw : w ∈ ⋃ i < k, D.sinkLayer i) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ m ≥ N, ∃ q : TauCeti.ArrowWalk D.AdjHom u w,
      q.length = Z.length + m := by
  obtain ⟨c₀, hc₀, c₁, hc₁, c₂, hc₂, hc01, hc12, hc20, -⟩ := h1
  obtain ⟨h₀, hh₀, h₁, -, h₂, -, h₃, -, h4⟩ := h2
  obtain ⟨-, -, hh01, hh12, hh23, hh30, -, -⟩ :=
    (isFourHole_iff_of_isMultipartiteTournament hmp).mp h4
  obtain ⟨y, b, d, hy_which, hyb, hbd, hdy, hy0, hy1⟩ :=
    exists_mem_three_cycle_not_in_two_parts hmp hc01 hc12 hc20 (part h₀) (part h₁)
  have hy_mem : y ∈ Z.vertices := by rcases hy_which with rfl | rfl | rfl <;> assumption
  rcases exists_ordered_pair_on_walk Z hy_mem hh₀ with ⟨P₁, P₂, P₃, hZ_eq⟩ | ⟨P₁, P₂, P₃, hZ_eq⟩
  · have hZ_len : Z.length = P₁.length + P₂.length + P₃.length := by
      rw [hZ_eq, arrowWalk_length_comp, arrowWalk_length_comp]
    let c₃ := cycle3Walk hyb hbd hdy
    let c₄ := cycle4Walk hh01 hh12 hh23 hh30
    let Z_tail : TauCeti.ArrowWalk D.AdjHom h₀ w := TauCeti.ArrowWalk.comp c₄ P₃
    obtain ⟨hm0, hm1, hm2, hm3⟩ := cycle4Walk_mem hh01 hh12 hh23 hh30
    have hZ_tail_t2 : IsWalkTypeTwo D Z_tail :=
      ⟨h₀, mem_comp_left c₄ P₃ hm0, h₁, mem_comp_left c₄ P₃ hm1,
       h₂, mem_comp_left c₄ P₃ hm2, h₃, mem_comp_left c₄ P₃ hm3, h4⟩
    obtain ⟨N', -, hN'⟩ :=
      exists_arrowWalk_length_add_two_mul_of_isWalkTypeTwo hmp hZ_tail_t2 (.inl hw)
    refine ⟨2 * N' + 6, by omega, fun m hm ↦ ?_⟩
    obtain ⟨m₁, m₂, hm12⟩ := exists_three_two_combination (m - (2 * N' + 6))
    obtain ⟨Q₂, hQ₂⟩ := hN' (N' + m₂) (by omega)
    let Q₁ := TauCeti.ArrowWalk.comp (TauCeti.ArrowWalk.comp P₁ (iterClosedWalk c₃ m₁)) P₂
    refine ⟨TauCeti.ArrowWalk.comp Q₁ Q₂, ?_⟩
    have hZt_len : Z_tail.length = 4 + P₃.length := by
      rw [arrowWalk_length_comp, cycle4Walk_length]
    rw [arrowWalk_length_comp, arrowWalk_length_comp, arrowWalk_length_comp,
      length_iterClosedWalk, cycle3Walk_length, hQ₂, hZt_len, hZ_len]; omega
  · have hZ_len : Z.length = P₁.length + P₂.length + P₃.length := by
      rw [hZ_eq, arrowWalk_length_comp, arrowWalk_length_comp]
    obtain ⟨B, -, hB⟩ := exists_walk_all_lengths_from_four_cycle_to_outside hmp h4 hy0 hy1 P₂
    refine ⟨B + 1, by omega, fun m hm ↦ ?_⟩
    obtain ⟨q_mid, hq_mid⟩ := hB (P₂.length + m) (by omega)
    refine ⟨TauCeti.ArrowWalk.comp (TauCeti.ArrowWalk.comp P₁ q_mid) P₃, ?_⟩
    rw [arrowWalk_length_comp, arrowWalk_length_comp, hq_mid, hZ_len]; omega

/-- **Uniform walk lengths from Type 1 and Type 2 walks**: let `D` be a finite multipartite
tournament. If for a vertex `u` there exist a `(u, w₁)`-directed walk of Type 1 and a
`(u, w₂)`-directed walk of Type 2, then there exists `N ≥ 1` such that for every
`w ∈ ⋃ i < k, D.sinkLayer i` and every `ℓ ≥ N`, there is a `(u, w)`-directed walk of length `ℓ`. -/
theorem exists_uniform_arrowWalk_length_of_isWalkTypeOne_and_isWalkTypeTwo [Finite V]
    {ι : Type*} {part : V → ι} {D : Digraph V} (hmp : D.IsMultipartiteTournament part)
    {k : ℕ} {u w₁ w₂ : V}
    {Q₁ : TauCeti.ArrowWalk D.AdjHom u w₁} {Q₂ : TauCeti.ArrowWalk D.AdjHom u w₂}
    (hQ₁ : IsWalkTypeOne D Q₁) (hQ₂ : IsWalkTypeTwo D Q₂) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ w ∈ ⋃ i < k, D.sinkLayer i, ∀ ℓ ≥ N,
      ∃ q : TauCeti.ArrowWalk D.AdjHom u w, q.length = ℓ := by
  classical
  have hper_w : ∀ w ∈ ⋃ i < k, D.sinkLayer i,
      ∃ Nw : ℕ, 1 ≤ Nw ∧ ∀ ℓ ≥ Nw, ∃ q : TauCeti.ArrowWalk D.AdjHom u w, q.length = ℓ := by
    intro w hw
    obtain ⟨i_w, -, hwi⟩ := Set.mem_iUnion₂.mp hw
    obtain ⟨c₀, hc₀, c₁, hc₁, c₂, hc₂, hc01, hc12, hc20, -⟩ := hQ₁
    obtain ⟨h₀, hh₀, h₁, -, h₂, -, h₃, -, h4⟩ := hQ₂
    obtain ⟨-, -, hh01, hh12, hh23, hh30, -, -⟩ :=
      (isFourHole_iff_of_isMultipartiteTournament hmp).mp h4
    obtain ⟨x, b, d, hx_which, hxb, hbd, hdx, hx0, _⟩ :=
      exists_mem_three_cycle_not_in_two_parts hmp hc01 hc12 hc20 (part h₀) (part h₁)
    have hx_mem : x ∈ Q₁.vertices := by rcases hx_which with rfl | rfl | rfl <;> assumption
    let c₃_x := cycle3Walk hxb hbd hdx
    let c₄_h := cycle4Walk hh01 hh12 hh23 hh30
    obtain ⟨mcx, mcb, mcd⟩ := cycle3Walk_mem hxb hbd hdx
    obtain ⟨mh0, mh1, mh2, mh3⟩ := cycle4Walk_mem hh01 hh12 hh23 hh30
    rcases hmp.adj_or_adj_of_ne_part hx0 with hxh0 | hh0x
    · have hex_hw : ∃ (_ : TauCeti.ArrowWalk D.AdjHom h₀ w), True := by
        by_cases hwh0 : part h₀ ≠ part w
        · exact ⟨(TauCeti.ArrowWalk.nil h₀).cons
            ⟨adj_of_four_cycle_of_mem_sinkLayer hmp hh01 hh12 hh23 hh30 hwi (.inl rfl) hwh0⟩,
              trivial⟩
        · push Not at hwh0
          exact ⟨((TauCeti.ArrowWalk.nil h₀).cons ⟨hh01⟩).cons
            ⟨adj_of_four_cycle_of_mem_sinkLayer hmp hh01 hh12 hh23 hh30 hwi
              (.inr (.inl rfl)) (hwh0 ▸ (hmp.ne_part_of_adj hh01).symm)⟩, trivial⟩
      obtain ⟨p_h, -⟩ := hex_hw
      obtain ⟨u_to_x, _, _⟩ :=
        @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨D.AdjHom⟩ u w₁ Q₁ x hx_mem
      let left_part := TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.comp u_to_x c₃_x) ⟨hxh0⟩
      let right_part := TauCeti.ArrowWalk.comp c₄_h p_h
      let Zw := TauCeti.ArrowWalk.comp left_part right_part
      have hin_c₃ : ∀ {v : V}, v ∈ c₃_x.vertices → v ∈ Zw.vertices := fun hv ↦
        mem_comp_left left_part right_part (mem_cons_left _ ⟨hxh0⟩ (mem_comp_right u_to_x c₃_x hv))
      have hin_c₄ : ∀ {v : V}, v ∈ c₄_h.vertices → v ∈ Zw.vertices := fun hv ↦
        mem_comp_right left_part right_part (mem_comp_left c₄_h p_h hv)
      obtain ⟨Nw', _, hNw'⟩ := exists_arrowWalk_length_add_of_isWalkTypeOne_and_isWalkTypeTwo hmp
        ((isWalkTypeOne_iff_of_isOriented hmp.isOriented).mpr
          ⟨x, hin_c₃ mcx, b, hin_c₃ mcb, d, hin_c₃ mcd, hxb, hbd, hdx⟩)
        ⟨h₀, hin_c₄ mh0, h₁, hin_c₄ mh1, h₂, hin_c₄ mh2, h₃, hin_c₄ mh3, h4⟩ hw
      refine ⟨Zw.length + Nw', by omega, fun ℓ hℓ ↦ ?_⟩
      obtain ⟨q, hq⟩ := hNw' (ℓ - Zw.length) (by omega); exact ⟨q, by omega⟩
    · have hex_cw : ∃ (_ : TauCeti.ArrowWalk D.AdjHom x w), True := by
        by_cases hwx : part x ≠ part w
        · exact ⟨(TauCeti.ArrowWalk.nil x).cons
            ⟨adj_of_three_cycle_of_mem_sinkLayer hmp hxb hbd hdx hwi (.inl rfl) hwx⟩, trivial⟩
        · push Not at hwx
          exact ⟨((TauCeti.ArrowWalk.nil x).cons ⟨hxb⟩).cons
            ⟨adj_of_three_cycle_of_mem_sinkLayer hmp hxb hbd hdx hwi
              (.inr (.inl rfl)) (hwx ▸ (hmp.ne_part_of_adj hxb).symm)⟩, trivial⟩
      obtain ⟨p_c, -⟩ := hex_cw
      obtain ⟨u_to_h, _, _⟩ :=
        @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨D.AdjHom⟩ u w₂ Q₂ h₀ hh₀
      let left_part := TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.comp u_to_h c₄_h) ⟨hh0x⟩
      let right_part := TauCeti.ArrowWalk.comp c₃_x p_c
      let Zw := TauCeti.ArrowWalk.comp left_part right_part
      have hin_c₄ : ∀ {v : V}, v ∈ c₄_h.vertices → v ∈ Zw.vertices := fun hv ↦
        mem_comp_left left_part right_part (mem_cons_left _ ⟨hh0x⟩ (mem_comp_right u_to_h c₄_h hv))
      have hin_c₃ : ∀ {v : V}, v ∈ c₃_x.vertices → v ∈ Zw.vertices := fun hv ↦
        mem_comp_right left_part right_part (mem_comp_left c₃_x p_c hv)
      obtain ⟨Nw', _, hNw'⟩ := exists_arrowWalk_length_add_of_isWalkTypeOne_and_isWalkTypeTwo hmp
        ((isWalkTypeOne_iff_of_isOriented hmp.isOriented).mpr
          ⟨x, hin_c₃ mcx, b, hin_c₃ mcb, d, hin_c₃ mcd, hxb, hbd, hdx⟩)
        ⟨h₀, hin_c₄ mh0, h₁, hin_c₄ mh1, h₂, hin_c₄ mh2, h₃, hin_c₄ mh3, h4⟩ hw
      refine ⟨Zw.length + Nw', by omega, fun ℓ hℓ ↦ ?_⟩
      obtain ⟨q, hq⟩ := hNw' (ℓ - Zw.length) (by omega); exact ⟨q, by omega⟩
  have _ : Fintype V := Fintype.ofFinite V
  let f : V → ℕ := fun w ↦ if hw : w ∈ ⋃ i < k, D.sinkLayer i then (hper_w w hw).choose else 1
  refine ⟨Finset.univ.sup f + 1, by omega, fun w hw ℓ hℓ ↦ ?_⟩
  have hle : f w ≤ Finset.univ.sup f := Finset.le_sup (Finset.mem_univ w)
  have hfw : f w = (hper_w w hw).choose := dite_eq_left hw
  exact (hper_w w hw).choose_spec.2 ℓ (by omega)

end WalkPumping

end Papers.arxiv_2012_08147
