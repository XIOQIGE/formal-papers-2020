module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sidhanth Mohanty, Ryan O'Donnell, and
   Pedro Paredes, "The SDP Value for Random Two-Eigenvalue CSPs", lipics-stacs-2020-50, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2020.50. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2020_50.AdditiveProductWitness
public import Papers.lipics_stacs_2020_50.AlonHooryLinial

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balanced Signings, Covering Maps, and Local Neighborhood Isomorphisms (Section E.3)

Formalizes the graph-theoretic covering and signing results of Section E.3 of
Mohanty–O'Donnell–Paredes (STACS 2020):

* `IsBalancedSigning` (**Definition 54**) and `exists_sign_potential_of_balanced` /
  `signedAdjMatrix_eq_conj_of_balanced` (**Lemma 55**): every balanced `{±1}`-signing of an
  undirected graph is diagonally gauge-equivalent to the unsigned graph.
* `liftMove`, `coverMap`, and `coverSign` (**Lemma 56**): explicit covering map from the infinite
  additive product `TreeVertex r c v.1` onto any signed additive lift `I_n = A(H, ξ)`, together
  with the diagonal sign potential conjugating the lifted signed weights to `A_X`.
* `TreeVertex.reverse` and `TreeVertex.castRoot`: path reversal in `TreeVertex` preserving
  `treePathWeight`, `truncatedWitnessFn`, and `coverSign`.
* `IsLBad` (**Definition 57 / Remark 58**), `coverMap_injOn_treeBall_of_not_isLBad`, and
  `instanceAdjMatrix_coverMap_eq`: injectivity and local adjacency isomorphism on `B(root, L)` when
  the distance-`2L` ball in `H.bipartiteGraph` is acyclic.
-/

public section

namespace Papers.lipics_stacs_2020_50

open scoped BigOperators Matrix
open SimpleGraph

/-! ### Balanced signings (Definition 54 and Lemma 55) -/

/-- Product of symmetric `{±1}` edge signs along a walk in a simple graph `G`. -/
def walkSign {V : Type*} {G : SimpleGraph V} (φ : V → V → ℤˣ) :
    ∀ {u v : V}, G.Walk u v → ℤˣ
  | _, _, .nil => 1
  | u, _, .cons (v := v) _ p => φ u v * walkSign φ p

@[simp]
theorem walkSign_nil {V : Type*} {G : SimpleGraph V} (φ : V → V → ℤˣ) (u : V) :
    walkSign φ (SimpleGraph.Walk.nil : G.Walk u u) = 1 := by
  simp only [walkSign]

@[simp]
theorem walkSign_cons {V : Type*} {G : SimpleGraph V} (φ : V → V → ℤˣ)
    {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    walkSign φ (SimpleGraph.Walk.cons h p) = φ u v * walkSign φ p := by
  simp only [walkSign]

theorem walkSign_append {V : Type*} {G : SimpleGraph V} (φ : V → V → ℤˣ)
    {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    walkSign φ (p.append q) = walkSign φ p * walkSign φ q := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih, mul_assoc]

theorem walkSign_reverse {V : Type*} {G : SimpleGraph V} {φ : V → V → ℤˣ}
    (hφ : ∀ u v, φ u v = φ v u) {u v : V} (p : G.Walk u v) :
    walkSign φ p.reverse = walkSign φ p := by
  induction p with
  | nil => simp
  | cons h p ih =>
      rw [SimpleGraph.Walk.reverse_cons, walkSign_append, ih, walkSign_cons, walkSign_nil,
        mul_one, hφ, mul_comm, ← walkSign_cons]

theorem walkSign_copy {V : Type*} {G : SimpleGraph V} (φ : V → V → ℤˣ)
    {u v u' v' : V} (p : G.Walk u v) (hu : u = u') (hv : v = v') :
    walkSign φ (p.copy hu hv) = walkSign φ p := by
  subst hu; subst hv; rfl

/-- **Definition 54**: A symmetric `{±1}`-signing `φ` of `G` is *balanced* if every simple cycle
in `G` has edge-sign product `1`. -/
def IsBalancedSigning {V : Type*} (G : SimpleGraph V) (φ : V → V → ℤˣ) : Prop :=
  (∀ u v, φ u v = φ v u) ∧ ∀ (u : V) (p : G.Walk u u), p.IsCycle → walkSign φ p = 1

private theorem int_units_mul_self (z : ℤˣ) : z * z = 1 := by
  rcases Int.units_eq_one_or z with rfl | rfl <;> rfl

/-- Auxiliary: if a walk `q : G.Walk u v` has a repeated vertex, it splits into a prefix, a
nontrivial closed subwalk at some `w`, and a suffix. -/
private theorem exists_closed_subwalk_of_not_nodup {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (q : G.Walk u v), ¬ q.support.Nodup →
      ∃ (w : V) (p₁ : G.Walk u w) (c : G.Walk w w) (p₂ : G.Walk w v),
        0 < c.length ∧ p₁.length + c.length + p₂.length = q.length ∧
          ∀ φ : V → V → ℤˣ, walkSign φ q = walkSign φ p₁ * walkSign φ c * walkSign φ p₂
  | _, _, .nil, hnd => absurd (by simp) hnd
  | u, v, .cons (v := x) h q, hnd => by
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      by_cases hmem : u ∈ q.support
      · classical
        let c : G.Walk u u := SimpleGraph.Walk.cons h (q.takeUntil u hmem)
        let p₂ : G.Walk u v := q.dropUntil u hmem
        refine ⟨u, SimpleGraph.Walk.nil, c, p₂, by simp [c], ?_, fun φ ↦ ?_⟩
        · have hlen := congr_arg SimpleGraph.Walk.length (q.take_spec hmem)
          rw [SimpleGraph.Walk.length_append] at hlen
          simp only [c, p₂, SimpleGraph.Walk.length_nil, SimpleGraph.Walk.length_cons, zero_add]
          omega
        · have hspec := congr_arg (walkSign φ) (q.take_spec hmem)
          rw [walkSign_append] at hspec
          simp only [c, p₂, walkSign_nil, one_mul, walkSign_cons, mul_assoc, hspec]
      · have hqnd : ¬ q.support.Nodup := fun hq ↦ hnd ⟨hmem, hq⟩
        obtain ⟨w, p₁, c, p₂, hcpos, hlen, hsign⟩ := exists_closed_subwalk_of_not_nodup q hqnd
        refine ⟨w, SimpleGraph.Walk.cons h p₁, c, p₂, hcpos, ?_, fun φ ↦ ?_⟩
        · simp only [SimpleGraph.Walk.length_cons]; omega
        · simp only [walkSign_cons, hsign φ, mul_assoc]

/-- In a balanced signing, *every* closed walk (not just simple cycles) has edge-sign product
`1`. -/
theorem walkSign_eq_one_of_isBalanced {V : Type*} {G : SimpleGraph V} {φ : V → V → ℤˣ}
    (hbal : IsBalancedSigning G φ) :
    ∀ {u : V} (p : G.Walk u u), walkSign φ p = 1 := by
  suffices ∀ n : ℕ, ∀ {u : V} (p : G.Walk u u), p.length = n → walkSign φ p = 1 from
    fun {u} p ↦ this p.length p rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro u p hlen
      cases p with
      | nil => exact walkSign_nil φ u
      | cons h q =>
          rename_i v
          by_cases hnd : q.support.Nodup
          · have hqpath : q.IsPath := SimpleGraph.Walk.IsPath.mk' hnd
            by_cases hlen1 : q.length = 1
            · cases q with
              | nil => simp at hlen1
              | cons h' q' =>
                  cases q' with
                  | nil =>
                      simp only [walkSign_cons, walkSign_nil, mul_one, hbal.1 v u]
                      exact int_units_mul_self _
                  | cons _ _ => simp at hlen1
            · have hqlen_ne0 : q.length ≠ 0 := by
                intro h0
                cases q with
                | nil => exact h.ne rfl
                | cons _ _ => simp at h0
              have hnotmem : s(u, v) ∉ q.edges := by
                intro he
                cases q with
                | nil => exact hqlen_ne0 rfl
                | cons h₁ q₁ =>
                    rename_i w
                    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
                    rcases he with heq | he_in
                    · have hwu : w = u := by
                        rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨huw, _⟩
                        · exact absurd rfl h.ne
                        · exact huw.symm
                      subst hwu
                      cases q₁ with
                      | nil => exact hlen1 rfl
                      | cons h₂ q₂ =>
                          have hw_in : w ∈ (SimpleGraph.Walk.cons h₂ q₂).support :=
                            SimpleGraph.Walk.end_mem_support _
                          rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons] at hnd
                          have hnd1 := (List.nodup_cons.mp hnd).2
                          exact (List.nodup_cons.mp hnd1).1 (by simp)
                    · have hv_in : v ∈ q₁.support :=
                        SimpleGraph.Walk.fst_mem_support_of_mem_edges q₁
                          (by rwa [Sym2.eq_swap])
                      rw [SimpleGraph.Walk.support_cons] at hnd
                      exact (List.nodup_cons.mp hnd).1 hv_in
              have htrail : (SimpleGraph.Walk.cons h q).IsTrail := by
                rw [SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges_cons, List.nodup_cons]
                exact ⟨hnotmem, hqpath.isTrail.edges_nodup⟩
              have hcyc : (SimpleGraph.Walk.cons h q).IsCycle := by
                refine ⟨⟨htrail, fun hnil ↦ by cases hnil⟩, ?_⟩
                simpa [SimpleGraph.Walk.support_cons] using hnd
              exact hbal.2 u (SimpleGraph.Walk.cons h q) hcyc
          · obtain ⟨w, p₁, c, p₂, hcpos, hqlen, hsign⟩ :=
              exists_closed_subwalk_of_not_nodup q hnd
            let p' : G.Walk u u := (SimpleGraph.Walk.cons h p₁).append p₂
            have hclt : c.length < n := by
              rw [← hlen, SimpleGraph.Walk.length_cons]; omega
            have hp'lt : p'.length < n := by
              rw [← hlen, SimpleGraph.Walk.length_cons]
              simp only [p', SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons]
              omega
            have hc1 : walkSign φ c = 1 := ih c.length hclt c rfl
            have hp'1 : walkSign φ p' = 1 := ih p'.length hp'lt p' rfl
            rw [walkSign_cons, hsign φ, hc1, mul_one]
            have hp'sign : walkSign φ p' = φ u v * (walkSign φ p₁ * walkSign φ p₂) := by
              simp only [p', walkSign_append, walkSign_cons, mul_assoc]
            rw [← hp'sign, hp'1]

/-- **Lemma 55**: For any balanced `{±1}`-signing `φ` of a simple graph `G`, there exists a
diagonal sign potential `D : V → ℤˣ` such that `φ u v = D u * D v` on every edge `G.Adj u v`. -/
theorem exists_sign_potential_of_balanced {V : Type*} {G : SimpleGraph V} {φ : V → V → ℤˣ}
    (hbal : IsBalancedSigning G φ) :
    ∃ D : V → ℤˣ, ∀ {u v : V}, G.Adj u v → φ u v = D u * D v := by
  have hreach : ∀ v : V, G.Reachable (G.connectedComponentMk v).out v := by
    intro v
    exact SimpleGraph.ConnectedComponent.eq.mp (Quot.out_eq (G.connectedComponentMk v))
  let pathTo (v : V) : G.Walk (G.connectedComponentMk v).out v :=
    Classical.choice (hreach v)
  refine ⟨fun v ↦ walkSign φ (pathTo v), ?_⟩
  intro u v huv
  have hcomp : G.connectedComponentMk u = G.connectedComponentMk v :=
    SimpleGraph.ConnectedComponent.eq.mpr huv.reachable
  let pv : G.Walk (G.connectedComponentMk u).out v :=
    (pathTo v).copy (congr_arg Quot.out hcomp.symm) rfl
  let loop : G.Walk (G.connectedComponentMk u).out (G.connectedComponentMk u).out :=
    ((pathTo u).append (SimpleGraph.Walk.cons huv SimpleGraph.Walk.nil)).append pv.reverse
  have hloop1 : walkSign φ loop = 1 := walkSign_eq_one_of_isBalanced hbal loop
  have hpv : walkSign φ pv.reverse = walkSign φ (pathTo v) := by
    rw [walkSign_reverse hbal.1, walkSign_copy]
  rw [walkSign_append, walkSign_append, walkSign_cons, walkSign_nil, mul_one, hpv] at hloop1
  have hmul : (walkSign φ (pathTo u) * φ u v * walkSign φ (pathTo v)) *
      (walkSign φ (pathTo u) * walkSign φ (pathTo v)) =
      1 * (walkSign φ (pathTo u) * walkSign φ (pathTo v)) := by
    rw [hloop1]
  rw [one_mul] at hmul
  calc φ u v = φ u v * (walkSign φ (pathTo u) * walkSign φ (pathTo u)) *
          (walkSign φ (pathTo v) * walkSign φ (pathTo v)) := by
        rw [int_units_mul_self, int_units_mul_self, mul_one, mul_one]
    _ = (walkSign φ (pathTo u) * φ u v * walkSign φ (pathTo v)) *
          (walkSign φ (pathTo u) * walkSign φ (pathTo v)) := by
        ac_rfl
    _ = walkSign φ (pathTo u) * walkSign φ (pathTo v) := hmul

/-- **Lemma 55 (matrix form)**: For any finite simple graph `G` with balanced signing `φ` and any
matrix `A` supported on edges of `G`, the signed matrix `A_φ` satisfies `A_φ = D * A * Dᵀ` for a
diagonal `{±1}` matrix `D`. -/
theorem signedAdjMatrix_eq_conj_of_balanced {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {φ : V → V → ℤˣ} (hbal : IsBalancedSigning G φ)
    (A : Matrix V V ℝ) (hsupp : ∀ u v, ¬ G.Adj u v → A u v = 0) :
    ∃ d : V → ℤˣ,
      Matrix.of (fun u v ↦ ((φ u v : ℤ) : ℝ) * A u v) =
        Matrix.diagonal (fun u ↦ ((d u : ℤ) : ℝ)) * A *
          (Matrix.diagonal (fun u ↦ ((d u : ℤ) : ℝ)))ᵀ := by
  obtain ⟨d, hd⟩ := exists_sign_potential_of_balanced hbal
  refine ⟨d, ?_⟩
  ext u v
  rw [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply]
  by_cases hadj : G.Adj u v
  · rw [hd hadj, Units.val_mul, Int.cast_mul]
    ring
  · rw [hsupp u v hadj, mul_zero, mul_zero, zero_mul]

/-! ### Covering map and diagonal sign potential (Lemma 56) -/

/-- One atomic move in the constraint lift `H` from variable vertex `(i, a)` along constraint
group `j` to variable type `i'`: stays incident to the same constraint `(j, H i j a)`. -/
def liftMove {r c n : ℕ} (H : ConstraintLift r c n)
    (u : Fin r × Fin n) (j : Fin c) (i' : Fin r) : Fin r × Fin n :=
  (i', (H i' j).symm (H u.1 j u.2))

@[simp]
theorem liftMove_fst {r c n : ℕ} (H : ConstraintLift r c n)
    (u : Fin r × Fin n) (j : Fin c) (i' : Fin r) :
    (liftMove H u j i').1 = i' := by
  unfold liftMove; rfl

/-- Moving along a constraint group preserves the constraint copy index. -/
theorem liftMove_constraint {r c n : ℕ} (H : ConstraintLift r c n)
    (u : Fin r × Fin n) (j : Fin c) (i' : Fin r) :
    H (liftMove H u j i').1 j (liftMove H u j i').2 = H u.1 j u.2 := by
  simp [liftMove]

@[simp]
theorem liftMove_self {r c n : ℕ} (H : ConstraintLift r c n)
    (u : Fin r × Fin n) (j : Fin c) :
    liftMove H u j u.1 = u := by
  rcases u with ⟨i, a⟩
  simp [liftMove]

@[simp]
theorem liftMove_liftMove {r c n : ℕ} (H : ConstraintLift r c n)
    (u : Fin r × Fin n) (j : Fin c) (i' i'' : Fin r) :
    liftMove H (liftMove H u j i') j i'' = liftMove H u j i'' := by
  simp [liftMove]

/-- Recursive helper computing the covering map along a step list. -/
private def coverMapGo {r c n : ℕ} (H : ConstraintLift r c n)
    (cur : Fin r × Fin n) : List (Fin c × Fin r) → Fin r × Fin n
  | [] => cur
  | (j, i') :: tl => coverMapGo H (liftMove H cur j i') tl

private theorem coverMapGo_append {r c n : ℕ} (H : ConstraintLift r c n)
    (cur : Fin r × Fin n) (l₁ l₂ : List (Fin c × Fin r)) :
    coverMapGo H cur (l₁ ++ l₂) = coverMapGo H (coverMapGo H cur l₁) l₂ := by
  induction l₁ generalizing cur with
  | nil => rfl
  | cons hd tl ih => exact ih (liftMove H cur hd.1 hd.2)

/-- Covering map `π_v : TreeVertex r c v.1 → Fin r × Fin n` sending the root to `v` and
following each nomadic step `(j, i')` via `liftMove H`. (Lemma 56) -/
def coverMap {r c n : ℕ} (H : ConstraintLift r c n) (v : Fin r × Fin n)
    (u : TreeVertex r c v.1) : Fin r × Fin n :=
  coverMapGo H v u.steps

@[simp]
theorem coverMap_root {r c n : ℕ} (H : ConstraintLift r c n) (v : Fin r × Fin n) :
    coverMap H v (TreeVertex.root r c v.1) = v := by
  unfold coverMap
  rw [TreeVertex.root_steps]
  rfl

theorem coverMap_snoc {r c n : ℕ} (H : ConstraintLift r c n) (v : Fin r × Fin n)
    (u : TreeVertex r c v.1) (j : Fin c) (i' : Fin r)
    (hj : u.lastGroup? ≠ some j) (hi : i' ≠ u.varType) :
    coverMap H v (u.snoc j i' hj hi) = liftMove H (coverMap H v u) j i' := by
  unfold coverMap
  rw [TreeVertex.snoc_steps, coverMapGo_append]
  rfl

@[simp]
theorem coverMap_fst {r c n : ℕ} (H : ConstraintLift r c n) (v : Fin r × Fin n)
    (u : TreeVertex r c v.1) :
    (coverMap H v u).1 = u.varType := by
  suffices ∀ d : ℕ, ∀ u : TreeVertex r c v.1, u.depth = d → (coverMap H v u).1 = u.varType from
    this u.depth u rfl
  intro d
  induction d with
  | zero =>
      intro u hu
      rw [TreeVertex.eq_root_iff_depth_zero.mpr hu, coverMap_root, TreeVertex.root_varType]
  | succ d _ =>
      intro u hu
      obtain ⟨j, hj⟩ := u.exists_lastGroup?_of_depth_pos (by omega)
      obtain ⟨hj_par, hi_par, hu_eq⟩ := u.eq_snoc_parent hj
      conv_lhs => rw [hu_eq, coverMap_snoc, liftMove_fst]

/-- The covering map intertwines `TreeVertex.moveInAtom` with `liftMove H`. -/
theorem coverMap_moveInAtom {r c n : ℕ} (H : ConstraintLift r c n) (v : Fin r × Fin n)
    (u : TreeVertex r c v.1) (j : Fin c) (i' : Fin r) :
    coverMap H v (u.moveInAtom j i') = liftMove H (coverMap H v u) j i' := by
  by_cases h1 : i' = u.varType
  · subst h1
    rw [TreeVertex.moveInAtom_self, ← coverMap_fst H v u, liftMove_self]
  · by_cases h2 : u.lastGroup? = some j
    · obtain ⟨hj_par, hi_par, hu_eq⟩ := u.eq_snoc_parent h2
      by_cases h3 : i' = u.parent.varType
      · subst h3
        rw [u.moveInAtom_parent j h2]
        conv_rhs => rw [hu_eq, coverMap_snoc, liftMove_liftMove, TreeVertex.parent_snoc,
          ← coverMap_fst H v u.parent, liftMove_self]
      · rw [u.moveInAtom_sibling j i' h2 h1 h3, coverMap_snoc]
        conv_rhs => rw [hu_eq, coverMap_snoc, liftMove_liftMove]
    · rw [u.moveInAtom_of_ne_lastGroup j i' h2 h1, coverMap_snoc]

/-- Recursive helper computing the cumulative edge-sign potential along a step list. -/
private def coverSignGo {r c n : ℕ} (H : ConstraintLift r c n) (ξ : SignAssignment r c n)
    (cur : Fin r × Fin n) : List (Fin c × Fin r) → ℤˣ
  | [] => 1
  | (j, i') :: tl =>
      ξ (j, H cur.1 j cur.2) cur.1 * ξ (j, H cur.1 j cur.2) i' *
        coverSignGo H ξ (liftMove H cur j i') tl

private theorem coverSignGo_append {r c n : ℕ} (H : ConstraintLift r c n)
    (ξ : SignAssignment r c n) (cur : Fin r × Fin n) (l₁ l₂ : List (Fin c × Fin r)) :
    coverSignGo H ξ cur (l₁ ++ l₂) =
      coverSignGo H ξ cur l₁ * coverSignGo H ξ (coverMapGo H cur l₁) l₂ := by
  induction l₁ generalizing cur with
  | nil => simp [coverSignGo, coverMapGo]
  | cons hd tl ih =>
      simp only [List.cons_append, coverSignGo, coverMapGo, ih (liftMove H cur hd.1 hd.2),
        mul_assoc]

/-- Diagonal sign potential `D_v : TreeVertex r c v.1 → {±1}` pulling back the balanced constraint
signing `ξ` to the infinite additive product `X`. (Lemma 56) -/
def coverSign {r c n : ℕ} (H : ConstraintLift r c n) (ξ : SignAssignment r c n)
    (v : Fin r × Fin n) (u : TreeVertex r c v.1) : ℤˣ :=
  coverSignGo H ξ v u.steps

@[simp]
theorem coverSign_root {r c n : ℕ} (H : ConstraintLift r c n) (ξ : SignAssignment r c n)
    (v : Fin r × Fin n) :
    coverSign H ξ v (TreeVertex.root r c v.1) = 1 := by
  unfold coverSign
  rw [TreeVertex.root_steps]
  rfl

theorem coverSign_snoc {r c n : ℕ} (H : ConstraintLift r c n) (ξ : SignAssignment r c n)
    (v : Fin r × Fin n) (u : TreeVertex r c v.1) (j : Fin c) (i' : Fin r)
    (hj : u.lastGroup? ≠ some j) (hi : i' ≠ u.varType) :
    coverSign H ξ v (u.snoc j i' hj hi) =
      coverSign H ξ v u *
        (ξ (j, H (coverMap H v u).1 j (coverMap H v u).2) u.varType *
         ξ (j, H (coverMap H v u).1 j (coverMap H v u).2) i') := by
  unfold coverSign coverMap
  rw [TreeVertex.snoc_steps, coverSignGo_append]
  simp only [coverSignGo, mul_one]
  rw [show (coverMapGo H v u.steps).1 = u.varType from coverMap_fst H v u]

/-- **Lemma 56 (exact gauge identity)**: For every vertex `u` in `X`, constraint group `j`, and
target type `i'`, `D(u) · D(moveInAtom u j i')` equals the constraint edge sign
`ξ_{(j, b), u.varType} · ξ_{(j, b), i'}` at the lifted constraint `b = H (π u).1 j (π u).2`. -/
theorem coverSign_mul_moveInAtom {r c n : ℕ} (H : ConstraintLift r c n) (ξ : SignAssignment r c n)
    (v : Fin r × Fin n) (u : TreeVertex r c v.1) (j : Fin c) (i' : Fin r) :
    coverSign H ξ v u * coverSign H ξ v (u.moveInAtom j i') =
      ξ (j, H (coverMap H v u).1 j (coverMap H v u).2) u.varType *
      ξ (j, H (coverMap H v u).1 j (coverMap H v u).2) i' := by
  by_cases h1 : i' = u.varType
  · subst h1
    rw [TreeVertex.moveInAtom_self, int_units_mul_self, int_units_mul_self]
  · by_cases h2 : u.lastGroup? = some j
    · obtain ⟨hj_par, hi_par, hu_eq⟩ := u.eq_snoc_parent h2
      have hb_eq : H (coverMap H v u).1 j (coverMap H v u).2 =
          H (coverMap H v u.parent).1 j (coverMap H v u.parent).2 := by
        conv_lhs => rw [hu_eq, coverMap_snoc, liftMove_constraint]
      have hsign_u : coverSign H ξ v u =
          coverSign H ξ v u.parent *
            (ξ (j, H (coverMap H v u.parent).1 j (coverMap H v u.parent).2) u.parent.varType *
             ξ (j, H (coverMap H v u.parent).1 j (coverMap H v u.parent).2) u.varType) := by
        conv_lhs => rw [hu_eq, coverSign_snoc]
      by_cases h3 : i' = u.parent.varType
      · subst h3
        rw [u.moveInAtom_parent j h2, hb_eq, hsign_u]
        set b := H (coverMap H v u.parent).1 j (coverMap H v u.parent).2
        calc coverSign H ξ v u.parent * (ξ (j, b) u.parent.varType * ξ (j, b) u.varType) *
              coverSign H ξ v u.parent
            = (coverSign H ξ v u.parent * coverSign H ξ v u.parent) *
              (ξ (j, b) u.varType * ξ (j, b) u.parent.varType) := by ac_rfl
          _ = ξ (j, b) u.varType * ξ (j, b) u.parent.varType := by
              rw [int_units_mul_self, one_mul]
      · rw [u.moveInAtom_sibling j i' h2 h1 h3, coverSign_snoc, hb_eq, hsign_u]
        set b := H (coverMap H v u.parent).1 j (coverMap H v u.parent).2
        calc coverSign H ξ v u.parent * (ξ (j, b) u.parent.varType * ξ (j, b) u.varType) *
              (coverSign H ξ v u.parent * (ξ (j, b) u.parent.varType * ξ (j, b) i'))
            = (coverSign H ξ v u.parent * coverSign H ξ v u.parent) *
              (ξ (j, b) u.parent.varType * ξ (j, b) u.parent.varType) *
              (ξ (j, b) u.varType * ξ (j, b) i') := by ac_rfl
          _ = ξ (j, b) u.varType * ξ (j, b) i' := by
              rw [int_units_mul_self, int_units_mul_self, one_mul, one_mul]
    · rw [u.moveInAtom_of_ne_lastGroup j i' h2 h1, coverSign_snoc]
      calc coverSign H ξ v u * (coverSign H ξ v u *
              (ξ (j, H (coverMap H v u).1 j (coverMap H v u).2) u.varType *
               ξ (j, H (coverMap H v u).1 j (coverMap H v u).2) i'))
          = (coverSign H ξ v u * coverSign H ξ v u) *
              (ξ (j, H (coverMap H v u).1 j (coverMap H v u).2) u.varType *
               ξ (j, H (coverMap H v u).1 j (coverMap H v u).2) i') := by ac_rfl
        _ = _ := by rw [int_units_mul_self, one_mul]

/-- **Lemma 56 (real weighted form)**: Conjugating the atom weights of `X` by the diagonal sign
potential `coverSign H ξ v` reproduces the exact signed atom weights of `I_n = A(H, ξ)`. -/
theorem coverSign_signedAtomWeight {r c n : ℕ} (A : Fin c → Matrix (Fin r) (Fin r) ℝ)
    (H : ConstraintLift r c n) (ξ : SignAssignment r c n) (v : Fin r × Fin n)
    (u : TreeVertex r c v.1) (j : Fin c) (i' : Fin r) :
    ((coverSign H ξ v u : ℤ) : ℝ) * ((coverSign H ξ v (u.moveInAtom j i') : ℤ) : ℝ) *
        A j u.varType i' =
      signedAtomWeight A ξ j (H (coverMap H v u).1 j (coverMap H v u).2) u.varType i' := by
  rw [signedAtomWeight_eq]
  have h := congr_arg (fun z : ℤˣ ↦ ((z : ℤ) : ℝ)) (coverSign_mul_moveInAtom H ξ v u j i')
  simp only [Units.val_mul, Int.cast_mul] at h
  rw [h]

/-! ### Reversing paths in `TreeVertex` (symmetry of local witnesses) -/

/-- Transport a `TreeVertex` along an equality of root variable types. -/
def TreeVertex.castRoot {r c : ℕ} {i₁ i₂ : Fin r} (h : i₁ = i₂) (u : TreeVertex r c i₁) :
    TreeVertex r c i₂ := by
  subst h; exact u

@[simp]
theorem TreeVertex.castRoot_depth {r c : ℕ} {i₁ i₂ : Fin r} (h : i₁ = i₂)
    (u : TreeVertex r c i₁) :
    (u.castRoot h).depth = u.depth := by
  subst h; rfl

@[simp]
theorem TreeVertex.castRoot_steps {r c : ℕ} {i₁ i₂ : Fin r} (h : i₁ = i₂)
    (u : TreeVertex r c i₁) :
    (u.castRoot h).steps = u.steps := by
  subst h; rfl

theorem truncatedWitnessFn_castRoot {r c : ℕ} {i₁ i₂ : Fin r} (h : i₁ = i₂)
    (A : Fin c → Matrix (Fin r) (Fin r) ℝ) (lam₁ lam₂ s : ℝ) (L : ℕ)
    (u : TreeVertex r c i₁) :
    truncatedWitnessFn A i₂ lam₁ lam₂ s L (u.castRoot h) =
      truncatedWitnessFn A i₁ lam₁ lam₂ s L u := by
  subst h; rfl

private def prevType {r c : ℕ} (i₀ : Fin r) (l : List (Fin c × Fin r)) (t : ℕ) : Fin r :=
  if t = 0 then i₀ else if h2 : t - 1 < l.length then (l[t - 1]'h2).2 else i₀

private def reverseStepsList {r c : ℕ} (i₀ : Fin r) (l : List (Fin c × Fin r)) :
    List (Fin c × Fin r) :=
  List.ofFn fun k : Fin l.length ↦
    ((l[l.length - 1 - k.1]'(by omega)).1, prevType i₀ l (l.length - 1 - k.1))

private theorem reverseStepsList_nil {r c : ℕ} (i₀ : Fin r) :
    reverseStepsList (c := c) i₀ [] = [] := by
  simp [reverseStepsList]

private theorem prevType_append_of_le {r c : ℕ} (i₀ : Fin r) (l : List (Fin c × Fin r))
    (x : Fin c × Fin r) {t : ℕ} (ht : t ≤ l.length) :
    prevType i₀ (l ++ [x]) t = prevType i₀ l t := by
  unfold prevType
  by_cases h0 : t = 0
  · simp [h0]
  · have hlt1 : t - 1 < l.length := by omega
    have hlt2 : t - 1 < (l ++ [x]).length := by simp; omega
    simp only [h0, ↓reduceIte, hlt1, hlt2, ↓reduceDIte]
    rw [List.getElem_append_left hlt1]

private theorem reverseStepsList_append_singleton {r c : ℕ} (i₀ : Fin r)
    (l : List (Fin c × Fin r)) (j : Fin c) (i' : Fin r) :
    reverseStepsList i₀ (l ++ [(j, i')]) =
      (j, prevType i₀ l l.length) :: reverseStepsList i₀ l := by
  refine List.ext_getElem ?_ ?_
  · simp [reverseStepsList]
  · intro k hk1 hk2
    simp only [reverseStepsList, List.getElem_ofFn]
    cases k with
    | zero =>
        simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel, Nat.sub_zero,
          List.getElem_cons_zero]
        refine Prod.ext ?_ ?_
        · rw [List.getElem_append_right (le_refl _)]
          simp
        · exact prevType_append_of_le i₀ l (j, i') (le_refl _)
    | succ k' =>
        simp only [List.length_append, List.length_singleton, List.getElem_cons_succ,
          List.getElem_ofFn]
        have hk' : k' < l.length := by
          simp only [List.length_append, List.length_singleton, reverseStepsList,
            List.length_ofFn] at hk1
          omega
        have hidx : l.length + 1 - 1 - (k' + 1) = l.length - 1 - k' := by omega
        refine Prod.ext ?_ ?_
        · simp only [hidx]
          rw [List.getElem_append_left (by omega)]
        · simp only [hidx]
          exact prevType_append_of_le i₀ l (j, i') (by omega)

private theorem prevType_end_eq_varType {r c : ℕ} {i₀ : Fin r} (u : TreeVertex r c i₀) :
    prevType i₀ u.steps u.steps.length = u.varType := by
  unfold prevType
  by_cases h0 : u.steps.length = 0
  · have hu : u = TreeVertex.root r c i₀ := TreeVertex.eq_root_iff_depth_zero.mpr (by
      rw [TreeVertex.depth_eq_length]; exact h0)
    simp only [h0, ↓reduceIte]
    rw [hu, TreeVertex.root_varType]
  · have hpos : 0 < u.steps.length := Nat.pos_of_ne_zero h0
    have hlt : u.steps.length - 1 < u.steps.length := by omega
    simp only [h0, ↓reduceIte, hlt, ↓reduceDIte]
    have hlast : u.steps.getLast? = some (u.steps[u.steps.length - 1]'hlt) :=
      (getLast?_eq_some_iff_getElem u.steps _).mpr ⟨hpos, rfl⟩
    have hpos' : 0 < u.depth := by rw [TreeVertex.depth_eq_length]; exact hpos
    obtain ⟨j, hj⟩ := u.exists_lastGroup?_of_depth_pos hpos'
    obtain ⟨_, _, hueq⟩ := u.eq_snoc_parent hj
    have hst := congr_arg TreeVertex.steps hueq
    rw [TreeVertex.snoc_steps] at hst
    have hlast' : u.steps.getLast? = some (j, u.varType) := by
      rw [hst, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton]
    have hpair := Option.some.inj (hlast.symm.trans hlast')
    exact congr_arg Prod.snd hpair

/-- Reverse the nomadic path `root → u` to obtain a vertex in `TreeVertex r c u.varType` of the
same depth leading back to `i₀`. -/
def TreeVertex.reverse {r c : ℕ} {i₀ : Fin r} (u : TreeVertex r c i₀) :
    TreeVertex r c u.varType where
  steps := reverseStepsList i₀ u.steps
  nomadic := fun k hk ↦ by
    simp only [reverseStepsList, List.length_ofFn] at hk
    simp only [reverseStepsList, List.getElem_ofFn]
    have h := u.nomadic (u.steps.length - 2 - k) (by omega)
    have h1 : u.steps.length - 2 - k + 1 = u.steps.length - 1 - k := by omega
    have h2 : u.steps.length - 1 - (k + 1) = u.steps.length - 2 - k := by omega
    simp only [h1] at h
    simpa [h2] using h.symm
  ne_prev := fun k hk ↦ by
    simp only [reverseStepsList, List.length_ofFn] at hk
    simp only [reverseStepsList, List.getElem_ofFn]
    split_ifs with hk0
    · subst hk0
      simp only [Nat.sub_zero]
      have hnp := u.ne_prev (u.steps.length - 1) (by omega)
      rw [← prevType_end_eq_varType u]
      have hne0 : u.steps.length ≠ 0 := by omega
      have hlt : u.steps.length - 1 < u.steps.length := by omega
      have hpt : prevType i₀ u.steps u.steps.length = (u.steps[u.steps.length - 1]'hlt).2 := by
        simp [prevType, hne0, hlt]
      rw [hpt]
      unfold prevType
      split_ifs at hnp with h1
      · simp only [h1, ↓reduceIte]
        simpa [h1] using hnp.symm
      · have hlt2 : u.steps.length - 1 - 1 < u.steps.length := by omega
        simp only [h1, ↓reduceIte, hlt2, ↓reduceDIte]
        exact hnp.symm
    · have hnp := u.ne_prev (u.steps.length - 1 - k) (by omega)
      have hpt : prevType i₀ u.steps (u.steps.length - 1 - (k - 1)) =
          (u.steps[u.steps.length - 1 - k]'(by omega)).2 := by
        unfold prevType
        have hne0 : u.steps.length - 1 - (k - 1) ≠ 0 := by omega
        have hlt : u.steps.length - 1 - (k - 1) - 1 < u.steps.length := by omega
        simp only [hne0, ↓reduceIte, hlt, ↓reduceDIte]
        congr 2; omega
      rw [hpt]
      unfold prevType
      split_ifs at hnp with h1
      · simp only [h1, ↓reduceIte]
        simpa [h1] using hnp.symm
      · have hlt2 : u.steps.length - 1 - k - 1 < u.steps.length := by omega
        simp only [h1, ↓reduceIte, hlt2, ↓reduceDIte]
        exact hnp.symm

@[simp]
theorem TreeVertex.reverse_depth {r c : ℕ} {i₀ : Fin r} (u : TreeVertex r c i₀) :
    u.reverse.depth = u.depth := by
  rw [TreeVertex.depth_eq_length, TreeVertex.depth_eq_length]
  simp [TreeVertex.reverse, reverseStepsList]

private theorem coverMapGo_reverseStepsList {r c n : ℕ} (H : ConstraintLift r c n)
    (v : Fin r × Fin n) (l : List (Fin c × Fin r)) :
    coverMapGo H (coverMapGo H v l) (reverseStepsList v.1 l) = v := by
  induction l using List.reverseRecOn with
  | nil => simp [coverMapGo, reverseStepsList_nil]
  | append_singleton l p ih =>
      rcases p with ⟨j, i'⟩
      rw [coverMapGo_append, reverseStepsList_append_singleton]
      simp only [coverMapGo]
      have hfst : (coverMapGo H v l).1 = prevType v.1 l l.length := by
        induction l using List.reverseRecOn with
        | nil => simp [coverMapGo, prevType]
        | append_singleton l' q _ =>
            rw [coverMapGo_append]
            simp only [coverMapGo, liftMove_fst]
            unfold prevType
            simp
      rw [liftMove_liftMove, ← hfst, liftMove_self]
      exact ih

theorem coverMap_reverse {r c n : ℕ} (H : ConstraintLift r c n) (v : Fin r × Fin n)
    (u : TreeVertex r c v.1) :
    coverMap H (coverMap H v u) (u.reverse.castRoot (coverMap_fst H v u).symm) = v := by
  unfold coverMap
  rw [TreeVertex.castRoot_steps]
  exact coverMapGo_reverseStepsList H v u.steps

private theorem coverSignGo_reverseStepsList {r c n : ℕ} (H : ConstraintLift r c n)
    (ξ : SignAssignment r c n) (v : Fin r × Fin n) (l : List (Fin c × Fin r)) :
    coverSignGo H ξ (coverMapGo H v l) (reverseStepsList v.1 l) = coverSignGo H ξ v l := by
  induction l using List.reverseRecOn with
  | nil => simp [coverSignGo, reverseStepsList_nil]
  | append_singleton l p ih =>
      rcases p with ⟨j, i'⟩
      rw [coverMapGo_append, coverSignGo_append, reverseStepsList_append_singleton]
      simp only [coverMapGo, coverSignGo, mul_one]
      have hfst : (coverMapGo H v l).1 = prevType v.1 l l.length := by
        induction l using List.reverseRecOn with
        | nil => simp [coverMapGo, prevType]
        | append_singleton l' q _ =>
            rw [coverMapGo_append]
            simp only [coverMapGo, liftMove_fst]
            unfold prevType; simp
      rw [liftMove_liftMove, ← hfst, liftMove_self, liftMove_constraint, liftMove_fst, ih]
      ac_rfl

theorem coverSign_reverse {r c n : ℕ} (H : ConstraintLift r c n) (ξ : SignAssignment r c n)
    (v : Fin r × Fin n) (u : TreeVertex r c v.1) :
    coverSign H ξ (coverMap H v u) (u.reverse.castRoot (coverMap_fst H v u).symm) =
      coverSign H ξ v u := by
  unfold coverSign
  rw [TreeVertex.castRoot_steps]
  exact coverSignGo_reverseStepsList H ξ v u.steps

private def pathWeightGo {r c : ℕ} (A : Fin c → Matrix (Fin r) (Fin r) ℝ)
    (prev : Fin r) : List (Fin c × Fin r) → ℝ
  | [] => 1
  | (j, next) :: tl => A j prev next * pathWeightGo A next tl

private theorem pathWeightGo_append_singleton {r c : ℕ} (A : Fin c → Matrix (Fin r) (Fin r) ℝ)
    (prev : Fin r) (l : List (Fin c × Fin r)) (j : Fin c) (i' : Fin r) :
    pathWeightGo A prev (l ++ [(j, i')]) =
      pathWeightGo A prev l * A j (prevType prev l l.length) i' := by
  induction l generalizing prev with
  | nil => simp [pathWeightGo, prevType]
  | cons hd tl ih =>
      rcases hd with ⟨j₀, i₁⟩
      simp only [List.cons_append, pathWeightGo, ih i₁, mul_assoc]
      congr 2
      unfold prevType
      cases tl with
      | nil => simp
      | cons a tl' => simp

private theorem treePathWeight_eq_pathWeightGo {r c : ℕ} {i₀ : Fin r}
    (A : Fin c → Matrix (Fin r) (Fin r) ℝ) (u : TreeVertex r c i₀) :
    treePathWeight A u = pathWeightGo A i₀ u.steps := by
  suffices ∀ d : ℕ, ∀ u : TreeVertex r c i₀, u.depth = d →
      treePathWeight A u = pathWeightGo A i₀ u.steps from this u.depth u rfl
  intro d
  induction d with
  | zero =>
      intro u hu
      rw [TreeVertex.eq_root_iff_depth_zero.mpr hu, treePathWeight_root, TreeVertex.root_steps]
      rfl
  | succ d ih =>
      intro u hu
      obtain ⟨j, hj⟩ := u.exists_lastGroup?_of_depth_pos (by omega)
      obtain ⟨hj_par, hi_par, hu_eq⟩ := u.eq_snoc_parent hj
      have hpar_d : u.parent.depth = d := by
        have := congr_arg TreeVertex.depth hu_eq
        rw [TreeVertex.snoc_depth] at this; omega
      conv_lhs => rw [hu_eq, treePathWeight_snoc]
      conv_rhs => rw [hu_eq, TreeVertex.snoc_steps, pathWeightGo_append_singleton]
      rw [ih u.parent hpar_d, prevType_end_eq_varType]

private theorem pathWeightGo_reverseStepsList {r c : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (hA : ∀ j, (A j).IsSymm) (i₀ : Fin r) (l : List (Fin c × Fin r)) :
    pathWeightGo A (prevType i₀ l l.length) (reverseStepsList i₀ l) = pathWeightGo A i₀ l := by
  induction l using List.reverseRecOn with
  | nil => simp [pathWeightGo, reverseStepsList_nil]
  | append_singleton l p ih =>
      rcases p with ⟨j, i'⟩
      rw [pathWeightGo_append_singleton, reverseStepsList_append_singleton]
      have hpt : prevType i₀ (l ++ [(j, i')]) (l ++ [(j, i')]).length = i' := by
        unfold prevType; simp
      rw [hpt, pathWeightGo, ih]
      have hsym : A j i' (prevType i₀ l l.length) = A j (prevType i₀ l l.length) i' := by
        simpa [Matrix.transpose_apply] using
          congr_fun (congr_fun (hA j) (prevType i₀ l l.length)) i'
      rw [hsym, mul_comm]

theorem treePathWeight_reverse {r c : ℕ} {i₀ : Fin r} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (hA : ∀ j, (A j).IsSymm) (u : TreeVertex r c i₀) :
    treePathWeight A u.reverse = treePathWeight A u := by
  rw [treePathWeight_eq_pathWeightGo, treePathWeight_eq_pathWeightGo]
  simp only [TreeVertex.reverse, ← prevType_end_eq_varType u]
  exact pathWeightGo_reverseStepsList hA i₀ u.steps

theorem truncatedWitnessFn_reverse {r c : ℕ} {i₀ : Fin r}
    {A : Fin c → Matrix (Fin r) (Fin r) ℝ} (hA : ∀ j, (A j).IsSymm)
    (lam₁ lam₂ s : ℝ) (L : ℕ) (u : TreeVertex r c i₀) :
    truncatedWitnessFn A u.varType lam₁ lam₂ s L u.reverse =
      truncatedWitnessFn A i₀ lam₁ lam₂ s L u := by
  rw [truncatedWitnessFn_eq, truncatedWitnessFn_eq, TreeVertex.reverse_depth,
    treePathWeight_reverse hA]

/-! ### `L`-bad vertices and local covering isomorphism (Definition 57 / Remark 58) -/

/-- The distance-`d` reachable neighborhood ball in `H.bipartiteGraph`. -/
def bipartiteBall {r c n : ℕ} (H : ConstraintLift r c n)
    (x : ConstraintVertex r c n) (d : ℕ) : Set (ConstraintVertex r c n) :=
  {y | H.bipartiteGraph.Reachable x y ∧ H.bipartiteGraph.dist x y ≤ d}

/-- **Definition 57 / Remark 58**: A variable vertex `v ∈ Fin r × Fin n` is `L`-bad if its
distance-`2L` neighborhood in the bipartite constraint graph `H.bipartiteGraph` contains a cycle. -/
def IsLBad {r c n : ℕ} (H : ConstraintLift r c n) (L : ℕ) (v : Fin r × Fin n) : Prop :=
  ¬ (H.bipartiteGraph.induce (bipartiteBall H (Sum.inl v) (2 * L))).IsAcyclic

/-- Unfolding characterization of `IsLBad`. -/
theorem isLBad_iff {r c n : ℕ} (H : ConstraintLift r c n) (L : ℕ) (v : Fin r × Fin n) :
    IsLBad H L v ↔
      ¬ (H.bipartiteGraph.induce
          {y | H.bipartiteGraph.Reachable (Sum.inl v) y ∧
            H.bipartiteGraph.dist (Sum.inl v) y ≤ 2 * L}).IsAcyclic :=
  Iff.rfl

private theorem isAcyclic_induce_mono {V : Type*} {G : SimpleGraph V} {S₁ S₂ : Set V}
    (hsub : S₁ ⊆ S₂) (hacyc : (G.induce S₂).IsAcyclic) :
    (G.induce S₁).IsAcyclic := by
  intro u c hc
  let f : G.induce S₁ →g G.induce S₂ :=
    ⟨fun x ↦ ⟨x.1, hsub x.2⟩, fun h ↦ h⟩
  have hfinj : Function.Injective f := fun a b hab ↦
    Subtype.ext (congr_arg (fun z : S₂ ↦ z.1) hab)
  exact hacyc (c.map f) (hc.map hfinj)

private theorem dist_triangle_bipartite {r c n : ℕ} {H : ConstraintLift r c n}
    {x y z : ConstraintVertex r c n}
    (hxy : H.bipartiteGraph.Reachable x y) (hyz : H.bipartiteGraph.Reachable y z) :
    H.bipartiteGraph.dist x z ≤ H.bipartiteGraph.dist x y + H.bipartiteGraph.dist y z := by
  obtain ⟨p, hp⟩ := hxy.exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := hyz.exists_walk_length_eq_dist
  calc H.bipartiteGraph.dist x z ≤ (p.append q).length := H.bipartiteGraph.dist_le (p.append q)
    _ = p.length + q.length := SimpleGraph.Walk.length_append p q
    _ = H.bipartiteGraph.dist x y + H.bipartiteGraph.dist y z := by rw [hp, hq]

/-- Monotonicity of `IsLBad` in the radius `L`. -/
theorem isLBad_mono {r c n : ℕ} {H : ConstraintLift r c n} {L₁ L₂ : ℕ}
    (hL : L₁ ≤ L₂) {v : Fin r × Fin n} (hbad : IsLBad H L₁ v) : IsLBad H L₂ v := by
  intro hacyc
  apply hbad
  refine isAcyclic_induce_mono (fun y hy ↦ ?_) hacyc
  unfold bipartiteBall at hy ⊢
  exact ⟨hy.1, le_trans hy.2 (by omega)⟩

/-- If `w` is not `(L₁ + L₂)`-bad and `u` is within distance `2 L₁` of `w` in `H.bipartiteGraph`,
then `u` is not `L₂`-bad. -/
theorem not_isLBad_of_dist_le {r c n : ℕ} {H : ConstraintLift r c n} {L₁ L₂ : ℕ}
    {w u : Fin r × Fin n} (hw : ¬ IsLBad H (L₁ + L₂) w)
    (hreach : H.bipartiteGraph.Reachable (Sum.inl w) (Sum.inl u))
    (hdist : H.bipartiteGraph.dist (Sum.inl w) (Sum.inl u) ≤ 2 * L₁) :
    ¬ IsLBad H L₂ u := by
  unfold IsLBad at hw ⊢
  push Not at hw ⊢
  refine isAcyclic_induce_mono ?_ hw
  intro y hy
  unfold bipartiteBall at hy ⊢
  refine ⟨hreach.trans hy.1, ?_⟩
  have hdu := hy.2
  have htri := dist_triangle_bipartite hreach hy.1
  omega

/-- Every tree vertex `u : TreeVertex r c v.1` yields a length-`2 * u.depth` nonbacktracking walk
in `H.bipartiteGraph` from `Sum.inl v` to `Sum.inl (coverMap H v u)`. -/
def treeToNBWalk {r c n : ℕ} (H : ConstraintLift r c n) (v : Fin r × Fin n)
    (u : TreeVertex r c v.1) : NBWalk H.bipartiteGraph (2 * u.depth) where
  vert := fun m ↦
    if _hm : m.1 % 2 = 0 then
      Sum.inl (coverMapGo H v (u.steps.take (m.1 / 2)))
    else
      let k := m.1 / 2
      have hk : k < u.steps.length := by
        have hlen := u.depth_eq_length; have := m.isLt; omega
      let cur := coverMapGo H v (u.steps.take k)
      let j := (u.steps[k]'hk).1
      Sum.inr (j, H cur.1 j cur.2)
  adj := fun s ↦ by
    have hslt : s.1 < 2 * u.steps.length := by
      have hlen := u.depth_eq_length; have := s.isLt; omega
    by_cases heven : s.1 % 2 = 0
    · have hodd : (s.1 + 1) % 2 ≠ 0 := by omega
      have hdiv : (s.1 + 1) / 2 = s.1 / 2 := by omega
      simp only [Fin.val_castSucc, Fin.val_succ, heven, hodd, ↓reduceDIte, hdiv]
      rfl
    · have heven' : (s.1 + 1) % 2 = 0 := by omega
      have hdiv : (s.1 + 1) / 2 = s.1 / 2 + 1 := by omega
      have hk : s.1 / 2 < u.steps.length := by omega
      simp only [Fin.val_castSucc, Fin.val_succ, heven, heven', ↓reduceDIte, hdiv]
      change H _ _ _ = H _ _ _
      rw [List.take_succ_eq_append_getElem hk, coverMapGo_append]
      simp only [coverMapGo, liftMove_constraint]
  noBacktrack := fun s ↦ by
    have hslt : s.1 + 2 ≤ 2 * u.steps.length := by
      have hlen := u.depth_eq_length; have := s.isLt; omega
    by_cases heven : s.1 % 2 = 0
    · have heven2 : (s.1 + 2) % 2 = 0 := by omega
      have hdiv2 : (s.1 + 2) / 2 = s.1 / 2 + 1 := by omega
      have hk : s.1 / 2 < u.steps.length := by omega
      simp only [heven, heven2, ↓reduceDIte, hdiv2]
      intro heq
      have hinj := Sum.inl.inj heq
      rw [List.take_succ_eq_append_getElem hk, coverMapGo_append] at hinj
      simp only [coverMapGo] at hinj
      have hfst1 : (coverMapGo H v (u.steps.take (s.1 / 2))).1 =
          if s.1 / 2 = 0 then v.1 else (u.steps[s.1 / 2 - 1]'(by omega)).2 := by
        have hgo : ∀ (t : ℕ) (ht : t ≤ u.steps.length),
            (coverMapGo H v (u.steps.take t)).1 =
              if t = 0 then v.1 else (u.steps[t - 1]'(by omega)).2 := by
          intro t ht
          cases t with
          | zero => simp [coverMapGo]
          | succ t' =>
              rw [List.take_succ_eq_append_getElem (by omega), coverMapGo_append]
              simp [coverMapGo, liftMove_fst]
        exact hgo (s.1 / 2) (by omega)
      have hfst2 : (liftMove H (coverMapGo H v (u.steps.take (s.1 / 2)))
          (u.steps[s.1 / 2]'hk).1 (u.steps[s.1 / 2]'hk).2).1 = (u.steps[s.1 / 2]'hk).2 :=
        liftMove_fst _ _ _ _
      have hnp := u.ne_prev (s.1 / 2) hk
      exact hnp (by rw [← hfst2, ← congr_arg Prod.fst hinj, hfst1])
    · have hodd2 : (s.1 + 2) % 2 ≠ 0 := by omega
      have hdiv2 : (s.1 + 2) / 2 = s.1 / 2 + 1 := by omega
      have hk : s.1 / 2 + 1 < u.steps.length := by omega
      simp only [heven, hodd2, ↓reduceDIte, hdiv2]
      intro heq
      have hinj := Sum.inr.inj heq
      exact u.nomadic (s.1 / 2) hk (Prod.mk.inj hinj).1

@[simp]
theorem treeToNBWalk_zero {r c n : ℕ} (H : ConstraintLift r c n) (v : Fin r × Fin n)
    (u : TreeVertex r c v.1) :
    (treeToNBWalk H v u).vert 0 = Sum.inl v := by
  simp [treeToNBWalk, coverMapGo]

@[simp]
theorem treeToNBWalk_last {r c n : ℕ} (H : ConstraintLift r c n) (v : Fin r × Fin n)
    (u : TreeVertex r c v.1) :
    (treeToNBWalk H v u).vert ⟨2 * u.depth, Nat.lt_succ_self _⟩ = Sum.inl (coverMap H v u) := by
  have heven : (2 * u.depth) % 2 = 0 := Nat.mul_mod_right 2 u.depth
  have hdiv : (2 * u.depth) / 2 = u.depth := Nat.mul_div_cancel_left u.depth (by omega)
  dsimp only [treeToNBWalk]
  rw [dite_eq_left_of_eq_true (eq_true heven), hdiv, TreeVertex.depth_eq_length, List.take_length]
  rfl

/-- Any image vertex `coverMap H v u` is at distance `≤ 2 * u.depth` from `Sum.inl v` in
`H.bipartiteGraph`. -/
theorem dist_coverMap_le {r c n : ℕ} (H : ConstraintLift r c n) (v : Fin r × Fin n)
    (u : TreeVertex r c v.1) :
    H.bipartiteGraph.Reachable (Sum.inl v) (Sum.inl (coverMap H v u)) ∧
    H.bipartiteGraph.dist (Sum.inl v) (Sum.inl (coverMap H v u)) ≤ 2 * u.depth := by
  let w := treeToNBWalk H v u
  let hp : H.bipartiteGraph.Walk (Sum.inl v) (Sum.inl (coverMap H v u)) :=
    w.toWalk.copy (treeToNBWalk_zero H v u) (treeToNBWalk_last H v u)
  refine ⟨⟨hp⟩, ?_⟩
  calc H.bipartiteGraph.dist (Sum.inl v) (Sum.inl (coverMap H v u))
      ≤ hp.length := H.bipartiteGraph.dist_le hp
    _ = 2 * u.depth := by simp [hp, NBWalk.toWalk_length]

/-- **Local covering injectivity (Definition 57 / Remark 58)**: If `v` is not `L`-bad, then
`coverMap H v` is injective on `treeBall r c v.1 L`. -/
theorem coverMap_injOn_treeBall_of_not_isLBad {r c n : ℕ} {H : ConstraintLift r c n}
    {L : ℕ} {v : Fin r × Fin n} (hgood : ¬ IsLBad H L v) :
    Set.InjOn (coverMap H v) (treeBall r c v.1 L : Set (TreeVertex r c v.1)) := by
  intro u₁ hu₁ u₂ hu₂ heq
  have hd₁ : u₁.depth ≤ L := mem_treeBall_iff.mp hu₁
  have hd₂ : u₂.depth ≤ L := mem_treeBall_iff.mp hu₂
  have hacyc : (H.bipartiteGraph.induce (bipartiteBall H (Sum.inl v) (2 * L))).IsAcyclic := by
    unfold IsLBad at hgood; push Not at hgood; exact hgood
  have hmem_ball : ∀ (u : TreeVertex r c v.1) (hu : u.depth ≤ L)
      (m : Fin (2 * u.depth + 1)),
      (treeToNBWalk H v u).vert m ∈ bipartiteBall H (Sum.inl v) (2 * L) := by
    intro u hu m
    let sub := (treeToNBWalk H v u).subwalk 0 m.1 (Nat.zero_le _) (by omega)
    let hp : H.bipartiteGraph.Walk (Sum.inl v) ((treeToNBWalk H v u).vert m) :=
      sub.toWalk.copy (by simp [sub, treeToNBWalk_zero]) (by simp [sub])
    refine ⟨⟨hp⟩, ?_⟩
    calc H.bipartiteGraph.dist (Sum.inl v) ((treeToNBWalk H v u).vert m)
        ≤ hp.length := H.bipartiteGraph.dist_le hp
      _ = m.1 := by simp [hp, sub, NBWalk.toWalk_length]
      _ ≤ 2 * L := by omega
  let liftWalk (u : TreeVertex r c v.1) (hu : u.depth ≤ L) :
      NBWalk (H.bipartiteGraph.induce (bipartiteBall H (Sum.inl v) (2 * L))) (2 * u.depth) :=
    { vert := fun m ↦ ⟨(treeToNBWalk H v u).vert m, hmem_ball u hu m⟩
      adj := fun s ↦ (treeToNBWalk H v u).adj s
      noBacktrack := fun s h ↦
        (treeToNBWalk H v u).noBacktrack s (congr_arg Subtype.val h) }
  have h0 : (liftWalk u₁ hd₁).vert 0 = (liftWalk u₂ hd₂).vert 0 :=
    Subtype.ext (by simp [liftWalk, treeToNBWalk_zero])
  have hlast : (liftWalk u₁ hd₁).vert ⟨2 * u₁.depth, Nat.lt_succ_self _⟩ =
      (liftWalk u₂ hd₂).vert ⟨2 * u₂.depth, Nat.lt_succ_self _⟩ :=
    Subtype.ext (by simp [liftWalk, treeToNBWalk_last, heq])
  obtain ⟨hlen, hvert⟩ :=
    nbWalk_unique_of_isAcyclic hacyc (liftWalk u₁ hd₁) (liftWalk u₂ hd₂) h0 hlast
  have hdepth : u₁.depth = u₂.depth := by omega
  have hlen_steps : u₁.steps.length = u₂.steps.length := by
    rwa [← TreeVertex.depth_eq_length, ← TreeVertex.depth_eq_length]
  refine TreeVertex.ext (List.ext_getElem hlen_steps fun k hk₁ hk₂ ↦ ?_)
  have hv_eq : ∀ m : ℕ, (hm1 : m < 2 * u₁.depth + 1) → (hm2 : m < 2 * u₂.depth + 1) →
      (treeToNBWalk H v u₁).vert ⟨m, hm1⟩ = (treeToNBWalk H v u₂).vert ⟨m, hm2⟩ := by
    intro m hm1 hm2
    have hval := hvert m (by omega) (by omega)
    exact congr_arg Subtype.val hval
  have hodd := hv_eq (2 * k + 1) (by rw [TreeVertex.depth_eq_length]; omega)
    (by rw [TreeVertex.depth_eq_length]; omega)
  have heven := hv_eq (2 * k + 2) (by rw [TreeVertex.depth_eq_length]; omega)
    (by rw [TreeVertex.depth_eq_length]; omega)
  have hgrp : (u₁.steps[k]'hk₁).1 = (u₂.steps[k]'hk₂).1 := by
    have h1 : (2 * k + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * k + 1) / 2 = k := by omega
    simp only [treeToNBWalk, h1, ↓reduceDIte, hdiv] at hodd
    exact (Prod.mk.inj (Sum.inr.inj hodd)).1
  have hvt : (u₁.steps[k]'hk₁).2 = (u₂.steps[k]'hk₂).2 := by
    have h1 : (2 * k + 2) % 2 = 0 := by omega
    have hdiv : (2 * k + 2) / 2 = k + 1 := by omega
    simp only [treeToNBWalk, h1, ↓reduceDIte, hdiv] at heven
    have hinj := Sum.inl.inj heven
    rw [List.take_succ_eq_append_getElem hk₁, List.take_succ_eq_append_getElem hk₂,
      coverMapGo_append, coverMapGo_append] at hinj
    simp only [coverMapGo] at hinj
    have := congr_arg Prod.fst hinj
    simpa [liftMove_fst] using this
  exact Prod.ext hgrp hvt

/-- **Local adjacency isomorphism (Definition 57)**: If `w` is not `(L + 1)`-bad, then for every
`u, u' ∈ treeBall r c w.1 L`, `instanceAdjMatrix A H ξ (coverMap H w u) (coverMap H w u')` equals
the single matching gauge-signed tree adjacency entry. -/
theorem instanceAdjMatrix_coverMap_eq {r c n : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    {H : ConstraintLift r c n} (ξ : SignAssignment r c n)
    {L : ℕ} {w : Fin r × Fin n} (hgood : ¬ IsLBad H (L + 1) w)
    {u u' : TreeVertex r c w.1} (hu : u ∈ treeBall r c w.1 L) (hu' : u' ∈ treeBall r c w.1 L) :
    instanceAdjMatrix A H ξ (coverMap H w u) (coverMap H w u') =
      ∑ j : Fin c,
        if u' = u.moveInAtom j u'.varType then
          ((coverSign H ξ w u : ℤ) : ℝ) * ((coverSign H ξ w u' : ℤ) : ℝ) *
            A j u.varType u'.varType
        else 0 := by
  have hinj := coverMap_injOn_treeBall_of_not_isLBad hgood
  have huL : u.depth ≤ L := mem_treeBall_iff.mp hu
  have hu'L : u'.depth ≤ L := mem_treeBall_iff.mp hu'
  have hu'_big : u' ∈ treeBall r c w.1 (L + 1) := mem_treeBall_iff.mpr (by omega)
  rw [instanceAdjMatrix_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hm_big : u.moveInAtom j u'.varType ∈ treeBall r c w.1 (L + 1) := by
    rw [mem_treeBall_iff]
    by_cases h1 : u'.varType = u.varType
    · rw [h1, TreeVertex.moveInAtom_self]; omega
    · by_cases h2 : u.lastGroup? = some j
      · obtain ⟨hj_par, hi_par, hu_eq⟩ := u.eq_snoc_parent h2
        have hpar_d : u.parent.depth + 1 = u.depth := by
          have := congr_arg TreeVertex.depth hu_eq
          rw [TreeVertex.snoc_depth] at this; omega
        by_cases h3 : u'.varType = u.parent.varType
        · rw [h3, u.moveInAtom_parent j h2]; omega
        · rw [u.moveInAtom_sibling j u'.varType h2 h1 h3, TreeVertex.snoc_depth]; omega
      · rw [u.moveInAtom_of_ne_lastGroup j u'.varType h2 h1, TreeVertex.snoc_depth]; omega
  by_cases hH : H (coverMap H w u).1 j (coverMap H w u).2 =
      H (coverMap H w u').1 j (coverMap H w u').2
  · have hcm_eq : coverMap H w u' = coverMap H w (u.moveInAtom j u'.varType) := by
      rw [coverMap_moveInAtom]
      refine Prod.ext (coverMap_fst H w u') ?_
      simp only [liftMove, hH]
      rw [coverMap_fst H w u', Equiv.symm_apply_apply]
    have hu'_eq : u' = u.moveInAtom j u'.varType := hinj hu'_big hm_big hcm_eq
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hH h,
      ite_eq_left_iff.mpr fun h ↦ absurd hu'_eq h, coverMap_fst, coverMap_fst]
    have hstep := coverSign_signedAtomWeight A H ξ w u j u'.varType
    rw [coverMap_fst, ← hu'_eq] at hstep
    exact hstep.symm
  · have hne : u' ≠ u.moveInAtom j u'.varType := by
      intro heq
      apply hH
      conv_rhs => rw [heq, coverMap_moveInAtom, liftMove_constraint]
    simp only [hH, hne, ↓reduceIte]

end Papers.lipics_stacs_2020_50
