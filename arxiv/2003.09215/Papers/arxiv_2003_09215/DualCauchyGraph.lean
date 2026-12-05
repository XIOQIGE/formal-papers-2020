module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rui Xiong, "Schur Polynomials through Lindström Gessel Viennot Lemma", arXiv:2003.09215 (v1),
https://arxiv.org/abs/2003.09215v1. Original paper copyright (c) 2020 Rui Xiong, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2003_09215.LatticeGraph

/-!
# Dual Cauchy Digraph, Weights, and Walk Decompositions (`arXiv:2003.09215`)

Formalization of the graph setup for the Dual Cauchy identity in Section 5 (lines 278–288) of
Rui Xiong, *Schur Polynomials through Lindström Gessel Viennot Lemma* (`arXiv:2003.09215v1`,
`SchurPolynomialsThroughLGVLemma.tex`).

## Main declarations

* `dualCauchyDigraph`, `isAcyclic_dualCauchyDigraph`: repaired `(n + m + 1)`-row directed
  acyclic lattice graph with lower east/north arcs (`1 ≤ j ≤ n`), target cut row `j = n + 1`, and
  upper west/south arcs (`n + 2 ≤ j ≤ n + m + 1`).
* `reflUpper`, `dualCauchyWeight`: upper-strip reflection and edge weights (`mainWeight x` below,
  `mainWeight (-y)` via `reflUpper` above).
* `dualCauchyBox`, `dualCauchyCutoffDigraph`, `dcSource`, `dcTarget`, `dcCutoffSource`,
  `dcCutoffTarget`, `dualCauchyCutoffPathWeightSum`: finite cutoff box, sources, targets, and
  path-weight sums.
* `dcLowerWalkEquiv`, `dcUpperWalkEquiv`, `pathWeight_dcLowerWalkEquiv`,
  `pathWeight_dcUpperWalkEquiv`, `areVertexDisjoint_dcLowerWalkEquiv_iff`,
  `areVertexDisjoint_dcUpperWalkEquiv_iff`, `areVertexDisjoint_dcLower_dcUpper`: equivalences
  between lower/upper dual Cauchy walks and `latticeDigraph` walks, preserving weights and
  vertex-disjointness.

## Formalization Notes

* In `SchurPolynomialsThroughLGVLemma.tex` (`arXiv:2003.09215v1`),
  lines 280–287 define `V = {1, …, m + n} × {1, …, m + n - 1}` with lower sources
  `(1, 1), …, (1, n)`, upper sources `(m + n, n), …, (m + n, m + n - 1)`, and targets
  `(1, n), …, (m + n, n)` — colliding at both `(1, n)` and `(m + n, n)`, omitting rows above
  `y = n` when `m ≤ 1`, and orienting upper arcs `(i, j) → (i + 1, j)` / `(i, j + 1)` away from
  row `y = n` rather than `(i - 1, j)` / `(i, j - 1)` down to cut row `n + 1` in an
  `(n + m + 1)`-row grid.
-/

public section

namespace Papers.arxiv_2003_09215

open Finset

/-! ### Repaired `(n + m + 1)`-row digraph, reflection, and cutoff box -/

section DualCauchyDigraph

/-- Repaired `(n + m + 1)`-row directed graph for the dual Cauchy identity (`lines 278–288`):
* for `1 ≤ j ≤ n`: horizontal east arcs `(i, j) → (i + 1, j)` and vertical north arcs
  `(i, j) → (i, j + 1)` up to the cut row `j = n + 1`;
* for `n + 2 ≤ j ≤ n + m + 1`: horizontal west arcs `(i, j) → (i - 1, j)` and vertical south arcs
  `(i, j) → (i, j - 1)` down to the cut row `j = n + 1`. -/
@[expose] def dualCauchyDigraph (n m : ℕ) : Digraph (ℤ × ℤ) where
  Adj u v :=
    (1 ≤ u.2 ∧ u.2 ≤ n ∧ ((v.1 = u.1 + 1 ∧ v.2 = u.2) ∨ (v.1 = u.1 ∧ v.2 = u.2 + 1))) ∨
    ((n : ℤ) + 2 ≤ u.2 ∧ u.2 ≤ (n : ℤ) + m + 1 ∧
      ((v.1 = u.1 - 1 ∧ v.2 = u.2) ∨ (v.1 = u.1 ∧ v.2 = u.2 - 1)))

theorem dualCauchyDigraph_def (n m : ℕ) :
    dualCauchyDigraph n m =
      ⟨fun u v ↦
        (1 ≤ u.2 ∧ u.2 ≤ n ∧ ((v.1 = u.1 + 1 ∧ v.2 = u.2) ∨ (v.1 = u.1 ∧ v.2 = u.2 + 1))) ∨
        ((n : ℤ) + 2 ≤ u.2 ∧ u.2 ≤ (n : ℤ) + m + 1 ∧
          ((v.1 = u.1 - 1 ∧ v.2 = u.2) ∨ (v.1 = u.1 ∧ v.2 = u.2 - 1)))⟩ := rfl

@[simp, grind =]
theorem dualCauchyDigraph_adj (n m : ℕ) (u v : ℤ × ℤ) :
    (dualCauchyDigraph n m).Adj u v ↔
      (1 ≤ u.2 ∧ u.2 ≤ n ∧ ((v.1 = u.1 + 1 ∧ v.2 = u.2) ∨ (v.1 = u.1 ∧ v.2 = u.2 + 1))) ∨
      ((n : ℤ) + 2 ≤ u.2 ∧ u.2 ≤ (n : ℤ) + m + 1 ∧
        ((v.1 = u.1 - 1 ∧ v.2 = u.2) ∨ (v.1 = u.1 ∧ v.2 = u.2 - 1))) := .rfl

/-- `dualCauchyDigraph n m` is acyclic: on rows `1 ≤ j ≤ n`, `i + j` strictly increases; on rows
`n + 2 ≤ j ≤ n + m + 1`, `-i - j` strictly increases; and no edge leaves row `j = n + 1`. -/
theorem isAcyclic_dualCauchyDigraph (n m : ℕ) : (dualCauchyDigraph n m).IsAcyclic := by
  have hadj_imp : ∀ {u v : ℤ × ℤ}, (dualCauchyDigraph n m).Adj u v →
      (u.2 ≤ n ∧ v.2 ≤ (n : ℤ) + 1 ∧ (u.1 + u.2 < v.1 + v.2 ∨ v.2 = (n : ℤ) + 1)) ∨
      ((n : ℤ) + 2 ≤ u.2 ∧ (n : ℤ) + 1 ≤ v.2 ∧
        (-u.1 - u.2 < -v.1 - v.2 ∨ v.2 = (n : ℤ) + 1)) := by
    intro u v h
    rcases (dualCauchyDigraph_adj n m u v).mp h with
      ⟨_, h2, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩ | ⟨h2, _, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩ <;> omega
  have hlt : ∀ {u v : ℤ × ℤ}, Relation.TransGen (dualCauchyDigraph n m).Adj u v →
      (u.2 ≤ n ∧ v.2 ≤ (n : ℤ) + 1 ∧ (u.1 + u.2 < v.1 + v.2 ∨ v.2 = (n : ℤ) + 1)) ∨
      ((n : ℤ) + 2 ≤ u.2 ∧ (n : ℤ) + 1 ≤ v.2 ∧
        (-u.1 - u.2 < -v.1 - v.2 ∨ v.2 = (n : ℤ) + 1)) := by
    intro u v huv
    induction huv with
    | single h => exact hadj_imp h
    | tail _ h ih =>
      rcases ih with ⟨hu, hm, h1⟩ | ⟨hu, hm, h1⟩ <;>
        rcases hadj_imp h with ⟨hm', hv, h2⟩ | ⟨hm', hv, h2⟩ <;> omega
  intro u hu
  rcases hlt hu with ⟨h1, _, h2 | h2⟩ | ⟨h1, _, h2 | h2⟩ <;> omega

/-- Coordinate reflection `(u₁, u₂) ↦ (m + n + 1 - u₁, n + m + 2 - u₂)` mapping the upper strip
`[1, m + n] × [n + 2, n + m + 1]` onto `[1, m + n] × [1, m]`. -/
@[expose] def reflUpper (n m : ℕ) (u : ℤ × ℤ) : ℤ × ℤ :=
  ((m : ℤ) + n + 1 - u.1, (n : ℤ) + m + 2 - u.2)

@[simp, grind =]
theorem reflUpper_apply (n m : ℕ) (u : ℤ × ℤ) :
    reflUpper n m u = ((m : ℤ) + n + 1 - u.1, (n : ℤ) + m + 2 - u.2) := rfl

@[grind =]
theorem reflUpper_reflUpper (n m : ℕ) (u : ℤ × ℤ) :
    reflUpper n m (reflUpper n m u) = u := by
  ext <;> simp [reflUpper]

/-- Edge weight on `dualCauchyDigraph n m`: `mainWeight x` on rows `u.2 ≤ n`, `mainWeight (-y)`
along `reflUpper n m` on rows `n + 2 ≤ u.2`, and `1` elsewhere. -/
@[expose] def dualCauchyWeight {R : Type*} [Ring R] (n m : ℕ) (x y : ℤ → R) (u v : ℤ × ℤ) : R :=
  if u.2 ≤ n then mainWeight x u v
  else if (n : ℤ) + 2 ≤ u.2 then mainWeight (-y) (reflUpper n m u) (reflUpper n m v)
  else 1

theorem dualCauchyWeight_def {R : Type*} [Ring R] (n m : ℕ) (x y : ℤ → R) (u v : ℤ × ℤ) :
    dualCauchyWeight n m x y u v =
      if u.2 ≤ n then mainWeight x u v
      else if (n : ℤ) + 2 ≤ u.2 then mainWeight (-y) (reflUpper n m u) (reflUpper n m v)
      else 1 := rfl

@[simp, grind =]
theorem dualCauchyWeight_lower {R : Type*} [Ring R] (n m : ℕ) (x y : ℤ → R) {u v : ℤ × ℤ}
    (hu : u.2 ≤ n) : dualCauchyWeight n m x y u v = mainWeight x u v := by
  simp [dualCauchyWeight_def, hu]

@[simp, grind =]
theorem dualCauchyWeight_upper {R : Type*} [Ring R] (n m : ℕ) (x y : ℤ → R) {u v : ℤ × ℤ}
    (hu : (n : ℤ) + 2 ≤ u.2) :
    dualCauchyWeight n m x y u v = mainWeight (-y) (reflUpper n m u) (reflUpper n m v) := by
  rw [dualCauchyWeight_def, ite_eq_right_iff.mpr (fun h ↦ absurd hu (by omega)),
    ite_eq_left_iff.mpr (fun h ↦ absurd hu h)]

/-- Finite grid `[1, m + n] × [1, n + m + 1]` containing all dual Cauchy walks. -/
@[expose] def dualCauchyBox (n m : ℕ) : Finset (ℤ × ℤ) :=
  latticeBox (1, 1) ((m : ℤ) + n, (n : ℤ) + m + 1)

theorem dualCauchyBox_def (n m : ℕ) :
    dualCauchyBox n m = latticeBox (1, 1) ((m : ℤ) + n, (n : ℤ) + m + 1) := rfl

@[simp, grind =]
theorem mem_dualCauchyBox {n m : ℕ} {z : ℤ × ℤ} :
    z ∈ dualCauchyBox n m ↔
      1 ≤ z.1 ∧ z.1 ≤ (m : ℤ) + n ∧ 1 ≤ z.2 ∧ z.2 ≤ (n : ℤ) + m + 1 := by
  simp [dualCauchyBox_def, mem_latticeBox]

/-- Induced finite digraph of `dualCauchyDigraph n m` on `dualCauchyBox n m`. -/
@[expose] def dualCauchyCutoffDigraph (n m : ℕ) : Digraph ↥(dualCauchyBox n m : Set (ℤ × ℤ)) :=
  (dualCauchyDigraph n m).induce (dualCauchyBox n m : Set (ℤ × ℤ))

theorem dualCauchyCutoffDigraph_def (n m : ℕ) :
    dualCauchyCutoffDigraph n m =
      (dualCauchyDigraph n m).induce (dualCauchyBox n m : Set (ℤ × ℤ)) := rfl

@[simp, grind =]
theorem dualCauchyCutoffDigraph_adj (n m : ℕ)
    (u v : ↥(dualCauchyBox n m : Set (ℤ × ℤ))) :
    (dualCauchyCutoffDigraph n m).Adj u v ↔ (dualCauchyDigraph n m).Adj u.1 v.1 :=
  Digraph.induce_adj

theorem isAcyclic_dualCauchyCutoffDigraph (n m : ℕ) :
    (dualCauchyCutoffDigraph n m).IsAcyclic :=
  (isAcyclic_dualCauchyDigraph n m).induce (dualCauchyBox n m : Set (ℤ × ℤ))

/-- Source vertices `a_i = (1, i + 1)` (`i : Fin n`) and `b_j = (m + n, n + m + 1 - j)`
(`j : Fin m`) in the repaired `(n + m + 1)`-row lattice graph. -/
@[expose] def dcSource (n m : ℕ) : Fin n ⊕ Fin m → ℤ × ℤ
  | .inl i => (1, (i : ℤ) + 1)
  | .inr j => ((m : ℤ) + n, (n : ℤ) + m + 1 - j)

@[simp, grind =]
theorem dcSource_inl (n m : ℕ) (i : Fin n) :
    dcSource n m (.inl i) = (1, (i : ℤ) + 1) := rfl

@[simp, grind =]
theorem dcSource_inr (n m : ℕ) (j : Fin m) :
    dcSource n m (.inr j) = ((m : ℤ) + n, (n : ℤ) + m + 1 - j) := rfl

/-- Target cut vertices `c_r = (m + n - idx r, n + 1)` (`r : Fin n ⊕ Fin m`) along `y = n + 1`. -/
@[expose] def dcTarget (n m : ℕ) (r : Fin n ⊕ Fin m) : ℤ × ℤ :=
  ((m : ℤ) + n - (finSumFinEquiv r : ℕ), (n : ℤ) + 1)

theorem dcTarget_def (n m : ℕ) (r : Fin n ⊕ Fin m) :
    dcTarget n m r = ((m : ℤ) + n - (finSumFinEquiv r : ℕ), (n : ℤ) + 1) := rfl

theorem dcSource_mem_box {n m : ℕ} (c : Fin n ⊕ Fin m) :
    dcSource n m c ∈ dualCauchyBox n m := by
  rw [mem_dualCauchyBox]
  cases c with
  | inl i => have hi := i.isLt; rw [dcSource_inl]; omega
  | inr j => have hj := j.isLt; rw [dcSource_inr]; omega

theorem dcTarget_mem_box {n m : ℕ} (r : Fin n ⊕ Fin m) :
    dcTarget n m r ∈ dualCauchyBox n m := by
  rw [mem_dualCauchyBox]
  have hr := (finSumFinEquiv r).isLt
  rw [dcTarget_def]
  omega

theorem dcTarget_injective {n m : ℕ} : Function.Injective (dcTarget n m) := by
  intro r₁ r₂ h
  have h1 := congrArg Prod.fst h
  rw [dcTarget_def, dcTarget_def] at h1
  exact finSumFinEquiv.injective (Fin.ext (by omega))

/-- Source vertex `dcSource n m c` inside `dualCauchyBox n m`. -/
@[expose] def dcCutoffSource (n m : ℕ) (c : Fin n ⊕ Fin m) :
    ↥(dualCauchyBox n m : Set (ℤ × ℤ)) :=
  ⟨dcSource n m c, dcSource_mem_box c⟩

@[simp, grind =]
theorem dcCutoffSource_coe (n m : ℕ) (c : Fin n ⊕ Fin m) :
    (dcCutoffSource n m c).1 = dcSource n m c := rfl

/-- Target vertex `dcTarget n m r` inside `dualCauchyBox n m`. -/
@[expose] def dcCutoffTarget (n m : ℕ) (r : Fin n ⊕ Fin m) :
    ↥(dualCauchyBox n m : Set (ℤ × ℤ)) :=
  ⟨dcTarget n m r, dcTarget_mem_box r⟩

@[simp, grind =]
theorem dcCutoffTarget_coe (n m : ℕ) (r : Fin n ⊕ Fin m) :
    (dcCutoffTarget n m r).1 = dcTarget n m r := rfl

/-- Total path weight in `dualCauchyCutoffDigraph n m` under `dualCauchyWeight n m x y`. -/
@[expose] noncomputable def dualCauchyCutoffPathWeightSum {R : Type*} [CommRing R] (n m : ℕ)
    (x y : ℤ → R) (u v : ↥(dualCauchyBox n m : Set (ℤ × ℤ))) : R :=
  TauCeti.totalPathWeight
    (Digraph.isAcyclic_iff_quiverIsAcyclic.mp (isAcyclic_dualCauchyCutoffDigraph n m))
    (fun a b _ ↦ dualCauchyWeight n m x y a.1 b.1) u v

theorem dualCauchyCutoffPathWeightSum_def {R : Type*} [CommRing R] (n m : ℕ) (x y : ℤ → R)
    (u v : ↥(dualCauchyBox n m : Set (ℤ × ℤ))) :
    dualCauchyCutoffPathWeightSum n m x y u v = TauCeti.totalPathWeight
      (Digraph.isAcyclic_iff_quiverIsAcyclic.mp (isAcyclic_dualCauchyCutoffDigraph n m))
      (fun a b _ ↦ dualCauchyWeight n m x y a.1 b.1) u v := rfl

end DualCauchyDigraph

/-! ### Walk truncation and reflection equivalences -/

section WalkDecompositions

private def dcCastWalk {V : Type*} {Q : V → V → Type*} {a b a' b' : V}
    (ha : a = a') (hb : b = b') (w : TauCeti.ArrowWalk Q a b) :
    TauCeti.ArrowWalk Q a' b' := by
  subst ha; subst hb; exact w

private lemma vertices_dcCastWalk {V : Type*} {Q : V → V → Type*} {a b a' b' : V}
    (ha : a = a') (hb : b = b') (w : TauCeti.ArrowWalk Q a b) :
    (dcCastWalk ha hb w).vertices = w.vertices := by
  subst ha; subst hb; rfl

private lemma dc_lower_preserve {n m : ℕ} {a b : ↥(dualCauchyBox n m : Set (ℤ × ℤ))}
    (p : TauCeti.ArrowWalk (dualCauchyCutoffDigraph n m).AdjHom a b) (ha : a.1.2 ≤ n) :
    a.1.1 ≤ b.1.1 ∧ a.1.2 ≤ b.1.2 ∧ b.1.2 ≤ (n : ℤ) + 1 := by
  induction p with
  | nil => exact ⟨le_rfl, le_rfl, by omega⟩
  | cons _ e ih =>
    rcases (dualCauchyDigraph_adj n m _ _).mp (Digraph.induce_adj.mp e.down) with
      ⟨_, _, ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, _, _⟩ <;> omega

private lemma dc_upper_preserve {n m : ℕ} {a b : ↥(dualCauchyBox n m : Set (ℤ × ℤ))}
    (p : TauCeti.ArrowWalk (dualCauchyCutoffDigraph n m).AdjHom a b) (ha : (n : ℤ) + 2 ≤ a.1.2) :
    b.1.1 ≤ a.1.1 ∧ b.1.2 ≤ a.1.2 ∧ (n : ℤ) + 1 ≤ b.1.2 := by
  induction p with
  | nil => exact ⟨le_rfl, le_rfl, by omega⟩
  | cons _ e ih =>
    rcases (dualCauchyDigraph_adj n m _ _).mp (Digraph.induce_adj.mp e.down) with
      ⟨_, _, _⟩ | ⟨_, _, ⟨_, _⟩ | ⟨_, _⟩⟩ <;> omega

private lemma dc_lower_mem_vertices_lt {n m : ℕ} {a b z : ↥(dualCauchyBox n m : Set (ℤ × ℤ))}
    (p : TauCeti.ArrowWalk (dualCauchyCutoffDigraph n m).AdjHom a b)
    (ha : a.1.2 ≤ n) (hz : z ∈ p.vertices) (hne : z ≠ b) :
    z.1.2 ≤ n := by
  induction p with
  | nil =>
    rw [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] at hz
    exact absurd hz hne
  | @cons mid c q e ih =>
    have hm := (dc_lower_preserve q ha).2.2
    have hmid : mid.1.2 ≤ n := by
      rcases (dualCauchyDigraph_adj n m mid.1 c.1).mp (Digraph.induce_adj.mp e.down) with
        ⟨_, h2, _⟩ | ⟨h2, _, _⟩ <;> omega
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at hz
    rcases hz with hz | rfl
    · by_cases hzm : z = mid
      · subst hzm; exact hmid
      · exact ih hz hzm
    · exact absurd rfl hne

private lemma dc_upper_mem_vertices_gt {n m : ℕ} {a b z : ↥(dualCauchyBox n m : Set (ℤ × ℤ))}
    (p : TauCeti.ArrowWalk (dualCauchyCutoffDigraph n m).AdjHom a b)
    (ha : (n : ℤ) + 2 ≤ a.1.2) (hz : z ∈ p.vertices) (hne : z ≠ b) :
    (n : ℤ) + 2 ≤ z.1.2 := by
  induction p with
  | nil =>
    rw [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] at hz
    exact absurd hz hne
  | @cons mid c q e ih =>
    have hm := (dc_upper_preserve q ha).2.2
    have hmid : (n : ℤ) + 2 ≤ mid.1.2 := by
      rcases (dualCauchyDigraph_adj n m mid.1 c.1).mp (Digraph.induce_adj.mp e.down) with
        ⟨_, h2, _⟩ | ⟨h2, _, _⟩ <;> omega
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at hz
    rcases hz with hz | rfl
    · by_cases hzm : z = mid
      · subst hzm; exact hmid
      · exact ih hz hzm
    · exact absurd rfl hne

private def dcLowerPrefixWalk {n m : ℕ} {a b : ↥(dualCauchyBox n m : Set (ℤ × ℤ))}
    (p : TauCeti.ArrowWalk (dualCauchyCutoffDigraph n m).AdjHom a b)
    (ha : a.1.2 ≤ n) (hb : b.1.2 ≤ n) :
    TauCeti.ArrowWalk latticeDigraph.AdjHom a.1 b.1 := by
  induction p with
  | nil => exact TauCeti.ArrowWalk.nil a.1
  | @cons mid c q e ih =>
    have hm := (dc_lower_preserve q ha).2.2
    have hmid : mid.1.2 ≤ n := by
      rcases (dualCauchyDigraph_adj n m mid.1 c.1).mp (Digraph.induce_adj.mp e.down) with
        ⟨_, h2, _⟩ | ⟨h2, _, _⟩ <;> omega
    refine (ih hmid).cons ⟨?_⟩
    rcases (dualCauchyDigraph_adj n m mid.1 c.1).mp (Digraph.induce_adj.mp e.down) with
      ⟨_, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨_, _, _⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · omega

private lemma vertices_dcLowerPrefixWalk {n m : ℕ} {a b : ↥(dualCauchyBox n m : Set (ℤ × ℤ))}
    (p : TauCeti.ArrowWalk (dualCauchyCutoffDigraph n m).AdjHom a b)
    (ha : a.1.2 ≤ n) (hb : b.1.2 ≤ n) :
    (dcLowerPrefixWalk p ha hb).vertices = p.vertices.map Subtype.val := by
  induction p with
  | nil => rfl
  | cons q _ ih =>
    change ((dcLowerPrefixWalk q ha _).cons _).vertices = _
    rw [TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
      List.concat_eq_append, List.map_append, List.map_singleton, ih]

private lemma pathWeight_dcLowerPrefixWalk {R : Type*} [CommRing R] {n m : ℕ}
    (x y : ℤ → R) {a b : ↥(dualCauchyBox n m : Set (ℤ × ℤ))}
    (p : TauCeti.ArrowWalk (dualCauchyCutoffDigraph n m).AdjHom a b)
    (ha : a.1.2 ≤ n) (hb : b.1.2 ≤ n) :
    latticeWalkWeight (mainWeight x) (dcLowerPrefixWalk p ha hb) =
      TauCeti.pathWeight (fun u v _ ↦ dualCauchyWeight n m x y u.1 v.1) p := by
  induction p with
  | nil => change latticeWalkWeight (mainWeight x) (TauCeti.ArrowWalk.nil a.1) = _; simp
  | @cons mid c q e ih =>
    have hm := (dc_lower_preserve q ha).2.2
    have hmid : mid.1.2 ≤ n := by
      rcases (dualCauchyDigraph_adj n m mid.1 c.1).mp (Digraph.induce_adj.mp e.down) with
        ⟨_, h2, _⟩ | ⟨h2, _, _⟩ <;> omega
    change latticeWalkWeight (mainWeight x) ((dcLowerPrefixWalk q ha hmid).cons _) = _
    rw [latticeWalkWeight_cons, TauCeti.pathWeight_cons, ih hmid,
      dualCauchyWeight_lower n m x y hmid]

private def dcLowerFromLattice {n m : ℕ} {a b : ℤ × ℤ}
    (r : TauCeti.ArrowWalk latticeDigraph.AdjHom a b)
    (ha : a ∈ dualCauchyBox n m) (hb : b ∈ dualCauchyBox n m) (hbn : b.2 ≤ n) :
    TauCeti.ArrowWalk (dualCauchyCutoffDigraph n m).AdjHom ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction r with
  | nil => exact TauCeti.ArrowWalk.nil (⟨a, ha⟩ : ↥(dualCauchyBox n m : Set (ℤ × ℤ)))
  | @cons mid c q e ih =>
    have hbd := fst_le_and_snd_le_of_latticeWalk q
    have hmid_box : mid ∈ dualCauchyBox n m := by
      rw [mem_dualCauchyBox] at ha hb ⊢
      rcases (latticeDigraph_adj mid c).mp e.down with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    have hmid_le : mid.2 ≤ n := by
      rcases (latticeDigraph_adj mid c).mp e.down with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    refine (ih hmid_box hmid_le).cons ⟨Digraph.induce_adj.mpr ?_⟩
    have h1 : 1 ≤ mid.2 := (mem_dualCauchyBox.mp hmid_box).2.2.1
    rcases (latticeDigraph_adj mid c).mp e.down with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · exact Or.inl ⟨h1, hmid_le, Or.inl ⟨h1', h2'⟩⟩
    · exact Or.inl ⟨h1, hmid_le, Or.inr ⟨h1', h2'⟩⟩

private lemma vertices_dcLowerFromLattice {n m : ℕ} {a b : ℤ × ℤ}
    (r : TauCeti.ArrowWalk latticeDigraph.AdjHom a b)
    (ha : a ∈ dualCauchyBox n m) (hb : b ∈ dualCauchyBox n m) (hbn : b.2 ≤ n) :
    (dcLowerFromLattice r ha hb hbn).vertices.map Subtype.val = r.vertices := by
  induction r with
  | nil => rfl
  | cons q _ ih =>
    change ((dcLowerFromLattice q ha _ _).cons _).vertices.map Subtype.val = _
    rw [TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
      List.concat_eq_append, List.map_append, List.map_singleton, ih]

private lemma dcLowerStep_box {n m : ℕ} {u v : ↥(dualCauchyBox n m : Set (ℤ × ℤ))}
    (hu : u.1.2 ≤ n) (hv : v.1.2 = (n : ℤ) + 1) :
    (v.1.1, (n : ℤ)) ∈ dualCauchyBox n m := by
  have h1 := mem_dualCauchyBox.mp u.2
  have h2 := mem_dualCauchyBox.mp v.2
  rw [mem_dualCauchyBox]
  omega

private def dcLowerPeel {n m : ℕ} {u v : ↥(dualCauchyBox n m : Set (ℤ × ℤ))}
    (p : TauCeti.ArrowWalk (dualCauchyCutoffDigraph n m).AdjHom u v)
    (hu : u.1.2 ≤ n) (hv : v.1.2 = (n : ℤ) + 1) :
    TauCeti.ArrowWalk (dualCauchyCutoffDigraph n m).AdjHom u
      ⟨(v.1.1, (n : ℤ)), dcLowerStep_box hu hv⟩ := by
  cases p with
  | nil => exact False.elim (by omega)
  | @cons mid _ q e =>
    have hm := (dc_lower_preserve q hu).2.2
    have hmid : mid = ⟨(v.1.1, (n : ℤ)), dcLowerStep_box hu hv⟩ := by
      rcases (dualCauchyDigraph_adj n m mid.1 v.1).mp (Digraph.induce_adj.mp e.down) with
        ⟨_, h2, ⟨h1, h2'⟩ | ⟨h1, h2'⟩⟩ | ⟨h2, _, _⟩
      · exact False.elim (by omega)
      · exact Subtype.ext (Prod.ext h1.symm (by dsimp; omega))
      · exact False.elim (by omega)
    exact TauCeti.ArrowWalk.castTarget hmid q

private lemma vertices_dcLowerPeel {n m : ℕ} {u v : ↥(dualCauchyBox n m : Set (ℤ × ℤ))}
    (p : TauCeti.ArrowWalk (dualCauchyCutoffDigraph n m).AdjHom u v)
    (hu : u.1.2 ≤ n) (hv : v.1.2 = (n : ℤ) + 1) :
    (dcLowerPeel p hu hv).vertices ++ [v] = p.vertices := by
  cases p with
  | nil => exact False.elim (by omega)
  | @cons mid _ q e =>
    change (TauCeti.ArrowWalk.castTarget _ q).vertices ++ [v] = _
    rw [TauCeti.ArrowWalk.vertices_castTarget, TauCeti.ArrowWalk.vertices_cons,
      List.concat_eq_append]

private lemma vertices_dcLowerPeel_cons {n m : ℕ} {u v : ↥(dualCauchyBox n m : Set (ℤ × ℤ))}
    (hu : u.1.2 ≤ n) (hv : v.1.2 = (n : ℤ) + 1)
    (q : TauCeti.ArrowWalk (dualCauchyCutoffDigraph n m).AdjHom u
      ⟨(v.1.1, (n : ℤ)), dcLowerStep_box hu hv⟩)
    (e : (dualCauchyCutoffDigraph n m).AdjHom ⟨(v.1.1, (n : ℤ)), dcLowerStep_box hu hv⟩ v) :
    (dcLowerPeel (q.cons e) hu hv).vertices = q.vertices :=
  TauCeti.ArrowWalk.vertices_castTarget rfl q

private lemma pathWeight_dcLowerPeel {R : Type*} [CommRing R] {n m : ℕ} (x y : ℤ → R)
    {u v : ↥(dualCauchyBox n m : Set (ℤ × ℤ))}
    (p : TauCeti.ArrowWalk (dualCauchyCutoffDigraph n m).AdjHom u v)
    (hu : u.1.2 ≤ n) (hv : v.1.2 = (n : ℤ) + 1) :
    TauCeti.pathWeight (fun a b _ ↦ dualCauchyWeight n m x y a.1 b.1) (dcLowerPeel p hu hv) =
      TauCeti.pathWeight (fun a b _ ↦ dualCauchyWeight n m x y a.1 b.1) p := by
  cases p with
  | nil => exact False.elim (by omega)
  | @cons mid _ q e =>
    have hm := (dc_lower_preserve q hu).2.2
    have hmid : mid = ⟨(v.1.1, (n : ℤ)), dcLowerStep_box hu hv⟩ := by
      rcases (dualCauchyDigraph_adj n m mid.1 v.1).mp (Digraph.induce_adj.mp e.down) with
        ⟨_, h2, ⟨h1, h2'⟩ | ⟨h1, h2'⟩⟩ | ⟨h2, _, _⟩
      · exact False.elim (by omega)
      · exact Subtype.ext (Prod.ext h1.symm (by dsimp; omega))
      · exact False.elim (by omega)
    have hstep : dualCauchyWeight n m x y mid.1 v.1 = 1 := by
      have hm1 : mid.1 = (v.1.1, (n : ℤ)) := congrArg Subtype.val hmid
      rw [hm1, dualCauchyWeight_lower n m x y le_rfl,
        show v.1 = (v.1.1, (n : ℤ) + 1) from Prod.ext rfl hv, mainWeight_up]
    change TauCeti.pathWeight (fun a b _ ↦ dualCauchyWeight n m x y a.1 b.1)
        (TauCeti.ArrowWalk.castTarget _ q) = _
    rw [TauCeti.pathWeight_castTarget, TauCeti.pathWeight_cons, hstep, mul_one]

/-- Equivalence between lower dual Cauchy walks from `u` (`u.1.2 ≤ n`) to `v` (`v.1.2 = n + 1`)
and `latticeDigraph` walks from `u.1` to `(v.1.1, n)`. -/
noncomputable def dcLowerWalkEquiv {n m : ℕ} {u v : ↥(dualCauchyBox n m : Set (ℤ × ℤ))}
    (hu : u.1.2 ≤ n) (hv : v.1.2 = (n : ℤ) + 1) :
    TauCeti.ArrowWalk (dualCauchyCutoffDigraph n m).AdjHom u v ≃
      TauCeti.ArrowWalk latticeDigraph.AdjHom u.1 (v.1.1, (n : ℤ)) where
  toFun p := dcLowerPrefixWalk (dcLowerPeel p hu hv) hu le_rfl
  invFun r :=
    let hstep : (dualCauchyCutoffDigraph n m).Adj
        ⟨(v.1.1, (n : ℤ)), dcLowerStep_box hu hv⟩ v := by
      rw [dualCauchyCutoffDigraph_adj, dualCauchyDigraph_adj]
      have h1 := mem_dualCauchyBox.mp u.2
      exact Or.inl ⟨by dsimp; omega, le_rfl, Or.inr ⟨rfl, hv⟩⟩
    (dcLowerFromLattice r u.2 (dcLowerStep_box hu hv) le_rfl).cons ⟨hstep⟩
  left_inv p := by
    apply TauCeti.ArrowWalk.vertices_injective
    apply List.map_injective_iff.mpr Subtype.val_injective
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.map_append,
      List.map_singleton, vertices_dcLowerFromLattice, vertices_dcLowerPrefixWalk,
      show [v.1] = [v].map Subtype.val from rfl, ← List.map_append, vertices_dcLowerPeel]
  right_inv r := by
    apply TauCeti.ArrowWalk.vertices_injective
    rw [vertices_dcLowerPrefixWalk]
    dsimp
    rw [vertices_dcLowerPeel_cons, vertices_dcLowerFromLattice]

private lemma vertices_dcLowerWalkEquiv {n m : ℕ} {u v : ↥(dualCauchyBox n m : Set (ℤ × ℤ))}
    (hu : u.1.2 ≤ n) (hv : v.1.2 = (n : ℤ) + 1)
    (p : TauCeti.ArrowWalk (dualCauchyCutoffDigraph n m).AdjHom u v) :
    (dcLowerWalkEquiv hu hv p).vertices ++ [v.1] = p.vertices.map Subtype.val := by
  change (dcLowerPrefixWalk (dcLowerPeel p hu hv) hu le_rfl).vertices ++ [v.1] = _
  rw [vertices_dcLowerPrefixWalk, show [v.1] = [v].map Subtype.val from rfl, ← List.map_append,
    vertices_dcLowerPeel]

theorem pathWeight_dcLowerWalkEquiv {R : Type*} [CommRing R] {n m : ℕ} (x y : ℤ → R)
    {u v : ↥(dualCauchyBox n m : Set (ℤ × ℤ))} (hu : u.1.2 ≤ n) (hv : v.1.2 = (n : ℤ) + 1)
    (p : TauCeti.ArrowWalk (dualCauchyCutoffDigraph n m).AdjHom u v) :
    latticeWalkWeight (mainWeight x) (dcLowerWalkEquiv hu hv p) =
      TauCeti.pathWeight (fun a b _ ↦ dualCauchyWeight n m x y a.1 b.1) p := by
  change latticeWalkWeight (mainWeight x) (dcLowerPrefixWalk (dcLowerPeel p hu hv) hu le_rfl) = _
  rw [pathWeight_dcLowerPrefixWalk x y (dcLowerPeel p hu hv) hu le_rfl,
    pathWeight_dcLowerPeel x y p hu hv]

theorem areVertexDisjoint_dcLowerWalkEquiv_iff {n m : ℕ}
    {u₁ v₁ u₂ v₂ : ↥(dualCauchyBox n m : Set (ℤ × ℤ))}
    (hu₁ : u₁.1.2 ≤ n) (hv₁ : v₁.1.2 = (n : ℤ) + 1)
    (hu₂ : u₂.1.2 ≤ n) (hv₂ : v₂.1.2 = (n : ℤ) + 1) (hvne : v₁ ≠ v₂)
    (p₁ : TauCeti.ArrowWalk (dualCauchyCutoffDigraph n m).AdjHom u₁ v₁)
    (p₂ : TauCeti.ArrowWalk (dualCauchyCutoffDigraph n m).AdjHom u₂ v₂) :
    TauCeti.AreVertexDisjoint (dcLowerWalkEquiv hu₁ hv₁ p₁) (dcLowerWalkEquiv hu₂ hv₂ p₂) ↔
      TauCeti.AreVertexDisjoint p₁ p₂ := by
  simp only [TauCeti.areVertexDisjoint_iff]
  constructor
  · intro h z hz₁ hz₂
    have hzne₁ : z ≠ v₁ := fun hzv ↦ by
      subst hzv
      have hle := dc_lower_mem_vertices_lt p₂ hu₂ hz₂ hvne
      omega
    have hzne₂ : z ≠ v₂ := fun hzv ↦ by
      subst hzv
      have hle := dc_lower_mem_vertices_lt p₁ hu₁ hz₁ hvne.symm
      omega
    have hz₁' : z.1 ∈ (dcLowerWalkEquiv hu₁ hv₁ p₁).vertices := by
      have hm := vertices_dcLowerWalkEquiv hu₁ hv₁ p₁ ▸ List.mem_map_of_mem hz₁
      rw [List.mem_append, List.mem_singleton] at hm
      exact hm.resolve_right (fun heq ↦ hzne₁ (Subtype.ext heq))
    have hz₂' : z.1 ∈ (dcLowerWalkEquiv hu₂ hv₂ p₂).vertices := by
      have hm := vertices_dcLowerWalkEquiv hu₂ hv₂ p₂ ▸ List.mem_map_of_mem hz₂
      rw [List.mem_append, List.mem_singleton] at hm
      exact hm.resolve_right (fun heq ↦ hzne₂ (Subtype.ext heq))
    exact h z.1 hz₁' hz₂'
  · intro h z hz₁ hz₂
    have hz₁' : z ∈ p₁.vertices.map Subtype.val := by
      rw [← vertices_dcLowerWalkEquiv hu₁ hv₁ p₁]
      exact List.mem_append_left _ hz₁
    have hz₂' : z ∈ p₂.vertices.map Subtype.val := by
      rw [← vertices_dcLowerWalkEquiv hu₂ hv₂ p₂]
      exact List.mem_append_left _ hz₂
    obtain ⟨w₁, hw₁, rfl⟩ := List.mem_map.mp hz₁'
    obtain ⟨w₂, hw₂, hw⟩ := List.mem_map.mp hz₂'
    exact h w₁ hw₁ (Subtype.ext hw.symm ▸ hw₂)

private def dcUpperPrefixWalk {n m : ℕ} {a b : ↥(dualCauchyBox n m : Set (ℤ × ℤ))}
    (p : TauCeti.ArrowWalk (dualCauchyCutoffDigraph n m).AdjHom a b)
    (ha : (n : ℤ) + 2 ≤ a.1.2) (hb : (n : ℤ) + 2 ≤ b.1.2) :
    TauCeti.ArrowWalk latticeDigraph.AdjHom (reflUpper n m a.1) (reflUpper n m b.1) := by
  induction p with
  | nil => exact TauCeti.ArrowWalk.nil (reflUpper n m a.1)
  | @cons mid c q e ih =>
    have hm := (dc_upper_preserve q ha).2.2
    have hmid : (n : ℤ) + 2 ≤ mid.1.2 := by
      rcases (dualCauchyDigraph_adj n m mid.1 c.1).mp (Digraph.induce_adj.mp e.down) with
        ⟨_, h2, _⟩ | ⟨h2, _, _⟩ <;> omega
    refine (ih hmid).cons ⟨?_⟩
    rcases (dualCauchyDigraph_adj n m mid.1 c.1).mp (Digraph.induce_adj.mp e.down) with
      ⟨_, _, _⟩ | ⟨_, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · omega
    · exact Or.inl ⟨by simp [reflUpper]; omega, by simp [reflUpper, h2]⟩
    · exact Or.inr ⟨by simp [reflUpper, h1], by simp [reflUpper]; omega⟩

private lemma vertices_dcUpperPrefixWalk {n m : ℕ} {a b : ↥(dualCauchyBox n m : Set (ℤ × ℤ))}
    (p : TauCeti.ArrowWalk (dualCauchyCutoffDigraph n m).AdjHom a b)
    (ha : (n : ℤ) + 2 ≤ a.1.2) (hb : (n : ℤ) + 2 ≤ b.1.2) :
    (dcUpperPrefixWalk p ha hb).vertices = p.vertices.map (fun z ↦ reflUpper n m z.1) := by
  induction p with
  | nil => rfl
  | cons q _ ih =>
    change ((dcUpperPrefixWalk q ha _).cons _).vertices = _
    rw [TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
      List.concat_eq_append, List.map_append, List.map_singleton, ih]

private lemma pathWeight_dcUpperPrefixWalk {R : Type*} [CommRing R] {n m : ℕ}
    (x y : ℤ → R) {a b : ↥(dualCauchyBox n m : Set (ℤ × ℤ))}
    (p : TauCeti.ArrowWalk (dualCauchyCutoffDigraph n m).AdjHom a b)
    (ha : (n : ℤ) + 2 ≤ a.1.2) (hb : (n : ℤ) + 2 ≤ b.1.2) :
    latticeWalkWeight (mainWeight (-y)) (dcUpperPrefixWalk p ha hb) =
      TauCeti.pathWeight (fun u v _ ↦ dualCauchyWeight n m x y u.1 v.1) p := by
  induction p with
  | nil => change latticeWalkWeight (mainWeight (-y)) (TauCeti.ArrowWalk.nil _) = _; simp
  | @cons mid c q e ih =>
    have hm := (dc_upper_preserve q ha).2.2
    have hmid : (n : ℤ) + 2 ≤ mid.1.2 := by
      rcases (dualCauchyDigraph_adj n m mid.1 c.1).mp (Digraph.induce_adj.mp e.down) with
        ⟨_, h2, _⟩ | ⟨h2, _, _⟩ <;> omega
    change latticeWalkWeight (mainWeight (-y)) ((dcUpperPrefixWalk q ha hmid).cons _) = _
    rw [latticeWalkWeight_cons, TauCeti.pathWeight_cons, ih hmid,
      dualCauchyWeight_upper n m x y hmid]

private def dcUpperFromLattice {n m : ℕ} {a' b' : ℤ × ℤ}
    (r : TauCeti.ArrowWalk latticeDigraph.AdjHom a' b')
    (ha : reflUpper n m a' ∈ dualCauchyBox n m) (hb : reflUpper n m b' ∈ dualCauchyBox n m)
    (hbn : (n : ℤ) + 2 ≤ (reflUpper n m b').2) :
    TauCeti.ArrowWalk (dualCauchyCutoffDigraph n m).AdjHom
      ⟨reflUpper n m a', ha⟩ ⟨reflUpper n m b', hb⟩ := by
  induction r with
  | nil => exact TauCeti.ArrowWalk.nil (⟨reflUpper n m a', ha⟩ : ↥(dualCauchyBox n m : Set (ℤ × ℤ)))
  | @cons mid' c' q e ih =>
    have hbd := fst_le_and_snd_le_of_latticeWalk q
    have hmid_box : reflUpper n m mid' ∈ dualCauchyBox n m := by
      rw [mem_dualCauchyBox] at ha hb ⊢
      simp only [reflUpper_apply] at ha hb ⊢
      rcases (latticeDigraph_adj mid' c').mp e.down with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    have hmid_ge : (n : ℤ) + 2 ≤ (reflUpper n m mid').2 := by
      simp only [reflUpper_apply] at hbn ⊢
      rcases (latticeDigraph_adj mid' c').mp e.down with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    refine (ih hmid_box hmid_ge).cons ⟨Digraph.induce_adj.mpr ?_⟩
    have h2 := (mem_dualCauchyBox.mp hmid_box).2.2.2
    simp only [reflUpper_apply] at hmid_ge h2 ⊢
    rcases (latticeDigraph_adj mid' c').mp e.down with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · exact Or.inr ⟨hmid_ge, h2, Or.inl ⟨by omega, by omega⟩⟩
    · exact Or.inr ⟨hmid_ge, h2, Or.inr ⟨by omega, by omega⟩⟩

private lemma vertices_dcUpperFromLattice {n m : ℕ} {a' b' : ℤ × ℤ}
    (r : TauCeti.ArrowWalk latticeDigraph.AdjHom a' b')
    (ha : reflUpper n m a' ∈ dualCauchyBox n m) (hb : reflUpper n m b' ∈ dualCauchyBox n m)
    (hbn : (n : ℤ) + 2 ≤ (reflUpper n m b').2) :
    (dcUpperFromLattice r ha hb hbn).vertices.map Subtype.val = r.vertices.map (reflUpper n m) := by
  induction r with
  | nil => rfl
  | cons q _ ih =>
    change ((dcUpperFromLattice q ha _ _).cons _).vertices.map Subtype.val = _
    rw [TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
      List.concat_eq_append, List.map_append, List.map_singleton, List.map_append,
      List.map_singleton, ih]

private lemma dcUpperStep_box {n m : ℕ} {u v : ↥(dualCauchyBox n m : Set (ℤ × ℤ))}
    (hu : (n : ℤ) + 2 ≤ u.1.2) (hv : v.1.2 = (n : ℤ) + 1) :
    (v.1.1, (n : ℤ) + 2) ∈ dualCauchyBox n m := by
  have h1 := mem_dualCauchyBox.mp u.2
  have h2 := mem_dualCauchyBox.mp v.2
  rw [mem_dualCauchyBox]
  omega

private def dcUpperPeel {n m : ℕ} {u v : ↥(dualCauchyBox n m : Set (ℤ × ℤ))}
    (p : TauCeti.ArrowWalk (dualCauchyCutoffDigraph n m).AdjHom u v)
    (hu : (n : ℤ) + 2 ≤ u.1.2) (hv : v.1.2 = (n : ℤ) + 1) :
    TauCeti.ArrowWalk (dualCauchyCutoffDigraph n m).AdjHom u
      ⟨(v.1.1, (n : ℤ) + 2), dcUpperStep_box hu hv⟩ := by
  cases p with
  | nil => exact False.elim (by omega)
  | @cons mid _ q e =>
    have hm := (dc_upper_preserve q hu).2.2
    have hmid : mid = ⟨(v.1.1, (n : ℤ) + 2), dcUpperStep_box hu hv⟩ := by
      rcases (dualCauchyDigraph_adj n m mid.1 v.1).mp (Digraph.induce_adj.mp e.down) with
        ⟨_, h2, _⟩ | ⟨h2, _, ⟨h1, h2'⟩ | ⟨h1, h2'⟩⟩
      · exact False.elim (by omega)
      · exact False.elim (by omega)
      · exact Subtype.ext (Prod.ext h1.symm (by dsimp; omega))
    exact TauCeti.ArrowWalk.castTarget hmid q

private lemma vertices_dcUpperPeel {n m : ℕ} {u v : ↥(dualCauchyBox n m : Set (ℤ × ℤ))}
    (p : TauCeti.ArrowWalk (dualCauchyCutoffDigraph n m).AdjHom u v)
    (hu : (n : ℤ) + 2 ≤ u.1.2) (hv : v.1.2 = (n : ℤ) + 1) :
    (dcUpperPeel p hu hv).vertices ++ [v] = p.vertices := by
  cases p with
  | nil => exact False.elim (by omega)
  | @cons mid _ q e =>
    change (TauCeti.ArrowWalk.castTarget _ q).vertices ++ [v] = _
    rw [TauCeti.ArrowWalk.vertices_castTarget, TauCeti.ArrowWalk.vertices_cons,
      List.concat_eq_append]

private lemma vertices_dcUpperPeel_cons {n m : ℕ} {u v : ↥(dualCauchyBox n m : Set (ℤ × ℤ))}
    (hu : (n : ℤ) + 2 ≤ u.1.2) (hv : v.1.2 = (n : ℤ) + 1)
    (q : TauCeti.ArrowWalk (dualCauchyCutoffDigraph n m).AdjHom u
      ⟨(v.1.1, (n : ℤ) + 2), dcUpperStep_box hu hv⟩)
    (e : (dualCauchyCutoffDigraph n m).AdjHom
      ⟨(v.1.1, (n : ℤ) + 2), dcUpperStep_box hu hv⟩ v) :
    (dcUpperPeel (q.cons e) hu hv).vertices = q.vertices :=
  TauCeti.ArrowWalk.vertices_castTarget rfl q

private lemma pathWeight_dcUpperPeel {R : Type*} [CommRing R] {n m : ℕ} (x y : ℤ → R)
    {u v : ↥(dualCauchyBox n m : Set (ℤ × ℤ))}
    (p : TauCeti.ArrowWalk (dualCauchyCutoffDigraph n m).AdjHom u v)
    (hu : (n : ℤ) + 2 ≤ u.1.2) (hv : v.1.2 = (n : ℤ) + 1) :
    TauCeti.pathWeight (fun a b _ ↦ dualCauchyWeight n m x y a.1 b.1) (dcUpperPeel p hu hv) =
      TauCeti.pathWeight (fun a b _ ↦ dualCauchyWeight n m x y a.1 b.1) p := by
  cases p with
  | nil => exact False.elim (by omega)
  | @cons mid _ q e =>
    have hm := (dc_upper_preserve q hu).2.2
    have hmid : mid = ⟨(v.1.1, (n : ℤ) + 2), dcUpperStep_box hu hv⟩ := by
      rcases (dualCauchyDigraph_adj n m mid.1 v.1).mp (Digraph.induce_adj.mp e.down) with
        ⟨_, h2, _⟩ | ⟨h2, _, ⟨h1, h2'⟩ | ⟨h1, h2'⟩⟩
      · exact False.elim (by omega)
      · exact False.elim (by omega)
      · exact Subtype.ext (Prod.ext h1.symm (by dsimp; omega))
    have hstep : dualCauchyWeight n m x y mid.1 v.1 = 1 := by
      have hm1 : mid.1 = (v.1.1, (n : ℤ) + 2) := congrArg Subtype.val hmid
      rw [hm1, dualCauchyWeight_upper n m x y le_rfl]
      simp [reflUpper_apply, hv, mainWeight_def, show (m : ℤ) + n + 1 - v.1.1 ≠
        (m : ℤ) + n + 1 - v.1.1 + 1 by omega]
    change TauCeti.pathWeight (fun a b _ ↦ dualCauchyWeight n m x y a.1 b.1)
        (TauCeti.ArrowWalk.castTarget _ q) = _
    rw [TauCeti.pathWeight_castTarget, TauCeti.pathWeight_cons, hstep, mul_one]

/-- Equivalence between upper dual Cauchy walks from `u` (`n + 2 ≤ u.1.2`) to `v` (`v.1.2 = n + 1`)
and `latticeDigraph` walks from `reflUpper n m u.1` to `reflUpper n m (v.1.1, n + 2)`. -/
noncomputable def dcUpperWalkEquiv {n m : ℕ} {u v : ↥(dualCauchyBox n m : Set (ℤ × ℤ))}
    (hu : (n : ℤ) + 2 ≤ u.1.2) (hv : v.1.2 = (n : ℤ) + 1) :
    TauCeti.ArrowWalk (dualCauchyCutoffDigraph n m).AdjHom u v ≃
      TauCeti.ArrowWalk latticeDigraph.AdjHom
        (reflUpper n m u.1) (reflUpper n m (v.1.1, (n : ℤ) + 2)) where
  toFun p := dcUpperPrefixWalk (dcUpperPeel p hu hv) hu (by simp)
  invFun r :=
    let hstep : (dualCauchyCutoffDigraph n m).Adj
        ⟨(v.1.1, (n : ℤ) + 2), dcUpperStep_box hu hv⟩ v := by
      rw [dualCauchyCutoffDigraph_adj, dualCauchyDigraph_adj]
      have h1 := mem_dualCauchyBox.mp u.2
      exact Or.inr ⟨le_rfl, by dsimp; omega, Or.inr ⟨rfl, by dsimp; omega⟩⟩
    let q0 := dcUpperFromLattice r (by rw [reflUpper_reflUpper]; exact u.2)
      (by rw [reflUpper_reflUpper]; exact dcUpperStep_box hu hv)
      (by rw [reflUpper_reflUpper])
    let q1 : TauCeti.ArrowWalk (dualCauchyCutoffDigraph n m).AdjHom
        u ⟨(v.1.1, (n : ℤ) + 2), dcUpperStep_box hu hv⟩ :=
      dcCastWalk (Subtype.ext (reflUpper_reflUpper n m u.1))
        (Subtype.ext (reflUpper_reflUpper n m (v.1.1, (n : ℤ) + 2))) q0
    q1.cons ⟨hstep⟩
  left_inv p := by
    apply TauCeti.ArrowWalk.vertices_injective
    apply List.map_injective_iff.mpr Subtype.val_injective
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.map_append,
      List.map_singleton, vertices_dcCastWalk, vertices_dcUpperFromLattice,
      vertices_dcUpperPrefixWalk, List.map_map]
    have hmap : List.map (reflUpper n m ∘ fun z : ↥(dualCauchyBox n m : Set (ℤ × ℤ)) ↦
        reflUpper n m z.1) (dcUpperPeel p hu hv).vertices =
        (dcUpperPeel p hu hv).vertices.map Subtype.val := by
      rw [← List.map_map]
      simp [Function.comp_def]
    rw [hmap, show [v.1] = [v].map Subtype.val from rfl, ← List.map_append, vertices_dcUpperPeel]
  right_inv r := by
    apply TauCeti.ArrowWalk.vertices_injective
    rw [vertices_dcUpperPrefixWalk]
    dsimp only
    rw [vertices_dcUpperPeel_cons,
      show ∀ l : List ↥(dualCauchyBox n m : Set (ℤ × ℤ)),
        List.map (fun z ↦ reflUpper n m z.1) l = List.map (reflUpper n m) (l.map Subtype.val) from
        fun _ ↦ by rw [List.map_map]; rfl,
      vertices_dcCastWalk, vertices_dcUpperFromLattice, List.map_map]
    simp [Function.comp_def]

private lemma vertices_dcUpperWalkEquiv {n m : ℕ} {u v : ↥(dualCauchyBox n m : Set (ℤ × ℤ))}
    (hu : (n : ℤ) + 2 ≤ u.1.2) (hv : v.1.2 = (n : ℤ) + 1)
    (p : TauCeti.ArrowWalk (dualCauchyCutoffDigraph n m).AdjHom u v) :
    (dcUpperWalkEquiv hu hv p).vertices ++ [reflUpper n m v.1] =
      p.vertices.map (fun z ↦ reflUpper n m z.1) := by
  change (dcUpperPrefixWalk (dcUpperPeel p hu hv) hu (by simp)).vertices ++ [reflUpper n m v.1] = _
  rw [vertices_dcUpperPrefixWalk, show [reflUpper n m v.1] =
    [v].map (fun z ↦ reflUpper n m z.1) from rfl, ← List.map_append, vertices_dcUpperPeel]

theorem pathWeight_dcUpperWalkEquiv {R : Type*} [CommRing R] {n m : ℕ} (x y : ℤ → R)
    {u v : ↥(dualCauchyBox n m : Set (ℤ × ℤ))} (hu : (n : ℤ) + 2 ≤ u.1.2)
    (hv : v.1.2 = (n : ℤ) + 1)
    (p : TauCeti.ArrowWalk (dualCauchyCutoffDigraph n m).AdjHom u v) :
    latticeWalkWeight (mainWeight (-y)) (dcUpperWalkEquiv hu hv p) =
      TauCeti.pathWeight (fun a b _ ↦ dualCauchyWeight n m x y a.1 b.1) p := by
  change latticeWalkWeight (mainWeight (-y))
      (dcUpperPrefixWalk (dcUpperPeel p hu hv) hu (by simp)) = _
  rw [pathWeight_dcUpperPrefixWalk x y (dcUpperPeel p hu hv) hu (by simp),
    pathWeight_dcUpperPeel x y p hu hv]

theorem areVertexDisjoint_dcUpperWalkEquiv_iff {n m : ℕ}
    {u₁ v₁ u₂ v₂ : ↥(dualCauchyBox n m : Set (ℤ × ℤ))}
    (hu₁ : (n : ℤ) + 2 ≤ u₁.1.2) (hv₁ : v₁.1.2 = (n : ℤ) + 1)
    (hu₂ : (n : ℤ) + 2 ≤ u₂.1.2) (hv₂ : v₂.1.2 = (n : ℤ) + 1) (hvne : v₁ ≠ v₂)
    (p₁ : TauCeti.ArrowWalk (dualCauchyCutoffDigraph n m).AdjHom u₁ v₁)
    (p₂ : TauCeti.ArrowWalk (dualCauchyCutoffDigraph n m).AdjHom u₂ v₂) :
    TauCeti.AreVertexDisjoint (dcUpperWalkEquiv hu₁ hv₁ p₁) (dcUpperWalkEquiv hu₂ hv₂ p₂) ↔
      TauCeti.AreVertexDisjoint p₁ p₂ := by
  simp only [TauCeti.areVertexDisjoint_iff]
  constructor
  · intro h z hz₁ hz₂
    have hzne₁ : z ≠ v₁ := fun hzv ↦ by
      subst hzv
      have hge := dc_upper_mem_vertices_gt p₂ hu₂ hz₂ hvne
      omega
    have hzne₂ : z ≠ v₂ := fun hzv ↦ by
      subst hzv
      have hge := dc_upper_mem_vertices_gt p₁ hu₁ hz₁ hvne.symm
      omega
    have hne₁ : reflUpper n m z.1 ≠ reflUpper n m v₁.1 := fun heq ↦
      hzne₁ (Subtype.ext (by
        have := congrArg (reflUpper n m) heq
        simpa [reflUpper_reflUpper] using this))
    have hne₂ : reflUpper n m z.1 ≠ reflUpper n m v₂.1 := fun heq ↦
      hzne₂ (Subtype.ext (by
        have := congrArg (reflUpper n m) heq
        simpa [reflUpper_reflUpper] using this))
    have hz₁' : reflUpper n m z.1 ∈ (dcUpperWalkEquiv hu₁ hv₁ p₁).vertices := by
      have hm := vertices_dcUpperWalkEquiv hu₁ hv₁ p₁ ▸ List.mem_map_of_mem hz₁
      rw [List.mem_append, List.mem_singleton] at hm
      exact hm.resolve_right hne₁
    have hz₂' : reflUpper n m z.1 ∈ (dcUpperWalkEquiv hu₂ hv₂ p₂).vertices := by
      have hm := vertices_dcUpperWalkEquiv hu₂ hv₂ p₂ ▸ List.mem_map_of_mem hz₂
      rw [List.mem_append, List.mem_singleton] at hm
      exact hm.resolve_right hne₂
    exact h (reflUpper n m z.1) hz₁' hz₂'
  · intro h z hz₁ hz₂
    have hz₁' : z ∈ p₁.vertices.map (fun w ↦ reflUpper n m w.1) := by
      rw [← vertices_dcUpperWalkEquiv hu₁ hv₁ p₁]
      exact List.mem_append_left _ hz₁
    have hz₂' : z ∈ p₂.vertices.map (fun w ↦ reflUpper n m w.1) := by
      rw [← vertices_dcUpperWalkEquiv hu₂ hv₂ p₂]
      exact List.mem_append_left _ hz₂
    obtain ⟨w₁, hw₁, rfl⟩ := List.mem_map.mp hz₁'
    obtain ⟨w₂, hw₂, hw⟩ := List.mem_map.mp hz₂'
    have hweq : w₁ = w₂ := Subtype.ext (by
      have := congrArg (reflUpper n m) hw.symm
      simpa [reflUpper_reflUpper] using this)
    exact h w₁ hw₁ (hweq ▸ hw₂)

theorem areVertexDisjoint_dcLower_dcUpper {n m : ℕ}
    {u₁ v₁ u₂ v₂ : ↥(dualCauchyBox n m : Set (ℤ × ℤ))}
    (hu₁ : u₁.1.2 ≤ n) (hv₁ : v₁.1.2 = (n : ℤ) + 1)
    (hu₂ : (n : ℤ) + 2 ≤ u₂.1.2) (hv₂ : v₂.1.2 = (n : ℤ) + 1) (hvne : v₁ ≠ v₂)
    (p₁ : TauCeti.ArrowWalk (dualCauchyCutoffDigraph n m).AdjHom u₁ v₁)
    (p₂ : TauCeti.ArrowWalk (dualCauchyCutoffDigraph n m).AdjHom u₂ v₂) :
    TauCeti.AreVertexDisjoint p₁ p₂ := by
  rw [TauCeti.areVertexDisjoint_iff]
  intro z hz₁ hz₂
  by_cases h1 : z = v₁
  · subst h1
    have hge := dc_upper_mem_vertices_gt p₂ hu₂ hz₂ hvne
    omega
  · by_cases h2 : z = v₂
    · subst h2
      have hle := dc_lower_mem_vertices_lt p₁ hu₁ hz₁ hvne.symm
      omega
    · have hle := dc_lower_mem_vertices_lt p₁ hu₁ hz₁ h1
      have hge := dc_upper_mem_vertices_gt p₂ hu₂ hz₂ h2
      omega

end WalkDecompositions

end Papers.arxiv_2003_09215
