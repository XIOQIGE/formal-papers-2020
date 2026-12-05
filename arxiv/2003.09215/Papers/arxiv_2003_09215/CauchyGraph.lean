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
# Cauchy Double-Strip Digraph, Edge Weights, and Cut Decompositions (`arXiv:2003.09215`)

Formalization of the double-strip lattice digraph, edge weights, reflection, and cut along
`y = n + 1/2` in Section 4 (, lines 229–239) of Rui Xiong, *Schur Polynomials
through Lindström Gessel Viennot Lemma* (`arXiv:2003.09215v1`,
`SchurPolynomialsThroughLGVLemma.tex`).

## Main declarations

1. **Double-strip Cauchy digraph and edge weights** (`lines 229–237`):
   `cauchyDigraph`, `isAcyclic_cauchyDigraph`, `cauchyWeight`, `cauchyCutoffBox`,
   `cauchyCutoffDigraph`, `isAcyclic_cauchyCutoffDigraph`, `cauchySource`, `cauchyTarget`,
   `cauchyCutoffSource`, `cauchyCutoffTarget`, `cauchyCutoffPathWeightSum`.
2. **Reflection and horizontal cut across `y = n + 1/2`** (`lines 238–239`):
   `reflectPoint`, `cutLowerVertex`, `cutUpperVertex`, `cutBridgeWalk`,
   `lowerWalkEquivLattice`, `upperWalkEquivLattice`, `cauchyCutWalkEquiv`,
   `cauchyCutoffPathWeightSum_eq_sum_cut`, `cauchyCutoffPathWeightSum_eq_sum_pow`.

## Formalization Notes

* In `SchurPolynomialsThroughLGVLemma.tex` (`arXiv:2003.09215v1`),
  line 233 assigns upper horizontal arcs `(i + 1, j) → (i, j)` (`j ≥ n + 1`) weight
  `y_{2n - j} - y_{i + 2n - j}`, which at `j = 2n` reads `y_0 - y_i` instead of `y_1 - y_{i + 1}`
  for `b_1 = (1, 2n)`. Under the reflection `(i, j) ↦ (i, 2n + 1 - j)` mapping
  `b_r = (1, 2n + 1 - r)` to `(1, r)` (`1 ≤ r ≤ n`), the upper horizontal arc weight is
  `y_{2n + 1 - j} - y_{i + 2n + 1 - j}`.
-/

@[expose] public section

namespace Papers.arxiv_2003_09215

open Finset

/-! ### Double-strip Cauchy digraph and edge weights -/

section CauchyDigraph

/-- The `2n`-row Cauchy digraph of Section 4 on `ℤ × ℤ`: vertical arcs `(i, j) → (i, j + 1)` for
`1 ≤ j < 2 * n`, lower horizontal arcs `(i, j) → (i + 1, j)` for `1 ≤ j ≤ n`, and upper horizontal
arcs `(i + 1, j) → (i, j)` for `n + 1 ≤ j ≤ 2 * n`. -/
def cauchyDigraph (n : ℕ) : Digraph (ℤ × ℤ) where
  Adj u v :=
    (v.1 = u.1 ∧ v.2 = u.2 + 1 ∧ 1 ≤ u.2 ∧ u.2 < 2 * (n : ℤ)) ∨
    (v.1 = u.1 + 1 ∧ v.2 = u.2 ∧ 1 ≤ u.2 ∧ u.2 ≤ (n : ℤ)) ∨
    (v.1 = u.1 - 1 ∧ v.2 = u.2 ∧ (n : ℤ) + 1 ≤ u.2 ∧ u.2 ≤ 2 * (n : ℤ))

theorem cauchyDigraph_def (n : ℕ) : cauchyDigraph n = ⟨fun u v ↦
    (v.1 = u.1 ∧ v.2 = u.2 + 1 ∧ 1 ≤ u.2 ∧ u.2 < 2 * (n : ℤ)) ∨
    (v.1 = u.1 + 1 ∧ v.2 = u.2 ∧ 1 ≤ u.2 ∧ u.2 ≤ (n : ℤ)) ∨
    (v.1 = u.1 - 1 ∧ v.2 = u.2 ∧ (n : ℤ) + 1 ≤ u.2 ∧ u.2 ≤ 2 * (n : ℤ))⟩ := rfl

@[simp, grind =]
theorem cauchyDigraph_adj (n : ℕ) (u v : ℤ × ℤ) : (cauchyDigraph n).Adj u v ↔
    (v.1 = u.1 ∧ v.2 = u.2 + 1 ∧ 1 ≤ u.2 ∧ u.2 < 2 * (n : ℤ)) ∨
    (v.1 = u.1 + 1 ∧ v.2 = u.2 ∧ 1 ≤ u.2 ∧ u.2 ≤ (n : ℤ)) ∨
    (v.1 = u.1 - 1 ∧ v.2 = u.2 ∧ (n : ℤ) + 1 ≤ u.2 ∧ u.2 ≤ 2 * (n : ℤ)) := .rfl

private def cauchyRank (n : ℕ) (u : ℤ × ℤ) : ℕ × ℤ :=
  if u.2 ≤ (n : ℤ) then (0, u.1 + u.2) else (1, u.2 - u.1)

/-- `cauchyDigraph n` is acyclic: `i + j` strictly increases on lower rows, crossing `y = n → n+1`
enters the upper half permanently, and `j - i` strictly increases on upper rows. -/
theorem isAcyclic_cauchyDigraph (n : ℕ) : (cauchyDigraph n).IsAcyclic := by
  have hstep : ∀ {u v : ℤ × ℤ}, (cauchyDigraph n).Adj u v →
      Prod.Lex (· < ·) (· < ·) (cauchyRank n u) (cauchyRank n v) := fun {u v} h ↦ by
    rcases (cauchyDigraph_adj n u v).mp h with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩
    · dsimp only [cauchyRank]; by_cases hu : u.2 ≤ (n : ℤ)
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hu h]; by_cases hv : v.2 ≤ (n : ℤ)
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hv h]; exact Prod.Lex.right _ (by omega)
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv]; exact Prod.Lex.left _ _ (by omega)
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu,
          ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]; exact Prod.Lex.right _ (by omega)
    · dsimp only [cauchyRank]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : u.2 ≤ (n : ℤ)) h,
        ite_eq_left_iff.mpr fun h ↦ absurd (by omega : v.2 ≤ (n : ℤ)) h]
      exact Prod.Lex.right _ (by omega)
    · dsimp only [cauchyRank]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
      exact Prod.Lex.right _ (by omega)
  have hlt : ∀ {u v : ℤ × ℤ}, Relation.TransGen (cauchyDigraph n).Adj u v →
      Prod.Lex (· < ·) (· < ·) (cauchyRank n u) (cauchyRank n v) := fun huv ↦ by
    induction huv with
    | single h => exact hstep h
    | tail _ h ih => exact Prod.Lex.trans ih (hstep h)
  intro u hu; have h := hlt hu; generalize cauchyRank n u = r at h
  cases h with | left _ _ h1 => exact lt_irrefl _ h1 | right _ h2 => exact lt_irrefl _ h2

/-- Repaired edge weight for `cauchyDigraph n` (correcting the line-233 index typo
`y_{2n - j} - y_{i + 2n - j}` to `y_{2n + 1 - j} - y_{i + 2n + 1 - j}`). -/
def cauchyWeight {R : Type*} [Ring R] (n : ℕ) (x y : ℤ → R) (u v : ℤ × ℤ) : R :=
  if v.1 = u.1 + 1 then x u.2 - x (u.1 + u.2)
  else if v.1 = u.1 - 1 then y (2 * (n : ℤ) + 1 - u.2) - y (v.1 + 2 * (n : ℤ) + 1 - u.2) else 1

theorem cauchyWeight_def {R : Type*} [Ring R] (n : ℕ) (x y : ℤ → R) (u v : ℤ × ℤ) :
    cauchyWeight n x y u v = if v.1 = u.1 + 1 then x u.2 - x (u.1 + u.2)
      else if v.1 = u.1 - 1 then y (2 * (n : ℤ) + 1 - u.2) - y (v.1 + 2 * (n : ℤ) + 1 - u.2)
      else 1 := rfl

@[simp, grind =]
theorem cauchyWeight_up {R : Type*} [Ring R] (n : ℕ) (x y : ℤ → R) (i j : ℤ) :
    cauchyWeight n x y (i, j) (i, j + 1) = 1 := by
  simp [cauchyWeight_def, show i ≠ i + 1 by omega, show i ≠ i - 1 by omega]

@[simp, grind =]
theorem cauchyWeight_right {R : Type*} [Ring R] (n : ℕ) (x y : ℤ → R) (i j : ℤ) :
    cauchyWeight n x y (i, j) (i + 1, j) = x j - x (i + j) := by simp [cauchyWeight_def]

@[simp, grind =]
theorem cauchyWeight_left {R : Type*} [Ring R] (n : ℕ) (x y : ℤ → R) (i j : ℤ) :
    cauchyWeight n x y (i + 1, j) (i, j) =
      y (2 * (n : ℤ) + 1 - j) - y (i + 2 * (n : ℤ) + 1 - j) := by
  simp [cauchyWeight_def, show i ≠ i + 1 + 1 by omega]

/-- Sources `a_1 = (1, 1), …, a_n = (1, n)` (0-indexed by `i : Fin n`). -/
def cauchySource {n : ℕ} (i : Fin n) : ℤ × ℤ := (1, (i : ℤ) + 1)

theorem cauchySource_def {n : ℕ} (i : Fin n) : cauchySource i = (1, (i : ℤ) + 1) := rfl

/-- Targets `b_1 = (1, 2n), …, b_n = (1, n + 1)` (0-indexed by `j : Fin n`). -/
def cauchyTarget {n : ℕ} (j : Fin n) : ℤ × ℤ := (1, 2 * (n : ℤ) - (j : ℤ))

theorem cauchyTarget_def {n : ℕ} (j : Fin n) : cauchyTarget j = (1, 2 * (n : ℤ) - (j : ℤ)) := rfl

/-- Finite cutoff box `[1, M + 1] × [1, 2n]` in `ℤ × ℤ`. -/
def cauchyCutoffBox (n M : ℕ) : Finset (ℤ × ℤ) := latticeBox (1, 1) ((M : ℤ) + 1, 2 * (n : ℤ))

theorem cauchyCutoffBox_def (n M : ℕ) :
    cauchyCutoffBox n M = latticeBox (1, 1) ((M : ℤ) + 1, 2 * (n : ℤ)) := rfl

@[simp, grind =]
theorem mem_cauchyCutoffBox {n M : ℕ} {z : ℤ × ℤ} :
    z ∈ cauchyCutoffBox n M ↔ 1 ≤ z.1 ∧ z.1 ≤ (M : ℤ) + 1 ∧ 1 ≤ z.2 ∧ z.2 ≤ 2 * (n : ℤ) := by
  simp [cauchyCutoffBox_def, mem_latticeBox]

/-- Induced finite digraph of `cauchyDigraph n` on `[1, M + 1] × [1, 2n]`. -/
def cauchyCutoffDigraph (n M : ℕ) : Digraph ↥(cauchyCutoffBox n M : Set (ℤ × ℤ)) :=
  (cauchyDigraph n).induce (cauchyCutoffBox n M : Set (ℤ × ℤ))

theorem cauchyCutoffDigraph_def (n M : ℕ) :
    cauchyCutoffDigraph n M = (cauchyDigraph n).induce (cauchyCutoffBox n M : Set (ℤ × ℤ)) := rfl

@[simp, grind =]
theorem cauchyCutoffDigraph_adj (n M : ℕ) (u v : ↥(cauchyCutoffBox n M : Set (ℤ × ℤ))) :
    (cauchyCutoffDigraph n M).Adj u v ↔ (cauchyDigraph n).Adj u.1 v.1 := Digraph.induce_adj

theorem isAcyclic_cauchyCutoffDigraph (n M : ℕ) : (cauchyCutoffDigraph n M).IsAcyclic :=
  (isAcyclic_cauchyDigraph n).induce (cauchyCutoffBox n M : Set (ℤ × ℤ))

theorem cauchySource_mem_cauchyCutoffBox {n M : ℕ} (i : Fin n) :
    cauchySource i ∈ cauchyCutoffBox n M := by rw [mem_cauchyCutoffBox, cauchySource_def]; omega

theorem cauchyTarget_mem_cauchyCutoffBox {n M : ℕ} (j : Fin n) :
    cauchyTarget j ∈ cauchyCutoffBox n M := by rw [mem_cauchyCutoffBox, cauchyTarget_def]; omega

/-- Source vertex `cauchySource i` inside `cauchyCutoffBox n M`. -/
def cauchyCutoffSource (n M : ℕ) (i : Fin n) : ↥(cauchyCutoffBox n M : Set (ℤ × ℤ)) :=
  ⟨cauchySource i, cauchySource_mem_cauchyCutoffBox i⟩

@[simp, grind =]
theorem cauchyCutoffSource_coe (n M : ℕ) (i : Fin n) :
    (cauchyCutoffSource n M i).1 = (1, (i : ℤ) + 1) := rfl

/-- Target vertex `cauchyTarget j` inside `cauchyCutoffBox n M`. -/
def cauchyCutoffTarget (n M : ℕ) (j : Fin n) : ↥(cauchyCutoffBox n M : Set (ℤ × ℤ)) :=
  ⟨cauchyTarget j, cauchyTarget_mem_cauchyCutoffBox j⟩

@[simp, grind =]
theorem cauchyCutoffTarget_coe (n M : ℕ) (j : Fin n) :
    (cauchyCutoffTarget n M j).1 = (1, 2 * (n : ℤ) - (j : ℤ)) := rfl

/-- Total weight of directed walks in `cauchyCutoffDigraph n M` from `u` to `v`. -/
noncomputable def cauchyCutoffPathWeightSum {R : Type*} [CommRing R] (n M : ℕ) (x y : ℤ → R)
    (u v : ↥(cauchyCutoffBox n M : Set (ℤ × ℤ))) : R :=
  TauCeti.totalPathWeight
    (Digraph.isAcyclic_iff_quiverIsAcyclic.mp (isAcyclic_cauchyCutoffDigraph n M))
    (fun a b _ ↦ cauchyWeight n x y a.1 b.1) u v

theorem cauchyCutoffPathWeightSum_def {R : Type*} [CommRing R] (n M : ℕ) (x y : ℤ → R)
    (u v : ↥(cauchyCutoffBox n M : Set (ℤ × ℤ))) :
    cauchyCutoffPathWeightSum n M x y u v = TauCeti.totalPathWeight
      (Digraph.isAcyclic_iff_quiverIsAcyclic.mp (isAcyclic_cauchyCutoffDigraph n M))
      (fun a b _ ↦ cauchyWeight n x y a.1 b.1) u v := rfl

end CauchyDigraph

/-! ### Horizontal cut at `y = n + 1/2` and reflection of the upper half-strip -/

section CutAndReflection

private lemma snd_le_of_cauchyCutoffWalk {n M : ℕ} {u v : ↥(cauchyCutoffBox n M : Set (ℤ × ℤ))}
    (p : TauCeti.ArrowWalk (cauchyCutoffDigraph n M).AdjHom u v) : u.1.2 ≤ v.1.2 := by
  induction p with
  | nil => exact le_rfl
  | cons _ e ih =>
    rcases (cauchyDigraph_adj n _ _).mp (Digraph.induce_adj.mp e.down) with
      ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega

/-- Every vertex `z` visited by a walk `p` from `u` to `v` in `cauchyCutoffDigraph n M`
satisfies `u.1.2 ≤ z.1.2 ≤ v.1.2`. -/
lemma snd_le_of_mem_vertices_cauchyCutoffWalk {n M : ℕ}
    {u v z : ↥(cauchyCutoffBox n M : Set (ℤ × ℤ))}
    (p : TauCeti.ArrowWalk (cauchyCutoffDigraph n M).AdjHom u v) (hz : z ∈ p.vertices) :
    u.1.2 ≤ z.1.2 ∧ z.1.2 ≤ v.1.2 := by
  obtain ⟨p₁, p₂, -⟩ :=
    @Quiver.Path.exists_eq_comp_of_mem_vertices _ ⟨(cauchyCutoffDigraph n M).AdjHom⟩ u v p z hz
  exact ⟨snd_le_of_cauchyCutoffWalk p₁, snd_le_of_cauchyCutoffWalk p₂⟩

private lemma vertices_quiver_cast {V : Type*} {Q : V → V → Type*} {a b a' b' : V}
    (ha : a = a') (hb : b = b') (r : TauCeti.ArrowWalk Q a b) :
    TauCeti.ArrowWalk.vertices (@Quiver.Path.cast V ⟨Q⟩ a b a' b' ha hb r) = r.vertices := by
  subst ha; subst hb; rfl

private def lowerWalkToLattice {n M : ℕ} {u v : ↥(cauchyCutoffBox n M : Set (ℤ × ℤ))}
    (p : TauCeti.ArrowWalk (cauchyCutoffDigraph n M).AdjHom u v) (hv : v.1.2 ≤ (n : ℤ)) :
    TauCeti.ArrowWalk latticeDigraph.AdjHom u.1 v.1 := by
  induction p with
  | nil => exact TauCeti.ArrowWalk.nil u.1
  | @cons b c q e ih =>
    have hb : b.1.2 ≤ (n : ℤ) := by
      rcases (cauchyDigraph_adj n b.1 c.1).mp (Digraph.induce_adj.mp e.down) with
        ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega
    refine (ih hb).cons ⟨?_⟩
    rcases (cauchyDigraph_adj n b.1 c.1).mp (Digraph.induce_adj.mp e.down) with
      ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩ | ⟨_, _, _, _⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · omega

private lemma vertices_lowerWalkToLattice {n M : ℕ} {u v : ↥(cauchyCutoffBox n M : Set (ℤ × ℤ))}
    (p : TauCeti.ArrowWalk (cauchyCutoffDigraph n M).AdjHom u v) (hv : v.1.2 ≤ (n : ℤ)) :
    (lowerWalkToLattice p hv).vertices = p.vertices.map Subtype.val := by
  induction p with
  | nil => rfl
  | cons q _ ih =>
    change ((lowerWalkToLattice q _).cons _).vertices = _
    rw [TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
      List.concat_eq_append, List.map_append, List.map_singleton, ih]

private lemma pathWeight_lowerWalkToLattice {R : Type*} [CommRing R] {n M : ℕ} (x y : ℤ → R)
    {u v : ↥(cauchyCutoffBox n M : Set (ℤ × ℤ))}
    (p : TauCeti.ArrowWalk (cauchyCutoffDigraph n M).AdjHom u v) (hv : v.1.2 ≤ (n : ℤ)) :
    latticeWalkWeight (mainWeight x) (lowerWalkToLattice p hv) =
      TauCeti.pathWeight (fun a b _ ↦ cauchyWeight n x y a.1 b.1) p := by
  induction p with
  | nil => change latticeWalkWeight (mainWeight x) (TauCeti.ArrowWalk.nil u.1) = _; simp
  | @cons b c q e ih =>
    change latticeWalkWeight (mainWeight x) ((lowerWalkToLattice q _).cons _) = _
    rw [latticeWalkWeight_cons, TauCeti.pathWeight_cons, ih]; congr 1
    rcases (cauchyDigraph_adj n b.1 c.1).mp (Digraph.induce_adj.mp e.down) with
      ⟨h1, _, _, _⟩ | ⟨h1, _, _, _⟩ | ⟨_, _, _, _⟩
    · simp [mainWeight_def, cauchyWeight_def, h1, show b.1.1 ≠ b.1.1 + 1 by omega,
        show b.1.1 ≠ b.1.1 - 1 by omega]
    · simp [mainWeight_def, cauchyWeight_def, h1]
    · omega

private def latticeToLowerWalk {n M : ℕ} {a b : ℤ × ℤ}
    (q : TauCeti.ArrowWalk latticeDigraph.AdjHom a b)
    (ha : a ∈ cauchyCutoffBox n M) (hb : b ∈ cauchyCutoffBox n M) (hbn : b.2 ≤ (n : ℤ)) :
    TauCeti.ArrowWalk (cauchyCutoffDigraph n M).AdjHom ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction q with
  | nil => exact TauCeti.ArrowWalk.nil (⟨a, ha⟩ : ↥(cauchyCutoffBox n M : Set (ℤ × ℤ)))
  | @cons mid c q' e ih =>
    have hmid_box : mid ∈ cauchyCutoffBox n M := by
      have := fst_le_and_snd_le_of_latticeWalk q'
      have := mem_cauchyCutoffBox.mp ha; have := mem_cauchyCutoffBox.mp hb
      rcases (latticeDigraph_adj mid c).mp e.down with ⟨_, _⟩ | ⟨_, _⟩ <;>
        exact mem_cauchyCutoffBox.mpr ⟨by omega, by omega, by omega, by omega⟩
    have hmid_n : mid.2 ≤ (n : ℤ) := by
      rcases (latticeDigraph_adj mid c).mp e.down with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    refine (ih hmid_box hmid_n).cons ⟨Digraph.induce_adj.mpr ?_⟩
    have hm' := mem_cauchyCutoffBox.mp hmid_box; have := mem_cauchyCutoffBox.mp hb
    rcases (latticeDigraph_adj mid c).mp e.down with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · exact Or.inr (Or.inl ⟨h1', h2', hm'.2.2.1, hmid_n⟩)
    · exact Or.inl ⟨h1', h2', hm'.2.2.1, by dsimp; omega⟩

private lemma vertices_latticeToLowerWalk {n M : ℕ} {a b : ℤ × ℤ}
    (q : TauCeti.ArrowWalk latticeDigraph.AdjHom a b)
    (ha : a ∈ cauchyCutoffBox n M) (hb : b ∈ cauchyCutoffBox n M) (hbn : b.2 ≤ (n : ℤ)) :
    (latticeToLowerWalk q ha hb hbn).vertices.map Subtype.val = q.vertices := by
  induction q with
  | nil => rfl
  | cons q' _ ih =>
    change ((latticeToLowerWalk q' ha _ _).cons _).vertices.map Subtype.val = _
    rw [TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
      List.concat_eq_append, List.map_append, List.map_singleton, ih]

/-- Equivalence between lower-half walks (`v.1.2 ≤ n`) in `cauchyCutoffDigraph n M` and
`latticeDigraph` walks from `u.1` to `v.1`. -/
@[no_expose] def lowerWalkEquivLattice {n M : ℕ} {u v : ↥(cauchyCutoffBox n M : Set (ℤ × ℤ))}
    (hv : v.1.2 ≤ (n : ℤ)) :
    TauCeti.ArrowWalk (cauchyCutoffDigraph n M).AdjHom u v ≃
      TauCeti.ArrowWalk latticeDigraph.AdjHom u.1 v.1 where
  toFun p := lowerWalkToLattice p hv
  invFun q := latticeToLowerWalk q u.2 v.2 hv
  left_inv p := TauCeti.ArrowWalk.vertices_injective <|
    (List.map_injective_iff.mpr Subtype.val_injective) <| by
      rw [vertices_latticeToLowerWalk, vertices_lowerWalkToLattice]
  right_inv q := TauCeti.ArrowWalk.vertices_injective <| by
    rw [vertices_lowerWalkToLattice, vertices_latticeToLowerWalk]

theorem pathWeight_lowerWalkEquivLattice {R : Type*} [CommRing R] {n M : ℕ} (x y : ℤ → R)
    {u v : ↥(cauchyCutoffBox n M : Set (ℤ × ℤ))} (hv : v.1.2 ≤ (n : ℤ))
    (p : TauCeti.ArrowWalk (cauchyCutoffDigraph n M).AdjHom u v) :
    TauCeti.pathWeight (fun a b _ ↦ mainWeight x a b) (lowerWalkEquivLattice hv p) =
      TauCeti.pathWeight (fun a b _ ↦ cauchyWeight n x y a.1 b.1) p := by
  dsimp only [lowerWalkEquivLattice, Equiv.coe_fn_mk]
  exact (latticeWalkWeight_def (mainWeight x) _).symm.trans (pathWeight_lowerWalkToLattice x y p hv)

theorem areVertexDisjoint_lowerWalkEquivLattice_iff {n M : ℕ}
    {u₁ v₁ u₂ v₂ : ↥(cauchyCutoffBox n M : Set (ℤ × ℤ))}
    (hv₁ : v₁.1.2 ≤ (n : ℤ)) (hv₂ : v₂.1.2 ≤ (n : ℤ))
    (p₁ : TauCeti.ArrowWalk (cauchyCutoffDigraph n M).AdjHom u₁ v₁)
    (p₂ : TauCeti.ArrowWalk (cauchyCutoffDigraph n M).AdjHom u₂ v₂) :
    TauCeti.AreVertexDisjoint (lowerWalkEquivLattice hv₁ p₁) (lowerWalkEquivLattice hv₂ p₂) ↔
      TauCeti.AreVertexDisjoint p₁ p₂ := by
  simp only [TauCeti.areVertexDisjoint_iff]
  dsimp only [lowerWalkEquivLattice, Equiv.coe_fn_mk]
  rw [vertices_lowerWalkToLattice, vertices_lowerWalkToLattice]
  constructor
  · intro h z hz₁ hz₂
    exact h z.1 (List.mem_map_of_mem hz₁) (List.mem_map_of_mem hz₂)
  · intro h z hz₁ hz₂
    obtain ⟨w₁, hw₁, rfl⟩ := List.mem_map.mp hz₁
    obtain ⟨w₂, hw₂, hweq⟩ := List.mem_map.mp hz₂
    exact h w₁ hw₁ (Subtype.ext hweq.symm ▸ hw₂)

/-- Reflection `(i, j) ↦ (i, 2n + 1 - j)` swapping the upper and lower strips. -/
def reflectPoint (n : ℕ) (z : ℤ × ℤ) : ℤ × ℤ := (z.1, 2 * (n : ℤ) + 1 - z.2)

theorem reflectPoint_def (n : ℕ) (z : ℤ × ℤ) :
    reflectPoint n z = (z.1, 2 * (n : ℤ) + 1 - z.2) := rfl

@[simp, grind =]
theorem reflectPoint_invol (n : ℕ) (z : ℤ × ℤ) : reflectPoint n (reflectPoint n z) = z :=
  Prod.ext rfl (by dsimp [reflectPoint]; omega)

theorem reflectPoint_mem_box {n M : ℕ} {z : ℤ × ℤ} (hz : z ∈ cauchyCutoffBox n M) :
    reflectPoint n z ∈ cauchyCutoffBox n M := by
  rw [mem_cauchyCutoffBox] at hz ⊢; dsimp [reflectPoint]; omega

private def upperWalkToLattice {n M : ℕ} {u v : ↥(cauchyCutoffBox n M : Set (ℤ × ℤ))}
    (p : TauCeti.ArrowWalk (cauchyCutoffDigraph n M).AdjHom u v) (hu : (n : ℤ) + 1 ≤ u.1.2) :
    TauCeti.ArrowWalk latticeDigraph.AdjHom (reflectPoint n v.1) (reflectPoint n u.1) := by
  induction p with
  | nil => exact TauCeti.ArrowWalk.nil (reflectPoint n u.1)
  | @cons b c q e ih =>
    have := le_trans hu (snd_le_of_cauchyCutoffWalk q)
    refine ((TauCeti.ArrowWalk.nil (reflectPoint n c.1)).cons ⟨?_⟩).comp ih
    rcases (cauchyDigraph_adj n b.1 c.1).mp (Digraph.induce_adj.mp e.down) with
      ⟨h1, h2, _, _⟩ | ⟨_, _, _, _⟩ | ⟨h1, h2, _, _⟩
    · exact Or.inr ⟨h1.symm, by dsimp [reflectPoint]; omega⟩
    · omega
    · exact Or.inl ⟨by dsimp [reflectPoint]; omega, by dsimp [reflectPoint]; omega⟩

private lemma vertices_upperWalkToLattice {n M : ℕ} {u v : ↥(cauchyCutoffBox n M : Set (ℤ × ℤ))}
    (p : TauCeti.ArrowWalk (cauchyCutoffDigraph n M).AdjHom u v) (hu : (n : ℤ) + 1 ≤ u.1.2) :
    (upperWalkToLattice p hu).vertices = (p.vertices.map fun z ↦ reflectPoint n z.1).reverse := by
  induction p with
  | nil => rfl
  | @cons b c q _ ih =>
    change (((TauCeti.ArrowWalk.nil (reflectPoint n c.1)).cons _).comp
      (upperWalkToLattice q hu)).vertices = _
    rw [TauCeti.ArrowWalk.vertices_nil_cons_comp, TauCeti.ArrowWalk.vertices_cons,
      List.concat_eq_append, List.map_append, List.map_singleton, List.reverse_append,
      List.reverse_singleton, List.singleton_append, ih]

private lemma pathWeight_upperWalkToLattice {R : Type*} [CommRing R] {n M : ℕ} (x y : ℤ → R)
    {u v : ↥(cauchyCutoffBox n M : Set (ℤ × ℤ))}
    (p : TauCeti.ArrowWalk (cauchyCutoffDigraph n M).AdjHom u v) (hu : (n : ℤ) + 1 ≤ u.1.2) :
    latticeWalkWeight (mainWeight y) (upperWalkToLattice p hu) =
      TauCeti.pathWeight (fun a b _ ↦ cauchyWeight n x y a.1 b.1) p := by
  induction p with
  | nil => change latticeWalkWeight (mainWeight y) (TauCeti.ArrowWalk.nil _) = _; simp
  | @cons b c q e ih =>
    have := le_trans hu (snd_le_of_cauchyCutoffWalk q)
    change latticeWalkWeight (mainWeight y)
      (((TauCeti.ArrowWalk.nil (reflectPoint n c.1)).cons _).comp (upperWalkToLattice q hu)) = _
    rw [latticeWalkWeight_comp, latticeWalkWeight_cons, latticeWalkWeight_nil, one_mul,
      TauCeti.pathWeight_cons, ih, mul_comm]; congr 1
    rcases (cauchyDigraph_adj n b.1 c.1).mp (Digraph.induce_adj.mp e.down) with
      ⟨h1, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨h1, h2, _, _⟩
    · simp [mainWeight_def, cauchyWeight_def, reflectPoint, h1,
        show b.1.1 ≠ b.1.1 + 1 by omega, show b.1.1 ≠ b.1.1 - 1 by omega]
    · omega
    · rw [mainWeight_def, cauchyWeight_def,
        ite_eq_left_iff.mpr fun hne ↦ absurd (by dsimp [reflectPoint]; omega) hne,
        ite_eq_right_iff.mpr fun _ ↦ absurd (by omega : b.1.1 + 1 = c.1.1) (by omega),
        ite_eq_left_iff.mpr fun hne ↦ absurd h1 hne]
      dsimp only [reflectPoint]; rw [h2]; congr 2; ring

private def latticeToUpperWalk {n M : ℕ} {a b : ℤ × ℤ}
    (q : TauCeti.ArrowWalk latticeDigraph.AdjHom a b)
    (ha : a ∈ cauchyCutoffBox n M) (hb : b ∈ cauchyCutoffBox n M) (hbn : b.2 ≤ (n : ℤ)) :
    TauCeti.ArrowWalk (cauchyCutoffDigraph n M).AdjHom
      ⟨reflectPoint n b, reflectPoint_mem_box hb⟩ ⟨reflectPoint n a, reflectPoint_mem_box ha⟩ := by
  induction q with
  | nil =>
    exact TauCeti.ArrowWalk.nil
      (⟨reflectPoint n a, reflectPoint_mem_box ha⟩ : ↥(cauchyCutoffBox n M : Set (ℤ × ℤ)))
  | @cons mid c q' e ih =>
    have hmid_box : mid ∈ cauchyCutoffBox n M := by
      have := fst_le_and_snd_le_of_latticeWalk q'
      have := mem_cauchyCutoffBox.mp ha; have := mem_cauchyCutoffBox.mp hb
      rcases (latticeDigraph_adj mid c).mp e.down with ⟨_, _⟩ | ⟨_, _⟩ <;>
        exact mem_cauchyCutoffBox.mpr ⟨by omega, by omega, by omega, by omega⟩
    have hmid_n : mid.2 ≤ (n : ℤ) := by
      rcases (latticeDigraph_adj mid c).mp e.down with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    refine ((TauCeti.ArrowWalk.nil ⟨reflectPoint n c, reflectPoint_mem_box hb⟩).cons
      ⟨Digraph.induce_adj.mpr ?_⟩).comp (ih hmid_box hmid_n)
    have := mem_cauchyCutoffBox.mp hmid_box; have := mem_cauchyCutoffBox.mp hb
    rcases (latticeDigraph_adj mid c).mp e.down with ⟨_, _⟩ | ⟨_, _⟩
    · exact Or.inr (Or.inr ⟨by dsimp [reflectPoint]; omega, by dsimp [reflectPoint]; omega,
        by dsimp [reflectPoint]; omega, by dsimp [reflectPoint]; omega⟩)
    · exact Or.inl ⟨by dsimp [reflectPoint]; omega, by dsimp [reflectPoint]; omega,
        by dsimp [reflectPoint]; omega, by dsimp [reflectPoint]; omega⟩

private lemma vertices_latticeToUpperWalk {n M : ℕ} {a b : ℤ × ℤ}
    (q : TauCeti.ArrowWalk latticeDigraph.AdjHom a b)
    (ha : a ∈ cauchyCutoffBox n M) (hb : b ∈ cauchyCutoffBox n M) (hbn : b.2 ≤ (n : ℤ)) :
    (latticeToUpperWalk q ha hb hbn).vertices.map Subtype.val =
      (q.vertices.map (reflectPoint n)).reverse := by
  induction q with
  | nil => rfl
  | @cons mid c q' _ ih =>
    change (((TauCeti.ArrowWalk.nil ⟨reflectPoint n c, reflectPoint_mem_box hb⟩).cons _).comp
      (latticeToUpperWalk q' ha _ _)).vertices.map Subtype.val = _
    rw [TauCeti.ArrowWalk.vertices_nil_cons_comp, List.map_cons, TauCeti.ArrowWalk.vertices_cons,
      List.concat_eq_append, List.map_append, List.map_singleton, List.reverse_append,
      List.reverse_singleton, List.singleton_append, ih]

/-- Equivalence between upper-half walks (`n + 1 ≤ u.1.2`) in `cauchyCutoffDigraph n M` and
reflected `latticeDigraph` walks from `reflectPoint n v.1` to `reflectPoint n u.1`. -/
@[no_expose] def upperWalkEquivLattice {n M : ℕ} {u v : ↥(cauchyCutoffBox n M : Set (ℤ × ℤ))}
    (hu : (n : ℤ) + 1 ≤ u.1.2) :
    TauCeti.ArrowWalk (cauchyCutoffDigraph n M).AdjHom u v ≃
      TauCeti.ArrowWalk latticeDigraph.AdjHom (reflectPoint n v.1) (reflectPoint n u.1) where
  toFun p := upperWalkToLattice p hu
  invFun q := @Quiver.Path.cast _ ⟨(cauchyCutoffDigraph n M).AdjHom⟩ _ _ _ _
    (Subtype.ext (reflectPoint_invol n u.1)) (Subtype.ext (reflectPoint_invol n v.1))
    (latticeToUpperWalk q (reflectPoint_mem_box v.2) (reflectPoint_mem_box u.2)
      (by dsimp [reflectPoint]; omega))
  left_inv p := TauCeti.ArrowWalk.vertices_injective <|
    (List.map_injective_iff.mpr Subtype.val_injective) <| by
      rw [vertices_quiver_cast, vertices_latticeToUpperWalk, vertices_upperWalkToLattice,
        List.map_reverse, List.reverse_reverse, List.map_map]
      exact List.map_congr_left fun _ _ ↦ by simp
  right_inv q := TauCeti.ArrowWalk.vertices_injective <| by
    rw [vertices_upperWalkToLattice, vertices_quiver_cast,
      show ∀ l : List ↥(cauchyCutoffBox n M : Set (ℤ × ℤ)),
        l.map (fun z ↦ reflectPoint n z.1) = (l.map Subtype.val).map (reflectPoint n) from
        fun _ ↦ by rw [List.map_map]; rfl,
      vertices_latticeToUpperWalk, List.map_reverse, List.reverse_reverse, List.map_map]
    conv_rhs => rw [← List.map_id q.vertices]
    exact List.map_congr_left fun _ _ ↦ by simp

theorem pathWeight_upperWalkEquivLattice {R : Type*} [CommRing R] {n M : ℕ} (x y : ℤ → R)
    {u v : ↥(cauchyCutoffBox n M : Set (ℤ × ℤ))} (hu : (n : ℤ) + 1 ≤ u.1.2)
    (p : TauCeti.ArrowWalk (cauchyCutoffDigraph n M).AdjHom u v) :
    TauCeti.pathWeight (fun a b _ ↦ mainWeight y a b) (upperWalkEquivLattice hu p) =
      TauCeti.pathWeight (fun a b _ ↦ cauchyWeight n x y a.1 b.1) p := by
  dsimp only [upperWalkEquivLattice, Equiv.coe_fn_mk]
  exact (latticeWalkWeight_def (mainWeight y) _).symm.trans (pathWeight_upperWalkToLattice x y p hu)

theorem areVertexDisjoint_upperWalkEquivLattice_iff {n M : ℕ}
    {u₁ v₁ u₂ v₂ : ↥(cauchyCutoffBox n M : Set (ℤ × ℤ))}
    (hu₁ : (n : ℤ) + 1 ≤ u₁.1.2) (hu₂ : (n : ℤ) + 1 ≤ u₂.1.2)
    (p₁ : TauCeti.ArrowWalk (cauchyCutoffDigraph n M).AdjHom u₁ v₁)
    (p₂ : TauCeti.ArrowWalk (cauchyCutoffDigraph n M).AdjHom u₂ v₂) :
    TauCeti.AreVertexDisjoint (upperWalkEquivLattice hu₁ p₁) (upperWalkEquivLattice hu₂ p₂) ↔
      TauCeti.AreVertexDisjoint p₁ p₂ := by
  simp only [TauCeti.areVertexDisjoint_iff]
  dsimp only [upperWalkEquivLattice, Equiv.coe_fn_mk]
  rw [vertices_upperWalkToLattice, vertices_upperWalkToLattice]
  constructor
  · intro h z hz₁ hz₂
    exact h (reflectPoint n z.1) (List.mem_reverse.mpr (List.mem_map_of_mem hz₁))
      (List.mem_reverse.mpr (List.mem_map_of_mem hz₂))
  · intro h z hz₁ hz₂
    obtain ⟨w₁, hw₁, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hz₁)
    obtain ⟨w₂, hw₂, hweq⟩ := List.mem_map.mp (List.mem_reverse.mp hz₂)
    have hweq' : w₁ = w₂ := Subtype.ext <| by
      have := congrArg (reflectPoint n) hweq.symm
      simpa using this
    exact h w₁ hw₁ (hweq' ▸ hw₂)

/-- Lower cut vertex `((c : ℤ) + 1, n)` on row `y = n` inside `cauchyCutoffBox n M`. -/
def cutLowerVertex (n M : ℕ) (hn : 1 ≤ n) (c : Fin (M + 1)) :
    ↥(cauchyCutoffBox n M : Set (ℤ × ℤ)) :=
  ⟨((c : ℤ) + 1, (n : ℤ)), mem_cauchyCutoffBox.mpr ⟨by omega, by omega, by omega, by omega⟩⟩

@[simp, grind =]
theorem cutLowerVertex_coe (n M : ℕ) (hn : 1 ≤ n) (c : Fin (M + 1)) :
    (cutLowerVertex n M hn c).1 = ((c : ℤ) + 1, (n : ℤ)) := rfl

/-- Upper cut vertex `((c : ℤ) + 1, n + 1)` on row `y = n + 1` inside `cauchyCutoffBox n M`. -/
def cutUpperVertex (n M : ℕ) (hn : 1 ≤ n) (c : Fin (M + 1)) :
    ↥(cauchyCutoffBox n M : Set (ℤ × ℤ)) :=
  ⟨((c : ℤ) + 1, (n : ℤ) + 1), mem_cauchyCutoffBox.mpr ⟨by omega, by omega, by omega, by omega⟩⟩

@[simp, grind =]
theorem cutUpperVertex_coe (n M : ℕ) (hn : 1 ≤ n) (c : Fin (M + 1)) :
    (cutUpperVertex n M hn c).1 = ((c : ℤ) + 1, (n : ℤ) + 1) := rfl

/-- Single vertical bridge edge `((c : ℤ) + 1, n) → ((c : ℤ) + 1, n + 1)` crossing `y = n + 1/2`. -/
def cutBridgeWalk (n M : ℕ) (hn : 1 ≤ n) (c : Fin (M + 1)) :
    TauCeti.ArrowWalk (cauchyCutoffDigraph n M).AdjHom
      (cutLowerVertex n M hn c) (cutUpperVertex n M hn c) :=
  (TauCeti.ArrowWalk.nil _).cons ⟨Digraph.induce_adj.mpr
    (Or.inl ⟨rfl, rfl, by dsimp [cutLowerVertex]; omega, by dsimp [cutLowerVertex]; omega⟩)⟩

theorem vertices_cutComp {n M : ℕ} (hn : 1 ≤ n) (c : Fin (M + 1))
    {u v : ↥(cauchyCutoffBox n M : Set (ℤ × ℤ))}
    (p₁ : TauCeti.ArrowWalk (cauchyCutoffDigraph n M).AdjHom u (cutLowerVertex n M hn c))
    (p₂ : TauCeti.ArrowWalk (cauchyCutoffDigraph n M).AdjHom (cutUpperVertex n M hn c) v) :
    (p₁.comp ((cutBridgeWalk n M hn c).comp p₂)).vertices = p₁.vertices ++ p₂.vertices := by
  rw [TauCeti.ArrowWalk.vertices_comp, cutBridgeWalk, TauCeti.ArrowWalk.vertices_nil_cons_comp,
    show cutLowerVertex n M hn c :: p₂.vertices = [cutLowerVertex n M hn c] ++ p₂.vertices from rfl,
    ← List.append_assoc,
    @Quiver.Path.dropLast_append_end_eq _ ⟨(cauchyCutoffDigraph n M).AdjHom⟩ u _ p₁]

theorem cauchyCutWalk_bijective {n M : ℕ} (hn : 1 ≤ n)
    {u v : ↥(cauchyCutoffBox n M : Set (ℤ × ℤ))}
    (hu : u.1.2 ≤ (n : ℤ)) (hv : (n : ℤ) + 1 ≤ v.1.2) :
    Function.Bijective
      (fun (s : Σ c : Fin (M + 1),
          TauCeti.ArrowWalk (cauchyCutoffDigraph n M).AdjHom u (cutLowerVertex n M hn c) ×
          TauCeti.ArrowWalk (cauchyCutoffDigraph n M).AdjHom (cutUpperVertex n M hn c) v) ↦
        s.2.1.comp ((cutBridgeWalk n M hn s.1).comp s.2.2)) := by
  let _ : _root_.Quiver ↥(cauchyCutoffBox n M : Set (ℤ × ℤ)) := ⟨(cauchyCutoffDigraph n M).AdjHom⟩
  have hlen_le : ∀ {c₁ c₂ : Fin (M + 1)}
      {p₁ : TauCeti.ArrowWalk (cauchyCutoffDigraph n M).AdjHom u (cutLowerVertex n M hn c₁)}
      {p₂ : TauCeti.ArrowWalk (cauchyCutoffDigraph n M).AdjHom (cutUpperVertex n M hn c₁) v}
      {q₁ : TauCeti.ArrowWalk (cauchyCutoffDigraph n M).AdjHom u (cutLowerVertex n M hn c₂)}
      {q₂ : TauCeti.ArrowWalk (cauchyCutoffDigraph n M).AdjHom (cutUpperVertex n M hn c₂) v},
      p₁.comp ((cutBridgeWalk n M hn c₁).comp p₂) = q₁.comp ((cutBridgeWalk n M hn c₂).comp q₂) →
        p₁.length ≤ q₁.length := by
    intro c₁ c₂ p₁ p₂ q₁ q₂ heq; by_contra hlt
    have hv_eq := congrArg TauCeti.ArrowWalk.vertices heq
    rw [vertices_cutComp, vertices_cutComp] at hv_eq
    have hidx := congrArg (fun l ↦ l[q₁.length + 1]?) hv_eq
    have hp_len : p₁.vertices.length = p₁.length + 1 := Quiver.Path.vertices_length p₁
    have hq_len : q₁.vertices.length = q₁.length + 1 := Quiver.Path.vertices_length q₁
    have hlt_p : q₁.length + 1 < p₁.vertices.length := by omega
    have hlhs : (p₁.vertices ++ p₂.vertices)[q₁.length + 1]? =
        some (p₁.vertices[q₁.length + 1]'hlt_p) := by
      rw [List.getElem?_append_left hlt_p, List.getElem?_eq_getElem hlt_p]
    have hrhs : (q₁.vertices ++ q₂.vertices)[q₁.length + 1]? = some (cutUpperVertex n M hn c₂) := by
      rw [List.getElem?_append_right (by omega), hq_len, Nat.sub_self, ← List.head?_eq_getElem?]
      exact @Quiver.Path.vertices_head? _ ⟨(cauchyCutoffDigraph n M).AdjHom⟩ _ _ q₂
    have hmem_p : cutUpperVertex n M hn c₂ ∈ p₁.vertices := by
      rw [← Option.some.inj (hlhs.symm.trans (hidx.trans hrhs))]; exact List.getElem_mem _
    have hmem := (snd_le_of_mem_vertices_cauchyCutoffWalk p₁ hmem_p).2
    dsimp [cutLowerVertex, cutUpperVertex] at hmem; omega
  refine ⟨?_, fun p ↦ ?_⟩
  · rintro ⟨c₁, p₁, p₂⟩ ⟨c₂, q₁, q₂⟩ h
    have hlen : p₁.length = q₁.length := le_antisymm (hlen_le h) (hlen_le h.symm)
    have hlt₁ : p₁.length < (p₁.comp ((cutBridgeWalk n M hn c₁).comp p₂)).vertices.length := by
      simp [cutBridgeWalk]
    have hlt₂ : q₁.length < (q₁.comp ((cutBridgeWalk n M hn c₂).comp q₂)).vertices.length := by
      simp [cutBridgeWalk]
    have hv₁ := @Quiver.Path.vertices_comp_get_length_eq _ ⟨(cauchyCutoffDigraph n M).AdjHom⟩
      _ _ _ p₁ ((cutBridgeWalk n M hn c₁).comp p₂) hlt₁
    have hv₂ := @Quiver.Path.vertices_comp_get_length_eq _ ⟨(cauchyCutoffDigraph n M).AdjHom⟩
      _ _ _ q₁ ((cutBridgeWalk n M hn c₂).comp q₂) hlt₂
    have hmid : (p₁.comp ((cutBridgeWalk n M hn c₁).comp p₂)).vertices[p₁.length]'hlt₁ =
        (q₁.comp ((cutBridgeWalk n M hn c₂).comp q₂)).vertices[q₁.length]'hlt₂ := by
      simp [congrArg TauCeti.ArrowWalk.vertices h, hlen]
    have hc_eq : c₁ = c₂ := Fin.ext (by
      have h1 := congrArg (fun z : ↥(cauchyCutoffBox n M : Set (ℤ × ℤ)) ↦ z.1.1)
        (hv₁.symm.trans (hmid.trans hv₂))
      dsimp [cutLowerVertex] at h1; omega)
    subst hc_eq
    obtain ⟨rfl, htail⟩ := (@Quiver.Path.comp_inj' _ ⟨(cauchyCutoffDigraph n M).AdjHom⟩ _ _ _
      p₁ q₁ _ _ hlen).mp h
    obtain ⟨-, rfl⟩ := (@Quiver.Path.comp_inj' _ ⟨(cauchyCutoffDigraph n M).AdjHom⟩ _ _ _
      (cutBridgeWalk n M hn c₁) (cutBridgeWalk n M hn c₁) p₂ q₂ rfl).mp htail
    rfl
  · obtain ⟨a, b, e, he_mem, haC, hbC⟩ :=
      TauCeti.ArrowWalk.exists_mem_arrows_source_mem_target_notMem
        (C := {z : ↥(cauchyCutoffBox n M : Set (ℤ × ℤ)) | z.1.2 ≤ (n : ℤ)}) p hu
        (not_le_of_gt (by omega : (n : ℤ) < v.1.2))
    change a.1.2 ≤ (n : ℤ) at haC; change ¬ (b.1.2 ≤ (n : ℤ)) at hbC
    rcases (cauchyDigraph_adj n a.1 b.1).mp (Digraph.induce_adj.mp e.down) with
      ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩
    · have := mem_cauchyCutoffBox.mp a.2
      let c₀ : Fin (M + 1) := ⟨(a.1.1 - 1).toNat, by omega⟩
      have ha_eq : a = cutLowerVertex n M hn c₀ := Subtype.ext (Prod.ext
        (by dsimp [cutLowerVertex, c₀]; omega) (by dsimp [cutLowerVertex]; omega))
      have hb_eq : b = cutUpperVertex n M hn c₀ := Subtype.ext (Prod.ext
        (by dsimp [cutUpperVertex, c₀]; omega) (by dsimp [cutUpperVertex]; omega))
      revert e he_mem; rw [ha_eq, hb_eq]; intro e he_mem
      obtain ⟨p₁, p₂, hp⟩ := TauCeti.ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows he_mem
      exact ⟨⟨c₀, p₁, p₂⟩, hp.symm⟩
    · omega
    · omega

/-- Equivalence decomposing walks from `u` (`u.1.2 ≤ n`) to `v` (`n + 1 ≤ v.1.2`) across the
horizontal cut `y = n + 1/2`. -/
noncomputable def cauchyCutWalkEquiv (n M : ℕ) (hn : 1 ≤ n)
    {u v : ↥(cauchyCutoffBox n M : Set (ℤ × ℤ))}
    (hu : u.1.2 ≤ (n : ℤ)) (hv : (n : ℤ) + 1 ≤ v.1.2) :
    (Σ c : Fin (M + 1),
        TauCeti.ArrowWalk (cauchyCutoffDigraph n M).AdjHom u (cutLowerVertex n M hn c) ×
        TauCeti.ArrowWalk (cauchyCutoffDigraph n M).AdjHom (cutUpperVertex n M hn c) v) ≃
      TauCeti.ArrowWalk (cauchyCutoffDigraph n M).AdjHom u v :=
  Equiv.ofBijective _ (cauchyCutWalk_bijective hn hu hv)

theorem cauchyCutWalkEquiv_apply {n M : ℕ} (hn : 1 ≤ n)
    {u v : ↥(cauchyCutoffBox n M : Set (ℤ × ℤ))}
    (hu : u.1.2 ≤ (n : ℤ)) (hv : (n : ℤ) + 1 ≤ v.1.2)
    (s : Σ c : Fin (M + 1),
        TauCeti.ArrowWalk (cauchyCutoffDigraph n M).AdjHom u (cutLowerVertex n M hn c) ×
        TauCeti.ArrowWalk (cauchyCutoffDigraph n M).AdjHom (cutUpperVertex n M hn c) v) :
    cauchyCutWalkEquiv n M hn hu hv s = s.2.1.comp ((cutBridgeWalk n M hn s.1).comp s.2.2) := rfl

theorem pathWeight_cauchyCutWalkEquiv {R : Type*} [CommRing R] {n M : ℕ} (hn : 1 ≤ n)
    (x y : ℤ → R) {u v : ↥(cauchyCutoffBox n M : Set (ℤ × ℤ))}
    (hu : u.1.2 ≤ (n : ℤ)) (hv : (n : ℤ) + 1 ≤ v.1.2)
    (s : Σ c : Fin (M + 1),
        TauCeti.ArrowWalk (cauchyCutoffDigraph n M).AdjHom u (cutLowerVertex n M hn c) ×
        TauCeti.ArrowWalk (cauchyCutoffDigraph n M).AdjHom (cutUpperVertex n M hn c) v) :
    TauCeti.pathWeight (fun a b _ ↦ cauchyWeight n x y a.1 b.1)
        (cauchyCutWalkEquiv n M hn hu hv s) =
      TauCeti.pathWeight (fun a b _ ↦ cauchyWeight n x y a.1 b.1) s.2.1 *
        TauCeti.pathWeight (fun a b _ ↦ cauchyWeight n x y a.1 b.1) s.2.2 := by
  rw [cauchyCutWalkEquiv_apply, TauCeti.pathWeight_comp, TauCeti.pathWeight_comp, cutBridgeWalk,
    TauCeti.pathWeight_cons, TauCeti.pathWeight_nil, one_mul]
  have hw : cauchyWeight n x y (cutLowerVertex n M hn s.1).1 (cutUpperVertex n M hn s.1).1 = 1 := by
    rw [cutLowerVertex_coe, cutUpperVertex_coe, cauchyWeight_up]
  rw [hw, one_mul]

theorem areVertexDisjoint_cauchyCutWalkEquiv_iff {n M : ℕ} (hn : 1 ≤ n)
    {u₁ u₂ v₁ v₂ : ↥(cauchyCutoffBox n M : Set (ℤ × ℤ))}
    (hu₁ : u₁.1.2 ≤ (n : ℤ)) (hv₁ : (n : ℤ) + 1 ≤ v₁.1.2)
    (hu₂ : u₂.1.2 ≤ (n : ℤ)) (hv₂ : (n : ℤ) + 1 ≤ v₂.1.2)
    (s₁ : Σ c : Fin (M + 1),
        TauCeti.ArrowWalk (cauchyCutoffDigraph n M).AdjHom u₁ (cutLowerVertex n M hn c) ×
        TauCeti.ArrowWalk (cauchyCutoffDigraph n M).AdjHom (cutUpperVertex n M hn c) v₁)
    (s₂ : Σ c : Fin (M + 1),
        TauCeti.ArrowWalk (cauchyCutoffDigraph n M).AdjHom u₂ (cutLowerVertex n M hn c) ×
        TauCeti.ArrowWalk (cauchyCutoffDigraph n M).AdjHom (cutUpperVertex n M hn c) v₂) :
    TauCeti.AreVertexDisjoint (cauchyCutWalkEquiv n M hn hu₁ hv₁ s₁)
        (cauchyCutWalkEquiv n M hn hu₂ hv₂ s₂) ↔
      TauCeti.AreVertexDisjoint s₁.2.1 s₂.2.1 ∧ TauCeti.AreVertexDisjoint s₁.2.2 s₂.2.2 := by
  simp only [TauCeti.areVertexDisjoint_iff, cauchyCutWalkEquiv_apply, vertices_cutComp,
    List.mem_append]
  constructor
  · intro h
    exact ⟨fun z hz₁ hz₂ ↦ h z (.inl hz₁) (.inl hz₂),
      fun z hz₁ hz₂ ↦ h z (.inr hz₁) (.inr hz₂)⟩
  · rintro ⟨h1, h2⟩ z (hz₁ | hz₁) (hz₂ | hz₂)
    · exact h1 z hz₁ hz₂
    · have := (snd_le_of_mem_vertices_cauchyCutoffWalk s₁.2.1 hz₁).2
      have := (snd_le_of_mem_vertices_cauchyCutoffWalk s₂.2.2 hz₂).1
      rw [cutLowerVertex_coe] at *; rw [cutUpperVertex_coe] at *; omega
    · have := (snd_le_of_mem_vertices_cauchyCutoffWalk s₁.2.2 hz₁).1
      have := (snd_le_of_mem_vertices_cauchyCutoffWalk s₂.2.1 hz₂).2
      rw [cutLowerVertex_coe] at *; rw [cutUpperVertex_coe] at *; omega
    · exact h2 z hz₁ hz₂

/-- **Horizontal cut formula along `y = n + 1/2`** for `cauchyCutoffPathWeightSum`. -/
theorem cauchyCutoffPathWeightSum_eq_sum_cut {R : Type*} [CommRing R] (n M : ℕ) (x y : ℤ → R)
    (i j : Fin n) :
    cauchyCutoffPathWeightSum n M x y (cauchyCutoffSource n M i) (cauchyCutoffTarget n M j) =
      ∑ k : Fin (M + 1),
        latticePathWeightSum (mainWeight x) (1, (i : ℤ) + 1) ((k : ℤ) + 1, (n : ℤ)) *
          latticePathWeightSum (mainWeight y) (1, (j : ℤ) + 1) ((k : ℤ) + 1, (n : ℤ)) := by
  classical
  have hn : 1 ≤ n := by have := i.isLt; omega
  have hQ := Digraph.isAcyclic_iff_quiverIsAcyclic.mp (isAcyclic_cauchyCutoffDigraph n M)
  let u := cauchyCutoffSource n M i; let v := cauchyCutoffTarget n M j
  have hu : u.1.2 ≤ (n : ℤ) := by have := i.isLt; simp [u]; omega
  have hv : (n : ℤ) + 1 ≤ v.1.2 := by have := j.isLt; simp [v]; omega
  let e := cauchyCutWalkEquiv n M hn hu hv
  let _ := fun c : Fin (M + 1) ↦
    @Fintype.ofFinite _ (TauCeti.finite_arrowWalk_of_isAcyclic hQ u (cutLowerVertex n M hn c))
  let _ := fun c : Fin (M + 1) ↦
    @Fintype.ofFinite _ (TauCeti.finite_arrowWalk_of_isAcyclic hQ (cutUpperVertex n M hn c) v)
  rw [cauchyCutoffPathWeightSum_def, TauCeti.totalPathWeight_def,
    ← Finset.sum_coe_sort (TauCeti.arrowWalkFinset hQ u v)]
  let eFin : _ ≃ ↥(TauCeti.arrowWalkFinset hQ u v) :=
    ⟨fun s ↦ ⟨e s, TauCeti.mem_arrowWalkFinset hQ _⟩, fun p ↦ e.symm p.1,
      fun s ↦ e.symm_apply_apply s, fun p ↦ Subtype.ext (e.apply_symm_apply p.1)⟩
  rw [← Fintype.sum_equiv eFin
    (fun s ↦ TauCeti.pathWeight (fun a b _ ↦ cauchyWeight n x y a.1 b.1) (e s))
    (fun p ↦ TauCeti.pathWeight (fun a b _ ↦ cauchyWeight n x y a.1 b.1) p.1) (fun _ ↦ rfl),
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Fintype.sum_prod_type]
  have hlo : (cutLowerVertex n M hn c).1.2 ≤ (n : ℤ) := by simp
  have hup : (n : ℤ) + 1 ≤ (cutUpperVertex n M hn c).1.2 := by simp
  have hterm : ∀ (p₁ : TauCeti.ArrowWalk (cauchyCutoffDigraph n M).AdjHom u
      (cutLowerVertex n M hn c))
      (p₂ : TauCeti.ArrowWalk (cauchyCutoffDigraph n M).AdjHom (cutUpperVertex n M hn c) v),
      TauCeti.pathWeight (fun a b _ ↦ cauchyWeight n x y a.1 b.1) (e ⟨c, p₁, p₂⟩) =
        latticeWalkWeight (mainWeight x) (lowerWalkEquivLattice hlo p₁) *
          latticeWalkWeight (mainWeight y) (upperWalkEquivLattice hup p₂) := fun p₁ p₂ ↦ by
    rw [pathWeight_cauchyCutWalkEquiv hn x y hu hv ⟨c, p₁, p₂⟩,
      ← pathWeight_lowerWalkEquivLattice x y hlo p₁,
      ← pathWeight_upperWalkEquivLattice x y hup p₂,
      latticeWalkWeight_def, latticeWalkWeight_def]
  simp_rw [hterm, ← Finset.sum_mul_sum]
  let _ := @Fintype.ofFinite _ (finite_latticeWalk u.1 (cutLowerVertex n M hn c).1)
  let _ := @Fintype.ofFinite _
    (finite_latticeWalk (reflectPoint n v.1) (reflectPoint n (cutUpperVertex n M hn c).1))
  rw [Fintype.sum_equiv (lowerWalkEquivLattice (u := u) (v := cutLowerVertex n M hn c) hlo) _
        (fun q ↦ latticeWalkWeight (mainWeight x) q) (fun _ ↦ rfl),
      Fintype.sum_equiv (upperWalkEquivLattice (u := cutUpperVertex n M hn c) (v := v) hup) _
        (fun q ↦ latticeWalkWeight (mainWeight y) q) (fun _ ↦ rfl),
      ← finsum_eq_sum_of_fintype, ← finsum_eq_sum_of_fintype,
      ← latticePathWeightSum_eq_finsum, ← latticePathWeightSum_eq_finsum,
      show reflectPoint n v.1 = (1, (j : ℤ) + 1) from
        Prod.ext rfl (by simp [v, reflectPoint_def]; omega),
      show reflectPoint n (cutUpperVertex n M hn c).1 = ((c : ℤ) + 1, (n : ℤ)) from
        Prod.ext rfl (by simp [reflectPoint_def]; omega)]; rfl

/-- **Truncated geometric series evaluation (Section 4, line 239)**: when `x k = 0` and `y k = 0`
for all `k ≥ n + 1`, the cutoff path-weight sum from `a_i` to `b_j` equals
`∑ k ∈ Finset.range (M + 1), (x (i + 1) * y (j + 1)) ^ k`. -/
theorem cauchyCutoffPathWeightSum_eq_sum_pow {R : Type*} [CommRing R] (n M : ℕ) (x y : ℤ → R)
    (hx : ∀ k : ℤ, (n : ℤ) + 1 ≤ k → x k = 0) (hy : ∀ k : ℤ, (n : ℤ) + 1 ≤ k → y k = 0)
    (i j : Fin n) :
    cauchyCutoffPathWeightSum n M x y (cauchyCutoffSource n M i) (cauchyCutoffTarget n M j) =
      ∑ k ∈ Finset.range (M + 1), (x ((i : ℤ) + 1) * y ((j : ℤ) + 1)) ^ k := by
  rw [cauchyCutoffPathWeightSum_eq_sum_cut, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
    latticePathWeightSum (mainWeight x) (1, (i : ℤ) + 1) ((k : ℤ) + 1, (n : ℤ)) *
      latticePathWeightSum (mainWeight y) (1, (j : ℤ) + 1) ((k : ℤ) + 1, (n : ℤ)))]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [latticePathWeightSum_mainWeight_one_t_nat_eq_pow x k (by omega) hx,
      latticePathWeightSum_mainWeight_one_t_nat_eq_pow y k (by omega) hy, mul_pow]

end CutAndReflection

end Papers.arxiv_2003_09215
