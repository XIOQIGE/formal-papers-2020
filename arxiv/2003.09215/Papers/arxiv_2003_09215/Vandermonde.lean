module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rui Xiong, "Schur Polynomials through Lindström Gessel Viennot Lemma", arXiv:2003.09215 (v1),
https://arxiv.org/abs/2003.09215v1. Original paper copyright (c) 2020 Rui Xiong, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2003_09215.LatticeGraph
public import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.GroupTheory.Perm.Inversion

/-!
# Vandermonde Determinant and Step 2 Transition Matrix via LGV (`arXiv:2003.09215`)

Formalization of Section 2 Theorem  (lines 155–171) and Section 3 Step 2
(lines 193–200, equation `(3)`) of Rui Xiong, *Schur Polynomials through Lindström Gessel Viennot
Lemma* (`arXiv:2003.09215v1`, `SchurPolynomialsThroughLGVLemma.tex`).

## Main declarations

1. **Planar crossing and boundary-uniqueness lemmas on `latticeDigraph`**:
   `exists_mem_vertices_add_eq`, `eq_of_mem_vertices_add_eq`,
   `not_areVertexDisjoint_of_antidiag_cross`, `not_areVertexDisjoint_of_cross_left_top`.
2. **Vandermonde path configuration and unique non-intersecting tuple**:
   `vandermondeSource`, `vandermondeTarget`, `not_isNonIntersecting_vandermonde_of_ne_one`,
   `vandermondeCornerWalk`, `vandermondeCornerTuple`, `isNonIntersecting_vandermondeCornerTuple`,
   `nonIntersectingFinset_vandermonde_id_eq_singleton`, `latticeWalkWeight_vandermondeCornerWalk`.
3. **Vandermonde determinant and Mathlib bridge**:
   `det_vandermonde_lgv_of_vanish`, `det_vandermonde_lgv`, `det_vandermonde_rev_eq_sign_mul`.
4. **Section 3 Step 2 transition matrix**:
   `stepTwoSource`, `stepTwoTarget`, `latticePathWeightSum_stepTwo_eq_zero_of_lt`,
   `latticePathWeightSum_stepTwo_of_le`, `det_stepTwoMatrix_eq_prod`,
   `det_stepTwoMatrix_eq_det_vandermonde`.
-/

@[expose] public section

namespace Papers.arxiv_2003_09215

open Finset

/-! ### Planar antidiagonal crossing and corner-walk uniqueness on `latticeDigraph` -/

section PlanarLattice

/-- Every directed lattice walk from `u` to `v` visits a vertex on each intermediate
antidiagonal `z.1 + z.2 = d` with `u.1 + u.2 ≤ d ≤ v.1 + v.2`. -/
theorem exists_mem_vertices_add_eq {u v : ℤ × ℤ}
    (p : TauCeti.ArrowWalk latticeDigraph.AdjHom u v) {d : ℤ}
    (hdu : u.1 + u.2 ≤ d) (hdv : d ≤ v.1 + v.2) :
    ∃ z ∈ p.vertices, z.1 + z.2 = d := by
  let _ : _root_.Quiver (ℤ × ℤ) := ⟨latticeDigraph.AdjHom⟩
  induction p with
  | nil =>
    exact ⟨u, Quiver.Path.start_mem_vertices _, by omega⟩
  | @cons mid w q e ih =>
    have hadj : mid.1 + mid.2 + 1 = w.1 + w.2 := by
      rcases (latticeDigraph_adj _ _).mp e.down with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    by_cases hd : d ≤ mid.1 + mid.2
    · obtain ⟨z, hz, hzd⟩ := ih hd
      refine ⟨z, ?_, hzd⟩
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
      exact .inl hz
    · refine ⟨w, Quiver.Path.end_mem_vertices (q.cons e), ?_⟩
      omega

/-- Two visited vertices of the same directed lattice walk lying on the same antidiagonal
`z₁.1 + z₁.2 = z₂.1 + z₂.2` must coincide. -/
theorem eq_of_mem_vertices_add_eq {u v z₁ z₂ : ℤ × ℤ}
    (p : TauCeti.ArrowWalk latticeDigraph.AdjHom u v)
    (hz₁ : z₁ ∈ p.vertices) (hz₂ : z₂ ∈ p.vertices)
    (hadd : z₁.1 + z₁.2 = z₂.1 + z₂.2) : z₁ = z₂ := by
  induction p with
  | nil =>
    simp only [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] at hz₁ hz₂
    exact hz₁.trans hz₂.symm
  | @cons mid w q e ih =>
    have hadj : mid.1 + mid.2 + 1 = w.1 + w.2 := by
      rcases (latticeDigraph_adj _ _).mp e.down with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at hz₁ hz₂
    rcases hz₁ with hz₁ | rfl <;> rcases hz₂ with hz₂ | rfl
    · exact ih hz₁ hz₂
    · have hb₁ := fst_le_of_mem_vertices_latticeWalk q hz₁
      have hb₂ := snd_le_of_mem_vertices_latticeWalk q hz₁
      omega
    · have hb₁ := fst_le_of_mem_vertices_latticeWalk q hz₂
      have hb₂ := snd_le_of_mem_vertices_latticeWalk q hz₂
      omega
    · rfl

private lemma exists_step_of_mem_vertices_add_lt {u v z : ℤ × ℤ}
    (p : TauCeti.ArrowWalk latticeDigraph.AdjHom u v) (hz : z ∈ p.vertices)
    (hlt : z.1 + z.2 < v.1 + v.2) :
    ∃ z' ∈ p.vertices, latticeDigraph.Adj z z' := by
  let _ : _root_.Quiver (ℤ × ℤ) := ⟨latticeDigraph.AdjHom⟩
  induction p with
  | nil =>
    simp only [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] at hz
    subst hz
    exact (lt_irrefl _ hlt).elim
  | @cons mid w q e ih =>
    have hadj : mid.1 + mid.2 + 1 = w.1 + w.2 := by
      rcases (latticeDigraph_adj _ _).mp e.down with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at hz
    rcases hz with hz | rfl
    · by_cases hmid : z.1 + z.2 < mid.1 + mid.2
      · obtain ⟨z', hz', hstep⟩ := ih hz hmid
        refine ⟨z', ?_, hstep⟩
        rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
        exact .inl hz'
      · have h1 := (fst_le_of_mem_vertices_latticeWalk q hz).2
        have h2 := (snd_le_of_mem_vertices_latticeWalk q hz).2
        have hzmid : z = mid := Prod.ext (by omega) (by omega)
        subst hzmid
        exact ⟨w, Quiver.Path.end_mem_vertices (q.cons e), e.down⟩
    · exact (lt_irrefl _ hlt).elim

/-- **Planar antidiagonal crossing lemma**: if two lattice walks `p₁, p₂` both span antidiagonals
`[d_min, d_max]` (`d_min ≤ d_max`), with `p₂` at or to the left of `p₁` at `d_min` and `p₁` at or
to the left of `p₂` at `d_max`, then `p₁` and `p₂` must share a vertex. -/
theorem not_areVertexDisjoint_of_antidiag_cross {u₁ v₁ u₂ v₂ : ℤ × ℤ}
    (p₁ : TauCeti.ArrowWalk latticeDigraph.AdjHom u₁ v₁)
    (p₂ : TauCeti.ArrowWalk latticeDigraph.AdjHom u₂ v₂)
    {d_min d_max : ℤ} (hd : d_min ≤ d_max)
    (hmin₁ : u₁.1 + u₁.2 ≤ d_min) (hmax₁ : d_max ≤ v₁.1 + v₁.2)
    (hmin₂ : u₂.1 + u₂.2 ≤ d_min) (hmax₂ : d_max ≤ v₂.1 + v₂.2)
    (hcross_min : ∀ z₁ ∈ p₁.vertices, ∀ z₂ ∈ p₂.vertices,
      z₁.1 + z₁.2 = d_min → z₂.1 + z₂.2 = d_min → z₂.1 ≤ z₁.1)
    (hcross_max : ∀ w₁ ∈ p₁.vertices, ∀ w₂ ∈ p₂.vertices,
      w₁.1 + w₁.2 = d_max → w₂.1 + w₂.2 = d_max → w₁.1 ≤ w₂.1) :
    ¬ TauCeti.AreVertexDisjoint p₁ p₂ := by
  intro hdisj
  have hstep : ∀ k : ℕ, d_min + (k : ℤ) ≤ d_max →
      ∃ z₁ ∈ p₁.vertices, ∃ z₂ ∈ p₂.vertices,
        z₁.1 + z₁.2 = d_min + k ∧ z₂.1 + z₂.2 = d_min + k ∧ z₂.1 < z₁.1 := by
    intro k hk
    induction k with
    | zero =>
      obtain ⟨z₁, hz₁, hzd₁⟩ := exists_mem_vertices_add_eq p₁ (by omega) (by omega)
      obtain ⟨z₂, hz₂, hzd₂⟩ := exists_mem_vertices_add_eq p₂ (by omega) (by omega)
      have hle : z₂.1 ≤ z₁.1 := hcross_min z₁ hz₁ z₂ hz₂ hzd₁ hzd₂
      refine ⟨z₁, hz₁, z₂, hz₂, by simpa using hzd₁, by simpa using hzd₂, ?_⟩
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have hzeq : z₁ = z₂ := Prod.ext heq.symm (by omega)
      exact TauCeti.areVertexDisjoint_iff.mp hdisj z₁ hz₁ (hzeq ▸ hz₂)
    | succ k ih =>
      obtain ⟨z₁, hz₁, z₂, hz₂, hzd₁, hzd₂, hlt⟩ := ih (by omega)
      obtain ⟨w₁, hw₁, hadj₁⟩ := exists_step_of_mem_vertices_add_lt p₁ hz₁ (by omega)
      obtain ⟨w₂, hw₂, hadj₂⟩ := exists_step_of_mem_vertices_add_lt p₂ hz₂ (by omega)
      have h1 : z₁.1 ≤ w₁.1 ∧ w₁.1 + w₁.2 = d_min + (k + 1 : ℕ) := by
        rcases (latticeDigraph_adj _ _).mp hadj₁ with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
          exact ⟨by omega, by push_cast; omega⟩
      have h2 : w₂.1 ≤ z₂.1 + 1 ∧ w₂.1 + w₂.2 = d_min + (k + 1 : ℕ) := by
        rcases (latticeDigraph_adj _ _).mp hadj₂ with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
          exact ⟨by omega, by push_cast; omega⟩
      refine ⟨w₁, hw₁, w₂, hw₂, h1.2, h2.2, ?_⟩
      refine lt_of_le_of_ne (by omega : w₂.1 ≤ w₁.1) fun heq ↦ ?_
      have hweq : w₁ = w₂ := Prod.ext heq.symm (by omega)
      exact TauCeti.areVertexDisjoint_iff.mp hdisj w₁ hw₁ (hweq ▸ hw₂)
  let K : ℕ := (d_max - d_min).toNat
  have hK : d_min + (K : ℤ) = d_max := by
    have : (K : ℤ) = d_max - d_min := Int.toNat_of_nonneg (by omega)
    omega
  obtain ⟨w₁, hw₁, w₂, hw₂, hwd₁, hwd₂, hlt⟩ := hstep K (by omega)
  have hle := hcross_max w₁ hw₁ w₂ hw₂ (hwd₁.trans hK) (hwd₂.trans hK)
  omega

/-- Specialization of `not_areVertexDisjoint_of_antidiag_cross` when `u₁` lies directly below `u₂`
(`u₁.1 = u₂.1`, `u₁.2 ≤ u₂.2`) and `v₁` lies directly to the left of `v₂` (`v₁.2 = v₂.2`,
`v₁.1 ≤ v₂.1`). -/
theorem not_areVertexDisjoint_of_cross_left_top {u₁ v₁ u₂ v₂ : ℤ × ℤ}
    (p₁ : TauCeti.ArrowWalk latticeDigraph.AdjHom u₁ v₁)
    (p₂ : TauCeti.ArrowWalk latticeDigraph.AdjHom u₂ v₂)
    (hu₁ : u₁.1 = u₂.1) (hu₂ : u₁.2 ≤ u₂.2)
    (hv₁ : v₁.1 ≤ v₂.1) (hv₂ : v₁.2 = v₂.2)
    (hoverlap : u₂.1 + u₂.2 ≤ v₁.1 + v₁.2) :
    ¬ TauCeti.AreVertexDisjoint p₁ p₂ := by
  let _ : _root_.Quiver (ℤ × ℤ) := ⟨latticeDigraph.AdjHom⟩
  refine not_areVertexDisjoint_of_antidiag_cross p₁ p₂ hoverlap
    (by linarith) le_rfl le_rfl (by linarith) ?_ ?_
  · intro z₁ hz₁ z₂ hz₂ _ hzd₂
    have hz₂_eq : z₂ = u₂ :=
      (eq_of_mem_vertices_add_eq p₂ (Quiver.Path.start_mem_vertices p₂) hz₂ hzd₂.symm).symm
    have h1 := (fst_le_of_mem_vertices_latticeWalk p₁ hz₁).1
    have h2 : z₂.1 = u₂.1 := congrArg Prod.fst hz₂_eq
    linarith
  · intro w₁ hw₁ w₂ hw₂ hwd₁ hwd₂
    have hw₁_eq : w₁ = v₁ :=
      (eq_of_mem_vertices_add_eq p₁ (Quiver.Path.end_mem_vertices p₁) hw₁ hwd₁.symm).symm
    have h1 : w₁.1 = v₁.1 := congrArg Prod.fst hw₁_eq
    have h2 : w₁.2 = v₁.2 := congrArg Prod.snd hw₁_eq
    have h3 := (snd_le_of_mem_vertices_latticeWalk p₂ hw₂).2
    linarith

end PlanarLattice

/-! ### Section 2: Vandermonde path configuration, uniqueness, and corner-walk weights -/

section VandermondePaths

/-- Source vertex `a_{i+1} = (1, i + 1)` (`i : Fin n`) in Section 2. -/
def vandermondeSource (n : ℕ) (i : Fin n) : ℤ × ℤ :=
  (1, (i : ℤ) + 1)

/-- Target vertex `b_{j+1} = (n - j, n)` (`j : Fin n`) in Section 2. -/
def vandermondeTarget (n : ℕ) (j : Fin n) : ℤ × ℤ :=
  ((n : ℤ) - j, n)

theorem vandermondeSource_mem_box {n : ℕ} (i : Fin n) :
    vandermondeSource n i ∈ latticeBox (1, 1) (n, n) := by
  have hi := i.isLt
  simp [mem_latticeBox, vandermondeSource]
  omega

theorem vandermondeTarget_mem_box {n : ℕ} (j : Fin n) :
    vandermondeTarget n j ∈ latticeBox (1, 1) (n, n) := by
  have hj := j.isLt
  simp [mem_latticeBox, vandermondeTarget]
  omega

/-- For any non-identity permutation `σ : Equiv.Perm (Fin n)`, no path tuple in
`latticeBoxDigraph (1, 1) (n, n)` from `vandermondeSource n` to `vandermondeTarget n ∘ σ` is
non-intersecting. -/
theorem not_isNonIntersecting_vandermonde_of_ne_one {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ≠ 1)
    (P : TauCeti.PathTuple (latticeBoxDigraph (1, 1) (n, n)).AdjHom
      (fun i ↦ ⟨vandermondeSource n i, vandermondeSource_mem_box i⟩)
      (fun j ↦ ⟨vandermondeTarget n j, vandermondeTarget_mem_box j⟩) σ) :
    ¬ TauCeti.IsNonIntersecting P := by
  intro hnon
  have hex : ∃ i j : Fin n, i < j ∧ σ j < σ i := by
    by_contra hall
    push Not at hall
    have hmon : Monotone σ := fun i j hij ↦
      hij.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) (hall i j)
    have hstrict : StrictMono σ := hmon.strictMono_of_injective σ.injective
    have hle : ∀ i : Fin n, (i : ℕ) ≤ (σ i : ℕ) := fun i ↦ hstrict.id_le i
    have hsum : ∑ i : Fin n, (σ i : ℕ) = ∑ i : Fin n, (i : ℕ) :=
      Fintype.sum_equiv σ (fun i : Fin n ↦ (σ i : ℕ)) (fun i : Fin n ↦ (i : ℕ)) fun _ ↦ rfl
    have heq : ∀ i ∈ (Finset.univ : Finset (Fin n)), (i : ℕ) = (σ i : ℕ) :=
      (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ hle i)).mp hsum.symm
    exact hσ (Equiv.ext fun i ↦ Fin.ext (heq i (Finset.mem_univ i)).symm)
  obtain ⟨i, j, hij, hinv⟩ := hex
  let p₁ := (latticeWalkEquivBox (1, 1) (n, n)
    (vandermondeSource_mem_box i) (vandermondeTarget_mem_box (σ i))).symm (P i)
  let p₂ := (latticeWalkEquivBox (1, 1) (n, n)
    (vandermondeSource_mem_box j) (vandermondeTarget_mem_box (σ j))).symm (P j)
  have hdisj_box : TauCeti.AreVertexDisjoint (P i) (P j) := hnon hij.ne
  have hdisj : TauCeti.AreVertexDisjoint p₁ p₂ := by
    rwa [← areVertexDisjoint_latticeWalkEquivBox_iff (1, 1) (n, n)
      (vandermondeSource_mem_box i) (vandermondeTarget_mem_box (σ i))
      (vandermondeSource_mem_box j) (vandermondeTarget_mem_box (σ j)),
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine not_areVertexDisjoint_of_cross_left_top p₁ p₂ ?_ ?_ ?_ ?_ ?_ hdisj
  · rfl
  · dsimp [vandermondeSource]; omega
  · dsimp [vandermondeTarget]; omega
  · rfl
  · dsimp [vandermondeSource, vandermondeTarget]; omega

/-- Auxiliary `k`-step horizontal walk `(x, y) → (x + k, y)`. -/
def horizWalkAux (x y : ℤ) : (k : ℕ) →
    TauCeti.ArrowWalk latticeDigraph.AdjHom (x, y) (x + k, y)
  | 0 => TauCeti.ArrowWalk.castTarget (t₁ := (x, y)) (t₂ := (x + (0 : ℕ), y))
      (Prod.ext (by simp) rfl) (TauCeti.ArrowWalk.nil (x, y))
  | k + 1 =>
    (horizWalkAux x y k).cons ⟨Or.inl ⟨by push_cast; ring, rfl⟩⟩

/-- Purely horizontal lattice walk `(x₁, y) → (x₂, y)` for `x₁ ≤ x₂`. -/
def horizWalk (x₁ x₂ y : ℤ) (h : x₁ ≤ x₂) :
    TauCeti.ArrowWalk latticeDigraph.AdjHom (x₁, y) (x₂, y) :=
  TauCeti.ArrowWalk.castTarget (t₁ := (x₁ + (x₂ - x₁).toNat, y)) (t₂ := (x₂, y))
    (Prod.ext (by have := Int.toNat_of_nonneg (sub_nonneg.mpr h); omega) rfl)
    (horizWalkAux x₁ y (x₂ - x₁).toNat)

/-- Auxiliary `k`-step vertical walk `(x, y) → (x, y + k)`. -/
def cornerVertWalkAux (x y : ℤ) : (k : ℕ) →
    TauCeti.ArrowWalk latticeDigraph.AdjHom (x, y) (x, y + k)
  | 0 => TauCeti.ArrowWalk.castTarget (t₁ := (x, y)) (t₂ := (x, y + (0 : ℕ)))
      (Prod.ext rfl (by simp)) (TauCeti.ArrowWalk.nil (x, y))
  | k + 1 =>
    (cornerVertWalkAux x y k).cons ⟨Or.inr ⟨rfl, by push_cast; ring⟩⟩

/-- Purely vertical lattice walk `(x, y₁) → (x, y₂)` for `y₁ ≤ y₂`. -/
def cornerVertWalk (x y₁ y₂ : ℤ) (h : y₁ ≤ y₂) :
    TauCeti.ArrowWalk latticeDigraph.AdjHom (x, y₁) (x, y₂) :=
  TauCeti.ArrowWalk.castTarget (t₁ := (x, y₁ + (y₂ - y₁).toNat)) (t₂ := (x, y₂))
    (Prod.ext rfl (by have := Int.toNat_of_nonneg (sub_nonneg.mpr h); omega))
    (cornerVertWalkAux x y₁ (y₂ - y₁).toNat)

/-- Canonical corner lattice walk `(u.1, u.2) → (v.1, u.2) → (v.1, v.2)` going right first and
then up. -/
def cornerWalk (u v : ℤ × ℤ) (h₁ : u.1 ≤ v.1) (h₂ : u.2 ≤ v.2) :
    TauCeti.ArrowWalk latticeDigraph.AdjHom u v :=
  (horizWalk u.1 v.1 u.2 h₁).comp (cornerVertWalk v.1 u.2 v.2 h₂)

theorem mem_vertices_cornerWalk {u v z : ℤ × ℤ} (h₁ : u.1 ≤ v.1) (h₂ : u.2 ≤ v.2)
    (hz : z ∈ (cornerWalk u v h₁ h₂).vertices) :
    z.2 = u.2 ∨ z.1 = v.1 := by
  rw [cornerWalk, TauCeti.ArrowWalk.vertices_comp, List.mem_append] at hz
  rcases hz with hz | hz
  · have h := snd_le_of_mem_vertices_latticeWalk (horizWalk u.1 v.1 u.2 h₁)
      (List.dropLast_subset _ hz)
    exact .inl (by omega)
  · have h := fst_le_of_mem_vertices_latticeWalk (cornerVertWalk v.1 u.2 v.2 h₂) hz
    exact .inr (by omega)

private lemma length_latticeWalk_eq {a b : ℤ × ℤ}
    (p : TauCeti.ArrowWalk latticeDigraph.AdjHom a b) :
    (@Quiver.Path.length _ ⟨latticeDigraph.AdjHom⟩ _ _ p : ℤ) = (b.1 + b.2) - (a.1 + a.2) := by
  induction p with
  | nil => simp
  | cons q e ih =>
    change ((@Quiver.Path.length _ ⟨latticeDigraph.AdjHom⟩ _ _ q + 1 : ℕ) : ℤ) = _
    rw [Nat.cast_add, Nat.cast_one]
    rcases (latticeDigraph_adj _ _).mp e.down with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> omega

private lemma vertices_getElem_length_eq {a b : ℤ × ℤ}
    (q : TauCeti.ArrowWalk latticeDigraph.AdjHom a b) :
    q.vertices[q.length]'(by
      let _ : _root_.Quiver (ℤ × ℤ) := ⟨latticeDigraph.AdjHom⟩
      rw [Quiver.Path.vertices_length]; exact Nat.lt_succ_self _) = b := by
  let _ : _root_.Quiver (ℤ × ℤ) := ⟨latticeDigraph.AdjHom⟩
  cases q with
  | nil => simp
  | @cons mid _ q' e =>
    have hcons : (q'.cons e).vertices = q'.vertices ++ [b] := by
      rw [Quiver.Path.vertices_cons, List.concat_eq_append]
    simp [hcons, Quiver.Path.vertices_length]

private lemma vertices_getElem_add {a b : ℤ × ℤ}
    (q : TauCeti.ArrowWalk latticeDigraph.AdjHom a b) :
    ∀ (j : ℕ) (hj : j < q.vertices.length),
      (q.vertices[j]'hj).1 + (q.vertices[j]'hj).2 = a.1 + a.2 + j := by
  let _ : _root_.Quiver (ℤ × ℤ) := ⟨latticeDigraph.AdjHom⟩
  induction q with
  | nil =>
    intro j hj
    simp only [TauCeti.ArrowWalk.vertices_nil, List.length_singleton, Nat.lt_one_iff] at hj
    subst hj
    simp
  | @cons mid w q' e ih =>
    intro j hj
    have hadj : mid.1 + mid.2 + 1 = w.1 + w.2 := by
      rcases (latticeDigraph_adj _ _).mp e.down with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> omega
    have hlen' : q'.vertices.length = q'.length + 1 := Quiver.Path.vertices_length q'
    have hcons : (q'.cons e).vertices = q'.vertices ++ [w] := by
      rw [Quiver.Path.vertices_cons, List.concat_eq_append]
    by_cases hjlt : j < q'.vertices.length
    · have hget : (q'.cons e).vertices[j]'hj = q'.vertices[j]'hjlt := by
        simp only [hcons, List.getElem_append_left hjlt]
      rw [hget]
      exact ih j hjlt
    · have hj_len : j < (q'.vertices ++ [w]).length := hcons ▸ hj
      have hjeq : j = q'.vertices.length := by
        rw [List.length_append, List.length_singleton] at hj_len
        omega
      have hget : (q'.cons e).vertices[j]'hj = w := by
        simp only [hcons, hjeq, List.getElem_append_right le_rfl, Nat.sub_self,
          List.getElem_singleton]
      rw [hget]
      have hend := ih q'.length (by rw [hlen']; exact Nat.lt_succ_self _)
      rw [vertices_getElem_length_eq q'] at hend
      omega

/-- Any lattice walk from `u` to `v` whose vertices all lie on the bottom-right boundary
`z.2 = u.2 ∨ z.1 = v.1` equals `cornerWalk u v h₁ h₂`. -/
theorem eq_cornerWalk_of_mem_vertices_boundary {u v : ℤ × ℤ}
    (h₁ : u.1 ≤ v.1) (h₂ : u.2 ≤ v.2)
    (p : TauCeti.ArrowWalk latticeDigraph.AdjHom u v)
    (hbnd : ∀ z ∈ p.vertices, z.2 = u.2 ∨ z.1 = v.1) :
    p = cornerWalk u v h₁ h₂ := by
  let _ : _root_.Quiver (ℤ × ℤ) := ⟨latticeDigraph.AdjHom⟩
  apply TauCeti.ArrowWalk.vertices_injective
  have hlen : p.vertices.length = (cornerWalk u v h₁ h₂).vertices.length := by
    have hp := length_latticeWalk_eq p
    have hc := length_latticeWalk_eq (cornerWalk u v h₁ h₂)
    rw [Quiver.Path.vertices_length, Quiver.Path.vertices_length]
    omega
  refine List.ext_getElem hlen fun k hk₁ hk₂ ↦ ?_
  have hz_mem : p.vertices[k]'hk₁ ∈ p.vertices := List.getElem_mem hk₁
  have hw_mem : (cornerWalk u v h₁ h₂).vertices[k]'hk₂ ∈ (cornerWalk u v h₁ h₂).vertices :=
    List.getElem_mem hk₂
  have hz_bnd := hbnd _ hz_mem
  have hw_bnd := mem_vertices_cornerWalk h₁ h₂ hw_mem
  have hz_add := vertices_getElem_add p k hk₁
  have hw_add := vertices_getElem_add (cornerWalk u v h₁ h₂) k hk₂
  have hz_x := fst_le_of_mem_vertices_latticeWalk p hz_mem
  have hz_y := snd_le_of_mem_vertices_latticeWalk p hz_mem
  have hw_x := fst_le_of_mem_vertices_latticeWalk (cornerWalk u v h₁ h₂) hw_mem
  have hw_y := snd_le_of_mem_vertices_latticeWalk (cornerWalk u v h₁ h₂) hw_mem
  ext <;> omega

/-- The `i`-th corner walk from `vandermondeSource n i = (1, i + 1)` to
`vandermondeTarget n i = (n - i, n)`. -/
def vandermondeCornerWalk (n : ℕ) (i : Fin n) :
    TauCeti.ArrowWalk latticeDigraph.AdjHom (vandermondeSource n i) (vandermondeTarget n i) :=
  cornerWalk (vandermondeSource n i) (vandermondeTarget n i)
    (by dsimp [vandermondeSource, vandermondeTarget]; omega)
    (by dsimp [vandermondeSource, vandermondeTarget]; omega)

/-- The `n`-tuple of corner walks `vandermondeCornerWalk n i` (`i : Fin n`). -/
def vandermondeCornerTuple (n : ℕ) :
    TauCeti.PathTuple latticeDigraph.AdjHom
      (vandermondeSource n) (vandermondeTarget n) 1 :=
  vandermondeCornerWalk n

theorem isNonIntersecting_vandermondeCornerTuple (n : ℕ) :
    TauCeti.IsNonIntersecting (vandermondeCornerTuple n) := by
  rw [TauCeti.isNonIntersecting_iff_forall_lt]
  intro i j hij
  rw [TauCeti.areVertexDisjoint_iff]
  intro z hzi hzj
  have hbnd := mem_vertices_cornerWalk _ _ hzi
  have hx := fst_le_of_mem_vertices_latticeWalk (vandermondeCornerWalk n j) hzj
  have hy := snd_le_of_mem_vertices_latticeWalk (vandermondeCornerWalk n j) hzj
  dsimp [vandermondeSource, vandermondeTarget] at hbnd hx hy
  omega

private lemma exists_mem_vertices_snd_eq {u v : ℤ × ℤ}
    (p : TauCeti.ArrowWalk latticeDigraph.AdjHom u v) {y₀ : ℤ}
    (huy : u.2 ≤ y₀) (hyv : y₀ ≤ v.2) :
    ∃ w ∈ p.vertices, w.2 = y₀ := by
  let _ : _root_.Quiver (ℤ × ℤ) := ⟨latticeDigraph.AdjHom⟩
  induction p with
  | nil => exact ⟨u, Quiver.Path.start_mem_vertices _, by omega⟩
  | @cons mid z q e ih =>
    have hadj : mid.2 ≤ z.2 ∧ z.2 ≤ mid.2 + 1 := by
      rcases (latticeDigraph_adj _ _).mp e.down with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    by_cases hy : y₀ ≤ mid.2
    · obtain ⟨w, hw, hwy⟩ := ih hy
      refine ⟨w, ?_, hwy⟩
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
      exact .inl hw
    · exact ⟨z, Quiver.Path.end_mem_vertices (q.cons e), by omega⟩

private lemma mem_vertices_vandermondeCornerWalk_horiz {n : ℕ} (j : Fin n) {c : ℤ}
    (hc₁ : 1 ≤ c) (hc₂ : c ≤ (n : ℤ) - j) :
    (c, (j : ℤ) + 1) ∈ (vandermondeCornerWalk n j).vertices := by
  have hj := j.isLt
  obtain ⟨z, hz, hzd⟩ := exists_mem_vertices_add_eq (vandermondeCornerWalk n j)
    (d := c + ((j : ℤ) + 1))
    (by dsimp [vandermondeSource]; omega)
    (by dsimp [vandermondeTarget]; omega)
  have hbnd := mem_vertices_cornerWalk _ _ hz
  have hz_y := snd_le_of_mem_vertices_latticeWalk (vandermondeCornerWalk n j) hz
  dsimp [vandermondeSource, vandermondeTarget] at hbnd hz_y
  have hzeq : z = (c, (j : ℤ) + 1) := by ext <;> omega
  rwa [← hzeq]

/-- Every non-intersecting path tuple `P` from `vandermondeSource n` to `vandermondeTarget n`
equals `vandermondeCornerTuple n`. -/
theorem eq_vandermondeCornerTuple_of_isNonIntersecting {n : ℕ}
    (P : TauCeti.PathTuple latticeDigraph.AdjHom
      (vandermondeSource n) (vandermondeTarget n) 1)
    (hnon : TauCeti.IsNonIntersecting P) :
    P = vandermondeCornerTuple n := by
  let _ : _root_.Quiver (ℤ × ℤ) := ⟨latticeDigraph.AdjHom⟩
  have hdown : ∀ k : ℕ, (hk : k < n) →
      P ⟨n - 1 - k, by omega⟩ = vandermondeCornerWalk n ⟨n - 1 - k, by omega⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      let i : Fin n := ⟨n - 1 - 0, by omega⟩
      refine eq_cornerWalk_of_mem_vertices_boundary _ _ (P i) fun z hz ↦ ?_
      have hx := fst_le_of_mem_vertices_latticeWalk (P i) hz
      change (1 : ℤ) ≤ z.1 ∧ z.1 ≤ (n : ℤ) - (n - 1 - 0 : ℕ) at hx
      change z.2 = _ ∨ z.1 = (n : ℤ) - (n - 1 - 0 : ℕ)
      exact .inr (by omega)
    | succ k ih =>
      intro hk
      let i : Fin n := ⟨n - 1 - (k + 1), by omega⟩
      let j : Fin n := ⟨n - 1 - k, by omega⟩
      have hi_val : (i : ℤ) = (n : ℤ) - 1 - ((k : ℤ) + 1) := by dsimp [i]; omega
      have hj_val : (j : ℤ) = (n : ℤ) - 1 - (k : ℤ) := by dsimp [j]; omega
      have hij : i ≠ j := Fin.ne_of_val_ne (by omega)
      have hPj : P j = vandermondeCornerWalk n j := ih (by omega)
      refine eq_cornerWalk_of_mem_vertices_boundary _ _ (P i) fun z hz ↦ ?_
      by_contra hbnd
      change ¬ (z.2 = (vandermondeSource n i).2 ∨ z.1 = (vandermondeTarget n i).1) at hbnd
      simp only [vandermondeSource, vandermondeTarget] at hbnd
      push Not at hbnd
      have hz_x := fst_le_of_mem_vertices_latticeWalk (P i) hz
      have hz_y := snd_le_of_mem_vertices_latticeWalk (P i) hz
      change (vandermondeSource n i).1 ≤ z.1 ∧ z.1 ≤ (vandermondeTarget n i).1 at hz_x
      change (vandermondeSource n i).2 ≤ z.2 ∧ z.2 ≤ (vandermondeTarget n i).2 at hz_y
      simp only [vandermondeSource, vandermondeTarget] at hz_x hz_y
      rcases Quiver.Path.exists_eq_comp_of_mem_vertices (P i) hz with ⟨p₁, p₂, hp_eq⟩
      obtain ⟨w, hw, hwy⟩ := exists_mem_vertices_snd_eq p₁ (y₀ := (j : ℤ) + 1)
        (by dsimp [vandermondeSource]; omega) (by omega)
      have hw_x := fst_le_of_mem_vertices_latticeWalk p₁ hw
      dsimp [vandermondeSource] at hw_x
      have hw_mem_Pi : w ∈ (P i).vertices := by
        rw [hp_eq, TauCeti.ArrowWalk.vertices_comp, List.mem_append]
        have hw' : w ∈ p₁.vertices.dropLast ++ [z] := by
          rwa [@Quiver.Path.dropLast_append_end_eq _ ⟨latticeDigraph.AdjHom⟩ _ z p₁]
        rw [List.mem_append, List.mem_singleton] at hw'
        rcases hw' with hw' | rfl
        · exact .inl hw'
        · exact .inr (Quiver.Path.start_mem_vertices p₂)
      have hw_pair : w = (w.1, (j : ℤ) + 1) := Prod.ext rfl hwy
      have hw_mem_Pj : w ∈ (P j).vertices := by
        rw [hPj, hw_pair]
        exact mem_vertices_vandermondeCornerWalk_horiz j hw_x.1 (by omega)
      exact TauCeti.areVertexDisjoint_iff.mp (hnon hij) w hw_mem_Pi hw_mem_Pj
  funext i
  have hi := i.isLt
  have heq : (⟨n - 1 - (n - 1 - (i : ℕ)), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
  have h := hdown (n - 1 - (i : ℕ)) (by omega)
  rwa [heq] at h

/-- Boxed version of `vandermondeCornerTuple n` in `latticeBoxDigraph (1, 1) (n, n)`. -/
def vandermondeCornerWalkBox (n : ℕ) :
    TauCeti.PathTuple (latticeBoxDigraph (1, 1) (n, n)).AdjHom
      (fun i ↦ ⟨vandermondeSource n i, vandermondeSource_mem_box i⟩)
      (fun j ↦ ⟨vandermondeTarget n j, vandermondeTarget_mem_box j⟩) 1 :=
  fun i ↦ latticeWalkEquivBox (1, 1) (n, n)
    (vandermondeSource_mem_box i) (vandermondeTarget_mem_box i) (vandermondeCornerWalk n i)

/-- The singleton `nonIntersectingFinset` for the identity permutation in Section 2. -/
theorem nonIntersectingFinset_vandermonde_id_eq_singleton (n : ℕ) :
    TauCeti.nonIntersectingFinset
      (Digraph.isAcyclic_iff_quiverIsAcyclic.mp (isAcyclic_latticeBoxDigraph (1, 1) (n, n)))
      (fun i ↦ ⟨vandermondeSource n i, vandermondeSource_mem_box i⟩)
      (fun j ↦ ⟨vandermondeTarget n j, vandermondeTarget_mem_box j⟩) 1 =
      {vandermondeCornerWalkBox n} := by
  ext P
  simp only [TauCeti.mem_nonIntersectingFinset, Finset.mem_singleton]
  constructor
  · intro hnon
    let P₀ : TauCeti.PathTuple latticeDigraph.AdjHom
        (vandermondeSource n) (vandermondeTarget n) 1 :=
      fun i ↦ (latticeWalkEquivBox (1, 1) (n, n)
        (vandermondeSource_mem_box i) (vandermondeTarget_mem_box i)).symm (P i)
    have hnon₀ : TauCeti.IsNonIntersecting P₀ := by
      intro i j hij
      have hbox : TauCeti.AreVertexDisjoint (P i) (P j) := hnon hij
      have hbox' : TauCeti.AreVertexDisjoint
          (latticeWalkEquivBox (1, 1) (n, n)
            (vandermondeSource_mem_box i) (vandermondeTarget_mem_box i) (P₀ i))
          (latticeWalkEquivBox (1, 1) (n, n)
            (vandermondeSource_mem_box j) (vandermondeTarget_mem_box j) (P₀ j)) := by
        have hi_eq := (latticeWalkEquivBox (1, 1) (n, n)
          (vandermondeSource_mem_box i) (vandermondeTarget_mem_box i)).apply_symm_apply (P i)
        have hj_eq := (latticeWalkEquivBox (1, 1) (n, n)
          (vandermondeSource_mem_box j) (vandermondeTarget_mem_box j)).apply_symm_apply (P j)
        dsimp [P₀]
        rw [hi_eq, hj_eq]
        exact hbox
      exact (areVertexDisjoint_latticeWalkEquivBox_iff (1, 1) (n, n)
        (vandermondeSource_mem_box i) (vandermondeTarget_mem_box i)
        (vandermondeSource_mem_box j) (vandermondeTarget_mem_box j) (P₀ i) (P₀ j)).mp hbox'
    have heq₀ := eq_vandermondeCornerTuple_of_isNonIntersecting P₀ hnon₀
    funext i
    have hi := congrFun heq₀ i
    dsimp [P₀, vandermondeCornerTuple] at hi
    exact (Equiv.symm_apply_eq _).mp hi
  · rintro rfl
    intro i j hij
    exact (areVertexDisjoint_latticeWalkEquivBox_iff (1, 1) (n, n)
      (vandermondeSource_mem_box i) (vandermondeTarget_mem_box i)
      (vandermondeSource_mem_box j) (vandermondeTarget_mem_box j)
      (vandermondeCornerWalk n i) (vandermondeCornerWalk n j)).mpr
      (isNonIntersecting_vandermondeCornerTuple n hij)

private lemma latticeWalkWeight_horizWalkAux_mainWeight {R : Type*} [CommRing R] (x : ℤ → R)
    (x₁ y : ℤ) (m : ℕ) :
    latticeWalkWeight (mainWeight x) (horizWalkAux x₁ y m) =
      ∏ k ∈ Finset.Icc (x₁ + y) (x₁ + m + y - 1), (x y - x k) := by
  induction m with
  | zero =>
    have hempty : Finset.Icc (x₁ + y) (x₁ + (0 : ℕ) + y - 1) = ∅ :=
      Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.prod_empty]; simp [horizWalkAux]
  | succ m ih =>
    simp only [horizWalkAux, latticeWalkWeight_cons, ih]
    rw [show x₁ + (m + 1 : ℕ) = (x₁ + m) + 1 by push_cast; ring, mainWeight_right]
    have hins : Finset.Icc (x₁ + y) ((x₁ + m) + 1 + y - 1) =
        insert (x₁ + m + y) (Finset.Icc (x₁ + y) (x₁ + m + y - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.prod_insert (by simp)]; ring

private lemma latticeWalkWeight_horizWalk_mainWeight {R : Type*} [CommRing R] (x : ℤ → R)
    (x₁ x₂ y : ℤ) (h : x₁ ≤ x₂) :
    latticeWalkWeight (mainWeight x) (horizWalk x₁ x₂ y h) =
      ∏ k ∈ Finset.Icc (x₁ + y) (x₂ + y - 1), (x y - x k) := by
  unfold horizWalk
  rw [latticeWalkWeight_castTarget, latticeWalkWeight_horizWalkAux_mainWeight]
  have hm : ((x₂ - x₁).toNat : ℤ) = x₂ - x₁ := Int.toNat_of_nonneg (sub_nonneg.mpr h)
  rw [hm]; congr 1; ext k; simp only [Finset.mem_Icc]; omega

private lemma latticeWalkWeight_cornerVertWalkAux_mainWeight {R : Type*} [CommRing R]
    (x : ℤ → R) (c y : ℤ) (m : ℕ) :
    latticeWalkWeight (mainWeight x) (cornerVertWalkAux c y m) = 1 := by
  induction m with
  | zero => simp [cornerVertWalkAux]
  | succ m ih =>
    simp only [cornerVertWalkAux, latticeWalkWeight_cons, ih, one_mul]
    rw [show y + (m + 1 : ℕ) = (y + m) + 1 by push_cast; ring, mainWeight_up]

private lemma latticeWalkWeight_cornerVertWalk_mainWeight {R : Type*} [CommRing R] (x : ℤ → R)
    (c y₁ y₂ : ℤ) (h : y₁ ≤ y₂) :
    latticeWalkWeight (mainWeight x) (cornerVertWalk c y₁ y₂ h) = 1 := by
  unfold cornerVertWalk
  rw [latticeWalkWeight_castTarget, latticeWalkWeight_cornerVertWalkAux_mainWeight]

/-- Weight of the `i`-th Vandermonde corner walk under `mainWeight x`. -/
theorem latticeWalkWeight_vandermondeCornerWalk {R : Type*} [CommRing R] (x : ℤ → R)
    {n : ℕ} (i : Fin n) :
    latticeWalkWeight (mainWeight x) (vandermondeCornerWalk n i) =
      ∏ j ∈ Finset.Ioi i, (x ((i : ℤ) + 1) - x ((j : ℤ) + 1)) := by
  dsimp [vandermondeCornerWalk, cornerWalk]
  rw [latticeWalkWeight_comp, latticeWalkWeight_horizWalk_mainWeight,
    latticeWalkWeight_cornerVertWalk_mainWeight, mul_one]
  dsimp [vandermondeSource, vandermondeTarget]
  symm
  refine Finset.prod_bij (fun (j : Fin n) _ ↦ (j : ℤ) + 1) ?_ ?_ ?_ ?_
  · intro j hj
    have hj_lt : (j : ℕ) < n := j.isLt
    simp only [Finset.mem_Ioi, Fin.lt_def] at hj
    simp only [Finset.mem_Icc]; omega
  · intro j₁ _ j₂ _ h; exact Fin.ext (by omega)
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    refine ⟨⟨(k - 1).toNat, by omega⟩, Finset.mem_Ioi.mpr (Fin.lt_def.mpr (by dsimp; omega)), ?_⟩
    dsimp; omega
  · intro j _; rfl

end VandermondePaths

/-! ### Vandermonde Determinant and Mathlib bridge -/

section VandermondeDet

/-- **Section 2 Vandermonde Determinant** in `1`-indexed variables
`x 1, …, x n` vanishing for `k ≥ n + 1`, proved via the Lindström–Gessel–Viennot lemma. -/
theorem det_vandermonde_lgv_of_vanish {R : Type*} [CommRing R] {n : ℕ} (x : ℤ → R)
    (hx : ∀ k : ℤ, (n : ℤ) + 1 ≤ k → x k = 0) :
    (Matrix.of fun i j : Fin n ↦ x ((i : ℤ) + 1) ^ (n - 1 - (j : ℕ))).det =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x ((i : ℤ) + 1) - x ((j : ℤ) + 1)) := by
  have hmat :
      (Matrix.of fun i j : Fin n ↦ x ((i : ℤ) + 1) ^ (n - 1 - (j : ℕ))) =
      (Matrix.of fun i j : Fin n ↦
        latticePathWeightSum (mainWeight x) (vandermondeSource n i) (vandermondeTarget n j)) := by
    ext i j
    simp only [Matrix.of_apply]
    have hpow := latticePathWeightSum_mainWeight_one_t_eq_pow x
      (m := (n : ℤ) - j) (t := (i : ℤ) + 1) (n := n) (by omega) (by omega) hx
    dsimp [vandermondeSource, vandermondeTarget]
    rw [hpow]; congr 1; omega
  rw [hmat, det_latticePathWeightSum_eq_sum_nonIntersecting_id (mainWeight x)
    (vandermondeSource n) (vandermondeTarget n)
    vandermondeSource_mem_box vandermondeTarget_mem_box
    (fun _ hσ P ↦ not_isNonIntersecting_vandermonde_of_ne_one hσ P),
    nonIntersectingFinset_vandermonde_id_eq_singleton, Finset.sum_singleton,
    TauCeti.pathTupleWeight_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  change TauCeti.pathWeight (fun u v _ ↦ mainWeight x u.1 v.1)
    (latticeWalkEquivBox (1, 1) (n, n)
      (vandermondeSource_mem_box i) (vandermondeTarget_mem_box i) (vandermondeCornerWalk n i)) = _
  rw [pathWeight_latticeWalkEquivBox]
  exact latticeWalkWeight_vandermondeCornerWalk x i

/-- **Vandermonde Determinant** for any tuple `v : Fin n → R` over a
commutative ring `R`, deduced from `det_vandermonde_lgv_of_vanish`. -/
theorem det_vandermonde_lgv {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) :
    (Matrix.of fun i j : Fin n ↦ v i ^ (n - 1 - (j : ℕ))).det =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v i - v j) := by
  classical
  let x : ℤ → R := fun k ↦ if h : 1 ≤ k ∧ k ≤ n then v ⟨(k - 1).toNat, by omega⟩ else 0
  have hx : ∀ k : ℤ, (n : ℤ) + 1 ≤ k → x k = 0 := fun k hk ↦ by
    simp [x, show ¬ (1 ≤ k ∧ k ≤ n) by omega]
  have hval : ∀ i : Fin n, x ((i : ℤ) + 1) = v i := by
    intro i
    have hcond : 1 ≤ (i : ℤ) + 1 ∧ (i : ℤ) + 1 ≤ n := ⟨by omega, by omega⟩
    simp only [x, dite_eq_left hcond]
    congr 1; ext; dsimp; omega
  simpa [hval] using det_vandermonde_lgv_of_vanish x hx

/-- Bridge between the descending-exponent Vandermonde matrix of `arXiv:2003.09215` and Mathlib's
ascending-exponent `Matrix.vandermonde v` via column reversal `Fin.revPerm`. -/
theorem det_vandermonde_rev_eq_sign_mul {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) :
    (Matrix.of fun i j : Fin n ↦ v i ^ (n - 1 - (j : ℕ))).det =
      (-1 : R) ^ n.choose 2 * (Matrix.vandermonde v).det := by
  have hsub : (Matrix.of fun i j : Fin n ↦ v i ^ (n - 1 - (j : ℕ))) =
      (Matrix.vandermonde v).submatrix id Fin.revPerm := by
    ext i j
    simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq, Matrix.vandermonde_apply,
      Fin.revPerm_apply, Fin.val_rev]
    congr 1; omega
  rw [hsub, Matrix.det_permute', Fin.sign_revPerm, Units.val_pow_eq_pow_val,
    Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg, Int.cast_one]

end VandermondeDet

/-! ### Section 3 Step 2: Lower-triangular transition matrix from `a''_i` to `a'_j` -/

section StepTwo

/-- Section 3 Step 2 source `a''_{i+1} = (1, n - i)` (`i : Fin n`). -/
def stepTwoSource (n : ℕ) (i : Fin n) : ℤ × ℤ :=
  (1, (n : ℤ) - i)

/-- Section 3 Step 2 target `a'_{j+1} = (j + 1, n - j)` (`j : Fin n`). -/
def stepTwoTarget (n : ℕ) (j : Fin n) : ℤ × ℤ :=
  ((j : ℤ) + 1, (n : ℤ) - j)

/-- Above-diagonal entries (`i < j`) of the Step 2 path matrix `(e(a''_i, a'_j))` vanish
unconditionally because `(a'_j).2 = n - j < n - i = (a''_i).2`. -/
theorem latticePathWeightSum_stepTwo_eq_zero_of_lt {R : Type*} [CommSemiring R]
    (w : ℤ × ℤ → ℤ × ℤ → R) {n : ℕ} {i j : Fin n} (hij : i < j) :
    latticePathWeightSum w (stepTwoSource n i) (stepTwoTarget n j) = 0 := by
  apply latticePathWeightSum_eq_zero_of_snd_lt
  dsimp [stepTwoSource, stepTwoTarget]; omega

/-- On and below the diagonal (`j ≤ i`), the Step 2 path sum `e(a''_{i+1}, a'_{j+1})` under
`mainWeight x` evaluates via  to
`∏ k ∈ Finset.Icc (n - j + 1) n, (x (n - i) - x k)`. -/
theorem latticePathWeightSum_stepTwo_of_le {R : Type*} [CommRing R] (x : ℤ → R)
    {n : ℕ} {i j : Fin n} (hji : j ≤ i) :
    latticePathWeightSum (mainWeight x) (stepTwoSource n i) (stepTwoTarget n j) =
      ∏ k ∈ Finset.Icc ((n : ℤ) - j + 1) n, (x ((n : ℤ) - i) - x k) := by
  dsimp [stepTwoSource, stepTwoTarget]
  rw [latticePathWeightSum_mainWeight_one_t x (by omega) (by omega)]
  congr 1; ext k; simp only [Finset.mem_Icc]; omega

private lemma det_of_lowerTriangular {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (hM : ∀ i j : Fin n, i < j → M i j = 0) :
    M.det = ∏ i : Fin n, M i i := by
  rw [Matrix.det_apply]
  refine (Finset.sum_eq_single 1 ?_ (fun h ↦ (h (Finset.mem_univ 1)).elim)).trans ?_
  · intro σ _ hσ
    have hex : ∃ i : Fin n, σ i < i := by
      by_contra hall
      push Not at hall
      have hle : ∀ i : Fin n, (i : ℕ) ≤ (σ i : ℕ) := fun i ↦ hall i
      have hsum : ∑ i : Fin n, (σ i : ℕ) = ∑ i : Fin n, (i : ℕ) :=
        Fintype.sum_equiv σ (fun i : Fin n ↦ (σ i : ℕ)) (fun i : Fin n ↦ (i : ℕ)) fun _ ↦ rfl
      have heq : ∀ i ∈ (Finset.univ : Finset (Fin n)), (i : ℕ) = (σ i : ℕ) :=
        (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ hle i)).mp hsum.symm
      exact hσ (Equiv.ext fun i ↦ Fin.ext (heq i (Finset.mem_univ i)).symm)
    obtain ⟨i, hi⟩ := hex
    have hprod : ∏ j : Fin n, M (σ j) j = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (hM (σ i) i hi)
    rw [hprod, smul_zero]
  · simp

/-- **Section 3 Step 2 (Equation `(3)`)**: the determinant of `(e(a''_i, a'_j))` under
`mainWeight x` equals `∏_{i < j} (x_{i+1} - x_{j+1})`. -/
theorem det_stepTwoMatrix_eq_prod {R : Type*} [CommRing R] {n : ℕ} (x : ℤ → R) :
    (Matrix.of fun i j : Fin n ↦
      latticePathWeightSum (mainWeight x) (stepTwoSource n i) (stepTwoTarget n j)).det =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x ((i : ℤ) + 1) - x ((j : ℤ) + 1)) := by
  rw [det_of_lowerTriangular
    (Matrix.of fun i j : Fin n ↦
      latticePathWeightSum (mainWeight x) (stepTwoSource n i) (stepTwoTarget n j))
    (fun _ _ hij ↦ latticePathWeightSum_stepTwo_eq_zero_of_lt (mainWeight x) hij)]
  simp only [Matrix.of_apply, latticePathWeightSum_stepTwo_of_le x le_rfl]
  refine Fintype.prod_equiv Fin.revPerm _ _ fun i ↦ ?_
  have hi_lt : (i : ℕ) < n := i.isLt
  have hrev_nat : (Fin.revPerm i : ℕ) = n - ((i : ℕ) + 1) := by
    simp only [Fin.revPerm_apply, Fin.val_rev]
  have hrev_val : ((Fin.revPerm i : Fin n) : ℤ) = (n : ℤ) - 1 - i := by
    rw [hrev_nat, Nat.cast_sub (by omega : (i : ℕ) + 1 ≤ n)]
    push_cast
    ring
  symm
  refine Finset.prod_bij (fun (j : Fin n) _ ↦ (j : ℤ) + 1) ?_ ?_ ?_ ?_
  · intro j hj
    have hj_lt : (j : ℕ) < n := j.isLt
    simp only [Finset.mem_Ioi, Fin.lt_def] at hj
    simp only [Finset.mem_Icc]; omega
  · intro j₁ _ j₂ _ h; exact Fin.ext (by omega)
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    refine ⟨⟨(k - 1).toNat, by omega⟩,
      Finset.mem_Ioi.mpr (Fin.lt_def.mpr (by dsimp; omega)), ?_⟩
    dsimp; omega
  · intro j _; rw [hrev_val]; congr 2; ring

/-- **Section 3 Step 2 (Equation `(3)`)**: when `x k = 0` for all `k ≥ n + 1` and
`v i = x ((i : ℤ) + 1)`, the Step 2 determinant equals both
`∏_{i < j} (v i - v j)` and the Vandermonde determinant `det (v i ^ (n - 1 - j))`. -/
theorem det_stepTwoMatrix_eq_det_vandermonde {R : Type*} [CommRing R] {n : ℕ} (x : ℤ → R)
    (hx : ∀ k : ℤ, (n : ℤ) + 1 ≤ k → x k = 0) :
    let v : Fin n → R := fun i ↦ x ((i : ℤ) + 1)
    (Matrix.of fun i j : Fin n ↦
        latticePathWeightSum (mainWeight x) (stepTwoSource n i) (stepTwoTarget n j)).det =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v i - v j) ∧
    (Matrix.of fun i j : Fin n ↦
        latticePathWeightSum (mainWeight x) (stepTwoSource n i) (stepTwoTarget n j)).det =
      (Matrix.of fun i j : Fin n ↦ v i ^ (n - 1 - (j : ℕ))).det := by
  intro v
  exact ⟨det_stepTwoMatrix_eq_prod x,
    (det_stepTwoMatrix_eq_prod x).trans (det_vandermonde_lgv_of_vanish x hx).symm⟩

/-- Concrete non-vacuity witness on `Fin 3` over `ℚ` for `det_vandermonde_lgv` and
`det_stepTwoMatrix_eq_det_vandermonde` at `v = ![2, 3, 5]`, giving `det = -6 ≠ 0`. -/
theorem vandermonde_witness_fin_three :
    let v : Fin 3 → ℚ := ![2, 3, 5]
    let x : ℤ → ℚ := fun k ↦ if h : 1 ≤ k ∧ k ≤ 3 then v ⟨(k - 1).toNat, by omega⟩ else 0
    (Matrix.of fun i j : Fin 3 ↦ v i ^ (3 - 1 - (j : ℕ))).det =
        ∏ i : Fin 3, ∏ j ∈ Finset.Ioi i, (v i - v j) ∧
      (Matrix.of fun i j : Fin 3 ↦
        latticePathWeightSum (mainWeight x) (stepTwoSource 3 i) (stepTwoTarget 3 j)).det = -6 ∧
      (Matrix.of fun i j : Fin 3 ↦ v i ^ (3 - 1 - (j : ℕ))).det = -6 := by
  intro v x
  have hx : ∀ k : ℤ, (3 : ℤ) + 1 ≤ k → x k = 0 := fun k hk ↦ by
    dsimp [x]; exact dite_eq_right_iff.mpr fun _ ↦ by omega
  have hv_eq : (fun i : Fin 3 ↦ x ((i : ℤ) + 1)) = v := funext fun i ↦ by
    have hi := i.isLt
    have hc : 1 ≤ (i : ℤ) + 1 ∧ (i : ℤ) + 1 ≤ 3 := ⟨by omega, by omega⟩
    dsimp [x]; rw [dite_eq_left hc]; congr 1; ext; dsimp; omega
  have hstep := (det_stepTwoMatrix_eq_det_vandermonde x hx).2
  dsimp only at hstep; simp_rw [congrFun hv_eq] at hstep
  have hval : ∏ i : Fin 3, ∏ j ∈ Finset.Ioi i, (v i - v j) = -6 := by
    rw [Fin.prod_univ_three,
      show (Finset.Ioi (0 : Fin 3) : Finset (Fin 3)) = {1, 2} by decide,
      show (Finset.Ioi (1 : Fin 3) : Finset (Fin 3)) = {2} by decide,
      show (Finset.Ioi (2 : Fin 3) : Finset (Fin 3)) = ∅ by decide,
      Finset.prod_pair (by decide), Finset.prod_singleton, Finset.prod_empty]
    norm_num [v]
  have hvand := det_vandermonde_lgv v
  exact ⟨hvand, hstep.trans (hvand.trans hval), hvand.trans hval⟩

end StepTwo

end Papers.arxiv_2003_09215
