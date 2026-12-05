module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anqi Dong, Amirhossein Taghvaei, Tryphon T.
   Georgiou, "Lasso formulation of the shortest path problem", arXiv:2005.09152v1 (2020-05-18),
   https://arxiv.org/abs/2005.09152. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatrixTree.Laplacian
public import PaperLib.Combinatorics.SimpleGraph.OneComplex.Basic
public import PaperLib.Combinatorics.WeightedGraph.Metric
public import PaperLib.Optimization.Sparse.TikhonovLasso
public import Mathlib.Combinatorics.SimpleGraph.Paths

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Sym.Sym2

/-!
# Lasso Formulation of the Shortest Path Problem: Core Definitions

This module defines the oriented incidence matrix, path incidence vector, linear programming and
Lasso objectives, and Assumption A1 from Dong, Taghvaei, and Georgiou (*Lasso formulation of the
shortest path problem*, `arXiv:2005.09152v1`, Sections 2–3), stated directly on canonical
`SimpleGraph`, `SimpleGraph.EdgeOrientation`, `SimpleGraph.IsPosEdgeWeight`,
`SimpleGraph.weightedDist`, `SimpleGraph.weightedLapMatrix`, and `Optimization.weightedLassoObj`
carriers.

## Main declarations

* `Papers.arxiv_2005_09152.eq_endpoints_iff`, `incidenceMatrix`: characterization of undirected
  edge endpoints and oriented incidence matrix `D` with respect to a canonical
  `SimpleGraph.EdgeOrientation`.
* `Papers.arxiv_2005_09152.edgeWeight`, `weightMatrix`, `scaledIncidence`: edge weight vector,
  diagonal weight matrix `W`, and scaled incidence matrix `Q = D W⁻¹`.
* `Papers.arxiv_2005_09152.incidenceMatrix_mul_weightMatrix_mul_transpose`: identity
  `D W Dᵀ = L` linking `D` to `G.weightedLapMatrix w`.
* `Papers.arxiv_2005_09152.demandVec`: source–target demand vector `y^{(s,t)}`.
* `Papers.arxiv_2005_09152.walkIncidence`: signed incidence vector `x^{(p)}` of a graph walk `p`,
  with `D x^{(p)} = y^{(s,t)}` and `‖W x^{(p)}‖₁ = length(p)` on trails.
* `Papers.arxiv_2005_09152.HasUniqueShortestPaths`: Assumption A1 (unique shortest paths from `s`
  and `t` to every vertex).
* `Papers.arxiv_2005_09152.lassoObj`, `IsLassoMinimizer`: Lasso objective and minimizers.

## Source correspondence

* Section 2.1 (`main-ArXiv.tex:371-400`): graph, orientation,
  incidence matrix `D`, weighted Laplacian `L = D W Dᵀ`, path incidence vector `x^{(p)}`, and
  weighted path length `‖W x^{(p)}‖₁`.
* Section 3.1, Eq. (3) (`main-ArXiv.tex:576-593`): demand vector `y^{(s,t)}` and
  `D x^{(p)} = y^{(s,t)}`.
* Section 3.2–3.3, Eq. (5) (`main-ArXiv.tex:615-653`): scaled incidence matrix
  `Q = D W⁻¹`, Lasso problem, and Assumption A1.
-/

public section

namespace Papers.arxiv_2005_09152

open Matrix SimpleGraph

section Orientation

variable {V : Type*} {G : SimpleGraph V}

/-- If an undirected edge `e` joins `u` and `v`, then either `src e = u ∧ dst e = v`
or `src e = v ∧ dst e = u`. -/
theorem eq_endpoints_iff (o : EdgeOrientation G) (e : G.edgeSet) {u v : V} :
    e.1 = s(u, v) ↔ (o.src e = u ∧ o.dst e = v) ∨ (o.src e = v ∧ o.dst e = u) := by
  rw [← o.mk_eq e, Sym2.eq_iff]

/-- The oriented incidence matrix `D ∈ ℝ^{V × E}` of `(G, o)`, with entry `+1` at `(src e, e)`,
`-1` at `(dst e, e)`, and `0` elsewhere. -/
noncomputable def incidenceMatrix (o : EdgeOrientation G) : Matrix V G.edgeSet ℝ := by
  classical
  exact Matrix.of fun v e ↦ (if o.src e = v then (1 : ℝ) else 0) - if o.dst e = v then 1 else 0

lemma incidenceMatrix_def (o : EdgeOrientation G) [DecidableEq V] :
    incidenceMatrix o = Matrix.of fun v e ↦
      (if o.src e = v then (1 : ℝ) else 0) - if o.dst e = v then 1 else 0 := by
  ext v e
  unfold incidenceMatrix
  simp only [Matrix.of_apply]
  split_ifs <;> rfl

lemma incidenceMatrix_apply (o : EdgeOrientation G) [DecidableEq V] (v : V) (e : G.edgeSet) :
    incidenceMatrix o v e =
      (if o.src e = v then (1 : ℝ) else 0) - if o.dst e = v then 1 else 0 := by
  rw [incidenceMatrix_def, Matrix.of_apply]

@[simp]
lemma incidenceMatrix_apply_src (o : EdgeOrientation G) (e : G.edgeSet) :
    incidenceMatrix o (o.src e) e = 1 := by
  classical
  simp [incidenceMatrix_apply, (o.src_ne_dst e).symm]

@[simp]
lemma incidenceMatrix_apply_dst (o : EdgeOrientation G) (e : G.edgeSet) :
    incidenceMatrix o (o.dst e) e = -1 := by
  classical
  simp [incidenceMatrix_apply, o.src_ne_dst e]

lemma incidenceMatrix_apply_of_ne (o : EdgeOrientation G) {v : V} {e : G.edgeSet}
    (hs : o.src e ≠ v) (hd : o.dst e ≠ v) : incidenceMatrix o v e = 0 := by
  classical
  simp [incidenceMatrix_apply, hs, hd]

lemma incidenceMatrix_apply_of_not_mem (o : EdgeOrientation G) {v : V} {e : G.edgeSet}
    (hv : v ∉ e.1) : incidenceMatrix o v e = 0 := by
  apply incidenceMatrix_apply_of_ne o
  · intro h
    apply hv
    rw [← o.mk_eq e, ← h]
    exact Sym2.mem_mk_left _ _
  · intro h
    apply hv
    rw [← o.mk_eq e, ← h]
    exact Sym2.mem_mk_right _ _

@[simp]
lemma incidenceMatrix_reverse (o : EdgeOrientation G) :
    incidenceMatrix o.reverse = -incidenceMatrix o := by
  classical
  ext v e
  simp only [incidenceMatrix_apply, EdgeOrientation.reverse_src, EdgeOrientation.reverse_dst,
    Matrix.neg_apply]
  by_cases h1 : o.src e = v <;> by_cases h2 : o.dst e = v <;> simp [h1, h2]

/-- The transpose action `(Dᵀ z)_e = z (src e) - z (dst e)`. -/
@[simp]
lemma transpose_incidenceMatrix_mulVec [Fintype V] (o : EdgeOrientation G) (z : V → ℝ)
    (e : G.edgeSet) : ((incidenceMatrix o)ᵀ *ᵥ z) e = z (o.src e) - z (o.dst e) := by
  classical
  rw [Matrix.mulVec, dotProduct]
  simp only [Matrix.transpose_apply, incidenceMatrix_apply, sub_mul, one_mul, zero_mul, ite_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Every column of the oriented incidence matrix sums to zero. -/
@[simp]
lemma sum_incidenceMatrix_col [Fintype V] (o : EdgeOrientation G) (e : G.edgeSet) :
    ∑ v : V, incidenceMatrix o v e = 0 := by
  have h := transpose_incidenceMatrix_mulVec o (fun _ ↦ (1 : ℝ)) e
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_one, sub_self] at h
  exact h

/-- Dot product of any vector `z` with `D *ᵥ x` equals `∑ e, (z (src e) - z (dst e)) * x e`. -/
lemma dotProduct_incidenceMatrix_mulVec [Fintype V] [Fintype G.edgeSet] (o : EdgeOrientation G)
    (z : V → ℝ) (x : G.edgeSet → ℝ) :
    dotProduct z (incidenceMatrix o *ᵥ x) =
      ∑ e : G.edgeSet, (z (o.src e) - z (o.dst e)) * x e := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  simp only [dotProduct, transpose_incidenceMatrix_mulVec]

/-- The positive weight of an edge `e ∈ G.edgeSet`, evaluated at its endpoints. -/
def edgeWeight (o : EdgeOrientation G) (w : V → V → ℝ) (e : G.edgeSet) : ℝ :=
  w (o.src e) (o.dst e)

lemma edgeWeight_def (o : EdgeOrientation G) (w : V → V → ℝ) (e : G.edgeSet) :
    edgeWeight o w e = w (o.src e) (o.dst e) := by
  rfl

lemma edgeWeight_eq_of_eq_mk (o : EdgeOrientation G) {w : V → V → ℝ}
    (hsymm : ∀ x y, w x y = w y x) {e : G.edgeSet} {u v : V} (h : e.1 = s(u, v)) :
    edgeWeight o w e = w u v := by
  rw [edgeWeight_def]
  rcases (eq_endpoints_iff o e).mp h with ⟨ht, hh⟩ | ⟨ht, hh⟩
  · rw [ht, hh]
  · rw [ht, hh, hsymm]

lemma edgeWeight_pos (o : EdgeOrientation G) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w)
    (e : G.edgeSet) : 0 < edgeWeight o w e :=
  hw.pos (o.adj_src_dst e)

lemma edgeWeight_ne_zero (o : EdgeOrientation G) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w)
    (e : G.edgeSet) : edgeWeight o w e ≠ 0 :=
  (edgeWeight_pos o hw e).ne'

/-- The diagonal edge-weight matrix `W = diag(w_1, ..., w_m)`. -/
noncomputable def weightMatrix (o : EdgeOrientation G) (w : V → V → ℝ) :
    Matrix G.edgeSet G.edgeSet ℝ := by
  classical
  exact Matrix.diagonal (edgeWeight o w)

lemma weightMatrix_def (o : EdgeOrientation G) (w : V → V → ℝ) [DecidableEq G.edgeSet] :
    weightMatrix o w = Matrix.diagonal (edgeWeight o w) := by
  ext e₁ e₂
  unfold weightMatrix
  simp only [Matrix.diagonal_apply]
  split_ifs <;> rfl

/-- The weighted incidence matrix `Q = D W⁻¹` appearing in the Lasso formulation. -/
noncomputable def scaledIncidence (o : EdgeOrientation G) (w : V → V → ℝ) :
    Matrix V G.edgeSet ℝ :=
  Matrix.of fun v e ↦ incidenceMatrix o v e * (edgeWeight o w e)⁻¹

lemma scaledIncidence_def (o : EdgeOrientation G) (w : V → V → ℝ) :
    scaledIncidence o w = Matrix.of fun v e ↦ incidenceMatrix o v e * (edgeWeight o w e)⁻¹ := by
  rfl

@[simp]
lemma scaledIncidence_apply (o : EdgeOrientation G) (w : V → V → ℝ) (v : V) (e : G.edgeSet) :
    scaledIncidence o w v e = incidenceMatrix o v e * (edgeWeight o w e)⁻¹ := by
  rfl

/-- Matrix factorization `Q = D * diag(w⁻¹)`. -/
lemma scaledIncidence_eq_mul_diagonal [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    (o : EdgeOrientation G) (w : V → V → ℝ) :
    scaledIncidence o w = incidenceMatrix o * Matrix.diagonal (fun e ↦ (edgeWeight o w e)⁻¹) := by
  ext v e
  rw [scaledIncidence_apply, Matrix.mul_diagonal]

/-- Applying `Q` to `W x` recovers `D x` whenever edge weights are positive. -/
lemma scaledIncidence_mulVec_weight_mul [Fintype G.edgeSet] (o : EdgeOrientation G) {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) (x : G.edgeSet → ℝ) :
    scaledIncidence o w *ᵥ (fun e ↦ edgeWeight o w e * x e) = incidenceMatrix o *ᵥ x := by
  ext v
  simp only [Matrix.mulVec, dotProduct, scaledIncidence_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hne := edgeWeight_ne_zero o hw e
  field_simp [hne]

/-- The transpose action `(Qᵀ z)_e = (z (src e) - z (dst e)) / w_e`. -/
@[simp]
lemma transpose_scaledIncidence_mulVec [Fintype V] (o : EdgeOrientation G) (w : V → V → ℝ)
    (z : V → ℝ) (e : G.edgeSet) :
    ((scaledIncidence o w)ᵀ *ᵥ z) e = (z (o.src e) - z (o.dst e)) * (edgeWeight o w e)⁻¹ := by
  classical
  rw [Matrix.mulVec, dotProduct]
  have hsum :
      ∑ v : V, scaledIncidence o w v e * z v =
        (∑ v : V, incidenceMatrix o v e * z v) * (edgeWeight o w e)⁻¹ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [scaledIncidence_apply]
    ring
  change ∑ v : V, scaledIncidence o w v e * z v = _
  rw [hsum]
  have hD := transpose_incidenceMatrix_mulVec o z e
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at hD
  rw [hD]

/-- The weighted graph Laplacian identity `D W Dᵀ = L`, connecting `incidenceMatrix o` and
`weightMatrix o w` to `SimpleGraph.weightedLapMatrix`. -/
theorem incidenceMatrix_mul_weightMatrix_mul_transpose [Fintype V] [DecidableEq V]
    [Fintype G.edgeSet] (o : EdgeOrientation G) {w : V → V → ℝ} (hsymm : ∀ x y, w x y = w y x) :
    incidenceMatrix o * weightMatrix o w * (incidenceMatrix o)ᵀ = G.weightedLapMatrix w := by
  classical
  ext u v
  rw [weightMatrix_def, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  by_cases huv : u = v
  · subst huv
    rw [G.weightedLapMatrix_apply_same w u]
    have hterm : ∀ e : G.edgeSet,
        incidenceMatrix o u e * edgeWeight o w e * incidenceMatrix o u e =
          if u ∈ e.1 then edgeWeight o w e else 0 := by
      intro e
      by_cases htu : o.src e = u
      · subst htu
        have hmem : o.src e ∈ e.1 := by rw [← o.mk_eq e]; exact Sym2.mem_mk_left _ _
        simp [hmem]
      · by_cases hhu : o.dst e = u
        · subst hhu
          have hmem : o.dst e ∈ e.1 := by rw [← o.mk_eq e]; exact Sym2.mem_mk_right _ _
          simp [hmem]
        · have hnot : u ∉ e.1 := by
            rw [← o.mk_eq e, Sym2.mem_iff]
            push Not
            exact ⟨Ne.symm htu, Ne.symm hhu⟩
          simp [hnot, incidenceMatrix_apply_of_ne o htu hhu]
    simp_rw [hterm]
    rw [← Finset.sum_filter]
    symm
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun k hk ↦ ⟨s(k, u), by
        rw [Finset.mem_filter] at hk
        exact G.mem_edgeSet.mpr hk.2⟩) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Sym2.mem_mk_right _ _⟩
    · intro k₁ hk₁ k₂ _ heq
      have h1 : s(k₁, u) = s(k₂, u) := congrArg Subtype.val heq
      rw [Sym2.eq_iff] at h1
      rcases h1 with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
      · rfl
      · exfalso
        rw [Finset.mem_filter] at hk₁
        exact G.loopless.irrefl _ hk₁.2
    · intro e he
      rw [Finset.mem_filter] at he
      rcases Sym2.mem_iff.mp (by rw [o.mk_eq e]; exact he.2) with htu | hhu
      · refine ⟨o.dst e, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [htu]
          exact (o.adj_src_dst e).symm
        · apply Subtype.ext
          dsimp
          rw [Sym2.eq_swap, htu, o.mk_eq e]
      · refine ⟨o.src e, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [hhu]
          exact o.adj_src_dst e
        · apply Subtype.ext
          dsimp
          rw [hhu, o.mk_eq e]
    · intro k _
      exact (edgeWeight_eq_of_eq_mk o hsymm rfl).symm
  · by_cases hadj : G.Adj u v
    · rw [G.weightedLapMatrix_apply_of_adj w hadj]
      let e0 : G.edgeSet := ⟨s(u, v), G.mem_edgeSet.mpr hadj⟩
      rw [Finset.sum_eq_single e0]
      · have hpair : (o.src e0 = u ∧ o.dst e0 = v) ∨ (o.src e0 = v ∧ o.dst e0 = u) :=
          (eq_endpoints_iff o e0).mp rfl
        have hw0 : edgeWeight o w e0 = w u v := edgeWeight_eq_of_eq_mk o hsymm rfl
        rcases hpair with ⟨ht, hh⟩ | ⟨ht, hh⟩
        · rw [hw0, ← ht, ← hh, incidenceMatrix_apply_src, incidenceMatrix_apply_dst]
          ring
        · rw [hw0, ← ht, ← hh, incidenceMatrix_apply_src, incidenceMatrix_apply_dst]
          ring
      · intro e _ hne
        have hzero : incidenceMatrix o u e = 0 ∨ incidenceMatrix o v e = 0 := by
          by_contra h
          push Not at h
          have hu : u ∈ e.1 := by
            by_contra hnu; exact h.1 (incidenceMatrix_apply_of_not_mem o hnu)
          have hv : v ∈ e.1 := by
            by_contra hnv; exact h.2 (incidenceMatrix_apply_of_not_mem o hnv)
          apply hne
          apply Subtype.ext
          rw [← o.mk_eq e] at hu hv ⊢
          rcases Sym2.mem_iff.mp hu with h1 | h1 <;> rcases Sym2.mem_iff.mp hv with h2 | h2
          · exact absurd (h1.trans h2.symm) huv
          · rw [← h1, ← h2]
          · rw [← h1, ← h2, Sym2.eq_swap]
          · exact absurd (h1.trans h2.symm) huv
        rcases hzero with hz | hz <;> simp [hz]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [G.weightedLapMatrix_apply_of_not_adj w huv hadj]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      have hzero : incidenceMatrix o u e = 0 ∨ incidenceMatrix o v e = 0 := by
        by_contra h
        push Not at h
        have hu : u ∈ e.1 := by
          by_contra hnu; exact h.1 (incidenceMatrix_apply_of_not_mem o hnu)
        have hv : v ∈ e.1 := by
          by_contra hnv; exact h.2 (incidenceMatrix_apply_of_not_mem o hnv)
        apply hadj
        rw [← o.mk_eq e] at hu hv
        rcases Sym2.mem_iff.mp hu with h1 | h1 <;> rcases Sym2.mem_iff.mp hv with h2 | h2
        · exact absurd (h1.trans h2.symm) huv
        · rw [h1, h2]; exact o.adj_src_dst e
        · rw [h1, h2]; exact (o.adj_src_dst e).symm
        · exact absurd (h1.trans h2.symm) huv
      rcases hzero with hz | hz <;> simp [hz]

end Orientation

section DemandAndWalks

variable {V : Type*} {G : SimpleGraph V}

/-- The source–target demand vector `y^{(s,t)} ∈ ℝ^V` with `+1` at `s`, `-1` at `t`, and `0`
elsewhere (equivalently `e_s - e_t`, vanishing identically when `s = t`). -/
noncomputable def demandVec (s t : V) : V → ℝ := by
  classical
  exact fun v ↦ (if v = s then (1 : ℝ) else 0) - if v = t then 1 else 0

lemma demandVec_def [DecidableEq V] (s t : V) :
    demandVec s t = fun v ↦ (if v = s then (1 : ℝ) else 0) - if v = t then 1 else 0 := by
  ext v
  unfold demandVec
  split_ifs <;> rfl

lemma demandVec_apply [DecidableEq V] (s t v : V) :
    demandVec s t v = (if v = s then (1 : ℝ) else 0) - if v = t then 1 else 0 := by
  rw [demandVec_def]

@[simp]
lemma demandVec_self (s : V) : demandVec s s = 0 := by
  classical
  ext v
  simp [demandVec_apply]

lemma demandVec_apply_left {s t : V} (hst : s ≠ t) : demandVec s t s = 1 := by
  classical
  simp [demandVec_apply, hst]

lemma demandVec_apply_right {s t : V} (hst : s ≠ t) : demandVec s t t = -1 := by
  classical
  simp [demandVec_apply, hst.symm]

lemma demandVec_apply_of_ne {s t v : V} (hvs : v ≠ s) (hvt : v ≠ t) : demandVec s t v = 0 := by
  classical
  simp [demandVec_apply, hvs, hvt]

lemma demandVec_add_demandVec (u v w : V) :
    demandVec u v + demandVec v w = demandVec u w := by
  classical
  ext x
  simp only [Pi.add_apply, demandVec_apply]
  ring

lemma demandVec_swap (s t : V) : demandVec t s = -demandVec s t := by
  classical
  ext x
  simp only [Pi.neg_apply, demandVec_apply]
  ring

@[simp]
lemma sum_demandVec [Fintype V] (s t : V) : ∑ v : V, demandVec s t v = 0 := by
  classical
  simp only [demandVec_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, sub_self]

@[simp]
lemma dotProduct_demandVec [Fintype V] (z : V → ℝ) (s t : V) :
    dotProduct z (demandVec s t) = z s - z t := by
  classical
  simp only [dotProduct, demandVec_apply, mul_sub, mul_ite, mul_one, mul_zero,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- The signed edge indicator of traversing a single oriented step `u → v` along an edge
of `(G, o)`. -/
noncomputable def stepIndicator (o : EdgeOrientation G) (u v : V) : G.edgeSet → ℝ := by
  classical
  exact fun e ↦ if e.1 = s(u, v) then (if o.src e = u then (1 : ℝ) else -1) else 0

lemma stepIndicator_def [DecidableEq V] (o : EdgeOrientation G) (u v : V) :
    stepIndicator o u v =
      fun e ↦ if e.1 = s(u, v) then (if o.src e = u then (1 : ℝ) else -1) else 0 := by
  ext e
  unfold stepIndicator
  split_ifs <;> rfl

lemma stepIndicator_apply [DecidableEq V] (o : EdgeOrientation G) (u v : V) (e : G.edgeSet) :
    stepIndicator o u v e =
      if e.1 = s(u, v) then (if o.src e = u then (1 : ℝ) else -1) else 0 := by
  rw [stepIndicator_def]

lemma stepIndicator_apply_of_ne (o : EdgeOrientation G) {u v : V} {e : G.edgeSet}
    (h : e.1 ≠ s(u, v)) : stepIndicator o u v e = 0 := by
  classical
  simp [stepIndicator_apply, h]

lemma stepIndicator_apply_src (o : EdgeOrientation G) (e : G.edgeSet) :
    stepIndicator o (o.src e) (o.dst e) e = 1 := by
  classical
  simp [stepIndicator_apply, o.mk_eq e]

lemma stepIndicator_apply_dst (o : EdgeOrientation G) (e : G.edgeSet) :
    stepIndicator o (o.dst e) (o.src e) e = -1 := by
  classical
  simp [stepIndicator_apply, Sym2.eq_swap, o.mk_eq e, o.src_ne_dst e]

lemma stepIndicator_swap (o : EdgeOrientation G) {u v : V} (huv : u ≠ v) :
    stepIndicator o v u = -stepIndicator o u v := by
  classical
  ext e
  simp only [stepIndicator_apply, Pi.neg_apply]
  rw [Sym2.eq_swap]
  by_cases he : e.1 = s(u, v)
  · rcases (eq_endpoints_iff o e).mp he with ⟨ht, _⟩ | ⟨ht, _⟩
    · simp [he, ht, huv]
    · simp [he, ht, huv.symm]
  · simp [he]

/-- The incidence matrix applied to a single step indicator equals `demandVec u v`. -/
lemma incidenceMatrix_mulVec_stepIndicator [Fintype G.edgeSet] (o : EdgeOrientation G)
    {u v : V} (h : G.Adj u v) :
    incidenceMatrix o *ᵥ stepIndicator o u v = demandVec u v := by
  classical
  let e0 : G.edgeSet := ⟨s(u, v), G.mem_edgeSet.mpr h⟩
  ext x
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single e0]
  · have hpair : (o.src e0 = u ∧ o.dst e0 = v) ∨ (o.src e0 = v ∧ o.dst e0 = u) :=
      (eq_endpoints_iff o e0).mp rfl
    rcases hpair with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · simp only [stepIndicator_apply, e0, ↓reduceIte, ht, mul_one,
        incidenceMatrix_apply, demandVec_apply, hh, eq_comm]
    · simp only [stepIndicator_apply, e0, ↓reduceIte, ht, h.ne.symm, mul_neg_one,
        incidenceMatrix_apply, demandVec_apply, hh, eq_comm]
      ring
  · intro e _ hne
    have hne' : e.1 ≠ s(u, v) := fun heq ↦ hne (Subtype.ext heq)
    rw [stepIndicator_apply_of_ne o hne', mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- The signed incidence vector `x^{(p)} ∈ ℝ^E` of a walk `p : G.Walk u v`, summing `+1`
when `p` traverses an edge from `src` to `dst` and `-1` when traversing from `dst` to `src`. -/
noncomputable def walkIncidence (o : EdgeOrientation G) :
    ∀ {u v : V}, G.Walk u v → G.edgeSet → ℝ
  | _, _, .nil => 0
  | u, _, .cons (v := v) _ q => stepIndicator o u v + walkIncidence o q

@[simp]
lemma walkIncidence_nil (o : EdgeOrientation G) (u : V) :
    walkIncidence o (Walk.nil : G.Walk u u) = 0 := by
  rfl

@[simp]
lemma walkIncidence_cons (o : EdgeOrientation G) {u v w : V} (h : G.Adj u v) (q : G.Walk v w) :
    walkIncidence o (Walk.cons h q) = stepIndicator o u v + walkIncidence o q := by
  rfl

@[simp]
lemma walkIncidence_append (o : EdgeOrientation G) {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) :
    walkIncidence o (p.append q) = walkIncidence o p + walkIncidence o q := by
  induction p with
  | nil => simp
  | cons h p ih =>
    simp only [Walk.cons_append, walkIncidence_cons, ih, add_assoc]

@[simp]
lemma walkIncidence_concat (o : EdgeOrientation G) {u v w : V}
    (p : G.Walk u v) (h : G.Adj v w) :
    walkIncidence o (p.concat h) = walkIncidence o p + stepIndicator o v w := by
  rw [Walk.concat_eq_append]
  simp

@[simp]
lemma walkIncidence_reverse (o : EdgeOrientation G) {u v : V} (p : G.Walk u v) :
    walkIncidence o p.reverse = -walkIncidence o p := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [Walk.reverse_cons, walkIncidence_append, ih, walkIncidence_cons,
      walkIncidence_cons, walkIncidence_nil, add_zero,
      stepIndicator_swap o h.ne, neg_add, add_comm]

/-- Equation (3): for every walk `p` from `s` to `t`, `D x^{(p)} = y^{(s,t)}`. -/
theorem incidenceMatrix_mulVec_walkIncidence [Fintype G.edgeSet] (o : EdgeOrientation G)
    {s t : V} (p : G.Walk s t) :
    incidenceMatrix o *ᵥ walkIncidence o p = demandVec s t := by
  induction p with
  | nil => simp
  | cons h q ih =>
    rw [walkIncidence_cons, Matrix.mulVec_add, incidenceMatrix_mulVec_stepIndicator o h, ih,
      demandVec_add_demandVec]

/-- Closed walks lie in the kernel of the oriented incidence matrix `D` (Remark 3.1). -/
theorem incidenceMatrix_mulVec_walkIncidence_closed [Fintype G.edgeSet] (o : EdgeOrientation G)
    {s : V} (p : G.Walk s s) : incidenceMatrix o *ᵥ walkIncidence o p = 0 := by
  rw [incidenceMatrix_mulVec_walkIncidence, demandVec_self]

/-- Any edge not appearing in `p.edges` has entry `0` in `walkIncidence o p`. -/
lemma walkIncidence_apply_of_not_mem_edges (o : EdgeOrientation G) {u v : V} (p : G.Walk u v)
    {e : G.edgeSet} (he : e.1 ∉ p.edges) : walkIncidence o p e = 0 := by
  induction p with
  | nil => rfl
  | cons h q ih =>
    rw [Walk.edges_cons, List.mem_cons] at he
    push Not at he
    rw [walkIncidence_cons, Pi.add_apply, stepIndicator_apply_of_ne o he.1, ih he.2, zero_add]

/-- On any trail `p` (in particular, any path), `|x^{(p)}_e| = 1` if `e ∈ p.edges` and `0`
otherwise. -/
theorem abs_walkIncidence_of_isTrail [DecidableEq V] (o : EdgeOrientation G) {u v : V}
    {p : G.Walk u v} (hp : p.IsTrail) (e : G.edgeSet) :
    |walkIncidence o p e| = if e.1 ∈ p.edges then 1 else 0 := by
  induction p with
  | nil => simp
  | cons h q ih =>
    rename_i u₁ v₁ w₁
    rw [Walk.isTrail_cons] at hp
    rcases hp with ⟨hq, hnot⟩
    rw [walkIncidence_cons, Pi.add_apply]
    by_cases he : e.1 = s(u₁, v₁)
    · have hq0 : walkIncidence o q e = 0 :=
        walkIncidence_apply_of_not_mem_edges o q (by rwa [he])
      have hmem : e.1 ∈ (Walk.cons h q).edges := by simp [he]
      rw [hq0, add_zero, if_pos_eq hmem, stepIndicator_apply]
      · simp only [he, ↓reduceIte]
        split_ifs <;> norm_num
    · rw [stepIndicator_apply_of_ne o he, zero_add, ih hq]
      simp [he]
where
  if_pos_eq {P : Prop} [Decidable P] (hP : P) {a b : ℝ} : (if P then a else b) = a := by
    simp [hP]

/-- Section 2.1 length identity: for any trail (or path) `p`, `‖W x^{(p)}‖₁ = length(p)`. -/
theorem sum_edgeWeight_mul_abs_walkIncidence [Fintype G.edgeSet] (o : EdgeOrientation G)
    {w : V → V → ℝ} (hsymm : ∀ x y, w x y = w y x) {u v : V} {p : G.Walk u v} (hp : p.IsTrail) :
    ∑ e : G.edgeSet, edgeWeight o w e * |walkIncidence o p e| = p.weight w := by
  classical
  induction p with
  | nil => simp [Walk.weight_nil]
  | cons h q ih =>
    rename_i u₁ v₁ w₁
    have hp' := hp
    rw [Walk.isTrail_cons] at hp
    rcases hp with ⟨hq, hnot⟩
    rw [Walk.weight_cons, ← ih hq]
    let e0 : G.edgeSet := ⟨s(u₁, v₁), G.mem_edgeSet.mpr h⟩
    have hsplit : ∀ e : G.edgeSet,
        edgeWeight o w e * |walkIncidence o (Walk.cons h q) e| =
          (if e = e0 then edgeWeight o w e0 else 0) +
            edgeWeight o w e * |walkIncidence o q e| := by
      intro e
      rw [abs_walkIncidence_of_isTrail o hp' e, abs_walkIncidence_of_isTrail o hq e]
      by_cases he : e = e0
      · subst he
        have hnot' : e0.1 ∉ q.edges := hnot
        simp [e0, hnot']
      · have hne : e.1 ≠ s(u₁, v₁) := fun hEq ↦ he (Subtype.ext hEq)
        simp [he, hne]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, add_left_inj]
    exact edgeWeight_eq_of_eq_mk o hsymm (e := e0) rfl

end DemandAndWalks

section ShortestPathsAndLasso

variable {V : Type*}

/-- Assumption A1 (`main-ArXiv.tex:652`): the shortest path between `s` or `t` and any other
vertex in `(G, w)` is unique. -/
def HasUniqueShortestPaths (G : SimpleGraph V) (w : V → V → ℝ) (s t : V) : Prop :=
  (∀ v : V, ∃! p : G.Walk s v, p.IsPath ∧ p.weight w = G.weightedDist w s v) ∧
  (∀ v : V, ∃! p : G.Walk t v, p.IsPath ∧ p.weight w = G.weightedDist w t v)

lemma hasUniqueShortestPaths_def (G : SimpleGraph V) (w : V → V → ℝ) (s t : V) :
    HasUniqueShortestPaths G w s t =
      ((∀ v : V, ∃! p : G.Walk s v, p.IsPath ∧ p.weight w = G.weightedDist w s v) ∧
       (∀ v : V, ∃! p : G.Walk t v, p.IsPath ∧ p.weight w = G.weightedDist w t v)) := by
  rfl

lemma hasUniqueShortestPaths_iff {G : SimpleGraph V} {w : V → V → ℝ} {s t : V} :
    HasUniqueShortestPaths G w s t ↔
      (∀ v : V, ∃! p : G.Walk s v, p.IsPath ∧ p.weight w = G.weightedDist w s v) ∧
      (∀ v : V, ∃! p : G.Walk t v, p.IsPath ∧ p.weight w = G.weightedDist w t v) := by
  rfl

lemma HasUniqueShortestPaths.symm {G : SimpleGraph V} {w : V → V → ℝ} {s t : V}
    (h : HasUniqueShortestPaths G w s t) : HasUniqueShortestPaths G w t s :=
  ⟨h.2, h.1⟩

/-- Every finite connected positively weighted graph admits a shortest path between any two
vertices. -/
theorem exists_shortestPath_finite [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) (u v : V) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.weight w = G.weightedDist w u v := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hcomp : CompleteSpace (G.WeightedMetric w hG hw) :=
    (G.completeSpace_weightedMetric_iff_forall_closedBall_finite hG hw).mpr fun _ _ ↦
      Set.toFinite _
  exact G.exists_isPath_weight_eq_weightedDist_of_complete hG hw hcomp u v

/-- The Lasso objective (Equation (5), `main-ArXiv.tex:617`):
`f_λ(β) = (1 / 2) ‖y^{(s,t)} - Q β‖₂² + λ ‖β‖₁`, defined directly via
`Optimization.weightedLassoObj`. -/
noncomputable def lassoObj [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (o : EdgeOrientation G) (w : V → V → ℝ) (s t : V) (lam : ℝ) (β : G.edgeSet → ℝ) : ℝ :=
  Optimization.weightedLassoObj (scaledIncidence o w) (demandVec s t) (fun _ ↦ lam) β

lemma lassoObj_def [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (o : EdgeOrientation G) (w : V → V → ℝ) (s t : V) (lam : ℝ) (β : G.edgeSet → ℝ) :
    lassoObj o w s t lam β =
      Optimization.weightedLassoObj (scaledIncidence o w) (demandVec s t) (fun _ ↦ lam) β := by
  rfl

lemma lassoObj_eq [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (o : EdgeOrientation G) (w : V → V → ℝ) (s t : V) (lam : ℝ) (β : G.edgeSet → ℝ) :
    lassoObj o w s t lam β =
      (1 / 2 : ℝ) * PaperLib.Matrix.vecL2NormSq (demandVec s t - scaledIncidence o w *ᵥ β) +
        lam * ∑ e : G.edgeSet, |β e| := by
  rw [lassoObj_def, Optimization.weightedLassoObj_def, Finset.mul_sum]

/-- Predicate that `β` is a global minimizer of the shortest-path Lasso problem (4). -/
def IsLassoMinimizer [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (o : EdgeOrientation G) (w : V → V → ℝ) (s t : V) (lam : ℝ) (β : G.edgeSet → ℝ) : Prop :=
  Optimization.IsWeightedLassoMin (scaledIncidence o w) (demandVec s t) (fun _ ↦ lam) β

lemma isLassoMinimizer_def [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (o : EdgeOrientation G) (w : V → V → ℝ) (s t : V) (lam : ℝ) (β : G.edgeSet → ℝ) :
    IsLassoMinimizer o w s t lam β =
      Optimization.IsWeightedLassoMin (scaledIncidence o w) (demandVec s t) (fun _ ↦ lam) β := by
  rfl

lemma isLassoMinimizer_iff [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {o : EdgeOrientation G} {w : V → V → ℝ} {s t : V} {lam : ℝ} {β : G.edgeSet → ℝ} :
    IsLassoMinimizer o w s t lam β ↔
      ∀ β' : G.edgeSet → ℝ, lassoObj o w s t lam β ≤ lassoObj o w s t lam β' := by
  rw [isLassoMinimizer_def, Optimization.isWeightedLassoMin_iff]
  rfl

/-- For every `λ > 0`, the shortest-path Lasso problem admits at least one global minimizer. -/
theorem exists_isLassoMinimizer [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (o : EdgeOrientation G) (w : V → V → ℝ) (s t : V) {lam : ℝ} (hlam : 0 < lam) :
    ∃ β : G.edgeSet → ℝ, IsLassoMinimizer o w s t lam β :=
  Optimization.exists_isWeightedLassoMin (fun _ ↦ hlam)

end ShortestPathsAndLasso

end Papers.arxiv_2005_09152
