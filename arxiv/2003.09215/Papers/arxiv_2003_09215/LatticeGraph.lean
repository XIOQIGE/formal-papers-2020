module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rui Xiong, "Schur Polynomials through Lindström Gessel Viennot Lemma", arXiv:2003.09215 (v1),
https://arxiv.org/abs/2003.09215v1. Original paper copyright (c) 2020 Rui Xiong, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.Combinatorics.Network.GesselViennot

/-!
# Planar Lattice Graph, LGV Bridge, and Main Weighted Path Lemma (`arXiv:2003.09215`)

Formalization of Section 1 ( and lattice graph setup) and Section 2 (Main Lemma
and ) of Rui Xiong, *Schur Polynomials through Lindström Gessel Viennot
Lemma* (`arXiv:2003.09215v1`, `SchurPolynomialsThroughLGVLemma.tex`).

## Main declarations

1. **Lindström–Gessel–Viennot bridge**:
   `det_totalPathWeight_eq_sum_nonIntersecting_of_digraph`,
   `det_totalPathWeight_eq_sum_nonIntersecting_of_digraph_id`, `arrowWalkEquivInduce`,
   `det_totalPathWeight_induce_eq_sum_nonIntersecting`,
   `det_totalPathWeight_induce_eq_sum_nonIntersecting_id`.
2. **Planar lattice digraph and enclosing boxes**:
   `latticeDigraph`, `isAcyclic_latticeDigraph`, `latticeBox`, `latticeBoxDigraph`,
   `isAcyclic_latticeBoxDigraph`, `latticeWalkEquivBox`.
3. **Total lattice path weight and decompositions**:
   `latticeWalkWeight`, `latticePathWeightSum`, `latticePathWeightSum_eq_totalPathWeight_box`,
   `latticePathWeightSum_rec_target`, `latticePathWeightSum_rec_source`,
   `latticePathWeightSum_eq_sum_cut_antidiag`, `latticePathWeightSum_eq_sum_cut_row`,
   `latticePathWeightSum_shift_snd`, `det_latticePathWeightSum_eq_sum_nonIntersecting`,
   `det_latticePathWeightSum_eq_sum_nonIntersecting_id`.
4. **Section 2 edge weights, Main Lemma, and Corollary**:
   `mainWeight`, `latticePathWeightSum_mainWeight_one_one`,
   `latticePathWeightSum_mainWeight_one_t`, `latticePathWeightSum_mainWeight_one_zero`,
   `latticePathWeightSum_mainWeight_one_t_eq_pow`, `mainWeight_witness_fin_three`.

## Source correspondence

* Section 1 (, lines 44–61):
  `det_totalPathWeight_eq_sum_nonIntersecting_of_digraph`,
  `det_totalPathWeight_eq_sum_nonIntersecting_of_digraph_id`, `arrowWalkEquivInduce`,
  `det_totalPathWeight_induce_eq_sum_nonIntersecting`.
* Section 1 (lattice graph setup, lines 94–95): `latticeDigraph`, `isAcyclic_latticeDigraph`,
  `latticeBox`, `latticeBoxDigraph`, `latticeWalkEquivBox`, `latticePathWeightSum`.
* Section 2 (Main Lemma, lines 107–134): `mainWeight`,
  `latticePathWeightSum_mainWeight_one_one`.
* Section 2 (Corollary , lines 145–150):
  `latticePathWeightSum_mainWeight_one_t`, `latticePathWeightSum_mainWeight_one_zero`,
  `latticePathWeightSum_mainWeight_one_t_eq_pow`.

## Formalization Notes

* In `SchurPolynomialsThroughLGVLemma.tex` (`arXiv:2003.09215v1`),
  the inductive diagram on line 125 labels the horizontal arc `(m - 1, n) → (m, n)` with
  `x_m - x_{m+n-1}`, whereas the edge-weight formula `x_j - x_{i+j}` on line 110 and the
  inductive calculation on line 129 give `x_n - x_{m+n-1}`.
-/

@[expose] public section

namespace Papers.arxiv_2003_09215

open Finset

/-! ### Section 1: Lindström–Gessel–Viennot Lemma bridges -/

section LGVBridge

/-- **Lindström–Gessel–Viennot Lemma** on a finite acyclic digraph `D : Digraph V`. -/
theorem det_totalPathWeight_eq_sum_nonIntersecting_of_digraph {V : Type*} [Finite V]
    {D : Digraph V} (hD : D.IsAcyclic) {R : Type*} [CommRing R]
    (w : ∀ x y, D.AdjHom x y → R) {r : ℕ} (A B : Fin r → V) :
    (Matrix.of fun i j : Fin r ↦
        TauCeti.totalPathWeight (Digraph.isAcyclic_iff_quiverIsAcyclic.mp hD)
          w (A i) (B j)).det =
      ∑ σ : Equiv.Perm (Fin r),
        Equiv.Perm.sign σ •
          ∑ P ∈ TauCeti.nonIntersectingFinset
              (Digraph.isAcyclic_iff_quiverIsAcyclic.mp hD) A B σ,
            TauCeti.pathTupleWeight w P :=
  Digraph.IsAcyclic.det_totalPathWeight_eq_sum_nonIntersecting hD w A B

/-- **Order-preserving Lindström–Gessel–Viennot Lemma** on a finite acyclic digraph `D`. -/
theorem det_totalPathWeight_eq_sum_nonIntersecting_of_digraph_id {V : Type*} [Finite V]
    {D : Digraph V} (hD : D.IsAcyclic) {R : Type*} [CommRing R]
    (w : ∀ x y, D.AdjHom x y → R) {r : ℕ} (A B : Fin r → V)
    (hord : ∀ σ : Equiv.Perm (Fin r), σ ≠ 1 →
      ∀ P : TauCeti.PathTuple D.AdjHom A B σ, ¬ TauCeti.IsNonIntersecting P) :
    (Matrix.of fun i j : Fin r ↦
        TauCeti.totalPathWeight (Digraph.isAcyclic_iff_quiverIsAcyclic.mp hD)
          w (A i) (B j)).det =
      ∑ P ∈ TauCeti.nonIntersectingFinset
          (Digraph.isAcyclic_iff_quiverIsAcyclic.mp hD) A B 1,
        TauCeti.pathTupleWeight w P :=
  Digraph.IsAcyclic.det_totalPathWeight_eq_sum_nonIntersecting_id hD w A B hord

/-- Canonical digraph homomorphism embedding `D.induce S` into `D`. -/
def induceHom {V : Type*} (D : Digraph V) (S : Set V) : (D.induce S).Hom D where
  toFun := Subtype.val
  map_rel' h := Digraph.induce_adj.mp h

/-- Forward map lifting a walk in `D` whose vertices all lie in `S` to a walk in `D.induce S`. -/
def arrowWalkToInduce {V : Type*} {D : Digraph V} {S : Set V} {a : V} :
    ∀ {b : V} (p : TauCeti.ArrowWalk D.AdjHom a b),
      (∀ x ∈ p.vertices, x ∈ S) → (ha : a ∈ S) → (hb : b ∈ S) →
      TauCeti.ArrowWalk (D.induce S).AdjHom ⟨a, ha⟩ ⟨b, hb⟩
  | _, @Quiver.Path.nil _ .(_) _, _, ha, hb =>
    (TauCeti.ArrowWalk.nil (⟨a, ha⟩ : S) :
      TauCeti.ArrowWalk (D.induce S).AdjHom ⟨a, ha⟩ ⟨a, hb⟩)
  | _, @Quiver.Path.cons _ .(_) _ _ _ q e, hp, ha, _ =>
    let hq : ∀ x ∈ TauCeti.ArrowWalk.vertices q, x ∈ S := fun x hx ↦
      hp x (by
        rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
        exact .inl hx)
    let hb := hq _ (@Quiver.Path.end_mem_vertices V ⟨D.AdjHom⟩ _ _ q)
    (arrowWalkToInduce q hq ha hb).cons ⟨Digraph.induce_adj.mpr e.down⟩

private lemma vertices_arrowWalkToInduce {V : Type*} {D : Digraph V} {S : Set V}
    {a b : V} (p : TauCeti.ArrowWalk D.AdjHom a b) (hp : ∀ x ∈ p.vertices, x ∈ S)
    (ha : a ∈ S) (hb : b ∈ S) :
    (arrowWalkToInduce p hp ha hb).vertices.map Subtype.val = p.vertices := by
  induction p with
  | nil => simp [arrowWalkToInduce]
  | cons q e ih =>
    simp only [arrowWalkToInduce]
    rw [TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_cons,
      List.concat_eq_append, List.concat_eq_append, List.map_append, List.map_singleton]
    congr 1
    exact ih _ _

/-- Equivalence between directed walks from `u` to `v` in `D` and directed walks from `⟨u, hu⟩`
to `⟨v, hv⟩` in `D.induce S`, provided every vertex visited by any walk from `u` to `v` lies in
`S`. -/
def arrowWalkEquivInduce {V : Type*} (D : Digraph V) (S : Set V)
    {u v : V} (hu : u ∈ S) (hv : v ∈ S)
    (hS : ∀ p : TauCeti.ArrowWalk D.AdjHom u v, ∀ x ∈ p.vertices, x ∈ S) :
    TauCeti.ArrowWalk D.AdjHom u v ≃
      TauCeti.ArrowWalk (D.induce S).AdjHom ⟨u, hu⟩ ⟨v, hv⟩ where
  toFun p := arrowWalkToInduce p (hS p) hu hv
  invFun q := (induceHom D S).mapArrowWalk q
  left_inv p := by
    apply TauCeti.ArrowWalk.vertices_injective
    rw [Digraph.Hom.vertices_mapArrowWalk]
    exact vertices_arrowWalkToInduce p (hS p) hu hv
  right_inv q := by
    apply TauCeti.ArrowWalk.vertices_injective
    apply (List.map_injective_iff.mpr Subtype.val_injective)
    have hq_map : (arrowWalkToInduce ((induceHom D S).mapArrowWalk q)
        (hS ((induceHom D S).mapArrowWalk q)) hu hv).vertices.map Subtype.val =
        ((induceHom D S).mapArrowWalk q).vertices :=
      vertices_arrowWalkToInduce _ _ hu hv
    exact hq_map.trans (Digraph.Hom.vertices_mapArrowWalk (induceHom D S) q)

/-- Projecting the vertices of `arrowWalkEquivInduce` back to `V` recovers `p.vertices`. -/
theorem vertices_arrowWalkEquivInduce {V : Type*} (D : Digraph V) (S : Set V)
    {u v : V} (hu : u ∈ S) (hv : v ∈ S)
    (hS : ∀ p : TauCeti.ArrowWalk D.AdjHom u v, ∀ x ∈ p.vertices, x ∈ S)
    (p : TauCeti.ArrowWalk D.AdjHom u v) :
    (arrowWalkEquivInduce D S hu hv hS p).vertices.map Subtype.val = p.vertices :=
  vertices_arrowWalkToInduce p (hS p) hu hv

@[simp]
theorem vertices_arrowWalkEquivInduce_symm {V : Type*} (D : Digraph V) (S : Set V)
    {u v : V} (hu : u ∈ S) (hv : v ∈ S)
    (hS : ∀ p : TauCeti.ArrowWalk D.AdjHom u v, ∀ x ∈ p.vertices, x ∈ S)
    (q : TauCeti.ArrowWalk (D.induce S).AdjHom ⟨u, hu⟩ ⟨v, hv⟩) :
    ((arrowWalkEquivInduce D S hu hv hS).symm q).vertices = q.vertices.map Subtype.val :=
  Digraph.Hom.vertices_mapArrowWalk (induceHom D S) q

theorem areVertexDisjoint_arrowWalkEquivInduce_iff {V : Type*} (D : Digraph V) (S : Set V)
    {u₁ v₁ u₂ v₂ : V} (hu₁ : u₁ ∈ S) (hv₁ : v₁ ∈ S) (hu₂ : u₂ ∈ S) (hv₂ : v₂ ∈ S)
    (hS₁ : ∀ p : TauCeti.ArrowWalk D.AdjHom u₁ v₁, ∀ x ∈ p.vertices, x ∈ S)
    (hS₂ : ∀ p : TauCeti.ArrowWalk D.AdjHom u₂ v₂, ∀ x ∈ p.vertices, x ∈ S)
    (p₁ : TauCeti.ArrowWalk D.AdjHom u₁ v₁) (p₂ : TauCeti.ArrowWalk D.AdjHom u₂ v₂) :
    TauCeti.AreVertexDisjoint
        (arrowWalkEquivInduce D S hu₁ hv₁ hS₁ p₁)
        (arrowWalkEquivInduce D S hu₂ hv₂ hS₂ p₂) ↔
      TauCeti.AreVertexDisjoint p₁ p₂ := by
  simp only [TauCeti.areVertexDisjoint_iff]
  constructor
  · intro h x hx₁ hx₂
    have hxS : x ∈ S := hS₁ p₁ x hx₁
    have h₁ : (⟨x, hxS⟩ : S) ∈ (arrowWalkEquivInduce D S hu₁ hv₁ hS₁ p₁).vertices := by
      rw [← List.mem_map_of_injective Subtype.val_injective, vertices_arrowWalkEquivInduce]
      exact hx₁
    have h₂ : (⟨x, hxS⟩ : S) ∈ (arrowWalkEquivInduce D S hu₂ hv₂ hS₂ p₂).vertices := by
      rw [← List.mem_map_of_injective Subtype.val_injective, vertices_arrowWalkEquivInduce]
      exact hx₂
    exact h ⟨x, hxS⟩ h₁ h₂
  · intro h x hx₁ hx₂
    have h₁ : x.1 ∈ p₁.vertices := by
      rw [← vertices_arrowWalkEquivInduce D S hu₁ hv₁ hS₁ p₁]
      exact List.mem_map_of_mem hx₁
    have h₂ : x.1 ∈ p₂.vertices := by
      rw [← vertices_arrowWalkEquivInduce D S hu₂ hv₂ hS₂ p₂]
      exact List.mem_map_of_mem hx₂
    exact h x.1 h₁ h₂

private lemma pathWeight_mapArrowWalk_induceHom {V : Type*} (D : Digraph V) (S : Set V)
    {R : Type*} [Monoid R] (w : ∀ x y, D.AdjHom x y → R)
    {a b : S} (q : TauCeti.ArrowWalk (D.induce S).AdjHom a b) :
    TauCeti.pathWeight w ((induceHom D S).mapArrowWalk q) =
      TauCeti.pathWeight (fun x y e ↦ w x.1 y.1 ⟨Digraph.induce_adj.mp e.down⟩) q := by
  induction q with
  | nil =>
    rw [show (induceHom D S).mapArrowWalk (TauCeti.ArrowWalk.nil a) =
        TauCeti.ArrowWalk.nil (induceHom D S a) from rfl,
      TauCeti.pathWeight_nil, TauCeti.pathWeight_nil]
  | @cons b c q' e ih =>
    let e' : D.AdjHom (induceHom D S b) (induceHom D S c) := ⟨Digraph.induce_adj.mp e.down⟩
    have hcons : (induceHom D S).mapArrowWalk (TauCeti.ArrowWalk.cons q' e) =
        ((induceHom D S).mapArrowWalk q').cons e' := rfl
    rw [hcons, TauCeti.pathWeight_cons, TauCeti.pathWeight_cons, ih]
    rfl

@[simp]
theorem pathWeight_arrowWalkEquivInduce_symm {V : Type*} (D : Digraph V) (S : Set V)
    {u v : V} (hu : u ∈ S) (hv : v ∈ S)
    (hS : ∀ p : TauCeti.ArrowWalk D.AdjHom u v, ∀ x ∈ p.vertices, x ∈ S)
    {R : Type*} [Monoid R] (w : ∀ x y, D.AdjHom x y → R)
    (q : TauCeti.ArrowWalk (D.induce S).AdjHom ⟨u, hu⟩ ⟨v, hv⟩) :
    TauCeti.pathWeight w ((arrowWalkEquivInduce D S hu hv hS).symm q) =
      TauCeti.pathWeight (fun x y e ↦ w x.1 y.1 ⟨Digraph.induce_adj.mp e.down⟩) q :=
  pathWeight_mapArrowWalk_induceHom D S w q

@[simp]
theorem pathWeight_arrowWalkEquivInduce {V : Type*} (D : Digraph V) (S : Set V)
    {u v : V} (hu : u ∈ S) (hv : v ∈ S)
    (hS : ∀ p : TauCeti.ArrowWalk D.AdjHom u v, ∀ x ∈ p.vertices, x ∈ S)
    {R : Type*} [Monoid R] (w : ∀ x y, D.AdjHom x y → R)
    (p : TauCeti.ArrowWalk D.AdjHom u v) :
    TauCeti.pathWeight (fun x y e ↦ w x.1 y.1 ⟨Digraph.induce_adj.mp e.down⟩)
        (arrowWalkEquivInduce D S hu hv hS p) =
      TauCeti.pathWeight w p := by
  conv_rhs => rw [← (arrowWalkEquivInduce D S hu hv hS).symm_apply_apply p]
  exact (pathWeight_arrowWalkEquivInduce_symm D S hu hv hS w _).symm

/-- Finiteness of walks from `u` to `v` in an acyclic digraph `D` whenever all visited vertices
lie in a finite set `S : Finset V`. -/
theorem finite_arrowWalk_of_induce {V : Type*} {D : Digraph V} (hD : D.IsAcyclic)
    (S : Finset V) {u v : V} (hu : u ∈ S) (hv : v ∈ S)
    (hS : ∀ p : TauCeti.ArrowWalk D.AdjHom u v, ∀ x ∈ p.vertices, x ∈ S) :
    Finite (TauCeti.ArrowWalk D.AdjHom u v) := by
  have hS_acyc : @TauCeti.Quiver.IsAcyclic ↥(S : Set V) ⟨(D.induce (S : Set V)).AdjHom⟩ :=
    Digraph.isAcyclic_iff_quiverIsAcyclic.mp (hD.induce (S : Set V))
  have hfin : Finite (TauCeti.ArrowWalk (D.induce (S : Set V)).AdjHom ⟨u, hu⟩ ⟨v, hv⟩) :=
    TauCeti.finite_arrowWalk_of_isAcyclic hS_acyc ⟨u, hu⟩ ⟨v, hv⟩
  exact Finite.of_equiv _ (arrowWalkEquivInduce D (S : Set V) hu hv hS).symm

/-- **Boxed Lindström–Gessel–Viennot Lemma**: on an arbitrary (possibly infinite) acyclic digraph
`D : Digraph V`, if a finite vertex set `S : Finset V` contains all sources `A i`, targets `B j`,
and all vertices visited by any directed walk from `A i` to `B j`, then the LGV determinant formula
holds directly on walks in `D`. -/
theorem det_totalPathWeight_induce_eq_sum_nonIntersecting {V : Type*} {D : Digraph V}
    (hD : D.IsAcyclic) (S : Finset V) {R : Type*} [CommRing R] (w : ∀ x y, D.AdjHom x y → R)
    {r : ℕ} (A B : Fin r → V) (hA : ∀ i, A i ∈ S) (hB : ∀ j, B j ∈ S)
    (hwalks : ∀ i j (p : TauCeti.ArrowWalk D.AdjHom (A i) (B j)), ∀ v ∈ p.vertices, v ∈ S) :
    (Matrix.of fun i j : Fin r ↦
        ∑ᶠ p : TauCeti.ArrowWalk D.AdjHom (A i) (B j), TauCeti.pathWeight w p).det =
      ∑ σ : Equiv.Perm (Fin r),
        Equiv.Perm.sign σ •
          ∑ᶠ P : {P : TauCeti.PathTuple D.AdjHom A B σ // TauCeti.IsNonIntersecting P},
            TauCeti.pathTupleWeight w P.1 := by
  classical
  let DS := D.induce (S : Set V)
  have hDS_acyc : DS.IsAcyclic := hD.induce (S : Set V)
  have hQ_acyc : @TauCeti.Quiver.IsAcyclic ↥(S : Set V) ⟨DS.AdjHom⟩ :=
    Digraph.isAcyclic_iff_quiverIsAcyclic.mp hDS_acyc
  let A' : Fin r → ↥(S : Set V) := fun i ↦ ⟨A i, hA i⟩
  let B' : Fin r → ↥(S : Set V) := fun j ↦ ⟨B j, hB j⟩
  let wS : ∀ x y : ↥(S : Set V), DS.AdjHom x y → R :=
    fun x y e ↦ w x.1 y.1 ⟨Digraph.induce_adj.mp e.down⟩
  have hmat :
      (Matrix.of fun i j : Fin r ↦
        ∑ᶠ p : TauCeti.ArrowWalk D.AdjHom (A i) (B j), TauCeti.pathWeight w p) =
      (Matrix.of fun i j : Fin r ↦
        TauCeti.totalPathWeight hQ_acyc wS (A' i) (B' j)) := by
    ext i j
    simp only [Matrix.of_apply, TauCeti.totalPathWeight_def]
    let e := arrowWalkEquivInduce D (S : Set V) (hA i) (hB j) (hwalks i j)
    have hfin_box : Finite (TauCeti.ArrowWalk DS.AdjHom (A' i) (B' j)) :=
      TauCeti.finite_arrowWalk_of_isAcyclic hQ_acyc (A' i) (B' j)
    have hfin_D : Finite (TauCeti.ArrowWalk D.AdjHom (A i) (B j)) :=
      Finite.of_equiv _ e.symm
    have hft : Fintype (TauCeti.ArrowWalk D.AdjHom (A i) (B j)) := Fintype.ofFinite _
    rw [finsum_eq_sum_of_fintype]
    refine Finset.sum_bij (fun p _ ↦ e p) (fun p _ ↦ TauCeti.mem_arrowWalkFinset hQ_acyc _)
      (fun _ _ _ _ h ↦ e.injective h)
      (fun q _ ↦ ⟨e.symm q, Finset.mem_univ _, e.apply_symm_apply q⟩)
      fun p _ ↦
        (pathWeight_arrowWalkEquivInduce D (S : Set V) (hA i) (hB j) (hwalks i j) w p).symm
  rw [hmat, Digraph.IsAcyclic.det_totalPathWeight_eq_sum_nonIntersecting hDS_acyc wS A' B']
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  congr 1
  let eσ : TauCeti.PathTuple D.AdjHom A B σ ≃ TauCeti.PathTuple DS.AdjHom A' B' σ :=
    Equiv.piCongrRight fun i ↦ arrowWalkEquivInduce D (S : Set V) (hA i) (hB (σ i)) (hwalks i (σ i))
  have hnon_iff : ∀ P : TauCeti.PathTuple D.AdjHom A B σ,
      TauCeti.IsNonIntersecting (eσ P) ↔ TauCeti.IsNonIntersecting P := by
    intro P
    simp only [TauCeti.isNonIntersecting_iff]
    constructor
    · intro h i j hij
      exact (areVertexDisjoint_arrowWalkEquivInduce_iff D (S : Set V)
        (hA i) (hB (σ i)) (hA j) (hB (σ j)) (hwalks i (σ i)) (hwalks j (σ j)) (P i) (P j)).mp
        (h hij)
    · intro h i j hij
      exact (areVertexDisjoint_arrowWalkEquivInduce_iff D (S : Set V)
        (hA i) (hB (σ i)) (hA j) (hB (σ j)) (hwalks i (σ i)) (hwalks j (σ j)) (P i) (P j)).mpr
        (h hij)
  let eSub : {P : TauCeti.PathTuple D.AdjHom A B σ // TauCeti.IsNonIntersecting P} ≃
      TauCeti.nonIntersectingFinset hQ_acyc A' B' σ :=
    { toFun := fun P ↦ ⟨eσ P.1, (TauCeti.mem_nonIntersectingFinset hQ_acyc).mpr
        ((hnon_iff P.1).mpr P.2)⟩
      invFun := fun Q ↦ ⟨eσ.symm Q.1, (hnon_iff (eσ.symm Q.1)).mp
        (by simpa [eσ] using (TauCeti.mem_nonIntersectingFinset hQ_acyc).mp Q.2)⟩
      left_inv := fun P ↦ Subtype.ext (eσ.symm_apply_apply P.1)
      right_inv := fun Q ↦ Subtype.ext (eσ.apply_symm_apply Q.1) }
  have hfin_sub : Finite {P : TauCeti.PathTuple D.AdjHom A B σ // TauCeti.IsNonIntersecting P} :=
    Finite.of_equiv _ eSub.symm
  have hft_sub : Fintype {P : TauCeti.PathTuple D.AdjHom A B σ // TauCeti.IsNonIntersecting P} :=
    Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype,
    ← Finset.sum_coe_sort (TauCeti.nonIntersectingFinset hQ_acyc A' B' σ)]
  refine Fintype.sum_equiv eSub.symm (fun Q ↦ TauCeti.pathTupleWeight wS Q.1)
    (fun P ↦ TauCeti.pathTupleWeight w P.1) fun Q ↦ ?_
  simp only [TauCeti.pathTupleWeight_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact (pathWeight_arrowWalkEquivInduce_symm D (S : Set V) (hA i) (hB (σ i))
    (hwalks i (σ i)) w (Q.1 i)).symm

/-- Order-preserving boxed Lindström–Gessel–Viennot Lemma on an arbitrary acyclic digraph `D`. -/
theorem det_totalPathWeight_induce_eq_sum_nonIntersecting_id {V : Type*} {D : Digraph V}
    (hD : D.IsAcyclic) (S : Finset V) {R : Type*} [CommRing R] (w : ∀ x y, D.AdjHom x y → R)
    {r : ℕ} (A B : Fin r → V) (hA : ∀ i, A i ∈ S) (hB : ∀ j, B j ∈ S)
    (hwalks : ∀ i j (p : TauCeti.ArrowWalk D.AdjHom (A i) (B j)), ∀ v ∈ p.vertices, v ∈ S)
    (hord : ∀ σ : Equiv.Perm (Fin r), σ ≠ 1 →
      ∀ P : TauCeti.PathTuple D.AdjHom A B σ, ¬ TauCeti.IsNonIntersecting P) :
    (Matrix.of fun i j : Fin r ↦
        ∑ᶠ p : TauCeti.ArrowWalk D.AdjHom (A i) (B j), TauCeti.pathWeight w p).det =
      ∑ᶠ P : {P : TauCeti.PathTuple D.AdjHom A B 1 // TauCeti.IsNonIntersecting P},
        TauCeti.pathTupleWeight w P.1 := by
  rw [det_totalPathWeight_induce_eq_sum_nonIntersecting hD S w A B hA hB hwalks,
    Fintype.sum_eq_single (1 : Equiv.Perm (Fin r))]
  · simp
  · intro σ hσ
    have hempty : IsEmpty
        {P : TauCeti.PathTuple D.AdjHom A B σ // TauCeti.IsNonIntersecting P} :=
      ⟨fun P ↦ hord σ hσ P.1 P.2⟩
    simp [finsum_of_isEmpty]

end LGVBridge

/-! ### Section 1: Planar lattice digraph `latticeDigraph` and enclosing boxes -/

section LatticeDigraph

/-- The planar integer lattice digraph on `ℤ × ℤ`, with directed east arcs `(i, j) → (i + 1, j)`
and north arcs `(i, j) → (i, j + 1)`. -/
def latticeDigraph : Digraph (ℤ × ℤ) where
  Adj u v := (v.1 = u.1 + 1 ∧ v.2 = u.2) ∨ (v.1 = u.1 ∧ v.2 = u.2 + 1)

theorem latticeDigraph_def :
    latticeDigraph =
      ⟨fun u v ↦ (v.1 = u.1 + 1 ∧ v.2 = u.2) ∨ (v.1 = u.1 ∧ v.2 = u.2 + 1)⟩ := rfl

@[simp, grind =]
theorem latticeDigraph_adj (u v : ℤ × ℤ) :
    latticeDigraph.Adj u v ↔
      (v.1 = u.1 + 1 ∧ v.2 = u.2) ∨ (v.1 = u.1 ∧ v.2 = u.2 + 1) := .rfl

/-- `latticeDigraph` is acyclic because `u.1 + u.2 < v.1 + v.2` strictly along every directed
edge. -/
theorem isAcyclic_latticeDigraph : latticeDigraph.IsAcyclic := by
  have hlt : ∀ {u v : ℤ × ℤ}, Relation.TransGen latticeDigraph.Adj u v → u.1 + u.2 < v.1 + v.2 := by
    intro u v huv
    induction huv with
    | single hadj =>
      rcases latticeDigraph_adj _ _ |>.mp hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    | tail _ hadj ih =>
      rcases latticeDigraph_adj _ _ |>.mp hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  intro u hu
  exact (lt_irrefl (u.1 + u.2)) (hlt hu)

/-- Endpoint coordinate monotonicity along any lattice walk. -/
theorem fst_le_and_snd_le_of_latticeWalk {u v : ℤ × ℤ}
    (p : TauCeti.ArrowWalk latticeDigraph.AdjHom u v) : u.1 ≤ v.1 ∧ u.2 ≤ v.2 := by
  induction p with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons _ e ih =>
    rcases (latticeDigraph_adj _ _).mp e.down with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- First-coordinate bounds for every vertex visited by a lattice walk. -/
theorem fst_le_of_mem_vertices_latticeWalk {u v x : ℤ × ℤ}
    (p : TauCeti.ArrowWalk latticeDigraph.AdjHom u v) (hx : x ∈ p.vertices) :
    u.1 ≤ x.1 ∧ x.1 ≤ v.1 := by
  obtain ⟨p₁, p₂, -⟩ := @Quiver.Path.exists_eq_comp_of_mem_vertices (ℤ × ℤ) ⟨latticeDigraph.AdjHom⟩
    u v p x hx
  exact ⟨(fst_le_and_snd_le_of_latticeWalk p₁).1, (fst_le_and_snd_le_of_latticeWalk p₂).1⟩

/-- Second-coordinate bounds for every vertex visited by a lattice walk. -/
theorem snd_le_of_mem_vertices_latticeWalk {u v x : ℤ × ℤ}
    (p : TauCeti.ArrowWalk latticeDigraph.AdjHom u v) (hx : x ∈ p.vertices) :
    u.2 ≤ x.2 ∧ x.2 ≤ v.2 := by
  obtain ⟨p₁, p₂, -⟩ := @Quiver.Path.exists_eq_comp_of_mem_vertices (ℤ × ℤ) ⟨latticeDigraph.AdjHom⟩
    u v p x hx
  exact ⟨(fst_le_and_snd_le_of_latticeWalk p₁).2, (fst_le_and_snd_le_of_latticeWalk p₂).2⟩

/-- Rectangular integer grid box `[a.1, b.1] × [a.2, b.2]` in `ℤ × ℤ`. -/
def latticeBox (a b : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  Finset.Icc a.1 b.1 ×ˢ Finset.Icc a.2 b.2

theorem latticeBox_def (a b : ℤ × ℤ) :
    latticeBox a b = Finset.Icc a.1 b.1 ×ˢ Finset.Icc a.2 b.2 := rfl

@[simp, grind =]
theorem mem_latticeBox {a b x : ℤ × ℤ} :
    x ∈ latticeBox a b ↔ a.1 ≤ x.1 ∧ x.1 ≤ b.1 ∧ a.2 ≤ x.2 ∧ x.2 ≤ b.2 := by
  simp [latticeBox_def, Finset.mem_product, and_assoc]

/-- Every vertex visited by a lattice walk between two vertices of `latticeBox a b` remains inside
`latticeBox a b`. -/
theorem mem_box_of_mem_vertices_latticeWalk {a b u v x : ℤ × ℤ}
    (hu : u ∈ latticeBox a b) (hv : v ∈ latticeBox a b)
    (p : TauCeti.ArrowWalk latticeDigraph.AdjHom u v) (hx : x ∈ p.vertices) :
    x ∈ latticeBox a b := by
  rw [mem_latticeBox] at hu hv ⊢
  have h1 := fst_le_of_mem_vertices_latticeWalk p hx
  have h2 := snd_le_of_mem_vertices_latticeWalk p hx
  omega

/-- Induced finite digraph of `latticeDigraph` on `latticeBox a b`. -/
def latticeBoxDigraph (a b : ℤ × ℤ) : Digraph ↥(latticeBox a b : Set (ℤ × ℤ)) :=
  latticeDigraph.induce (latticeBox a b : Set (ℤ × ℤ))

theorem latticeBoxDigraph_def (a b : ℤ × ℤ) :
    latticeBoxDigraph a b = latticeDigraph.induce (latticeBox a b : Set (ℤ × ℤ)) := rfl

@[simp, grind =]
theorem latticeBoxDigraph_adj (a b : ℤ × ℤ) (u v : ↥(latticeBox a b : Set (ℤ × ℤ))) :
    (latticeBoxDigraph a b).Adj u v ↔ latticeDigraph.Adj u.1 v.1 :=
  Digraph.induce_adj

/-- Every boxed subdigraph `latticeBoxDigraph a b` is acyclic. -/
theorem isAcyclic_latticeBoxDigraph (a b : ℤ × ℤ) : (latticeBoxDigraph a b).IsAcyclic :=
  isAcyclic_latticeDigraph.induce (latticeBox a b : Set (ℤ × ℤ))

/-- Equivalence between lattice walks from `u` to `v` in `latticeDigraph` and walks in any
enclosing box `latticeBoxDigraph a b`. -/
def latticeWalkEquivBox (a b : ℤ × ℤ) {u v : ℤ × ℤ}
    (hu : u ∈ latticeBox a b) (hv : v ∈ latticeBox a b) :
    TauCeti.ArrowWalk latticeDigraph.AdjHom u v ≃
      TauCeti.ArrowWalk (latticeBoxDigraph a b).AdjHom ⟨u, hu⟩ ⟨v, hv⟩ :=
  arrowWalkEquivInduce latticeDigraph (latticeBox a b : Set (ℤ × ℤ)) hu hv
    fun p _ hx ↦ mem_box_of_mem_vertices_latticeWalk hu hv p hx

/-- Projecting the vertices of `latticeWalkEquivBox` back to `ℤ × ℤ` recovers `p.vertices`. -/
theorem vertices_latticeWalkEquivBox (a b : ℤ × ℤ) {u v : ℤ × ℤ}
    (hu : u ∈ latticeBox a b) (hv : v ∈ latticeBox a b)
    (p : TauCeti.ArrowWalk latticeDigraph.AdjHom u v) :
    (latticeWalkEquivBox a b hu hv p).vertices.map Subtype.val = p.vertices :=
  vertices_arrowWalkEquivInduce latticeDigraph (latticeBox a b : Set (ℤ × ℤ)) hu hv
    (fun p _ hx ↦ mem_box_of_mem_vertices_latticeWalk hu hv p hx) p

@[simp]
theorem vertices_latticeWalkEquivBox_symm (a b : ℤ × ℤ) {u v : ℤ × ℤ}
    (hu : u ∈ latticeBox a b) (hv : v ∈ latticeBox a b)
    (q : TauCeti.ArrowWalk (latticeBoxDigraph a b).AdjHom ⟨u, hu⟩ ⟨v, hv⟩) :
    ((latticeWalkEquivBox a b hu hv).symm q).vertices = q.vertices.map Subtype.val :=
  vertices_arrowWalkEquivInduce_symm latticeDigraph (latticeBox a b : Set (ℤ × ℤ)) hu hv
    (fun p _ hx ↦ mem_box_of_mem_vertices_latticeWalk hu hv p hx) q

theorem areVertexDisjoint_latticeWalkEquivBox_iff (a b : ℤ × ℤ) {u₁ v₁ u₂ v₂ : ℤ × ℤ}
    (hu₁ : u₁ ∈ latticeBox a b) (hv₁ : v₁ ∈ latticeBox a b)
    (hu₂ : u₂ ∈ latticeBox a b) (hv₂ : v₂ ∈ latticeBox a b)
    (p₁ : TauCeti.ArrowWalk latticeDigraph.AdjHom u₁ v₁)
    (p₂ : TauCeti.ArrowWalk latticeDigraph.AdjHom u₂ v₂) :
    TauCeti.AreVertexDisjoint
        (latticeWalkEquivBox a b hu₁ hv₁ p₁)
        (latticeWalkEquivBox a b hu₂ hv₂ p₂) ↔
      TauCeti.AreVertexDisjoint p₁ p₂ :=
  areVertexDisjoint_arrowWalkEquivInduce_iff latticeDigraph (latticeBox a b : Set (ℤ × ℤ))
    hu₁ hv₁ hu₂ hv₂ _ _ p₁ p₂

/-- Path weight equality along `latticeWalkEquivBox`. -/
theorem pathWeight_latticeWalkEquivBox (a b : ℤ × ℤ) {u v : ℤ × ℤ}
    (hu : u ∈ latticeBox a b) (hv : v ∈ latticeBox a b)
    {R : Type*} [Monoid R] (w : ℤ × ℤ → ℤ × ℤ → R)
    (p : TauCeti.ArrowWalk latticeDigraph.AdjHom u v) :
    TauCeti.pathWeight (fun x y _ ↦ w x.1 y.1) (latticeWalkEquivBox a b hu hv p) =
      TauCeti.pathWeight (fun x y _ ↦ w x y) p :=
  pathWeight_arrowWalkEquivInduce latticeDigraph (latticeBox a b : Set (ℤ × ℤ)) hu hv
    (fun p _ hx ↦ mem_box_of_mem_vertices_latticeWalk hu hv p hx) (fun x y _ ↦ w x y) p

@[simp]
theorem pathWeight_latticeWalkEquivBox_symm (a b : ℤ × ℤ) {u v : ℤ × ℤ}
    (hu : u ∈ latticeBox a b) (hv : v ∈ latticeBox a b)
    {R : Type*} [Monoid R] (w : ℤ × ℤ → ℤ × ℤ → R)
    (q : TauCeti.ArrowWalk (latticeBoxDigraph a b).AdjHom ⟨u, hu⟩ ⟨v, hv⟩) :
    TauCeti.pathWeight (fun x y _ ↦ w x y) ((latticeWalkEquivBox a b hu hv).symm q) =
      TauCeti.pathWeight (fun x y _ ↦ w x.1 y.1) q :=
  pathWeight_arrowWalkEquivInduce_symm latticeDigraph (latticeBox a b : Set (ℤ × ℤ)) hu hv
    (fun p _ hx ↦ mem_box_of_mem_vertices_latticeWalk hu hv p hx) (fun x y _ ↦ w x y) q

end LatticeDigraph

/-! ### Total lattice path weight, recurrences, cut formulas, and LGV specialization -/

section LatticePathWeight

/-- Multiplicative weight of a lattice walk `p` for an edge-weight function `w : ℤ × ℤ → ℤ × ℤ → R`.
-/
def latticeWalkWeight {R : Type*} [Monoid R] (w : ℤ × ℤ → ℤ × ℤ → R) {u v : ℤ × ℤ}
    (p : TauCeti.ArrowWalk latticeDigraph.AdjHom u v) : R :=
  TauCeti.pathWeight (fun x y _ ↦ w x y) p

theorem latticeWalkWeight_def {R : Type*} [Monoid R] (w : ℤ × ℤ → ℤ × ℤ → R) {u v : ℤ × ℤ}
    (p : TauCeti.ArrowWalk latticeDigraph.AdjHom u v) :
    latticeWalkWeight w p = TauCeti.pathWeight (fun x y _ ↦ w x y) p := rfl

@[simp, grind =]
theorem latticeWalkWeight_nil {R : Type*} [Monoid R] (w : ℤ × ℤ → ℤ × ℤ → R) (u : ℤ × ℤ) :
    latticeWalkWeight w (TauCeti.ArrowWalk.nil u :
      TauCeti.ArrowWalk latticeDigraph.AdjHom u u) = 1 :=
  TauCeti.pathWeight_nil (fun x y _ ↦ w x y) u

@[simp, grind =]
theorem latticeWalkWeight_cons {R : Type*} [Monoid R] (w : ℤ × ℤ → ℤ × ℤ → R)
    {u v x : ℤ × ℤ} (p : TauCeti.ArrowWalk latticeDigraph.AdjHom u v)
    (e : latticeDigraph.AdjHom v x) :
    latticeWalkWeight w (p.cons e) = latticeWalkWeight w p * w v x :=
  TauCeti.pathWeight_cons (fun a b _ ↦ w a b) p e

@[simp, grind =]
theorem latticeWalkWeight_comp {R : Type*} [Monoid R] (w : ℤ × ℤ → ℤ × ℤ → R)
    {u v x : ℤ × ℤ} (p : TauCeti.ArrowWalk latticeDigraph.AdjHom u v)
    (q : TauCeti.ArrowWalk latticeDigraph.AdjHom v x) :
    latticeWalkWeight w (p.comp q) = latticeWalkWeight w p * latticeWalkWeight w q :=
  TauCeti.pathWeight_comp (fun a b _ ↦ w a b) p q

@[simp]
theorem latticeWalkWeight_castTarget {R : Type*} [Monoid R] (w : ℤ × ℤ → ℤ × ℤ → R)
    {u v₁ v₂ : ℤ × ℤ} (h : v₁ = v₂) (p : TauCeti.ArrowWalk latticeDigraph.AdjHom u v₁) :
    latticeWalkWeight w (TauCeti.ArrowWalk.castTarget h p) = latticeWalkWeight w p :=
  TauCeti.pathWeight_castTarget (fun a b _ ↦ w a b) h p

/-- Total weight of all directed lattice walks from `u` to `v` for edge weights `w`, computed via
`TauCeti.totalPathWeight` in the minimal enclosing box `latticeBoxDigraph u v` when
`u.1 ≤ v.1 ∧ u.2 ≤ v.2`, and `0` otherwise. -/
noncomputable def latticePathWeightSum {R : Type*} [CommSemiring R] (w : ℤ × ℤ → ℤ × ℤ → R)
    (u v : ℤ × ℤ) : R := by
  classical
  exact if h : u.1 ≤ v.1 ∧ u.2 ≤ v.2 then
    TauCeti.totalPathWeight
      (Digraph.isAcyclic_iff_quiverIsAcyclic.mp (isAcyclic_latticeBoxDigraph u v))
      (fun x y _ ↦ w x.1 y.1)
      ⟨u, mem_latticeBox.mpr ⟨le_rfl, h.1, le_rfl, h.2⟩⟩
      ⟨v, mem_latticeBox.mpr ⟨h.1, le_rfl, h.2, le_rfl⟩⟩
  else 0

theorem latticePathWeightSum_def {R : Type*} [CommSemiring R] (w : ℤ × ℤ → ℤ × ℤ → R)
    (u v : ℤ × ℤ) :
    latticePathWeightSum w u v =
      (by classical
       exact if h : u.1 ≤ v.1 ∧ u.2 ≤ v.2 then
         TauCeti.totalPathWeight
           (Digraph.isAcyclic_iff_quiverIsAcyclic.mp (isAcyclic_latticeBoxDigraph u v))
           (fun x y _ ↦ w x.1 y.1)
           ⟨u, mem_latticeBox.mpr ⟨le_rfl, h.1, le_rfl, h.2⟩⟩
           ⟨v, mem_latticeBox.mpr ⟨h.1, le_rfl, h.2, le_rfl⟩⟩
       else 0) := rfl

/-- For any two lattice vertices `u, v : ℤ × ℤ`, there are only finitely many directed lattice
walks from `u` to `v`. -/
theorem finite_latticeWalk (u v : ℤ × ℤ) :
    Finite (TauCeti.ArrowWalk latticeDigraph.AdjHom u v) := by
  by_cases h : u.1 ≤ v.1 ∧ u.2 ≤ v.2
  · have hu : u ∈ latticeBox u v := mem_latticeBox.mpr ⟨le_rfl, h.1, le_rfl, h.2⟩
    have hv : v ∈ latticeBox u v := mem_latticeBox.mpr ⟨h.1, le_rfl, h.2, le_rfl⟩
    exact finite_arrowWalk_of_induce isAcyclic_latticeDigraph (latticeBox u v) hu hv
      fun p _ hx ↦ mem_box_of_mem_vertices_latticeWalk hu hv p hx
  · have hempty : IsEmpty (TauCeti.ArrowWalk latticeDigraph.AdjHom u v) :=
      ⟨fun p ↦ h (fst_le_and_snd_le_of_latticeWalk p)⟩
    exact @Finite.of_fintype _ (@Fintype.ofIsEmpty _ hempty)

private lemma totalPathWeight_box_eq_finsum {R : Type*} [CommSemiring R]
    (w : ℤ × ℤ → ℤ × ℤ → R) {a b u v : ℤ × ℤ} (hu : u ∈ latticeBox a b)
    (hv : v ∈ latticeBox a b) :
    TauCeti.totalPathWeight
        (Digraph.isAcyclic_iff_quiverIsAcyclic.mp (isAcyclic_latticeBoxDigraph a b))
        (fun x y _ ↦ w x.1 y.1) ⟨u, hu⟩ ⟨v, hv⟩ =
      ∑ᶠ p : TauCeti.ArrowWalk latticeDigraph.AdjHom u v, latticeWalkWeight w p := by
  classical
  have hQ : @TauCeti.Quiver.IsAcyclic ↥(latticeBox a b : Set (ℤ × ℤ))
      ⟨(latticeBoxDigraph a b).AdjHom⟩ :=
    Digraph.isAcyclic_iff_quiverIsAcyclic.mp (isAcyclic_latticeBoxDigraph a b)
  have hfin_box : Finite (TauCeti.ArrowWalk (latticeBoxDigraph a b).AdjHom ⟨u, hu⟩ ⟨v, hv⟩) :=
    TauCeti.finite_arrowWalk_of_isAcyclic hQ ⟨u, hu⟩ ⟨v, hv⟩
  have hfin_lat : Finite (TauCeti.ArrowWalk latticeDigraph.AdjHom u v) := finite_latticeWalk u v
  have hft_lat : Fintype (TauCeti.ArrowWalk latticeDigraph.AdjHom u v) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, TauCeti.totalPathWeight_def,
    ← Finset.sum_coe_sort (TauCeti.arrowWalkFinset hQ ⟨u, hu⟩ ⟨v, hv⟩)]
  let e : TauCeti.ArrowWalk latticeDigraph.AdjHom u v ≃
      ↥(TauCeti.arrowWalkFinset hQ ⟨u, hu⟩ ⟨v, hv⟩) :=
    { toFun := fun p ↦ ⟨latticeWalkEquivBox a b hu hv p, TauCeti.mem_arrowWalkFinset hQ _⟩
      invFun := fun q ↦ (latticeWalkEquivBox a b hu hv).symm q.1
      left_inv := fun p ↦ (latticeWalkEquivBox a b hu hv).symm_apply_apply p
      right_inv := fun q ↦ Subtype.ext ((latticeWalkEquivBox a b hu hv).apply_symm_apply q.1) }
  symm
  refine Fintype.sum_equiv e (fun p ↦ latticeWalkWeight w p)
    (fun q ↦ TauCeti.pathWeight (fun x y _ ↦ w x.1 y.1) q.1) fun p ↦ ?_
  exact (pathWeight_latticeWalkEquivBox a b hu hv w p).symm

/-- `latticePathWeightSum w u v` equals the finite sum of `latticeWalkWeight w p` over all
directed lattice walks `p` from `u` to `v`. -/
theorem latticePathWeightSum_eq_finsum {R : Type*} [CommSemiring R] (w : ℤ × ℤ → ℤ × ℤ → R)
    (u v : ℤ × ℤ) :
    latticePathWeightSum w u v =
      ∑ᶠ p : TauCeti.ArrowWalk latticeDigraph.AdjHom u v, latticeWalkWeight w p := by
  classical
  rw [latticePathWeightSum_def]
  split_ifs with h
  · exact totalPathWeight_box_eq_finsum w
      (mem_latticeBox.mpr ⟨le_rfl, h.1, le_rfl, h.2⟩)
      (mem_latticeBox.mpr ⟨h.1, le_rfl, h.2, le_rfl⟩)
  · have hempty : IsEmpty (TauCeti.ArrowWalk latticeDigraph.AdjHom u v) :=
      ⟨fun p ↦ h (fst_le_and_snd_le_of_latticeWalk p)⟩
    simp [finsum_of_isEmpty]

/-- Agreement of `latticePathWeightSum w u v` with `TauCeti.totalPathWeight` in any enclosing
rectangular box `latticeBox a b` containing `u` and `v`. -/
theorem latticePathWeightSum_eq_totalPathWeight_box {R : Type*} [CommSemiring R]
    (w : ℤ × ℤ → ℤ × ℤ → R) {a b u v : ℤ × ℤ} (hu : u ∈ latticeBox a b)
    (hv : v ∈ latticeBox a b) :
    latticePathWeightSum w u v =
      TauCeti.totalPathWeight
        (Digraph.isAcyclic_iff_quiverIsAcyclic.mp (isAcyclic_latticeBoxDigraph a b))
        (fun x y _ ↦ w x.1 y.1) ⟨u, hu⟩ ⟨v, hv⟩ := by
  rw [latticePathWeightSum_eq_finsum, totalPathWeight_box_eq_finsum w hu hv]

@[simp, grind =]
theorem latticePathWeightSum_self {R : Type*} [CommSemiring R] (w : ℤ × ℤ → ℤ × ℤ → R)
    (u : ℤ × ℤ) : latticePathWeightSum w u u = 1 := by
  have hu : u ∈ latticeBox u u := mem_latticeBox.mpr ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  rw [latticePathWeightSum_eq_totalPathWeight_box w hu hu, TauCeti.totalPathWeight_self]

/-- `latticePathWeightSum w u v` vanishes whenever `v.1 < u.1`. -/
theorem latticePathWeightSum_eq_zero_of_fst_lt {R : Type*} [CommSemiring R]
    (w : ℤ × ℤ → ℤ × ℤ → R) {u v : ℤ × ℤ} (h : v.1 < u.1) :
    latticePathWeightSum w u v = 0 := by
  rw [latticePathWeightSum_def, dite_eq_right (by omega)]

/-- `latticePathWeightSum w u v` vanishes whenever `v.2 < u.2`. -/
theorem latticePathWeightSum_eq_zero_of_snd_lt {R : Type*} [CommSemiring R]
    (w : ℤ × ℤ → ℤ × ℤ → R) {u v : ℤ × ℤ} (h : v.2 < u.2) :
    latticePathWeightSum w u v = 0 := by
  rw [latticePathWeightSum_def, dite_eq_right (by omega)]

/-- Congruence for `latticePathWeightSum` along directed lattice edges. -/
theorem latticePathWeightSum_congr {R : Type*} [CommSemiring R] {w₁ w₂ : ℤ × ℤ → ℤ × ℤ → R}
    (hw : ∀ x y, latticeDigraph.Adj x y → w₁ x y = w₂ x y) (u v : ℤ × ℤ) :
    latticePathWeightSum w₁ u v = latticePathWeightSum w₂ u v := by
  have hwalk : ∀ {a b : ℤ × ℤ} (p : TauCeti.ArrowWalk latticeDigraph.AdjHom a b),
      latticeWalkWeight w₁ p = latticeWalkWeight w₂ p := by
    intro a b p
    induction p with
    | nil => simp
    | cons _ e ih => simp [ih, hw _ _ e.down]
  simp_rw [latticePathWeightSum_eq_finsum, hwalk]

private def latticeWalkFromTargetSum {u v : ℤ × ℤ} :
    TauCeti.ArrowWalk latticeDigraph.AdjHom u (v.1 - 1, v.2) ⊕
      TauCeti.ArrowWalk latticeDigraph.AdjHom u (v.1, v.2 - 1) →
    TauCeti.ArrowWalk latticeDigraph.AdjHom u v
  | .inl q =>
    q.cons ⟨Or.inl ⟨by ring, rfl⟩⟩
  | .inr q =>
    q.cons ⟨Or.inr ⟨rfl, by ring⟩⟩

private lemma latticeWalkFromTargetSum_bijective {u v : ℤ × ℤ} (hne : u ≠ v) :
    Function.Bijective (latticeWalkFromTargetSum (u := u) (v := v)) := by
  constructor
  · rintro (q₁ | q₂) (q₁' | q₂') h
    · have hv : (latticeWalkFromTargetSum (u := u) (v := v) (.inl q₁)).vertices =
          (latticeWalkFromTargetSum (u := u) (v := v) (.inl q₁')).vertices :=
        congrArg TauCeti.ArrowWalk.vertices h
      simp only [latticeWalkFromTargetSum, TauCeti.ArrowWalk.vertices_cons,
        List.concat_eq_append, List.append_cancel_right_eq] at hv
      exact congrArg Sum.inl (TauCeti.ArrowWalk.vertices_injective hv)
    · have hcons := congrArg (@Quiver.Path.toList _ ⟨latticeDigraph.AdjHom⟩ _ _) h
      simp only [latticeWalkFromTargetSum, Quiver.Path.toList, List.cons.injEq, Prod.mk.injEq]
        at hcons
      omega
    · have hcons := congrArg (@Quiver.Path.toList _ ⟨latticeDigraph.AdjHom⟩ _ _) h
      simp only [latticeWalkFromTargetSum, Quiver.Path.toList, List.cons.injEq, Prod.mk.injEq]
        at hcons
      omega
    · have hv : (latticeWalkFromTargetSum (u := u) (v := v) (.inr q₂)).vertices =
          (latticeWalkFromTargetSum (u := u) (v := v) (.inr q₂')).vertices :=
        congrArg TauCeti.ArrowWalk.vertices h
      simp only [latticeWalkFromTargetSum, TauCeti.ArrowWalk.vertices_cons,
        List.concat_eq_append, List.append_cancel_right_eq] at hv
      exact congrArg Sum.inr (TauCeti.ArrowWalk.vertices_injective hv)
  · intro p
    cases p with
    | nil => exact (hne rfl).elim
    | @cons mid _ q e =>
      rcases (latticeDigraph_adj _ _).mp e.down with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hm : mid = (v.1 - 1, v.2) := Prod.ext (by omega) h2.symm
        refine ⟨.inl (TauCeti.ArrowWalk.castTarget hm q), ?_⟩
        apply TauCeti.ArrowWalk.vertices_injective
        simp [latticeWalkFromTargetSum]
      · have hm : mid = (v.1, v.2 - 1) := Prod.ext h1.symm (by omega)
        refine ⟨.inr (TauCeti.ArrowWalk.castTarget hm q), ?_⟩
        apply TauCeti.ArrowWalk.vertices_injective
        simp [latticeWalkFromTargetSum]

/-- Backward recurrence on the target endpoint of `latticePathWeightSum`: for `u ≠ (m, n)`,
`latticePathWeightSum w u (m, n)` splits along incoming east and north arcs into `(m, n)`. -/
theorem latticePathWeightSum_rec_target {R : Type*} [CommSemiring R] (w : ℤ × ℤ → ℤ × ℤ → R)
    {u : ℤ × ℤ} {m n : ℤ} (hne : u ≠ (m, n)) :
    latticePathWeightSum w u (m, n) =
      latticePathWeightSum w u (m - 1, n) * w (m - 1, n) (m, n) +
        latticePathWeightSum w u (m, n - 1) * w (m, n - 1) (m, n) := by
  classical
  let e : (TauCeti.ArrowWalk latticeDigraph.AdjHom u (m - 1, n) ⊕
      TauCeti.ArrowWalk latticeDigraph.AdjHom u (m, n - 1)) ≃
      TauCeti.ArrowWalk latticeDigraph.AdjHom u (m, n) :=
    Equiv.ofBijective _ (latticeWalkFromTargetSum_bijective hne)
  have hfin₁ : Finite (TauCeti.ArrowWalk latticeDigraph.AdjHom u (m - 1, n)) :=
    finite_latticeWalk u (m - 1, n)
  have hfin₂ : Finite (TauCeti.ArrowWalk latticeDigraph.AdjHom u (m, n - 1)) :=
    finite_latticeWalk u (m, n - 1)
  have hfin_tgt : Finite (TauCeti.ArrowWalk latticeDigraph.AdjHom u (m, n)) :=
    finite_latticeWalk u (m, n)
  have hft₁ : Fintype (TauCeti.ArrowWalk latticeDigraph.AdjHom u (m - 1, n)) := Fintype.ofFinite _
  have hft₂ : Fintype (TauCeti.ArrowWalk latticeDigraph.AdjHom u (m, n - 1)) := Fintype.ofFinite _
  have hft_tgt : Fintype (TauCeti.ArrowWalk latticeDigraph.AdjHom u (m, n)) := Fintype.ofFinite _
  simp only [latticePathWeightSum_eq_finsum, finsum_eq_sum_of_fintype]
  rw [← Equiv.sum_comp e (fun p ↦ latticeWalkWeight w p), Fintype.sum_sum_type]
  congr 1
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    change latticeWalkWeight w (q.cons _) = _
    rw [latticeWalkWeight_cons]
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    change latticeWalkWeight w (q.cons _) = _
    rw [latticeWalkWeight_cons]

/-- Boundary target recurrence along a vertical boundary `u.1 = m` (`u.2 < n`). -/
theorem latticePathWeightSum_rec_target_of_fst_eq {R : Type*} [CommSemiring R]
    (w : ℤ × ℤ → ℤ × ℤ → R) {m j n : ℤ} (hjn : j < n) :
    latticePathWeightSum w (m, j) (m, n) =
      latticePathWeightSum w (m, j) (m, n - 1) * w (m, n - 1) (m, n) := by
  have hne : (m, j) ≠ (m, n) := fun h ↦ hjn.ne (congrArg Prod.snd h)
  rw [latticePathWeightSum_rec_target w hne,
    latticePathWeightSum_eq_zero_of_fst_lt w (by dsimp; omega), zero_mul, zero_add]

/-- Boundary target recurrence along a horizontal boundary `u.2 = n` (`u.1 < m`). -/
theorem latticePathWeightSum_rec_target_of_snd_eq {R : Type*} [CommSemiring R]
    (w : ℤ × ℤ → ℤ × ℤ → R) {i m n : ℤ} (him : i < m) :
    latticePathWeightSum w (i, n) (m, n) =
      latticePathWeightSum w (i, n) (m - 1, n) * w (m - 1, n) (m, n) := by
  have hne : (i, n) ≠ (m, n) := fun h ↦ him.ne (congrArg Prod.fst h)
  rw [latticePathWeightSum_rec_target w hne,
    latticePathWeightSum_eq_zero_of_snd_lt w (show (m, n - 1).2 < (i, n).2 by dsimp; omega),
    zero_mul, add_zero]

private def latticeWalkFromSourceSum {u v : ℤ × ℤ} :
    TauCeti.ArrowWalk latticeDigraph.AdjHom (u.1 + 1, u.2) v ⊕
      TauCeti.ArrowWalk latticeDigraph.AdjHom (u.1, u.2 + 1) v →
    TauCeti.ArrowWalk latticeDigraph.AdjHom u v
  | .inl q =>
    ((TauCeti.ArrowWalk.nil u).cons ⟨Or.inl ⟨rfl, rfl⟩⟩).comp q
  | .inr q =>
    ((TauCeti.ArrowWalk.nil u).cons ⟨Or.inr ⟨rfl, rfl⟩⟩).comp q

private lemma latticeWalkFromSourceSum_bijective {u v : ℤ × ℤ} (hne : u ≠ v) :
    Function.Bijective (latticeWalkFromSourceSum (u := u) (v := v)) := by
  constructor
  · rintro (q₁ | q₂) (q₁' | q₂') h
    · have hv := congrArg TauCeti.ArrowWalk.vertices h
      simp only [latticeWalkFromSourceSum, TauCeti.ArrowWalk.vertices_nil_cons_comp,
        List.cons.injEq, true_and] at hv
      exact congrArg Sum.inl (TauCeti.ArrowWalk.vertices_injective hv)
    · have hv := congrArg TauCeti.ArrowWalk.vertices h
      simp only [latticeWalkFromSourceSum, TauCeti.ArrowWalk.vertices_nil_cons_comp,
        List.cons.injEq, true_and] at hv
      have hhd := congrArg List.head? hv
      rw [@Quiver.Path.vertices_head? _ ⟨latticeDigraph.AdjHom⟩,
        @Quiver.Path.vertices_head? _ ⟨latticeDigraph.AdjHom⟩] at hhd
      simp only [Option.some.injEq, Prod.mk.injEq] at hhd
      omega
    · have hv := congrArg TauCeti.ArrowWalk.vertices h
      simp only [latticeWalkFromSourceSum, TauCeti.ArrowWalk.vertices_nil_cons_comp,
        List.cons.injEq, true_and] at hv
      have hhd := congrArg List.head? hv
      rw [@Quiver.Path.vertices_head? _ ⟨latticeDigraph.AdjHom⟩,
        @Quiver.Path.vertices_head? _ ⟨latticeDigraph.AdjHom⟩] at hhd
      simp only [Option.some.injEq, Prod.mk.injEq] at hhd
      omega
    · have hv := congrArg TauCeti.ArrowWalk.vertices h
      simp only [latticeWalkFromSourceSum, TauCeti.ArrowWalk.vertices_nil_cons_comp,
        List.cons.injEq, true_and] at hv
      exact congrArg Sum.inr (TauCeti.ArrowWalk.vertices_injective hv)
  · intro p
    have hlen : p.length ≠ 0 := fun h0 ↦
      hne (@Quiver.Path.eq_of_length_zero _ ⟨latticeDigraph.AdjHom⟩ u v p h0)
    obtain ⟨mid, e, q, hp, -⟩ :=
      (@Quiver.Path.length_ne_zero_iff_eq_comp _ ⟨latticeDigraph.AdjHom⟩ u v p).mp hlen
    rcases (latticeDigraph_adj _ _).mp e.down with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hmid : mid = (u.1 + 1, u.2) := Prod.ext h1 h2
      subst hmid
      refine ⟨.inl q, ?_⟩
      apply TauCeti.ArrowWalk.vertices_injective
      rw [hp, latticeWalkFromSourceSum, TauCeti.ArrowWalk.vertices_nil_cons_comp]
      change _ = TauCeti.ArrowWalk.vertices (((TauCeti.ArrowWalk.nil u).cons e).comp q)
      rw [TauCeti.ArrowWalk.vertices_nil_cons_comp]
    · have hmid : mid = (u.1, u.2 + 1) := Prod.ext h1 h2
      subst hmid
      refine ⟨.inr q, ?_⟩
      apply TauCeti.ArrowWalk.vertices_injective
      rw [hp, latticeWalkFromSourceSum, TauCeti.ArrowWalk.vertices_nil_cons_comp]
      change _ = TauCeti.ArrowWalk.vertices (((TauCeti.ArrowWalk.nil u).cons e).comp q)
      rw [TauCeti.ArrowWalk.vertices_nil_cons_comp]

/-- Forward recurrence on the source endpoint of `latticePathWeightSum`: for `(i, j) ≠ v`,
`latticePathWeightSum w (i, j) v` splits along outgoing east and north arcs from `(i, j)`. -/
theorem latticePathWeightSum_rec_source {R : Type*} [CommSemiring R] (w : ℤ × ℤ → ℤ × ℤ → R)
    {i j : ℤ} {v : ℤ × ℤ} (hne : (i, j) ≠ v) :
    latticePathWeightSum w (i, j) v =
      w (i, j) (i + 1, j) * latticePathWeightSum w (i + 1, j) v +
        w (i, j) (i, j + 1) * latticePathWeightSum w (i, j + 1) v := by
  classical
  let e : (TauCeti.ArrowWalk latticeDigraph.AdjHom (i + 1, j) v ⊕
      TauCeti.ArrowWalk latticeDigraph.AdjHom (i, j + 1) v) ≃
      TauCeti.ArrowWalk latticeDigraph.AdjHom (i, j) v :=
    Equiv.ofBijective _ (latticeWalkFromSourceSum_bijective hne)
  have hfin₁ : Finite (TauCeti.ArrowWalk latticeDigraph.AdjHom (i + 1, j) v) :=
    finite_latticeWalk (i + 1, j) v
  have hfin₂ : Finite (TauCeti.ArrowWalk latticeDigraph.AdjHom (i, j + 1) v) :=
    finite_latticeWalk (i, j + 1) v
  have hfin_src : Finite (TauCeti.ArrowWalk latticeDigraph.AdjHom (i, j) v) :=
    finite_latticeWalk (i, j) v
  have hft₁ : Fintype (TauCeti.ArrowWalk latticeDigraph.AdjHom (i + 1, j) v) := Fintype.ofFinite _
  have hft₂ : Fintype (TauCeti.ArrowWalk latticeDigraph.AdjHom (i, j + 1) v) := Fintype.ofFinite _
  have hft_src : Fintype (TauCeti.ArrowWalk latticeDigraph.AdjHom (i, j) v) := Fintype.ofFinite _
  simp only [latticePathWeightSum_eq_finsum, finsum_eq_sum_of_fintype]
  rw [← Equiv.sum_comp e (fun p ↦ latticeWalkWeight w p), Fintype.sum_sum_type]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    change latticeWalkWeight w (((TauCeti.ArrowWalk.nil (i, j)).cons _).comp q) = _
    rw [latticeWalkWeight_comp, latticeWalkWeight_cons, latticeWalkWeight_nil, one_mul]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    change latticeWalkWeight w (((TauCeti.ArrowWalk.nil (i, j)).cons _).comp q) = _
    rw [latticeWalkWeight_comp, latticeWalkWeight_cons, latticeWalkWeight_nil, one_mul]

private lemma length_latticeWalk {a b : ℤ × ℤ} (p : TauCeti.ArrowWalk latticeDigraph.AdjHom a b) :
    (p.length : ℤ) = (b.1 + b.2) - (a.1 + a.2) := by
  induction p with
  | nil => simp
  | cons p' e ih =>
    change ((TauCeti.ArrowWalk.length p' + 1 : ℕ) : ℤ) = _
    rw [Nat.cast_add, Nat.cast_one]
    rcases (latticeDigraph_adj _ _).mp e.down with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

private lemma latticeWalkAntidiagCut_bijective (u v : ℤ × ℤ) (d : ℤ)
    (hdu : u.1 + u.2 ≤ d) (hdv : d ≤ v.1 + v.2) :
    Function.Bijective
      (fun (s : Σ c : Finset.Icc u.1 v.1,
          TauCeti.ArrowWalk latticeDigraph.AdjHom u (c.1, d - c.1) ×
          TauCeti.ArrowWalk latticeDigraph.AdjHom (c.1, d - c.1) v) ↦
        s.2.1.comp s.2.2) := by
  let _ : _root_.Quiver (ℤ × ℤ) := ⟨latticeDigraph.AdjHom⟩
  constructor
  · rintro ⟨⟨c₁, hc₁⟩, p₁, p₂⟩ ⟨⟨c₂, hc₂⟩, q₁, q₂⟩ h
    have hlen : p₁.length = q₁.length := by
      have hp := length_latticeWalk p₁
      have hq := length_latticeWalk q₁
      omega
    have hlt₁ : p₁.length < (p₁.comp p₂).vertices.length := by simp
    have hlt₂ : q₁.length < (q₁.comp q₂).vertices.length := by simp
    have hv₁ := @Quiver.Path.vertices_comp_get_length_eq _ ⟨latticeDigraph.AdjHom⟩ _ _ _
      p₁ p₂ hlt₁
    have hv₂ := @Quiver.Path.vertices_comp_get_length_eq _ ⟨latticeDigraph.AdjHom⟩ _ _ _
      q₁ q₂ hlt₂
    have hv_eq : (p₁.comp p₂).vertices = (q₁.comp q₂).vertices :=
      congrArg TauCeti.ArrowWalk.vertices h
    have hget_eq : (p₁.comp p₂).vertices[p₁.length]'hlt₁ =
        (q₁.comp q₂).vertices[q₁.length]'hlt₂ := by
      simp [hv_eq, hlen]
    have hc_eq : (c₁, d - c₁) = (c₂, d - c₂) := hv₁.symm.trans (hget_eq.trans hv₂)
    obtain rfl : c₁ = c₂ := congrArg Prod.fst hc_eq
    obtain ⟨rfl, rfl⟩ := (@Quiver.Path.comp_inj' _ ⟨latticeDigraph.AdjHom⟩ _ _ _ p₁ q₁ p₂ q₂
      hlen).mp h
    rfl
  · intro p
    let k : ℕ := (d - (u.1 + u.2)).toNat
    have hk_int : (k : ℤ) = d - (u.1 + u.2) := Int.toNat_of_nonneg (by omega)
    have hk_le : k ≤ p.length := by
      have hp := length_latticeWalk p
      simp only [TauCeti.ArrowWalk.length] at hp ⊢
      omega
    obtain ⟨x, p₁, p₂, hp_eq, hk_eq⟩ :=
      @Quiver.Path.exists_eq_comp_of_le_length _ ⟨latticeDigraph.AdjHom⟩ u v p k hk_le
    have hxd : x.1 + x.2 = d := by
      have hp₁ := length_latticeWalk p₁
      simp only [TauCeti.ArrowWalk.length] at hp₁ hk_eq
      omega
    let c₀ : ℤ := x.1
    have hx_pair : x = (c₀, d - c₀) := Prod.ext rfl (by omega)
    have hx_mem : c₀ ∈ Finset.Icc u.1 v.1 := Finset.mem_Icc.mpr
      ⟨(fst_le_and_snd_le_of_latticeWalk p₁).1, (fst_le_and_snd_le_of_latticeWalk p₂).1⟩
    revert p₁ p₂ hp_eq hk_eq
    rw [hx_pair]
    intro p₁ p₂ hp_eq _
    exact ⟨⟨⟨c₀, hx_mem⟩, p₁, p₂⟩, hp_eq.symm⟩

/-- **Antidiagonal cut formula**: for any `d : ℤ` with `u.1 + u.2 ≤ d ≤ v.1 + v.2`, every
directed lattice walk from `u` to `v` passes through a unique vertex `(x, d - x)` on the
antidiagonal `i + j = d`, yielding
`e(u, v) = ∑ x ∈ Finset.Icc u.1 v.1, e(u, (x, d - x)) * e((x, d - x), v)`. -/
theorem latticePathWeightSum_eq_sum_cut_antidiag {R : Type*} [CommSemiring R]
    (w : ℤ × ℤ → ℤ × ℤ → R) (u v : ℤ × ℤ) {d : ℤ} (hdu : u.1 + u.2 ≤ d) (hdv : d ≤ v.1 + v.2) :
    latticePathWeightSum w u v =
      ∑ x ∈ Finset.Icc u.1 v.1,
        latticePathWeightSum w u (x, d - x) * latticePathWeightSum w (x, d - x) v := by
  classical
  let α := Σ c : Finset.Icc u.1 v.1,
    TauCeti.ArrowWalk latticeDigraph.AdjHom u (c.1, d - c.1) ×
      TauCeti.ArrowWalk latticeDigraph.AdjHom (c.1, d - c.1) v
  let e : α ≃ TauCeti.ArrowWalk latticeDigraph.AdjHom u v :=
    Equiv.ofBijective _ (latticeWalkAntidiagCut_bijective u v d hdu hdv)
  let _ : ∀ c : Finset.Icc u.1 v.1,
      Fintype (TauCeti.ArrowWalk latticeDigraph.AdjHom u (c.1, d - c.1)) :=
    fun c ↦ @Fintype.ofFinite _ (finite_latticeWalk u (c.1, d - c.1))
  let _ : ∀ c : Finset.Icc u.1 v.1,
      Fintype (TauCeti.ArrowWalk latticeDigraph.AdjHom (c.1, d - c.1) v) :=
    fun c ↦ @Fintype.ofFinite _ (finite_latticeWalk (c.1, d - c.1) v)
  let _ : Fintype (TauCeti.ArrowWalk latticeDigraph.AdjHom u v) :=
    @Fintype.ofFinite _ (finite_latticeWalk u v)
  rw [latticePathWeightSum_eq_finsum, finsum_eq_sum_of_fintype,
    ← Equiv.sum_comp e (fun p ↦ latticeWalkWeight w p)]
  dsimp only [α]
  rw [Fintype.sum_sigma, ← Finset.sum_coe_sort (Finset.Icc u.1 v.1)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Fintype.sum_prod_type]
  simp only [e, Equiv.ofBijective_apply, latticeWalkWeight_comp]
  rw [← Finset.sum_mul_sum, latticePathWeightSum_eq_finsum, latticePathWeightSum_eq_finsum,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]

private lemma latticeWalkRowCut_bijective (u v : ℤ × ℤ) (k : ℤ)
    (huk : u.2 ≤ k) (hkv : k < v.2) :
    Function.Bijective
      (fun (s : Σ c : Finset.Icc u.1 v.1,
          TauCeti.ArrowWalk latticeDigraph.AdjHom u (c.1, k) ×
          TauCeti.ArrowWalk latticeDigraph.AdjHom (c.1, k + 1) v) ↦
        s.2.1.comp (((TauCeti.ArrowWalk.nil (s.1.1, k)).cons
          ⟨Or.inr ⟨rfl, rfl⟩⟩).comp s.2.2)) := by
  let _ : _root_.Quiver (ℤ × ℤ) := ⟨latticeDigraph.AdjHom⟩
  let step (c : ℤ) : TauCeti.ArrowWalk latticeDigraph.AdjHom (c, k) (c, k + 1) :=
    (TauCeti.ArrowWalk.nil (c, k)).cons ⟨Or.inr ⟨rfl, rfl⟩⟩
  have hlen_unique : ∀ {c₁ c₂ : ℤ} {p₁ : TauCeti.ArrowWalk latticeDigraph.AdjHom u (c₁, k)}
      {p₂ : TauCeti.ArrowWalk latticeDigraph.AdjHom (c₁, k + 1) v}
      {q₁ : TauCeti.ArrowWalk latticeDigraph.AdjHom u (c₂, k)}
      {q₂ : TauCeti.ArrowWalk latticeDigraph.AdjHom (c₂, k + 1) v},
      p₁.comp ((step c₁).comp p₂) = q₁.comp ((step c₂).comp q₂) → p₁.length ≤ q₁.length := by
    intro c₁ c₂ p₁ p₂ q₁ q₂ heq
    by_contra hlt
    have hlt' : q₁.length < p₁.length := Nat.not_le.mp hlt
    have hv_eq : (p₁.comp ((step c₁).comp p₂)).vertices =
        (q₁.comp ((step c₂).comp q₂)).vertices :=
      congrArg TauCeti.ArrowWalk.vertices heq
    have hcomp_p : (p₁.comp ((step c₁).comp p₂)).vertices =
        p₁.vertices.dropLast ++ (c₁, k) :: p₂.vertices := by
      rw [TauCeti.ArrowWalk.vertices_comp, TauCeti.ArrowWalk.vertices_nil_cons_comp]
    have hcomp_q : (q₁.comp ((step c₂).comp q₂)).vertices =
        q₁.vertices.dropLast ++ (c₂, k) :: q₂.vertices := by
      rw [TauCeti.ArrowWalk.vertices_comp, TauCeti.ArrowWalk.vertices_nil_cons_comp]
    have hlist_eq : p₁.vertices.dropLast ++ (c₁, k) :: p₂.vertices =
        q₁.vertices.dropLast ++ (c₂, k) :: q₂.vertices :=
      hcomp_p.symm.trans (hv_eq.trans hcomp_q)
    have hcomp_p' : p₁.vertices.dropLast ++ (c₁, k) :: p₂.vertices =
        p₁.vertices ++ p₂.vertices := by
      rw [show (c₁, k) :: p₂.vertices = [(c₁, k)] ++ p₂.vertices from rfl, ← List.append_assoc,
        @Quiver.Path.dropLast_append_end_eq _ ⟨latticeDigraph.AdjHom⟩ u (c₁, k) p₁]
    have hidx_eq := congrArg (fun l ↦ l[q₁.length + 1]?) (hcomp_p'.symm.trans hlist_eq)
    have hlen_p : p₁.vertices.length = p₁.length + 1 := Quiver.Path.vertices_length p₁
    have hlen_q : q₁.vertices.length = q₁.length + 1 := Quiver.Path.vertices_length q₁
    have hlt_p : q₁.length + 1 < p₁.vertices.length := by
      rw [hlen_p]; exact Nat.add_lt_add_right hlt' 1
    have hdl_q : q₁.vertices.dropLast.length = q₁.length := by
      rw [List.length_dropLast, hlen_q]; simp
    have hlhs : (p₁.vertices ++ p₂.vertices)[q₁.length + 1]? =
        some (p₁.vertices[q₁.length + 1]'hlt_p) := by
      rw [List.getElem?_append_left hlt_p, List.getElem?_eq_getElem hlt_p]
    have hrhs : (q₁.vertices.dropLast ++ (c₂, k) :: q₂.vertices)[q₁.length + 1]? =
        some (c₂, k + 1) := by
      rw [List.getElem?_append_right (by rw [hdl_q]; exact Nat.le_succ _), hdl_q,
        show q₁.length + 1 - q₁.length = 1 by omega]
      simp
    have hmem_p : (c₂, k + 1) ∈ p₁.vertices := by
      have hsome := Option.some.inj (hlhs.symm.trans (hidx_eq.trans hrhs))
      rw [← hsome]
      exact List.getElem_mem _
    have hmem_snd := (snd_le_of_mem_vertices_latticeWalk p₁ hmem_p).2
    dsimp at hmem_snd
    omega
  constructor
  · rintro ⟨⟨c₁, hc₁⟩, p₁, p₂⟩ ⟨⟨c₂, hc₂⟩, q₁, q₂⟩ h
    have hlen : p₁.length = q₁.length :=
      le_antisymm (hlen_unique h) (hlen_unique h.symm)
    have hlt₁ : p₁.length < (p₁.comp ((step c₁).comp p₂)).vertices.length := by simp [step]
    have hlt₂ : q₁.length < (q₁.comp ((step c₂).comp q₂)).vertices.length := by simp [step]
    have hv₁ := @Quiver.Path.vertices_comp_get_length_eq _ ⟨latticeDigraph.AdjHom⟩ _ _ _
      p₁ ((step c₁).comp p₂) hlt₁
    have hv₂ := @Quiver.Path.vertices_comp_get_length_eq _ ⟨latticeDigraph.AdjHom⟩ _ _ _
      q₁ ((step c₂).comp q₂) hlt₂
    have hv_eq : (p₁.comp ((step c₁).comp p₂)).vertices =
        (q₁.comp ((step c₂).comp q₂)).vertices :=
      congrArg TauCeti.ArrowWalk.vertices h
    have hget_eq : (p₁.comp ((step c₁).comp p₂)).vertices[p₁.length]'hlt₁ =
        (q₁.comp ((step c₂).comp q₂)).vertices[q₁.length]'hlt₂ := by
      simp [hv_eq, hlen]
    have hc_eq : (c₁, k) = (c₂, k) := hv₁.symm.trans (hget_eq.trans hv₂)
    obtain rfl : c₁ = c₂ := congrArg Prod.fst hc_eq
    obtain ⟨rfl, htail⟩ := (@Quiver.Path.comp_inj' _ ⟨latticeDigraph.AdjHom⟩ _ _ _ p₁ q₁
      ((step c₁).comp p₂) ((step c₁).comp q₂) hlen).mp h
    obtain ⟨-, rfl⟩ := (@Quiver.Path.comp_inj' _ ⟨latticeDigraph.AdjHom⟩ _ _ _ (step c₁) (step c₁)
      p₂ q₂ rfl).mp htail
    rfl
  · intro p
    let C : Set (ℤ × ℤ) := {z | z.2 ≤ k}
    obtain ⟨x, y, e, he_mem, hxC, hyC⟩ :=
      TauCeti.ArrowWalk.exists_mem_arrows_source_mem_target_notMem (C := C) p huk
        (not_le_of_gt hkv)
    change x.2 ≤ k at hxC
    change ¬ (y.2 ≤ k) at hyC
    rcases (latticeDigraph_adj _ _).mp e.down with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (hyC (h2 ▸ hxC)).elim
    · have hxk : x.2 = k := by omega
      let c₀ : ℤ := x.1
      have hx_pair : x = (c₀, k) := Prod.ext rfl hxk
      have hy_pair : y = (c₀, k + 1) := Prod.ext h1 (by omega)
      revert e he_mem
      rw [hx_pair, hy_pair]
      intro e he_mem
      obtain ⟨p₁, p₂, hp⟩ := TauCeti.ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows he_mem
      have hc_mem : c₀ ∈ Finset.Icc u.1 v.1 := Finset.mem_Icc.mpr
        ⟨(fst_le_and_snd_le_of_latticeWalk p₁).1, (fst_le_and_snd_le_of_latticeWalk p₂).1⟩
      exact ⟨⟨⟨c₀, hc_mem⟩, p₁, p₂⟩, hp.symm⟩

/-- **Horizontal cut formula**: for any `k : ℤ` with `u.2 ≤ k < v.2`, every directed lattice walk
from `u` to `v` crosses from `y = k` to `y = k + 1` along a unique vertical arc
`(c, k) → (c, k + 1)`, yielding
`e(u, v) = ∑ c ∈ Finset.Icc u.1 v.1, e(u, (c, k)) * w (c, k) (c, k + 1) * e((c, k + 1), v)`. -/
theorem latticePathWeightSum_eq_sum_cut_row {R : Type*} [CommSemiring R]
    (w : ℤ × ℤ → ℤ × ℤ → R) (u v : ℤ × ℤ) {k : ℤ} (huk : u.2 ≤ k) (hkv : k < v.2) :
    latticePathWeightSum w u v =
      ∑ c ∈ Finset.Icc u.1 v.1,
        latticePathWeightSum w u (c, k) * w (c, k) (c, k + 1) *
          latticePathWeightSum w (c, k + 1) v := by
  classical
  let α := Σ c : Finset.Icc u.1 v.1,
    TauCeti.ArrowWalk latticeDigraph.AdjHom u (c.1, k) ×
      TauCeti.ArrowWalk latticeDigraph.AdjHom (c.1, k + 1) v
  let e : α ≃ TauCeti.ArrowWalk latticeDigraph.AdjHom u v :=
    Equiv.ofBijective _ (latticeWalkRowCut_bijective u v k huk hkv)
  let _ : ∀ c : Finset.Icc u.1 v.1,
      Fintype (TauCeti.ArrowWalk latticeDigraph.AdjHom u (c.1, k)) :=
    fun c ↦ @Fintype.ofFinite _ (finite_latticeWalk u (c.1, k))
  let _ : ∀ c : Finset.Icc u.1 v.1,
      Fintype (TauCeti.ArrowWalk latticeDigraph.AdjHom (c.1, k + 1) v) :=
    fun c ↦ @Fintype.ofFinite _ (finite_latticeWalk (c.1, k + 1) v)
  let _ : Fintype (TauCeti.ArrowWalk latticeDigraph.AdjHom u v) :=
    @Fintype.ofFinite _ (finite_latticeWalk u v)
  rw [latticePathWeightSum_eq_finsum, finsum_eq_sum_of_fintype,
    ← Equiv.sum_comp e (fun p ↦ latticeWalkWeight w p)]
  dsimp only [α]
  rw [Fintype.sum_sigma, ← Finset.sum_coe_sort (Finset.Icc u.1 v.1)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Fintype.sum_prod_type]
  have hterm : ∀ (p₁ : TauCeti.ArrowWalk latticeDigraph.AdjHom u (c.1, k))
      (p₂ : TauCeti.ArrowWalk latticeDigraph.AdjHom (c.1, k + 1) v),
      latticeWalkWeight w (e ⟨c, p₁, p₂⟩) =
        latticeWalkWeight w p₁ * w (c.1, k) (c.1, k + 1) * latticeWalkWeight w p₂ := by
    intro p₁ p₂
    simp only [e, Equiv.ofBijective_apply, latticeWalkWeight_comp, latticeWalkWeight_cons,
      latticeWalkWeight_nil, one_mul, mul_assoc]
  simp_rw [hterm, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, ← mul_assoc]
  rw [latticePathWeightSum_eq_finsum, latticePathWeightSum_eq_finsum,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]

private def shiftSndHom (s : ℤ) : latticeDigraph.Hom latticeDigraph where
  toFun x := (x.1, x.2 + s)
  map_rel' := by
    intro u v h
    rcases (latticeDigraph_adj _ _).mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, by dsimp; omega⟩
    · exact Or.inr ⟨h1, by dsimp; omega⟩

private lemma shiftSnd_mapArrowWalk_bijective (s : ℤ) (u v : ℤ × ℤ) :
    Function.Bijective ((shiftSndHom s).mapArrowWalk :
      TauCeti.ArrowWalk latticeDigraph.AdjHom u v →
        TauCeti.ArrowWalk latticeDigraph.AdjHom (u.1, u.2 + s) (v.1, v.2 + s)) := by
  constructor
  · intro p q h
    apply TauCeti.ArrowWalk.vertices_injective
    have hv := congrArg TauCeti.ArrowWalk.vertices h
    rw [Digraph.Hom.vertices_mapArrowWalk, Digraph.Hom.vertices_mapArrowWalk] at hv
    exact List.map_injective_iff.mpr (fun a b hab ↦ by
      have h1 := congrArg Prod.fst hab
      have h2 := congrArg Prod.snd hab
      dsimp [shiftSndHom] at h1 h2
      exact Prod.ext h1 (by omega)) hv
  · intro q
    let q' := (shiftSndHom (-s)).mapArrowWalk q
    have hu : (shiftSndHom (-s)) ((shiftSndHom s) u) = u :=
      Prod.ext rfl (by dsimp [shiftSndHom]; omega)
    have hv : (shiftSndHom (-s)) ((shiftSndHom s) v) = v :=
      Prod.ext rfl (by dsimp [shiftSndHom]; omega)
    let p : TauCeti.ArrowWalk latticeDigraph.AdjHom u v :=
      @Quiver.Path.cast _ ⟨latticeDigraph.AdjHom⟩ _ _ _ _ hu hv q'
    refine ⟨p, ?_⟩
    apply TauCeti.ArrowWalk.vertices_injective
    have hcast : ∀ {a b a' b' : ℤ × ℤ} (ha : a = a') (hb : b = b')
        (r : TauCeti.ArrowWalk latticeDigraph.AdjHom a b),
        TauCeti.ArrowWalk.vertices
          (@Quiver.Path.cast _ ⟨latticeDigraph.AdjHom⟩ a b a' b' ha hb r) = r.vertices := by
      rintro a b _ _ rfl rfl r; rfl
    change ((shiftSndHom s).mapArrowWalk p).vertices = q.vertices
    rw [Digraph.Hom.vertices_mapArrowWalk (shiftSndHom s) p, hcast hu hv q',
      Digraph.Hom.vertices_mapArrowWalk (shiftSndHom (-s)) q, List.map_map]
    conv_rhs => rw [← List.map_id q.vertices]
    refine List.map_congr_left fun x _ ↦ ?_
    exact Prod.ext rfl (by dsimp [shiftSndHom]; omega)

private lemma latticeWalkWeight_mapArrowWalk_shiftSnd {R : Type*} [Monoid R]
    (w : ℤ × ℤ → ℤ × ℤ → R) (s : ℤ) {u v : ℤ × ℤ}
    (p : TauCeti.ArrowWalk latticeDigraph.AdjHom u v) :
    latticeWalkWeight w ((shiftSndHom s).mapArrowWalk p) =
      latticeWalkWeight (fun x y ↦ w (x.1, x.2 + s) (y.1, y.2 + s)) p := by
  induction p with
  | nil =>
    rw [show (shiftSndHom s).mapArrowWalk (TauCeti.ArrowWalk.nil u) =
        TauCeti.ArrowWalk.nil (shiftSndHom s u) from rfl,
      latticeWalkWeight_nil, latticeWalkWeight_nil]
  | @cons b c p' e ih =>
    let e'' : latticeDigraph.AdjHom (shiftSndHom s b) (shiftSndHom s c) :=
      ⟨(shiftSndHom s).map_rel e.down⟩
    have hcons : (shiftSndHom s).mapArrowWalk (TauCeti.ArrowWalk.cons p' e) =
        ((shiftSndHom s).mapArrowWalk p').cons e'' := rfl
    rw [hcons, latticeWalkWeight_cons, latticeWalkWeight_cons, ih]
    rfl

/-- Vertical shift invariance of `latticePathWeightSum` under shifting the second coordinate by
`s : ℤ`. -/
theorem latticePathWeightSum_shift_snd {R : Type*} [CommSemiring R] (w : ℤ × ℤ → ℤ × ℤ → R)
    (s : ℤ) (u v : ℤ × ℤ) :
    latticePathWeightSum (fun x y ↦ w (x.1, x.2 + s) (y.1, y.2 + s)) u v =
      latticePathWeightSum w (u.1, u.2 + s) (v.1, v.2 + s) := by
  classical
  let e : TauCeti.ArrowWalk latticeDigraph.AdjHom u v ≃
      TauCeti.ArrowWalk latticeDigraph.AdjHom (u.1, u.2 + s) (v.1, v.2 + s) :=
    Equiv.ofBijective _ (shiftSnd_mapArrowWalk_bijective s u v)
  have hfin₁ : Finite (TauCeti.ArrowWalk latticeDigraph.AdjHom u v) := finite_latticeWalk u v
  have hfin₂ : Finite (TauCeti.ArrowWalk latticeDigraph.AdjHom (u.1, u.2 + s) (v.1, v.2 + s)) :=
    finite_latticeWalk _ _
  have hft₁ : Fintype (TauCeti.ArrowWalk latticeDigraph.AdjHom u v) := Fintype.ofFinite _
  have hft₂ : Fintype (TauCeti.ArrowWalk latticeDigraph.AdjHom (u.1, u.2 + s) (v.1, v.2 + s)) :=
    Fintype.ofFinite _
  rw [latticePathWeightSum_eq_finsum, latticePathWeightSum_eq_finsum,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  refine Fintype.sum_equiv e
    (fun p ↦ latticeWalkWeight (fun x y ↦ w (x.1, x.2 + s) (y.1, y.2 + s)) p)
    (fun q ↦ latticeWalkWeight w q) fun p ↦ ?_
  exact (latticeWalkWeight_mapArrowWalk_shiftSnd w s p).symm

/-- **Lindström–Gessel–Viennot Lemma for `latticePathWeightSum`** over any enclosing rectangular
box `latticeBox a b`. -/
theorem det_latticePathWeightSum_eq_sum_nonIntersecting {R : Type*} [CommRing R]
    (w : ℤ × ℤ → ℤ × ℤ → R) {a b : ℤ × ℤ} {r : ℕ} (A B : Fin r → ℤ × ℤ)
    (hA : ∀ i, A i ∈ latticeBox a b) (hB : ∀ j, B j ∈ latticeBox a b) :
    (Matrix.of fun i j : Fin r ↦ latticePathWeightSum w (A i) (B j)).det =
      ∑ σ : Equiv.Perm (Fin r),
        Equiv.Perm.sign σ •
          ∑ P ∈ TauCeti.nonIntersectingFinset
              (Digraph.isAcyclic_iff_quiverIsAcyclic.mp (isAcyclic_latticeBoxDigraph a b))
              (fun i ↦ ⟨A i, hA i⟩) (fun j ↦ ⟨B j, hB j⟩) σ,
            TauCeti.pathTupleWeight (fun x y _ ↦ w x.1 y.1) P := by
  have hmat :
      (Matrix.of fun i j : Fin r ↦ latticePathWeightSum w (A i) (B j)) =
      (Matrix.of fun i j : Fin r ↦
        TauCeti.totalPathWeight
          (Digraph.isAcyclic_iff_quiverIsAcyclic.mp (isAcyclic_latticeBoxDigraph a b))
          (fun x y _ ↦ w x.1 y.1) ⟨A i, hA i⟩ ⟨B j, hB j⟩) := by
    ext i j
    exact latticePathWeightSum_eq_totalPathWeight_box w (hA i) (hB j)
  rw [hmat]
  exact Digraph.IsAcyclic.det_totalPathWeight_eq_sum_nonIntersecting
    (isAcyclic_latticeBoxDigraph a b) (fun x y _ ↦ w x.1 y.1)
    (fun i ↦ ⟨A i, hA i⟩) (fun j ↦ ⟨B j, hB j⟩)

/-- **Order-preserving Lindström–Gessel–Viennot Lemma for `latticePathWeightSum`** over any
enclosing rectangular box `latticeBox a b`. -/
theorem det_latticePathWeightSum_eq_sum_nonIntersecting_id {R : Type*} [CommRing R]
    (w : ℤ × ℤ → ℤ × ℤ → R) {a b : ℤ × ℤ} {r : ℕ} (A B : Fin r → ℤ × ℤ)
    (hA : ∀ i, A i ∈ latticeBox a b) (hB : ∀ j, B j ∈ latticeBox a b)
    (hord : ∀ σ : Equiv.Perm (Fin r), σ ≠ 1 →
      ∀ P : TauCeti.PathTuple (latticeBoxDigraph a b).AdjHom
          (fun i ↦ ⟨A i, hA i⟩) (fun j ↦ ⟨B j, hB j⟩) σ,
        ¬ TauCeti.IsNonIntersecting P) :
    (Matrix.of fun i j : Fin r ↦ latticePathWeightSum w (A i) (B j)).det =
      ∑ P ∈ TauCeti.nonIntersectingFinset
          (Digraph.isAcyclic_iff_quiverIsAcyclic.mp (isAcyclic_latticeBoxDigraph a b))
          (fun i ↦ ⟨A i, hA i⟩) (fun j ↦ ⟨B j, hB j⟩) 1,
        TauCeti.pathTupleWeight (fun x y _ ↦ w x.1 y.1) P := by
  have hmat :
      (Matrix.of fun i j : Fin r ↦ latticePathWeightSum w (A i) (B j)) =
      (Matrix.of fun i j : Fin r ↦
        TauCeti.totalPathWeight
          (Digraph.isAcyclic_iff_quiverIsAcyclic.mp (isAcyclic_latticeBoxDigraph a b))
          (fun x y _ ↦ w x.1 y.1) ⟨A i, hA i⟩ ⟨B j, hB j⟩) := by
    ext i j
    exact latticePathWeightSum_eq_totalPathWeight_box w (hA i) (hB j)
  rw [hmat]
  exact Digraph.IsAcyclic.det_totalPathWeight_eq_sum_nonIntersecting_id
    (isAcyclic_latticeBoxDigraph a b) (fun x y _ ↦ w x.1 y.1)
    (fun i ↦ ⟨A i, hA i⟩) (fun j ↦ ⟨B j, hB j⟩) hord

end LatticePathWeight

/-! ### Section 2: Main edge weights, Main Lemma, and Corollary -/

section MainLemma

/-- Section 2 lattice edge weight `mainWeight x`: assigns `x j - x (i + j)` to horizontal arcs
`(i, j) → (i + 1, j)` and `1` to vertical arcs `(i, j) → (i, j + 1)`. -/
def mainWeight {R : Type*} [Ring R] (x : ℤ → R) (u v : ℤ × ℤ) : R :=
  if v.1 = u.1 + 1 then x u.2 - x (u.1 + u.2) else 1

theorem mainWeight_def {R : Type*} [Ring R] (x : ℤ → R) (u v : ℤ × ℤ) :
    mainWeight x u v = if v.1 = u.1 + 1 then x u.2 - x (u.1 + u.2) else 1 := rfl

@[simp, grind =]
theorem mainWeight_right {R : Type*} [Ring R] (x : ℤ → R) (i j : ℤ) :
    mainWeight x (i, j) (i + 1, j) = x j - x (i + j) := by
  simp [mainWeight_def]

@[simp, grind =]
theorem mainWeight_up {R : Type*} [Ring R] (x : ℤ → R) (i j : ℤ) :
    mainWeight x (i, j) (i, j + 1) = 1 := by
  simp [mainWeight_def, show i ≠ i + 1 by omega]

private lemma latticePathWeightSum_mainWeight_one_one_nat {R : Type*} [CommRing R] (x : ℤ → R)
    (a b : ℕ) :
    latticePathWeightSum (mainWeight x) (1, 1) ((a : ℤ) + 1, (b : ℤ) + 1) =
      ∏ k ∈ Finset.Icc ((b : ℤ) + 2) ((a : ℤ) + (b : ℤ) + 1), (x 1 - x k) := by
  induction a generalizing b with
  | zero =>
    have hempty : Finset.Icc ((b : ℤ) + 2) ((0 : ℕ) + (b : ℤ) + 1) = ∅ :=
      Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.prod_empty, Nat.cast_zero, zero_add]
    clear hempty
    induction b with
    | zero => simp
    | succ b ih =>
      have hsucc : ((↑(b + 1) : ℤ) + 1) = ((b : ℤ) + 1) + 1 := by push_cast; ring
      rw [hsucc, latticePathWeightSum_rec_target_of_fst_eq (mainWeight x)
        (by omega : (1 : ℤ) < (↑b + 1) + 1)]
      rw [show ((↑b + 1) + 1 - 1 : ℤ) = ↑b + 1 by ring, mainWeight_up, mul_one, ih]
  | succ a iha =>
    induction b with
    | zero =>
      rw [Nat.cast_zero, zero_add]
      have hsucc : ((↑(a + 1) : ℤ) + 1) = ((a : ℤ) + 1) + 1 := by push_cast; ring
      rw [hsucc, latticePathWeightSum_rec_target_of_snd_eq (mainWeight x)
        (by omega : (1 : ℤ) < (↑a + 1) + 1)]
      have hiha := iha 0
      rw [Nat.cast_zero, zero_add, add_zero] at hiha
      rw [show ((↑a + 1) + 1 - 1 : ℤ) = ↑a + 1 by ring, mainWeight_right, hiha]
      have hins : Finset.Icc (2 : ℤ) ((↑a + 1) + 1) =
          insert ((a : ℤ) + 2) (Finset.Icc (2 : ℤ) (↑a + 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      push_cast
      simp only [zero_add, add_zero] at *
      rw [hins, Finset.prod_insert (by simp)]
      have hsum : (↑a + 1 + 1 : ℤ) = ↑a + 2 := by ring
      rw [hsum]; ring
    | succ b ihb =>
      have hne : ((1 : ℤ), (1 : ℤ)) ≠ ((↑(a + 1) : ℤ) + 1, (↑(b + 1) : ℤ) + 1) := by
        intro h
        have h1 := congrArg Prod.fst h
        omega
      rw [latticePathWeightSum_rec_target (mainWeight x) hne]
      have hsub1 : ((↑(a + 1) : ℤ) + 1 - 1) = (a : ℤ) + 1 := by push_cast; ring
      have hsub2 : ((↑(b + 1) : ℤ) + 1 - 1) = (b : ℤ) + 1 := by push_cast; ring
      have hstep1 : ((↑(a + 1) : ℤ) + 1) = ((a : ℤ) + 1) + 1 := by push_cast; ring
      have hstep2 : ((↑(b + 1) : ℤ) + 1) = ((b : ℤ) + 1) + 1 := by push_cast; ring
      rw [hsub1, hsub2, hstep1, hstep2, mainWeight_right, mainWeight_up, mul_one]
      have ih1 := iha (b + 1)
      have ih2 := ihb
      rw [hstep2] at ih1
      rw [hstep1] at ih2
      rw [ih1, ih2]
      push_cast
      have hsplit_left :
          Finset.Icc ((b : ℤ) + 2) ((a : ℤ) + 1 + (b : ℤ) + 1) =
            insert ((b : ℤ) + 2) (Finset.Icc ((b : ℤ) + 1 + 2) ((a : ℤ) + ((b : ℤ) + 1) + 1)) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hsplit_rhs :
          Finset.Icc ((b : ℤ) + 1 + 2) ((a : ℤ) + 1 + ((b : ℤ) + 1) + 1) =
            insert ((a : ℤ) + 1 + ((b : ℤ) + 1) + 1)
              (Finset.Icc ((b : ℤ) + 1 + 2) ((a : ℤ) + ((b : ℤ) + 1) + 1)) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hsplit_left, Finset.prod_insert (by simp),
        hsplit_rhs, Finset.prod_insert (by simp)]
      have hadd1 : ((a : ℤ) + 1 + ((b : ℤ) + 1 + 1)) = (a : ℤ) + 1 + ((b : ℤ) + 1) + 1 := by ring
      have hadd2 : ((b : ℤ) + 1 + 1) = (b : ℤ) + 2 := by ring
      rw [hadd1, hadd2]
      ring

/-- **Main Lemma (Section 2)**: for all integers `m, n ≥ 1`, the total weight of lattice paths
from `(1, 1)` to `(m, n)` under `mainWeight x` equals
`∏ k ∈ Finset.Icc (n + 1) (m + n - 1), (x 1 - x k)`. -/
theorem latticePathWeightSum_mainWeight_one_one {R : Type*} [CommRing R] (x : ℤ → R)
    {m n : ℤ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    latticePathWeightSum (mainWeight x) (1, 1) (m, n) =
      ∏ k ∈ Finset.Icc (n + 1) (m + n - 1), (x 1 - x k) := by
  let a : ℕ := (m - 1).toNat
  let b : ℕ := (n - 1).toNat
  have ha : m = (a : ℤ) + 1 := by
    have : (a : ℤ) = m - 1 := Int.toNat_of_nonneg (by omega)
    omega
  have hb : n = (b : ℤ) + 1 := by
    have : (b : ℤ) = n - 1 := Int.toNat_of_nonneg (by omega)
    omega
  rw [ha, hb, latticePathWeightSum_mainWeight_one_one_nat]
  congr 1
  ext k
  simp only [Finset.mem_Icc]
  omega

/-- **Corollary of Main Lemma**: for all integers `m ≥ 1` and
`t ≤ n`, `latticePathWeightSum (mainWeight x) (1, t) (m, n)` equals
`∏ k ∈ Finset.Icc (n + 1) (m + n - 1), (x t - x k)`. -/
theorem latticePathWeightSum_mainWeight_one_t {R : Type*} [CommRing R] (x : ℤ → R)
    {m t n : ℤ} (hm : 1 ≤ m) (htn : t ≤ n) :
    latticePathWeightSum (mainWeight x) (1, t) (m, n) =
      ∏ k ∈ Finset.Icc (n + 1) (m + n - 1), (x t - x k) := by
  let s : ℤ := t - 1
  let x' : ℤ → R := fun k ↦ x (k + s)
  have hshift : latticePathWeightSum (mainWeight x) (1, t) (m, n) =
      latticePathWeightSum (mainWeight x') (1, 1) (m, n - s) := by
    have hpt1 : ((1 : ℤ), t) = (((1 : ℤ), (1 : ℤ)).1, ((1 : ℤ), (1 : ℤ)).2 + s) :=
      Prod.ext rfl (by simp [s])
    have hpt2 : (m, n) = ((m, n - s).1, (m, n - s).2 + s) := Prod.ext rfl (by ring)
    rw [hpt1, hpt2, ← latticePathWeightSum_shift_snd (mainWeight x) s (1, 1) (m, n - s)]
    refine latticePathWeightSum_congr (fun u v huv ↦ ?_) (1, 1) (m, n - s)
    rcases (latticeDigraph_adj _ _).mp huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [mainWeight_def, h1, x', add_assoc]
    · simp [mainWeight_def, show v.1 ≠ u.1 + 1 by omega]
  rw [hshift, latticePathWeightSum_mainWeight_one_one x' hm (by omega : 1 ≤ n - s)]
  refine Finset.prod_bij (fun k _ ↦ k + s) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  · intro k₁ _ k₂ _ h
    omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    exact ⟨k - s, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ring⟩
  · intro k _
    simp [x', s]

/-- Shifted base-row specialization (`t = 0`) of the Corollary for `m ≥ 1` and `0 ≤ n`. -/
theorem latticePathWeightSum_mainWeight_one_zero {R : Type*} [CommRing R] (x : ℤ → R)
    {m n : ℤ} (hm : 1 ≤ m) (hn : 0 ≤ n) :
    latticePathWeightSum (mainWeight x) (1, 0) (m, n) =
      ∏ k ∈ Finset.Icc (n + 1) (m + n - 1), (x 0 - x k) :=
  latticePathWeightSum_mainWeight_one_t x hm hn

/-- Power specialization of  when `x k = 0` for all `k ≥ n + 1`. -/
theorem latticePathWeightSum_mainWeight_one_t_eq_pow {R : Type*} [CommRing R] (x : ℤ → R)
    {m t n : ℤ} (hm : 1 ≤ m) (htn : t ≤ n) (hx : ∀ k : ℤ, n + 1 ≤ k → x k = 0) :
    latticePathWeightSum (mainWeight x) (1, t) (m, n) = x t ^ (m - 1).toNat := by
  rw [latticePathWeightSum_mainWeight_one_t x hm htn]
  have hprod : ∏ k ∈ Finset.Icc (n + 1) (m + n - 1), (x t - x k) =
      ∏ _k ∈ Finset.Icc (n + 1) (m + n - 1), x t :=
    Finset.prod_congr rfl fun k hk ↦ by rw [hx k (Finset.mem_Icc.mp hk).1, sub_zero]
  rw [hprod, Finset.prod_const, Int.card_Icc]
  congr 1
  omega

/-- Natural-number offset specialization of  when `x k = 0` for
`k ≥ n + 1`. -/
theorem latticePathWeightSum_mainWeight_one_t_nat_eq_pow {R : Type*} [CommRing R] (x : ℤ → R)
    (m : ℕ) {t n : ℤ} (htn : t ≤ n) (hx : ∀ k : ℤ, n + 1 ≤ k → x k = 0) :
    latticePathWeightSum (mainWeight x) (1, t) ((m : ℤ) + 1, n) = x t ^ m := by
  rw [latticePathWeightSum_mainWeight_one_t_eq_pow x (by omega) htn hx]
  simp

/-- Concrete `ℤ`-valued witness verifying `(1, 2) → (3, 2)` and `(1, 1) → (3, 2)` under
`mainWeight (fun k ↦ k)` evaluate to nonzero values `2` and `6` matching the product formula. -/
theorem mainWeight_witness_fin_three :
    let x : ℤ → ℤ := fun k ↦ k
    latticePathWeightSum (mainWeight x) (1, 2) (3, 2) = 2 ∧
      latticePathWeightSum (mainWeight x) (1, 2) (3, 2) ≠ 0 ∧
      latticePathWeightSum (mainWeight x) (1, 1) (3, 2) = 6 ∧
      latticePathWeightSum (mainWeight x) (1, 1) (3, 2) ≠ 0 := by
  intro x
  have h12 : latticePathWeightSum (mainWeight x) (1, 2) (3, 2) = 2 := by
    rw [latticePathWeightSum_mainWeight_one_t x (by omega) (by omega)]
    decide
  have h11 : latticePathWeightSum (mainWeight x) (1, 1) (3, 2) = 6 := by
    rw [latticePathWeightSum_mainWeight_one_one x (by omega) (by omega)]
    decide
  exact ⟨h12, by omega, h11, by omega⟩

end MainLemma

end Papers.arxiv_2003_09215
