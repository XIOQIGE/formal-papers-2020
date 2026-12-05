module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Nasmith, "An Exceptional
   Combinatorial Sequence and Standard Model Particles", arXiv:2012.03933,
   https://arxiv.org/abs/2012.03933. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.SymplecticQuadrangle
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2012_03933.StronglyRegularModels

/-!
# The `S₆` Automorphism Group of `GQ(2, 2)` and `srg(15, 8, 4, 4)`

Proves that the automorphism group of the symplectic generalized quadrangle `W(2)` (`GQ(2, 2)`),
together with the graph automorphism groups of its collinearity graph `srg(15, 6, 1, 3)` and its
complement `srg15Graph` (`srg(15, 8, 4, 4)`), are all isomorphic to the symmetric group
`Equiv.Perm (Fin 6)` (`S₆`) via the action on the six `5`-point ovoids `symplecticW2Ovoid`.

## Main declarations

- `Papers.«arxiv-2012.03933».SymplecticW2Aut`: incidence automorphisms `(pointEquiv, lineEquiv)` of
  `symplecticW2Lines` (`GQ(2, 2)`), equipped with its `Group` instance.
- `Papers.«arxiv-2012.03933».srg15GraphAutEquivPerm6`: group isomorphism
  `(srg15Graph ≃g srg15Graph) ≃* Equiv.Perm (Fin 6)`.
- `Papers.«arxiv-2012.03933».symplecticW2CollinearityAutEquivPerm6`: group isomorphism
  `(collinearityGraph symplecticW2Lines ≃g collinearityGraph symplecticW2Lines) ≃*
  Equiv.Perm (Fin 6)`.
- `Papers.«arxiv-2012.03933».symplecticW2AutEquivPerm6`: group isomorphism
  `SymplecticW2Aut ≃* Equiv.Perm (Fin 6)`.

## Source correspondence

- `main.tex` (`arXiv:2012.03933v1`), Section 2 (line 111):
  `srg(15, 8, 4, 4)` has maximal independent sets forming `GQ(2, 2)` with automorphism group `S₆`.
-/

public section

namespace Papers.arxiv_2012_03933

open SimpleGraph BlockIncidence

section SymplecticAutomorphisms

private def pointOvoidTable : Vector (Fin 6 × Fin 6) 15 := #v[
  (0, 1), (0, 2), (1, 2), (3, 4), (2, 5),
  (1, 5), (0, 5), (3, 5), (2, 4), (1, 4),
  (0, 4), (4, 5), (2, 3), (1, 3), (0, 3)]

private def pointOvoids (x : Fin 15) : Fin 6 × Fin 6 := pointOvoidTable[x.1]

private def duadPointTable : Vector (Vector (Fin 15) 6) 6 := #v[
  #v[0, 0, 1, 14, 10, 6],
  #v[0, 0, 2, 13, 9, 5],
  #v[1, 2, 0, 12, 8, 4],
  #v[14, 13, 12, 0, 3, 7],
  #v[10, 9, 8, 3, 0, 11],
  #v[6, 5, 4, 7, 11, 0]]

private def duadPoint (i j : Fin 6) : Fin 15 := (duadPointTable[i.1])[j.1]

private lemma pointOvoids_ne (x : Fin 15) : (pointOvoids x).1 ≠ (pointOvoids x).2 := by
  revert x; decide

private lemma mem_symplecticW2Ovoid_iff_pointOvoids (x : Fin 15) (k : Fin 6) :
    x ∈ symplecticW2Ovoid k ↔ k = (pointOvoids x).1 ∨ k = (pointOvoids x).2 := by
  revert x k; decide

private lemma duadPoint_mem_ovoid_iff {i j : Fin 6} (hij : i ≠ j) (k : Fin 6) :
    duadPoint i j ∈ symplecticW2Ovoid k ↔ k = i ∨ k = j := by
  revert i j hij k; decide

private lemma eq_of_forall_mem_ovoid_iff {x y : Fin 15}
    (h : ∀ k : Fin 6, x ∈ symplecticW2Ovoid k ↔ y ∈ symplecticW2Ovoid k) : x = y := by
  revert x y h; decide

private lemma srg15Graph_adj_iff_share_ovoid (x y : Fin 15) :
    srg15Graph.Adj x y ↔
      x ≠ y ∧ ∃ k : Fin 6, x ∈ symplecticW2Ovoid k ∧ y ∈ symplecticW2Ovoid k := by
  revert x y; decide

private lemma isNClique_five_srg15Graph_iff (C : Finset (Fin 15)) :
    srg15Graph.IsNClique 5 C ↔ ∃ i : Fin 6, C = symplecticW2Ovoid i := by
  rw [srg15Graph_def, (collinearityGraph symplecticW2Lines).isNClique_compl,
    show (5 : ℕ) = 2 * 2 + 1 from rfl,
    IsGeneralizedQuadrangle.isNIndepSet_iff_isOvoid
      (blocks := symplecticW2Lines) (s := 2) (t := 2),
    isOvoid_symplecticW2Lines_iff]

private def permPoint (σ : Equiv.Perm (Fin 6)) (x : Fin 15) : Fin 15 :=
  duadPoint (σ (pointOvoids x).1) (σ (pointOvoids x).2)

private lemma mem_ovoid_permPoint_iff (σ : Equiv.Perm (Fin 6)) (x : Fin 15) (k : Fin 6) :
    permPoint σ x ∈ symplecticW2Ovoid k ↔ x ∈ symplecticW2Ovoid (σ⁻¹ k) := by
  rw [permPoint, duadPoint_mem_ovoid_iff (σ.injective.ne (pointOvoids_ne x)),
    mem_symplecticW2Ovoid_iff_pointOvoids]
  constructor
  · rintro (rfl | rfl) <;> [left; right] <;> exact Equiv.symm_apply_apply σ _
  · rintro (h | h) <;> [left; right] <;> exact (Equiv.symm_apply_eq σ).mp h

private lemma permPoint_one (x : Fin 15) : permPoint 1 x = x :=
  eq_of_forall_mem_ovoid_iff fun k ↦ by rw [mem_ovoid_permPoint_iff]; rfl

private lemma permPoint_mul (σ τ : Equiv.Perm (Fin 6)) (x : Fin 15) :
    permPoint (σ * τ) x = permPoint σ (permPoint τ x) :=
  eq_of_forall_mem_ovoid_iff fun k ↦ by
    rw [mem_ovoid_permPoint_iff, mem_ovoid_permPoint_iff, mem_ovoid_permPoint_iff, mul_inv_rev]
    rfl

private def permToSrg15Aut (σ : Equiv.Perm (Fin 6)) : srg15Graph ≃g srg15Graph where
  toEquiv :=
    { toFun := permPoint σ
      invFun := permPoint σ⁻¹
      left_inv := fun x ↦ by rw [← permPoint_mul, inv_mul_cancel, permPoint_one]
      right_inv := fun x ↦ by rw [← permPoint_mul, mul_inv_cancel, permPoint_one] }
  map_rel_iff' := fun {x y} ↦ by
    have hinj : Function.Injective (permPoint σ) := fun a b h ↦ by
      have h' := congrArg (permPoint σ⁻¹) h
      simpa only [← permPoint_mul, inv_mul_cancel, permPoint_one] using h'
    simp only [Equiv.coe_fn_mk, srg15Graph_adj_iff_share_ovoid, ne_eq, hinj.eq_iff,
      mem_ovoid_permPoint_iff]
    refine and_congr_right fun _ ↦ ⟨fun ⟨k, hx, hy⟩ ↦ ⟨σ⁻¹ k, hx, hy⟩,
      fun ⟨k, hx, hy⟩ ↦ ⟨σ k, ?_, ?_⟩⟩ <;> simpa using ‹_›

private lemma isNClique_map_srg15Aut (φ : srg15Graph ≃g srg15Graph) {C : Finset (Fin 15)}
    (hC : srg15Graph.IsNClique 5 C) :
    srg15Graph.IsNClique 5 (C.map φ.toEquiv.toEmbedding) := by
  rw [SimpleGraph.isNClique_iff] at hC ⊢
  refine ⟨?_, by rw [Finset.card_map, hC.2]⟩
  intro u hu v hv huv
  rcases Finset.mem_map.mp hu with ⟨a, ha, rfl⟩
  rcases Finset.mem_map.mp hv with ⟨b, hb, rfl⟩
  exact φ.map_rel_iff.mpr (hC.1 ha hb (fun h ↦ huv (congrArg φ h)))

private noncomputable def srg15AutToPermFun (φ : srg15Graph ≃g srg15Graph) (i : Fin 6) : Fin 6 :=
  ((isNClique_five_srg15Graph_iff _).mp
    (isNClique_map_srg15Aut φ ((isNClique_five_srg15Graph_iff _).mpr ⟨i, rfl⟩))).choose

private lemma symplecticW2Ovoid_map_srg15Aut (φ : srg15Graph ≃g srg15Graph) (i : Fin 6) :
    (symplecticW2Ovoid i).map φ.toEquiv.toEmbedding =
      symplecticW2Ovoid (srg15AutToPermFun φ i) :=
  ((isNClique_five_srg15Graph_iff _).mp
    (isNClique_map_srg15Aut φ ((isNClique_five_srg15Graph_iff _).mpr ⟨i, rfl⟩))).choose_spec

private lemma toEquiv_one : (1 : srg15Graph ≃g srg15Graph).toEquiv = Equiv.refl _ := rfl

private lemma toEquiv_mul (φ ψ : srg15Graph ≃g srg15Graph) :
    (φ * ψ).toEquiv = ψ.toEquiv.trans φ.toEquiv := rfl

private lemma srg15AutToPermFun_id (i : Fin 6) : srg15AutToPermFun 1 i = i :=
  symplecticW2Ovoid_injective <| by
    rw [← symplecticW2Ovoid_map_srg15Aut 1 i, toEquiv_one]
    simp

private lemma srg15AutToPermFun_mul (φ ψ : srg15Graph ≃g srg15Graph) (i : Fin 6) :
    srg15AutToPermFun (φ * ψ) i = srg15AutToPermFun φ (srg15AutToPermFun ψ i) :=
  symplecticW2Ovoid_injective <| by
    rw [← symplecticW2Ovoid_map_srg15Aut (φ * ψ) i, ← symplecticW2Ovoid_map_srg15Aut φ,
      ← symplecticW2Ovoid_map_srg15Aut ψ, toEquiv_mul, Finset.map_map]
    rfl

private noncomputable def srg15AutToPerm (φ : srg15Graph ≃g srg15Graph) : Equiv.Perm (Fin 6) where
  toFun := srg15AutToPermFun φ
  invFun := srg15AutToPermFun φ⁻¹
  left_inv i := by rw [← srg15AutToPermFun_mul, inv_mul_cancel, srg15AutToPermFun_id]
  right_inv i := by rw [← srg15AutToPermFun_mul, mul_inv_cancel, srg15AutToPermFun_id]

private lemma leftInv_srg15AutToPerm (φ : srg15Graph ≃g srg15Graph) :
    permToSrg15Aut (srg15AutToPerm φ) = φ := by
  refine RelIso.ext fun x ↦ ?_
  apply eq_of_forall_mem_ovoid_iff
  intro k
  change permPoint (srg15AutToPerm φ) x ∈ symplecticW2Ovoid k ↔ φ x ∈ symplecticW2Ovoid k
  rw [mem_ovoid_permPoint_iff]
  let j := (srg15AutToPerm φ)⁻¹ k
  change x ∈ symplecticW2Ovoid j ↔ φ x ∈ symplecticW2Ovoid k
  have hk : k = srg15AutToPermFun φ j := (Equiv.apply_symm_apply (srg15AutToPerm φ) k).symm
  rw [hk, ← symplecticW2Ovoid_map_srg15Aut φ j, Finset.mem_map_equiv]
  change x ∈ symplecticW2Ovoid j ↔ φ.symm (φ x) ∈ symplecticW2Ovoid j
  rw [φ.symm_apply_apply]

private lemma rightInv_srg15AutToPerm (σ : Equiv.Perm (Fin 6)) :
    srg15AutToPerm (permToSrg15Aut σ) = σ := by
  refine Equiv.ext fun i ↦ ?_
  apply symplecticW2Ovoid_injective
  rw [show (srg15AutToPerm (permToSrg15Aut σ)) i = srg15AutToPermFun (permToSrg15Aut σ) i from rfl,
    ← symplecticW2Ovoid_map_srg15Aut]
  ext x
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨y, hy, rfl⟩
    change permPoint σ y ∈ symplecticW2Ovoid (σ i)
    rw [mem_ovoid_permPoint_iff]
    change y ∈ symplecticW2Ovoid (σ.symm (σ i))
    rwa [σ.symm_apply_apply]
  · intro hx
    refine ⟨permPoint σ⁻¹ x, ?_, ?_⟩
    · rwa [mem_ovoid_permPoint_iff, inv_inv]
    · change permPoint σ (permPoint σ⁻¹ x) = x
      rw [← permPoint_mul, mul_inv_cancel, permPoint_one]

/-- The automorphism group of `srg15Graph` (`srg(15, 8, 4, 4)`) is isomorphic to `S₆`. -/
noncomputable def srg15GraphAutEquivPerm6 :
    (srg15Graph ≃g srg15Graph) ≃* Equiv.Perm (Fin 6) where
  toFun := srg15AutToPerm
  invFun := permToSrg15Aut
  left_inv := leftInv_srg15AutToPerm
  right_inv := rightInv_srg15AutToPerm
  map_mul' φ ψ := Equiv.ext (srg15AutToPermFun_mul φ ψ)

/-- Graph automorphisms of a finite simple graph and its complement are canonically isomorphic. -/
def complAutMulEquiv {V : Type*} (G : SimpleGraph V) : (G ≃g G) ≃* (Gᶜ ≃g Gᶜ) where
  toFun φ :=
    { toEquiv := φ.toEquiv
      map_rel_iff' := fun {a b} ↦ by
        simp [SimpleGraph.compl_adj, φ.injective.eq_iff, φ.map_rel_iff] }
  invFun ψ :=
    { toEquiv := ψ.toEquiv
      map_rel_iff' := fun {a b} ↦ by
        by_cases hab : a = b
        · subst hab; simp
        · have h := ψ.map_rel_iff (a := a) (b := b)
          simp only [SimpleGraph.compl_adj, ψ.injective.ne_iff] at h
          tauto }
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_mul' _ _ := by ext; rfl

/-- The automorphism group of the collinearity graph `srg(15, 6, 1, 3)` of `W(2)` (`GQ(2, 2)`) is
isomorphic to `S₆`. -/
noncomputable def symplecticW2CollinearityAutEquivPerm6 :
    (collinearityGraph symplecticW2Lines ≃g collinearityGraph symplecticW2Lines) ≃*
      Equiv.Perm (Fin 6) :=
  (srg15Graph_def ▸ complAutMulEquiv (collinearityGraph symplecticW2Lines)).trans
    srg15GraphAutEquivPerm6

/-- An incidence automorphism of `W(2)` (`GQ(2, 2)`), consisting of permutations of points and
lines preserving point-line incidence. -/
@[ext]
structure SymplecticW2Aut where
  /-- Point permutation of `W(2)`. -/
  pointEquiv : Fin 15 ≃ Fin 15
  /-- Line permutation of `W(2)`. -/
  lineEquiv : Fin 15 ≃ Fin 15
  /-- Incidence preservation `pointEquiv x ∈ symplecticW2Lines (lineEquiv l) ↔ ...`. -/
  map_mem_iff : ∀ (x l : Fin 15),
    pointEquiv x ∈ symplecticW2Lines (lineEquiv l) ↔ x ∈ symplecticW2Lines l

/-- Group structure on incidence automorphisms of `W(2)` (`GQ(2, 2)`). -/
instance instGroupSymplecticW2Aut : Group SymplecticW2Aut where
  one := ⟨1, 1, fun _ _ ↦ Iff.rfl⟩
  mul α β :=
    ⟨α.pointEquiv * β.pointEquiv, α.lineEquiv * β.lineEquiv,
      fun x l ↦ (α.map_mem_iff (β.pointEquiv x) (β.lineEquiv l)).trans (β.map_mem_iff x l)⟩
  inv α :=
    ⟨α.pointEquiv⁻¹, α.lineEquiv⁻¹, fun x l ↦ by
      simpa using (α.map_mem_iff (α.pointEquiv⁻¹ x) (α.lineEquiv⁻¹ l)).symm⟩
  mul_assoc _ _ _ := SymplecticW2Aut.ext (Equiv.ext fun _ ↦ rfl) (Equiv.ext fun _ ↦ rfl)
  one_mul _ := SymplecticW2Aut.ext (Equiv.ext fun _ ↦ rfl) (Equiv.ext fun _ ↦ rfl)
  mul_one _ := SymplecticW2Aut.ext (Equiv.ext fun _ ↦ rfl) (Equiv.ext fun _ ↦ rfl)
  inv_mul_cancel α := SymplecticW2Aut.ext (inv_mul_cancel α.pointEquiv) (inv_mul_cancel α.lineEquiv)

private lemma lines_inj : Function.Injective symplecticW2Lines :=
  IsGeneralizedQuadrangle.lines_injective_of_pos (blocks := symplecticW2Lines) (s := 2) (t := 2)
    (by decide)

private lemma maximal_map_srg15Aut (φ : srg15Graph ≃g srg15Graph) (l : Fin 15) :
    ∃ l' : Fin 15, (symplecticW2Lines l).map φ.toEquiv.toEmbedding = symplecticW2Lines l' := by
  have hmax := (maximal_isIndepSet_srg15Graph (symplecticW2Lines l : Set (Fin 15))).mpr ⟨l, rfl⟩
  rw [SimpleGraph.isMaximalIndepSet_iff] at hmax
  let S' : Finset (Fin 15) := (symplecticW2Lines l).map φ.toEquiv.toEmbedding
  have hS'_ind : srg15Graph.IsIndepSet (S' : Set (Fin 15)) := by
    intro u hu v hv huv hadj
    rcases Finset.mem_coe.mp hu |> Finset.mem_map.mp with ⟨a, ha, rfl⟩
    rcases Finset.mem_coe.mp hv |> Finset.mem_map.mp with ⟨b, hb, rfl⟩
    exact hmax.1 ha hb (fun h ↦ huv (congrArg φ h)) (φ.map_rel_iff.mp hadj)
  have hS'_max : Maximal srg15Graph.IsIndepSet (S' : Set (Fin 15)) := by
    rw [SimpleGraph.isMaximalIndepSet_iff]
    refine ⟨hS'_ind, fun T hT hsub x hxT ↦ ?_⟩
    let Tpre : Set (Fin 15) := φ.symm '' T
    have hTpre : srg15Graph.IsIndepSet Tpre := by
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne hadj
      exact hT hu hv (fun h ↦ hne (congrArg φ.symm h))
        (by simpa using (φ.symm.map_rel_iff (a := u) (b := v)).mp hadj)
    have hsub_pre : (symplecticW2Lines l : Set (Fin 15)) ⊆ Tpre := fun a ha ↦
      ⟨φ a, hsub (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨a, ha, rfl⟩)), φ.symm_apply_apply a⟩
    have hx_pre : φ.symm x ∈ (symplecticW2Lines l : Set (Fin 15)) :=
      hmax.2 Tpre hTpre hsub_pre ⟨x, hxT, rfl⟩
    exact Finset.mem_coe.mpr <| Finset.mem_map.mpr
      ⟨φ.symm x, hx_pre, φ.apply_symm_apply x⟩
  obtain ⟨l', hl'⟩ := (maximal_isIndepSet_srg15Graph (S' : Set (Fin 15))).mp hS'_max
  exact ⟨l', Finset.coe_inj.mp hl'⟩

private noncomputable def srg15AutLineFun (φ : srg15Graph ≃g srg15Graph) (l : Fin 15) : Fin 15 :=
  (maximal_map_srg15Aut φ l).choose

private lemma symplecticW2Lines_map_srg15Aut (φ : srg15Graph ≃g srg15Graph) (l : Fin 15) :
    (symplecticW2Lines l).map φ.toEquiv.toEmbedding = symplecticW2Lines (srg15AutLineFun φ l) :=
  (maximal_map_srg15Aut φ l).choose_spec

private lemma srg15AutLineFun_id (l : Fin 15) : srg15AutLineFun 1 l = l :=
  lines_inj <| by rw [← symplecticW2Lines_map_srg15Aut 1 l, toEquiv_one]; simp

private lemma srg15AutLineFun_mul (φ ψ : srg15Graph ≃g srg15Graph) (l : Fin 15) :
    srg15AutLineFun (φ * ψ) l = srg15AutLineFun φ (srg15AutLineFun ψ l) :=
  lines_inj <| by
    rw [← symplecticW2Lines_map_srg15Aut (φ * ψ) l, ← symplecticW2Lines_map_srg15Aut φ,
      ← symplecticW2Lines_map_srg15Aut ψ, toEquiv_mul, Finset.map_map]
    rfl

private noncomputable def srg15AutToW2Aut (φ : srg15Graph ≃g srg15Graph) : SymplecticW2Aut where
  pointEquiv := φ.toEquiv
  lineEquiv :=
    { toFun := srg15AutLineFun φ
      invFun := srg15AutLineFun φ⁻¹
      left_inv := fun l ↦ by rw [← srg15AutLineFun_mul, inv_mul_cancel, srg15AutLineFun_id]
      right_inv := fun l ↦ by rw [← srg15AutLineFun_mul, mul_inv_cancel, srg15AutLineFun_id] }
  map_mem_iff x l := by
    change φ x ∈ symplecticW2Lines (srg15AutLineFun φ l) ↔ x ∈ symplecticW2Lines l
    rw [← symplecticW2Lines_map_srg15Aut φ l, Finset.mem_map_equiv]
    change φ.symm (φ x) ∈ symplecticW2Lines l ↔ x ∈ symplecticW2Lines l
    rw [φ.symm_apply_apply]

private def w2AutToSrg15Aut (α : SymplecticW2Aut) : srg15Graph ≃g srg15Graph where
  toEquiv := α.pointEquiv
  map_rel_iff' := fun {x y} ↦ by
    simp only [srg15Graph_adj, ne_eq, α.pointEquiv.injective.eq_iff, collinear_iff]
    refine and_congr_right fun _ ↦ not_congr ?_
    constructor
    · rintro ⟨l', hx, hy⟩
      refine ⟨α.lineEquiv.symm l', ?_, ?_⟩
      · exact (α.map_mem_iff x (α.lineEquiv.symm l')).mp (by simpa using hx)
      · exact (α.map_mem_iff y (α.lineEquiv.symm l')).mp (by simpa using hy)
    · rintro ⟨l, hx, hy⟩
      exact ⟨α.lineEquiv l, (α.map_mem_iff x l).mpr hx, (α.map_mem_iff y l).mpr hy⟩

/-- The incidence automorphism group of `W(2)` (`GQ(2, 2)`) is isomorphic to the symmetric group
`Equiv.Perm (Fin 6)` (`S₆`). -/
noncomputable def symplecticW2AutEquivPerm6 : SymplecticW2Aut ≃* Equiv.Perm (Fin 6) :=
  (MulEquiv.mk
    (Equiv.mk w2AutToSrg15Aut srg15AutToW2Aut
      (fun α ↦ SymplecticW2Aut.ext (Equiv.ext fun _ ↦ rfl) (Equiv.ext fun x ↦ lines_inj <| by
        ext y
        change y ∈ symplecticW2Lines (srg15AutLineFun (w2AutToSrg15Aut α) x) ↔
          y ∈ symplecticW2Lines (α.lineEquiv x)
        rw [← symplecticW2Lines_map_srg15Aut]
        obtain ⟨z, rfl⟩ := α.pointEquiv.surjective y
        rw [α.map_mem_iff z x]
        simp [w2AutToSrg15Aut]))
      (fun _ ↦ RelIso.ext fun _ ↦ rfl))
    (fun _ _ ↦ RelIso.ext fun _ ↦ rfl)).trans srg15GraphAutEquivPerm6

end SymplecticAutomorphisms

end Papers.arxiv_2012_03933
