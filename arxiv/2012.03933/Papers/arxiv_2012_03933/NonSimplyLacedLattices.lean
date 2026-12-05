module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Nasmith, "An Exceptional
   Combinatorial Sequence and Standard Model Particles", arXiv:2012.03933,
   https://arxiv.org/abs/2012.03933. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_03933.LineSystems
public import Papers.arxiv_2012_03933.ProjectiveLines
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.Dynkin
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.Roots
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeA.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeD.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Unit
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.B.Datum
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.C.Datum
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.F4.Basic
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.G2.Basic

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Non-Simply-Laced Root Systems from Simply-Laced Root Lattices (Remark 2.3)

Formalizes Remark 2.3 of Section 2 of Benjamin Nasmith's *An Exceptional Combinatorial Sequence
and Standard Model Particles* (`arXiv:2012.03933`): recovering the four non-simply-laced root
system families (`Bₙ` for `2 ≤ n`, `Cₙ` for `3 ≤ n`, `G₂`, `F₄`) from the first two nonzero
shells of simply-laced root lattices (`unitLattice`, `checkerboardLattice`, `(DynkinType.A 2)`
`rootLattice`, `checkerboardLattice 4`) and matching `TauCeti.DynkinType`'s simply connected
root data, under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2012_03933

open scoped LinearAlgebra.Projectivization InnerProductSpace
open Projectivization (mk)
open TauCeti TauCeti.IntegralLattice TauCeti.DynkinType

/-! ### 1. Star-Closed Line Systems (`A₁ⁿ`, `A₂`) and Lattice Coordinate Bridges -/

/-- Embed an integer vector `z : Fin n → ℤ` into `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def intToEuc {n : ℕ} (z : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ (z i : ℝ))
@[simp] theorem intToEuc_apply {n : ℕ} (z : Fin n → ℤ) (i : Fin n) :
    intToEuc z i = (z i : ℝ) := by dsimp [intToEuc]
theorem intToEuc_inner {n : ℕ} (u v : Fin n → ℤ) :
    ⟪intToEuc u, intToEuc v⟫_ℝ = ((u ⬝ᵥ v : ℤ) : ℝ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [intToEuc_apply, star_trivial, dotProduct, Int.cast_sum, Int.cast_mul, mul_comm]
theorem intToEuc_norm_sq {n : ℕ} (z : Fin n → ℤ) : ‖intToEuc z‖ ^ 2 = ((z ⬝ᵥ z : ℤ) : ℝ) := by
  rw [pow_two, ← real_inner_self_eq_norm_mul_norm, intToEuc_inner]
theorem intToEuc_ne_zero {n : ℕ} {z : Fin n → ℤ} (hz : z ⬝ᵥ z ≠ 0) : intToEuc z ≠ 0 :=
  fun h ↦ hz (by have hs := intToEuc_norm_sq z; rw [h, _root_.norm_zero] at hs
                 exact_mod_cast (by simpa using hs.symm : ((z ⬝ᵥ z : ℤ) : ℝ) = 0))
private def sVec {n : ℕ} (i : Fin n) (s : Bool) : Fin n → ℤ :=
  (if s then (-1 : ℤ) else 1) • Pi.single i 1
private lemma sVec_apply {n : ℕ} (i k : Fin n) (s : Bool) :
    sVec i s k = if k = i then (if s then -1 else 1) else 0 := by
  simp only [sVec, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  by_cases hki : k = i <;> cases s <;> simp [hki]
private lemma sVec_neg {n : ℕ} (i : Fin n) (s : Bool) : -sVec i s = sVec i (!s) := by
  ext k; simp only [Pi.neg_apply, sVec_apply]; by_cases hki : k = i <;> cases s <;> simp [hki]
private lemma sVec_dot_self {n : ℕ} (i : Fin n) (s : Bool) : sVec i s ⬝ᵥ sVec i s = 1 := by
  simp only [dotProduct, sVec_apply]
  rw [Finset.sum_eq_single i (fun _ _ hj ↦ by simp [hj]) (by simp)]; cases s <;> simp
private lemma sVec_dot_ne {n : ℕ} {a b : Fin n} (hab : a ≠ b) (u v : Bool) :
    sVec a u ⬝ᵥ sVec b v = 0 := Finset.sum_eq_zero fun k _ ↦ by
  by_cases hka : k = a <;> by_cases hkb : k = b <;> simp [sVec_apply, hka, hkb, hab, hab.symm]
private lemma single_dot_single {n : ℕ} (i : Fin n) :
    ((Pi.single i (1 : ℤ) : Fin n → ℤ) ⬝ᵥ Pi.single i 1) = 1 := by
  simp [dotProduct, Pi.single_apply]
private lemma sVec_inj {n : ℕ} : Function.Injective fun p : Fin n × Bool ↦ sVec p.1 p.2 := by
  rintro ⟨i, s⟩ ⟨j, t⟩ h; have hi := congrFun h i; simp only [sVec_apply, ↓reduceIte] at hi
  by_cases hij : i = j
  · subst hij; cases s <;> cases t <;> first | rfl | (exfalso; norm_num at hi)
  · cases s <;> simp [hij] at hi
private lemma sVec_pair_inj {n : ℕ} :
    Function.Injective fun q : {p : Fin n × Fin n // p.1 < p.2} × Bool × Bool ↦
      sVec q.1.1.1 q.2.1 + sVec q.1.1.2 q.2.2 := by
  have hnz : ∀ {a b : Fin n}, a < b → ∀ (u₁ u₂ : Bool) (k : Fin n),
      (sVec a u₁ + sVec b u₂) k ≠ 0 ↔ k = a ∨ k = b := fun {a b} hab u₁ u₂ k ↦ by
    simp only [Pi.add_apply, sVec_apply]; by_cases ha : k = a <;> by_cases hb : k = b <;>
      cases u₁ <;> cases u₂ <;> simp [ha, hb, hab.ne, hab.ne']
  rintro ⟨⟨⟨i, j⟩, hij⟩, s₁, s₂⟩ ⟨⟨⟨i', j'⟩, hij'⟩, t₁, t₂⟩ h; dsimp only at h
  have hsupp : ({i, j} : Set (Fin n)) = {i', j'} := by
    ext k; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [← hnz hij s₁ s₂ k, ← hnz hij' t₁ t₂ k, h]
  rcases Set.pair_eq_pair_iff.mp hsupp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hi := congrFun h i; have hj := congrFun h j
    simp only [Pi.add_apply, sVec_apply, ↓reduceIte, hij.ne, hij.ne'] at hi hj
    cases s₁ <;> cases t₁ <;> cases s₂ <;> cases t₂ <;> simp_all
  · exact absurd hij hij'.asymm

/-- The `A₁ⁿ` star-closed line system of `n` mutually orthogonal coordinate lines in `ℝⁿ`. -/
noncomputable def orthBasisLines (n : ℕ) : Finset (ℙ ℝ (EuclideanSpace ℝ (Fin n))) :=
  let _ := Classical.decEq (ℙ ℝ (EuclideanSpace ℝ (Fin n)))
  Finset.univ.image fun i : Fin n ↦
    mk ℝ (intToEuc (Pi.single i 1)) (intToEuc_ne_zero (by rw [single_dot_single]; decide))
@[simp] theorem mem_orthBasisLines_iff {n : ℕ} (l : ℙ ℝ (EuclideanSpace ℝ (Fin n))) :
    l ∈ orthBasisLines n ↔ ∃ i : Fin n, mk ℝ (intToEuc (Pi.single i 1))
      (intToEuc_ne_zero (by rw [single_dot_single]; decide)) = l := by
  classical simp [orthBasisLines]
theorem orthBasisLines_card (n : ℕ) : (orthBasisLines n).card = n := by
  classical refine (Finset.card_image_of_injective _ fun i j h ↦ ?_).trans (Finset.card_fin n)
  by_contra hij
  have hn : ∀ k : Fin n, ‖intToEuc (Pi.single k 1)‖ = 1 := fun k ↦ by
    have hsq := intToEuc_norm_sq (Pi.single k 1); rw [single_dot_single, Int.cast_one] at hsq
    nlinarith [norm_nonneg (intToEuc (Pi.single k 1))]
  have hc := (lineCosine_eq_one_iff _ _).mpr h
  rw [lineCosine_eq_abs_inner_of_unit (hn i) (hn j), intToEuc_inner, dotProduct_single,
    Pi.single_eq_of_ne (Ne.symm hij)] at hc; norm_num at hc
theorem orthBasisLines_pairwise_orthogonal {n : ℕ} {l₁ l₂ : ℙ ℝ (EuclideanSpace ℝ (Fin n))}
    (h₁ : l₁ ∈ orthBasisLines n) (h₂ : l₂ ∈ orthBasisLines n) (hne : l₁ ≠ l₂) :
    LineOrthogonal l₁ l₂ := by
  obtain ⟨i, rfl⟩ := (mem_orthBasisLines_iff _).mp h₁
  obtain ⟨j, rfl⟩ := (mem_orthBasisLines_iff _).mp h₂
  have hij : i ≠ j := fun h ↦ by subst h; exact hne rfl
  rw [lineOrthogonal_mk, intToEuc_inner, dotProduct_single, Pi.single_eq_of_ne (Ne.symm hij)]; simp
theorem orthBasisLines_isStarClosed (n : ℕ) : IsStarClosed (orthBasisLines n) := by
  classical
  refine (isStarClosed_iff _).mpr ⟨(isLineSystem_iff _).mpr fun l₁ h₁ l₂ h₂ hne ↦
      Or.inl ((lineOrthogonal_iff _ _).mp (orthBasisLines_pairwise_orthogonal h₁ h₂ hne)),
    fun l₁ h₁ l₂ h₂ _ hne hcos _ ↦ ?_⟩
  rw [(lineOrthogonal_iff _ _).mp (orthBasisLines_pairwise_orthogonal h₁ h₂ hne)] at hcos
  norm_num at hcos
private lemma mk_smul_sVec_eq {n : ℕ} (i : Fin n) (s : Bool) {c : ℤ} (hc : c ≠ 0) :
    ∃ (h : intToEuc (c • sVec i s) ≠ 0), mk ℝ (intToEuc (c • sVec i s)) h =
      mk ℝ (intToEuc (Pi.single i 1)) (intToEuc_ne_zero (by rw [single_dot_single]; decide)) := by
  have hdot : (c • sVec i s) ⬝ᵥ (c • sVec i s) = c * c := by
    rw [smul_dotProduct, dotProduct_smul, sVec_dot_self, smul_eq_mul, smul_eq_mul, mul_one]
  have heq : intToEuc (c • sVec i s) =
      (if s then -(c : ℝ) else (c : ℝ)) • intToEuc (Pi.single i 1) := by
    ext k; simp only [intToEuc_apply, Pi.smul_apply, smul_eq_mul, sVec_apply, Pi.single_apply,
      PiLp.smul_apply]; by_cases hki : k = i <;> cases s <;> simp [hki]
  refine ⟨intToEuc_ne_zero (hdot ▸ mul_ne_zero hc hc), ?_⟩
  simp_rw [heq]; exact (mk_eq_iff_mem_submodule _ _).mpr
    (Submodule.smul_mem _ _ ((mk_eq_iff_mem_submodule _ _).mp rfl))
/-- The `A₂` star-closed line system `hexagonLines` is star-closed. -/
theorem hexagonLines_isStarClosed : IsStarClosed hexagonLines := by
  classical
  refine (isStarClosed_iff _).mpr ⟨hexagonLines_isStar.isLineSystem,
    fun l₁ hl₁ l₂ hl₂ l₃ hne hcos hS ↦ ?_⟩
  have hl₂' : l₂ ∈ hexagonLines.erase l₁ := Finset.mem_erase.mpr ⟨hne.symm, hl₂⟩
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (by
    rw [Finset.card_erase_of_mem hl₂', Finset.card_erase_of_mem hl₁, hexagonLines_card])
  have hset : ({l₁, l₂, c} : Finset _) = hexagonLines := by
    change insert l₁ (insert l₂ {c}) = hexagonLines
    rw [← hc, Finset.insert_erase hl₂', Finset.insert_erase hl₁]
  have hcmem : c ∈ hexagonLines := (Finset.erase_subset _ _).trans
    (Finset.erase_subset _ _) (hc ▸ Finset.mem_singleton_self c)
  rwa [(existsUnique_starThird hne hcos).unique hS (hset ▸ hexagonLines_isStar)]

/-- Generic `ℤ`-linear isomorphism `Fin n → ℤ ≃ₗ[ℤ] L` for standard-coordinate lattices. -/
noncomputable def intCoordEquiv {n : ℕ} (L : IntegralLattice (Fin n → ℚ))
    (hL : ∀ x, x ∈ L.carrier ↔ ∀ i, ∃ z : ℤ, (z : ℚ) = x i) : (Fin n → ℤ) ≃ₗ[ℤ] L where
  toFun z := ⟨fun i ↦ (z i : ℚ), (hL _).mpr fun i ↦ ⟨z i, rfl⟩⟩
  invFun x i := ((hL x.1).mp x.2 i).choose
  map_add' _ _ := Subtype.ext (funext fun _ ↦ by simp)
  map_smul' _ _ := Subtype.ext (funext fun _ ↦ by simp)
  left_inv z := funext fun i ↦ Int.cast_injective (α := ℚ)
    ((hL _).mp ((hL _).mpr fun j ↦ ⟨z j, rfl⟩) i).choose_spec
  right_inv x := Subtype.ext (funext fun i ↦ ((hL x.1).mp x.2 i).choose_spec)
@[simp] theorem intCoordEquiv_apply {n : ℕ} (L : IntegralLattice (Fin n → ℚ))
    (hL : ∀ x, x ∈ L.carrier ↔ ∀ i, ∃ z : ℤ, (z : ℚ) = x i) (z : Fin n → ℤ) (i : Fin n) :
    ((intCoordEquiv L hL z : L) : Fin n → ℚ) i = (z i : ℚ) := by dsimp [intCoordEquiv]
@[simp] theorem intCoordEquiv_symm_apply_cast {n : ℕ} (L : IntegralLattice (Fin n → ℚ))
    (hL : ∀ x, x ∈ L.carrier ↔ ∀ i, ∃ z : ℤ, (z : ℚ) = x i) (x : L) (i : Fin n) :
    (((intCoordEquiv L hL).symm x i : ℤ) : ℚ) = (x : Fin n → ℚ) i := by
  simpa only [intCoordEquiv_apply] using
    congrArg (fun y : L ↦ (y : Fin n → ℚ) i) ((intCoordEquiv L hL).apply_symm_apply x)
/-- Canonical `ℤ`-linear isomorphism between `Fin n → ℤ` and `unitLattice (Fin n)`. -/
noncomputable abbrev unitIntEquiv (n : ℕ) : (Fin n → ℤ) ≃ₗ[ℤ] unitLattice (Fin n) :=
  intCoordEquiv (unitLattice (Fin n)) (mem_unitLattice_carrier_iff (Fin n))
private lemma unitIntEquiv_symm_apply_cast {n : ℕ} (x : unitLattice (Fin n)) (i : Fin n) :
    (((unitIntEquiv n).symm x i : ℤ) : ℚ) = (x : Fin n → ℚ) i :=
  intCoordEquiv_symm_apply_cast (unitLattice (Fin n)) (mem_unitLattice_carrier_iff (Fin n)) x i
theorem unitLattice_norm_unitIntEquiv (n : ℕ) (z : Fin n → ℤ) :
    (unitLattice (Fin n)).norm (unitIntEquiv n z) = ((z ⬝ᵥ z : ℤ) : ℚ) := by
  simp only [unitLattice_norm_apply, intCoordEquiv_apply, dotProduct, Int.cast_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
@[simp] theorem unitLattice_integralNorm_unitIntEquiv (n : ℕ) (z : Fin n → ℤ) :
    (unitLattice (Fin n)).integralNorm (unitIntEquiv n z) = z ⬝ᵥ z := by
  exact_mod_cast
    ((unitLattice (Fin n)).integralNorm_cast (unitIntEquiv n z)).trans
      (unitLattice_norm_unitIntEquiv n z)
@[simp] theorem unitLattice_integralForm_unitIntEquiv (n : ℕ) (u v : Fin n → ℤ) :
    (unitLattice (Fin n)).integralForm (unitIntEquiv n u) (unitIntEquiv n v) = u ⬝ᵥ v := by
  refine Int.cast_injective (α := ℚ) ?_; rw [(unitLattice (Fin n)).integralForm_cast]
  simp only [unitLattice_form_apply, intCoordEquiv_apply, dotProduct, Int.cast_sum, Int.cast_mul]

/-- Canonical `ℤ`-linear embedding `checkerboardLattice n →ₗ[ℤ] unitLattice (Fin n)`. -/
noncomputable def checkerboardToUnit (n : ℕ) : checkerboardLattice n →ₗ[ℤ] unitLattice (Fin n) where
  toFun y := ⟨y.1, checkerboardCarrier_le_unitLattice_carrier n
    (checkerboardLattice_carrier n ▸ y.2)⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl
@[simp] theorem checkerboardToUnit_apply (n : ℕ) (y : checkerboardLattice n) (i : Fin n) :
    ((checkerboardToUnit n y : unitLattice (Fin n)) : Fin n → ℚ) i = (y : Fin n → ℚ) i := by
  dsimp [checkerboardToUnit]
theorem checkerboardToUnit_injective (n : ℕ) : Function.Injective (checkerboardToUnit n) :=
  fun _ _ h ↦ Subtype.ext (funext fun i ↦ (checkerboardToUnit_apply n _ i).symm.trans
    ((congrArg (fun u : unitLattice (Fin n) ↦ (u : Fin n → ℚ) i) h).trans
      (checkerboardToUnit_apply n _ i)))
private lemma mem_checkerboard {n : ℕ} {z : Fin n → ℤ} (hz : Even (∑ i, z i)) :
    (fun i ↦ (z i : ℚ)) ∈ (checkerboardLattice n).carrier :=
  (mem_checkerboardLattice_carrier_iff _).mpr
    ⟨fun i ↦ ⟨z i, rfl⟩, let ⟨m, hm⟩ := hz; ⟨m, by rw [← Int.cast_sum, hm]; push_cast; ring⟩⟩
private lemma even_sum_checkerboard {n : ℕ} (y : checkerboardLattice n) :
    Even (∑ i, (unitIntEquiv n).symm (checkerboardToUnit n y) i) := by
  obtain ⟨m, hm⟩ := ((mem_checkerboardLattice_carrier_iff y.1).mp y.2).2
  refine ⟨m, Int.cast_injective (α := ℚ) ?_⟩; rw [Int.cast_sum, Int.cast_add, ← two_mul, ← hm]
  exact Finset.sum_congr rfl fun i _ ↦ unitIntEquiv_symm_apply_cast (checkerboardToUnit n y) i
private lemma symm_checkerboard_mk {n : ℕ} {z : Fin n → ℤ} (hz : Even (∑ i, z i)) :
    (unitIntEquiv n).symm (checkerboardToUnit n ⟨fun i ↦ (z i : ℚ), mem_checkerboard hz⟩) = z :=
  (unitIntEquiv n).symm_apply_eq.mpr (Subtype.ext rfl)
@[simp] private lemma checkerboard_norm_eq {n : ℕ} (y : checkerboardLattice n) :
    (checkerboardLattice n).norm y = (unitLattice (Fin n)).norm (checkerboardToUnit n y) := by
  rw [IntegralLattice.norm_apply, checkerboardLattice_form_eq_unitLattice_form,
    IntegralLattice.norm_apply]; rfl

/-- Canonical equivalence `P.Equiv (P.map e f g)` for transported `RootDatum` structures. -/
def mapEquiv {ι ι₂ M M₂ N N₂ : Type*} [AddCommGroup M] [Module ℤ M] [AddCommGroup N] [Module ℤ N]
    [AddCommGroup M₂] [Module ℤ M₂] [AddCommGroup N₂] [Module ℤ N₂] (P : RootPairing ι ℤ M N)
    (e : ι ≃ ι₂) (f : M ≃ₗ[ℤ] M₂) (g : N ≃ₗ[ℤ] N₂) : P.Equiv (P.map e f g) where
  weightMap := f; coweightMap := g.symm; indexEquiv := e
  weight_coweight_transpose := by ext y m; simp [RootPairing.map]
  root_weightMap := by ext i; simp [RootPairing.map]
  coroot_coweightMap := by ext i; simp [RootPairing.map]
  bijective_weightMap := f.bijective; bijective_coweightMap := g.symm.bijective
private lemma repNum_eq_card {α β : Type*} [Fintype α] [AddCommGroup β] [Module ℚ β]
    (L : IntegralLattice β) (q : ℚ) (f : α → L.vectorsOfNorm q) (hf : Function.Bijective f) :
    L.representationNumber q = Fintype.card α := by
  rw [representationNumber_def, ← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective f hf),
    Nat.card_eq_fintype_card]
private lemma ncard_union_shells {β : Type*} [AddCommGroup β] [Module ℚ β] {L : IntegralLattice β}
    (hL : L.IsPosDef) {q₁ q₂ : ℚ} (hq : q₁ ≠ q₂) :
    (L.vectorsOfNorm q₁ ∪ L.vectorsOfNorm q₂).ncard =
      L.representationNumber q₁ + L.representationNumber q₂ := by
  have hd : Disjoint (L.vectorsOfNorm q₁) (L.vectorsOfNorm q₂) := Set.disjoint_left.mpr
    fun _ h1 h2 ↦ hq (by rw [mem_vectorsOfNorm] at h1 h2; exact h1.symm.trans h2)
  rw [Set.ncard_union_eq hd (hL.finite_vectorsOfNorm q₁) (hL.finite_vectorsOfNorm q₂),
    ← representationNumber_def, ← representationNumber_def]
private noncomputable def imageEquiv {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {S : Set α} {T : Set β} (hST : f '' S = T) : S ≃ T :=
  (Equiv.Set.imageOfInjOn f S hf.injOn).trans (Equiv.subtypeEquivRight (Set.ext_iff.mp hST))

private lemma dot_le_two_coords {n : ℕ} {z : Fin n → ℤ} (hz : z ⬝ᵥ z ≤ 2) :
    (∀ i, z i = 0 ∨ z i = 1 ∨ z i = -1) ∧
      z ⬝ᵥ z = ((Finset.univ.filter fun i : Fin n ↦ z i ≠ 0).card : ℤ) := by
  have hc : ∀ i, z i = 0 ∨ z i = 1 ∨ z i = -1 := fun i ↦ by
    have h1 : z i ^ 2 ≤ 2 := (Finset.single_le_sum (fun j _ ↦ sq_nonneg (z j))
      (Finset.mem_univ i)).trans (by simpa [dotProduct, sq] using hz)
    have : -1 ≤ z i := by nlinarith
    have : z i ≤ 1 := by nlinarith;
    omega
  refine ⟨hc, ?_⟩; rw [Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rcases hc i with h | h | h <;> simp [h]
private lemma mem_supp_ne_zero {n : ℕ} {z : Fin n → ℤ} {s : Finset (Fin n)}
    (hs : Finset.univ.filter (fun i : Fin n ↦ z i ≠ 0) = s) {i : Fin n} (hi : i ∈ s) :
    z i ≠ 0 := by rw [← hs, Finset.mem_filter] at hi; exact hi.2
private lemma eq_zero_of_notMem_supp {n : ℕ} {z : Fin n → ℤ} {s : Finset (Fin n)}
    (hs : Finset.univ.filter (fun i : Fin n ↦ z i ≠ 0) = s) {k : Fin n} (hk : k ∉ s) :
    z k = 0 := by_contra fun h ↦ hk (hs ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
private lemma dotProduct_self_eq_one_iff {n : ℕ} {z : Fin n → ℤ} :
    z ⬝ᵥ z = 1 ↔ ∃ (i : Fin n) (s : Bool), z = sVec i s := by
  classical constructor
  · intro hz; obtain ⟨hc, hcard⟩ := dot_le_two_coords (by omega : z ⬝ᵥ z ≤ 2)
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (by exact_mod_cast (hz ▸ hcard).symm :
      (Finset.univ.filter fun i : Fin n ↦ z i ≠ 0).card = 1)
    have hne := mem_supp_ne_zero hi (Finset.mem_singleton_self i)
    refine ⟨i, decide (z i = -1), funext fun j ↦ ?_⟩; rw [sVec_apply]
    rcases eq_or_ne j i with rfl | hji
    · rcases (hc j).resolve_left hne with h | h <;> simp [h]
    · simp [hji, eq_zero_of_notMem_supp hi (Finset.notMem_singleton.mpr hji)]
  · rintro ⟨i, s, rfl⟩; exact sVec_dot_self i s
private lemma dotProduct_self_eq_two_iff {n : ℕ} {z : Fin n → ℤ} :
    z ⬝ᵥ z = 2 ↔ ∃ (p : {p : Fin n × Fin n // p.1 < p.2}) (s₁ s₂ : Bool),
      z = sVec p.1.1 s₁ + sVec p.1.2 s₂ := by
  classical constructor
  · intro hz; obtain ⟨hc, hcard⟩ := dot_le_two_coords (by omega : z ⬝ᵥ z ≤ 2)
    obtain ⟨a, b, hab, hsupp⟩ := Finset.card_eq_two.mp (by exact_mod_cast (hz ▸ hcard).symm :
      (Finset.univ.filter fun i : Fin n ↦ z i ≠ 0).card = 2)
    wlog hij : a < b generalizing a b
    · exact this b a hab.symm (by rw [hsupp]; exact Finset.pair_comm a b)
        ((lt_or_gt_of_ne hab).resolve_left hij)
    have ha := (hc a).resolve_left (mem_supp_ne_zero hsupp (Finset.mem_insert_self a {b}))
    have hb := (hc b).resolve_left
      (mem_supp_ne_zero hsupp (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
    refine ⟨⟨(a, b), hij⟩, decide (z a = -1), decide (z b = -1), funext fun k ↦ ?_⟩
    simp only [Pi.add_apply, sVec_apply]; rcases eq_or_ne k a with rfl | hka
    · rcases ha with h | h <;> simp [h, hij.ne]
    · rcases eq_or_ne k b with rfl | hkb
      · rcases hb with h | h <;> simp [h, hij.ne']
      · simp [hka, hkb, eq_zero_of_notMem_supp hsupp (k := k) (by simp [hka, hkb])]
  · rintro ⟨⟨⟨i, j⟩, hij⟩, s₁, s₂, rfl⟩
    rw [add_dotProduct, dotProduct_add, dotProduct_add, sVec_dot_self, sVec_dot_self,
      sVec_dot_ne hij.ne, sVec_dot_ne hij.ne']; norm_num
private lemma card_lt_pairs (n : ℕ) :
    Fintype.card {p : Fin n × Fin n // p.1 < p.2} = n * (n - 1) / 2 := by
  let e : {p : Fin n × Fin n // p.1 < p.2} ≃ Σ j : Fin n, Fin j.1 :=
    ⟨fun p ↦ ⟨p.1.2, ⟨p.1.1.1, p.2⟩⟩, fun q ↦ ⟨(⟨q.2.1, q.2.2.trans q.1.isLt⟩, q.1), q.2.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_fin, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k), Finset.sum_range_id]
private lemma even_sum_of_dotProduct_self_even {n : ℕ} {z : Fin n → ℤ} (hz : Even (z ⬝ᵥ z)) :
    Even (∑ i, z i) := by
  have hdiff : Even (z ⬝ᵥ z - ∑ i, z i) := by
    simp only [dotProduct, ← Finset.sum_sub_distrib]; refine Finset.even_sum _ fun i _ ↦ ?_
    rcases Int.even_or_odd (z i) with h | h <;> simp [Int.even_sub, Int.even_mul, h]
  rw [show ∑ i, z i = z ⬝ᵥ z - (z ⬝ᵥ z - ∑ i, z i) by ring]; exact hz.sub hdiff

/-- The `2 * n` doubled coordinate vectors `± 2 e_i` inside `checkerboardLattice n`. -/
noncomputable def checkerboardDoubledVec (n : ℕ) (i : Fin n) (s : Bool) : checkerboardLattice n :=
  ⟨fun j ↦ (((2 : ℤ) • sVec i s) j : ℚ), mem_checkerboard ⟨∑ j, sVec i s j, by
    simp [Pi.smul_apply, two_mul, Finset.sum_add_distrib]⟩⟩
@[simp] theorem checkerboardDoubledVec_apply (n : ℕ) (i j : Fin n) (s : Bool) :
    ((checkerboardDoubledVec n i s : checkerboardLattice n) : Fin n → ℚ) j =
      if j = i then (if s then (-2 : ℚ) else 2) else 0 := by
  dsimp [checkerboardDoubledVec]; simp only [sVec_apply]; by_cases hji : j = i <;> cases s <;>
    simp [hji]
/-- The subset `{± 2 e_i | i : Fin n}` inside `(checkerboardLattice n).vectorsOfNorm 4`. -/
noncomputable def checkerboardDoubledBasis (n : ℕ) : Set (checkerboardLattice n) :=
  Set.range fun p : Fin n × Bool ↦ checkerboardDoubledVec n p.1 p.2
theorem checkerboardDoubledBasis_subset_vectorsOfNorm_four (n : ℕ) :
    checkerboardDoubledBasis n ⊆ (checkerboardLattice n).vectorsOfNorm 4 := by
  rintro _ ⟨⟨i, s⟩, rfl⟩; rw [mem_vectorsOfNorm, checkerboard_norm_eq,
    show checkerboardToUnit n (checkerboardDoubledVec n i s) = unitIntEquiv n ((2 : ℤ) • sVec i s)
      from Subtype.ext rfl, unitLattice_norm_unitIntEquiv, smul_dotProduct, dotProduct_smul,
    sVec_dot_self]; norm_num
private lemma checkerboardDoubledVec_inj {n : ℕ} :
    Function.Injective fun p : Fin n × Bool ↦ checkerboardDoubledVec n p.1 p.2 := by
  rintro ⟨i, s⟩ ⟨j, t⟩ h
  have hi := congrArg (fun y : checkerboardLattice n ↦ (y : Fin n → ℚ) i) h
  simp only [checkerboardDoubledVec_apply, ↓reduceIte] at hi
  by_cases hij : i = j
  · subst hij; cases s <;> cases t <;> norm_num at hi; all_goals rfl
  · simp [hij] at hi; cases s <;> norm_num at hi
theorem checkerboardDoubledBasis_ncard (n : ℕ) : (checkerboardDoubledBasis n).ncard = 2 * n := by
  rw [checkerboardDoubledBasis, Set.ncard_range_of_injective checkerboardDoubledVec_inj,
    Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]

/-! ### 2. Type `Bₙ` (`2 ≤ n`) from the `A₁ⁿ` Lattice `unitLattice (Fin n)` -/

theorem unitLattice_vectorsOfNorm_zero (n : ℕ) : (unitLattice (Fin n)).vectorsOfNorm 0 = {0} :=
  vectorsOfNorm_zero_of_anisotropic
    ((unitLattice (Fin n)).norm_def ▸ (isPosDef_unitLattice (Fin n)).anisotropic)
theorem mem_unitLattice_vectorsOfNorm_one_iff {n : ℕ} (x : unitLattice (Fin n)) :
    x ∈ (unitLattice (Fin n)).vectorsOfNorm 1 ↔ ∃ (i : Fin n) (s : Bool),
      (unitIntEquiv n).symm x = (if s then (-1 : ℤ) else 1) • Pi.single i 1 := by
  rw [mem_vectorsOfNorm]
  conv_lhs =>
    rw [← (unitIntEquiv n).apply_symm_apply x, unitLattice_norm_unitIntEquiv]
  rw [← Int.cast_one (R := ℚ), Int.cast_inj, dotProduct_self_eq_one_iff]; rfl
theorem unitLattice_representationNumber_one (n : ℕ) :
    (unitLattice (Fin n)).representationNumber 1 = 2 * n := by
  refine (repNum_eq_card (unitLattice (Fin n)) 1 (fun p : Fin n × Bool ↦
    ⟨unitIntEquiv n (sVec p.1 p.2), (mem_unitLattice_vectorsOfNorm_one_iff _).mpr
      ⟨p.1, p.2, (unitIntEquiv n).symm_apply_apply _⟩⟩)
    ⟨fun _ _ h ↦ sVec_inj ((unitIntEquiv n).injective (congrArg Subtype.val h)), fun x ↦ by
      obtain ⟨i, s, hs⟩ := (mem_unitLattice_vectorsOfNorm_one_iff x.1).mp x.2
      exact ⟨(i, s), Subtype.ext ((unitIntEquiv n).symm_apply_eq.mp hs).symm⟩⟩).trans ?_
  simp [mul_comm]
theorem unitLattice_minimum_eq_one {n : ℕ} (hn : 0 < n) : (unitLattice (Fin n)).minimum = 1 := by
  let x : unitLattice (Fin n) := unitIntEquiv n (sVec ⟨0, hn⟩ false)
  have hx0 : x ≠ 0 := fun h ↦ by
    have := congrArg (fun y : unitLattice (Fin n) ↦ (y : Fin n → ℚ) ⟨0, hn⟩) h
    simp [x, sVec_apply] at this
  have : Nontrivial (unitLattice (Fin n)) := nontrivial_of_ne x 0 hx0
  have hpos := (isPosDef_unitLattice (Fin n)).minimum_pos
  have hle : ((unitLattice (Fin n)).minimum : ℤ) ≤ 1 := by simpa [x, sVec_dot_self] using
    (isPosDef_unitLattice (Fin n)).isPosSemidef.minimum_le_integralNorm hx0
  omega
theorem unitLattice_vectorsOfNorm_one_lines_eq_orthBasisLines (n : ℕ) :
    (∀ x ∈ (unitLattice (Fin n)).vectorsOfNorm 1,
      ∃ (h : intToEuc ((unitIntEquiv n).symm x) ≠ 0), mk ℝ _ h ∈ orthBasisLines n) ∧
    (∀ l ∈ orthBasisLines n, ∃ x ∈ (unitLattice (Fin n)).vectorsOfNorm 1,
      ∃ (h : intToEuc ((unitIntEquiv n).symm x) ≠ 0), mk ℝ _ h = l) := by
  refine ⟨fun x hx ↦ ?_, fun l hl ↦ ?_⟩
  · obtain ⟨i, s, hs⟩ := (mem_unitLattice_vectorsOfNorm_one_iff x).mp hx
    obtain ⟨h, heq⟩ := mk_smul_sVec_eq i s (one_ne_zero (α := ℤ))
    have hs' : (unitIntEquiv n).symm x = (1 : ℤ) • sVec i s := by simpa [sVec] using hs
    rw [hs']; exact ⟨h, heq ▸ (mem_orthBasisLines_iff _).mpr ⟨i, rfl⟩⟩
  · obtain ⟨i, rfl⟩ := (mem_orthBasisLines_iff _).mp hl
    refine ⟨unitIntEquiv n (sVec i false), (mem_unitLattice_vectorsOfNorm_one_iff _).mpr
      ⟨i, false, (unitIntEquiv n).symm_apply_apply _⟩, ?_⟩
    rw [(unitIntEquiv n).symm_apply_apply]
    exact ⟨intToEuc_ne_zero (by rw [sVec_dot_self]; decide), by simp [sVec]⟩
theorem mem_unitLattice_vectorsOfNorm_two_iff {n : ℕ} (x : unitLattice (Fin n)) :
    x ∈ (unitLattice (Fin n)).vectorsOfNorm 2 ↔
      ∃ (p : {p : Fin n × Fin n // p.1 < p.2}) (s₁ s₂ : Bool), (unitIntEquiv n).symm x =
        (if s₁ then (-1 : ℤ) else 1) • Pi.single p.1.1 1 +
          (if s₂ then (-1 : ℤ) else 1) • Pi.single p.1.2 1 := by
  rw [mem_vectorsOfNorm]
  conv_lhs =>
    rw [← (unitIntEquiv n).apply_symm_apply x, unitLattice_norm_unitIntEquiv]
  rw [show (2 : ℚ) = ((2 : ℤ) : ℚ) by norm_num, Int.cast_inj, dotProduct_self_eq_two_iff]; rfl
theorem unitLattice_representationNumber_two (n : ℕ) :
    (unitLattice (Fin n)).representationNumber 2 = 2 * n * (n - 1) := by
  refine (repNum_eq_card (unitLattice (Fin n)) 2
    (fun q : {p : Fin n × Fin n // p.1 < p.2} × Bool × Bool ↦
      ⟨unitIntEquiv n (sVec q.1.1.1 q.2.1 + sVec q.1.1.2 q.2.2),
        (mem_unitLattice_vectorsOfNorm_two_iff _).mpr
          ⟨q.1, q.2.1, q.2.2, (unitIntEquiv n).symm_apply_apply _⟩⟩)
    ⟨fun _ _ h ↦ sVec_pair_inj ((unitIntEquiv n).injective (congrArg Subtype.val h)), fun x ↦ by
      obtain ⟨p, s₁, s₂, hs⟩ := (mem_unitLattice_vectorsOfNorm_two_iff x.1).mp x.2
      exact ⟨(p, s₁, s₂), Subtype.ext ((unitIntEquiv n).symm_apply_eq.mp hs).symm⟩⟩).trans ?_
  simp only [Fintype.card_prod, card_lt_pairs, Fintype.card_bool]
  rw [show (n * (n - 1) / 2) * (2 * 2) = 2 * (2 * (n * (n - 1) / 2)) by ring,
    Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]; ring
/-- Every norm-`2` vector of `unitLattice (Fin n)` lies in `checkerboardLattice n`. -/
noncomputable def unitLattice_vectorsOfNorm_two_equiv_checkerboard (n : ℕ) :
    (unitLattice (Fin n)).vectorsOfNorm 2 ≃ (checkerboardLattice n).vectorsOfNorm 2 where
  toFun x := ⟨⟨x.1.1, by
    have hz2 : (unitIntEquiv n).symm x.1 ⬝ᵥ (unitIntEquiv n).symm x.1 = 2 := by
      have h := mem_vectorsOfNorm.mp x.2
      rw [← (unitIntEquiv n).apply_symm_apply x.1, unitLattice_norm_unitIntEquiv] at h
      exact_mod_cast h
    have heq : x.1.1 = fun i ↦ ((unitIntEquiv n).symm x.1 i : ℚ) :=
      funext fun i ↦ (unitIntEquiv_symm_apply_cast x.1 i).symm
    exact heq ▸ mem_checkerboard (even_sum_of_dotProduct_self_even (hz2 ▸ even_two))⟩, by
    rw [mem_vectorsOfNorm, IntegralLattice.norm_apply, checkerboardLattice_form_eq_unitLattice_form]
    simpa [IntegralLattice.norm_apply] using mem_vectorsOfNorm.mp x.2⟩
  invFun y := ⟨checkerboardToUnit n y.1, by
    rw [mem_vectorsOfNorm, ← checkerboard_norm_eq]; exact mem_vectorsOfNorm.mp y.2⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext (Subtype.ext rfl)
theorem unitLattice_vectorsOfNorm_two_equiv_typeD {n : ℕ} (hn : 4 ≤ n) :
    Nonempty (((unitLattice (Fin n)).vectorsOfNorm 2) ≃
      ((DynkinType.D n).rootLattice (isSimplyLaced_D n)).vectorsOfNorm 2) :=
  let e := rootLatticeIsometryCheckerboard n hn (isSimplyLaced_D n)
  ⟨(unitLattice_vectorsOfNorm_two_equiv_checkerboard n).trans
    (imageEquiv e.carrierEquiv.injective (e.carrierEquiv_image_vectorsOfNorm 2)).symm⟩
theorem unitLattice_shells_one_two_ncard (n : ℕ) :
    ((unitLattice (Fin n)).vectorsOfNorm 1 ∪ (unitLattice (Fin n)).vectorsOfNorm 2).ncard =
      2 * n ^ 2 := by
  rw [ncard_union_shells (isPosDef_unitLattice (Fin n)) (by norm_num),
    unitLattice_representationNumber_one, unitLattice_representationNumber_two]
  cases n with | zero => simp | succ k => simp; ring

/-- The `ℤ`-linear embedding sending `unitLattice (Fin n)` into the fundamental-weight lattice
`Fin n → ℤ` of `typeBSimplyConnectedRootDatum n`. -/
noncomputable def typeBWeightMap (n : ℕ) : unitLattice (Fin n) →ₗ[ℤ] (Fin n → ℤ) where
  toFun x := ∑ a : Fin n, (unitIntEquiv n).symm x a • TypeB.weight n a
  map_add' _ _ := by simp only [map_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply]
theorem typeBWeightMap_dotProduct_coweight (n : ℕ) (x : unitLattice (Fin n)) (b : Fin n) :
    typeBWeightMap n x ⬝ᵥ TypeB.coweight n b = 2 * (unitIntEquiv n).symm x b := by
  simp only [typeBWeightMap, LinearMap.coe_mk, AddHom.coe_mk, sum_dotProduct, smul_dotProduct,
    smul_eq_mul]
  rw [Finset.sum_congr rfl fun a _ ↦ by rw [TypeB.weight_dotProduct_coweight a.isLt],
    Finset.sum_eq_single b (fun a _ hab ↦ by
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd (Fin.ext h) hab), mul_zero]) (by simp)]
  simp [mul_comm]
theorem typeBWeightMap_injective (n : ℕ) : Function.Injective (typeBWeightMap n) := by
  intro x y h; apply (unitIntEquiv n).symm.injective; ext b
  have hb := congrArg (· ⬝ᵥ TypeB.coweight n b) h
  rw [typeBWeightMap_dotProduct_coweight, typeBWeightMap_dotProduct_coweight] at hb; omega
private def bIdx {n : ℕ} (a : Fin n) (s : Bool) : Fin (2 * n) :=
  if s then ⟨a.1 + n, by omega⟩ else ⟨a.1, by omega⟩
private lemma bIdx_axis {n : ℕ} (a : Fin n) (s : Bool) : TypeB.axis (bIdx a s) = a := by
  cases s <;> simp [bIdx, TypeB.axis_def, a.isLt, show ¬(a.1 + n < n) by omega]
private lemma typeBWeightMap_bIdx {n : ℕ} (a : Fin n) (s : Bool) :
    typeBWeightMap n (unitIntEquiv n (sVec a s)) = TypeB.signedWeight (bIdx a s) := by
  have hs : typeBWeightMap n (unitIntEquiv n (sVec a s)) =
      (if s then (-1 : ℤ) else 1) • TypeB.weight n a := by
    simp only [typeBWeightMap, LinearMap.coe_mk, AddHom.coe_mk, (unitIntEquiv n).symm_apply_apply,
      sVec_apply]; rw [Finset.sum_eq_single a (fun _ _ h ↦ by simp [h]) (by simp)]; simp
  rw [hs, TypeB.signedWeight_def, TypeB.sgn_def, bIdx_axis]
  cases s <;> simp [bIdx, a.isLt, show ¬(a.1 + n < n) by omega]
theorem typeBWeightMap_image_shells (n : ℕ) :
    typeBWeightMap n ''
        ((unitLattice (Fin n)).vectorsOfNorm 1 ∪ (unitLattice (Fin n)).vectorsOfNorm 2) =
      Set.range (typeBSimplyConnectedRootDatum n).root := by
  have hsub : typeBWeightMap n ''
      ((unitLattice (Fin n)).vectorsOfNorm 1 ∪ (unitLattice (Fin n)).vectorsOfNorm 2) ⊆
      Set.range (typeBSimplyConnectedRootDatum n).root := by
    rintro _ ⟨x, h1 | h2, rfl⟩ <;> rw [mem_range_root_typeBSimplyConnectedRootDatum_iff]
    · obtain ⟨i, s, hs⟩ := (mem_unitLattice_vectorsOfNorm_one_iff x).mp h1
      exact ⟨bIdx i s, bIdx i s, (TypeB.isPair_iff _ _).mpr (Or.inl rfl),
        by rw [(unitIntEquiv n).symm_apply_eq.mp hs, show (if s then (-1 : ℤ) else 1) •
          Pi.single i 1 = sVec i s from rfl, typeBWeightMap_bIdx, TypeB.rootOfPair_self]⟩
    · obtain ⟨⟨⟨i, j⟩, hij⟩, s₁, s₂, hs⟩ := (mem_unitLattice_vectorsOfNorm_two_iff x).mp h2
      have hax : TypeB.axis (bIdx i s₁) ≠ TypeB.axis (bIdx j s₂) := by
        rw [bIdx_axis, bIdx_axis]; exact Fin.val_ne_of_ne hij.ne
      refine ⟨bIdx i s₁, bIdx j s₂, (TypeB.isPair_iff _ _).mpr (Or.inr hax), ?_⟩
      rw [(unitIntEquiv n).symm_apply_eq.mp hs,
        show (if s₁ then (-1 : ℤ) else 1) • Pi.single i 1 = sVec i s₁ from rfl,
        show (if s₂ then (-1 : ℤ) else 1) • Pi.single j 1 = sVec j s₂ from rfl,
        map_add (unitIntEquiv n), map_add (typeBWeightMap n),
        typeBWeightMap_bIdx, typeBWeightMap_bIdx,
        TypeB.rootOfPair_of_ne fun h ↦ hax (congrArg TypeB.axis h)]
  refine Set.eq_of_subset_of_ncard_le hsub ?_ (Set.finite_range _)
  rw [Set.ncard_range_of_injective (typeBSimplyConnectedRootDatum n).root.injective,
    Nat.card_eq_fintype_card, Fintype.card_fin,
    Set.ncard_image_of_injective _ (typeBWeightMap_injective n), unitLattice_shells_one_two_ncard]
/-- Bijection from the first two nonzero shells of `unitLattice (Fin n)` onto the roots of
`typeBSimplyConnectedRootDatum n`. -/
noncomputable def typeBShellEquivRoot (n : ℕ) :
    ↥((unitLattice (Fin n)).vectorsOfNorm 1 ∪ (unitLattice (Fin n)).vectorsOfNorm 2) ≃
      Set.range (typeBSimplyConnectedRootDatum n).root :=
  imageEquiv (typeBWeightMap_injective n) (typeBWeightMap_image_shells n)

/-- Canonical `ℤ`-linear embedding from `checkerboardLattice n` into the simple-coroot lattice
`Fin n → ℤ` of `typeBSimplyConnectedRootDatum n`. -/
noncomputable def typeBCorootMap (n : ℕ) : checkerboardLattice n →ₗ[ℤ] (Fin n → ℤ) where
  toFun y k := let w := (unitIntEquiv n).symm (checkerboardToUnit n y)
    if (k : ℕ) + 1 = n then (∑ j : Fin n, w j) / 2
    else ∑ j : Fin n, if (j : ℕ) ≤ (k : ℕ) then w j else 0
  map_add' a b := funext fun k ↦ by
    obtain ⟨ma, hma⟩ := even_sum_checkerboard a; obtain ⟨mb, hmb⟩ := even_sum_checkerboard b
    simp only [map_add, Pi.add_apply]
    by_cases hk : (k : ℕ) + 1 = n
    · simp only [hk, ↓reduceIte, Finset.sum_add_distrib, hma, hmb]; omega
    · simp only [hk, ↓reduceIte, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  map_smul' r a := funext fun k ↦ by
    obtain ⟨ma, hma⟩ := even_sum_checkerboard a
    simp only [map_zsmul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    by_cases hk : (k : ℕ) + 1 = n
    · simp only [hk, ↓reduceIte, ← Finset.mul_sum, hma]
      rw [show ma + ma = 2 * ma by ring, show r * (2 * ma) = 2 * (r * ma) by ring,
        Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide)]
    · simp only [hk, ↓reduceIte, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
private lemma two_smul_typeBCorootMap {n : ℕ} (y : checkerboardLattice n) :
    (2 : ℤ) • typeBCorootMap n y =
      ∑ b : Fin n, (unitIntEquiv n).symm (checkerboardToUnit n y) b • TypeB.coweight n b := by
  obtain ⟨m, hm⟩ := even_sum_checkerboard y
  ext k; simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, typeBCorootMap,
    LinearMap.coe_mk, AddHom.coe_mk, TypeB.coweight_apply]
  by_cases hk : (k : ℕ) + 1 = n
  · have hle : ∀ b : Fin n, (b : ℕ) ≤ (k : ℕ) := fun b ↦ by have := b.isLt; omega
    simp only [hk, ↓reduceIte, mul_one, hle]; omega
  · simp only [hk, ↓reduceIte, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> ring
theorem typeB_pairing_eq {n : ℕ} (x : unitLattice (Fin n)) (y : checkerboardLattice n) :
    typeBWeightMap n x ⬝ᵥ typeBCorootMap n y =
      (unitLattice (Fin n)).integralForm x (checkerboardToUnit n y) := by
  have h2 : 2 * (typeBWeightMap n x ⬝ᵥ typeBCorootMap n y) =
      2 * ((unitIntEquiv n).symm x ⬝ᵥ (unitIntEquiv n).symm (checkerboardToUnit n y)) := by
    rw [← smul_eq_mul, ← dotProduct_smul, two_smul_typeBCorootMap, dotProduct_sum]
    simp only [dotProduct_smul, smul_eq_mul, typeBWeightMap_dotProduct_coweight]
    simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  conv_rhs => rw [← (unitIntEquiv n).apply_symm_apply x,
    ← (unitIntEquiv n).apply_symm_apply (checkerboardToUnit n y),
    unitLattice_integralForm_unitIntEquiv]
  omega
theorem typeBCorootMap_injective (n : ℕ) : Function.Injective (typeBCorootMap n) := by
  intro y₁ y₂ h; apply checkerboardToUnit_injective n; apply (unitIntEquiv n).symm.injective; ext i
  have h1 := typeB_pairing_eq (unitIntEquiv n (Pi.single i 1)) y₁
  have h2 := typeB_pairing_eq (unitIntEquiv n (Pi.single i 1)) y₂
  rw [← h, h1, ← (unitIntEquiv n).apply_symm_apply (checkerboardToUnit n y₁),
    ← (unitIntEquiv n).apply_symm_apply (checkerboardToUnit n y₂),
    unitLattice_integralForm_unitIntEquiv, unitLattice_integralForm_unitIntEquiv] at h2
  simpa [single_dotProduct, one_mul] using h2
private lemma typeBCorootMap_doubledVec {n : ℕ} (b : Fin n) (s : Bool) :
    typeBCorootMap n (checkerboardDoubledVec n b s) =
      (if s then (-1 : ℤ) else 1) • TypeB.coweight n b := by
  have h2 : (2 : ℤ) • typeBCorootMap n (checkerboardDoubledVec n b s) =
      (2 : ℤ) • ((if s then (-1 : ℤ) else 1) • TypeB.coweight n b) := by
    rw [two_smul_typeBCorootMap, show (unitIntEquiv n).symm
      (checkerboardToUnit n (checkerboardDoubledVec n b s)) = (2 : ℤ) • sVec b s from
      (unitIntEquiv n).symm_apply_eq.mpr (Subtype.ext rfl)]
    simp only [Pi.smul_apply, smul_eq_mul, sVec_apply]
    rw [Finset.sum_eq_single b (fun j _ hj ↦ by simp [hj]) (by simp)]
    cases s <;> simp
  ext k; have hk := congrFun h2 k; simp only [Pi.smul_apply, smul_eq_mul] at hk ⊢; omega
private lemma typeBCorootMap_bIdx {n : ℕ} (a : Fin n) (s : Bool) :
    typeBCorootMap n (checkerboardDoubledVec n a s) = TypeB.signedCoweight (bIdx a s) := by
  rw [typeBCorootMap_doubledVec, TypeB.signedCoweight_def, TypeB.sgn_def, bIdx_axis]
  cases s <;> simp [bIdx, a.isLt, show ¬(a.1 + n < n) by omega]
theorem checkerboardLattice_representationNumber_two (n : ℕ) :
    (checkerboardLattice n).representationNumber 2 = 2 * n * (n - 1) := by
  rw [representationNumber_def, ← Nat.card_coe_set_eq,
    ← Nat.card_congr (unitLattice_vectorsOfNorm_two_equiv_checkerboard n),
    Nat.card_coe_set_eq, ← representationNumber_def, unitLattice_representationNumber_two]
theorem checkerboard_typeCRoots_ncard (n : ℕ) :
    ((checkerboardLattice n).vectorsOfNorm 2 ∪ checkerboardDoubledBasis n).ncard = 2 * n ^ 2 := by
  have hdisj : Disjoint ((checkerboardLattice n).vectorsOfNorm 2)
      (checkerboardDoubledBasis n) := Set.disjoint_left.mpr fun _ h2 h4 ↦ by
    have h4' := checkerboardDoubledBasis_subset_vectorsOfNorm_four n h4
    rw [mem_vectorsOfNorm] at h2 h4'; linarith
  rw [Set.ncard_union_eq hdisj ((isPosDef_checkerboardLattice n).finite_vectorsOfNorm 2)
      (((isPosDef_checkerboardLattice n).finite_vectorsOfNorm 4).subset
        (checkerboardDoubledBasis_subset_vectorsOfNorm_four n)),
    ← representationNumber_def, checkerboardLattice_representationNumber_two,
    checkerboardDoubledBasis_ncard]
  cases n with | zero => simp | succ k => simp; ring
theorem typeBCorootMap_image_shells (n : ℕ) :
    typeBCorootMap n '' ((checkerboardLattice n).vectorsOfNorm 2 ∪ checkerboardDoubledBasis n) =
      Set.range (typeBSimplyConnectedRootDatum n).coroot := by
  have hsub : typeBCorootMap n ''
      ((checkerboardLattice n).vectorsOfNorm 2 ∪ checkerboardDoubledBasis n) ⊆
      Set.range (typeBSimplyConnectedRootDatum n).coroot := by
    rintro _ ⟨y, h2 | ⟨⟨i, s⟩, rfl⟩, rfl⟩ <;>
      rw [mem_range_coroot_typeBSimplyConnectedRootDatum_iff]
    · let x := (unitLattice_vectorsOfNorm_two_equiv_checkerboard n).symm ⟨y, h2⟩
      obtain ⟨⟨⟨i, j⟩, hij⟩, s₁, s₂, hs⟩ := (mem_unitLattice_vectorsOfNorm_two_iff x.1).mp x.2
      have hax : TypeB.axis (bIdx i s₁) ≠ TypeB.axis (bIdx j s₂) := by
        rw [bIdx_axis, bIdx_axis]; exact Fin.val_ne_of_ne hij.ne
      refine ⟨bIdx i s₁, bIdx j s₂, (TypeB.isPair_iff _ _).mpr (Or.inr hax), ?_⟩
      have hxy : checkerboardToUnit n y = x.1 :=
        by dsimp [x, unitLattice_vectorsOfNorm_two_equiv_checkerboard]
      have h2eq : (2 : ℤ) • TypeB.corootOfPair (bIdx i s₁) (bIdx j s₂) =
          (2 : ℤ) • typeBCorootMap n y := by
        rw [TypeB.two_smul_corootOfPair, ← typeBCorootMap_bIdx, ← typeBCorootMap_bIdx,
          typeBCorootMap_doubledVec, typeBCorootMap_doubledVec, two_smul_typeBCorootMap, hxy, hs]
        simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        rw [Finset.sum_eq_single i (fun b _ hb ↦ by simp [hb]) (by simp),
          Finset.sum_eq_single j (fun b _ hb ↦ by simp [hb]) (by simp)]; simp
      ext k; have hk := congrFun h2eq k; simp only [Pi.smul_apply, smul_eq_mul] at hk; omega
    · exact ⟨bIdx i s, bIdx i s, (TypeB.isPair_iff _ _).mpr (Or.inl rfl),
        by rw [TypeB.corootOfPair_self, ← typeBCorootMap_bIdx]⟩
  refine Set.eq_of_subset_of_ncard_le hsub ?_ (Set.finite_range _)
  rw [Set.ncard_range_of_injective (typeBSimplyConnectedRootDatum n).coroot.injective,
    Nat.card_eq_fintype_card, Fintype.card_fin,
    Set.ncard_image_of_injective _ (typeBCorootMap_injective n), checkerboard_typeCRoots_ncard]
/-- Bijection from `(checkerboardLattice n).vectorsOfNorm 2 ∪ checkerboardDoubledBasis n` onto the
coroots of `typeBSimplyConnectedRootDatum n`. -/
noncomputable def typeBShellEquivCoroot (n : ℕ) :
    ↥((checkerboardLattice n).vectorsOfNorm 2 ∪ checkerboardDoubledBasis n) ≃
      Set.range (typeBSimplyConnectedRootDatum n).coroot :=
  imageEquiv (typeBCorootMap_injective n) (typeBCorootMap_image_shells n)
theorem typeB_simpleRoots_map {n : ℕ} (i : Fin n) :
    ∃ x ∈ (unitLattice (Fin n)).vectorsOfNorm 1 ∪ (unitLattice (Fin n)).vectorsOfNorm 2,
      typeBWeightMap n x = (typeBSimplyConnectedRootDatum n).root (typeBSimpleIndex n i) := by
  have hmem : (typeBSimplyConnectedRootDatum n).root (typeBSimpleIndex n i) ∈
      Set.range (typeBSimplyConnectedRootDatum n).root := ⟨_, rfl⟩
  exact ⟨((typeBShellEquivRoot n).symm ⟨_, hmem⟩).1, ((typeBShellEquivRoot n).symm ⟨_, hmem⟩).2,
    congrArg Subtype.val ((typeBShellEquivRoot n).apply_symm_apply ⟨_, hmem⟩)⟩

/-! ### 3. Type `Cₙ` (`3 ≤ n`) from the `Dₙ` Lattice `checkerboardLattice n` -/

theorem checkerboardLattice_vectorsOfNorm_zero (n : ℕ) :
    (checkerboardLattice n).vectorsOfNorm 0 = {0} :=
  vectorsOfNorm_zero_of_anisotropic
    ((checkerboardLattice n).norm_def ▸ (isPosDef_checkerboardLattice n).anisotropic)
theorem checkerboardLattice_vectorsOfNorm_odd (n : ℕ) {k : ℕ} (hk : ¬ Even (k : ℤ)) :
    (checkerboardLattice n).vectorsOfNorm (k : ℚ) = ∅ :=
  IsEven.vectorsOfNorm_eq_empty_of_not_even (checkerboardLattice n)
    (isEven_checkerboardLattice n) hk
theorem checkerboardLattice_minimum_eq_two {n : ℕ} (hn : 2 ≤ n) :
    (checkerboardLattice n).minimum = 2 := by
  let v := sVec (⟨0, by omega⟩ : Fin n) false + sVec ⟨1, by omega⟩ true
  have hv2 : v ⬝ᵥ v = 2 := dotProduct_self_eq_two_iff.mpr
    ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Fin.mk_lt_mk.mpr Nat.zero_lt_one⟩, false, true, rfl⟩
  let y : checkerboardLattice n := ⟨fun i ↦ (v i : ℚ),
    mem_checkerboard (even_sum_of_dotProduct_self_even (hv2 ▸ even_two))⟩
  have hy0 : y ≠ 0 := fun h ↦ by
    have := congrArg (fun u : checkerboardLattice n ↦ (u : Fin n → ℚ) ⟨0, by omega⟩) h
    simp [y, v, sVec_apply, Fin.ext_iff] at this
  have hy2 : (checkerboardLattice n).integralNorm y = 2 := Int.cast_injective (α := ℚ) (by
    rw [(checkerboardLattice n).integralNorm_cast, checkerboard_norm_eq,
      show checkerboardToUnit n y = unitIntEquiv n v from Subtype.ext rfl,
      unitLattice_norm_unitIntEquiv, hv2])
  have : Nontrivial (checkerboardLattice n) := nontrivial_of_ne y 0 hy0
  exact (isPosDef_checkerboardLattice n).minimum_eq_two (isEven_checkerboardLattice n) hy2
theorem checkerboardDoubledBasis_lines_eq_orthBasisLines (n : ℕ) :
    (∀ i s, ∃ (h : intToEuc ((unitIntEquiv n).symm
        (checkerboardToUnit n (checkerboardDoubledVec n i s))) ≠ 0),
      mk ℝ _ h ∈ orthBasisLines n) ∧
    (∀ l ∈ orthBasisLines n, ∃ i : Fin n, ∃ (h : intToEuc ((unitIntEquiv n).symm
        (checkerboardToUnit n (checkerboardDoubledVec n i false))) ≠ 0), mk ℝ _ h = l) := by
  have hvec : ∀ i s, (unitIntEquiv n).symm
      (checkerboardToUnit n (checkerboardDoubledVec n i s)) = (2 : ℤ) • sVec i s :=
    fun i s ↦ (unitIntEquiv n).symm_apply_eq.mpr (Subtype.ext rfl)
  refine ⟨fun i s ↦ ?_, fun l hl ↦ ?_⟩
  · obtain ⟨h, heq⟩ := mk_smul_sVec_eq i s (by decide : (2 : ℤ) ≠ 0)
    rw [hvec i s]; exact ⟨h, heq ▸ (mem_orthBasisLines_iff _).mpr ⟨i, rfl⟩⟩
  · obtain ⟨i, rfl⟩ := (mem_orthBasisLines_iff _).mp hl
    obtain ⟨h, heq⟩ := mk_smul_sVec_eq i false (by decide : (2 : ℤ) ≠ 0)
    rw [← heq]; exact ⟨i, (hvec i false).symm ▸ h, by simp [hvec i false]⟩
theorem checkerboard_reflection_doubledVec_mem_norm_two {n : ℕ} (i : Fin n)
    {y : checkerboardLattice n} (hy : y ∈ (checkerboardLattice n).vectorsOfNorm 2) :
    ∃ y' ∈ (checkerboardLattice n).vectorsOfNorm 2, ∀ j : Fin n,
      (y' : Fin n → ℚ) j = if j = i then -(y : Fin n → ℚ) j else (y : Fin n → ℚ) j := by
  let w := (unitIntEquiv n).symm (checkerboardToUnit n y)
  let w' : Fin n → ℤ := w - (2 * w i) • Pi.single i 1
  obtain ⟨m, hm⟩ := even_sum_checkerboard y
  have heven : Even (∑ j : Fin n, w' j) := ⟨m - w i, by
    simp only [w', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte, mul_one]
    rw [hm]; ring⟩
  refine ⟨⟨fun j ↦ (w' j : ℚ), mem_checkerboard heven⟩, ?_, fun j ↦ ?_⟩
  · rw [mem_vectorsOfNorm, checkerboard_norm_eq] at hy ⊢
    have hdot : w' ⬝ᵥ w' = w ⬝ᵥ w := by
      dsimp only [w']
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        smul_dotProduct, dotProduct_smul, single_dotProduct, dotProduct_single, single_dotProduct,
        Pi.single_eq_same, smul_eq_mul, smul_eq_mul, mul_one, one_mul]; ring
    rw [show checkerboardToUnit n ⟨_, mem_checkerboard heven⟩ = unitIntEquiv n w' from
        Subtype.ext rfl, unitLattice_norm_unitIntEquiv, hdot]
    rwa [← (unitIntEquiv n).apply_symm_apply (checkerboardToUnit n y),
      unitLattice_norm_unitIntEquiv] at hy
  · dsimp only; rw [← checkerboardToUnit_apply n y j,
      ← unitIntEquiv_symm_apply_cast (checkerboardToUnit n y) j]
    simp only [w', Pi.sub_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    by_cases hji : j = i <;> simp [w, hji]; ring

private lemma sum_smul_typeCWeight_dot {n : ℕ} (z : Fin n → ℤ) (b : Fin n) :
    (∑ a : Fin n, z a • TypeC.weight n a) ⬝ᵥ TypeC.coweight n b = z b := by
  simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul]
  rw [Finset.sum_congr rfl fun a _ ↦ by rw [TypeC.weight_dotProduct_coweight a.isLt],
    Finset.sum_eq_single b (fun a _ hab ↦ by
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd (Fin.ext h) hab), mul_zero]) (by simp)]; simp
private lemma typeCWeight_dot_sum_smul {n : ℕ} (z : Fin n → ℤ) (b : Fin n) :
    TypeC.weight n b ⬝ᵥ (∑ a : Fin n, z a • TypeC.coweight n a) = z b := by
  simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul]
  rw [Finset.sum_congr rfl fun a _ ↦ by rw [TypeC.weight_dotProduct_coweight b.isLt],
    Finset.sum_eq_single b (fun a _ hab ↦ by
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd (Fin.ext h) hab.symm), mul_zero]) (by simp)]; simp
private lemma eq_zero_of_typeCWeight_dot {n : ℕ} {v : Fin n → ℤ}
    (hv : ∀ b : Fin n, TypeC.weight n b ⬝ᵥ v = 0) : v = 0 := by
  have hsp : ∀ w ∈ Submodule.span ℤ (Set.range fun a : Fin n ↦ TypeC.weight n a),
      w ⬝ᵥ v = 0 := fun w hw ↦ by
    induction hw using Submodule.span_induction with
    | mem _ h => obtain ⟨b, rfl⟩ := h; exact hv b
    | zero => simp
    | add _ _ _ _ ih1 ih2 => simp [add_dotProduct, ih1, ih2]
    | smul _ _ _ ih => rw [smul_dotProduct, ih, smul_zero]
  rw [TypeC.span_range_weight_eq_top] at hsp
  ext k; have := hsp (Pi.single k 1) trivial; rwa [single_dotProduct, one_mul] at this
private def typeCWeightFun (n : ℕ) : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ) where
  toFun z := ∑ a : Fin n, z a • TypeC.weight n a
  invFun w a := w ⬝ᵥ TypeC.coweight n a
  map_add' _ _ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply]
  left_inv z := funext (sum_smul_typeCWeight_dot z)
  right_inv w := by
    have hw : w ∈ Submodule.span ℤ (Set.range fun a : Fin n ↦ TypeC.weight n a) := by
      rw [TypeC.span_range_weight_eq_top]; trivial
    induction hw using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨a, rfl⟩ := h; dsimp only
      refine (Finset.sum_eq_single a (fun b _ hb ↦ ?_) (by simp)).trans
        (by rw [TypeC.weight_dotProduct_coweight a.isLt]; simp)
      rw [TypeC.weight_dotProduct_coweight a.isLt,
        ite_eq_right_iff.mpr (fun h ↦ absurd (Fin.ext h) hb.symm), zero_smul]
    | zero => simp
    | add _ _ _ _ ih1 ih2 => simp only [add_dotProduct, add_smul, Finset.sum_add_distrib, ih1, ih2]
    | smul _ _ _ ih => simp only [smul_dotProduct, smul_eq_mul, mul_smul, ← Finset.smul_sum, ih]
private def typeCCoweightFun (n : ℕ) : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ) where
  toFun z := ∑ a : Fin n, z a • TypeC.coweight n a
  invFun c a := TypeC.weight n a ⬝ᵥ c
  map_add' _ _ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply]
  left_inv z := funext (typeCWeight_dot_sum_smul z)
  right_inv c := sub_eq_zero.mp (eq_zero_of_typeCWeight_dot fun b ↦ by
    rw [dotProduct_sub, typeCWeight_dot_sum_smul, sub_self])
/-- `ℤ`-linear equivalence from `unitLattice (Fin n)` onto the weight lattice of
`typeCSimplyConnectedRootDatum n`. -/
noncomputable def typeCWeightEquiv (n : ℕ) : unitLattice (Fin n) ≃ₗ[ℤ] (Fin n → ℤ) :=
  (unitIntEquiv n).symm.trans (typeCWeightFun n)
/-- `ℤ`-linear equivalence from `unitLattice (Fin n)` onto the cocharacter lattice of
`typeCSimplyConnectedRootDatum n`. -/
noncomputable def typeCCoweightEquiv (n : ℕ) : unitLattice (Fin n) ≃ₗ[ℤ] (Fin n → ℤ) :=
  (unitIntEquiv n).symm.trans (typeCCoweightFun n)
/-- The type `Cₙ` root datum realized directly on `unitLattice (Fin n)`, with roots lying in the
first two shells of `checkerboardLattice n` (`vectorsOfNorm 2 ∪ checkerboardDoubledBasis n`). -/
noncomputable def checkerboardTypeCRootDatum (n : ℕ) :
    RootDatum (Fin (2 * n ^ 2)) (unitLattice (Fin n)) (unitLattice (Fin n)) :=
  (typeCSimplyConnectedRootDatum n).map (Equiv.refl _) (typeCWeightEquiv n).symm
    (typeCCoweightEquiv n).symm
/-- Canonical `RootDatum.Equiv` between `checkerboardTypeCRootDatum n` and
`typeCSimplyConnectedRootDatum n`. -/
noncomputable def checkerboardTypeCRootDatum_equiv (n : ℕ) :
    (checkerboardTypeCRootDatum n).Equiv (typeCSimplyConnectedRootDatum n) :=
  (mapEquiv (typeCSimplyConnectedRootDatum n) (Equiv.refl _) (typeCWeightEquiv n).symm
    (typeCCoweightEquiv n).symm).symm _ _
theorem hasCartanType_checkerboardTypeCRootDatum (n : ℕ) :
    ∃ b : (checkerboardTypeCRootDatum n).Base,
      HasCartanType (checkerboardTypeCRootDatum n) b (.C n) :=
  ⟨_, (hasCartanType_typeCSimplyConnectedRootDatum n).map
    ((checkerboardTypeCRootDatum_equiv n).symm _ _)⟩
@[simp] private lemma typeCWeightEquiv_symm_signedWeight {n : ℕ} (a : Fin n) (s : Bool) :
    (typeCWeightEquiv n).symm (TypeC.signedWeight (a, s)) = unitIntEquiv n (sVec a s) := by
  refine (typeCWeightEquiv n).symm_apply_eq.mpr ?_
  simp only [typeCWeightEquiv, LinearEquiv.trans_apply, (unitIntEquiv n).symm_apply_apply,
    typeCWeightFun, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, sVec_apply]
  rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [hb]) (by simp)]
  cases s <;> simp [TypeC.signedWeight_false, TypeC.signedWeight_true]
@[simp] private lemma typeCCoweightEquiv_symm_signedCoweight {n : ℕ} (a : Fin n) (s : Bool) :
    (typeCCoweightEquiv n).symm (TypeC.signedCoweight (a, s)) = unitIntEquiv n (sVec a s) := by
  refine (typeCCoweightEquiv n).symm_apply_eq.mpr ?_
  simp only [typeCCoweightEquiv, LinearEquiv.trans_apply, (unitIntEquiv n).symm_apply_apply,
    typeCCoweightFun, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, sVec_apply]
  rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [hb]) (by simp)]
  cases s <;> simp [TypeC.signedCoweight_false, TypeC.signedCoweight_true]
private lemma sVec_pair_mem_norm_two {n : ℕ} {a b : Fin n} (hne : a ≠ b) (s₁ s₂ : Bool) :
    unitIntEquiv n (sVec a s₁ + sVec b s₂) ∈ (unitLattice (Fin n)).vectorsOfNorm 2 := by
  rw [mem_vectorsOfNorm, unitLattice_norm_unitIntEquiv, add_dotProduct, dotProduct_add,
    dotProduct_add, sVec_dot_self, sVec_dot_self, sVec_dot_ne hne, sVec_dot_ne hne.symm]; norm_num
theorem range_root_checkerboardTypeCRootDatum (n : ℕ) :
    Set.range (checkerboardTypeCRootDatum n).root =
      checkerboardToUnit n ''
        ((checkerboardLattice n).vectorsOfNorm 2 ∪ checkerboardDoubledBasis n) := by
  have hsub : Set.range (checkerboardTypeCRootDatum n).root ⊆ checkerboardToUnit n ''
      ((checkerboardLattice n).vectorsOfNorm 2 ∪ checkerboardDoubledBasis n) := by
    rintro _ ⟨k, rfl⟩
    change (typeCWeightEquiv n).symm ((typeCSimplyConnectedRootDatum n).root k) ∈ _
    obtain ⟨⟨a, b, s⟩, rfl⟩ := (typeCIndexEquiv n).surjective k
    rcases lt_trichotomy a b with hab | rfl | hba
    · have hx := sVec_pair_mem_norm_two hab.ne s (!s)
      rw [← sVec_neg, ← sub_eq_add_neg, map_sub, ← typeCWeightEquiv_symm_signedWeight a s,
        ← typeCWeightEquiv_symm_signedWeight b s, ← map_sub,
        ← root_typeCIndexEquiv_of_lt hab s] at hx
      exact ⟨_, Or.inl (unitLattice_vectorsOfNorm_two_equiv_checkerboard n ⟨_, hx⟩).2,
        Subtype.ext rfl⟩
    · refine ⟨checkerboardDoubledVec n a s, Or.inr ⟨(a, s), rfl⟩, Subtype.ext (funext fun j ↦ ?_)⟩
      rw [root_typeCIndexEquiv_of_not_lt (lt_irrefl a) s, map_add,
        typeCWeightEquiv_symm_signedWeight]
      simp only [checkerboardToUnit_apply, checkerboardDoubledVec_apply, Submodule.coe_add,
        Pi.add_apply, intCoordEquiv_apply, sVec_apply]
      by_cases hja : j = a <;> cases s <;> simp [hja] <;> norm_num
    · have hx := sVec_pair_mem_norm_two hba.ne' s s
      rw [map_add, ← typeCWeightEquiv_symm_signedWeight a s,
        ← typeCWeightEquiv_symm_signedWeight b s, ← map_add,
        ← root_typeCIndexEquiv_of_not_lt (not_lt.mpr hba.le) s] at hx
      exact ⟨_, Or.inl (unitLattice_vectorsOfNorm_two_equiv_checkerboard n ⟨_, hx⟩).2,
        Subtype.ext rfl⟩
  refine Set.eq_of_subset_of_ncard_le hsub ?_ ((((isPosDef_checkerboardLattice
    n).finite_vectorsOfNorm 2).union (((isPosDef_checkerboardLattice n).finite_vectorsOfNorm
      4).subset (checkerboardDoubledBasis_subset_vectorsOfNorm_four n))).image _)
  rw [Set.ncard_range_of_injective (checkerboardTypeCRootDatum n).root.injective,
    Nat.card_eq_fintype_card, Fintype.card_fin,
    Set.ncard_image_of_injective _ (checkerboardToUnit_injective n), checkerboard_typeCRoots_ncard]
theorem range_coroot_checkerboardTypeCRootDatum (n : ℕ) :
    Set.range (checkerboardTypeCRootDatum n).coroot =
      (unitLattice (Fin n)).vectorsOfNorm 1 ∪ (unitLattice (Fin n)).vectorsOfNorm 2 := by
  have hsub : Set.range (checkerboardTypeCRootDatum n).coroot ⊆
      (unitLattice (Fin n)).vectorsOfNorm 1 ∪ (unitLattice (Fin n)).vectorsOfNorm 2 := by
    rintro _ ⟨k, rfl⟩
    change (typeCCoweightEquiv n).symm ((typeCSimplyConnectedRootDatum n).coroot k) ∈ _
    obtain ⟨⟨a, b, s⟩, rfl⟩ := (typeCIndexEquiv n).surjective k
    rcases lt_trichotomy a b with hab | rfl | hba
    · right; rw [coroot_typeCIndexEquiv_of_lt hab s, map_sub,
        typeCCoweightEquiv_symm_signedCoweight, typeCCoweightEquiv_symm_signedCoweight,
        ← map_sub, sub_eq_add_neg, sVec_neg]; exact sVec_pair_mem_norm_two hab.ne s (!s)
    · left; rw [coroot_typeCIndexEquiv_diag a s, typeCCoweightEquiv_symm_signedCoweight,
        mem_unitLattice_vectorsOfNorm_one_iff, (unitIntEquiv n).symm_apply_apply]; exact ⟨a, s, rfl⟩
    · right; rw [coroot_typeCIndexEquiv_of_gt hba s, map_add,
        typeCCoweightEquiv_symm_signedCoweight, typeCCoweightEquiv_symm_signedCoweight, ← map_add]
      exact sVec_pair_mem_norm_two hba.ne' s s
  refine Set.eq_of_subset_of_ncard_le hsub ?_ (((isPosDef_unitLattice (Fin n)).finite_vectorsOfNorm
    1).union ((isPosDef_unitLattice (Fin n)).finite_vectorsOfNorm 2))
  rw [Set.ncard_range_of_injective (checkerboardTypeCRootDatum n).coroot.injective,
    Nat.card_eq_fintype_card, Fintype.card_fin, unitLattice_shells_one_two_ncard]

/-! ### 4. Type `G₂` from the `A₂` Lattice `(DynkinType.A 2).rootLattice` -/

/-- Canonical `ℤ`-linear isomorphism `Fin 2 → ℤ ≃ₗ[ℤ] (DynkinType.A 2).rootLattice`. -/
noncomputable def a2IntEquiv :
    (Fin 2 → ℤ) ≃ₗ[ℤ] ((DynkinType.A 2).rootLattice (isSimplyLaced_A 2)) :=
  intCoordEquiv ((DynkinType.A 2).rootLattice (isSimplyLaced_A 2))
    (mem_rootLattice_carrier_iff (DynkinType.A 2) (isSimplyLaced_A 2))
private lemma a2_form_intCast (u w : Fin 2 → ℤ) :
    ((DynkinType.A 2).rootLattice (isSimplyLaced_A 2)).form (a2IntEquiv u) (a2IntEquiv w) =
      (((2 * u 0 - u 1) * w 0 + (-u 0 + 2 * u 1) * w 1 : ℤ) : ℚ) := by
  let u' : Fin (DynkinType.A 2).rank → ℤ := fun j ↦ u ⟨j.1, j.2⟩
  let w' : Fin (DynkinType.A 2).rank → ℤ := fun j ↦ w ⟨j.1, j.2⟩
  have hcart : (DynkinType.A 2).cartanMatrix = !![2, -1; -1, 2] := by
    rw [cartanMatrix_A]; ext i j; fin_cases i <;> fin_cases j <;> decide
  have hZ : (Matrix.vecMul u' (DynkinType.A 2).cartanMatrix) ⬝ᵥ w' =
      (2 * u 0 - u 1) * w 0 + (-u 0 + 2 * u 1) * w 1 := by
    rw [hcart]; change ∑ i : Fin 2, (∑ j : Fin 2, u j * !![2, -1; -1, 2] j i) * w i = _
    simp [Fin.sum_univ_two]; ring
  change ((DynkinType.A 2).rootLattice (isSimplyLaced_A 2)).form
    (fun j ↦ (u' j : ℚ)) (fun j ↦ (w' j : ℚ)) = _
  rw [form_rootLattice_intCast, hZ]
theorem a2Lattice_norm_intCast (v : Fin 2 → ℤ) :
    ((DynkinType.A 2).rootLattice (isSimplyLaced_A 2)).norm (a2IntEquiv v) =
      2 * ((v 0 : ℚ) ^ 2 - (v 0 : ℚ) * (v 1 : ℚ) + (v 1 : ℚ) ^ 2) := by
  rw [IntegralLattice.norm_apply, a2_form_intCast]; push_cast; ring
theorem a2Lattice_vectorsOfNorm_zero :
    ((DynkinType.A 2).rootLattice (isSimplyLaced_A 2)).vectorsOfNorm 0 = {0} :=
  vectorsOfNorm_zero_of_anisotropic (((DynkinType.A 2).rootLattice (isSimplyLaced_A 2)).norm_def ▸
    (isPosDef_rootLattice (DynkinType.A 2) (isSimplyLaced_A 2)).anisotropic)
theorem a2Lattice_vectorsOfNorm_odd {k : ℕ} (hk : ¬ Even (k : ℤ)) :
    ((DynkinType.A 2).rootLattice (isSimplyLaced_A 2)).vectorsOfNorm (k : ℚ) = ∅ :=
  IsEven.vectorsOfNorm_eq_empty_of_not_even ((DynkinType.A 2).rootLattice (isSimplyLaced_A 2))
    (isEven_rootLattice (DynkinType.A 2) (isSimplyLaced_A 2)) hk
private lemma a2_coords_bound {a b : ℤ} (h : 2 * (a ^ 2 - a * b + b ^ 2) ≤ 6) :
    -2 ≤ a ∧ a ≤ 2 ∧ -2 ≤ b ∧ b ≤ 2 := by
  have ha : 3 * a ^ 2 ≤ 12 := by nlinarith [sq_nonneg (2 * b - a)]
  have hb : 3 * b ^ 2 ≤ 12 := by nlinarith [sq_nonneg (2 * a - b)]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
theorem a2Lattice_vectorsOfNorm_four :
    ((DynkinType.A 2).rootLattice (isSimplyLaced_A 2)).vectorsOfNorm 4 = ∅ := by
  have h4 : ∀ a ∈ Finset.Icc (-2 : ℤ) 2, ∀ b ∈ Finset.Icc (-2 : ℤ) 2,
      2 * (a ^ 2 - a * b + b ^ 2) ≠ 4 := by decide
  ext x; rw [mem_vectorsOfNorm, Set.mem_empty_iff_false, iff_false]
  rw [← a2IntEquiv.apply_symm_apply x, a2Lattice_norm_intCast]; set v := a2IntEquiv.symm x
  intro h; have hi : 2 * (v 0 ^ 2 - v 0 * v 1 + v 1 ^ 2) = 4 := by exact_mod_cast h
  obtain ⟨ha1, ha2, hb1, hb2⟩ := a2_coords_bound (hi.le.trans (by norm_num))
  exact h4 (v 0) (Finset.mem_Icc.mpr ⟨ha1, ha2⟩) (v 1) (Finset.mem_Icc.mpr ⟨hb1, hb2⟩) hi
theorem a2Lattice_representationNumber_two :
    ((DynkinType.A 2).rootLattice (isSimplyLaced_A 2)).representationNumber 2 = 6 := by
  rw [representationNumber_rootLattice_two (DynkinType.A 2) (isSimplyLaced_A 2)
    (valid_A.mpr (by omega))]; rfl
private def a2NormSixVecs : Fin 6 → Fin 2 → ℤ :=
  ![ ![2, 1], ![1, 2], ![-1, 1], ![-2, -1], ![-1, -2], ![1, -1]]
private lemma a2Lattice_mem_six_iff (x : (DynkinType.A 2).rootLattice (isSimplyLaced_A 2)) :
    x ∈ ((DynkinType.A 2).rootLattice (isSimplyLaced_A 2)).vectorsOfNorm 6 ↔
      ∃ i : Fin 6, a2IntEquiv.symm x = a2NormSixVecs i := by
  have h6 : ∀ a ∈ Finset.Icc (-2 : ℤ) 2, ∀ b ∈ Finset.Icc (-2 : ℤ) 2,
      2 * (a ^ 2 - a * b + b ^ 2) = 6 → ∃ i : Fin 6, ![a, b] = a2NormSixVecs i := by decide
  rw [mem_vectorsOfNorm]; conv_lhs => rw [← a2IntEquiv.apply_symm_apply x, a2Lattice_norm_intCast]
  set v := a2IntEquiv.symm x; constructor
  · intro h; have hi : 2 * (v 0 ^ 2 - v 0 * v 1 + v 1 ^ 2) = 6 := by exact_mod_cast h
    obtain ⟨ha1, ha2, hb1, hb2⟩ := a2_coords_bound hi.le
    obtain ⟨i, hi'⟩ := h6 (v 0) (Finset.mem_Icc.mpr ⟨ha1, ha2⟩)
      (v 1) (Finset.mem_Icc.mpr ⟨hb1, hb2⟩) hi
    exact ⟨i, (by ext k; fin_cases k <;> rfl : v = ![v 0, v 1]).trans hi'⟩
  · rintro ⟨i, hi⟩; rw [hi]; fin_cases i <;> norm_num [a2NormSixVecs]
theorem a2Lattice_representationNumber_six :
    ((DynkinType.A 2).rootLattice (isSimplyLaced_A 2)).representationNumber 6 = 6 := by
  refine (repNum_eq_card _ 6 (fun i : Fin 6 ↦
    ⟨a2IntEquiv (a2NormSixVecs i),
      (a2Lattice_mem_six_iff _).mpr ⟨i, a2IntEquiv.symm_apply_apply _⟩⟩)
    ⟨fun i j h ↦ by
      have := congrArg (fun x ↦ a2IntEquiv.symm x.1) h; dsimp only at this
      rw [a2IntEquiv.symm_apply_apply, a2IntEquiv.symm_apply_apply] at this
      fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert this; decide),
    fun x ↦ by
      obtain ⟨i, hi⟩ := (a2Lattice_mem_six_iff x.1).mp x.2
      exact ⟨i, Subtype.ext (a2IntEquiv.symm_apply_eq.mp hi).symm⟩⟩).trans (Fintype.card_fin 6)
theorem a2Lattice_shells_two_six_ncard :
    (((DynkinType.A 2).rootLattice (isSimplyLaced_A 2)).vectorsOfNorm 2 ∪
      ((DynkinType.A 2).rootLattice (isSimplyLaced_A 2)).vectorsOfNorm 6).ncard = 12 := by
  rw [ncard_union_shells (isPosDef_rootLattice _ _) (by norm_num),
    a2Lattice_representationNumber_two, a2Lattice_representationNumber_six]

private def a2G2CoordEquiv : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) where
  toFun v := ![2 * v 0 - v 1, -v 0 + v 1]
  invFun u := ![u 0 + u 1, u 0 + 2 * u 1]
  map_add' _ _ := by ext i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp <;> ring
  left_inv v := by ext i; fin_cases i <;> simp <;> ring
  right_inv u := by ext i; fin_cases i <;> simp <;> ring
/-- Unimodular `ℤ`-linear isomorphism from `(DynkinType.A 2).rootLattice` onto the
fundamental-weight lattice `Fin 2 → ℤ` of `g2SimplyConnectedRootDatum`. -/
noncomputable def a2ToG2Equiv :
    ((DynkinType.A 2).rootLattice (isSimplyLaced_A 2)) ≃ₗ[ℤ] (Fin 2 → ℤ) :=
  a2IntEquiv.symm.trans a2G2CoordEquiv
private lemma a2ToG2Equiv_apply (v : Fin 2 → ℤ) :
    a2ToG2Equiv (a2IntEquiv v) = ![2 * v 0 - v 1, -v 0 + v 1] := by
  rw [a2ToG2Equiv, LinearEquiv.trans_apply, a2IntEquiv.symm_apply_apply]; rfl
private lemma a2ToG2Equiv_symm_apply (u : Fin 2 → ℤ) :
    a2ToG2Equiv.symm u = a2IntEquiv ![u 0 + u 1, u 0 + 2 * u 1] := rfl
/-- The `G₂` root datum realized directly on `(DynkinType.A 2).rootLattice`. -/
noncomputable def a2G2RootDatum :
    RootDatum (Fin 12) ((DynkinType.A 2).rootLattice (isSimplyLaced_A 2)) (Fin 2 → ℤ) :=
  g2SimplyConnectedRootDatum.map (Equiv.refl _) a2ToG2Equiv.symm (LinearEquiv.refl ℤ _)
/-- Canonical `RootDatum.Equiv` between `a2G2RootDatum` and `g2SimplyConnectedRootDatum`. -/
noncomputable def a2G2RootDatum_equiv : a2G2RootDatum.Equiv g2SimplyConnectedRootDatum :=
  (mapEquiv g2SimplyConnectedRootDatum (Equiv.refl _) a2ToG2Equiv.symm
    (LinearEquiv.refl ℤ _)).symm _ _
theorem hasCartanType_a2G2RootDatum :
    ∃ b : a2G2RootDatum.Base, HasCartanType a2G2RootDatum b .G2 :=
  ⟨_, hasCartanType_g2SimplyConnectedRootDatum.map (a2G2RootDatum_equiv.symm _ _)⟩
theorem range_root_a2G2RootDatum :
    Set.range a2G2RootDatum.root =
      ((DynkinType.A 2).rootLattice (isSimplyLaced_A 2)).vectorsOfNorm 2 ∪
        ((DynkinType.A 2).rootLattice (isSimplyLaced_A 2)).vectorsOfNorm 6 := by
  let L := (DynkinType.A 2).rootLattice (isSimplyLaced_A 2)
  have hsub : Set.range a2G2RootDatum.root ⊆ L.vectorsOfNorm 2 ∪ L.vectorsOfNorm 6 := by
    rintro _ ⟨k, rfl⟩; change a2ToG2Equiv.symm (g2SimplyConnectedRootDatum.root k) ∈ _
    rw [g2SimplyConnectedRootDatum_root, a2ToG2Equiv_symm_apply]
    have hnorm : L.norm (a2IntEquiv ![g2Root k 0 + g2Root k 1, g2Root k 0 + 2 * g2Root k 1]) = 2 ∨
        L.norm (a2IntEquiv ![g2Root k 0 + g2Root k 1, g2Root k 0 + 2 * g2Root k 1]) = 6 := by
      rw [a2Lattice_norm_intCast]; fin_cases k <;> norm_num [g2Root_apply]
    rcases hnorm with h2 | h6
    · exact Or.inl (mem_vectorsOfNorm.mpr h2)
    · exact Or.inr (mem_vectorsOfNorm.mpr h6)
  refine Set.eq_of_subset_of_ncard_le hsub ?_
    (((isPosDef_rootLattice _ _).finite_vectorsOfNorm 2).union
      ((isPosDef_rootLattice _ _).finite_vectorsOfNorm 6))
  rw [Set.ncard_range_of_injective a2G2RootDatum.root.injective, Nat.card_eq_fintype_card,
    Fintype.card_fin, a2Lattice_shells_two_six_ncard]
theorem a2G2RootDatum_pairing_eq
    (x : (DynkinType.A 2).rootLattice (isSimplyLaced_A 2)) (k : Fin 12) :
    (a2G2RootDatum.toLinearMap x (a2G2RootDatum.coroot k)) *
        ((DynkinType.A 2).rootLattice (isSimplyLaced_A 2)).integralNorm (a2G2RootDatum.root k) =
      2 * ((DynkinType.A 2).rootLattice (isSimplyLaced_A 2)).integralForm x
        (a2G2RootDatum.root k) := by
  let L := (DynkinType.A 2).rootLattice (isSimplyLaced_A 2); set v := a2IntEquiv.symm x
  have hx : x = a2IntEquiv v := (a2IntEquiv.apply_symm_apply x).symm
  have hform : ∀ u w : Fin 2 → ℤ, L.integralForm (a2IntEquiv u) (a2IntEquiv w) =
      (2 * u 0 - u 1) * w 0 + (-u 0 + 2 * u 1) * w 1 := fun u w ↦
    Int.cast_injective (α := ℚ) ((L.integralForm_cast _ _).trans (a2_form_intCast u w))
  have hpair : a2G2RootDatum.toLinearMap x (a2G2RootDatum.coroot k) =
      (2 * v 0 - v 1) * g2Coroot k 0 + (-v 0 + v 1) * g2Coroot k 1 := by
    change g2SimplyConnectedRootDatum.toLinearMap (a2ToG2Equiv x)
      (g2SimplyConnectedRootDatum.coroot k) = _
    rw [hx, a2ToG2Equiv_apply, g2SimplyConnectedRootDatum_coroot,
      g2SimplyConnectedRootDatum_toLinearMap, dotProduct, Fin.sum_univ_two]; simp
  have hroot : a2G2RootDatum.root k =
      a2IntEquiv ![g2Root k 0 + g2Root k 1, g2Root k 0 + 2 * g2Root k 1] := by
    change a2ToG2Equiv.symm (g2SimplyConnectedRootDatum.root k) = _
    rw [g2SimplyConnectedRootDatum_root, a2ToG2Equiv_symm_apply]
  rw [hpair, hroot, L.integralNorm_apply, hx, hform _ _, hform]
  fin_cases k <;> simp [g2Root_apply, g2Coroot_apply] <;> ring

/-! ### 5. Type `F₄` from the `D₄` Lattice `checkerboardLattice 4` -/

private lemma mem_checkerboard4_norm_four_cases {w : Fin 4 → ℤ} (hw : w ⬝ᵥ w = 4) :
    (∃ (i : Fin 4) (s : Bool), w = (2 : ℤ) • sVec i s) ∨ (∀ i : Fin 4, w i = 1 ∨ w i = -1) := by
  have hsq : ∀ i : Fin 4, w i ^ 2 ≤ 4 := fun i ↦ (Finset.single_le_sum
    (fun j _ ↦ sq_nonneg (w j)) (Finset.mem_univ i)).trans (by simpa [dotProduct, sq] using hw.le)
  have hsum : ∑ k : Fin 4, w k ^ 2 = 4 := by simpa [dotProduct, sq] using hw
  by_cases h2 : ∃ i : Fin 4, w i = 2 ∨ w i = -2
  · obtain ⟨i, hi⟩ := h2; left; refine ⟨i, decide (w i = -2), funext fun j ↦ ?_⟩
    have hi4 : w i ^ 2 = 4 := by rcases hi with h | h <;> rw [h] <;> norm_num
    have hrest : ∑ k ∈ Finset.univ.erase i, w k ^ 2 = 0 := by
      have htot := Finset.add_sum_erase Finset.univ (fun k ↦ w k ^ 2) (Finset.mem_univ i)
      rw [hsum, hi4] at htot; linarith
    rcases eq_or_ne j i with rfl | hji
    · rcases hi with h | h <;> simp [sVec_apply, h]
    · have hj0 : w j ^ 2 = 0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦
        sq_nonneg (w k))).mp hrest j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
      simp [sVec_apply, hji, sq_eq_zero_iff.mp hj0]
  · right; push Not at h2
    have hc : ∀ i : Fin 4, w i = -1 ∨ w i = 0 ∨ w i = 1 := fun i ↦ by
      have := hsq i; have hm : -2 ≤ w i := by nlinarith
      have hp : w i ≤ 2 := by nlinarith
      have h1 := (h2 i).1; have h2' := (h2 i).2; omega
    have hle1 : ∀ i : Fin 4, w i ^ 2 ≤ 1 := fun i ↦ by rcases hc i with h | h | h <;> simp [h]
    intro i; rcases hc i with h | h | h
    · right; exact h
    · exfalso; rw [Fin.sum_univ_four] at hsum
      have h0 := hle1 0; have h1 := hle1 1; have h2' := hle1 2; have h3 := hle1 3
      fin_cases i <;> dsimp at h <;> rw [h] at hsum <;> norm_num at hsum <;> linarith
    · left; exact h

theorem checkerboard4_representationNumber_two :
    (checkerboardLattice 4).representationNumber 2 = 24 := by
  rw [checkerboardLattice_representationNumber_two]
theorem checkerboard4_representationNumber_four :
    (checkerboardLattice 4).representationNumber 4 = 24 := by
  let pm : (Fin 4 → Bool) → checkerboardLattice 4 := fun s ↦
    ⟨fun i ↦ ((if s i then (-1 : ℤ) else 1 : ℤ) : ℚ),
      mem_checkerboard ⟨2 - ∑ i : Fin 4, if s i then (1 : ℤ) else 0, by
        simp only [Fin.sum_univ_four]; cases s 0 <;> cases s 1 <;> cases s 2 <;>
          cases s 3 <;> norm_num⟩⟩
  let f : (Fin 4 × Bool) ⊕ (Fin 4 → Bool) → (checkerboardLattice 4).vectorsOfNorm 4 :=
    Sum.elim (fun p ↦ ⟨checkerboardDoubledVec 4 p.1 p.2,
        checkerboardDoubledBasis_subset_vectorsOfNorm_four 4 ⟨p, rfl⟩⟩)
      (fun s ↦ ⟨pm s, mem_vectorsOfNorm.mpr (by
        rw [checkerboard_norm_eq, show checkerboardToUnit 4 (pm s) =
          unitIntEquiv 4 (fun i ↦ if s i then -1 else 1) from Subtype.ext rfl,
          unitLattice_norm_unitIntEquiv, dotProduct, Fin.sum_univ_four]
        cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> norm_num)⟩)
  have hne : ∀ (p : Fin 4 × Bool) (s : Fin 4 → Bool),
      checkerboardDoubledVec 4 p.1 p.2 ≠ pm s := fun ⟨i, b⟩ s h ↦ by
    have hi := congrArg (fun u : checkerboardLattice 4 ↦ (u : Fin 4 → ℚ) i) h
    dsimp [pm] at hi; simp only [checkerboardDoubledVec_apply, ↓reduceIte] at hi
    cases b <;> cases hti : s i <;> simp [hti] at hi <;> norm_num at hi
  refine (repNum_eq_card _ 4 f ⟨?_, ?_⟩).trans (by simp)
  · rintro (p₁ | s₁) (p₂ | s₂) h
    · exact congrArg Sum.inl (checkerboardDoubledVec_inj (congrArg Subtype.val h))
    · exact absurd (congrArg Subtype.val h) (hne p₁ s₂)
    · exact absurd (congrArg Subtype.val h).symm (hne p₂ s₁)
    · refine congrArg Sum.inr (funext fun i ↦ ?_)
      have hi := congrArg (fun u : checkerboardLattice 4 ↦ (u : Fin 4 → ℚ) i)
        (congrArg Subtype.val h)
      dsimp [f, pm] at hi; cases h1 : s₁ i <;> cases h2 : s₂ i <;> simp_all <;> norm_num at hi
  · rintro ⟨y, hy⟩; rw [mem_vectorsOfNorm, checkerboard_norm_eq,
      ← (unitIntEquiv 4).apply_symm_apply (checkerboardToUnit 4 y),
      unitLattice_norm_unitIntEquiv] at hy
    rcases mem_checkerboard4_norm_four_cases (by exact_mod_cast hy) with ⟨i, s, hs⟩ | hpm
    · refine ⟨Sum.inl (i, s), Subtype.ext (Subtype.ext (funext fun j ↦ ?_))⟩
      dsimp [f]; rw [checkerboardDoubledVec_apply, ← checkerboardToUnit_apply 4 y j,
        ← unitIntEquiv_symm_apply_cast (checkerboardToUnit 4 y) j, hs]
      simp only [Pi.smul_apply, smul_eq_mul, sVec_apply]
      by_cases hji : j = i <;> cases s <;> simp [hji]
    · refine ⟨Sum.inr fun i ↦ decide ((unitIntEquiv 4).symm (checkerboardToUnit 4 y) i = -1),
        Subtype.ext (Subtype.ext (funext fun j ↦ ?_))⟩
      dsimp [f, pm]; rw [← checkerboardToUnit_apply 4 y j,
        ← unitIntEquiv_symm_apply_cast (checkerboardToUnit 4 y) j]
      rcases hpm j with h | h <;> simp [h]
theorem checkerboard4_shells_two_four_ncard :
    ((checkerboardLattice 4).vectorsOfNorm 2 ∪ (checkerboardLattice 4).vectorsOfNorm 4).ncard =
      48 := by
  rw [ncard_union_shells (isPosDef_checkerboardLattice 4) (by norm_num),
    checkerboard4_representationNumber_two, checkerboard4_representationNumber_four]

private def f4ToD4Vec (v : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![2 * v 0 + 3 * v 1 + 2 * v 2 + v 3, v 1 + v 2 + v 3, v 1 + v 2, v 1]
private lemma f4ToD4Vec_even (v : Fin 4 → ℤ) : Even (∑ i, f4ToD4Vec v i) :=
  ⟨v 0 + 3 * v 1 + 2 * v 2 + v 3, by simp [f4ToD4Vec, Fin.sum_univ_four]; ring⟩
/-- Canonical `ℤ`-linear isomorphism from `checkerboardLattice 4` onto the fundamental-weight
lattice `Fin 4 → ℤ` of `f4SimplyConnectedRootDatum`. -/
noncomputable def checkerboard4ToF4Equiv : checkerboardLattice 4 ≃ₗ[ℤ] (Fin 4 → ℤ) where
  toFun y := let w := (unitIntEquiv 4).symm (checkerboardToUnit 4 y)
    ![(w 0 - w 1 - w 2 - w 3) / 2, w 3, w 2 - w 3, w 1 - w 2]
  invFun v := ⟨fun i ↦ (f4ToD4Vec v i : ℚ), mem_checkerboard (f4ToD4Vec_even v)⟩
  map_add' x y := by
    obtain ⟨_, hm₁⟩ := even_sum_checkerboard x; obtain ⟨_, hm₂⟩ := even_sum_checkerboard y
    simp only [Fin.sum_univ_four] at hm₁ hm₂; simp only [map_add, Pi.add_apply]
    ext i; fin_cases i <;> simp <;> omega
  map_smul' r x := by
    obtain ⟨m, hm⟩ := even_sum_checkerboard x; simp only [Fin.sum_univ_four] at hm
    set w := (unitIntEquiv 4).symm (checkerboardToUnit 4 x)
    have hw : w 0 - w 1 - w 2 - w 3 = 2 * (m - w 1 - w 2 - w 3) := by linarith
    have hrw : r * w 0 - r * w 1 - r * w 2 - r * w 3 =
        2 * (r * (m - w 1 - w 2 - w 3)) := by linear_combination r * hw
    simp only [map_zsmul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ext i; fin_cases i
    · change (r * w 0 - r * w 1 - r * w 2 - r * w 3) / 2 = r * ((w 0 - w 1 - w 2 - w 3) / 2)
      rw [hrw, hw, Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide)]
    · rfl
    · simp; ring
    · simp; ring
  left_inv y := by
    apply checkerboardToUnit_injective 4; apply (unitIntEquiv 4).symm.injective
    rw [symm_checkerboard_mk (f4ToD4Vec_even _)]
    obtain ⟨_, hm⟩ := even_sum_checkerboard y; simp only [Fin.sum_univ_four] at hm
    ext i; fin_cases i <;> simp [f4ToD4Vec]; omega
  right_inv v := by
    dsimp only; rw [symm_checkerboard_mk (f4ToD4Vec_even _)]
    ext i; fin_cases i <;> simp [f4ToD4Vec]; omega
/-- The `F₄` root datum realized directly on `checkerboardLattice 4`. -/
noncomputable def checkerboard4F4RootDatum :
    RootDatum (Fin 48) (checkerboardLattice 4) (Fin 4 → ℤ) :=
  f4SimplyConnectedRootDatum.map (Equiv.refl _) checkerboard4ToF4Equiv.symm (LinearEquiv.refl ℤ _)
/-- Canonical `RootDatum.Equiv` between `checkerboard4F4RootDatum` and
`f4SimplyConnectedRootDatum`. -/
noncomputable def checkerboard4F4RootDatum_equiv :
    checkerboard4F4RootDatum.Equiv f4SimplyConnectedRootDatum :=
  (mapEquiv f4SimplyConnectedRootDatum (Equiv.refl _) checkerboard4ToF4Equiv.symm
    (LinearEquiv.refl ℤ _)).symm _ _
theorem hasCartanType_checkerboard4F4RootDatum :
    ∃ b : checkerboard4F4RootDatum.Base, HasCartanType checkerboard4F4RootDatum b .F4 :=
  ⟨_, hasCartanType_f4SimplyConnectedRootDatum.map (checkerboard4F4RootDatum_equiv.symm _ _)⟩
private lemma f4InvNorm_mem_two_or_four (j : Fin 48) :
    f4ToD4Vec (f4Root j) ⬝ᵥ f4ToD4Vec (f4Root j) = 2 ∨
      f4ToD4Vec (f4Root j) ⬝ᵥ f4ToD4Vec (f4Root j) = 4 := by revert j; decide
private lemma f4InvPairing_decide (a : Fin 4) (j : Fin 48) :
    f4Coroot j a * (f4ToD4Vec (f4Root j) ⬝ᵥ f4ToD4Vec (f4Root j)) =
      2 * (f4ToD4Vec (Pi.single a 1) ⬝ᵥ f4ToD4Vec (f4Root j)) := by
  fin_cases a <;> revert j <;> decide
theorem range_root_checkerboard4F4RootDatum :
    Set.range checkerboard4F4RootDatum.root =
      (checkerboardLattice 4).vectorsOfNorm 2 ∪ (checkerboardLattice 4).vectorsOfNorm 4 := by
  have hsub : Set.range checkerboard4F4RootDatum.root ⊆
      (checkerboardLattice 4).vectorsOfNorm 2 ∪ (checkerboardLattice 4).vectorsOfNorm 4 := by
    rintro _ ⟨j, rfl⟩; change checkerboard4ToF4Equiv.symm (f4SimplyConnectedRootDatum.root j) ∈ _
    rw [f4SimplyConnectedRootDatum_root]
    have hu : checkerboardToUnit 4 (checkerboard4ToF4Equiv.symm (f4Root j)) =
        unitIntEquiv 4 (f4ToD4Vec (f4Root j)) := Subtype.ext rfl
    rw [Set.mem_union, mem_vectorsOfNorm, mem_vectorsOfNorm, checkerboard_norm_eq, hu,
      unitLattice_norm_unitIntEquiv]
    rcases f4InvNorm_mem_two_or_four j with h | h <;> [left; right] <;> exact_mod_cast h
  refine Set.eq_of_subset_of_ncard_le hsub ?_
    (((isPosDef_checkerboardLattice 4).finite_vectorsOfNorm 2).union
      ((isPosDef_checkerboardLattice 4).finite_vectorsOfNorm 4))
  rw [Set.ncard_range_of_injective checkerboard4F4RootDatum.root.injective,
    Nat.card_eq_fintype_card, Fintype.card_fin, checkerboard4_shells_two_four_ncard]
theorem checkerboard4F4RootDatum_pairing_eq (x : checkerboardLattice 4) (j : Fin 48) :
    (checkerboard4F4RootDatum.toLinearMap x (checkerboard4F4RootDatum.coroot j)) *
        (checkerboardLattice 4).integralNorm (checkerboard4F4RootDatum.root j) =
      2 * (checkerboardLattice 4).integralForm x (checkerboard4F4RootDatum.root j) := by
  let b : Fin 4 → checkerboardLattice 4 := fun a ↦ checkerboard4ToF4Equiv.symm (Pi.single a 1)
  have hdec : x = ∑ a : Fin 4, checkerboard4ToF4Equiv x a • b a := by
    apply checkerboard4ToF4Equiv.injective; rw [map_sum]
    simp only [map_zsmul, b, LinearEquiv.apply_symm_apply]
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have hr₀ : checkerboard4F4RootDatum.root j = checkerboard4ToF4Equiv.symm (f4Root j) := by
    change checkerboard4ToF4Equiv.symm (f4SimplyConnectedRootDatum.root j) = _
    rw [f4SimplyConnectedRootDatum_root]
  have hr' : checkerboardToUnit 4 (checkerboard4F4RootDatum.root j) =
      unitIntEquiv 4 (f4ToD4Vec (f4Root j)) := by rw [hr₀]; exact Subtype.ext rfl
  have hbasis : ∀ a : Fin 4,
      (checkerboard4F4RootDatum.toLinearMap (b a) (checkerboard4F4RootDatum.coroot j)) *
        (checkerboardLattice 4).integralNorm (checkerboard4F4RootDatum.root j) =
      2 * (checkerboardLattice 4).integralForm (b a) (checkerboard4F4RootDatum.root j) :=
    fun a ↦ by
    have hl : checkerboard4F4RootDatum.toLinearMap (b a) (checkerboard4F4RootDatum.coroot j) =
        f4Coroot j a := by
      change f4SimplyConnectedRootDatum.toLinearMap (checkerboard4ToF4Equiv (b a))
        (f4SimplyConnectedRootDatum.coroot j) = _
      rw [f4SimplyConnectedRootDatum_coroot, f4SimplyConnectedRootDatum_toLinearMap_apply_apply]
      dsimp only [b]; rw [LinearEquiv.apply_symm_apply, single_dotProduct, one_mul]
    have hr : (checkerboardLattice 4).integralForm (b a) (checkerboard4F4RootDatum.root j) =
        f4ToD4Vec (Pi.single a 1) ⬝ᵥ f4ToD4Vec (f4Root j) := Int.cast_injective (α := ℚ) (by
      rw [(checkerboardLattice 4).integralForm_cast, checkerboardLattice_form_eq_unitLattice_form]
      change ((unitLattice (Fin 4)).form (checkerboardToUnit 4 (b a))
        (checkerboardToUnit 4 (checkerboard4F4RootDatum.root j))) = _
      rw [show checkerboardToUnit 4 (b a) = unitIntEquiv 4 (f4ToD4Vec (Pi.single a 1)) from
          Subtype.ext rfl,
        hr', ← (unitLattice (Fin 4)).integralForm_cast, unitLattice_integralForm_unitIntEquiv])
    have hn : (checkerboardLattice 4).integralNorm (checkerboard4F4RootDatum.root j) =
        f4ToD4Vec (f4Root j) ⬝ᵥ f4ToD4Vec (f4Root j) := Int.cast_injective (α := ℚ) (by
      rw [(checkerboardLattice 4).integralNorm_cast, checkerboard_norm_eq, hr',
        unitLattice_norm_unitIntEquiv])
    rw [hl, hr, hn]; exact f4InvPairing_decide a j
  rw [hdec]; simp only [map_sum, LinearMap.coe_sum, Finset.sum_apply, map_zsmul,
    LinearMap.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [mul_assoc, hbasis a]; ring

private noncomputable def d4IsoCheckerboard :
    IntegralLattice.Isometry ((DynkinType.D 4).rootLattice (isSimplyLaced_D 4))
      (checkerboardLattice 4) :=
  rootLatticeIsometryCheckerboard 4 (by norm_num) (isSimplyLaced_D 4)
/-- The `F₄` root datum realized on `(DynkinType.D 4).rootLattice` via `d4IsoCheckerboard`. -/
noncomputable def d4F4RootDatum :
    RootDatum (Fin 48) ((DynkinType.D 4).rootLattice (isSimplyLaced_D 4)) (Fin 4 → ℤ) :=
  checkerboard4F4RootDatum.map (Equiv.refl _) d4IsoCheckerboard.carrierEquiv.symm
    (LinearEquiv.refl ℤ _)
theorem hasCartanType_d4F4RootDatum :
    ∃ b : d4F4RootDatum.Base, HasCartanType d4F4RootDatum b .F4 := by
  let eqv := (mapEquiv checkerboard4F4RootDatum (Equiv.refl _) d4IsoCheckerboard.carrierEquiv.symm
    (LinearEquiv.refl ℤ _)).symm _ _
  obtain ⟨b, hb⟩ := hasCartanType_checkerboard4F4RootDatum; exact ⟨_, hb.map (eqv.symm _ _)⟩
theorem range_root_d4F4RootDatum :
    Set.range d4F4RootDatum.root =
      ((DynkinType.D 4).rootLattice (isSimplyLaced_D 4)).vectorsOfNorm 2 ∪
        ((DynkinType.D 4).rootLattice (isSimplyLaced_D 4)).vectorsOfNorm 4 := by
  have he : Set.range d4F4RootDatum.root =
      d4IsoCheckerboard.carrierEquiv.symm '' Set.range checkerboard4F4RootDatum.root := by
    ext x; simp only [Set.mem_range, Set.mem_image]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨_, ⟨i, rfl⟩, hi⟩, fun ⟨_, ⟨i, rfl⟩, hi⟩ ↦ ⟨i, hi⟩⟩
  rw [he, range_root_checkerboard4F4RootDatum, Set.image_union,
    ← d4IsoCheckerboard.carrierEquiv_image_vectorsOfNorm 2,
    ← d4IsoCheckerboard.carrierEquiv_image_vectorsOfNorm 4]
  ext x; simp only [Set.mem_union, Set.mem_image, exists_exists_and_eq_and,
    LinearEquiv.symm_apply_apply, exists_eq_right]

end Papers.arxiv_2012_03933
