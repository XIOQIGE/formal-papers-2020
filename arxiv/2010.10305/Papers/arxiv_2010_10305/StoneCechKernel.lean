module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aninda Chakraborty, "Abundance of Matrices
   In Gaussian Integers", arXiv:2010.10305 (v1), https://arxiv.org/abs/2010.10305v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2010_10305.Defs

import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stone-Čech Minimal Kernel Structure on Gaussian Integers and Product Spaces

This module develops the compact right-topological semigroup kernel theory, product minimal ideal
identities, Gaussian integer ultrafilter arithmetic, and matrix ultrafilter extension lemmas under
standard Lean axioms for Aninda Chakraborty's *"Abundance of Matrices In Gaussian Integers"*
(`arXiv:2010.10305v1`).

## Main declarations

1. **Minimal kernel restriction and surjective lifting**: restriction of `Semigroup.minimalIdeal`
   to closed subsemigroups meeting the minimal ideal (`mem_minimalIdeal_subsemigroup_iff`),
   surjective homomorphism invariance (`image_minimalIdeal_eq_of_surjective`), minimal idempotent
   lifting (`exists_minimalIdempotent_lift_of_surjective`), and multiplicative equivalence
   invariance (`mem_minimalIdeal_mulEquiv_iff`).
2. **Product minimal ideal on `(βℤ[i])^u`**: coordinatewise characterization
   `K((βℤ[i])^u) = (K(βℤ[i]))^u` (`minimalIdeal_pi_ultrafilter_gaussianInt`) and additive
   homomorphism lifting of minimal ideal elements and minimal idempotents
   (`exists_minimalIdeal_lift_pi`, `exists_minimalIdempotent_lift_pi`).
3. **Arithmetic properties of `βℤ[i]`**: divisibility concentration of idempotent ultrafilters
   (`dvd_mem_of_isIdempotentElem`), norm growth along minimal ideal ultrafilters
   (`norm_gt_mem_of_mem_minimalIdeal`), coordinatewise nonvanishing on `β(ℤ[i]^v)`
   (`nonzero_vec_mem_of_mem_minimalIdeal`), and invariance of `K(βℤ[i])` and minimal idempotents
   under nonzero Gaussian scalar multiplication (`map_mul_mem_minimalIdeal_iff`,
   `map_mul_isMinimalIdempotentElem_iff`, `exists_minimalIdempotent_map_mul`).
4. **Coordinatewise Stone-Čech extension of integer matrices**: `tildePhi`, its homomorphism and
   continuity properties (`tildePhi_add`, `continuous_tildePhi`, `tildePhi_pure`,
   `ultrafilter_extend_eq_tildePhi`), sharp minimal-kernel intersection and inclusion theorems
   (`range_tildePhi_inter_minimalIdeal_nonempty`, `image_minimalIdeal_tildePhi_subset`), positive
   separation witness (`tildePhi_minimalIdeal_witness`), and the zero-matrix counterexample
   (`errata_lemma_1_6_zero_matrix_counterexample`).

## Source correspondence

- `main.tex` (`arXiv:2010.10305v1`):
  - Cited Hindman-Strauss prerequisites (`main.tex:401-403, 417-421`):
    `mem_minimalIdeal_subsemigroup_iff` (`[HS]` Theorem 1.65),
    `image_minimalIdeal_eq_of_surjective` and `exists_minimalIdempotent_lift_of_surjective`
    (`[HS]` Exercise 1.7.3), `minimalIdeal_pi_ultrafilter_gaussianInt` (`[HS]` Theorem 2.23)
  - Cited De-Jana prerequisites (`main.tex:296-304, 410-412, 439-465`):
    `dvd_mem_of_isIdempotentElem` (`[DJ]` Lemma 2.1),
    `map_mul_mem_minimalIdeal_iff`, `map_mul_isMinimalIdempotentElem_iff`, and
    `exists_minimalIdempotent_map_mul` (`[DJ]` Lemma 2.2),
    `norm_gt_mem_of_mem_minimalIdeal` (`[DJ]` Lemma 2.3)
  - Lemma 2.7 (, `main.tex:385-421`): `tildePhi`, `tildePhi_add`,
    `continuous_tildePhi`, `tildePhi_pure`, `ultrafilter_extend_eq_tildePhi`,
    `minimalIdeal_pi_ultrafilter_gaussianInt`, `range_tildePhi_inter_minimalIdeal_nonempty`,
    `image_minimalIdeal_tildePhi_subset`, `image_minimalIdeal_tildePhi_subset_of_maps_nonzero`,
    `isMinimalIdempotentElem_tildePhi_apply`

## Formalization Notes

- In Lemma 2.7 (, `main.tex:392-397`), part (a) writes
  $\exists \vec{z} \in (\mathbb{Z}[i])^v,\, A\vec{z} \in (\mathbb{Z}[i])^u$ and part (b) writes
  $\forall \vec{z} \in \mathbb{Z}[i]^v,\, A\vec{z} \in \mathbb{Z}[i]^u$, omitting
  $\setminus \{0\}$ when adapting Hindman, Leader, and Strauss (2002) Lemma 3.4 from
  $\mathbb{N} = \{1, 2, \dots\}$ to $\mathbb{Z}[i]$. Both claims fail as written for the
  $1 \times 1$ zero matrix $A = (0)$ (`errata_lemma_1_6_zero_matrix_counterexample`). The sharp
  condition under which the proof of (a) and (b) holds is
  $\exists \vec{z} \in (\mathbb{Z}[i])^v,\, A\vec{z} \in (\mathbb{Z}[i] \setminus \{0\})^u$
  (`range_tildePhi_inter_minimalIdeal_nonempty`, `image_minimalIdeal_tildePhi_subset`).
-/

public section

namespace Papers.arxiv_2010_10305

open Filter Set Topology Matrix
open scoped PaperLib.UltrafilterSemigroup

/-! ### 1. Minimal Kernel Restriction, Surjective Homomorphisms, and Isomorphisms -/

private lemma isLeftIdeal_image_of_surjective {S T : Type*} [Mul S] [Mul T] (φ : S →ₙ* T)
    (hsurj : Function.Surjective φ) {L : Set S} (hL : Semigroup.IsLeftIdeal S L) :
    Semigroup.IsLeftIdeal T (φ '' L) := by
  obtain ⟨x, hx⟩ := hL.nonempty
  refine ⟨⟨φ x, x, hx, rfl⟩, ?_⟩
  rintro t _ ⟨z, hz, rfl⟩
  obtain ⟨s, rfl⟩ := hsurj t
  exact ⟨s * z, hL.mul_mem s hz, map_mul φ s z⟩

private lemma isMinimalLeftIdeal_image_mulEquiv {A B : Type*} [Mul A] [Mul B] (f : A ≃* B)
    {L : Set A} (hL : Semigroup.IsMinimalLeftIdeal A L) :
    Semigroup.IsMinimalLeftIdeal B (f '' L) := by
  refine ⟨isLeftIdeal_image_of_surjective f.toMulHom f.surjective hL.isLeftIdeal,
    fun J hJL hJ ↦ ?_⟩
  have hsub : f.symm '' J ⊆ L := by
    rintro _ ⟨y, hyJ, rfl⟩; rcases hJL hyJ with ⟨x, hxL, rfl⟩; simpa using hxL
  have heq := hL.eq_of_subset hsub
    (isLeftIdeal_image_of_surjective f.symm.toMulHom f.symm.surjective hJ)
  ext y; refine ⟨fun hyJ ↦ ⟨f.symm y, heq ▸ ⟨y, hyJ, rfl⟩, by simp⟩, ?_⟩
  rintro ⟨x, hxL, rfl⟩
  rw [← heq] at hxL; rcases hxL with ⟨z, hzJ, hzx⟩; simpa [← hzx] using hzJ

/-- Multiplicative equivalences preserve membership in `Semigroup.minimalIdeal`. -/
theorem mem_minimalIdeal_mulEquiv_iff {S T : Type*} [Mul S] [Mul T] (e : S ≃* T) {x : S} :
    e x ∈ Semigroup.minimalIdeal T ↔ x ∈ Semigroup.minimalIdeal S := by
  rw [Semigroup.mem_minimalIdeal_iff, Semigroup.mem_minimalIdeal_iff]
  exact ⟨fun ⟨M, hM, hexM⟩ ↦
      ⟨e.symm '' M, isMinimalLeftIdeal_image_mulEquiv e.symm hM, ⟨e x, hexM, by simp⟩⟩,
    fun ⟨L, hL, hxL⟩ ↦ ⟨e '' L, isMinimalLeftIdeal_image_mulEquiv e hL, ⟨x, hxL, rfl⟩⟩⟩

/-- If `T` is a closed subsemigroup of a compact Hausdorff right-topological semigroup `S` whose
carrier meets `Semigroup.minimalIdeal S`, then `Semigroup.minimalIdeal T` is the trace of
`Semigroup.minimalIdeal S` on `T`. -/
theorem mem_minimalIdeal_subsemigroup_iff {S : Type*} [Semigroup S] [TopologicalSpace S]
    [CompactSpace S] [T2Space S] [IsRightTopologicalSemigroup S] {T : Subsemigroup S}
    (hT : IsClosed (T : Set S)) (hne : ((T : Set S) ∩ Semigroup.minimalIdeal S).Nonempty)
    {x : S} (hxT : x ∈ T) :
    (⟨x, hxT⟩ : T) ∈ Semigroup.minimalIdeal T ↔ x ∈ Semigroup.minimalIdeal S := by
  have _ : CompactSpace T := isCompact_iff_compactSpace.mp hT.isCompact
  refine ⟨fun hxKT ↦ ?_, fun hxKS ↦ ?_⟩
  · obtain ⟨y, hyT, hyKS⟩ := hne
    have hI : Semigroup.IsTwoSidedIdeal {t : T | (t : S) ∈ Semigroup.minimalIdeal S} :=
      Semigroup.isTwoSidedIdeal_iff.mpr
        ⟨fun s t ht ↦ Semigroup.isTwoSidedIdeal_minimalIdeal.mul_left (s : S) ht,
          fun t s ht ↦ Semigroup.isTwoSidedIdeal_minimalIdeal.mul_right ht (s : S)⟩
    exact Semigroup.minimalIdeal_subset_of_isTwoSidedIdeal hI ⟨⟨y, hyT⟩, hyKS⟩ hxKT
  · obtain ⟨L, hL, hxL⟩ := Semigroup.mem_minimalIdeal_iff.mp hxKS
    obtain ⟨M, hML, hM⟩ := Semigroup.exists_isMinimalLeftIdeal_subset
      (S := T) (I := {t : T | (t : S) ∈ L})
      ⟨⟨⟨x, hxT⟩, hxL⟩, fun s t ht ↦ hL.mul_mem (s : S) ht⟩
    obtain ⟨e, heM, he_idem⟩ := Semigroup.exists_isIdempotentElem_mem_of_isMinimalLeftIdeal hM
    have heS_idem : IsIdempotentElem (e : S) := by
      simpa [IsIdempotentElem] using congrArg Subtype.val he_idem.eq
    have hxeT : (⟨x, hxT⟩ : T) * e = ⟨x, hxT⟩ := Subtype.ext <|
      Semigroup.mul_eq_self_of_mem_isMinimalLeftIdeal_of_isIdempotentElem hL hxL (hML heM) heS_idem
    exact hM.subset_minimalIdeal (hxeT ▸ hM.mul_mem ⟨x, hxT⟩ heM)

/-- Every surjective semigroup homomorphism between compact Hausdorff right-topological semigroups
maps the minimal ideal onto the minimal ideal. -/
theorem image_minimalIdeal_eq_of_surjective {S T : Type*}
    [Semigroup S] [TopologicalSpace S] [CompactSpace S] [T2Space S] [IsRightTopologicalSemigroup S]
    [Semigroup T] [TopologicalSpace T] [CompactSpace T] [T2Space T] [IsRightTopologicalSemigroup T]
    (φ : S →ₙ* T) (hsurj : Function.Surjective φ) :
    φ '' Semigroup.minimalIdeal S = Semigroup.minimalIdeal T := by
  ext y; simp only [Set.mem_image, Semigroup.mem_minimalIdeal_iff]
  constructor
  · rintro ⟨x, ⟨L, hL, hxL⟩, rfl⟩
    obtain ⟨M, hML, hM⟩ := Semigroup.exists_isMinimalLeftIdeal_subset
      (isLeftIdeal_image_of_surjective φ hsurj hL.isLeftIdeal)
    obtain ⟨y₀, hy₀M⟩ := hM.nonempty
    obtain ⟨x₀, hx₀L, rfl⟩ := hML hy₀M
    have hpre : Semigroup.IsLeftIdeal S (L ∩ φ ⁻¹' M) :=
      ⟨⟨x₀, hx₀L, hy₀M⟩, fun s z hz ↦ ⟨hL.mul_mem s hz.1, by
        change φ (s * z) ∈ M; rw [map_mul]; exact hM.mul_mem (φ s) hz.2⟩⟩
    rw [← hL.eq_of_subset Set.inter_subset_left hpre] at hxL
    exact ⟨M, hM, hxL.2⟩
  · rintro ⟨M, hM, hyM⟩
    obtain ⟨y₀, hy₀M⟩ := hM.nonempty
    obtain ⟨x₀, rfl⟩ := hsurj y₀
    obtain ⟨L, hLM, hL⟩ := Semigroup.exists_isMinimalLeftIdeal_subset (I := φ ⁻¹' M)
      ⟨⟨x₀, hy₀M⟩, fun s z hz ↦ by change φ (s * z) ∈ M; rw [map_mul]; exact hM.mul_mem (φ s) hz⟩
    have himg_eq : φ '' L = M := hM.eq_of_subset (Set.image_subset_iff.mpr hLM)
      (isLeftIdeal_image_of_surjective φ hsurj hL.isLeftIdeal)
    obtain ⟨x, hxL, rfl⟩ := himg_eq ▸ hyM
    exact ⟨x, ⟨L, hL, hxL⟩, rfl⟩

/-- Every minimal idempotent in the codomain of a continuous surjective homomorphism from a
compact Hausdorff right-topological semigroup into a Hausdorff semigroup lifts to a minimal
idempotent in the domain. -/
theorem exists_minimalIdempotent_lift_of_surjective {S T : Type*}
    [Semigroup S] [TopologicalSpace S] [CompactSpace S] [T2Space S] [IsRightTopologicalSemigroup S]
    [Semigroup T] [TopologicalSpace T] [T2Space T]
    (φ : S →ₙ* T) (hcont : Continuous φ) (hsurj : Function.Surjective φ)
    {y : T} (hyK : y ∈ Semigroup.minimalIdeal T) (hy_idem : IsIdempotentElem y) :
    ∃ e ∈ Semigroup.minimalIdeal S, IsIdempotentElem e ∧ φ e = y := by
  obtain ⟨M, hM, hyM⟩ := Semigroup.mem_minimalIdeal_iff.mp hyK
  obtain ⟨x₀, hx₀⟩ := hsurj y
  obtain ⟨L, hLM, hL⟩ := Semigroup.exists_isMinimalLeftIdeal_subset (I := φ ⁻¹' M)
    ⟨⟨x₀, by change φ x₀ ∈ M; rw [hx₀]; exact hyM⟩,
      fun s z hz ↦ by change φ (s * z) ∈ M; rw [map_mul]; exact hM.mul_mem (φ s) hz⟩
  have himg_eq : φ '' L = M := hM.eq_of_subset (Set.image_subset_iff.mpr hLM)
    (isLeftIdeal_image_of_surjective φ hsurj hL.isLeftIdeal)
  obtain ⟨z₀, hz₀L, hφz₀⟩ := himg_eq ▸ hyM
  let H : Subsemigroup S :=
    { carrier := L ∩ φ ⁻¹' {y}
      mul_mem' := fun {a b} ha hb ↦ ⟨hL.mul_mem a hb.1, by
        change φ (a * b) = y
        rw [map_mul, Set.mem_preimage.mp ha.2, Set.mem_preimage.mp hb.2, hy_idem.eq]⟩ }
  have hH_cl : IsClosed (H : Set S) :=
    (Semigroup.isClosed_of_isMinimalLeftIdeal hL).inter (isClosed_singleton.preimage hcont)
  have _ : CompactSpace H := isCompact_iff_compactSpace.mp hH_cl.isCompact
  have _ : Nonempty H := ⟨⟨z₀, hz₀L, hφz₀⟩⟩
  obtain ⟨e, he_idem⟩ := Semigroup.exists_isIdempotentElem_of_isRightTopologicalSemigroup (S := H)
  exact ⟨(e : S), hL.subset_minimalIdeal e.2.1,
    by simpa [IsIdempotentElem] using congrArg Subtype.val he_idem.eq, e.2.2⟩

/-! ### 2. Product Minimal Ideal on `(βℤ[i])^u` and Additive Coordinate Lifting -/

local instance instT2SpaceMultiplicative {X : Type*} [TopologicalSpace X] [T2Space X] :
    T2Space (Multiplicative X) :=
  (Homeomorph.ofAdd (X := X)).symm.isEmbedding.t2Space

private lemma continuous_ultrafilter_map {α β : Type*} (f : α → β) :
    Continuous (Ultrafilter.map f) :=
  ultrafilterBasis_is_basis.continuous_iff.mpr <| Set.forall_mem_range.mpr fun s ↦ by
    simpa [Set.preimage] using ultrafilter_isOpen_basic (f ⁻¹' s)

private lemma ultrafilter_map_add {S T : Type*} [Add S] [Add T] (f : S →ₙ+ T)
    (p q : Ultrafilter S) : (p + q).map f = p.map f + q.map f := by
  refine Ultrafilter.ext fun A ↦ ?_
  change (∀ᶠ x in ↑(p + q), f x ∈ A) ↔ (∀ᶠ y in ↑(p.map f + q.map f), y ∈ A)
  simp only [Ultrafilter.eventually_add, Ultrafilter.coe_map, Filter.eventually_map, map_add]

private def ultrafilterAddMulHom {S T : Type*} [Add S] [Add T] (f : S →ₙ+ T) :
    Multiplicative (Ultrafilter S) →ₙ* Multiplicative (Ultrafilter T) where
  toFun r := Multiplicative.ofAdd (r.toAdd.map f)
  map_mul' r₁ r₂ := congrArg Multiplicative.ofAdd (ultrafilter_map_add f r₁.toAdd r₂.toAdd)

private lemma mem_addMinimalIdeal_iff_ofAdd {S : Type*} [Add S] {x : S} :
    x ∈ AddSemigroup.minimalIdeal S ↔
      Multiplicative.ofAdd x ∈ Semigroup.minimalIdeal (Multiplicative S) := by
  rw [← AddSemigroup.preimage_minimalIdeal_multiplicative]; rfl

private lemma addIsMinimalIdempotentElem_iff_mem_minimalIdeal {S : Type*}
    [AddSemigroup S] [TopologicalSpace S] [CompactSpace S] [T2Space S]
    [IsRightTopologicalSemigroup (Multiplicative S)] {e : S} :
    AddSemigroup.IsMinimalIdempotentElem e ↔ e ∈ AddSemigroup.minimalIdeal S ∧ e + e = e := by
  rw [← AddSemigroup.isMinimalIdempotentElem_multiplicative_iff,
    Semigroup.isMinimalIdempotentElem_iff_mem_minimalIdeal, mem_addMinimalIdeal_iff_ofAdd]
  exact and_congr Iff.rfl ⟨fun h ↦ Multiplicative.ofAdd.injective h.eq,
    fun h ↦ by rw [IsIdempotentElem, ← ofAdd_add, h]⟩

private def piMultiplicativeMulEquiv (u : ℕ) (S : Type*) [Add S] :
    Multiplicative (Fin u → S) ≃* (Fin u → Multiplicative S) where
  toFun x i := Multiplicative.ofAdd (x.toAdd i)
  invFun y := Multiplicative.ofAdd (fun i ↦ (y i).toAdd)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private lemma minimalIdeal_fin_pi {u : ℕ} {U : Type*} [Semigroup U] [TopologicalSpace U]
    [CompactSpace U] [T2Space U] [IsRightTopologicalSemigroup U] [Nonempty U] :
    Semigroup.minimalIdeal (Fin u → U) =
      {q : Fin u → U | ∀ i : Fin u, q i ∈ Semigroup.minimalIdeal U} := by
  have hproj : ∀ q ∈ Semigroup.minimalIdeal (Fin u → U),
      ∀ i : Fin u, q i ∈ Semigroup.minimalIdeal U := fun q hq i ↦ by
    let π : (Fin u → U) →ₙ* U := ⟨fun x ↦ x i, fun _ _ ↦ rfl⟩
    rw [← image_minimalIdeal_eq_of_surjective π (fun y ↦ ⟨fun _ ↦ y, rfl⟩)]
    exact ⟨q, hq, rfl⟩
  ext q; simp only [Set.mem_ofPred_eq]
  refine ⟨hproj q, fun hq ↦ ?_⟩
  obtain ⟨m₀, hm₀K⟩ := Semigroup.minimalIdeal_nonempty (S := Fin u → U)
  obtain ⟨M, hM, hm₀M⟩ := Semigroup.mem_minimalIdeal_iff.mp hm₀K
  have hex : ∀ i : Fin u, ∃ p_i : U, (p_i * m₀ i) * q i = q i := fun i ↦ by
    obtain ⟨N, hN, hm₀N⟩ := Semigroup.mem_minimalIdeal_iff.mp (hproj m₀ hm₀K i)
    have hLi : Semigroup.IsMinimalLeftIdeal U (Semigroup.principalLeftIdeal (m₀ i)) := by
      rwa [hN.principalLeftIdeal_eq_of_mem hm₀N]
    obtain ⟨J, hJ, hqiJ⟩ := Semigroup.mem_minimalIdeal_iff.mp (hq i)
    have hKi := hLi.image_mul_right (q i)
    have heq : (· * q i) '' Semigroup.principalLeftIdeal (m₀ i) = J :=
      hJ.eq_of_subset (by rintro _ ⟨w, _, rfl⟩; exact hJ.mul_mem w hqiJ) hKi.isLeftIdeal
    obtain ⟨w, ⟨p_i, rfl⟩, hwp⟩ := heq ▸ hqiJ
    exact ⟨p_i, hwp⟩
  choose p hp using hex
  exact (funext hp : (p * m₀) * q = q) ▸
    Semigroup.isTwoSidedIdeal_minimalIdeal.mul_right (hM.subset_minimalIdeal (hM.mul_mem p hm₀M)) q

/-- The minimal ideal of `(βℤ[i])^u` equals the `u`-fold product `(K(βℤ[i]))^u`. -/
theorem minimalIdeal_pi_ultrafilter_gaussianInt (u : ℕ) :
    AddSemigroup.minimalIdeal (Fin u → Ultrafilter GaussianInt) =
      {q : Fin u → Ultrafilter GaussianInt |
        ∀ i : Fin u, q i ∈ AddSemigroup.minimalIdeal (Ultrafilter GaussianInt)} := by
  ext q
  rw [mem_addMinimalIdeal_iff_ofAdd,
    ← mem_minimalIdeal_mulEquiv_iff (piMultiplicativeMulEquiv u (Ultrafilter GaussianInt)),
    minimalIdeal_fin_pi]
  simp only [Set.mem_ofPred_eq]
  exact forall_congr' fun _ ↦ mem_addMinimalIdeal_iff_ofAdd.symm

private def coordMapMulHom {S : Type*} [AddSemigroup S] {u : ℕ}
    (φ : S →ₙ+ (Fin u → GaussianInt)) :
    Multiplicative (Ultrafilter S) →ₙ* (Fin u → Multiplicative (Ultrafilter GaussianInt)) where
  toFun r i := Multiplicative.ofAdd (r.toAdd.map (fun s ↦ φ s i))
  map_mul' r₁ r₂ := funext fun i ↦ congrArg Multiplicative.ofAdd <|
    ultrafilter_map_add ⟨fun s ↦ φ s i, fun a b ↦ congrFun (map_add φ a b) i⟩ r₁.toAdd r₂.toAdd

private lemma continuous_coordMapMulHom {S : Type*} [AddSemigroup S] {u : ℕ}
    (φ : S →ₙ+ (Fin u → GaussianInt)) : Continuous (coordMapMulHom φ) :=
  continuous_pi fun i ↦ Homeomorph.ofAdd.continuous.comp
    ((continuous_ultrafilter_map fun s ↦ φ s i).comp Homeomorph.ofAdd.symm.continuous)

private lemma image_minimalIdeal_coordMap_eq {S : Type*} [AddSemigroup S] {u : ℕ}
    (φ : S →ₙ+ (Fin u → GaussianInt))
    (hne : ((Set.range (fun r : Ultrafilter S ↦ fun i : Fin u ↦ r.map (fun s ↦ φ s i))) ∩
      {q : Fin u → Ultrafilter GaussianInt |
        ∀ i : Fin u, q i ∈ AddSemigroup.minimalIdeal (Ultrafilter GaussianInt)}).Nonempty) :
    (fun r : Ultrafilter S ↦ fun i : Fin u ↦ r.map (fun s ↦ φ s i)) ''
        AddSemigroup.minimalIdeal (Ultrafilter S) =
      Set.range (fun r : Ultrafilter S ↦ fun i : Fin u ↦ r.map (fun s ↦ φ s i)) ∩
        {q : Fin u → Ultrafilter GaussianInt |
          ∀ i : Fin u, q i ∈ AddSemigroup.minimalIdeal (Ultrafilter GaussianInt)} := by
  let ψ := coordMapMulHom φ
  have hT_cl : IsClosed (ψ.srange : Set (Fin u → Multiplicative (Ultrafilter GaussianInt))) :=
    (isCompact_range (continuous_coordMapMulHom φ)).isClosed
  have _ : CompactSpace ψ.srange := isCompact_iff_compactSpace.mp hT_cl.isCompact
  obtain ⟨q₀, ⟨r₀, hr₀⟩, hq₀K⟩ := hne
  have hq₀M_K : (fun i ↦ Multiplicative.ofAdd (q₀ i)) ∈
      Semigroup.minimalIdeal (Fin u → Multiplicative (Ultrafilter GaussianInt)) := by
    rw [minimalIdeal_fin_pi]; exact fun i ↦ mem_addMinimalIdeal_iff_ofAdd.mp (hq₀K i)
  have hT_ne : ((ψ.srange : Set (Fin u → Multiplicative (Ultrafilter GaussianInt))) ∩
      Semigroup.minimalIdeal (Fin u → Multiplicative (Ultrafilter GaussianInt))).Nonempty :=
    ⟨fun i ↦ Multiplicative.ofAdd (q₀ i),
      ⟨Multiplicative.ofAdd r₀, funext fun i ↦ congrArg Multiplicative.ofAdd (congrFun hr₀ i)⟩,
      hq₀M_K⟩
  have himg := image_minimalIdeal_eq_of_surjective ψ.srangeRestrict ψ.srangeRestrict_surjective
  ext q; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p, hpK, rfl⟩
    refine ⟨⟨p, rfl⟩, fun i ↦ mem_addMinimalIdeal_iff_ofAdd.mpr ?_⟩
    have hψp_T : ψ.srangeRestrict (Multiplicative.ofAdd p) ∈ Semigroup.minimalIdeal ψ.srange :=
      himg ▸ ⟨Multiplicative.ofAdd p, mem_addMinimalIdeal_iff_ofAdd.mp hpK, rfl⟩
    have hψp_V := (mem_minimalIdeal_subsemigroup_iff hT_cl hT_ne
      (ψ.srangeRestrict (Multiplicative.ofAdd p)).2).mp hψp_T
    rw [minimalIdeal_fin_pi] at hψp_V; exact hψp_V i
  · rintro ⟨⟨r, rfl⟩, hqK⟩
    have hψr_V : ψ (Multiplicative.ofAdd r) ∈
        Semigroup.minimalIdeal (Fin u → Multiplicative (Ultrafilter GaussianInt)) := by
      rw [minimalIdeal_fin_pi]; exact fun i ↦ mem_addMinimalIdeal_iff_ofAdd.mp (hqK i)
    have hψr_T : ψ.srangeRestrict (Multiplicative.ofAdd r) ∈ Semigroup.minimalIdeal ψ.srange :=
      (mem_minimalIdeal_subsemigroup_iff hT_cl hT_ne ⟨Multiplicative.ofAdd r, rfl⟩).mpr hψr_V
    obtain ⟨pM, hpMK, hpMeq⟩ := himg ▸ hψr_T
    exact ⟨pM.toAdd, mem_addMinimalIdeal_iff_ofAdd.mpr hpMK, funext fun i ↦
      Multiplicative.ofAdd.injective (congrFun (congrArg Subtype.val hpMeq) i)⟩

/-- Any tuple in `(K(βℤ[i]))^u` lying in the coordinatewise image of `βS` under an additive
homomorphism `φ : S →ₙ+ (Fin u → GaussianInt)` lifts to an element of `K(βS)`. -/
theorem exists_minimalIdeal_lift_pi {S : Type*} [AddSemigroup S] {u : ℕ}
    (φ : S →ₙ+ (Fin u → GaussianInt)) {q : Fin u → Ultrafilter GaussianInt}
    (hq : ∀ i : Fin u, q i ∈ AddSemigroup.minimalIdeal (Ultrafilter GaussianInt))
    (hr : ∃ r : Ultrafilter S, ∀ i : Fin u, r.map (fun s ↦ φ s i) = q i) :
    ∃ p ∈ AddSemigroup.minimalIdeal (Ultrafilter S),
      ∀ i : Fin u, p.map (fun s ↦ φ s i) = q i := by
  obtain ⟨r₀, hr₀⟩ := hr
  have hmem : q ∈ Set.range (fun r : Ultrafilter S ↦ fun i : Fin u ↦ r.map (fun s ↦ φ s i)) ∩
      {q' | ∀ i : Fin u, q' i ∈ AddSemigroup.minimalIdeal (Ultrafilter GaussianInt)} :=
    ⟨⟨r₀, funext hr₀⟩, hq⟩
  rw [← image_minimalIdeal_coordMap_eq φ ⟨q, hmem⟩] at hmem
  obtain ⟨p, hpK, hpq⟩ := hmem
  exact ⟨p, hpK, fun i ↦ congrFun hpq i⟩

/-- Any tuple of minimal idempotents in `(βℤ[i])^u` lying in the coordinatewise image of `βS`
under `φ : S →ₙ+ (Fin u → GaussianInt)` lifts to a minimal additive idempotent of `βS`. -/
theorem exists_minimalIdempotent_lift_pi {S : Type*} [AddSemigroup S] {u : ℕ}
    (φ : S →ₙ+ (Fin u → GaussianInt)) {q : Fin u → Ultrafilter GaussianInt}
    (hq : ∀ i : Fin u, q i ∈ AddSemigroup.minimalIdeal (Ultrafilter GaussianInt))
    (hq_idem : ∀ i : Fin u, q i + q i = q i)
    (hr : ∃ r : Ultrafilter S, ∀ i : Fin u, r.map (fun s ↦ φ s i) = q i) :
    ∃ p : Ultrafilter S, AddSemigroup.IsMinimalIdempotentElem p ∧
      ∀ i : Fin u, p.map (fun s ↦ φ s i) = q i := by
  obtain ⟨r₀, hr₀⟩ := hr
  let ψ := coordMapMulHom φ
  have hcont : Continuous ψ := continuous_coordMapMulHom φ
  have hT_cl : IsClosed (ψ.srange : Set (Fin u → Multiplicative (Ultrafilter GaussianInt))) :=
    (isCompact_range hcont).isClosed
  have _ : CompactSpace ψ.srange := isCompact_iff_compactSpace.mp hT_cl.isCompact
  let qM : Fin u → Multiplicative (Ultrafilter GaussianInt) := fun i ↦ Multiplicative.ofAdd (q i)
  have hqM_K : qM ∈ Semigroup.minimalIdeal (Fin u → Multiplicative (Ultrafilter GaussianInt)) := by
    rw [minimalIdeal_fin_pi]; exact fun i ↦ mem_addMinimalIdeal_iff_ofAdd.mp (hq i)
  have hqM_T : qM ∈ ψ.srange :=
    ⟨Multiplicative.ofAdd r₀, funext fun i ↦ congrArg Multiplicative.ofAdd (hr₀ i)⟩
  have hqT_K : (⟨qM, hqM_T⟩ : ψ.srange) ∈ Semigroup.minimalIdeal ψ.srange :=
    (mem_minimalIdeal_subsemigroup_iff hT_cl ⟨qM, hqM_T, hqM_K⟩ hqM_T).mpr hqM_K
  have hqT_idem : IsIdempotentElem (⟨qM, hqM_T⟩ : ψ.srange) :=
    Subtype.ext <| funext fun i ↦ congrArg Multiplicative.ofAdd (hq_idem i)
  obtain ⟨eM, heMK, heM_idem, heMeq⟩ := exists_minimalIdempotent_lift_of_surjective
    ψ.srangeRestrict (hcont.subtype_mk _) ψ.srangeRestrict_surjective hqT_K hqT_idem
  exact ⟨eM.toAdd, addIsMinimalIdempotentElem_iff_mem_minimalIdeal.mpr
      ⟨mem_addMinimalIdeal_iff_ofAdd.mpr heMK, congrArg Multiplicative.toAdd heM_idem.eq⟩,
    fun i ↦ Multiplicative.ofAdd.injective (congrFun (congrArg Subtype.val heMeq) i)⟩

/-! ### 3. Arithmetic Properties of `Ultrafilter GaussianInt` -/

/-- Every additive idempotent ultrafilter `q` on `GaussianInt` concentrates on the multiples of
every nonzero Gaussian integer `r`. -/
theorem dvd_mem_of_isIdempotentElem {r : GaussianInt} (hr : r ≠ 0)
    {q : Ultrafilter GaussianInt} (hq : q + q = q) :
    {z : GaussianInt | r ∣ z} ∈ q := by
  let Q := GaussianInt ⧸ Ideal.span {r}
  let _ : Finite Q := finite_quotient_span_singleton r hr
  let mkHom : GaussianInt →ₙ+ Q := (Ideal.Quotient.mk (Ideal.span {r})).toAddMonoidHom.toAddHom
  let qQ : Ultrafilter Q := q.map mkHom
  have hqQ_idem : qQ + qQ = qQ := by dsimp [qQ]; rw [← ultrafilter_map_add, hq]
  have hnot_rem : qQ ∉ Ultrafilter.remainderSet Q := by
    rw [Ultrafilter.remainderSet_eq_empty_of_finite]; exact Set.notMem_empty qQ
  rw [Ultrafilter.mem_remainderSet_iff] at hnot_rem; push Not at hnot_rem
  obtain ⟨x, hx⟩ := hnot_rem
  have hxx : x + x = x :=
    Ultrafilter.pure_injective (by rw [← Ultrafilter.pure_add_pure, ← hx, hqQ_idem])
  have hx0 : x = 0 := by simpa [add_sub_cancel_right] using congrArg (· - x) hxx
  have hmem0 : ({0} : Set Q) ∈ qQ := by rw [hx, hx0]; exact Ultrafilter.mem_pure.mpr rfl
  refine Filter.mem_of_superset (Ultrafilter.mem_map.mp hmem0) fun z hz ↦ ?_
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hz
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)

/-- Every ultrafilter in `AddSemigroup.minimalIdeal (Ultrafilter GaussianInt)` concentrates on
Gaussian integers of norm strictly exceeding any given bound `R : ℕ`. -/
theorem norm_gt_mem_of_mem_minimalIdeal {p : Ultrafilter GaussianInt}
    (hp : p ∈ AddSemigroup.minimalIdeal (Ultrafilter GaussianInt)) (R : ℕ) :
    {z : GaussianInt | (R : ℤ) < z.norm} ∈ p := by
  let _ : Infinite GaussianInt :=
    Infinite.of_injective (fun n : ℤ ↦ (n : GaussianInt)) Int.cast_injective
  have hrem : p ∈ Ultrafilter.remainderSet GaussianInt :=
    Ultrafilter.addMinimalIdeal_subset_remainderSet_of_isCancelAdd hp
  have hfin : {z : GaussianInt | z.norm ≤ (R : ℤ)}.Finite := by
    refine (((Set.finite_Icc (-(R : ℤ)) (R : ℤ)).prod
      (Set.finite_Icc (-(R : ℤ)) (R : ℤ))).image
      (fun ab : ℤ × ℤ ↦ (⟨ab.1, ab.2⟩ : GaussianInt))).subset fun z hz ↦ ?_
    have hnorm : z.re * z.re + z.im * z.im ≤ (R : ℤ) := by simpa [Zsqrtd.norm] using hz
    exact ⟨(z.re, z.im), ⟨Set.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩,
      Set.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩⟩, by ext <;> rfl⟩
  have hnot := Ultrafilter.mem_remainderSet_iff_not_mem_of_finite.mp hrem _ hfin
  exact Filter.mem_of_superset (Ultrafilter.compl_mem_iff_notMem.mpr hnot) fun _ hz ↦ by
    simpa using hz

/-- Every ultrafilter in `AddSemigroup.minimalIdeal (Ultrafilter (Fin v → GaussianInt))`
concentrates on vectors with all coordinates nonzero. -/
theorem nonzero_vec_mem_of_mem_minimalIdeal {v : ℕ}
    {p : Ultrafilter (Fin v → GaussianInt)}
    (hp : p ∈ AddSemigroup.minimalIdeal (Ultrafilter (Fin v → GaussianInt))) :
    {z : Fin v → GaussianInt | ∀ j : Fin v, z j ≠ 0} ∈ p := by
  have hcoord : ∀ j : Fin v, {z : Fin v → GaussianInt | z j ≠ 0} ∈ p := fun j ↦ by
    let π_j := ultrafilterAddMulHom (⟨fun z : Fin v → GaussianInt ↦ z j, fun _ _ ↦ rfl⟩)
    have hsurj : Function.Surjective π_j := fun q ↦
      ⟨Multiplicative.ofAdd (q.toAdd.map fun w _ ↦ w), by
        change Multiplicative.ofAdd ((q.toAdd.map fun w _ ↦ w).map fun z ↦ z j) = q
        rw [Ultrafilter.map_map]; exact congrArg Multiplicative.ofAdd (Ultrafilter.map_id' q.toAdd)⟩
    have himg : π_j (Multiplicative.ofAdd p) ∈
        Semigroup.minimalIdeal (Multiplicative (Ultrafilter GaussianInt)) := by
      rw [← image_minimalIdeal_eq_of_surjective π_j hsurj]
      exact ⟨Multiplicative.ofAdd p, mem_addMinimalIdeal_iff_ofAdd.mp hp, rfl⟩
    exact Ultrafilter.mem_map.mp
      (compl_singleton_zero_mem_of_mem_minimalIdeal (mem_addMinimalIdeal_iff_ofAdd.mpr himg))
  exact Filter.mem_of_superset
    ((Filter.biInter_finset_mem Finset.univ).mpr fun j _ ↦ hcoord j)
    fun z hz j ↦ Set.mem_iInter₂.mp hz j (Finset.mem_univ j)

private lemma map_mul_injective {c : GaussianInt} (hc : c ≠ 0) :
    Function.Injective (Ultrafilter.map (c * ·)) := by
  intro p₁ p₂ hp; ext A
  have hinj : Function.Injective (c * ·) := mul_right_injective₀ hc
  rw [show (A ∈ p₁) = ((c * ·) '' A ∈ p₁.map (c * ·)) from
      propext (by rw [Ultrafilter.mem_map, Set.preimage_image_eq A hinj]),
    show (A ∈ p₂) = ((c * ·) '' A ∈ p₂.map (c * ·)) from
      propext (by rw [Ultrafilter.mem_map, Set.preimage_image_eq A hinj]), hp]

private lemma range_map_mul {c : GaussianInt} (hc : c ≠ 0) :
    Set.range (Ultrafilter.map (c * ·)) =
      {q : Ultrafilter GaussianInt | {z : GaussianInt | c ∣ z} ∈ q} := by
  have hinj : Function.Injective (c * ·) := mul_right_injective₀ hc
  have hrange : Set.range (c * ·) = {z : GaussianInt | c ∣ z} := by
    ext z; simp only [Set.mem_range, Set.mem_ofPred_eq, dvd_iff_exists_eq_mul_right, eq_comm]
  ext q; simp only [Set.mem_range, Set.mem_ofPred_eq]
  refine ⟨fun ⟨p, hp⟩ ↦ hp ▸ Ultrafilter.mem_map.mpr
      (Filter.mem_of_superset Filter.univ_mem fun x _ ↦ ⟨x, rfl⟩), fun hq ↦ ?_⟩
  have hlarge : Set.range (c * ·) ∈ q := hrange ▸ hq
  refine ⟨q.comap hinj hlarge, Ultrafilter.ext fun A ↦ ?_⟩
  rw [Ultrafilter.mem_map, Ultrafilter.mem_comap, Set.image_preimage_eq_inter_range]
  exact ⟨fun h ↦ Filter.mem_of_superset h Set.inter_subset_left,
    fun h ↦ Filter.inter_mem h hlarge⟩

/-- Pushforward under left multiplication by a nonzero Gaussian integer `c` preserves and reflects
membership in `AddSemigroup.minimalIdeal (Ultrafilter GaussianInt)`. -/
theorem map_mul_mem_minimalIdeal_iff {c : GaussianInt} (hc : c ≠ 0)
    {p : Ultrafilter GaussianInt} :
    p.map (c * ·) ∈ AddSemigroup.minimalIdeal (Ultrafilter GaussianInt) ↔
      p ∈ AddSemigroup.minimalIdeal (Ultrafilter GaussianInt) := by
  let ψ := ultrafilterAddMulHom ⟨(c * ·), mul_add c⟩
  have hcont : Continuous ψ := Homeomorph.ofAdd.continuous.comp
    ((continuous_ultrafilter_map (c * ·)).comp Homeomorph.ofAdd.symm.continuous)
  have hinj : Function.Injective ψ := fun r₁ r₂ h ↦
    Multiplicative.toAdd.injective (map_mul_injective hc (Multiplicative.ofAdd.injective h))
  have hT_cl : IsClosed (ψ.srange : Set (Multiplicative (Ultrafilter GaussianInt))) :=
    (isCompact_range hcont).isClosed
  obtain ⟨e, he⟩ :=
    AddSemigroup.exists_isMinimalIdempotentElem_of_multiplicative (S := Ultrafilter GaussianInt)
  have he_mem : e ∈ {q : Ultrafilter GaussianInt | {z : GaussianInt | c ∣ z} ∈ q} :=
    dvd_mem_of_isIdempotentElem hc he.add_self
  rw [← range_map_mul hc] at he_mem
  obtain ⟨e₀, he₀⟩ := he_mem
  have heM_T : Multiplicative.ofAdd e ∈ ψ.srange :=
    ⟨Multiplicative.ofAdd e₀, congrArg Multiplicative.ofAdd he₀⟩
  have heM_K : Multiplicative.ofAdd e ∈
      Semigroup.minimalIdeal (Multiplicative (Ultrafilter GaussianInt)) :=
    mem_addMinimalIdeal_iff_ofAdd.mp (addIsMinimalIdempotentElem_iff_mem_minimalIdeal.mp he).1
  let iso : Multiplicative (Ultrafilter GaussianInt) ≃* ψ.srange :=
    MulEquiv.ofBijective ψ.srangeRestrict
      ⟨fun a b hab ↦ hinj (congrArg Subtype.val hab), ψ.srangeRestrict_surjective⟩
  rw [mem_addMinimalIdeal_iff_ofAdd, mem_addMinimalIdeal_iff_ofAdd]
  change ψ (Multiplicative.ofAdd p) ∈ Semigroup.minimalIdeal _ ↔ _
  rw [← mem_minimalIdeal_subsemigroup_iff hT_cl ⟨Multiplicative.ofAdd e, heM_T, heM_K⟩
    ⟨Multiplicative.ofAdd p, rfl⟩]
  exact mem_minimalIdeal_mulEquiv_iff iso (x := Multiplicative.ofAdd p)

/-- Pushforward under left multiplication by a nonzero Gaussian integer `c` preserves and reflects
minimal additive idempotents in `Ultrafilter GaussianInt`. -/
theorem map_mul_isMinimalIdempotentElem_iff {c : GaussianInt} (hc : c ≠ 0)
    {p : Ultrafilter GaussianInt} :
    AddSemigroup.IsMinimalIdempotentElem (p.map (c * ·)) ↔
      AddSemigroup.IsMinimalIdempotentElem p := by
  have hadd : (p + p).map (c * ·) = p.map (c * ·) + p.map (c * ·) :=
    ultrafilter_map_add ⟨(c * ·), mul_add c⟩ p p
  rw [addIsMinimalIdempotentElem_iff_mem_minimalIdeal,
    addIsMinimalIdempotentElem_iff_mem_minimalIdeal,
    map_mul_mem_minimalIdeal_iff hc, ← hadd, (map_mul_injective hc).eq_iff]

/-- Every minimal additive idempotent `q` of `Ultrafilter GaussianInt` is the image `p.map (c * ·)`
of a unique minimal additive idempotent `p` for each nonzero `c : GaussianInt`. -/
theorem exists_minimalIdempotent_map_mul {c : GaussianInt} (hc : c ≠ 0)
    {q : Ultrafilter GaussianInt} (hq : AddSemigroup.IsMinimalIdempotentElem q) :
    ∃! p : Ultrafilter GaussianInt,
      AddSemigroup.IsMinimalIdempotentElem p ∧ p.map (c * ·) = q := by
  have hdvd : q ∈ {r : Ultrafilter GaussianInt | {z : GaussianInt | c ∣ z} ∈ r} :=
    dvd_mem_of_isIdempotentElem hc hq.add_self
  rw [← range_map_mul hc] at hdvd; obtain ⟨p, rfl⟩ := hdvd
  exact ⟨p, ⟨(map_mul_isMinimalIdempotentElem_iff hc).mp hq, rfl⟩,
    fun r ⟨_, hr⟩ ↦ map_mul_injective hc hr⟩

/-! ### 4. Coordinatewise Matrix Ultrafilter Extension and Minimal-Ideal Inclusion -/

/-- Coordinatewise Stone-Čech ultrafilter extension `β(ℤ[i]^v) → (βℤ[i])^u` of left multiplication
by `A : Matrix (Fin u) (Fin v) GaussianInt`. -/
def tildePhi {u v : ℕ} (A : Matrix (Fin u) (Fin v) GaussianInt)
    (p : Ultrafilter (Fin v → GaussianInt)) : Fin u → Ultrafilter GaussianInt :=
  fun i ↦ p.map (fun x ↦ (A.mulVec x) i)

/-- Definitional formula for `tildePhi`. -/
theorem tildePhi_def {u v : ℕ} (A : Matrix (Fin u) (Fin v) GaussianInt) :
    tildePhi A = fun p i ↦ p.map (fun x ↦ (A.mulVec x) i) := by rfl

/-- Coordinate evaluation of `tildePhi`. -/
@[simp, grind =] theorem tildePhi_apply {u v : ℕ} (A : Matrix (Fin u) (Fin v) GaussianInt)
    (p : Ultrafilter (Fin v → GaussianInt)) (i : Fin u) :
    tildePhi A p i = p.map (fun x ↦ (A.mulVec x) i) := by rfl

/-- `tildePhi A` is an additive semigroup homomorphism on `Ultrafilter (Fin v → GaussianInt)`. -/
theorem tildePhi_add {u v : ℕ} (A : Matrix (Fin u) (Fin v) GaussianInt)
    (p q : Ultrafilter (Fin v → GaussianInt)) :
    tildePhi A (p + q) = tildePhi A p + tildePhi A q :=
  funext fun i ↦
    ultrafilter_map_add ⟨fun x ↦ (A.mulVec x) i, fun x y ↦ by simp [Matrix.mulVec_add]⟩ p q

/-- `tildePhi A` is continuous with respect to the Stone-Čech and product topologies. -/
theorem continuous_tildePhi {u v : ℕ} (A : Matrix (Fin u) (Fin v) GaussianInt) :
    Continuous (tildePhi A) :=
  continuous_pi fun i ↦ continuous_ultrafilter_map fun x ↦ (A.mulVec x) i

/-- On principal ultrafilters, `tildePhi A` evaluates `A.mulVec` coordinatewise. -/
@[simp] theorem tildePhi_pure {u v : ℕ} (A : Matrix (Fin u) (Fin v) GaussianInt)
    (x : Fin v → GaussianInt) :
    tildePhi A (pure x) = fun i ↦ pure ((A.mulVec x) i) := by
  funext i; simp [tildePhi_apply]

/-- `tildePhi A` coincides with the canonical Stone-Čech continuous extension `Ultrafilter.extend`
of `x ↦ fun i ↦ pure ((A.mulVec x) i)`. -/
theorem ultrafilter_extend_eq_tildePhi {u v : ℕ} (A : Matrix (Fin u) (Fin v) GaussianInt) :
    Ultrafilter.extend (fun x : Fin v → GaussianInt ↦
      fun i : Fin u ↦ (pure ((A.mulVec x) i) : Ultrafilter GaussianInt)) = tildePhi A :=
  (continuous_ultrafilter_extend _).ext_on denseRange_pure (continuous_tildePhi A)
    fun _ ⟨x, hx⟩ ↦ by subst hx; simp

/-- If `A : Matrix (Fin u) (Fin v) GaussianInt` maps at least one vector `z : Fin v → GaussianInt`
to a vector with all coordinates nonzero, then the range of `tildePhi A` intersects
`(K(βℤ[i]))^u`. -/
theorem range_tildePhi_inter_minimalIdeal_nonempty {u v : ℕ}
    {A : Matrix (Fin u) (Fin v) GaussianInt}
    (hz : ∃ z : Fin v → GaussianInt, ∀ i : Fin u, (A.mulVec z) i ≠ 0) :
    (Set.range (tildePhi A) ∩
      {q : Fin u → Ultrafilter GaussianInt |
        ∀ i : Fin u, q i ∈ AddSemigroup.minimalIdeal (Ultrafilter GaussianInt)}).Nonempty := by
  obtain ⟨z, hz⟩ := hz
  obtain ⟨p₀, hp₀⟩ :=
    AddSemigroup.exists_isMinimalIdempotentElem_of_multiplicative (S := Ultrafilter GaussianInt)
  have hp₀K : p₀ ∈ AddSemigroup.minimalIdeal (Ultrafilter GaussianInt) :=
    (addIsMinimalIdempotentElem_iff_mem_minimalIdeal.mp hp₀).1
  let p : Ultrafilter (Fin v → GaussianInt) := p₀.map fun a j ↦ a * z j
  refine ⟨tildePhi A p, ⟨p, rfl⟩, fun i ↦ ?_⟩
  have hcomp : tildePhi A p i = p₀.map ((A.mulVec z) i * ·) := by
    rw [tildePhi_apply, Ultrafilter.map_map]
    congr 1; funext a
    simp only [Function.comp_apply, Matrix.mulVec, dotProduct]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  exact hcomp ▸ (map_mul_mem_minimalIdeal_iff (hz i)).mpr hp₀K

/-- If `A : Matrix (Fin u) (Fin v) GaussianInt` maps at least one vector `z : Fin v → GaussianInt`
to a vector with all coordinates nonzero, then `tildePhi A` sends `K(β(ℤ[i]^v))` into
`(K(βℤ[i]))^u`. -/
theorem image_minimalIdeal_tildePhi_subset {u v : ℕ}
    {A : Matrix (Fin u) (Fin v) GaussianInt}
    (hz : ∃ z : Fin v → GaussianInt, ∀ i : Fin u, (A.mulVec z) i ≠ 0) :
    tildePhi A '' AddSemigroup.minimalIdeal (Ultrafilter (Fin v → GaussianInt)) ⊆
      {q : Fin u → Ultrafilter GaussianInt |
        ∀ i : Fin u, q i ∈ AddSemigroup.minimalIdeal (Ultrafilter GaussianInt)} := by
  let φ : (Fin v → GaussianInt) →ₙ+ (Fin u → GaussianInt) := ⟨A.mulVec, Matrix.mulVec_add A⟩
  have hφ : tildePhi A = fun r i ↦ r.map (fun s ↦ φ s i) := by funext r i; simp [tildePhi_apply, φ]
  rw [hφ, image_minimalIdeal_coordMap_eq φ (hφ ▸ range_tildePhi_inter_minimalIdeal_nonempty hz)]
  exact Set.inter_subset_right

/-- Specialization of `image_minimalIdeal_tildePhi_subset` when `A.mulVec` maps every coordinatewise
nonzero vector to a coordinatewise nonzero vector. -/
theorem image_minimalIdeal_tildePhi_subset_of_maps_nonzero {u v : ℕ}
    {A : Matrix (Fin u) (Fin v) GaussianInt}
    (hA : ∀ z : Fin v → GaussianInt, (∀ j : Fin v, z j ≠ 0) → ∀ i : Fin u, (A.mulVec z) i ≠ 0) :
    tildePhi A '' AddSemigroup.minimalIdeal (Ultrafilter (Fin v → GaussianInt)) ⊆
      {q : Fin u → Ultrafilter GaussianInt |
        ∀ i : Fin u, q i ∈ AddSemigroup.minimalIdeal (Ultrafilter GaussianInt)} :=
  image_minimalIdeal_tildePhi_subset ⟨fun _ ↦ 1, hA (fun _ ↦ 1) fun _ ↦ one_ne_zero⟩

/-- Under `∃ z, ∀ i, (A.mulVec z) i ≠ 0`, `tildePhi A` sends every minimal additive idempotent of
`Ultrafilter (Fin v → GaussianInt)` coordinatewise to minimal additive idempotents of
`Ultrafilter GaussianInt`. -/
theorem isMinimalIdempotentElem_tildePhi_apply {u v : ℕ}
    {A : Matrix (Fin u) (Fin v) GaussianInt}
    (hz : ∃ z : Fin v → GaussianInt, ∀ i : Fin u, (A.mulVec z) i ≠ 0)
    {p : Ultrafilter (Fin v → GaussianInt)}
    (hp : AddSemigroup.IsMinimalIdempotentElem p) (i : Fin u) :
    AddSemigroup.IsMinimalIdempotentElem (tildePhi A p i) := by
  obtain ⟨hpK, hp_idem⟩ := addIsMinimalIdempotentElem_iff_mem_minimalIdeal.mp hp
  refine addIsMinimalIdempotentElem_iff_mem_minimalIdeal.mpr
    ⟨image_minimalIdeal_tildePhi_subset hz ⟨p, hpK, rfl⟩ i, ?_⟩
  change (tildePhi A p + tildePhi A p) i = tildePhi A p i
  rw [← tildePhi_add, hp_idem]

/-- Positive `2 × 2` Gaussian integer matrix witness `Matrix.of ![![1, 1], ![1, -1]]`: some input
vector maps to coordinatewise nonzero entries (so `image_minimalIdeal_tildePhi_subset` applies),
even though not every coordinatewise nonzero input vector maps to coordinatewise nonzero entries. -/
theorem tildePhi_minimalIdeal_witness :
    (∃ z : Fin 2 → GaussianInt,
      ∀ i : Fin 2, ((Matrix.of ![![(1 : GaussianInt), 1], ![1, -1]]).mulVec z) i ≠ 0) ∧
    ¬ (∀ z : Fin 2 → GaussianInt, (∀ j : Fin 2, z j ≠ 0) →
      ∀ i : Fin 2, ((Matrix.of ![![(1 : GaussianInt), 1], ![1, -1]]).mulVec z) i ≠ 0) ∧
    tildePhi (Matrix.of ![![(1 : GaussianInt), 1], ![1, -1]]) ''
        AddSemigroup.minimalIdeal (Ultrafilter (Fin 2 → GaussianInt)) ⊆
      {q : Fin 2 → Ultrafilter GaussianInt |
        ∀ i : Fin 2, q i ∈ AddSemigroup.minimalIdeal (Ultrafilter GaussianInt)} := by
  have hz : ∃ z : Fin 2 → GaussianInt,
      ∀ i : Fin 2, ((Matrix.of ![![(1 : GaussianInt), 1], ![1, -1]]).mulVec z) i ≠ 0 := by
    refine ⟨![1, 0], fun i ↦ ?_⟩
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨hz, fun hall ↦ ?_, image_minimalIdeal_tildePhi_subset hz⟩
  have h1 := hall ![1, 1] (fun j ↦ by fin_cases j <;> exact one_ne_zero) 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1

/-- Counterexample to the literal `ℤ[i]^u` formulation of the matrix ultrafilter lemma on the
`1 × 1` zero matrix: `A.mulVec z ∈ Set.univ` holds for all `z`, yet `Set.range (tildePhi 0)` is
disjoint from `(K(βℤ[i]))^1` and `tildePhi 0 '' K(β(ℤ[i]^1))` is not contained in
`(K(βℤ[i]))^1`. -/
theorem errata_lemma_1_6_zero_matrix_counterexample :
    (∃ z : Fin 1 → GaussianInt,
      ∀ i : Fin 1, ((0 : Matrix (Fin 1) (Fin 1) GaussianInt).mulVec z) i ∈
        (Set.univ : Set GaussianInt)) ∧
    (∀ (z : Fin 1 → GaussianInt) (i : Fin 1),
      ((0 : Matrix (Fin 1) (Fin 1) GaussianInt).mulVec z) i ∈ (Set.univ : Set GaussianInt)) ∧
    Set.range (tildePhi (0 : Matrix (Fin 1) (Fin 1) GaussianInt)) ∩
      {q : Fin 1 → Ultrafilter GaussianInt |
        ∀ i : Fin 1, q i ∈ AddSemigroup.minimalIdeal (Ultrafilter GaussianInt)} = ∅ ∧
    ¬ (tildePhi (0 : Matrix (Fin 1) (Fin 1) GaussianInt) ''
        AddSemigroup.minimalIdeal (Ultrafilter (Fin 1 → GaussianInt)) ⊆
      {q : Fin 1 → Ultrafilter GaussianInt |
        ∀ i : Fin 1, q i ∈ AddSemigroup.minimalIdeal (Ultrafilter GaussianInt)}) := by
  have hdisj : Set.range (tildePhi (0 : Matrix (Fin 1) (Fin 1) GaussianInt)) ∩
      {q : Fin 1 → Ultrafilter GaussianInt |
        ∀ i : Fin 1, q i ∈ AddSemigroup.minimalIdeal (Ultrafilter GaussianInt)} = ∅ := by
    ext q
    simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false, not_and]
    rintro ⟨p, rfl⟩ hK
    have hp0 : tildePhi (0 : Matrix (Fin 1) (Fin 1) GaussianInt) p 0 = pure 0 := by
      rw [tildePhi_apply]
      refine Ultrafilter.ext fun s ↦ ?_
      simp only [Ultrafilter.mem_map, Matrix.zero_mulVec, Pi.zero_apply, Ultrafilter.mem_pure]
      exact ⟨fun hs ↦ let ⟨_, hx⟩ := Ultrafilter.nonempty_of_mem hs; hx,
        fun h0 ↦ Filter.mem_of_superset Filter.univ_mem fun _ _ ↦ h0⟩
    have h0K : (pure 0 : Ultrafilter GaussianInt) ∈
        AddSemigroup.minimalIdeal (Ultrafilter GaussianInt) := hp0 ▸ hK 0
    exact (Ultrafilter.mem_pure.mp (compl_singleton_zero_mem_of_mem_minimalIdeal h0K)) rfl
  refine ⟨⟨0, fun _ ↦ trivial⟩, fun _ _ ↦ trivial, hdisj, fun hsub ↦ ?_⟩
  obtain ⟨p, hpK⟩ := AddSemigroup.minimalIdeal_nonempty (S := Ultrafilter (Fin 1 → GaussianInt))
  have hmem : tildePhi (0 : Matrix (Fin 1) (Fin 1) GaussianInt) p ∈
      Set.range (tildePhi (0 : Matrix (Fin 1) (Fin 1) GaussianInt)) ∩
        {q : Fin 1 → Ultrafilter GaussianInt |
          ∀ i : Fin 1, q i ∈ AddSemigroup.minimalIdeal (Ultrafilter GaussianInt)} :=
    ⟨⟨p, rfl⟩, hsub ⟨p, hpK, rfl⟩⟩
  rw [hdisj] at hmem; exact hmem

end Papers.arxiv_2010_10305
