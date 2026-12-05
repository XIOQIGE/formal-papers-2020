module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimiliano Sala, Daniele Taufer, "The
   group structure of elliptic curves over Z/NZ", arXiv:2010.15543,
   https://arxiv.org/abs/2010.15543, DOI: https://doi.org/10.1515/jmc-2023-0025. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.QuotientRing
public import Papers.arxiv_2010_15543.EllipticCurveRing
public import Papers.arxiv_2010_15543.StrongRank

import TauCeti.Data.ZMod.Divisibility

/-!
# Product-Ring Splitting, CRT Splitting, and Characteristic-Two Counterexamples

This module formalizes Proposition 9, the Section 3 product-ring
splitting remark, and the characteristic-two counterexamples to Definition 7 over `ZMod 2` and
`ZMod 4` for *The group structure of elliptic curves over $\mathbb{Z}/N\mathbb{Z}$*
(`arXiv:2010.15543`, Massimiliano Sala and Daniele Taufer), under standard Lean axioms.

## Main declarations

* `instHasRankOneColumnCombinationProd`, `instHasRankOneColumnCombinationPi`: closure of
  `HasRankOneColumnCombination` under binary and indexed products of commutative rings.
* `RingPoint.prodAddEquiv`, `RingPoint.prodShortCurveAddEquiv`, `RingPoint.piAddEquiv`,
  `RingPoint.piShortCurveAddEquiv`: product-ring splitting isomorphisms for `RingPoint W`.
* `isElliptic_shortCurve_zmod_of_dvd`, `zmod_mul_addEquiv`, `washington_split_addEquiv`,
  `zmod_primeFactors_addEquiv`: Chinese Remainder Theorem splitting for elliptic curves over
  `ZMod (N₁ * N₂)` and prime-power decomposition over `ZMod N`.
* `bosmaLenstra_char_two_zmod2_counterexample`, `bosmaLenstra_char_two_zmod4_counterexample`:
  characteristic-two counterexamples where `paperDiscriminant 0 1` is a unit yet both
  Bosma–Lenstra addition laws vanish at `(0 : 1 : 1) + (0 : 1 : 1)`.

## Source correspondence

* Proposition 9 (, `main.tex` lines
  454–460): `zmod_mul_addEquiv`, `washington_split_addEquiv`, `zmod_primeFactors_addEquiv`.
* Section 3 product-ring remark (`main.tex` lines 803–810):
  `instHasRankOneColumnCombinationProd`, `instHasRankOneColumnCombinationPi`,
  `RingPoint.prodAddEquiv`, `RingPoint.prodShortCurveAddEquiv`, `RingPoint.piAddEquiv`,
  `RingPoint.piShortCurveAddEquiv`.

## Formalization Notes

* Definition 7 (`main.tex` lines 378–383) requires only `-(4A³ + 27B²) ∈ Rˣ`, omitting the factor
  `16` in `Δ = 16 · (-(4A³ + 27B²))`. Over `ZMod 2` and `ZMod 4`, `shortCurve 0 1` satisfies
  `IsUnit (paperDiscriminant 0 1)` yet `¬ (shortCurve 0 1).IsElliptic`, and both Bosma–Lenstra
  laws vanish at `P = Q = (0 : 1 : 1)` (`bosmaLenstra_char_two_zmod2_counterexample`,
  `bosmaLenstra_char_two_zmod4_counterexample`). The sharp ellipticity condition is
  `IsUnit (2 : R) ∧ IsUnit (paperDiscriminant A B)` (`isElliptic_shortCurve_iff`).
-/

public section

namespace Papers.arxiv_2010_15543

open scoped Matrix

/-! ### 1. Product-ring splitting -/

section ProductRings

private lemma isPrimitiveEntries_map {R S : Type*} [CommRing R] [CommRing S] {n m : ℕ}
    (f : R →+* S) {A : Matrix (Fin n) (Fin m) R} (hA : IsPrimitiveEntries A) :
    IsPrimitiveEntries (A.map f) :=
  isPrimitiveEntries_iff_isUnimodular.mpr
    (isUnimodular_comp_ringHom f (isPrimitiveEntries_iff_isUnimodular.mp hA))

private lemma isUnimodular_pi_ring_iff {ι : Type*} {R : ι → Type*} [∀ k, CommRing (R k)]
    {n : ℕ} {v : Fin n → ∀ k, R k} :
    Module.IsUnimodular (∀ k, R k) v ↔ ∀ k, Module.IsUnimodular (R k) (fun i ↦ v i k) := by
  refine ⟨fun hv k ↦ isUnimodular_comp_ringHom (Pi.evalRingHom R k) hv, fun h ↦ ?_⟩
  choose φ hφ using fun k ↦ Module.isUnimodular_iff.mp (h k)
  exact Module.isUnimodular_of_apply_eq_one
    (f := { toFun := fun w k ↦ φ k (fun i ↦ w i k)
            map_add' := fun x y ↦ funext fun k ↦ map_add (φ k) (fun i ↦ x i k) (fun i ↦ y i k)
            map_smul' := fun r x ↦ funext fun k ↦ map_smul (φ k) (r k) (fun i ↦ x i k) })
    (funext hφ)

private lemma isUnimodular_prod_ring_iff {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    {n : ℕ} {v : Fin n → R₁ × R₂} :
    Module.IsUnimodular (R₁ × R₂) v ↔
      Module.IsUnimodular R₁ (Prod.fst ∘ v) ∧ Module.IsUnimodular R₂ (Prod.snd ∘ v) := by
  refine ⟨fun hv ↦ ⟨isUnimodular_comp_ringHom (RingHom.fst R₁ R₂) hv,
      isUnimodular_comp_ringHom (RingHom.snd R₁ R₂) hv⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  obtain ⟨φ₁, hφ₁⟩ := Module.isUnimodular_iff.mp h₁
  obtain ⟨φ₂, hφ₂⟩ := Module.isUnimodular_iff.mp h₂
  exact Module.isUnimodular_of_apply_eq_one
    (f := { toFun := fun w ↦ (φ₁ (Prod.fst ∘ w), φ₂ (Prod.snd ∘ w))
            map_add' := fun x y ↦ Prod.ext (map_add φ₁ _ _) (map_add φ₂ _ _)
            map_smul' := fun r x ↦ Prod.ext (map_smul φ₁ r.1 _) (map_smul φ₂ r.2 _) })
    (Prod.ext hφ₁ hφ₂)

private lemma exists_isUnimodular_mulVec_of_map {R S : Type*} [CommRing R] [CommRing S]
    [HasRankOneColumnCombination S] {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {A : Matrix (Fin n) (Fin m) R} (hrk : strongRank A = 1) (hA : IsPrimitiveEntries A)
    (f : R →+* S) : ∃ c : Fin m → S, Module.IsUnimodular S (A.map f *ᵥ c) := by
  have hnt : Nontrivial R := by
    by_contra h; rw [not_nontrivial_iff_subsingleton] at h
    rw [strongRank_eq_zero_of_subsingleton] at hrk; exact Nat.zero_ne_one hrk
  have hmin := (strongRank_eq_one_iff_forall_det_fin_two_eq_zero hA).mp hrk
  rcases subsingleton_or_nontrivial S with _ | _
  · exact ⟨0, isUnimodular_pi_iff_span_eq_top.mpr (Subsingleton.elim _ _)⟩
  · have hAf : IsPrimitiveEntries (A.map f) := isPrimitiveEntries_map f hA
    have hmin_f : ∀ i₁ i₂ j₁ j₂,
        A.map f i₁ j₁ * A.map f i₂ j₂ - A.map f i₁ j₂ * A.map f i₂ j₁ = 0 := fun i₁ i₂ j₁ j₂ ↦ by
      simpa using congrArg f (hmin i₁ i₂ j₁ j₂)
    exact HasRankOneColumnCombination.exists_isUnimodular_mulVec hn hm _
      ((strongRank_eq_one_iff_forall_det_fin_two_eq_zero hAf).mpr hmin_f) hAf

/-- Any product of rings satisfying `HasRankOneColumnCombination` satisfies it too. -/
instance instHasRankOneColumnCombinationPi {ι : Type*} (R : ι → Type*)
    [∀ k, CommRing (R k)] [∀ k, HasRankOneColumnCombination (R k)] :
    HasRankOneColumnCombination (∀ k, R k) where
  exists_isUnimodular_mulVec _ _ hn hm A hrk hA := by
    choose ck hck using fun k ↦
      exists_isUnimodular_mulVec_of_map hn hm hrk hA (Pi.evalRingHom R k)
    refine ⟨fun j k ↦ ck k j, isUnimodular_pi_ring_iff.mpr fun k ↦ ?_⟩
    have heq : (fun i ↦ (A *ᵥ fun j k ↦ ck k j) i k) =
        A.map (Pi.evalRingHom R k) *ᵥ ck k := by ext i; simp [Matrix.mulVec, dotProduct]
    rw [heq]; exact hck k

/-- The binary product `R₁ × R₂` of rings satisfying `HasRankOneColumnCombination` satisfies it. -/
instance instHasRankOneColumnCombinationProd (R₁ R₂ : Type*) [CommRing R₁] [CommRing R₂]
    [HasRankOneColumnCombination R₁] [HasRankOneColumnCombination R₂] :
    HasRankOneColumnCombination (R₁ × R₂) where
  exists_isUnimodular_mulVec _ _ hn hm A hrk hA := by
    obtain ⟨c₁, hc₁⟩ := exists_isUnimodular_mulVec_of_map hn hm hrk hA (RingHom.fst R₁ R₂)
    obtain ⟨c₂, hc₂⟩ := exists_isUnimodular_mulVec_of_map hn hm hrk hA (RingHom.snd R₁ R₂)
    refine ⟨fun j ↦ (c₁ j, c₂ j), isUnimodular_prod_ring_iff.mpr ⟨?_, ?_⟩⟩
    · have h1 : (Prod.fst ∘ (A *ᵥ fun j ↦ (c₁ j, c₂ j))) = A.map (RingHom.fst R₁ R₂) *ᵥ c₁ := by
        ext i; simp [Matrix.mulVec, dotProduct, Prod.fst_sum]
      rw [h1]; exact hc₁
    · have h2 : (Prod.snd ∘ (A *ᵥ fun j ↦ (c₁ j, c₂ j))) = A.map (RingHom.snd R₁ R₂) *ᵥ c₂ := by
        ext i; simp [Matrix.mulVec, dotProduct, Prod.snd_sum]
      rw [h2]; exact hc₂

/-- **Product-ring splitting for `RingPoint W`.** An elliptic curve `W` over `R₁ × R₂` splits as the
direct product of its projections over `R₁` and `R₂`. -/
noncomputable def RingPoint.prodAddEquiv {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    [HasRankOneColumnCombination R₁] [HasRankOneColumnCombination R₂]
    (W : WeierstrassCurve (R₁ × R₂)) [W.IsElliptic] :
    RingPoint W ≃+
      RingPoint (W.map (RingHom.fst R₁ R₂)) × RingPoint (W.map (RingHom.snd R₁ R₂)) := by
  let toHom := (RingPoint.mapAddMonoidHom W (RingHom.fst R₁ R₂)).prod
    (RingPoint.mapAddMonoidHom W (RingHom.snd R₁ R₂))
  refine AddEquiv.ofBijective toHom ⟨?_, ?_⟩
  · intro P Q hPQ
    induction P using RingPoint.ind with
    | hmk v hv hv_eq =>
      induction Q using RingPoint.ind with
      | hmk w hw hw_eq =>
        have h1 := congrArg Prod.fst hPQ; have h2 := congrArg Prod.snd hPQ
        simp only [toHom, AddMonoidHom.prod_apply, RingPoint.mapAddMonoidHom_mk,
          RingPoint.mk_eq_mk_iff] at h1 h2
        obtain ⟨u₁, hu₁⟩ := h1; obtain ⟨u₂, hu₂⟩ := h2
        rw [RingPoint.mk_eq_mk_iff]
        refine ⟨Units.mk (u₁.1, u₂.1) (↑u₁⁻¹, ↑u₂⁻¹) (Prod.ext u₁.mul_inv u₂.mul_inv)
          (Prod.ext u₁.inv_mul u₂.inv_mul), funext fun i ↦ Prod.ext ?_ ?_⟩
        · simpa [Units.smul_def] using congrFun hu₁ i
        · simpa [Units.smul_def] using congrFun hu₂ i
  · rintro ⟨P₁, P₂⟩
    induction P₁ using RingPoint.ind with
    | hmk v₁ hv₁ hv₁_eq =>
      induction P₂ using RingPoint.ind with
      | hmk v₂ hv₂ hv₂_eq =>
        let v : Fin 3 → R₁ × R₂ := fun i ↦ (v₁ i, v₂ i)
        have hv : Module.IsUnimodular (R₁ × R₂) v :=
          (isUnimodular_prod_ring_iff (v := v)).mpr ⟨hv₁, hv₂⟩
        have hv_eq : W.toProjective.Equation v := by
          rw [WeierstrassCurve.Projective.equation_iff] at hv₁_eq hv₂_eq ⊢
          exact Prod.ext (by simpa [v, WeierstrassCurve.map] using hv₁_eq)
            (by simpa [v, WeierstrassCurve.map] using hv₂_eq)
        refine ⟨RingPoint.mk hv hv_eq, Prod.ext ?_ ?_⟩
        · change RingPoint.mapAddMonoidHom W (RingHom.fst R₁ R₂) (RingPoint.mk hv hv_eq) = _
          rw [RingPoint.mapAddMonoidHom_mk, RingPoint.mk_eq_mk_iff]; exact ⟨1, by ext i; simp [v]⟩
        · change RingPoint.mapAddMonoidHom W (RingHom.snd R₁ R₂) (RingPoint.mk hv hv_eq) = _
          rw [RingPoint.mapAddMonoidHom_mk, RingPoint.mk_eq_mk_iff]; exact ⟨1, by ext i; simp [v]⟩

@[simp] theorem RingPoint.prodAddEquiv_fst {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    [HasRankOneColumnCombination R₁] [HasRankOneColumnCombination R₂]
    (W : WeierstrassCurve (R₁ × R₂)) [W.IsElliptic] (P : RingPoint W) :
    (RingPoint.prodAddEquiv W P).1 = RingPoint.mapAddMonoidHom W (RingHom.fst R₁ R₂) P := by rfl

@[simp] theorem RingPoint.prodAddEquiv_snd {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    [HasRankOneColumnCombination R₁] [HasRankOneColumnCombination R₂]
    (W : WeierstrassCurve (R₁ × R₂)) [W.IsElliptic] (P : RingPoint W) :
    (RingPoint.prodAddEquiv W P).2 = RingPoint.mapAddMonoidHom W (RingHom.snd R₁ R₂) P := by rfl

/-- Product-ring splitting specialized to short Weierstrass curves over `R₁ × R₂`. -/
noncomputable def RingPoint.prodShortCurveAddEquiv {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    [HasRankOneColumnCombination R₁] [HasRankOneColumnCombination R₂]
    (A₁ B₁ : R₁) (A₂ B₂ : R₂) [(shortCurve (A₁, A₂) (B₁, B₂)).IsElliptic]
    [(shortCurve A₁ B₁).IsElliptic] [(shortCurve A₂ B₂).IsElliptic] :
    RingPoint (shortCurve (A₁, A₂) (B₁, B₂)) ≃+
      RingPoint (shortCurve A₁ B₁) × RingPoint (shortCurve A₂ B₂) :=
  (RingPoint.prodAddEquiv (shortCurve (A₁, A₂) (B₁, B₂))).trans <|
    (RingPoint.castAddEquiv (by simp [map_shortCurve] :
      (shortCurve (A₁, A₂) (B₁, B₂)).map (RingHom.fst R₁ R₂) = shortCurve A₁ B₁)).prodCongr
      (RingPoint.castAddEquiv (by simp [map_shortCurve] :
        (shortCurve (A₁, A₂) (B₁, B₂)).map (RingHom.snd R₁ R₂) = shortCurve A₂ B₂))

/-- **Arbitrary product-ring splitting for `RingPoint W`.** An elliptic curve `W` over `∀ i, R i`
splits as the product of its projections over each factor `R i`. -/
noncomputable def RingPoint.piAddEquiv {ι : Type*} {R : ι → Type*} [∀ i, CommRing (R i)]
    [∀ i, HasRankOneColumnCombination (R i)]
    (W : WeierstrassCurve (∀ i, R i)) [W.IsElliptic] :
    RingPoint W ≃+ ∀ i : ι, RingPoint (W.map (Pi.evalRingHom R i)) := by
  let toHom := AddMonoidHom.pi fun i ↦ RingPoint.mapAddMonoidHom W (Pi.evalRingHom R i)
  refine AddEquiv.ofBijective toHom ⟨?_, ?_⟩
  · intro P Q hPQ
    induction P using RingPoint.ind with
    | hmk v hv hv_eq =>
      induction Q using RingPoint.ind with
      | hmk w hw hw_eq =>
        have hi (i : ι) : ∃ u : (R i)ˣ,
            u • (Pi.evalRingHom R i ∘ w) = Pi.evalRingHom R i ∘ v := by
          simpa [toHom, RingPoint.mapAddMonoidHom_mk, RingPoint.mk_eq_mk_iff] using congrFun hPQ i
        choose u hu using hi
        rw [RingPoint.mk_eq_mk_iff]
        refine ⟨Units.mk (fun i ↦ (u i : R i)) (fun i ↦ (↑(u i)⁻¹ : R i))
          (funext fun i ↦ (u i).mul_inv) (funext fun i ↦ (u i).inv_mul), ?_⟩
        ext k i; simpa [Units.smul_def] using congrFun (hu i) k
  · intro f
    have hrep (i : ι) : ∃ (v : Fin 3 → R i) (hv : Module.IsUnimodular (R i) v)
        (heq : (W.map (Pi.evalRingHom R i)).toProjective.Equation v),
        f i = RingPoint.mk hv heq := by
      induction f i using RingPoint.ind with | hmk v hv heq => exact ⟨v, hv, heq, rfl⟩
    choose v hv heq hf using hrep
    let w : Fin 3 → ∀ i, R i := fun k i ↦ v i k
    have hw : Module.IsUnimodular (∀ i, R i) w := (isUnimodular_pi_ring_iff (v := w)).mpr hv
    have hw_eq : W.toProjective.Equation w := by
      rw [WeierstrassCurve.Projective.equation_iff]; ext i
      have hi := heq i; rw [WeierstrassCurve.Projective.equation_iff] at hi
      simpa [w, WeierstrassCurve.map] using hi
    refine ⟨RingPoint.mk hw hw_eq, funext fun i ↦ ?_⟩
    rw [hf i]
    change RingPoint.mapAddMonoidHom W (Pi.evalRingHom R i) (RingPoint.mk hw hw_eq) = _
    rw [RingPoint.mapAddMonoidHom_mk, RingPoint.mk_eq_mk_iff]; exact ⟨1, by ext k; simp [w]⟩

@[simp] theorem RingPoint.piAddEquiv_apply {ι : Type*} {R : ι → Type*} [∀ i, CommRing (R i)]
    [∀ i, HasRankOneColumnCombination (R i)]
    (W : WeierstrassCurve (∀ i, R i)) [W.IsElliptic] (P : RingPoint W) (i : ι) :
    RingPoint.piAddEquiv W P i = RingPoint.mapAddMonoidHom W (Pi.evalRingHom R i) P := by rfl

/-- Product-ring splitting specialized to short Weierstrass curves over `∀ i, R i`. -/
noncomputable def RingPoint.piShortCurveAddEquiv {ι : Type*} {R : ι → Type*}
    [∀ i, CommRing (R i)] [∀ i, HasRankOneColumnCombination (R i)]
    (A B : ∀ i, R i) [(shortCurve A B).IsElliptic]
    [∀ i, (shortCurve (A i) (B i)).IsElliptic] :
    RingPoint (shortCurve A B) ≃+ ∀ i : ι, RingPoint (shortCurve (A i) (B i)) :=
  (RingPoint.piAddEquiv (shortCurve A B)).trans
    (AddEquiv.piCongrRight fun i ↦
      RingPoint.castAddEquiv (by simp [map_shortCurve] :
        (shortCurve A B).map (Pi.evalRingHom R i) = shortCurve (A i) (B i)))

end ProductRings

/-! ### 2. Chinese Remainder Theorem splitting over `ZMod N` -/

section WashingtonSplit

private lemma zmod_ringHom_ext {n : ℕ} {S : Type*} [Ring S] (f g : ZMod n →+* S) : f = g := by
  ext x; obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x; simp

/-- Reduction of an elliptic short Weierstrass curve from `ZMod N` to `ZMod M` (`M ∣ N`). -/
theorem isElliptic_shortCurve_zmod_of_dvd {M N : ℕ} (h : M ∣ N) {A B : ℤ}
    [(shortCurve (A : ZMod N) (B : ZMod N)).IsElliptic] :
    (shortCurve (A : ZMod M) (B : ZMod M)).IsElliptic := by
  have hmap : (shortCurve (A : ZMod N) (B : ZMod N)).map (ZMod.castHom h (ZMod M)) =
      shortCurve (A : ZMod M) (B : ZMod M) := by rw [map_shortCurve]; simp
  rw [← hmap]; infer_instance

/-- **Chinese Remainder Theorem splitting for an elliptic curve over `ZMod (N₁ * N₂)`.** -/
noncomputable def zmod_mul_addEquiv {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (hcop : N₁.Coprime N₂)
    (W : WeierstrassCurve (ZMod (N₁ * N₂))) [W.IsElliptic] :
    RingPoint W ≃+
      RingPoint (W.map (ZMod.castHom (dvd_mul_right N₁ N₂) (ZMod N₁))) ×
        RingPoint (W.map (ZMod.castHom (dvd_mul_left N₂ N₁) (ZMod N₂))) := by
  have hW₁ :
      (W.map (ZMod.chineseRemainder hcop : ZMod (N₁ * N₂) →+* ZMod N₁ × ZMod N₂)).map
        (RingHom.fst (ZMod N₁) (ZMod N₂)) =
      W.map (ZMod.castHom (dvd_mul_right N₁ N₂) (ZMod N₁)) := by
    rw [WeierstrassCurve.map_map]; congr 1; exact zmod_ringHom_ext _ _
  have hW₂ :
      (W.map (ZMod.chineseRemainder hcop : ZMod (N₁ * N₂) →+* ZMod N₁ × ZMod N₂)).map
        (RingHom.snd (ZMod N₁) (ZMod N₂)) =
      W.map (ZMod.castHom (dvd_mul_left N₂ N₁) (ZMod N₂)) := by
    rw [WeierstrassCurve.map_map]; congr 1; exact zmod_ringHom_ext _ _
  exact (RingPoint.ringEquivAddEquiv W (ZMod.chineseRemainder hcop)).trans <|
    (RingPoint.prodAddEquiv
      (W.map (ZMod.chineseRemainder hcop : ZMod (N₁ * N₂) →+* ZMod N₁ × ZMod N₂))).trans <|
      (RingPoint.castAddEquiv hW₁).prodCongr (RingPoint.castAddEquiv hW₂)

@[simp] theorem zmod_mul_addEquiv_fst {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (hcop : N₁.Coprime N₂)
    (W : WeierstrassCurve (ZMod (N₁ * N₂))) [W.IsElliptic] (P : RingPoint W) :
    (zmod_mul_addEquiv hcop W P).1 =
      RingPoint.mapAddMonoidHom W (ZMod.castHom (dvd_mul_right N₁ N₂) (ZMod N₁)) P := by
  induction P using RingPoint.ind with
  | hmk v hv heq =>
    have hfst :
        (RingHom.fst (ZMod N₁) (ZMod N₂)).comp
          (ZMod.chineseRemainder hcop : ZMod (N₁ * N₂) →+* ZMod N₁ × ZMod N₂) =
        ZMod.castHom (dvd_mul_right N₁ N₂) (ZMod N₁) := zmod_ringHom_ext _ _
    simp only [zmod_mul_addEquiv, AddEquiv.prodCongr, AddEquiv.toEquiv_eq_coe,
      AddEquiv.trans_apply, AddEquiv.coe_mk, Equiv.prodCongr_apply, EquivLike.coe_coe,
      Prod.map_fst, RingPoint.ringEquivAddEquiv_apply, RingPoint.prodAddEquiv_fst,
      RingPoint.castAddEquiv_apply, RingPoint.mapAddMonoidHom_mk, RingPoint.cast_mk,
      RingPoint.mk_eq_mk_iff]
    exact ⟨1, funext fun i ↦ by simpa [one_smul] using (RingHom.congr_fun hfst (v i)).symm⟩

@[simp] theorem zmod_mul_addEquiv_snd {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (hcop : N₁.Coprime N₂)
    (W : WeierstrassCurve (ZMod (N₁ * N₂))) [W.IsElliptic] (P : RingPoint W) :
    (zmod_mul_addEquiv hcop W P).2 =
      RingPoint.mapAddMonoidHom W (ZMod.castHom (dvd_mul_left N₂ N₁) (ZMod N₂)) P := by
  induction P using RingPoint.ind with
  | hmk v hv heq =>
    have hsnd :
        (RingHom.snd (ZMod N₁) (ZMod N₂)).comp
          (ZMod.chineseRemainder hcop : ZMod (N₁ * N₂) →+* ZMod N₁ × ZMod N₂) =
        ZMod.castHom (dvd_mul_left N₂ N₁) (ZMod N₂) := zmod_ringHom_ext _ _
    simp only [zmod_mul_addEquiv, AddEquiv.prodCongr, AddEquiv.toEquiv_eq_coe,
      AddEquiv.trans_apply, AddEquiv.coe_mk, Equiv.prodCongr_apply, EquivLike.coe_coe,
      Prod.map_snd, RingPoint.ringEquivAddEquiv_apply, RingPoint.prodAddEquiv_snd,
      RingPoint.castAddEquiv_apply, RingPoint.mapAddMonoidHom_mk, RingPoint.cast_mk,
      RingPoint.mk_eq_mk_iff]
    exact ⟨1, funext fun i ↦ by simpa [one_smul] using (RingHom.congr_fun hsnd (v i)).symm⟩

/-- **Coprime CRT splitting for short Weierstrass elliptic curves over `ZMod (N₁ * N₂)`.** -/
noncomputable def washington_split_addEquiv {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (hcop : N₁.Coprime N₂) (A B : ℤ)
    [hE : (shortCurve (A : ZMod (N₁ * N₂)) (B : ZMod (N₁ * N₂))).IsElliptic] :
    @AddEquiv
      (RingPoint (shortCurve (A : ZMod (N₁ * N₂)) (B : ZMod (N₁ * N₂))))
      (RingPoint (shortCurve (A : ZMod N₁) (B : ZMod N₁)) ×
        RingPoint (shortCurve (A : ZMod N₂) (B : ZMod N₂)))
      _
      (@Prod.instAdd _ _
        (@RingPoint.instAddCommGroupRingPoint _ _ _ _
          (isElliptic_shortCurve_zmod_of_dvd (dvd_mul_right N₁ N₂))).toAdd
        (@RingPoint.instAddCommGroupRingPoint _ _ _ _
          (isElliptic_shortCurve_zmod_of_dvd (dvd_mul_left N₂ N₁))).toAdd) := by
  have : (shortCurve (A : ZMod N₁) (B : ZMod N₁)).IsElliptic :=
    isElliptic_shortCurve_zmod_of_dvd (dvd_mul_right N₁ N₂)
  have : (shortCurve (A : ZMod N₂) (B : ZMod N₂)).IsElliptic :=
    isElliptic_shortCurve_zmod_of_dvd (dvd_mul_left N₂ N₁)
  exact (zmod_mul_addEquiv hcop (shortCurve (A : ZMod (N₁ * N₂)) (B : ZMod (N₁ * N₂)))).trans
    ((RingPoint.castAddEquiv (by rw [map_shortCurve]; simp)).prodCongr
      (RingPoint.castAddEquiv (by rw [map_shortCurve]; simp)))

@[simp] theorem washington_split_addEquiv_fst {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (hcop : N₁.Coprime N₂) (A B : ℤ)
    [hE : (shortCurve (A : ZMod (N₁ * N₂)) (B : ZMod (N₁ * N₂))).IsElliptic]
    (P : RingPoint (shortCurve (A : ZMod (N₁ * N₂)) (B : ZMod (N₁ * N₂)))) :
    (washington_split_addEquiv hcop A B P).1 =
      RingPoint.cast (by rw [map_shortCurve]; simp)
        (RingPoint.mapAddMonoidHom (shortCurve (A : ZMod (N₁ * N₂)) (B : ZMod (N₁ * N₂)))
          (ZMod.castHom (dvd_mul_right N₁ N₂) (ZMod N₁)) P) := by
  simp only [washington_split_addEquiv, AddEquiv.prodCongr, AddEquiv.toEquiv_eq_coe,
    AddEquiv.trans_apply, AddEquiv.coe_mk, Equiv.prodCongr_apply, EquivLike.coe_coe,
    Prod.map_fst, zmod_mul_addEquiv_fst, RingPoint.castAddEquiv_apply]

@[simp] theorem washington_split_addEquiv_snd {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (hcop : N₁.Coprime N₂) (A B : ℤ)
    [hE : (shortCurve (A : ZMod (N₁ * N₂)) (B : ZMod (N₁ * N₂))).IsElliptic]
    (P : RingPoint (shortCurve (A : ZMod (N₁ * N₂)) (B : ZMod (N₁ * N₂)))) :
    (washington_split_addEquiv hcop A B P).2 =
      RingPoint.cast (by rw [map_shortCurve]; simp)
        (RingPoint.mapAddMonoidHom (shortCurve (A : ZMod (N₁ * N₂)) (B : ZMod (N₁ * N₂)))
          (ZMod.castHom (dvd_mul_left N₂ N₁) (ZMod N₂)) P) := by
  simp only [washington_split_addEquiv, AddEquiv.prodCongr, AddEquiv.toEquiv_eq_coe,
    AddEquiv.trans_apply, AddEquiv.coe_mk, Equiv.prodCongr_apply, EquivLike.coe_coe,
    Prod.map_snd, zmod_mul_addEquiv_snd, RingPoint.castAddEquiv_apply]

/-- **Prime-power CRT decomposition for an elliptic curve over `ZMod N` (`N ≠ 0`).** -/
noncomputable def zmod_primeFactors_addEquiv {N : ℕ} (hN : N ≠ 0)
    (W : WeierstrassCurve (ZMod N)) [W.IsElliptic] :
    @AddEquiv
      (RingPoint W)
      (∀ p : N.primeFactors,
        RingPoint (W.map (ZMod.castHom (Nat.ordProj_dvd N p)
          (ZMod ((p : ℕ) ^ N.factorization p)))))
      (@RingPoint.instAddCommGroupRingPoint _ _
        (@instHasRankOneColumnCombinationZMod N ⟨hN⟩) W _).toAdd
      (@Pi.instAdd _ _ fun p ↦
        (@RingPoint.instAddCommGroupRingPoint _ _
          (@instHasRankOneColumnCombinationZMod ((p : ℕ) ^ N.factorization p)
            ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero⟩) _ _).toAdd) := by
  have : NeZero N := ⟨hN⟩
  have hNe (p : N.primeFactors) : NeZero ((p : ℕ) ^ N.factorization p) :=
    ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
  have hWp (p : N.primeFactors) :
      (W.map (ZMod.equivPi N hN :
        ZMod N →+* ∀ q : N.primeFactors, ZMod ((q : ℕ) ^ N.factorization q))).map
        (Pi.evalRingHom (fun q : N.primeFactors ↦ ZMod ((q : ℕ) ^ N.factorization q)) p) =
        W.map (ZMod.castHom (Nat.ordProj_dvd N p) (ZMod ((p : ℕ) ^ N.factorization p))) := by
    rw [WeierstrassCurve.map_map]; congr 1; exact zmod_ringHom_ext _ _
  exact (RingPoint.ringEquivAddEquiv W (ZMod.equivPi N hN)).trans <|
    (RingPoint.piAddEquiv (W.map (ZMod.equivPi N hN :
      ZMod N →+* ∀ q : N.primeFactors, ZMod ((q : ℕ) ^ N.factorization q)))).trans <|
      AddEquiv.piCongrRight fun p ↦ RingPoint.castAddEquiv (hWp p)

@[simp] theorem zmod_primeFactors_addEquiv_apply {N : ℕ} (hN : N ≠ 0)
    (W : WeierstrassCurve (ZMod N)) [W.IsElliptic] (P : RingPoint W) (p : N.primeFactors) :
    zmod_primeFactors_addEquiv hN W P p =
      RingPoint.map (ZMod.castHom (Nat.ordProj_dvd N p)
        (ZMod ((p : ℕ) ^ N.factorization p))) P := by
  have : NeZero N := ⟨hN⟩
  have hNe (q : N.primeFactors) : NeZero ((q : ℕ) ^ N.factorization q) :=
    ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors q.2).ne_zero⟩
  induction P using RingPoint.ind with
  | hmk v hv heq =>
    have hproj :
        (Pi.evalRingHom (fun q : N.primeFactors ↦ ZMod ((q : ℕ) ^ N.factorization q)) p).comp
          (ZMod.equivPi N hN :
            ZMod N →+* ∀ q : N.primeFactors, ZMod ((q : ℕ) ^ N.factorization q)) =
          ZMod.castHom (Nat.ordProj_dvd N p) (ZMod ((p : ℕ) ^ N.factorization p)) :=
      zmod_ringHom_ext _ _
    simp only [zmod_primeFactors_addEquiv, AddEquiv.trans_apply, RingPoint.ringEquivAddEquiv_apply,
      AddEquiv.piCongrRight_apply, RingPoint.piAddEquiv_apply, RingPoint.castAddEquiv_apply,
      RingPoint.mapAddMonoidHom_mk, RingPoint.cast_mk, RingPoint.map_mk, RingPoint.mk_eq_mk_iff]
    exact ⟨1, funext fun i ↦ by rw [one_smul]; exact (RingHom.congr_fun hproj (v i)).symm⟩

end WashingtonSplit

/-! ### 3. Characteristic-two counterexamples (`ZMod 2` and `ZMod 4`) -/

section CharacteristicTwoCounterexamples

private lemma bosmaLenstra_char_two_counterexample_of_eight_eq_zero {n : ℕ} [NeZero n]
    (h01 : (0 : ZMod n) ≠ 1) (h8 : (8 : ZMod n) = 0)
    (h27 : IsUnit (paperDiscriminant (0 : ZMod n) 1)) :
    IsUnit (paperDiscriminant (0 : ZMod n) 1) ∧
      HasRankOneColumnCombination (ZMod n) ∧
      (∃ P : Fin 3 → ZMod n,
        Module.IsUnimodular (ZMod n) P ∧
        (shortCurve (0 : ZMod n) 1).toProjective.Equation P ∧
        bosmaLenstraS (0 : ZMod n) 1 P P = 0 ∧
        bosmaLenstraT (0 : ZMod n) 1 P P = 0 ∧
        ∀ c₀ c₁ : ZMod n,
          ¬ Module.IsUnimodular (ZMod n)
            (c₀ • bosmaLenstraS (0 : ZMod n) 1 P P + c₁ • bosmaLenstraT (0 : ZMod n) 1 P P)) ∧
      ¬ (shortCurve (0 : ZMod n) 1).IsElliptic := by
  have : Nontrivial (ZMod n) := ⟨⟨0, 1, h01⟩⟩
  have hS : bosmaLenstraS (0 : ZMod n) 1 ![0, 1, 1] ![0, 1, 1] = 0 := by
    ext i
    match i with
    | 0 => simp [bosmaLenstraS_zero]
    | 1 => simp [bosmaLenstraS_one]
    | 2 => simp [bosmaLenstraS_two]
  have hT : bosmaLenstraT (0 : ZMod n) 1 ![0, 1, 1] ![0, 1, 1] = 0 := by
    ext i
    match i with
    | 0 => simp [bosmaLenstraT_zero]
    | 1 =>
      simp only [bosmaLenstraT_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, Pi.zero_apply]
      calc _ = -(8 : ZMod n) := by ring
        _ = 0 := by rw [h8, neg_zero]
    | 2 =>
      simp only [bosmaLenstraT_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, Pi.zero_apply]
      calc _ = (8 : ZMod n) := by ring
        _ = 0 := h8
  refine ⟨h27, inferInstance, ⟨![0, 1, 1], IsUnit.isUnimodular_pi (i := 2) (by simp), ?_,
    hS, hT, ?_⟩, ?_⟩
  · rw [WeierstrassCurve.Projective.equation_iff]; simp [shortCurve_def]
  · intro c₀ c₁ huni
    rw [hS, hT, smul_zero, smul_zero, add_zero] at huni
    obtain ⟨f, hf⟩ := Module.isUnimodular_iff.mp huni
    rw [map_zero] at hf; exact h01 hf
  · rw [WeierstrassCurve.isElliptic_iff, shortCurve_Δ]
    have hΔ : (-16 : ZMod n) * (4 * 0 ^ 3 + 27 * 1 ^ 2) = 0 := by
      calc _ = (-54 : ZMod n) * 8 := by ring
        _ = 0 := by rw [h8, mul_zero]
    rw [hΔ]; exact not_isUnit_zero

/-- **Characteristic-two counterexample over `ZMod 2`.** For `A = 0, B = 1` over `ZMod 2`,
`paperDiscriminant 0 1` is a unit and `ZMod 2` satisfies `HasRankOneColumnCombination`, yet both
Bosma–Lenstra laws vanish at `(0 : 1 : 1)` and `shortCurve 0 1` is not elliptic. -/
theorem bosmaLenstra_char_two_zmod2_counterexample :
    IsUnit (paperDiscriminant (0 : ZMod 2) 1) ∧
      HasRankOneColumnCombination (ZMod 2) ∧
      (∃ P : Fin 3 → ZMod 2,
        Module.IsUnimodular (ZMod 2) P ∧
        (shortCurve (0 : ZMod 2) 1).toProjective.Equation P ∧
        bosmaLenstraS (0 : ZMod 2) 1 P P = 0 ∧
        bosmaLenstraT (0 : ZMod 2) 1 P P = 0 ∧
        ∀ c₀ c₁ : ZMod 2,
          ¬ Module.IsUnimodular (ZMod 2)
            (c₀ • bosmaLenstraS (0 : ZMod 2) 1 P P + c₁ • bosmaLenstraT (0 : ZMod 2) 1 P P)) ∧
      ¬ (shortCurve (0 : ZMod 2) 1).IsElliptic :=
  bosmaLenstra_char_two_counterexample_of_eight_eq_zero (by decide) (by decide)
    (by rw [paperDiscriminant_def]; exact (by decide : -(4 * (0 : ZMod 2) ^ 3 + 27 * 1 ^ 2) = 1) ▸
      isUnit_one)

/-- **Characteristic-two counterexample over `ZMod 4`.** For `A = 0, B = 1` over `ZMod 4`,
`paperDiscriminant 0 1` is a unit and `ZMod 4` satisfies `HasRankOneColumnCombination`, yet both
Bosma–Lenstra laws vanish at `(0 : 1 : 1)` and `shortCurve 0 1` is not elliptic. -/
theorem bosmaLenstra_char_two_zmod4_counterexample :
    IsUnit (paperDiscriminant (0 : ZMod 4) 1) ∧
      HasRankOneColumnCombination (ZMod 4) ∧
      (∃ P : Fin 3 → ZMod 4,
        Module.IsUnimodular (ZMod 4) P ∧
        (shortCurve (0 : ZMod 4) 1).toProjective.Equation P ∧
        bosmaLenstraS (0 : ZMod 4) 1 P P = 0 ∧
        bosmaLenstraT (0 : ZMod 4) 1 P P = 0 ∧
        ∀ c₀ c₁ : ZMod 4,
          ¬ Module.IsUnimodular (ZMod 4)
            (c₀ • bosmaLenstraS (0 : ZMod 4) 1 P P + c₁ • bosmaLenstraT (0 : ZMod 4) 1 P P)) ∧
      ¬ (shortCurve (0 : ZMod 4) 1).IsElliptic :=
  bosmaLenstra_char_two_counterexample_of_eight_eq_zero (by decide) (by decide)
    (by rw [paperDiscriminant_def]; exact (by decide : -(4 * (0 : ZMod 4) ^ 3 + 27 * 1 ^ 2) = 1) ▸
      isUnit_one)

end CharacteristicTwoCounterexamples

end Papers.arxiv_2010_15543
