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

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Papers.arxiv_2012_03933.LineSystems
public import Papers.arxiv_2012_03933.ProjectiveLines
public import Papers.arxiv_2012_03933.RootLineSystems
public import Papers.arxiv_2012_03933.StarDecompositions

/-!
# Line-System Isometries and Gram-Matrix Transport

Formalizes the isometric equivalence of finite line systems needed for Theorem 2.2 of Benjamin
Nasmith's *An Exceptional Combinatorial Sequence and Standard Model Particles*
(`arXiv:2012.03933`):

* `lineSpan`, `LineSystemIso`, and `mapLine`: span-level linear isometry equivalences preserving
  finite line systems;
* `exists_linearIsometryEquiv_span_of_gram`: canonical extension of Gram-matrix equalities to
  linear isometry equivalences on spans;
* `lineSystem_iso_of_starDecompA_iso`: any two finite indecomposable star-closed line systems
  whose `starDecompA` non-orthogonality graphs are isomorphic are line-system isometric;
* `card_starDecompA_bound`: `3 + 3 * (starDecompA L a b c).card ≤ L.card` for a star `{a, b, c}`
  in a star-closed line system `L`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2012_03933

open scoped LinearAlgebra.Projectivization InnerProductSpace
open Projectivization (mk submodule_mk)
open Finset SimpleGraph

/-- Linear span of all lines in a finite line system `L`. -/
@[expose] noncomputable def lineSpan {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Finset (ℙ ℝ E)) : Submodule ℝ E :=
  Submodule.span ℝ (⋃ l ∈ L, (l.submodule : Set E))

theorem lineSpan_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Finset (ℙ ℝ E)) :
    lineSpan L = Submodule.span ℝ (⋃ l ∈ L, (l.submodule : Set E)) := rfl

/-- Any line in `L` has its underlying 1-dimensional submodule contained in `lineSpan L`. -/
theorem submodule_le_lineSpan {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Finset (ℙ ℝ E)} {l : ℙ ℝ E} (hl : l ∈ L) : l.submodule ≤ lineSpan L :=
  fun _ hx ↦ Submodule.subset_span (Set.mem_iUnion₂.mpr ⟨l, hl, hx⟩)

/-- Isometric equivalence between two finite line systems `L₁ ⊆ ℙ ℝ E₁` and `L₂ ⊆ ℙ ℝ E₂`,
witnessed by a linear isometry equivalence `lineSpan L₁ ≃ₗᵢ[ℝ] lineSpan L₂` carrying a bijection
`L₁ ≃ L₂`. -/
@[expose] def LineSystemIso {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (L₁ : Finset (ℙ ℝ E₁)) (L₂ : Finset (ℙ ℝ E₂)) : Prop :=
  ∃ (φ : lineSpan L₁ ≃ₗᵢ[ℝ] lineSpan L₂) (e : L₁ ≃ L₂),
    ∀ (x : L₁) (u : E₁) (hu : u ≠ 0) (huL : u ∈ lineSpan L₁),
      mk ℝ u hu = x.1 → (φ ⟨u, huL⟩ : E₂) ∈ (e x).1.submodule

theorem lineSystemIso_def {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (L₁ : Finset (ℙ ℝ E₁)) (L₂ : Finset (ℙ ℝ E₂)) :
    LineSystemIso L₁ L₂ ↔ ∃ (φ : lineSpan L₁ ≃ₗᵢ[ℝ] lineSpan L₂) (e : L₁ ≃ L₂),
      ∀ (x : L₁) (u : E₁) (hu : u ≠ 0) (huL : u ∈ lineSpan L₁),
        mk ℝ u hu = x.1 → (φ ⟨u, huL⟩ : E₂) ∈ (e x).1.submodule := Iff.rfl

theorem lineSystemIso_refl {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Finset (ℙ ℝ E)) : LineSystemIso L L :=
  ⟨LinearIsometryEquiv.refl ℝ _, Equiv.refl L, fun _ _ hu _ hmk ↦
    (mk_eq_iff_mem_submodule hu _).mp hmk⟩

theorem lineSystemIso_card {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {L₁ : Finset (ℙ ℝ E₁)} {L₂ : Finset (ℙ ℝ E₂)} (h : LineSystemIso L₁ L₂) :
    L₁.card = L₂.card := by
  obtain ⟨_, e, _⟩ := h
  simpa only [Fintype.card_coe] using Fintype.card_congr e

theorem lineSystemIso_symm {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {L₁ : Finset (ℙ ℝ E₁)} {L₂ : Finset (ℙ ℝ E₂)} (h : LineSystemIso L₁ L₂) :
    LineSystemIso L₂ L₁ := by
  obtain ⟨φ, e, hmap⟩ := h
  refine ⟨φ.symm, e.symm, fun y v hv hvL hv_mk ↦ ?_⟩
  obtain ⟨u, hu, _, hmk⟩ := exists_unitRep (e.symm y).1
  have huL : u ∈ lineSpan L₁ :=
    submodule_le_lineSpan (e.symm y).2 ((mk_eq_iff_mem_submodule hu _).mp hmk)
  have hw_mem : (φ ⟨u, huL⟩ : E₂) ∈ y.1.submodule := by
    have hm := hmap (e.symm y) u hu huL hmk; rwa [e.apply_symm_apply] at hm
  have hw0 : (φ ⟨u, huL⟩ : E₂) ≠ 0 := by
    intro h0
    have hz : φ ⟨u, huL⟩ = φ 0 := Subtype.ext (by simp [h0])
    exact hu (congrArg Subtype.val (φ.injective hz))
  have hsub : y.1.submodule = Submodule.span ℝ {(φ ⟨u, huL⟩ : E₂)} := by
    rw [← submodule_mk (v := (φ ⟨u, huL⟩ : E₂)) (hv := hw0)]
    exact congrArg Projectivization.submodule ((mk_eq_iff_mem_submodule hw0 _).mpr hw_mem).symm
  have hv_mem : v ∈ Submodule.span ℝ {(φ ⟨u, huL⟩ : E₂)} :=
    hsub ▸ (mk_eq_iff_mem_submodule hv _).mp hv_mk
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hv_mem
  have hv_eq : ⟨v, hvL⟩ = r • φ ⟨u, huL⟩ := Subtype.ext hr.symm
  have hphi := congrArg φ.symm hv_eq
  rw [map_smul, φ.symm_apply_apply] at hphi
  have hcoe : (φ.symm ⟨v, hvL⟩ : E₁) = r • u := congrArg Subtype.val hphi
  rw [hcoe]
  exact Submodule.smul_mem _ _ ((mk_eq_iff_mem_submodule hu _).mp hmk)

theorem lineSystemIso_trans {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [NormedAddCommGroup E₃]
    [InnerProductSpace ℝ E₃] {L₁ : Finset (ℙ ℝ E₁)} {L₂ : Finset (ℙ ℝ E₂)}
    {L₃ : Finset (ℙ ℝ E₃)} (h12 : LineSystemIso L₁ L₂) (h23 : LineSystemIso L₂ L₃) :
    LineSystemIso L₁ L₃ := by
  obtain ⟨φ₁, e₁, h₁⟩ := h12
  obtain ⟨φ₂, e₂, h₂⟩ := h23
  refine ⟨φ₁.trans φ₂, e₁.trans e₂, fun x u hu huL hmk ↦ ?_⟩
  have hmem₂ := h₁ x u hu huL hmk
  have hw0 : (φ₁ ⟨u, huL⟩ : E₂) ≠ 0 := by
    intro h0
    have hz : φ₁ ⟨u, huL⟩ = φ₁ 0 := Subtype.ext (by simp [h0])
    exact hu (congrArg Subtype.val (φ₁.injective hz))
  exact h₂ (e₁ x) _ hw0 (φ₁ ⟨u, huL⟩).2 ((mk_eq_iff_mem_submodule hw0 _).mpr hmem₂)

/-- Action of a linear isometry equivalence `φ : E ≃ₗᵢ[ℝ] F` on projective lines
`ℙ ℝ E ≃ ℙ ℝ F`. -/
@[expose] noncomputable def mapLine {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (φ : E ≃ₗᵢ[ℝ] F) : ℙ ℝ E ≃ ℙ ℝ F where
  toFun := Projectivization.map φ.toLinearEquiv.toLinearMap φ.injective
  invFun := Projectivization.map φ.symm.toLinearEquiv.toLinearMap φ.symm.injective
  left_inv := Projectivization.ind fun u _ ↦ by
    rw [Projectivization.map_mk, Projectivization.map_mk]
    exact mk_congr_vec (φ.symm_apply_apply u)
  right_inv := Projectivization.ind fun u _ ↦ by
    rw [Projectivization.map_mk, Projectivization.map_mk]
    exact mk_congr_vec (φ.apply_symm_apply u)

theorem mapLine_def {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (φ : E ≃ₗᵢ[ℝ] F) :
    (mapLine φ : ℙ ℝ E → ℙ ℝ F) =
      Projectivization.map φ.toLinearEquiv.toLinearMap φ.injective := rfl

theorem mapLine_mk {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (φ : E ≃ₗᵢ[ℝ] F) {u : E} (hu : u ≠ 0) :
    mapLine φ (mk ℝ u hu) = mk ℝ (φ u) (by simpa using φ.injective.ne hu) := rfl

theorem mapLine_symm {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (φ : E ≃ₗᵢ[ℝ] F) :
    (mapLine φ).symm = mapLine φ.symm := rfl

theorem lineCosine_mapLine {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (φ : E ≃ₗᵢ[ℝ] F) (l₁ l₂ : ℙ ℝ E) :
    lineCosine (mapLine φ l₁) (mapLine φ l₂) = lineCosine l₁ l₂ :=
  Projectivization.ind (fun u _ ↦ Projectivization.ind (fun v _ ↦ by
    rw [mapLine_mk, mapLine_mk, lineCosine_mk, lineCosine_mk, φ.inner_map_map,
      φ.norm_map, φ.norm_map]) l₂) l₁

theorem nonOrthGraph_iso_image_mapLine {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [DecidableEq (ℙ ℝ F)]
    (φ : E ≃ₗᵢ[ℝ] F) (A : Finset (ℙ ℝ E)) :
    Nonempty (nonOrthGraph A ≃g nonOrthGraph (A.image (mapLine φ))) := by
  let e : A ≃ A.image (mapLine φ) :=
    { toFun x := ⟨mapLine φ x.1, mem_image_of_mem _ x.2⟩
      invFun y := ⟨(mapLine φ).symm y.1, by
        obtain ⟨a, ha, hax⟩ := mem_image.mp y.2
        rw [← hax, (mapLine φ).symm_apply_apply]; exact ha⟩
      left_inv x := Subtype.ext ((mapLine φ).symm_apply_apply x.1)
      right_inv y := Subtype.ext ((mapLine φ).apply_symm_apply y.1) }
  refine ⟨⟨e, fun {x y} ↦ ?_⟩⟩
  simp only [nonOrthGraph_adj, ne_eq, lineOrthogonal_iff]
  refine and_congr ?_ (not_congr ?_)
  · exact ⟨fun h hxy ↦ h (Subtype.ext (congrArg (mapLine φ) (congrArg Subtype.val hxy))),
      fun h hxy ↦ h (Subtype.ext ((mapLine φ).injective (congrArg Subtype.val hxy)))⟩
  · change lineCosine (mapLine φ x.1) (mapLine φ y.1) = 0 ↔ lineCosine x.1 y.1 = 0
    rw [lineCosine_mapLine]

/-- Given a linear isometry equivalence `ψ : E₁ ≃ₗᵢ[ℝ] E₂` carrying `L₁` onto `L₂`, `L₁` and `L₂`
are line-system isometric. -/
theorem lineSystemIso_of_mapLine {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [DecidableEq (ℙ ℝ E₂)]
    (ψ : E₁ ≃ₗᵢ[ℝ] E₂) {L₁ : Finset (ℙ ℝ E₁)} {L₂ : Finset (ℙ ℝ E₂)}
    (himg : L₁.image (mapLine ψ) = L₂) : LineSystemIso L₁ L₂ := by
  have hmem_span : ∀ x ∈ lineSpan L₁, ψ x ∈ lineSpan L₂ := fun x hx ↦ by
    induction hx using Submodule.span_induction with
    | mem z hm =>
      obtain ⟨l, hl, hzl⟩ := Set.mem_iUnion₂.mp hm
      refine submodule_le_lineSpan (himg ▸ mem_image_of_mem _ hl) ?_
      obtain ⟨w, hw, _, hmk⟩ := exists_unitRep l
      have hsub : l.submodule = Submodule.span ℝ {w} := by rw [← hmk, submodule_mk]
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp (hsub ▸ hzl)
      rw [map_smul]; refine Submodule.smul_mem _ _ ?_
      have hw' : ψ w ≠ 0 := by simpa using ψ.injective.ne hw
      have hmk' : mk ℝ (ψ w) hw' = mapLine ψ l :=
        (mapLine_mk ψ hw).symm.trans (congrArg (mapLine ψ) hmk)
      exact (mk_eq_iff_mem_submodule hw' _).mp hmk'
    | zero => rw [map_zero]; exact (lineSpan L₂).zero_mem
    | add _ _ _ _ ha hb => rw [map_add]; exact (lineSpan L₂).add_mem ha hb
    | smul c _ _ ha => rw [map_smul]; exact (lineSpan L₂).smul_mem c ha
  have hmem_symm : ∀ y ∈ lineSpan L₂, ψ.symm y ∈ lineSpan L₁ := fun y hy ↦ by
    induction hy using Submodule.span_induction with
    | mem z hm =>
      obtain ⟨l, hl, hyl⟩ := Set.mem_iUnion₂.mp hm
      have hl' : l ∈ L₁.image (mapLine ψ) := himg ▸ hl
      obtain ⟨l₁, hl₁, rfl⟩ := mem_image.mp hl'
      refine submodule_le_lineSpan hl₁ ?_
      obtain ⟨w, hw, _, hmk⟩ := exists_unitRep l₁
      have hw' : ψ w ≠ 0 := by simpa using ψ.injective.ne hw
      have hmk' : mk ℝ (ψ w) hw' = mapLine ψ l₁ :=
        (mapLine_mk ψ hw).symm.trans (congrArg (mapLine ψ) hmk)
      have hsub : (mapLine ψ l₁).submodule = Submodule.span ℝ {ψ w} := by
        rw [← hmk', submodule_mk]
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp (hsub ▸ hyl)
      rw [map_smul, ψ.symm_apply_apply]
      exact Submodule.smul_mem _ _ ((mk_eq_iff_mem_submodule hw _).mp hmk)
    | zero => rw [map_zero]; exact (lineSpan L₁).zero_mem
    | add _ _ _ _ ha hb => rw [map_add]; exact (lineSpan L₁).add_mem ha hb
    | smul c _ _ ha => rw [map_smul]; exact (lineSpan L₁).smul_mem c ha
  let φ : lineSpan L₁ ≃ₗᵢ[ℝ] lineSpan L₂ :=
    { toLinearEquiv :=
      { toFun x := ⟨ψ x.1, hmem_span x.1 x.2⟩
        invFun y := ⟨ψ.symm y.1, hmem_symm y.1 y.2⟩
        map_add' x y := Subtype.ext (ψ.map_add x.1 y.1)
        map_smul' c x := Subtype.ext (ψ.map_smul c x.1)
        left_inv x := Subtype.ext (ψ.symm_apply_apply x.1)
        right_inv y := Subtype.ext (ψ.apply_symm_apply y.1) }
      norm_map' x := ψ.norm_map x.1 }
  let e : L₁ ≃ L₂ :=
    { toFun x := ⟨mapLine ψ x.1, himg ▸ mem_image_of_mem _ x.2⟩
      invFun y := ⟨(mapLine ψ).symm y.1, by
        have hy' : y.1 ∈ L₁.image (mapLine ψ) := himg ▸ y.2
        obtain ⟨a, ha, hay⟩ := mem_image.mp hy'
        have ha' : (mapLine ψ).symm y.1 = a := by
          rw [← hay, (mapLine ψ).symm_apply_apply]
        rwa [ha']⟩
      left_inv x := Subtype.ext ((mapLine ψ).symm_apply_apply x.1)
      right_inv y := Subtype.ext ((mapLine ψ).apply_symm_apply y.1) }
  refine ⟨φ, e, fun x u hu _ hmk ↦ ?_⟩
  change ψ u ∈ (mapLine ψ x.1).submodule
  have hmk' : mk ℝ (ψ u) (by simpa using ψ.injective.ne hu) = mapLine ψ x.1 :=
    (mapLine_mk ψ hu).symm.trans (congrArg (mapLine ψ) hmk)
  exact (mk_eq_iff_mem_submodule _ _).mp hmk'

private lemma span_range_surj {ι F : Type*} [Fintype ι] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (w : ι → F) (y : F) (hy : y ∈ Submodule.span ℝ (Set.range w)) :
    ∃ c : ι → ℝ, ∑ i, c i • w i = y := by
  classical
  induction hy using Submodule.span_induction with
  | mem _ hy =>
    obtain ⟨i, rfl⟩ := hy
    exact ⟨Pi.single i 1, by simp⟩
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ ha hb =>
    obtain ⟨ca, ha'⟩ := ha; obtain ⟨cb, hb'⟩ := hb
    exact ⟨ca + cb, by simp [add_smul, Finset.sum_add_distrib, ha', hb']⟩
  | smul r _ _ ha =>
    obtain ⟨ca, ha'⟩ := ha
    exact ⟨r • ca, by simp [mul_smul, ← Finset.smul_sum, ha']⟩

/-- Any two finite families of vectors with identical Gram matrices extend to a canonical linear
isometry equivalence between their linear spans mapping each `u i` to `v i`. -/
theorem exists_linearIsometryEquiv_span_of_gram {ι E₁ E₂ : Type*} [Finite ι]
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (u : ι → E₁) (v : ι → E₂) (hg : ∀ i j, ⟪u i, u j⟫_ℝ = ⟪v i, v j⟫_ℝ) :
    ∃ φ : Submodule.span ℝ (Set.range u) ≃ₗᵢ[ℝ] Submodule.span ℝ (Set.range v),
      ∀ i, (φ ⟨u i, Submodule.subset_span (Set.mem_range_self i)⟩ : E₂) = v i := by
  classical
  let _ := Fintype.ofFinite ι
  have hnorm (c : ι → ℝ) : ‖∑ i, c i • u i‖ = ‖∑ i, c i • v i‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [sq, sq, ← real_inner_self_eq_norm_mul_norm, ← real_inner_self_eq_norm_mul_norm]
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, hg]
  have hdiff (c₁ c₂ : ι → ℝ) :
      (∑ i, c₁ i • u i = ∑ i, c₂ i • u i) ↔ (∑ i, c₁ i • v i = ∑ i, c₂ i • v i) := by
    have hd := hnorm (c₁ - c₂)
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib] at hd
    rw [← sub_eq_zero, ← sub_eq_zero (a := ∑ i, c₁ i • v i), ← norm_eq_zero, ← norm_eq_zero (a :=
      (∑ i, c₁ i • v i) - ∑ i, c₂ i • v i), hd]
  let toF (x : Submodule.span ℝ (Set.range u)) : Submodule.span ℝ (Set.range v) :=
    ⟨∑ i, (span_range_surj u x.1 x.2).choose i • v i,
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩
  let invF (y : Submodule.span ℝ (Set.range v)) : Submodule.span ℝ (Set.range u) :=
    ⟨∑ i, (span_range_surj v y.1 y.2).choose i • u i,
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩
  have htoF (c : ι → ℝ) (hc : (∑ i, c i • u i) ∈ Submodule.span ℝ (Set.range u)) :
      (toF ⟨∑ i, c i • u i, hc⟩ : E₂) = ∑ i, c i • v i :=
    (hdiff _ c).mp (span_range_surj u _ hc).choose_spec
  have hinvF (c : ι → ℝ) (hc : (∑ i, c i • v i) ∈ Submodule.span ℝ (Set.range v)) :
      (invF ⟨∑ i, c i • v i, hc⟩ : E₁) = ∑ i, c i • u i :=
    (hdiff _ c).mpr (span_range_surj v _ hc).choose_spec
  let φ : Submodule.span ℝ (Set.range u) ≃ₗᵢ[ℝ] Submodule.span ℝ (Set.range v) :=
    { toLinearEquiv :=
      { toFun := toF
        invFun := invF
        map_add' x y := Subtype.ext <| by
          obtain ⟨cx, hcx⟩ := span_range_surj u x.1 x.2
          obtain ⟨cy, hcy⟩ := span_range_surj u y.1 y.2
          have hadd : (x + y : Submodule.span ℝ (Set.range u)) =
              ⟨∑ i, (cx + cy) i • u i, Submodule.sum_mem _ fun i _ ↦
                Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩ :=
            Subtype.ext (by simp [add_smul, Finset.sum_add_distrib, hcx, hcy])
          have hx' : x = ⟨∑ i, cx i • u i, hcx.symm ▸ x.2⟩ := Subtype.ext hcx.symm
          have hy' : y = ⟨∑ i, cy i • u i, hcy.symm ▸ y.2⟩ := Subtype.ext hcy.symm
          have hx_eq : toF x = toF ⟨∑ i, cx i • u i, hcx.symm ▸ x.2⟩ := congrArg toF hx'
          have hy_eq : toF y = toF ⟨∑ i, cy i • u i, hcy.symm ▸ y.2⟩ := congrArg toF hy'
          rw [hadd, htoF, hx_eq, hy_eq]
          simp only [Submodule.coe_add, htoF]
          simp [add_smul, Finset.sum_add_distrib]
        map_smul' r x := Subtype.ext <| by
          obtain ⟨cx, hcx⟩ := span_range_surj u x.1 x.2
          have hsm : (r • x : Submodule.span ℝ (Set.range u)) =
              ⟨∑ i, (r • cx) i • u i, Submodule.sum_mem _ fun i _ ↦
                Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩ :=
            Subtype.ext (by simp [mul_smul, ← Finset.smul_sum, hcx])
          have hx' : x = ⟨∑ i, cx i • u i, hcx.symm ▸ x.2⟩ := Subtype.ext hcx.symm
          have hx_eq : toF x = toF ⟨∑ i, cx i • u i, hcx.symm ▸ x.2⟩ := congrArg toF hx'
          rw [hsm, htoF, RingHom.id_apply, hx_eq]
          simp only [Submodule.coe_smul, htoF]
          simp [mul_smul, ← Finset.smul_sum]
        left_inv x := Subtype.ext <| by
          obtain ⟨cx, hcx⟩ := span_range_surj u x.1 x.2
          have hx' : x = ⟨∑ i, cx i • u i, hcx.symm ▸ x.2⟩ := Subtype.ext hcx.symm
          have h1 : toF x = ⟨∑ i, cx i • v i, Submodule.sum_mem _ fun i _ ↦
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩ :=
            Subtype.ext (by rw [hx', htoF])
          rw [h1, hinvF, hcx]
        right_inv y := Subtype.ext <| by
          obtain ⟨cy, hcy⟩ := span_range_surj v y.1 y.2
          have hy' : y = ⟨∑ i, cy i • v i, hcy.symm ▸ y.2⟩ := Subtype.ext hcy.symm
          have h1 : invF y = ⟨∑ i, cy i • u i, Submodule.sum_mem _ fun i _ ↦
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩ :=
            Subtype.ext (by rw [hy', hinvF])
          rw [h1, htoF, hcy] }
      norm_map' x := by
        obtain ⟨cx, hcx⟩ := span_range_surj u x.1 x.2
        have hx' : x = ⟨∑ i, cx i • u i, hcx.symm ▸ x.2⟩ := Subtype.ext hcx.symm
        change ‖(toF x : E₂)‖ = ‖x.1‖
        rw [hx', htoF]; dsimp; rw [← hnorm cx, hcx] }
  refine ⟨φ, fun i ↦ ?_⟩
  let c0 : ι → ℝ := Pi.single i 1
  have hmem_sum : (∑ j, c0 j • u j) ∈ Submodule.span ℝ (Set.range u) :=
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hui : (⟨u i, Submodule.subset_span ⟨i, rfl⟩⟩ :
      Submodule.span ℝ (Set.range u)) = ⟨∑ j, c0 j • u j, hmem_sum⟩ :=
    Subtype.ext (by simp [c0])
  change (toF _ : E₂) = v i
  rw [hui, htoF]; simp [c0]

private lemma star_ordered_reps {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq (ℙ ℝ E)] {a b c : ℙ ℝ E} (hS : IsStar {a, b, c}) :
    ∃ (ua ub uc : E) (ha : ua ≠ 0) (hb : ub ≠ 0) (hc : uc ≠ 0),
      ‖ua‖ = 1 ∧ ‖ub‖ = 1 ∧ ‖uc‖ = 1 ∧ ua + ub + uc = 0 ∧
      mk ℝ ua ha = a ∧ mk ℝ ub hb = b ∧ mk ℝ uc hc = c := by
  have h12 : a ≠ b := by
    intro h; have hc3 := hS.card_eq_three; rw [h, Finset.insert_idem] at hc3
    have := Finset.card_le_two (a := b) (b := c); omega
  have h13 : a ≠ c := by
    intro h; have hc3 := hS.card_eq_three; rw [h] at hc3
    have he : ({c, b, c} : Finset (ℙ ℝ E)) = {b, c} := by ext z; simp [or_comm]
    rw [he] at hc3; have := Finset.card_le_two (a := b) (b := c); omega
  have h23 : b ≠ c := by
    intro h; have hc3 := hS.card_eq_three; rw [h] at hc3
    have he : ({a, c, c} : Finset (ℙ ℝ E)) = {a, c} := by ext z; simp
    rw [he] at hc3; have := Finset.card_le_two (a := a) (b := c); omega
  obtain ⟨_, u₁, u₂, u₃, h₁, h₂, h₃, n₁, n₂, n₃, heq, hsum⟩ := (isStar_iff _).mp hS
  have hm : ∀ l ∈ ({a, b, c} : Finset (ℙ ℝ E)),
      l = mk ℝ u₁ h₁ ∨ l = mk ℝ u₂ h₂ ∨ l = mk ℝ u₃ h₃ := fun l hl ↦ by
    simpa only [mem_insert, mem_singleton] using (heq ▸ hl : l ∈ ({_, _, _} : Finset _))
  rcases hm a (by simp) with ha' | ha' | ha' <;> rcases hm b (by simp) with hb' | hb' | hb' <;>
  rcases hm c (by simp) with hc' | hc' | hc'
  all_goals first
    | exact absurd (ha'.trans hb'.symm) h12 | exact absurd (ha'.trans hc'.symm) h13
    | exact absurd (hb'.trans hc'.symm) h23
    | (refine ⟨_, _, _, _, _, _, ?_, ?_, ?_, ?_, ha'.symm, hb'.symm, hc'.symm⟩
       all_goals first | assumption | (rw [← hsum]; abel))

private lemma canonical_decompA_gram {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq (ℙ ℝ E)] {L : Finset (ℙ ℝ E)} {a b c : ℙ ℝ E}
    (hL : IsStarClosed L) (hS : IsStar {a, b, c}) (hsub : {a, b, c} ⊆ L) :
    ∃ (ua ub uc : E) (ha : ua ≠ 0) (hb : ub ≠ 0) (hc : uc ≠ 0),
      ‖ua‖ = 1 ∧ ‖ub‖ = 1 ∧ ‖uc‖ = 1 ∧ ua + ub + uc = 0 ∧
      mk ℝ ua ha = a ∧ mk ℝ ub hb = b ∧ mk ℝ uc hc = c ∧
      ⟪ua, ub⟫_ℝ = -(1 / 2) ∧
      ∃ (u : starDecompA L a b c → E),
        (∀ x, ∃ hx : u x ≠ 0, ‖u x‖ = 1 ∧ mk ℝ (u x) hx = x.1 ∧
          ⟪u x, ua⟫_ℝ = 0 ∧ ⟪u x, ub⟫_ℝ = 1 / 2 ∧ ⟪u x, uc⟫_ℝ = -(1 / 2)) ∧
        ∀ x y, (x = y → ⟪u x, u y⟫_ℝ = 1) ∧
          ((nonOrthGraph (starDecompA L a b c)).Adj x y → ⟪u x, u y⟫_ℝ = 1 / 2) ∧
          (x ≠ y → ¬ (nonOrthGraph (starDecompA L a b c)).Adj x y → ⟪u x, u y⟫_ℝ = 0) := by
  classical
  obtain ⟨ua, ub, uc, ha, hb, hc', na, nb, nc, sum, ea, eb, ec⟩ := star_ordered_reps hS
  have in_ab : ⟪ua, ub⟫_ℝ = -(1 / 2) := by
    have hn : ‖ua + ub‖ = 1 := by rw [eq_neg_of_add_eq_zero_left sum, norm_neg, nc]
    have h := congrArg (· ^ 2) hn
    rw [norm_add_sq_real, na, nb, one_pow] at h; linarith
  have hrep_x (x : starDecompA L a b c) :
      ∃ (ux : E) (hx : ux ≠ 0), ‖ux‖ = 1 ∧ mk ℝ ux hx = x.1 ∧
        ⟪ux, ua⟫_ℝ = 0 ∧ ⟪ux, ub⟫_ℝ = 1 / 2 ∧ ⟪ux, uc⟫_ℝ = -(1 / 2) := by
    obtain ⟨hxL, _, hxb, _, hoa, hob, _⟩ := mem_starDecompA.mp x.2
    have hcos : lineCosine x.1 (mk ℝ ub hb) = 1 / 2 :=
      eb ▸ (hL.isLineSystem.cosine_eq_zero_or_half hxL (hsub (by simp)) hxb).resolve_left hob
    obtain ⟨v, hv, nv, hv_eq⟩ := exists_unitRep x.1
    rw [← hv_eq, lineCosine_eq_abs_inner_of_unit nv nb] at hcos
    obtain ⟨ux, hx, nx, hmkx, huxb⟩ : ∃ (ux : E) (hx : ux ≠ 0),
        ‖ux‖ = 1 ∧ mk ℝ ux hx = x.1 ∧ ⟪ux, ub⟫_ℝ = 1 / 2 := by
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp hcos with h | h
      · exact ⟨v, hv, nv, hv_eq, h⟩
      · exact ⟨-v, neg_ne_zero.mpr hv, by simpa, (mk_neg_eq hv).trans hv_eq,
          by rw [inner_neg_left, h]; ring⟩
    have huxa : ⟪ux, ua⟫_ℝ = 0 := by
      rw [← lineOrthogonal_mk ux ua hx ha, hmkx, ea]; exact hoa
    have huxc : ⟪ux, uc⟫_ℝ = -(1 / 2) := by
      have h0 : ⟪ux, ua⟫_ℝ + ⟪ux, ub⟫_ℝ + ⟪ux, uc⟫_ℝ = 0 := by
        rw [← inner_add_right, ← inner_add_right, sum, inner_zero_right]
      linarith
    exact ⟨ux, hx, nx, hmkx, huxa, huxb, huxc⟩
  let u : starDecompA L a b c → E := fun x ↦ (hrep_x x).choose
  refine ⟨ua, ub, uc, ha, hb, hc', na, nb, nc, sum, ea, eb, ec, in_ab, u,
    fun x ↦ (hrep_x x).choose_spec, fun x y ↦ ⟨fun hxy ↦ ?_, fun hadj ↦ ?_, fun hxy hnad ↦ ?_⟩⟩
  · obtain ⟨_, nx, _⟩ := (hrep_x x).choose_spec
    subst hxy; rw [real_inner_self_eq_norm_mul_norm, nx, mul_one]
  · obtain ⟨_, nx, hmkx, hxa, hxb, _⟩ := (hrep_x x).choose_spec
    obtain ⟨_, ny, hmky, hya, hyb, _⟩ := (hrep_x y).choose_spec
    have hne : x ≠ y := ((nonOrthGraph_adj _ _ _).mp hadj).1
    have hcos := (hL.isLineSystem.cosine_eq_zero_or_half (mem_starDecompA.mp x.2).1
      (mem_starDecompA.mp y.2).1 (fun h ↦ hne (Subtype.ext h))).resolve_left
      ((nonOrthGraph_adj _ _ _).mp hadj).2
    rw [← hmkx, ← hmky, lineCosine_eq_abs_inner_of_unit nx ny] at hcos
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp hcos with hpos | hneg
    · exact hpos
    · exfalso
      have hsq : ‖u x + u y - ub‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, norm_add_sq_real, inner_add_left, nx, ny, nb, hxb, hyb, hneg]
        norm_num
      have hin := congrArg (⟪·, ua⟫_ℝ) (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)))
      rw [inner_add_left, hxa, hya, add_zero, real_inner_comm, in_ab] at hin; norm_num at hin
  · obtain ⟨_, _, hmkx, _⟩ := (hrep_x x).choose_spec
    obtain ⟨_, _, hmky, _⟩ := (hrep_x y).choose_spec
    have ho : LineOrthogonal x.1 y.1 := by
      by_contra hno'; exact hnad ((nonOrthGraph_adj _ _ _).mpr ⟨hxy, hno'⟩)
    rw [← hmkx, ← hmky, lineOrthogonal_mk] at ho; exact ho

private noncomputable def mappedLines {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (L₁ : Finset (ℙ ℝ E₁)) (L₂ : Finset (ℙ ℝ E₂))
    (φ : lineSpan L₁ ≃ₗᵢ[ℝ] lineSpan L₂) : Finset (ℙ ℝ E₁) :=
  let _ := Classical.propDecidable
  L₁.filter fun l ↦ ∃ l₂ ∈ L₂, ∀ (u : E₁) (hu : u ≠ 0) (huL : u ∈ lineSpan L₁),
    mk ℝ u hu = l → (φ ⟨u, huL⟩ : E₂) ∈ l₂.submodule

private lemma mem_mappedLines {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {L₁ : Finset (ℙ ℝ E₁)} {L₂ : Finset (ℙ ℝ E₂)}
    {φ : lineSpan L₁ ≃ₗᵢ[ℝ] lineSpan L₂} {l : ℙ ℝ E₁} :
    l ∈ mappedLines L₁ L₂ φ ↔ l ∈ L₁ ∧ ∃ l₂ ∈ L₂,
      ∀ (u : E₁) (hu : u ≠ 0) (huL : u ∈ lineSpan L₁),
        mk ℝ u hu = l → (φ ⟨u, huL⟩ : E₂) ∈ l₂.submodule := by
  classical
  simp [mappedLines]

private lemma starClosed_mappedLines {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {L₁ : Finset (ℙ ℝ E₁)} {L₂ : Finset (ℙ ℝ E₂)} (hL₁ : IsStarClosed L₁) (hL₂ : IsStarClosed L₂)
    (φ : lineSpan L₁ ≃ₗᵢ[ℝ] lineSpan L₂) : IsStarClosed (mappedLines L₁ L₂ φ) := by
  classical
  refine (isStarClosed_iff _).mpr ⟨hL₁.isLineSystem.subset (fun l hl ↦
      (mem_mappedLines.mp hl).1), fun l₁ hl₁ l₂ hl₂ l₃ hne hcos hS ↦ ?_⟩
  obtain ⟨hl₁L, m₁, hm₁L, hm₁⟩ := mem_mappedLines.mp hl₁
  obtain ⟨hl₂L, m₂, hm₂L, hm₂⟩ := mem_mappedLines.mp hl₂
  have hl₃L : l₃ ∈ L₁ := ((isStarClosed_iff L₁).mp hL₁).2 l₁ hl₁L l₂ hl₂L l₃ hne hcos hS
  obtain ⟨w₁, w₂, w₃, h1, h2, h3, n1, n2, n3, hs, e1, e2, e3⟩ := star_ordered_reps hS
  have hw1 : w₁ ∈ lineSpan L₁ := submodule_le_lineSpan hl₁L ((mk_eq_iff_mem_submodule h1 _).mp e1)
  have hw2 : w₂ ∈ lineSpan L₁ := submodule_le_lineSpan hl₂L ((mk_eq_iff_mem_submodule h2 _).mp e2)
  have hw3 : w₃ ∈ lineSpan L₁ := submodule_le_lineSpan hl₃L ((mk_eq_iff_mem_submodule h3 _).mp e3)
  let pw₁ := φ ⟨w₁, hw1⟩
  let pw₂ := φ ⟨w₂, hw2⟩
  let pw₃ := φ ⟨w₃, hw3⟩
  have hnw (x : lineSpan L₁) (hx : ‖x.1‖ = 1) : ‖(φ x : E₂)‖ = 1 := (φ.norm_map x).trans hx
  have hnz (x : lineSpan L₁) (hx : ‖x.1‖ = 1) : (φ x : E₂) ≠ 0 :=
    norm_ne_zero_iff.mp ((hnw x hx) ▸ one_ne_zero)
  have np1 : ‖(pw₁ : E₂)‖ = 1 := hnw _ n1
  have np2 : ‖(pw₂ : E₂)‖ = 1 := hnw _ n2
  have np3 : ‖(pw₃ : E₂)‖ = 1 := hnw _ n3
  have hp1 : (pw₁ : E₂) ≠ 0 := hnz _ n1
  have hp2 : (pw₂ : E₂) ≠ 0 := hnz _ n2
  have hp3 : (pw₃ : E₂) ≠ 0 := hnz _ n3
  have hpw_sum : (pw₁ : E₂) + (pw₂ : E₂) + (pw₃ : E₂) = 0 := by
    have hs' : (⟨w₁, hw1⟩ : lineSpan L₁) + ⟨w₂, hw2⟩ + ⟨w₃, hw3⟩ = 0 := Subtype.ext hs
    simpa [pw₁, pw₂, pw₃] using congrArg (fun x : lineSpan L₂ ↦ (x : E₂))
      (by rw [← map_add, ← map_add, hs', map_zero] : pw₁ + pw₂ + pw₃ = 0)
  have hcos12 : lineCosine (mk ℝ (pw₁ : E₂) hp1) (mk ℝ (pw₂ : E₂) hp2) = 1 / 2 := by
    have hn : ‖(pw₁ : E₂) + (pw₂ : E₂)‖ = 1 := by
      rw [eq_neg_of_add_eq_zero_left hpw_sum, norm_neg, np3]
    have hsq := congrArg (· ^ 2) hn
    rw [norm_add_sq_real, np1, np2, one_pow] at hsq
    rw [lineCosine_eq_abs_inner_of_unit np1 np2, show ⟪(pw₁ : E₂), (pw₂ : E₂)⟫_ℝ = -(1 / 2) by
      linarith]
    norm_num
  have hn12 : mk ℝ (pw₁ : E₂) hp1 ≠ mk ℝ (pw₂ : E₂) hp2 := fun h ↦ by
    rw [h, lineCosine_self] at hcos12; norm_num at hcos12
  have hn13 : mk ℝ (pw₁ : E₂) hp1 ≠ mk ℝ (pw₃ : E₂) hp3 := fun h ↦ by
    have hn : ‖(pw₁ : E₂) + (pw₃ : E₂)‖ = 1 := by
      rw [show (pw₁ : E₂) + (pw₃ : E₂) = -(pw₂ : E₂) from
        eq_neg_of_add_eq_zero_left (by rw [← hpw_sum]; abel), norm_neg, np2]
    have hsq := congrArg (· ^ 2) hn
    rw [norm_add_sq_real, np1, np3, one_pow] at hsq
    have hlc := congrArg (lineCosine (mk ℝ (pw₁ : E₂) hp1)) h
    rw [lineCosine_self, lineCosine_eq_abs_inner_of_unit np1 np3,
      show ⟪(pw₁ : E₂), (pw₃ : E₂)⟫_ℝ = -(1 / 2) by linarith] at hlc
    norm_num at hlc
  have hn23 : mk ℝ (pw₂ : E₂) hp2 ≠ mk ℝ (pw₃ : E₂) hp3 := fun h ↦ by
    have h23 : (pw₂ : E₂) + (pw₃ : E₂) = -(pw₁ : E₂) :=
      eq_neg_of_add_eq_zero_right (by rw [← hpw_sum]; abel)
    have hn : ‖(pw₂ : E₂) + (pw₃ : E₂)‖ = 1 := by rw [h23, norm_neg, np1]
    have hsq := congrArg (· ^ 2) hn
    rw [norm_add_sq_real, np2, np3, one_pow] at hsq
    have hlc := congrArg (lineCosine (mk ℝ (pw₂ : E₂) hp2)) h
    rw [lineCosine_self, lineCosine_eq_abs_inner_of_unit np2 np3,
      show ⟪(pw₂ : E₂), (pw₃ : E₂)⟫_ℝ = -(1 / 2) by linarith] at hlc
    norm_num at hlc
  have hS_im : IsStar {mk ℝ (pw₁ : E₂) hp1, mk ℝ (pw₂ : E₂) hp2, mk ℝ (pw₃ : E₂) hp3} :=
    (isStar_iff _).mpr ⟨by simp [Finset.card_insert_of_notMem, hn12, hn13, hn23],
      pw₁, pw₂, pw₃, hp1, hp2, hp3, np1, np2, np3, rfl, hpw_sum⟩
  have h1L₂ : mk ℝ (pw₁ : E₂) hp1 ∈ L₂ := by
    rwa [(mk_eq_iff_mem_submodule hp1 m₁).mpr (hm₁ w₁ h1 hw1 e1)]
  have h2L₂ : mk ℝ (pw₂ : E₂) hp2 ∈ L₂ := by
    rwa [(mk_eq_iff_mem_submodule hp2 m₂).mpr (hm₂ w₂ h2 hw2 e2)]
  have h3L₂ : mk ℝ (pw₃ : E₂) hp3 ∈ L₂ :=
    ((isStarClosed_iff L₂).mp hL₂).2 _ h1L₂ _ h2L₂ _ hn12 hcos12 hS_im
  refine mem_mappedLines.mpr ⟨hl₃L, _, h3L₂, fun u hu huL hu_mk ↦ ?_⟩
  have hu_sub : u ∈ (mk ℝ w₃ h3).submodule :=
    (mk_eq_iff_mem_submodule hu _).mp (hu_mk.trans e3.symm)
  rw [submodule_mk, Submodule.mem_span_singleton] at hu_sub
  obtain ⟨r, rfl⟩ := hu_sub
  have hsm : (⟨r • w₃, huL⟩ : lineSpan L₁) = r • ⟨w₃, hw3⟩ := rfl
  change (φ ⟨r • w₃, huL⟩ : E₂) ∈ (mk ℝ (pw₃ : E₂) hp3).submodule
  rw [hsm, map_smul]; exact Submodule.smul_mem _ _ (mem_mk_sub _)

private lemma all_lines_mapped_of_generators {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [DecidableEq (ℙ ℝ E₁)]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [DecidableEq (ℙ ℝ E₂)]
    {L₁ : Finset (ℙ ℝ E₁)} {a₁ b₁ c₁ : ℙ ℝ E₁} (hL₁ : IsStarClosed L₁)
    (hInd₁ : IsIndecomposable L₁) (hS₁ : IsStar {a₁, b₁, c₁}) (hsub₁ : {a₁, b₁, c₁} ⊆ L₁)
    {L₂ : Finset (ℙ ℝ E₂)} {a₂ b₂ c₂ : ℙ ℝ E₂} (hL₂ : IsStarClosed L₂)
    (hsub₂ : {a₂, b₂, c₂} ⊆ L₂)
    (φ : lineSpan L₁ ≃ₗᵢ[ℝ] lineSpan L₂)
    (ua₁ ub₁ uc₁ : E₁) (ha₁ : ua₁ ≠ 0) (hb₁ : ub₁ ≠ 0) (hc₁ : uc₁ ≠ 0)
    (sum₁ : ua₁ + ub₁ + uc₁ = 0) (ea₁ : mk ℝ ua₁ ha₁ = a₁) (eb₁ : mk ℝ ub₁ hb₁ = b₁)
    (ec₁ : mk ℝ uc₁ hc₁ = c₁)
    (ua₂ ub₂ uc₂ : E₂) (ha₂ : ua₂ ≠ 0) (hb₂ : ub₂ ≠ 0) (hc₂ : uc₂ ≠ 0)
    (sum₂ : ua₂ + ub₂ + uc₂ = 0) (ea₂ : mk ℝ ua₂ ha₂ = a₂) (eb₂ : mk ℝ ub₂ hb₂ = b₂)
    (ec₂ : mk ℝ uc₂ hc₂ = c₂)
    (u₁ : starDecompA L₁ a₁ b₁ c₁ → E₁) (u₂ : starDecompA L₂ a₂ b₂ c₂ → E₂)
    (eg : starDecompA L₁ a₁ b₁ c₁ → starDecompA L₂ a₂ b₂ c₂)
    (hu₁ : ∀ x, ∃ hx : u₁ x ≠ 0, mk ℝ (u₁ x) hx = x.1)
    (hu₂ : ∀ y, ∃ hy : u₂ y ≠ 0, mk ℝ (u₂ y) hy = y.1)
    (hφa : (φ ⟨ua₁, submodule_le_lineSpan (hsub₁ (by simp)) (ea₁ ▸ mem_mk_sub ha₁)⟩ : E₂) = ua₂)
    (hφb : (φ ⟨ub₁, submodule_le_lineSpan (hsub₁ (by simp)) (eb₁ ▸ mem_mk_sub hb₁)⟩ : E₂) = ub₂)
    (hφu : ∀ x, (φ ⟨u₁ x, submodule_le_lineSpan (mem_starDecompA.mp x.2).1
      ((hu₁ x).2 ▸ mem_mk_sub (hu₁ x).1)⟩ : E₂) = u₂ (eg x)) :
    ∀ l ∈ L₁, ∃ l₂ ∈ L₂, ∀ (u : E₁) (hu : u ≠ 0) (huL : u ∈ lineSpan L₁),
      mk ℝ u hu = l → (φ ⟨u, huL⟩ : E₂) ∈ l₂.submodule := by
  classical
  let T := mappedLines L₁ L₂ φ
  have hT_sc : IsStarClosed T := starClosed_mappedLines hL₁ hL₂ φ
  have hgen {l : ℙ ℝ E₁} (hl : l ∈ L₁) {w₁ : E₁} (hw₁ : w₁ ≠ 0) (hm₁ : mk ℝ w₁ hw₁ = l)
      {l₂ : ℙ ℝ E₂} (hl₂ : l₂ ∈ L₂) {w₂ : E₂} (hw₂ : w₂ ≠ 0) (hm₂ : mk ℝ w₂ hw₂ = l₂)
      (hφw : (φ ⟨w₁, submodule_le_lineSpan hl (hm₁ ▸ mem_mk_sub hw₁)⟩ : E₂) = w₂) : l ∈ T := by
    refine mem_mappedLines.mpr ⟨hl, l₂, hl₂, fun u hu huL hmk ↦ ?_⟩
    have hu_sub : u ∈ (mk ℝ w₁ hw₁).submodule :=
      (mk_eq_iff_mem_submodule hu _).mp (hmk.trans hm₁.symm)
    rw [submodule_mk, Submodule.mem_span_singleton] at hu_sub
    obtain ⟨r, rfl⟩ := hu_sub
    have hsm : (⟨r • w₁, huL⟩ : lineSpan L₁) =
        r • ⟨w₁, submodule_le_lineSpan hl (hm₁ ▸ mem_mk_sub hw₁)⟩ := rfl
    change (φ ⟨r • w₁, huL⟩ : E₂) ∈ l₂.submodule
    rw [hsm, map_smul]; change r • (φ ⟨w₁, _⟩ : E₂) ∈ l₂.submodule
    rw [hφw, ← hm₂]; exact Submodule.smul_mem _ _ (mem_mk_sub hw₂)
  have hsub_gen : {a₁, b₁, c₁} ∪ starDecompA L₁ a₁ b₁ c₁ ⊆ T := fun l hl ↦ by
    rcases mem_union.mp hl with hS | hA
    · simp only [mem_insert, mem_singleton] at hS
      rcases hS with rfl | rfl | rfl
      · exact hgen (hsub₁ (by simp)) ha₁ ea₁ (hsub₂ (by simp)) ha₂ ea₂ hφa
      · exact hgen (hsub₁ (by simp)) hb₁ eb₁ (hsub₂ (by simp)) hb₂ eb₂ hφb
      · refine hgen (hsub₁ (by simp)) hc₁ ec₁ (hsub₂ (by simp)) hc₂ ec₂ ?_
        have hs1 : (⟨uc₁, submodule_le_lineSpan (hsub₁ (by simp)) (ec₁ ▸ mem_mk_sub hc₁)⟩ :
            lineSpan L₁) = -((⟨ua₁, submodule_le_lineSpan (hsub₁ (by simp))
              (ea₁ ▸ mem_mk_sub ha₁)⟩ : lineSpan L₁) +
              ⟨ub₁, submodule_le_lineSpan (hsub₁ (by simp)) (eb₁ ▸ mem_mk_sub hb₁)⟩) :=
          Subtype.ext (eq_neg_of_add_eq_zero_right sum₁)
        rw [hs1, map_neg, map_add]
        change -((φ ⟨ua₁, _⟩ : E₂) + (φ ⟨ub₁, _⟩ : E₂)) = uc₂
        rw [hφa, hφb, ← eq_neg_of_add_eq_zero_right sum₂]
    · obtain ⟨hx0, hmkx⟩ := hu₁ ⟨l, hA⟩
      obtain ⟨hy0, hmky⟩ := hu₂ (eg ⟨l, hA⟩)
      exact hgen (mem_starDecompA.mp hA).1 hx0 hmkx
        (mem_starDecompA.mp (eg ⟨l, hA⟩).2).1 hy0 hmky (hφu ⟨l, hA⟩)
  have hL₁_sub_T : L₁ ⊆ T := by
    rw [← starClosure_star_union_decompA_eq hL₁ hInd₁ hS₁ hsub₁]
    exact starClosure_minimal hsub_gen hT_sc
  intro l hl; exact (mem_mappedLines.mp (hL₁_sub_T hl)).2

/-- Theorem 2.2 isometry criterion: if `L₁` and `L₂` are finite indecomposable star-closed line
systems containing stars `{a₁, b₁, c₁}` and `{a₂, b₂, c₂}` whose `starDecompA` non-orthogonality
graphs are isomorphic, then `L₁` and `L₂` are line-system isometric (`LineSystemIso L₁ L₂`). -/
theorem lineSystem_iso_of_starDecompA_iso {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] [DecidableEq (ℙ ℝ E₁)] [NormedAddCommGroup E₂]
    [InnerProductSpace ℝ E₂] [DecidableEq (ℙ ℝ E₂)]
    {L₁ : Finset (ℙ ℝ E₁)} {a₁ b₁ c₁ : ℙ ℝ E₁} (hL₁ : IsStarClosed L₁)
    (hInd₁ : IsIndecomposable L₁) (hS₁ : IsStar {a₁, b₁, c₁}) (hsub₁ : {a₁, b₁, c₁} ⊆ L₁)
    {L₂ : Finset (ℙ ℝ E₂)} {a₂ b₂ c₂ : ℙ ℝ E₂} (hL₂ : IsStarClosed L₂)
    (hInd₂ : IsIndecomposable L₂) (hS₂ : IsStar {a₂, b₂, c₂}) (hsub₂ : {a₂, b₂, c₂} ⊆ L₂)
    (eg : nonOrthGraph (starDecompA L₁ a₁ b₁ c₁) ≃g nonOrthGraph (starDecompA L₂ a₂ b₂ c₂)) :
    LineSystemIso L₁ L₂ := by
  classical
  obtain ⟨ua₁, ub₁, uc₁, ha₁, hb₁, hc₁, na₁, nb₁, _, sum₁, ea₁, eb₁, ec₁, ab₁,
    u₁, hu₁, hg₁⟩ := canonical_decompA_gram hL₁ hS₁ hsub₁
  obtain ⟨ua₂, ub₂, uc₂, ha₂, hb₂, hc₂, na₂, nb₂, _, sum₂, ea₂, eb₂, ec₂, ab₂,
    u₂, hu₂, hg₂⟩ := canonical_decompA_gram hL₂ hS₂ hsub₂
  let A₁ := starDecompA L₁ a₁ b₁ c₁
  let A₂ := starDecompA L₂ a₂ b₂ c₂
  let g₁ : Bool ⊕ A₁ → E₁ := Sum.elim (fun b ↦ if b then ub₁ else ua₁) u₁
  let g₂ : Bool ⊕ A₁ → E₂ := Sum.elim (fun b ↦ if b then ub₂ else ua₂) (fun x ↦ u₂ (eg x))
  have hgram : ∀ p q, ⟪g₁ p, g₁ q⟫_ℝ = ⟪g₂ p, g₂ q⟫_ℝ := fun p q ↦ by
    rcases p with b | x <;> rcases q with c | y
    · cases b <;> cases c <;> simp [g₁, g₂, na₁, nb₁, na₂, nb₂, ab₁, ab₂,
        real_inner_comm ua₁ ub₁, real_inner_comm ua₂ ub₂]
    · obtain ⟨_, _, _, hya, hyb, _⟩ := hu₁ y; obtain ⟨_, _, _, hy2a, hy2b, _⟩ := hu₂ (eg y)
      cases b
      · change ⟪ua₁, u₁ y⟫_ℝ = ⟪ua₂, u₂ (eg y)⟫_ℝ
        linarith [real_inner_comm ua₁ (u₁ y), real_inner_comm ua₂ (u₂ (eg y)), hya, hy2a]
      · change ⟪ub₁, u₁ y⟫_ℝ = ⟪ub₂, u₂ (eg y)⟫_ℝ
        linarith [real_inner_comm ub₁ (u₁ y), real_inner_comm ub₂ (u₂ (eg y)), hyb, hy2b]
    · obtain ⟨_, _, _, hxa, hxb, _⟩ := hu₁ x; obtain ⟨_, _, _, hx2a, hx2b, _⟩ := hu₂ (eg x)
      cases c <;> simp [g₁, g₂, hxa, hxb, hx2a, hx2b]
    · change ⟪u₁ x, u₁ y⟫_ℝ = ⟪u₂ (eg x), u₂ (eg y)⟫_ℝ
      by_cases hxy : x = y
      · rw [(hg₁ x y).1 hxy, (hg₂ (eg x) (eg y)).1 (congrArg eg hxy)]
      · by_cases hadj : (nonOrthGraph A₁).Adj x y
        · rw [(hg₁ x y).2.1 hadj, (hg₂ (eg x) (eg y)).2.1 ((eg.map_rel_iff).mpr hadj)]
        · rw [(hg₁ x y).2.2 hxy hadj,
            (hg₂ (eg x) (eg y)).2.2 (eg.injective.ne hxy) (mt (eg.map_rel_iff).mp hadj)]
  obtain ⟨φ₀, hφ₀⟩ := exists_linearIsometryEquiv_span_of_gram g₁ g₂ hgram
  have hspan₁ : Submodule.span ℝ (Set.range g₁) = lineSpan L₁ := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨p, rfl⟩; rcases p with b | x
      · cases b <;> [exact submodule_le_lineSpan (hsub₁ (by simp)) (ea₁ ▸ mem_mk_sub ha₁);
          exact submodule_le_lineSpan (hsub₁ (by simp)) (eb₁ ▸ mem_mk_sub hb₁)]
      · exact submodule_le_lineSpan (mem_starDecompA.mp x.2).1
          ((hu₁ x).2.2.1 ▸ mem_mk_sub (hu₁ x).1)
    · have hgen : Submodule.span ℝ (⋃ m ∈ ({a₁, b₁, c₁} ∪ A₁), (m.submodule : Set E₁)) ≤
          Submodule.span ℝ (Set.range g₁) := Submodule.span_le.mpr fun z hz ↦ by
        obtain ⟨m, hm, hzm⟩ := Set.mem_iUnion₂.mp hz
        have hinc : m.submodule ≤ Submodule.span ℝ (Set.range g₁) := by
          rcases mem_union.mp hm with hmS | hmA
          · simp only [mem_insert, mem_singleton] at hmS
            rcases hmS with rfl | rfl | rfl
            · rw [← ea₁, submodule_mk, Submodule.span_singleton_le_iff_mem]
              exact Submodule.subset_span ⟨.inl false, rfl⟩
            · rw [← eb₁, submodule_mk, Submodule.span_singleton_le_iff_mem]
              exact Submodule.subset_span ⟨.inl true, rfl⟩
            · rw [← ec₁, submodule_mk, Submodule.span_singleton_le_iff_mem,
                eq_neg_of_add_eq_zero_right sum₁]
              exact neg_mem (add_mem (Submodule.subset_span ⟨.inl false, rfl⟩)
                (Submodule.subset_span ⟨.inl true, rfl⟩))
          · obtain ⟨_, _, hmkx, _⟩ := hu₁ ⟨m, hmA⟩
            have hm_eq : mk ℝ (u₁ ⟨m, hmA⟩) (hu₁ ⟨m, hmA⟩).1 = m := hmkx
            rw [← hm_eq, submodule_mk, Submodule.span_singleton_le_iff_mem]
            exact Submodule.subset_span ⟨.inr ⟨m, hmA⟩, rfl⟩
        exact hinc hzm
      intro z hz; obtain ⟨l, hl, hzl⟩ := Set.mem_iUnion₂.mp hz
      rw [← starClosure_star_union_decompA_eq hL₁ hInd₁ hS₁ hsub₁] at hl
      exact hgen (submodule_le_span_of_mem_starClosure hl hzl)
  have hspan₂ : Submodule.span ℝ (Set.range g₂) = lineSpan L₂ := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨p, rfl⟩; rcases p with b | x
      · cases b <;> [exact submodule_le_lineSpan (hsub₂ (by simp)) (ea₂ ▸ mem_mk_sub ha₂);
          exact submodule_le_lineSpan (hsub₂ (by simp)) (eb₂ ▸ mem_mk_sub hb₂)]
      · exact submodule_le_lineSpan (mem_starDecompA.mp (eg x).2).1
          ((hu₂ (eg x)).2.2.1 ▸ mem_mk_sub (hu₂ (eg x)).1)
    · have hgen : Submodule.span ℝ (⋃ m ∈ ({a₂, b₂, c₂} ∪ A₂), (m.submodule : Set E₂)) ≤
          Submodule.span ℝ (Set.range g₂) := Submodule.span_le.mpr fun z hz ↦ by
        obtain ⟨m, hm, hzm⟩ := Set.mem_iUnion₂.mp hz
        have hinc : m.submodule ≤ Submodule.span ℝ (Set.range g₂) := by
          rcases mem_union.mp hm with hmS | hmA
          · simp only [mem_insert, mem_singleton] at hmS
            rcases hmS with rfl | rfl | rfl
            · rw [← ea₂, submodule_mk, Submodule.span_singleton_le_iff_mem]
              exact Submodule.subset_span ⟨.inl false, rfl⟩
            · rw [← eb₂, submodule_mk, Submodule.span_singleton_le_iff_mem]
              exact Submodule.subset_span ⟨.inl true, rfl⟩
            · rw [← ec₂, submodule_mk, Submodule.span_singleton_le_iff_mem,
                eq_neg_of_add_eq_zero_right sum₂]
              exact neg_mem (add_mem (Submodule.subset_span ⟨.inl false, rfl⟩)
                (Submodule.subset_span ⟨.inl true, rfl⟩))
          · obtain ⟨_, _, hmkx, _⟩ := hu₂ (eg (eg.symm ⟨m, hmA⟩))
            have hm_eq : mk ℝ (u₂ (eg (eg.symm ⟨m, hmA⟩)))
                (hu₂ (eg (eg.symm ⟨m, hmA⟩))).1 = m :=
              hmkx.trans (congrArg Subtype.val (eg.apply_symm_apply ⟨m, hmA⟩))
            rw [← hm_eq, submodule_mk, Submodule.span_singleton_le_iff_mem]
            exact Submodule.subset_span ⟨.inr (eg.symm ⟨m, hmA⟩), rfl⟩
        exact hinc hzm
      intro z hz; obtain ⟨l, hl, hzl⟩ := Set.mem_iUnion₂.mp hz
      rw [← starClosure_star_union_decompA_eq hL₂ hInd₂ hS₂ hsub₂] at hl
      exact hgen (submodule_le_span_of_mem_starClosure hl hzl)
  let eq₁ : lineSpan L₁ ≃ₗᵢ[ℝ] Submodule.span ℝ (Set.range g₁) :=
    { toLinearEquiv := LinearEquiv.ofEq _ _ hspan₁.symm, norm_map' _ := rfl }
  let eq₂ : Submodule.span ℝ (Set.range g₂) ≃ₗᵢ[ℝ] lineSpan L₂ :=
    { toLinearEquiv := LinearEquiv.ofEq _ _ hspan₂, norm_map' _ := rfl }
  let φ : lineSpan L₁ ≃ₗᵢ[ℝ] lineSpan L₂ := (eq₁.trans φ₀).trans eq₂
  have hφ_eval : ∀ (x : E₁) (hx1 : x ∈ lineSpan L₁) (hx2 : x ∈ Submodule.span ℝ (Set.range g₁)),
      (φ ⟨x, hx1⟩ : E₂) = (φ₀ ⟨x, hx2⟩ : E₂) := fun x hx1 hx2 ↦ rfl
  have hφa : (φ ⟨ua₁, submodule_le_lineSpan (hsub₁ (by simp)) (ea₁ ▸ mem_mk_sub ha₁)⟩ : E₂) =
      ua₂ :=
    (hφ_eval _ _ (Submodule.subset_span ⟨.inl false, rfl⟩)).trans (hφ₀ (.inl false))
  have hφb : (φ ⟨ub₁, submodule_le_lineSpan (hsub₁ (by simp)) (eb₁ ▸ mem_mk_sub hb₁)⟩ : E₂) =
      ub₂ :=
    (hφ_eval _ _ (Submodule.subset_span ⟨.inl true, rfl⟩)).trans (hφ₀ (.inl true))
  have hφu : ∀ x : A₁, (φ ⟨u₁ x, submodule_le_lineSpan (mem_starDecompA.mp x.2).1
      ((hu₁ x).2.2.1 ▸ mem_mk_sub (hu₁ x).1)⟩ : E₂) = u₂ (eg x) := fun x ↦
    (hφ_eval _ _ (Submodule.subset_span ⟨.inr x, rfl⟩)).trans (hφ₀ (.inr x))
  have hmap₁₂ := all_lines_mapped_of_generators hL₁ hInd₁ hS₁ hsub₁ hL₂ hsub₂ φ
    ua₁ ub₁ uc₁ ha₁ hb₁ hc₁ sum₁ ea₁ eb₁ ec₁ ua₂ ub₂ uc₂ ha₂ hb₂ hc₂ sum₂ ea₂ eb₂ ec₂
    u₁ u₂ eg (fun x ↦ ⟨(hu₁ x).1, (hu₁ x).2.2.1⟩) (fun y ↦ ⟨(hu₂ y).1, (hu₂ y).2.2.1⟩)
    hφa hφb hφu
  have hsym_pt {w₁ : E₁} {w₂ : E₂} (hw₁ : w₁ ∈ lineSpan L₁) (hw₂ : w₂ ∈ lineSpan L₂)
      (hpq : (φ ⟨w₁, hw₁⟩ : E₂) = w₂) : (φ.symm ⟨w₂, hw₂⟩ : E₁) = w₁ := by
    have hq' : (⟨w₂, hw₂⟩ : lineSpan L₂) = φ ⟨w₁, hw₁⟩ := Subtype.ext hpq.symm
    rw [hq', φ.symm_apply_apply]
  have hφa' : (φ.symm ⟨ua₂, submodule_le_lineSpan (hsub₂ (by simp))
      (ea₂ ▸ mem_mk_sub ha₂)⟩ : E₁) = ua₁ := hsym_pt _ _ hφa
  have hφb' : (φ.symm ⟨ub₂, submodule_le_lineSpan (hsub₂ (by simp))
      (eb₂ ▸ mem_mk_sub hb₂)⟩ : E₁) = ub₁ := hsym_pt _ _ hφb
  have hφu' : ∀ y : A₂, (φ.symm ⟨u₂ y, submodule_le_lineSpan (mem_starDecompA.mp y.2).1
      ((hu₂ y).2.2.1 ▸ mem_mk_sub (hu₂ y).1)⟩ : E₁) = u₁ (eg.symm y) := fun y ↦
    hsym_pt _ _ (by simpa [eg.apply_symm_apply] using hφu (eg.symm y))
  have hmap₂₁ := all_lines_mapped_of_generators hL₂ hInd₂ hS₂ hsub₂ hL₁ hsub₁ φ.symm
    ua₂ ub₂ uc₂ ha₂ hb₂ hc₂ sum₂ ea₂ eb₂ ec₂ ua₁ ub₁ uc₁ ha₁ hb₁ hc₁ sum₁ ea₁ eb₁ ec₁
    u₂ u₁ eg.symm (fun y ↦ ⟨(hu₂ y).1, (hu₂ y).2.2.1⟩) (fun x ↦ ⟨(hu₁ x).1, (hu₁ x).2.2.1⟩)
    hφa' hφb' hφu'
  let toE (x : L₁) : L₂ := ⟨(hmap₁₂ x.1 x.2).choose, (hmap₁₂ x.1 x.2).choose_spec.1⟩
  let invE (y : L₂) : L₁ := ⟨(hmap₂₁ y.1 y.2).choose, (hmap₂₁ y.1 y.2).choose_spec.1⟩
  have h_left (x : L₁) : invE (toE x) = x := Subtype.ext <| by
    obtain ⟨w, hw, _, hw_mk⟩ := exists_unitRep x.1
    have hwL : w ∈ lineSpan L₁ :=
      submodule_le_lineSpan x.2 ((mk_eq_iff_mem_submodule hw _).mp hw_mk)
    have hm2 : (φ ⟨w, hwL⟩ : E₂) ∈ (toE x).1.submodule :=
      (hmap₁₂ x.1 x.2).choose_spec.2 w hw hwL hw_mk
    have hw2 : (φ ⟨w, hwL⟩ : E₂) ≠ 0 := fun h0 ↦ by
      have hz : φ ⟨w, hwL⟩ = φ 0 := Subtype.ext (by simp [h0])
      exact hw (congrArg Subtype.val (φ.injective hz))
    have hmk2 : mk ℝ (φ ⟨w, hwL⟩ : E₂) hw2 = (toE x).1 :=
      (mk_eq_iff_mem_submodule hw2 _).mpr hm2
    have hm1 : (φ.symm ⟨(φ ⟨w, hwL⟩ : E₂), (φ ⟨w, hwL⟩).2⟩ : E₁) ∈ (invE (toE x)).1.submodule :=
      (hmap₂₁ (toE x).1 (toE x).2).choose_spec.2 _ hw2 (φ ⟨w, hwL⟩).2 hmk2
    have hcoe1 : (φ.symm ⟨(φ ⟨w, hwL⟩ : E₂), (φ ⟨w, hwL⟩).2⟩ : E₁) = w :=
      congrArg Subtype.val (φ.symm_apply_apply ⟨w, hwL⟩)
    rw [hcoe1] at hm1
    exact ((mk_eq_iff_mem_submodule hw _).mpr hm1).symm.trans hw_mk
  have h_right (y : L₂) : toE (invE y) = y := Subtype.ext <| by
    obtain ⟨w, hw, _, hw_mk⟩ := exists_unitRep y.1
    have hwL : w ∈ lineSpan L₂ :=
      submodule_le_lineSpan y.2 ((mk_eq_iff_mem_submodule hw _).mp hw_mk)
    have hm1 : (φ.symm ⟨w, hwL⟩ : E₁) ∈ (invE y).1.submodule :=
      (hmap₂₁ y.1 y.2).choose_spec.2 w hw hwL hw_mk
    have hw1 : (φ.symm ⟨w, hwL⟩ : E₁) ≠ 0 := fun h0 ↦ by
      have hz : φ.symm ⟨w, hwL⟩ = φ.symm 0 := Subtype.ext (by simp [h0])
      exact hw (congrArg Subtype.val (φ.symm.injective hz))
    have hmk1 : mk ℝ (φ.symm ⟨w, hwL⟩ : E₁) hw1 = (invE y).1 :=
      (mk_eq_iff_mem_submodule hw1 _).mpr hm1
    have hm2 : (φ ⟨(φ.symm ⟨w, hwL⟩ : E₁), (φ.symm ⟨w, hwL⟩).2⟩ : E₂) ∈
        (toE (invE y)).1.submodule :=
      (hmap₁₂ (invE y).1 (invE y).2).choose_spec.2 _ hw1 (φ.symm ⟨w, hwL⟩).2 hmk1
    have hcoe2 : (φ ⟨(φ.symm ⟨w, hwL⟩ : E₁), (φ.symm ⟨w, hwL⟩).2⟩ : E₂) = w :=
      congrArg Subtype.val (φ.apply_symm_apply ⟨w, hwL⟩)
    rw [hcoe2] at hm2
    exact ((mk_eq_iff_mem_submodule hw _).mpr hm2).symm.trans hw_mk
  let e : L₁ ≃ L₂ := ⟨toE, invE, h_left, h_right⟩
  exact ⟨φ, e, fun x u hu huL hmk ↦ (hmap₁₂ x.1 x.2).choose_spec.2 u hu huL hmk⟩

/-- For any star `{a, b, c}` in a star-closed line system `L`, `3 + 3 * |A| ≤ |L|`. -/
theorem card_starDecompA_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq (ℙ ℝ E)] {L : Finset (ℙ ℝ E)} {a b c : ℙ ℝ E}
    (hL : IsStarClosed L) (hS : IsStar {a, b, c}) (hsub : {a, b, c} ⊆ L) :
    3 + 3 * (starDecompA L a b c).card ≤ L.card := by
  classical
  obtain ⟨ua, ub, uc, ha, hb, hc, na, nb, nc, sum, ea, eb, ec, in_ab, u, hu, _⟩ :=
    canonical_decompA_gram hL hS hsub
  have in_ac : ⟪ua, uc⟫_ℝ = -(1 / 2) := by
    have h0 : ⟪ua, ua⟫_ℝ + ⟪ua, ub⟫_ℝ + ⟪ua, uc⟫_ℝ = 0 := by
      rw [← inner_add_right, ← inner_add_right, sum, inner_zero_right]
    rw [real_inner_self_eq_norm_mul_norm, na, mul_one, in_ab] at h0; linarith
  have in_bc : ⟪ub, uc⟫_ℝ = -(1 / 2) := by
    have h0 : ⟪ub, ua⟫_ℝ + ⟪ub, ub⟫_ℝ + ⟪ub, uc⟫_ℝ = 0 := by
      rw [← inner_add_right, ← inner_add_right, sum, inner_zero_right]
    rw [real_inner_self_eq_norm_mul_norm, nb, mul_one] at h0
    linarith [real_inner_comm ua ub, in_ab]
  let vB (x : starDecompA L a b c) : E := u x + uc
  let vC (x : starDecompA L a b c) : E := u x - ub
  have hvB_norm (x) : ‖vB x‖ = 1 := by
    obtain ⟨_, nx, _, _, _, hxc⟩ := hu x
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [norm_add_sq_real, nx, nc, hxc]; norm_num
  have hvC_norm (x) : ‖vC x‖ = 1 := by
    obtain ⟨_, nx, _, _, hxb, _⟩ := hu x
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [norm_sub_sq_real, nx, nb, hxb]; norm_num
  have hvB_nz (x) : vB x ≠ 0 := norm_ne_zero_iff.mp (hvB_norm x ▸ one_ne_zero)
  have hvC_nz (x) : vC x ≠ 0 := norm_ne_zero_iff.mp (hvC_norm x ▸ one_ne_zero)
  let fB (x : starDecompA L a b c) : ℙ ℝ E := mk ℝ (vB x) (hvB_nz x)
  let fC (x : starDecompA L a b c) : ℙ ℝ E := mk ℝ (vC x) (hvC_nz x)
  have hfB_mem (x) : fB x ∈ starDecompB L a b c := by
    obtain ⟨hx0, nx, hmkx, hxa, hxb, hxc⟩ := hu x
    have hne : x.1 ≠ c := (mem_starDecompA.mp x.2).2.2.2.1
    have hcos : lineCosine x.1 c = 1 / 2 := by
      rw [← hmkx, ← ec, lineCosine_eq_abs_inner_of_unit nx nc, hxc]; norm_num
    have hvB_neg_nz : -vB x ≠ 0 := neg_ne_zero.mpr (hvB_nz x)
    have hSxc : IsStar {x.1, c, fB x} := (isStar_iff _).mpr
      ⟨by
        have h13 : x.1 ≠ fB x := fun h ↦ by
          have ho : ⟪u x, vB x⟫_ℝ = 1 / 2 := by
            rw [inner_add_right, real_inner_self_eq_norm_mul_norm, nx, hxc]; norm_num
          have hl := congrArg (lineCosine x.1) h
          rw [lineCosine_self, ← hmkx, lineCosine_eq_abs_inner_of_unit nx (hvB_norm x), ho] at hl
          norm_num at hl
        have h23 : c ≠ fB x := fun h ↦ by
          have ho : ⟪uc, vB x⟫_ℝ = 1 / 2 := by
            rw [inner_add_right, real_inner_self_eq_norm_mul_norm, nc]
            linarith [real_inner_comm uc (u x), hxc]
          have hl := congrArg (lineCosine c) h
          rw [lineCosine_self, ← ec, lineCosine_eq_abs_inner_of_unit nc (hvB_norm x), ho] at hl
          norm_num at hl
        simp [Finset.card_insert_of_notMem, hne, h13, h23],
      u x, uc, -vB x, hx0, hc, hvB_neg_nz, nx, nc, by simpa using hvB_norm x,
      by simp [hmkx, ec, fB, mk_neg_eq (hvB_nz x)], by simp [vB]⟩
    have hfB_L : fB x ∈ L :=
      ((isStarClosed_iff _).mp hL).2 x.1 (mem_starDecompA.mp x.2).1 c (hsub (by simp))
        (fB x) hne hcos hSxc
    have hob : LineOrthogonal (fB x) b := by
      rw [← eb, lineOrthogonal_mk, inner_add_left, hxb]; linarith [real_inner_comm uc ub, in_bc]
    have hnoa : ¬ LineOrthogonal (fB x) a := fun h ↦ by
      rw [← ea, lineOrthogonal_mk, inner_add_left, hxa] at h
      linarith [real_inner_comm uc ua, in_ac]
    have hnoc : ¬ LineOrthogonal (fB x) c := by
      rw [← ec, lineOrthogonal_mk, inner_add_left, hxc, real_inner_self_eq_norm_mul_norm, nc]
      norm_num
    have hcb : ¬ LineOrthogonal c b := fun h ↦ by
      rw [← ec, ← eb, lineOrthogonal_mk] at h; linarith [real_inner_comm uc ub, in_bc]
    exact mem_starDecompB.mpr ⟨hfB_L, fun h ↦ by
        rw [h, ← eb, ← ea, lineOrthogonal_mk] at hob
        linarith [real_inner_comm ub ua, in_ab],
      fun h ↦ not_lineOrthogonal_self b (h ▸ hob),
      fun h ↦ hcb (h ▸ hob), hnoa, hob, hnoc⟩
  have hfC_mem (x) : fC x ∈ starDecompC L a b c := by
    obtain ⟨hx0, nx, hmkx, hxa, hxb, hxc⟩ := hu x
    have hne : x.1 ≠ b := (mem_starDecompA.mp x.2).2.2.1
    have hcos : lineCosine x.1 b = 1 / 2 := by
      rw [← hmkx, ← eb, lineCosine_eq_abs_inner_of_unit nx nb, hxb]; norm_num
    have hvC_neg_nz : -vC x ≠ 0 := neg_ne_zero.mpr (hvC_nz x)
    have hSxb : IsStar {x.1, b, fC x} := (isStar_iff _).mpr
      ⟨by
        have h13 : x.1 ≠ fC x := fun h ↦ by
          have ho : ⟪u x, vC x⟫_ℝ = 1 / 2 := by
            rw [inner_sub_right, real_inner_self_eq_norm_mul_norm, nx, hxb]; norm_num
          have hl := congrArg (lineCosine x.1) h
          rw [lineCosine_self, ← hmkx, lineCosine_eq_abs_inner_of_unit nx (hvC_norm x), ho] at hl
          norm_num at hl
        have h23 : b ≠ fC x := fun h ↦ by
          have ho : ⟪ub, vC x⟫_ℝ = -(1 / 2) := by
            rw [inner_sub_right, real_inner_self_eq_norm_mul_norm, nb]
            linarith [real_inner_comm ub (u x), hxb]
          have hl := congrArg (lineCosine b) h
          rw [lineCosine_self, ← eb, lineCosine_eq_abs_inner_of_unit nb (hvC_norm x), ho] at hl
          norm_num at hl
        simp [Finset.card_insert_of_notMem, hne, h13, h23],
      u x, -ub, -vC x, hx0, neg_ne_zero.mpr hb, hvC_neg_nz, nx, by simpa using nb,
      by simpa using hvC_norm x, by simp [hmkx, eb, fC, mk_neg_eq hb, mk_neg_eq (hvC_nz x)],
      by simp [vC]; abel⟩
    have hfC_L : fC x ∈ L :=
      ((isStarClosed_iff _).mp hL).2 x.1 (mem_starDecompA.mp x.2).1 b (hsub (by simp))
        (fC x) hne hcos hSxb
    have hoc : LineOrthogonal (fC x) c := by
      rw [← ec, lineOrthogonal_mk, inner_sub_left, hxc]; linarith [real_inner_comm ub uc, in_bc]
    have hnoa : ¬ LineOrthogonal (fC x) a := fun h ↦ by
      rw [← ea, lineOrthogonal_mk, inner_sub_left, hxa] at h
      linarith [real_inner_comm ub ua, in_ab]
    have hnob : ¬ LineOrthogonal (fC x) b := by
      rw [← eb, lineOrthogonal_mk, inner_sub_left, hxb, real_inner_self_eq_norm_mul_norm, nb]
      norm_num
    have hcb : ¬ LineOrthogonal c b := fun h ↦ by
      rw [← ec, ← eb, lineOrthogonal_mk] at h; linarith [real_inner_comm uc ub, in_bc]
    exact mem_starDecompC.mpr ⟨hfC_L, fun h ↦ by
        rw [h, ← ea, ← ec, lineOrthogonal_mk, in_ac] at hoc; norm_num at hoc,
      fun h ↦ hcb (by rw [← h]; exact lineOrthogonal_comm.mp hoc),
      fun h ↦ not_lineOrthogonal_self c (h ▸ hoc), hnoa, hnob, hoc⟩
  have hfB_inj : Function.Injective fB := fun x y hxy ↦ by
    have hmem : vB x ∈ (fB y).submodule := hxy ▸ mem_mk_sub (hvB_nz x)
    rcases eq_or_eq_neg_of_unit_mem_submodule (hvB_norm x) (hvB_norm y) hmem
        (mem_mk_sub (hvB_nz y)) with h | h
    · have hu_eq : u x = u y := add_right_cancel h.symm
      exact Subtype.ext ((hu x).2.2.1.symm.trans (by simp [hu_eq, (hu y).2.2.1]))
    · have hin := congrArg (⟪·, uc⟫_ℝ) h
      rw [inner_add_left, inner_neg_left, inner_add_left, real_inner_self_eq_norm_mul_norm, nc,
        (hu x).2.2.2.2.2, (hu y).2.2.2.2.2] at hin
      norm_num at hin
  have hfC_inj : Function.Injective fC := fun x y hxy ↦ by
    have hmem : vC x ∈ (fC y).submodule := hxy ▸ mem_mk_sub (hvC_nz x)
    rcases eq_or_eq_neg_of_unit_mem_submodule (hvC_norm x) (hvC_norm y) hmem
        (mem_mk_sub (hvC_nz y)) with h | h
    · have hu_eq : u x = u y := sub_left_inj.mp h.symm
      exact Subtype.ext ((hu x).2.2.1.symm.trans (by simp [hu_eq, (hu y).2.2.1]))
    · have hin := congrArg (⟪·, ub⟫_ℝ) h
      rw [inner_sub_left, inner_neg_left, inner_sub_left, real_inner_self_eq_norm_mul_norm, nb,
        (hu x).2.2.2.2.1, (hu y).2.2.2.2.1] at hin
      norm_num at hin
  have hcB : (starDecompA L a b c).card ≤ (starDecompB L a b c).card := by
    have himg : (Finset.univ : Finset (starDecompA L a b c)).image fB ⊆
        starDecompB L a b c := by
      intro _ hy; obtain ⟨x, _, rfl⟩ := mem_image.mp hy; exact hfB_mem x
    calc (starDecompA L a b c).card
        = (Finset.univ : Finset (starDecompA L a b c)).card := by simp
      _ = ((Finset.univ : Finset (starDecompA L a b c)).image fB).card :=
          (card_image_of_injective _ hfB_inj).symm
      _ ≤ (starDecompB L a b c).card := card_le_card himg
  have hcC : (starDecompA L a b c).card ≤ (starDecompC L a b c).card := by
    have himg : (Finset.univ : Finset (starDecompA L a b c)).image fC ⊆
        starDecompC L a b c := by
      intro _ hy; obtain ⟨x, _, rfl⟩ := mem_image.mp hy; exact hfC_mem x
    calc (starDecompA L a b c).card
        = (Finset.univ : Finset (starDecompA L a b c)).card := by simp
      _ = ((Finset.univ : Finset (starDecompA L a b c)).image fC).card :=
          (card_image_of_injective _ hfC_inj).symm
      _ ≤ (starDecompC L a b c).card := card_le_card himg
  have hsub_u : {a, b, c} ∪ starDecompA L a b c ∪ starDecompB L a b c ∪ starDecompC L a b c ⊆
      L := by
    conv_rhs => rw [← starDecomp_union_eq hL.isLineSystem hS hsub]
    exact subset_union_left
  obtain ⟨hdSA, hdSB, hdSC, _, hdAB, hdAC, _, hdBC, _⟩ :=
    starDecomp_disjoint (L := L) (a := a) (b := b) (c := c)
  have hd_SAB : Disjoint ({a, b, c} ∪ starDecompA L a b c) (starDecompB L a b c) :=
    disjoint_union_left.mpr ⟨hdSB, hdAB⟩
  have hd_SABC : Disjoint ({a, b, c} ∪ starDecompA L a b c ∪ starDecompB L a b c)
      (starDecompC L a b c) :=
    disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hdSC, hdAC⟩, hdBC⟩
  calc 3 + 3 * (starDecompA L a b c).card
      ≤ ({a, b, c} : Finset (ℙ ℝ E)).card + (starDecompA L a b c).card +
          (starDecompB L a b c).card + (starDecompC L a b c).card := by
        rw [hS.card_eq_three]; omega
    _ = ({a, b, c} ∪ starDecompA L a b c ∪ starDecompB L a b c ∪ starDecompC L a b c).card := by
        rw [card_union_of_disjoint hd_SABC, card_union_of_disjoint hd_SAB,
          card_union_of_disjoint hdSA]
    _ ≤ L.card := card_le_card hsub_u

end Papers.arxiv_2012_03933
