module

public import Papers.arxiv_2003_11950.MaximalSlope

import Mathlib.Data.Finset.Fin

/-!
# Harder–Narasimhan Filtrations and Associated Graded Functors

Formalization of Section 6 (`HN filtrations`, items `(6.1)`–`(6.6)`) of Jonathan Pottharst,
*Harder–Narasimhan theory* (`arXiv:2003.11950v1`).

## Main declarations

- `Papers.arxiv_2003_11950.HNCategoryData.isSCSS_step_one_of_hnFiltration`,
  `Papers.arxiv_2003_11950.HNCategoryData.hnFiltration_unique`,
  `Papers.arxiv_2003_11950.HNCategoryData.hnFiltration_graded_iso`,
  `Papers.arxiv_2003_11950.HNCategoryData.exists_hnFiltration`,
  `Papers.arxiv_2003_11950.HNCategoryData.hnFiltration`: uniqueness and existence of
  Harder–Narasimhan filtrations `(6.1)`–`(6.3)`.
- `Papers.arxiv_2003_11950.HNCategoryData.slopeFiltrationStep`,
  `Papers.arxiv_2003_11950.HNCategoryData.slopeFiltrationPlusStep`,
  `Papers.arxiv_2003_11950.HNCategoryData.slopeGradedObj`,
  `Papers.arxiv_2003_11950.HNCategoryData.slopeGraded`,
  `Papers.arxiv_2003_11950.HNCategoryData.hom_eq_zero_of_semistable_of_slope_gt`,
  `Papers.arxiv_2003_11950.HNCategoryData.hom_eq_zero_of_hnSlopes_gt`,
  `Papers.arxiv_2003_11950.HNCategoryData.slopeFiltration_map_factors`,
  `Papers.arxiv_2003_11950.HNCategoryData.slopeGradedFunctor`: slope-indexed Harder–Narasimhan
  filtrations `X^{(μ)}`, associated graded objects `Gr^{(μ)}(X)`, vanishing of morphisms
  decreasing slope, and the associated graded functors `Gr^{(μ)} : C ⥤ C^{(μ)}` `(6.4)`–`(6.6)`.

## Source correspondence

Corresponds to `HN.tex` (`arXiv:2003.11950v1`), Section 6:

- `(6.1)`–`(6.2)`: `HNCategoryData.isSCSS_step_one_of_hnFiltration`,
  `HNCategoryData.hnFiltration_unique`, `HNCategoryData.hnFiltration_graded_iso`.
- `(6.3)`: `HNCategoryData.exists_hnFiltration`, `HNCategoryData.hnFiltration`.
- `(6.4)`–`(6.6)`: `HNCategoryData.slopeFiltrationStep`, `HNCategoryData.slopeFiltrationPlusStep`,
  `HNCategoryData.slopeGradedObj`, `HNCategoryData.slopeGraded`,
  `HNCategoryData.hom_eq_zero_of_semistable_of_slope_gt`,
  `HNCategoryData.hom_eq_zero_of_hnSlopes_gt`, `HNCategoryData.slopeFiltration_map_factors`,
  `HNCategoryData.slopeGradedFunctor`,
  `HNCategoryData.slopeGradedMap_eq_zero_of_isSemistable_of_ne`.
-/

@[expose] public section

namespace Papers.arxiv_2003_11950

open CategoryTheory CategoryTheory.Limits TauCeti
open scoped ZeroObject

noncomputable section


/-! ### Sections 6.1–6.3: Existence and uniqueness of Harder–Narasimhan filtrations -/

section ExistenceAndUniqueness

variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {E : ExactStructure C} {D : Type*} [Category D] [Abelian D] {F : C ⥤ D}
  [F.Additive] [F.Faithful] {V : Type*} [AddCommGroup V] [LinearOrder V]
  [IsOrderedAddMonoid V] (H : HNCategoryData E D F V)

/-- Every HN filtration of a nonzero object `X` has strictly positive length `0 < filt.length`. -/
theorem HNFiltration.length_pos {X : C} (hX : ¬ IsZero X) (filt : HNFiltration H X) :
    0 < filt.length := by
  refine Nat.pos_of_ne_zero fun h0 ↦ hX ?_
  have hbot_eq_top : (⊥ : Subobject X) = ⊤ := by
    rw [← filt.step_zero, ← filt.step_last]
    exact congrArg (fun m : Fin (filt.length + 1) ↦ (filt.step m).1) (Fin.ext h0.symm)
  exact IsZero.of_iso ((HNCategoryData.isZero_coe_iff_eq_bot (⊥ : Subobject X)).mpr rfl)
    (eqToIso (congrArg (fun Z : Subobject X ↦ (Z : C)) hbot_eq_top) ≪≫
      asIso (⊤ : Subobject X).arrow).symm

/-- If `filt : HNFiltration H X` has length `0`, then `IsZero X`. -/
theorem HNFiltration.isZero_of_length_eq_zero {X : C} (filt : HNFiltration H X)
    (h0 : filt.length = 0) : IsZero X := by
  by_contra hX
  exact (filt.length_pos H hX).ne' h0

/-- The first step `X_1` of an HN filtration of `X` (`0 < filt.length`) is isomorphic to `Gr_0`. -/
def HNFiltration.stepOneIsoGradedZero {X : C} (filt : HNFiltration H X) (hlen : 0 < filt.length) :
    ((filt.step ⟨1, Nat.succ_lt_succ hlen⟩).1 : C) ≅ filt.graded ⟨0, hlen⟩ := by
  let proj := Classical.choose (Classical.choose_spec (filt.graded_conflation ⟨0, hlen⟩))
  have hspec := Classical.choose_spec (Classical.choose_spec (filt.graded_conflation ⟨0, hlen⟩))
  have h0 : IsZero ((filt.step (⟨0, hlen⟩ : Fin filt.length).castSucc).1 : C) :=
    (HNCategoryData.isZero_coe_iff_eq_bot _).mpr filt.step_zero
  have : IsIso proj := HNCategoryData.isIso_g_of_conflation_of_isZero_X₁ hspec.2.2 h0
  exact asIso proj

/-- If `IsZero X`, then every `filt : HNFiltration H X` has length `0`. -/
theorem HNFiltration.length_eq_zero_of_isZero {X : C} (filt : HNFiltration H X)
    (hX : IsZero X) : filt.length = 0 := by
  by_contra hne
  have hpos : 0 < filt.length := Nat.pos_of_ne_zero hne
  have h0 : IsZero ((filt.step ⟨1, Nat.succ_lt_succ hpos⟩).1 : C) := by
    rw [IsZero.iff_id_eq_zero]
    apply (cancel_mono (filt.step ⟨1, Nat.succ_lt_succ hpos⟩).1.arrow).mp
    exact hX.eq_of_tgt _ _
  exact (filt.graded_semistable ⟨0, hpos⟩).1
    (IsZero.of_iso h0 (filt.stepOneIsoGradedZero H hpos).symm)

/-- Length-1 HN filtration `0 = X_0 < X_1 = X` of a semistable object `X : C`. -/
def HNFiltration.ofIsSemistable {X : C} (hss : IsSemistable H X) : HNFiltration H X where
  length := 1
  step := Fin.cons (StrictSubobject.bot E X) (fun _ ↦ StrictSubobject.top E X)
  strictMono := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact absurd hab (lt_irrefl _)
    · change StrictSubobject.bot E X < StrictSubobject.top E X
      refine lt_of_le_of_ne (Subtype.mk_le_mk.mpr bot_le) fun h0 ↦ ?_
      let isoTop : ((⊤ : Subobject X) : C) ≅ X := asIso (⊤ : Subobject X).arrow
      exact hss.1
        (IsZero.of_iso ((HNCategoryData.isZero_coe_iff_eq_bot (⊥ : Subobject X)).mpr rfl)
          (eqToIso (congrArg (fun Z : Subobject X ↦ (Z : C)) (congrArg Subtype.val h0)) ≪≫
            isoTop).symm)
    · exact absurd hab (by decide)
    · exact absurd hab (lt_irrefl _)
  step_zero := rfl
  step_last := rfl
  graded := fun _ ↦ X
  graded_conflation := fun i ↦ by
    fin_cases i
    let incl : (((StrictSubobject.bot E X).1 : Subobject X) : C) ⟶
        (((StrictSubobject.top E X).1 : Subobject X) : C) := 0
    let proj : (((StrictSubobject.top E X).1 : Subobject X) : C) ⟶ X :=
      (⊤ : Subobject X).arrow
    have h0 : IsZero (((StrictSubobject.bot E X).1 : Subobject X) : C) :=
      (HNCategoryData.isZero_coe_iff_eq_bot _).mpr rfl
    let isoTop : ((⊤ : Subobject X) : C) ≅ X := asIso (⊤ : Subobject X).arrow
    let S_orig := ShortComplex.mk (0 : (0 : C) ⟶ X) (𝟙 X) zero_comp
    let S_new := ShortComplex.mk incl proj zero_comp
    have hconf : E.Conflation S_new :=
      E.conflation_of_iso (S := S_orig)
        (ShortComplex.isoMk (S₁ := S_orig) (S₂ := S_new) h0.isoZero.symm
          isoTop.symm (Iso.refl X)
          (comp_zero.trans zero_comp.symm)
          (by dsimp [S_orig, S_new, proj]; rw [Category.id_comp]; exact isoTop.inv_hom_id))
        (E.conflation_zero_id X)
    exact ⟨incl, proj, zero_comp, h0.eq_of_src _ _, hconf⟩
  graded_semistable := fun _ ↦ hss
  slope_anti := fun i j hij ↦ absurd hij (by omega)

include H in
/-- Given an HN filtration `filt` of `X` and `k ≤ filt.length`, the induced quotient HN filtration
`0 = X_k/X_k < X_{k+1}/X_k < ⋯ < X_N/X_k = X/X_k` of `(filt.step ⟨k, _⟩).quotObj` of length
`filt.length - k`. -/
def HNFiltration.suffixQuotFiltration {X : C} (filt : HNFiltration H X) {k : ℕ}
    (hk : k ≤ filt.length) :
    HNFiltration H (filt.step ⟨k, Nat.lt_succ_of_le hk⟩).quotObj where
  length := filt.length - k
  step j :=
    let s := filt.step ⟨k, Nat.lt_succ_of_le hk⟩
    let t := filt.step ⟨k + j.1, by omega⟩
    have hle : s.1 ≤ t.1 :=
      StrictMono.monotone filt.strictMono (Fin.mk_le_mk.mpr (Nat.le_add_right k j.1))
    H.quotStrictSubobj s t hle
  strictMono := by
    intro a b hab
    let s := filt.step ⟨k, Nat.lt_succ_of_le hk⟩
    have ha : s.1 ≤ (filt.step ⟨k + a.1, by omega⟩).1 :=
      StrictMono.monotone filt.strictMono (Fin.mk_le_mk.mpr (Nat.le_add_right k a.1))
    have hb : s.1 ≤ (filt.step ⟨k + b.1, by omega⟩).1 :=
      StrictMono.monotone filt.strictMono (Fin.mk_le_mk.mpr (Nat.le_add_right k b.1))
    have hab_le : (filt.step ⟨k + a.1, by omega⟩).1 ≤ (filt.step ⟨k + b.1, by omega⟩).1 :=
      StrictMono.monotone filt.strictMono (Fin.mk_le_mk.mpr (by omega))
    obtain ⟨pa, _, hca, hpau⟩ := H.quotStrictSubobj_conflation s (filt.step ⟨k + a.1, by omega⟩) ha
    obtain ⟨pb, _, _, hpbu⟩ := H.quotStrictSubobj_conflation s (filt.step ⟨k + b.1, by omega⟩) hb
    let ua := H.quotStrictSubobj s (filt.step ⟨k + a.1, by omega⟩) ha
    let ub := H.quotStrictSubobj s (filt.step ⟨k + b.1, by omega⟩) hb
    have hle_ab : ua.1 ≤ ub.1 := by
      have : Epi pa := (E.isKernelCokernelPair _ hca).epi_g
      have hzero : ua.1.arrow ≫ ub.quotπ = 0 := by
        apply (cancel_epi pa).mp
        rw [← Category.assoc, hpau, Category.assoc,
          ← Subobject.ofLE_arrow hab_le, Category.assoc,
          ← Category.assoc (filt.step ⟨k + b.1, by omega⟩).1.arrow, ← hpbu,
          Category.assoc, ub.arrow_comp_quotπ, comp_zero, comp_zero, comp_zero]
      have hpair := E.isKernelCokernelPair _ ub.conflation
      exact Subobject.le_of_comm (hpair.lift ua.1.arrow hzero) (hpair.lift_f ua.1.arrow hzero)
    refine lt_of_le_of_ne hle_ab fun heq ↦ ?_
    have hpre := congrArg (preimageStrictSubobj s) heq
    rw [H.preimageStrictSubobj_quotStrictSubobj s _ ha,
      H.preimageStrictSubobj_quotStrictSubobj s _ hb] at hpre
    have heq_idx : k + a.1 = k + b.1 := Fin.mk.inj_iff.mp (filt.strictMono.injective hpre)
    exact hab.ne (Fin.ext (by omega))
  step_zero := by
    dsimp only
    let s := filt.step ⟨k, Nat.lt_succ_of_le hk⟩
    have h0 : s.1 ≤ (filt.step ⟨k + 0, by omega⟩).1 := le_rfl
    have hpre := H.preimageStrictSubobj_quotStrictSubobj s (filt.step ⟨k + 0, by omega⟩) h0
    have hpre_s : preimageStrictSubobj s
        (H.quotStrictSubobj s (filt.step ⟨k + 0, by omega⟩) h0) = s :=
      hpre.trans (Subtype.ext (congrArg (fun m : Fin (filt.length + 1) ↦ (filt.step m).1)
        (Fin.ext (Nat.add_zero k))))
    have hrk := H.objRank_preimageStrictSubobj s
      (H.quotStrictSubobj s (filt.step ⟨k + 0, by omega⟩) h0)
    rw [hpre_s] at hrk
    have hrk0 : H.objRank ((H.quotStrictSubobj s (filt.step ⟨k + 0, by omega⟩) h0).1 : C) = 0 := by
      dsimp only [s] at hrk ⊢
      omega
    exact (HNCategoryData.isZero_coe_iff_eq_bot _).mp ((H.objRank_eq_zero_iff _).mp hrk0)
  step_last := by
    dsimp only
    let s := filt.step ⟨k, Nat.lt_succ_of_le hk⟩
    have hlast_eq : (⟨k + (filt.length - k), by omega⟩ : Fin (filt.length + 1)) =
        Fin.last filt.length := by ext; dsimp; omega
    have htop_step : (filt.step ⟨k + (filt.length - k), by omega⟩).1 = ⊤ := by
      rw [hlast_eq, filt.step_last]
    have hle : s.1 ≤ (filt.step ⟨k + (filt.length - k), by omega⟩).1 := by
      rw [htop_step]; exact le_top
    have hpre := H.preimageStrictSubobj_quotStrictSubobj s
      (filt.step ⟨k + (filt.length - k), by omega⟩) hle
    have hrk := H.objRank_preimageStrictSubobj s
      (H.quotStrictSubobj s (filt.step ⟨k + (filt.length - k), by omega⟩) hle)
    rw [hpre] at hrk
    have hadd_s := H.objRank_add_of_conflation s.conflation
    dsimp at hadd_s
    have htop_eq : filt.step ⟨k + (filt.length - k), by omega⟩ = StrictSubobject.top E X :=
      Subtype.ext htop_step
    have hadd_top := H.objRank_add_of_conflation (StrictSubobject.top E X).conflation
    dsimp at hadd_top
    have hq0_top : H.objRank (StrictSubobject.top E X).quotObj = 0 :=
      H.objRank_zero_of_isZero (HNCategoryData.isZero_quotObj_of_eq_top _ rfl)
    rw [hq0_top, add_zero] at hadd_top
    have htop_rk :
        H.objRank ((filt.step ⟨k + (filt.length - k), by omega⟩).1 : C) = H.objRank X := by
      rw [htop_eq]; exact hadd_top.symm
    rw [htop_rk] at hrk
    have hu_rk : H.objRank
        ((H.quotStrictSubobj s (filt.step ⟨k + (filt.length - k), by omega⟩) hle).1 : C) =
        H.objRank s.quotObj := by omega
    have hsat := H.saturation_eq_top_of_objRank_eq hu_rk
    rw [H.saturation_coe_strict] at hsat
    exact congrArg Subtype.val hsat
  graded i := filt.graded ⟨k + i.1, by omega⟩
  graded_conflation i := by
    let s := filt.step ⟨k, Nat.lt_succ_of_le hk⟩
    let idx : Fin filt.length := ⟨k + i.1, by omega⟩
    let ta := filt.step ⟨k + i.1, by omega⟩
    let tb := filt.step ⟨k + (i.1 + 1), by omega⟩
    have hle_a : s.1 ≤ ta.1 :=
      StrictMono.monotone filt.strictMono (Fin.mk_le_mk.mpr (Nat.le_add_right k i.1))
    have hle_b : s.1 ≤ tb.1 :=
      StrictMono.monotone filt.strictMono (Fin.mk_le_mk.mpr (by omega))
    have hle_ab : ta.1 ≤ tb.1 :=
      StrictMono.monotone filt.strictMono (Fin.mk_le_mk.mpr (by omega))
    let u₁ := H.quotStrictSubobj s ta hle_a
    let u₂ := H.quotStrictSubobj s tb hle_b
    obtain ⟨pa, hza, hca, hpau⟩ := H.quotStrictSubobj_conflation s ta hle_a
    obtain ⟨pb, hzb, hcb, hpbu⟩ := H.quotStrictSubobj_conflation s tb hle_b
    have hu_le : u₁.1 ≤ u₂.1 := by
      have : Epi pa := (E.isKernelCokernelPair _ hca).epi_g
      have hzero : u₁.1.arrow ≫ u₂.quotπ = 0 := by
        apply (cancel_epi pa).mp
        rw [← Category.assoc, hpau, Category.assoc,
          ← Subobject.ofLE_arrow hle_ab, Category.assoc,
          ← Category.assoc tb.1.arrow, ← hpbu,
          Category.assoc, u₂.arrow_comp_quotπ, comp_zero, comp_zero, comp_zero]
      have hpair := E.isKernelCokernelPair _ u₂.conflation
      exact Subobject.le_of_comm (hpair.lift u₁.1.arrow hzero) (hpair.lift_f u₁.1.arrow hzero)
    obtain ⟨incl, proj, zero, hincl, hconf_gr⟩ := filt.graded_conflation idx
    have hincl_eq : incl = Subobject.ofLE ta.1 tb.1 hle_ab := by
      apply (cancel_mono tb.1.arrow).mp
      rw [Subobject.ofLE_arrow]; exact hincl
    have hcomm₁ : Subobject.ofLE s.1 ta.1 hle_a ≫ Subobject.ofLE ta.1 tb.1 hle_ab =
        𝟙 (s.1 : C) ≫ Subobject.ofLE s.1 tb.1 hle_b := by
      apply (cancel_mono tb.1.arrow).mp; simp
    have hcomm₂ : pa ≫ Subobject.ofLE u₁.1 u₂.1 hu_le =
        Subobject.ofLE ta.1 tb.1 hle_ab ≫ pb := by
      apply (cancel_mono u₂.1.arrow).mp
      rw [Category.assoc, Subobject.ofLE_arrow, hpau, Category.assoc, hpbu, ← Category.assoc,
        Subobject.ofLE_arrow]
    have hcomp_zero : Subobject.ofLE s.1 tb.1 hle_b ≫ proj = 0 := by
      calc Subobject.ofLE s.1 tb.1 hle_b ≫ proj
          = (𝟙 (s.1 : C) ≫ Subobject.ofLE s.1 tb.1 hle_b) ≫ proj := by rw [Category.id_comp]
        _ = (Subobject.ofLE s.1 ta.1 hle_a ≫ Subobject.ofLE ta.1 tb.1 hle_ab) ≫ proj := by
            rw [← hcomm₁]
        _ = Subobject.ofLE s.1 ta.1 hle_a ≫ (incl ≫ proj) := by rw [Category.assoc, hincl_eq]
        _ = 0 := by rw [zero, comp_zero]
    let p_u : (u₂.1 : C) ⟶ filt.graded idx :=
      (E.isKernelCokernelPair _ hcb).desc proj hcomp_zero
    have hpb_pu : pb ≫ p_u = proj := (E.isKernelCokernelPair _ hcb).g_desc _ _
    have hz_u : Subobject.ofLE u₁.1 u₂.1 hu_le ≫ p_u = 0 := by
      have : Epi pa := (E.isKernelCokernelPair _ hca).epi_g
      apply (cancel_epi pa).mp
      rw [← Category.assoc, hcomm₂, Category.assoc, hpb_pu, ← hincl_eq, zero, comp_zero]
    have hr₂ : E.Conflation (ShortComplex.mk (Subobject.ofLE ta.1 tb.1 hle_ab) proj
        (by rw [← hincl_eq]; exact zero)) :=
      E.conflation_of_iso (S := ShortComplex.mk incl proj zero)
        (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by dsimp; rw [Category.id_comp, Category.comp_id, hincl_eq])
          (by dsimp; rw [Category.id_comp, Category.comp_id])) hconf_gr
    obtain ⟨Q, c, α, β, hc, hβ, hQ₁, hQ₂, hfc, hcb'⟩ := E.exists_conflation_comp hca hr₂
    have hQ₁' : E.Conflation (ShortComplex.mk (Subobject.ofLE s.1 tb.1 hle_b) c
        (by rw [← Category.id_comp (Subobject.ofLE s.1 tb.1 hle_b), ← hcomm₁]; exact hc)) :=
      E.conflation_of_iso (S := ShortComplex.mk _ c hc)
        (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by dsimp; rw [Category.id_comp, Category.comp_id, hcomm₁, Category.id_comp])
          (by simp)) hQ₁
    let e : Q ≅ (u₂.1 : C) := IsColimit.coconePointUniqueUpToIso
      (E.isKernelCokernelPair _ hQ₁').gIsCokernel (E.isKernelCokernelPair _ hcb).gIsCokernel
    have he : c ≫ e.hom = pb := IsColimit.comp_coconePointUniqueUpToIso_hom
      (E.isKernelCokernelPair _ hQ₁').gIsCokernel (E.isKernelCokernelPair _ hcb).gIsCokernel
      WalkingParallelPair.one
    have : Epi pa := (E.isKernelCokernelPair _ hca).epi_g
    have : Epi c := (E.isKernelCokernelPair _ hQ₁').epi_g
    have hαe : α ≫ e.hom = Subobject.ofLE u₁.1 u₂.1 hu_le := (cancel_epi pa).mp
      (by rw [← Category.assoc, ← hfc, Category.assoc, he, hcomm₂])
    have hβe : e.hom ≫ p_u = β := (cancel_epi c).mp
      (by rw [← Category.assoc, he, hpb_pu, hcb'])
    have hC₃ : E.Conflation (ShortComplex.mk (Subobject.ofLE u₁.1 u₂.1 hu_le) p_u hz_u) :=
      E.conflation_of_iso (S := ShortComplex.mk α β hβ)
        (ShortComplex.isoMk (Iso.refl _) e (Iso.refl _)
          (by dsimp; rw [Category.id_comp, hαe]) (by dsimp; rw [Category.comp_id, hβe])) hQ₂
    exact ⟨Subobject.ofLE u₁.1 u₂.1 hu_le, p_u, hz_u, Subobject.ofLE_arrow hu_le, hC₃⟩
  graded_semistable i := filt.graded_semistable ⟨k + i.1, by omega⟩
  slope_anti i j hij := filt.slope_anti ⟨k + i.1, by omega⟩ ⟨k + j.1, by omega⟩
    (Fin.mk_lt_mk.mpr (by omega))

omit [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C] in
theorem eqToIso_subobject_arrow {X : C} {U W : Subobject X} (h : U = W) :
    (eqToIso (congrArg (fun Z : Subobject X ↦ (Z : C)) h)).hom ≫ W.arrow = U.arrow := by
  subst h; simp

/-- Restriction of the `j`-th filtration step of `filt` to `X_k`. -/
def prefixFiltrationStep {X : C} (filt : HNFiltration H X) {k : ℕ}
    (hk : k ≤ filt.length) (j : Fin (k + 1)) :
    StrictSubobject E ((filt.step ⟨k, Nat.lt_succ_of_le hk⟩).1 : C) :=
  have hle : (filt.step ⟨j.1, by omega⟩).1 ≤ (filt.step ⟨k, Nat.lt_succ_of_le hk⟩).1 :=
    StrictMono.monotone filt.strictMono (Fin.mk_le_mk.mpr (by omega : j.1 ≤ k))
  ⟨restrictSubobject hle,
    isStrictSubobject_restrictSubobject H hle (filt.step ⟨j.1, by omega⟩).2⟩

/-- Restrict an HN filtration `filt` of `X` to the subobject `filt.step ⟨k, hk⟩`, obtaining an HN
filtration of length `k` with the first `k` graded pieces. -/
def HNFiltration.prefixFiltration {X : C} (filt : HNFiltration H X) {k : ℕ}
    (hk : k ≤ filt.length) :
    HNFiltration H ((filt.step ⟨k, Nat.lt_succ_of_le hk⟩).1 : C) where
  length := k
  step := prefixFiltrationStep H filt hk
  strictMono := by
    intro a b hab
    change restrictSubobject _ < restrictSubobject _
    refine lt_of_le_of_ne ?_ (fun heq ↦ ?_)
    · refine Subobject.mk_le_mk_of_comm (Subobject.ofLE _ _
        (StrictMono.monotone filt.strictMono (Fin.mk_le_mk.mpr hab.le))) ?_
      rw [Subobject.ofLE_comp_ofLE]
    · change restrictSubobject _ = restrictSubobject _ at heq
      have ha : (filt.step ⟨a.1, by omega⟩).1 ≤ (filt.step ⟨k, Nat.lt_succ_of_le hk⟩).1 :=
        StrictMono.monotone filt.strictMono (Fin.mk_le_mk.mpr (by omega : a.1 ≤ k))
      have hb : (filt.step ⟨b.1, by omega⟩).1 ≤ (filt.step ⟨k, Nat.lt_succ_of_le hk⟩).1 :=
        StrictMono.monotone filt.strictMono (Fin.mk_le_mk.mpr (by omega : b.1 ≤ k))
      let ea := restrictSubobjectIso ha
      let eb := restrictSubobjectIso hb
      let e_ab : ((restrictSubobject ha :
          Subobject ((filt.step ⟨k, Nat.lt_succ_of_le hk⟩).1 : C)) : C) ≅
          ((restrictSubobject hb :
            Subobject ((filt.step ⟨k, Nat.lt_succ_of_le hk⟩).1 : C)) : C) :=
        eqToIso (congrArg
          (fun Z : Subobject ((filt.step ⟨k, Nat.lt_succ_of_le hk⟩).1 : C) ↦ (Z : C)) heq)
      have heq_sub : (filt.step ⟨a.1, by omega⟩).1 = (filt.step ⟨b.1, by omega⟩).1 := by
        apply Subobject.eq_of_comm (ea.symm ≪≫ e_ab ≪≫ eb)
        simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
        rw [restrictSubobjectIso_hom_comp_arrow hb, ← Category.assoc e_ab.hom,
          eqToIso_subobject_arrow heq, ← restrictSubobjectIso_hom_comp_arrow ha,
          ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      exact hab.ne (Fin.ext (Fin.mk.inj_iff.mp (filt.strictMono.injective (Subtype.ext heq_sub))))
  step_zero := by
    apply (HNCategoryData.isZero_coe_iff_eq_bot _).mp
    exact IsZero.of_iso ((HNCategoryData.isZero_coe_iff_eq_bot _).mpr filt.step_zero)
      (restrictSubobjectIso _)
  step_last := by
    apply Subobject.eq_of_comm (restrictSubobjectIso _ ≪≫ (asIso (⊤ : Subobject _).arrow).symm)
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    have htop_arr :
        (asIso (⊤ : Subobject ((filt.step ⟨k, Nat.lt_succ_of_le hk⟩).1 : C)).arrow).inv ≫
          (⊤ : Subobject ((filt.step ⟨k, Nat.lt_succ_of_le hk⟩).1 : C)).arrow =
        Subobject.ofLE (filt.step ⟨k, Nat.lt_succ_of_le hk⟩).1
          (filt.step ⟨k, Nat.lt_succ_of_le hk⟩).1 le_rfl := by
      rw [Subobject.ofLE_refl]
      exact (asIso (⊤ : Subobject _).arrow).inv_hom_id
    rw [htop_arr]
    apply (cancel_epi (restrictSubobjectIso _).inv).mp
    rw [Iso.inv_hom_id_assoc]
    exact (Subobject.underlyingIso_arrow _).symm
  graded i := filt.graded ⟨i.1, by omega⟩
  graded_conflation i := by
    obtain ⟨incl, proj, zero, hincl, hconf⟩ := filt.graded_conflation ⟨i.1, by omega⟩
    have hi0 : (⟨i.1, by omega⟩ : Fin filt.length).castSucc.1 ≤ k := by dsimp; omega
    have ha : (filt.step (⟨i.1, by omega⟩ : Fin filt.length).castSucc).1 ≤
        (filt.step ⟨k, Nat.lt_succ_of_le hk⟩).1 :=
      StrictMono.monotone filt.strictMono (Fin.mk_le_mk.mpr hi0)
    have hi1 : (⟨i.1, by omega⟩ : Fin filt.length).succ.1 ≤ k := by dsimp; omega
    have hb : (filt.step (⟨i.1, by omega⟩ : Fin filt.length).succ).1 ≤
        (filt.step ⟨k, Nat.lt_succ_of_le hk⟩).1 :=
      StrictMono.monotone filt.strictMono (Fin.mk_le_mk.mpr hi1)
    let ea := restrictSubobjectIso ha
    let eb := restrictSubobjectIso hb
    let incl' : ((restrictSubobject ha :
        Subobject ((filt.step ⟨k, Nat.lt_succ_of_le hk⟩).1 : C)) : C) ⟶
        ((restrictSubobject hb :
          Subobject ((filt.step ⟨k, Nat.lt_succ_of_le hk⟩).1 : C)) : C) :=
      ea.hom ≫ incl ≫ eb.inv
    let proj' : ((restrictSubobject hb :
        Subobject ((filt.step ⟨k, Nat.lt_succ_of_le hk⟩).1 : C)) : C) ⟶
        filt.graded ⟨i.1, by omega⟩ :=
      eb.hom ≫ proj
    have hz' : incl' ≫ proj' = 0 := by simp [incl', proj', zero]
    have hincl' : incl' ≫ (prefixFiltrationStep H filt hk i.succ).1.arrow =
        (prefixFiltrationStep H filt hk i.castSucc).1.arrow := by
      change incl' ≫ (restrictSubobject hb).arrow = (restrictSubobject ha).arrow
      dsimp only [incl']
      rw [Category.assoc, Category.assoc]
      apply (cancel_mono (filt.step ⟨k, Nat.lt_succ_of_le hk⟩).1.arrow).mp
      rw [Category.assoc, Category.assoc, Category.assoc eb.inv,
        ← restrictSubobjectIso_hom_comp_arrow hb, ← Category.assoc eb.inv, Iso.inv_hom_id,
        Category.id_comp, hincl, restrictSubobjectIso_hom_comp_arrow ha]
    let S_orig := ShortComplex.mk incl proj zero
    let S_new := ShortComplex.mk incl' proj' hz'
    exact ⟨incl', proj', hz', hincl',
      E.conflation_of_iso (S := S_orig)
        (ShortComplex.isoMk (S₁ := S_orig) (S₂ := S_new) ea.symm eb.symm (Iso.refl _)
          (by dsimp [S_orig, S_new, incl']; rw [Iso.inv_hom_id_assoc])
          (by dsimp [S_orig, S_new, proj']; rw [Category.comp_id, Iso.inv_hom_id_assoc])) hconf⟩
  graded_semistable i := filt.graded_semistable ⟨i.1, by omega⟩
  slope_anti i j hij := filt.slope_anti ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ (Fin.mk_lt_mk.mpr hij)

namespace HNCategoryData

/-- Proposition `(6.2)(a)`: for any nonzero object `X` and any HN filtration `filt` of `X`, the
first step `X_1` is the SCSS for `X`. -/
theorem isSCSS_step_one_of_hnFiltration (H : HNCategoryData E D F V) {X : C} (hX : ¬ IsZero X)
    (filt : HNFiltration H X) :
    IsSCSS H X (filt.step ⟨1, Nat.succ_lt_succ (filt.length_pos H hX)⟩).1 := by
  have hmain : ∀ (N : ℕ) {X : C} (hX : ¬ IsZero X) (filt : HNFiltration H X)
      (hN : filt.length = N + 1), IsSCSS H X (filt.step ⟨1, by omega⟩).1 := by
    intro N
    induction N with
    | zero =>
      intro X hX filt hN
      have hlast : (⟨1, by omega⟩ : Fin (filt.length + 1)) = Fin.last filt.length := by
        ext; exact hN.symm
      have htop : (filt.step ⟨1, by omega⟩).1 = ⊤ := by rw [hlast, filt.step_last]
      rw [htop, ← isSemistable_iff_isSCSS_top H hX]
      have hX_iso : X ≅ filt.graded ⟨0, by omega⟩ :=
        (asIso (⊤ : Subobject X).arrow).symm ≪≫
          eqToIso (congrArg (fun Z : Subobject X ↦ (Z : C)) htop.symm) ≪≫
          filt.stepOneIsoGradedZero H (by omega)
      exact H.isSemistable_of_iso hX_iso.symm (filt.graded_semistable ⟨0, by omega⟩)
    | succ m ih =>
      intro X hX filt hN
      let s₁ : StrictSubobject E X := filt.step ⟨1, by omega⟩
      have hs₁_bot : s₁.1 ≠ ⊥ := by
        have hlt : filt.step ⟨0, by omega⟩ < filt.step ⟨1, by omega⟩ :=
          filt.strictMono (Fin.mk_lt_mk.mpr Nat.one_pos)
        change (filt.step ⟨1, by omega⟩).1 ≠ ⊥
        rw [← filt.step_zero]
        exact fun heq ↦ hlt.ne (Subtype.ext heq.symm)
      have hiso₁ : (s₁.1 : C) ≅ filt.graded ⟨0, by omega⟩ :=
        filt.stepOneIsoGradedZero H (by omega)
      rw [isSCSS_iff_satisfiesStrictSlopeDrop_and_isSemistable]
      refine ⟨?_, H.isSemistable_of_iso hiso₁.symm (filt.graded_semistable ⟨0, by omega⟩)⟩
      rw [satisfiesStrictSlopeDrop_iff_forall_strict]
      refine ⟨hs₁_bot, fun s'' hlt ↦ ?_⟩
      let filtQ := filt.suffixQuotFiltration H (by omega : 1 ≤ filt.length)
      have hfiltQ_len : filtQ.length = m + 1 := by
        change filt.length - 1 = m + 1; omega
      have hs₁_top : s₁.1 ≠ ⊤ := by
        have hlt_top : filt.step ⟨1, by omega⟩ < filt.step (Fin.last filt.length) :=
          filt.strictMono (Fin.mk_lt_mk.mpr (by omega))
        change (filt.step ⟨1, by omega⟩).1 ≠ ⊤
        rw [← filt.step_last]
        exact fun heq ↦ hlt_top.ne (Subtype.ext heq)
      have hQ_ne : ¬ IsZero s₁.quotObj := H.not_isZero_quotObj_of_ne_top s₁ hs₁_top
      have hQ_scss : IsSCSS H s₁.quotObj (filtQ.step ⟨1, by omega⟩).1 :=
        ih hQ_ne filtQ hfiltQ_len
      have hQ_iso : ((filtQ.step ⟨1, by omega⟩).1 : C) ≅ filt.graded ⟨1, by omega⟩ :=
        filtQ.stepOneIsoGradedZero H (by omega)
      let u'' : StrictSubobject E s₁.quotObj := H.quotStrictSubobj s₁ s'' hlt.le
      have hu''_bot : u''.1 ≠ ⊥ := H.quotStrictSubobj_ne_bot_of_lt s₁ s'' hlt
      obtain ⟨p, hz, hconf, _⟩ := H.quotStrictSubobj_conflation s₁ s'' hlt.le
      have hu''_le_gr₁ : H.slope (u''.1 : C) ≤ H.slope (filt.graded ⟨1, by omega⟩) := by
        rw [← H.slope_of_iso hQ_iso]
        exact hQ_scss.1.2 u''.1 hu''_bot
      have hgr₁_lt_s₁ : H.slope (filt.graded ⟨1, by omega⟩) < H.slope (s₁.1 : C) := by
        rw [H.slope_of_iso hiso₁]
        exact filt.slope_anti ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.mk_lt_mk.mpr Nat.one_pos)
      have hu''_lt_s₁ : H.slope (u''.1 : C) < H.slope (s₁.1 : C) :=
        lt_of_le_of_lt hu''_le_gr₁ hgr₁_lt_s₁
      rcases H.slope_conflation_trichotomy hconf
        (HNCategoryData.not_isZero_coe_of_ne_bot hs₁_bot)
        (HNCategoryData.not_isZero_coe_of_ne_bot hu''_bot) with
        ⟨h12, h23⟩ | ⟨_, h21⟩ | ⟨h12, h23⟩
      · exact absurd (lt_trans h12 h23) hu''_lt_s₁.not_gt
      · exact h21
      · exact absurd (h12.trans h23) hu''_lt_s₁.ne'
  obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero (filt.length_pos H hX).ne'
  exact hmain N hX filt hN

/-- Proposition `(6.2)(b)`: any two HN filtrations of `X : C` have the same length and the exact
same filtration steps. -/
theorem hnFiltration_unique (H : HNCategoryData E D F V) {X : C}
    (filt₁ filt₂ : HNFiltration H X) :
    ∃ hlen : filt₁.length = filt₂.length,
      ∀ k : Fin (filt₁.length + 1), filt₁.step k = filt₂.step ⟨k.1, hlen ▸ k.2⟩ := by
  have hmain : ∀ (N : ℕ) {X : C} (filt₁ filt₂ : HNFiltration H X),
      filt₁.length = N →
      ∃ hlen : filt₁.length = filt₂.length,
        ∀ k : Fin (filt₁.length + 1), filt₁.step k = filt₂.step ⟨k.1, hlen ▸ k.2⟩ := by
    intro N
    induction N with
    | zero =>
      intro X filt₁ filt₂ hN
      have hX : IsZero X := filt₁.isZero_of_length_eq_zero H hN
      have hlen₂ : filt₂.length = 0 := filt₂.length_eq_zero_of_isZero H hX
      have hlen : filt₁.length = filt₂.length := hN.trans hlen₂.symm
      refine ⟨hlen, fun k ↦ ?_⟩
      have hk0 : k = 0 := by ext; omega
      subst hk0
      exact Subtype.ext (filt₁.step_zero.trans filt₂.step_zero.symm)
    | succ m ih =>
      intro X filt₁ filt₂ hN
      have hX : ¬ IsZero X := fun hz ↦ by
        have hlen₁ := filt₁.length_eq_zero_of_isZero H hz
        omega
      obtain ⟨m₂, hN₂⟩ := Nat.exists_eq_succ_of_ne_zero (filt₂.length_pos H hX).ne'
      have hs₁_eq : filt₁.step ⟨1, by omega⟩ = filt₂.step ⟨1, by omega⟩ :=
        Subtype.ext ((H.isSCSS_step_one_of_hnFiltration hX filt₁).unique
          (H.isSCSS_step_one_of_hnFiltration hX filt₂))
      let s₁ := filt₁.step ⟨1, by omega⟩
      let filtQ₁ := filt₁.suffixQuotFiltration H (by omega : 1 ≤ filt₁.length)
      let filtQ₂_raw := filt₂.suffixQuotFiltration H (by omega : 1 ≤ filt₂.length)
      have hlenQ₁ : filtQ₁.length = m := by
        change filt₁.length - 1 = m; omega
      have hlenQ₂_raw : filtQ₂_raw.length = m₂ := by
        change filt₂.length - 1 = m₂; omega
      have hQ₁_steps : ∀ j : Fin (m + 1),
          preimageStrictSubobj s₁ (filtQ₁.step ⟨j.1, by omega⟩) =
            filt₁.step ⟨j.1 + 1, by omega⟩ := fun j ↦ by
        have hstep_eq : filtQ₁.step ⟨j.1, by omega⟩ =
            H.quotStrictSubobj s₁ (filt₁.step ⟨1 + j.1, by omega⟩)
              (StrictMono.monotone filt₁.strictMono (Fin.mk_le_mk.mpr (Nat.le_add_right 1 j.1))) :=
          rfl
        rw [hstep_eq, H.preimageStrictSubobj_quotStrictSubobj]
        congr 1; ext; dsimp; omega
      have hQ₂_steps : ∀ j : Fin (m₂ + 1),
          preimageStrictSubobj (filt₂.step ⟨1, by omega⟩) (filtQ₂_raw.step ⟨j.1, by omega⟩) =
            filt₂.step ⟨j.1 + 1, by omega⟩ := fun j ↦ by
        have hstep_eq : filtQ₂_raw.step ⟨j.1, by omega⟩ =
            H.quotStrictSubobj (filt₂.step ⟨1, by omega⟩) (filt₂.step ⟨1 + j.1, by omega⟩)
              (StrictMono.monotone filt₂.strictMono (Fin.mk_le_mk.mpr (Nat.le_add_right 1 j.1))) :=
          rfl
        rw [hstep_eq, H.preimageStrictSubobj_quotStrictSubobj]
        congr 1; ext; dsimp; omega
      have htrans : ∀ (s₂ : StrictSubobject E X) (hs : s₁ = s₂)
          (fQ₂ : HNFiltration H s₂.quotObj) (hfQ₂ : fQ₂.length = m₂),
          (∀ j : Fin (m₂ + 1),
            preimageStrictSubobj s₂ (fQ₂.step ⟨j.1, hfQ₂.symm ▸ j.2⟩) =
              filt₂.step ⟨j.1 + 1, by omega⟩) →
          m = m₂ ∧ ∀ (j : Fin (m + 1)) (hlt2 : j.1 + 1 < filt₂.length + 1),
            filt₁.step ⟨j.1 + 1, by omega⟩ = filt₂.step ⟨j.1 + 1, hlt2⟩ := by
        intro s₂ hs fQ₂ hfQ₂ hpre₂
        subst hs
        obtain ⟨hlenQ, hstepsQ⟩ := ih filtQ₁ fQ₂ hlenQ₁
        have hmm₂ : m = m₂ := hlenQ₁.symm.trans (hlenQ.trans hfQ₂)
        refine ⟨hmm₂, fun j hlt2 ↦ ?_⟩
        have hj₁ : j.1 < filtQ₁.length + 1 := by omega
        have hj₂ : j.1 < fQ₂.length + 1 := by omega
        have h3 : filtQ₁.step ⟨j.1, hj₁⟩ = fQ₂.step ⟨j.1, hj₂⟩ :=
          hstepsQ ⟨j.1, hj₁⟩
        rw [← hQ₁_steps j, ← hpre₂ ⟨j.1, hmm₂ ▸ j.2⟩, h3]
      obtain ⟨hmm₂, hsucc_steps⟩ := htrans (filt₂.step ⟨1, by omega⟩) hs₁_eq filtQ₂_raw
        hlenQ₂_raw hQ₂_steps
      have hlen : filt₁.length = filt₂.length := by omega
      refine ⟨hlen, fun k ↦ ?_⟩
      cases k using Fin.cases with
      | zero => exact Subtype.ext (filt₁.step_zero.trans filt₂.step_zero.symm)
      | succ j => exact hsucc_steps ⟨j.1, by omega⟩ (by omega)
  exact hmain filt₁.length filt₁ filt₂ rfl

/-- Uniqueness of graded pieces up to canonical isomorphism in an HN filtration `(6.2)(b)`. -/
def hnFiltration_graded_iso (H : HNCategoryData E D F V) {X : C}
    (filt₁ filt₂ : HNFiltration H X) (hlen : filt₁.length = filt₂.length)
    (i : Fin filt₁.length) :
    filt₁.graded i ≅ filt₂.graded ⟨i.1, hlen ▸ i.2⟩ := by
  have hsteps := (H.hnFiltration_unique filt₁ filt₂).choose_spec
  let i₂ : Fin filt₂.length := ⟨i.1, hlen ▸ i.2⟩
  let incl₁ := Classical.choose (filt₁.graded_conflation i)
  let proj₁ := Classical.choose (Classical.choose_spec (filt₁.graded_conflation i))
  have hspec₁ := Classical.choose_spec (Classical.choose_spec (filt₁.graded_conflation i))
  let zero₁ : incl₁ ≫ proj₁ = 0 := hspec₁.1
  have hincl₁ : incl₁ ≫ (filt₁.step i.succ).1.arrow = (filt₁.step i.castSucc).1.arrow := hspec₁.2.1
  have hconf₁ : E.Conflation (ShortComplex.mk incl₁ proj₁ zero₁) := hspec₁.2.2
  let incl₂ := Classical.choose (filt₂.graded_conflation i₂)
  let proj₂ := Classical.choose (Classical.choose_spec (filt₂.graded_conflation i₂))
  have hspec₂ := Classical.choose_spec (Classical.choose_spec (filt₂.graded_conflation i₂))
  let zero₂ : incl₂ ≫ proj₂ = 0 := hspec₂.1
  have hincl₂ : incl₂ ≫ (filt₂.step i₂.succ).1.arrow = (filt₂.step i₂.castSucc).1.arrow :=
    hspec₂.2.1
  have hconf₂ : E.Conflation (ShortComplex.mk incl₂ proj₂ zero₂) := hspec₂.2.2
  have hstep_a : filt₁.step i.castSucc = filt₂.step i₂.castSucc := hsteps i.castSucc
  have hstep_b : filt₁.step i.succ = filt₂.step i₂.succ := hsteps i.succ
  let ea : ((filt₁.step i.castSucc).1 : C) ≅ ((filt₂.step i₂.castSucc).1 : C) :=
    eqToIso (congrArg (fun s : StrictSubobject E X ↦ (s.1 : C)) hstep_a)
  let eb : ((filt₁.step i.succ).1 : C) ≅ ((filt₂.step i₂.succ).1 : C) :=
    eqToIso (congrArg (fun s : StrictSubobject E X ↦ (s.1 : C)) hstep_b)
  have hcomm_ab : ea.hom ≫ incl₂ = incl₁ ≫ eb.hom := by
    apply (cancel_mono (filt₂.step i₂.succ).1.arrow).mp
    rw [Category.assoc, hincl₂, Category.assoc,
      eqToIso_subobject_arrow (congrArg Subtype.val hstep_b),
      eqToIso_subobject_arrow (congrArg Subtype.val hstep_a), hincl₁]
  have hcomp_zero : incl₂ ≫ (eb.inv ≫ proj₁) = 0 := by
    have : incl₂ = ea.inv ≫ incl₁ ≫ eb.hom := by rw [← hcomm_ab, Iso.inv_hom_id_assoc]
    rw [this, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, zero₁, comp_zero]
  let S₁' := ShortComplex.mk incl₂ (eb.inv ≫ proj₁) hcomp_zero
  have hconf₁' : E.Conflation S₁' :=
    E.conflation_of_iso (S := ShortComplex.mk incl₁ proj₁ zero₁)
      (ShortComplex.isoMk ea eb (Iso.refl _) hcomm_ab
        (by dsimp [S₁']; rw [Category.comp_id, Iso.hom_inv_id_assoc])) hconf₁
  exact IsColimit.coconePointUniqueUpToIso
    (E.isKernelCokernelPair _ hconf₁').gIsCokernel
    (E.isKernelCokernelPair _ hconf₂).gIsCokernel

/-- Proposition `(6.3)`: every nonzero object `X : C` admits a Harder–Narasimhan filtration. -/
theorem exists_hnFiltration (H : HNCategoryData E D F V) {X : C} (hX : ¬ IsZero X) :
    Nonempty (HNFiltration H X) := by
  have hmain : ∀ (d : ℕ) (X : C), H.objRank X = d → ¬ IsZero X →
      Nonempty (HNFiltration H X) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro X hrk hX
      by_cases hss : IsSemistable H X
      · exact ⟨HNFiltration.ofIsSemistable H hss⟩
      · let s : StrictSubobject E X := H.scss hX
        have hs_scss : IsSCSS H X s.1 := H.isSCSS_scss hX
        have hs_top : s.1 ≠ ⊤ := fun htop ↦
          hss ((isSemistable_iff_isSCSS_top H hX).mpr (htop ▸ hs_scss))
        have hQ_ne : ¬ IsZero s.quotObj := H.not_isZero_quotObj_of_ne_top s hs_top
        have hQ_rk : H.objRank s.quotObj < d := by
          have hadd := H.objRank_add_of_conflation s.conflation
          dsimp at hadd
          have hs_pos : 0 < H.objRank (s.1 : C) := H.objRank_pos hs_scss.1.not_isZero_coe
          omega
        obtain ⟨filtQ⟩ := ih (H.objRank s.quotObj) hQ_rk s.quotObj rfl hQ_ne
        let N := filtQ.length
        have hN_pos : 0 < N := filtQ.length_pos H hQ_ne
        refine ⟨{
          length := N + 1
          step := Fin.cons (StrictSubobject.bot E X) (fun k ↦ preimageStrictSubobj s (filtQ.step k))
          strictMono := by
            intro a b hab
            cases a using Fin.cases with
            | zero =>
              cases b using Fin.cases with
              | zero => exact absurd hab (lt_irrefl _)
              | succ k =>
                change StrictSubobject.bot E X < preimageStrictSubobj s (filtQ.step k)
                exact lt_of_lt_of_le
                  (Subtype.mk_lt_mk.mpr (lt_of_le_of_ne bot_le hs_scss.ne_bot.symm))
                  (le_preimageStrictSubobj s (filtQ.step k))
            | succ a' =>
              cases b using Fin.cases with
              | zero => exact absurd hab (Nat.not_lt_zero _)
              | succ b' =>
                exact H.preimageStrictSubobj_strictMono s
                  (filtQ.strictMono (Fin.succ_lt_succ_iff.mp hab))
          step_zero := rfl
          step_last := by
            change (preimageStrictSubobj s (filtQ.step (Fin.last N))).1 = ⊤
            have hlast : filtQ.step (Fin.last N) = StrictSubobject.top E s.quotObj :=
              Subtype.ext filtQ.step_last
            rw [hlast, H.preimageStrictSubobj_top s]; rfl
          graded := Fin.cons (s.1 : C) (fun j ↦ filtQ.graded j)
          graded_conflation := fun i ↦ by
            cases i using Fin.cases with
            | zero =>
              have hstep1 : preimageStrictSubobj s (filtQ.step 0) = s := by
                have h0 : filtQ.step 0 = StrictSubobject.bot E s.quotObj :=
                  Subtype.ext filtQ.step_zero
                rw [h0, H.preimageStrictSubobj_bot s]
              let incl : (((StrictSubobject.bot E X).1 : Subobject X) : C) ⟶
                  ((preimageStrictSubobj s (filtQ.step 0)).1 : C) := 0
              let e : ((preimageStrictSubobj s (filtQ.step 0)).1 : C) ≅ (s.1 : C) :=
                eqToIso (congrArg (fun t : StrictSubobject E X ↦ (t.1 : C)) hstep1)
              have h0 : IsZero (((StrictSubobject.bot E X).1 : Subobject X) : C) :=
                (HNCategoryData.isZero_coe_iff_eq_bot _).mpr rfl
              have hsplit : ShortComplex.Splitting (ShortComplex.mk incl e.hom zero_comp) :=
                ShortComplex.Splitting.ofIsZeroOfIsIso
                  (S := ShortComplex.mk incl e.hom zero_comp) h0
                  ⟨⟨e.inv, e.hom_inv_id, e.inv_hom_id⟩⟩
              exact ⟨incl, e.hom, zero_comp, h0.eq_of_src _ _, E.conflation_of_splitting hsplit⟩
            | succ j =>
              obtain ⟨inclQ, projQ, zeroQ, hinclQ, hconfQ⟩ := filtQ.graded_conflation j
              have hleQ : (filtQ.step j.castSucc).1 ≤ (filtQ.step j.succ).1 :=
                StrictMono.monotone filtQ.strictMono (Fin.castSucc_le_succ j)
              have hinclQ_eq : inclQ = Subobject.ofLE _ _ hleQ := by
                apply (cancel_mono (filtQ.step j.succ).1.arrow).mp
                rw [Subobject.ofLE_arrow]; exact hinclQ
              have hconfQ' : E.Conflation (ShortComplex.mk (Subobject.ofLE _ _ hleQ) projQ
                  (by rw [← hinclQ_eq]; exact zeroQ)) := by
                convert hconfQ using 2; exact hinclQ_eq.symm
              obtain ⟨p, hz, hconf_pre⟩ := quotConflation_preimageStrictSubobj s hleQ hconfQ'
              exact ⟨Subobject.ofLE _ _ (preimageStrictSubobj_monotone s hleQ), p, hz,
                Subobject.ofLE_arrow _, hconf_pre⟩
          graded_semistable := fun i ↦ by
            cases i using Fin.cases with
            | zero => exact hs_scss.isSemistable
            | succ j => exact filtQ.graded_semistable j
          slope_anti := fun i j hij ↦ by
            cases i using Fin.cases with
            | zero =>
              cases j using Fin.cases with
              | zero => exact absurd hij (lt_irrefl _)
              | succ j' =>
                have hgr₀_lt : H.slope (filtQ.graded ⟨0, hN_pos⟩) < H.slope (s.1 : C) := by
                  let t₁ := preimageStrictSubobj s (filtQ.step ⟨1, Nat.succ_lt_succ hN_pos⟩)
                  have hlt_u : filtQ.step 0 < filtQ.step ⟨1, Nat.succ_lt_succ hN_pos⟩ :=
                    filtQ.strictMono (Fin.mk_lt_mk.mpr Nat.one_pos)
                  have hlt_t : s.1 < t₁.1 := by
                    have hpre0 : preimageStrictSubobj s (filtQ.step 0) = s := by
                      rw [(Subtype.ext filtQ.step_zero :
                        filtQ.step 0 = StrictSubobject.bot E s.quotObj),
                        H.preimageStrictSubobj_bot s]
                    rw [← hpre0]; exact H.preimageStrictSubobj_strictMono s hlt_u
                  have ht₁_lt_s : H.slope (t₁.1 : C) < H.slope (s.1 : C) :=
                    hs_scss.satisfiesStrictSlopeDrop.2 t₁.1 hlt_t
                  obtain ⟨_, _, _, _, _, _, hconf_t, _, _⟩ :=
                    preimageStrictSubobj_conflation s (filtQ.step ⟨1, Nat.succ_lt_succ hN_pos⟩)
                  have hu₁_bot : (filtQ.step ⟨1, Nat.succ_lt_succ hN_pos⟩).1 ≠ ⊥ := by
                    have hlt_u' : (filtQ.step 0).1 < (filtQ.step ⟨1, Nat.succ_lt_succ hN_pos⟩).1 :=
                      hlt_u
                    rw [filtQ.step_zero] at hlt_u'; exact hlt_u'.ne'
                  dsimp [t₁] at ht₁_lt_s
                  have hiff := H.slope_le_middle_iff_middle_le_right hconf_t
                    hs_scss.1.not_isZero_coe (HNCategoryData.not_isZero_coe_of_ne_bot hu₁_bot)
                  dsimp only [ShortComplex.mk] at hiff
                  have hu₁_lt_s :
                      H.slope ((filtQ.step ⟨1, Nat.succ_lt_succ hN_pos⟩).1 : C) <
                        H.slope (s.1 : C) :=
                    (not_le.mp fun hle ↦ ht₁_lt_s.not_ge (hiff.mpr hle)).trans ht₁_lt_s
                  rwa [← H.slope_of_iso (filtQ.stepOneIsoGradedZero H hN_pos)]
                rcases eq_or_lt_of_le (Nat.zero_le j'.1) with hj0 | hj_pos
                · rw [(Fin.ext hj0.symm : j' = ⟨0, hN_pos⟩)]; exact hgr₀_lt
                · exact (filtQ.slope_anti ⟨0, hN_pos⟩ j' (Fin.mk_lt_mk.mpr hj_pos)).trans hgr₀_lt
            | succ i' =>
              cases j using Fin.cases with
              | zero => exact absurd hij (Nat.not_lt_zero _)
              | succ j' => exact filtQ.slope_anti i' j' (Fin.succ_lt_succ_iff.mp hij)
        }⟩
  exact hmain (H.objRank X) X rfl hX

/-- Chosen Harder–Narasimhan filtration `H.hnFiltration hX : HNFiltration H X` for a nonzero
object `X : C` `(6.3)`. -/
def hnFiltration (H : HNCategoryData E D F V) {X : C} (hX : ¬ IsZero X) : HNFiltration H X :=
  Classical.choice (H.exists_hnFiltration hX)

end HNCategoryData

end ExistenceAndUniqueness

/-! ### Sections 6.4–6.6: Slope-indexed filtrations, associated graded, and functoriality -/

section SlopeFiltrationAndFunctoriality

variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {E : ExactStructure C} {D : Type*} [Category D] [Abelian D] {F : C ⥤ D}
  [F.Additive] [F.Faithful] {V : Type*} [AddCommGroup V] [LinearOrder V]
  [IsOrderedAddMonoid V]

private lemma antitone_fin_iff_lt_card {N : ℕ} {P : Fin N → Prop} [DecidablePred P]
    (hanti : ∀ i j : Fin N, i ≤ j → P j → P i) (i : Fin N) :
    P i ↔ i.1 < (Finset.univ.filter P).card := by
  refine ⟨fun hPi ↦ ?_, fun hlt ↦ ?_⟩
  · have hsub : Finset.univ.filter (fun j : Fin N ↦ j.1 ≤ i.1) ⊆ Finset.univ.filter P := by
      intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hanti j i (Fin.mk_le_mk.mpr hj) hPi
    have himg : Finset.univ.filter (fun j : Fin N ↦ j.1 ≤ i.1) =
        (Finset.range (i.1 + 1)).attachFin (fun m hm ↦ by rw [Finset.mem_range] at hm; omega) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attachFin,
        Finset.mem_range, Nat.lt_succ_iff]
    have hcard := Finset.card_le_card hsub
    rw [himg, Finset.card_attachFin, Finset.card_range] at hcard; omega
  · by_contra hnot
    have hsub : Finset.univ.filter P ⊆ Finset.univ.filter (fun j : Fin N ↦ j.1 < i.1) := by
      intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hge; push Not at hge; exact hnot (hanti i j (Fin.mk_le_mk.mpr hge) hj)
    have himg : Finset.univ.filter (fun j : Fin N ↦ j.1 < i.1) =
        (Finset.range i.1).attachFin (fun m hm ↦ by rw [Finset.mem_range] at hm; omega) := by
      ext j; simp
    have hcard := Finset.card_le_card hsub
    rw [himg, Finset.card_attachFin, Finset.card_range] at hcard; omega

namespace HNCategoryData

/-- Number of HN graded pieces of `X` (`¬ IsZero X`) with slope `≥ μ`. -/
def slopeFiltrationIdx (H : HNCategoryData E D F V) {X : C} (hX : ¬ IsZero X)
    (μ : SlopeSpace V) : ℕ :=
  let _ := Classical.propDecidable
  (Finset.univ.filter (fun i : Fin (H.hnFiltration hX).length ↦
    μ ≤ H.slope ((H.hnFiltration hX).graded i))).card

/-- Number of HN graded pieces of `X` (`¬ IsZero X`) with slope `> μ`. -/
def slopeFiltrationPlusIdx (H : HNCategoryData E D F V) {X : C} (hX : ¬ IsZero X)
    (μ : SlopeSpace V) : ℕ :=
  let _ := Classical.propDecidable
  (Finset.univ.filter (fun i : Fin (H.hnFiltration hX).length ↦
    μ < H.slope ((H.hnFiltration hX).graded i))).card

theorem slopeFiltrationIdx_le_length (H : HNCategoryData E D F V) {X : C} (hX : ¬ IsZero X)
    (μ : SlopeSpace V) : H.slopeFiltrationIdx hX μ ≤ (H.hnFiltration hX).length := by
  classical
  simpa [slopeFiltrationIdx] using Finset.card_filter_le Finset.univ
    (fun i : Fin (H.hnFiltration hX).length ↦ μ ≤ H.slope ((H.hnFiltration hX).graded i))

theorem slopeFiltrationPlusIdx_le_slopeFiltrationIdx (H : HNCategoryData E D F V) {X : C}
    (hX : ¬ IsZero X) (μ : SlopeSpace V) :
    H.slopeFiltrationPlusIdx hX μ ≤ H.slopeFiltrationIdx hX μ := by
  dsimp only [slopeFiltrationPlusIdx, slopeFiltrationIdx]
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.le

theorem slopeFiltrationPlusIdx_le_length (H : HNCategoryData E D F V) {X : C} (hX : ¬ IsZero X)
    (μ : SlopeSpace V) : H.slopeFiltrationPlusIdx hX μ ≤ (H.hnFiltration hX).length :=
  (H.slopeFiltrationPlusIdx_le_slopeFiltrationIdx hX μ).trans (H.slopeFiltrationIdx_le_length hX μ)

theorem le_slope_graded_iff_lt_slopeFiltrationIdx (H : HNCategoryData E D F V) {X : C}
    (hX : ¬ IsZero X) (μ : SlopeSpace V) (i : Fin (H.hnFiltration hX).length) :
    μ ≤ H.slope ((H.hnFiltration hX).graded i) ↔ i.1 < H.slopeFiltrationIdx hX μ := by
  classical
  dsimp only [slopeFiltrationIdx]
  convert antitone_fin_iff_lt_card
    (fun a b hab (hb : μ ≤ H.slope ((H.hnFiltration hX).graded b)) ↦ by
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact hb
      · exact hb.trans ((H.hnFiltration hX).slope_anti a b hlt).le) i

theorem lt_slope_graded_iff_lt_slopeFiltrationPlusIdx (H : HNCategoryData E D F V) {X : C}
    (hX : ¬ IsZero X) (μ : SlopeSpace V) (i : Fin (H.hnFiltration hX).length) :
    μ < H.slope ((H.hnFiltration hX).graded i) ↔ i.1 < H.slopeFiltrationPlusIdx hX μ := by
  classical
  dsimp only [slopeFiltrationPlusIdx]
  convert antitone_fin_iff_lt_card
    (fun a b hab (hb : μ < H.slope ((H.hnFiltration hX).graded b)) ↦ by
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact hb
      · exact lt_of_lt_of_le hb ((H.hnFiltration hX).slope_anti a b hlt).le) i

/-- `(6.4)`: the slope-indexed Harder–Narasimhan filtration step `X^{(μ)} : StrictSubobject E X`. -/
def slopeFiltrationStep (H : HNCategoryData E D F V) (X : C) (μ : SlopeSpace V) :
    StrictSubobject E X :=
  let _ := Classical.propDecidable
  if hX : IsZero X then StrictSubobject.bot E X
  else (H.hnFiltration hX).step
    ⟨H.slopeFiltrationIdx hX μ, Nat.lt_succ_of_le (H.slopeFiltrationIdx_le_length hX μ)⟩

/-- `(6.4)`: the strict slope-indexed filtration step `X^{(μ+)} : StrictSubobject E X`. -/
def slopeFiltrationPlusStep (H : HNCategoryData E D F V) (X : C) (μ : SlopeSpace V) :
    StrictSubobject E X :=
  let _ := Classical.propDecidable
  if hX : IsZero X then StrictSubobject.bot E X
  else (H.hnFiltration hX).step
    ⟨H.slopeFiltrationPlusIdx hX μ, Nat.lt_succ_of_le (H.slopeFiltrationPlusIdx_le_length hX μ)⟩

@[simp]
theorem slopeFiltrationStep_of_isZero (H : HNCategoryData E D F V) {X : C} (hX : IsZero X)
    (μ : SlopeSpace V) : H.slopeFiltrationStep X μ = StrictSubobject.bot E X := by
  dsimp [slopeFiltrationStep]; split_ifs; rfl

@[simp]
theorem slopeFiltrationPlusStep_of_isZero (H : HNCategoryData E D F V) {X : C} (hX : IsZero X)
    (μ : SlopeSpace V) : H.slopeFiltrationPlusStep X μ = StrictSubobject.bot E X := by
  dsimp [slopeFiltrationPlusStep]; split_ifs; rfl

theorem slopeFiltrationStep_of_not_isZero (H : HNCategoryData E D F V) {X : C} (hX : ¬ IsZero X)
    (μ : SlopeSpace V) :
    H.slopeFiltrationStep X μ = (H.hnFiltration hX).step
      ⟨H.slopeFiltrationIdx hX μ, Nat.lt_succ_of_le (H.slopeFiltrationIdx_le_length hX μ)⟩ := by
  dsimp [slopeFiltrationStep]; split_ifs; rfl

theorem slopeFiltrationPlusStep_of_not_isZero (H : HNCategoryData E D F V) {X : C} (hX : ¬ IsZero X)
    (μ : SlopeSpace V) :
    H.slopeFiltrationPlusStep X μ = (H.hnFiltration hX).step
      ⟨H.slopeFiltrationPlusIdx hX μ,
        Nat.lt_succ_of_le (H.slopeFiltrationPlusIdx_le_length hX μ)⟩ := by
  dsimp [slopeFiltrationPlusStep]; split_ifs; rfl

theorem slopeFiltrationPlusStep_le_slopeFiltrationStep (H : HNCategoryData E D F V) (X : C)
    (μ : SlopeSpace V) :
    (H.slopeFiltrationPlusStep X μ).1 ≤ (H.slopeFiltrationStep X μ).1 := by
  by_cases hX : IsZero X
  · simp [hX]
  · rw [H.slopeFiltrationPlusStep_of_not_isZero hX μ, H.slopeFiltrationStep_of_not_isZero hX μ]
    exact StrictMono.monotone (H.hnFiltration hX).strictMono
      (Fin.mk_le_mk.mpr (H.slopeFiltrationPlusIdx_le_slopeFiltrationIdx hX μ))

/-- `(6.4)`: `X^{(μ)}` is antitone in `μ`. -/
theorem slopeFiltrationStep_antitone (H : HNCategoryData E D F V) (X : C) :
    Antitone (H.slopeFiltrationStep X) := by
  intro μ₁ μ₂ hμ; by_cases hX : IsZero X
  · simp [hX]
  · rw [H.slopeFiltrationStep_of_not_isZero hX μ₁, H.slopeFiltrationStep_of_not_isZero hX μ₂]
    refine StrictMono.monotone (H.hnFiltration hX).strictMono (Fin.mk_le_mk.mpr ?_)
    dsimp only [slopeFiltrationIdx]; refine Finset.card_le_card fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hμ.trans hi

theorem slopeFiltrationStep_le_slopeFiltrationPlusStep_of_lt (H : HNCategoryData E D F V) (X : C)
    {μ₁ μ₂ : SlopeSpace V} (hlt : μ₁ < μ₂) :
    (H.slopeFiltrationStep X μ₂).1 ≤ (H.slopeFiltrationPlusStep X μ₁).1 := by
  by_cases hX : IsZero X
  · simp [hX]
  · rw [H.slopeFiltrationStep_of_not_isZero hX μ₂, H.slopeFiltrationPlusStep_of_not_isZero hX μ₁]
    refine StrictMono.monotone (H.hnFiltration hX).strictMono (Fin.mk_le_mk.mpr ?_)
    dsimp only [slopeFiltrationIdx, slopeFiltrationPlusIdx]
    refine Finset.card_le_card fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact lt_of_lt_of_le hlt hi

/-- `(6.4)`: if `μ ≤ μ_N` (the smallest HN slope of `X`), then `X^{(μ)} = ⊤`. -/
theorem slopeFiltrationStep_eq_top_of_le_last (H : HNCategoryData E D F V) {X : C}
    (hX : ¬ IsZero X) {μ : SlopeSpace V}
    (hle : μ ≤ H.slope ((H.hnFiltration hX).graded
      ⟨(H.hnFiltration hX).length - 1,
        Nat.sub_lt ((H.hnFiltration hX).length_pos H hX) Nat.one_pos⟩)) :
    H.slopeFiltrationStep X μ = StrictSubobject.top E X := by
  rw [H.slopeFiltrationStep_of_not_isZero hX μ]
  have hlen_pos := (H.hnFiltration hX).length_pos H hX
  have hcard : H.slopeFiltrationIdx hX μ = (H.hnFiltration hX).length := by
    refine le_antisymm (H.slopeFiltrationIdx_le_length hX μ) ?_
    have hlt := (H.le_slope_graded_iff_lt_slopeFiltrationIdx hX μ
      ⟨(H.hnFiltration hX).length - 1, Nat.sub_lt hlen_pos Nat.one_pos⟩).mp hle
    dsimp at hlt; omega
  apply Subtype.ext
  have hlast : (⟨H.slopeFiltrationIdx hX μ,
      Nat.lt_succ_of_le (H.slopeFiltrationIdx_le_length hX μ)⟩ :
      Fin ((H.hnFiltration hX).length + 1)) = Fin.last (H.hnFiltration hX).length := by
    ext; exact hcard
  rw [hlast, (H.hnFiltration hX).step_last]; rfl

/-- `(6.4)`: if `μ > μ_1` (the largest HN slope of `X`), then `X^{(μ)} = ⊥`. -/
theorem slopeFiltrationStep_eq_bot_of_first_lt (H : HNCategoryData E D F V) {X : C}
    (hX : ¬ IsZero X) {μ : SlopeSpace V}
    (hlt : H.slope ((H.hnFiltration hX).graded ⟨0, (H.hnFiltration hX).length_pos H hX⟩) < μ) :
    H.slopeFiltrationStep X μ = StrictSubobject.bot E X := by
  rw [H.slopeFiltrationStep_of_not_isZero hX μ]
  have hcard : H.slopeFiltrationIdx hX μ = 0 := by
    by_contra hne
    exact hlt.not_ge ((H.le_slope_graded_iff_lt_slopeFiltrationIdx hX μ
      ⟨0, (H.hnFiltration hX).length_pos H hX⟩).mpr (Nat.pos_of_ne_zero hne))
  apply Subtype.ext
  have hzero : (⟨H.slopeFiltrationIdx hX μ,
      Nat.lt_succ_of_le (H.slopeFiltrationIdx_le_length hX μ)⟩ :
      Fin ((H.hnFiltration hX).length + 1)) = 0 := by ext; exact hcard
  rw [hzero, (H.hnFiltration hX).step_zero]; rfl

theorem slopeGradedData (H : HNCategoryData E D F V) (X : C) (μ : SlopeSpace V) :
    ∃ (G : C)
      (p : ((H.slopeFiltrationStep X μ).1 : C) ⟶ G)
      (hz : Subobject.ofLE (H.slopeFiltrationPlusStep X μ).1 (H.slopeFiltrationStep X μ).1
        (H.slopeFiltrationPlusStep_le_slopeFiltrationStep X μ) ≫ p = 0),
      E.Conflation (ShortComplex.mk
        (Subobject.ofLE (H.slopeFiltrationPlusStep X μ).1 (H.slopeFiltrationStep X μ).1
          (H.slopeFiltrationPlusStep_le_slopeFiltrationStep X μ)) p hz) :=
  (ConflationClass.isInflation_iff E.toConflationClass _).mp
    (H.isInflation_ofLE_of_isStrictSubobject
      (H.slopeFiltrationPlusStep_le_slopeFiltrationStep X μ)
      (H.slopeFiltrationPlusStep X μ).2)

/-- `(6.4)`: the associated graded object `Gr^{(μ)}(X) = X^{(μ)} / X^{(μ+)}` in `C`. -/
def slopeGradedObj (H : HNCategoryData E D F V) (X : C) (μ : SlopeSpace V) : C :=
  (H.slopeGradedData X μ).choose

/-- Canonical deflation `X^{(μ)} ⟶ Gr^{(μ)}(X)`. -/
def slopeGradedπ (H : HNCategoryData E D F V) (X : C) (μ : SlopeSpace V) :
    ((H.slopeFiltrationStep X μ).1 : C) ⟶ H.slopeGradedObj X μ :=
  (H.slopeGradedData X μ).choose_spec.choose

@[reassoc (attr := simp)]
theorem slopeFiltrationPlus_ofLE_comp_slopeGradedπ (H : HNCategoryData E D F V) (X : C)
    (μ : SlopeSpace V) :
    Subobject.ofLE (H.slopeFiltrationPlusStep X μ).1 (H.slopeFiltrationStep X μ).1
      (H.slopeFiltrationPlusStep_le_slopeFiltrationStep X μ) ≫ H.slopeGradedπ X μ = 0 :=
  (H.slopeGradedData X μ).choose_spec.choose_spec.1

/-- Canonical short strict exact sequence `0 → X^{(μ+)} → X^{(μ)} → Gr^{(μ)}(X) → 0` `(6.4)`. -/
theorem slopeGraded_conflation (H : HNCategoryData E D F V) (X : C) (μ : SlopeSpace V) :
    E.Conflation (ShortComplex.mk
      (Subobject.ofLE (H.slopeFiltrationPlusStep X μ).1 (H.slopeFiltrationStep X μ).1
        (H.slopeFiltrationPlusStep_le_slopeFiltrationStep X μ))
      (H.slopeGradedπ X μ)
      (H.slopeFiltrationPlus_ofLE_comp_slopeGradedπ X μ)) :=
  (H.slopeGradedData X μ).choose_spec.choose_spec.2

/-- `(6.4)`: when `μ = μ_i` is the `i`-th HN slope of `X`, `Gr^{(μ_i)}(X) ≅ Gr_i(X)`. -/
def slopeGradedObj_iso_graded (H : HNCategoryData E D F V) {X : C} (hX : ¬ IsZero X)
    (i : Fin (H.hnFiltration hX).length) :
    H.slopeGradedObj X (H.slope ((H.hnFiltration hX).graded i)) ≅
      (H.hnFiltration hX).graded i := by
  let filt := H.hnFiltration hX
  let μ := H.slope (filt.graded i)
  have hplus_idx : H.slopeFiltrationPlusIdx hX μ = i.1 := by
    refine le_antisymm ?_ ?_
    · by_contra hgt
      push Not at hgt
      exact ((H.lt_slope_graded_iff_lt_slopeFiltrationPlusIdx hX μ i).mpr hgt).false
    · rcases eq_or_lt_of_le (Nat.zero_le i.1) with hi0 | hipos
      · omega
      · have hlt_prev : μ < H.slope ((H.hnFiltration hX).graded ⟨i.1 - 1, by omega⟩) :=
          (H.hnFiltration hX).slope_anti ⟨i.1 - 1, by omega⟩ i (Fin.mk_lt_mk.mpr (by omega))
        have hlt := (H.lt_slope_graded_iff_lt_slopeFiltrationPlusIdx hX μ
          ⟨i.1 - 1, by omega⟩).mp hlt_prev
        dsimp at hlt; omega
  have hstep_idx : H.slopeFiltrationIdx hX μ = i.1 + 1 := by
    refine le_antisymm ?_ ?_
    · by_contra hgt
      push Not at hgt
      have hi1 : i.1 + 1 < (H.hnFiltration hX).length := by
        have hle_len := H.slopeFiltrationIdx_le_length hX μ
        omega
      have hle := (H.le_slope_graded_iff_lt_slopeFiltrationIdx hX μ
        ⟨i.1 + 1, hi1⟩).mpr (by dsimp; omega)
      have hlt : H.slope ((H.hnFiltration hX).graded ⟨i.1 + 1, hi1⟩) < μ :=
        (H.hnFiltration hX).slope_anti i ⟨i.1 + 1, hi1⟩
          (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1))
      exact hlt.not_ge hle
    · have hlt := (H.le_slope_graded_iff_lt_slopeFiltrationIdx hX μ i).mp le_rfl
      omega
  have hplus_step : H.slopeFiltrationPlusStep X μ = filt.step i.castSucc := by
    rw [H.slopeFiltrationPlusStep_of_not_isZero hX μ]
    congr 1; ext; exact hplus_idx
  have hstep_step : H.slopeFiltrationStep X μ = filt.step i.succ := by
    rw [H.slopeFiltrationStep_of_not_isZero hX μ]
    congr 1; ext; exact hstep_idx
  let incl := Classical.choose (filt.graded_conflation i)
  let proj := Classical.choose (Classical.choose_spec (filt.graded_conflation i))
  have hspec := Classical.choose_spec (Classical.choose_spec (filt.graded_conflation i))
  let zero : incl ≫ proj = 0 := hspec.1
  have hincl : incl ≫ (filt.step i.succ).1.arrow = (filt.step i.castSucc).1.arrow := hspec.2.1
  have hconf_gr : E.Conflation (ShortComplex.mk incl proj zero) := hspec.2.2
  let ea : ((H.slopeFiltrationPlusStep X μ).1 : C) ≅ ((filt.step i.castSucc).1 : C) :=
    eqToIso (congrArg (fun s : StrictSubobject E X ↦ (s.1 : C)) hplus_step)
  let eb : ((H.slopeFiltrationStep X μ).1 : C) ≅ ((filt.step i.succ).1 : C) :=
    eqToIso (congrArg (fun s : StrictSubobject E X ↦ (s.1 : C)) hstep_step)
  have hcomm_ab : ea.hom ≫ incl =
      Subobject.ofLE (H.slopeFiltrationPlusStep X μ).1 (H.slopeFiltrationStep X μ).1
        (H.slopeFiltrationPlusStep_le_slopeFiltrationStep X μ) ≫ eb.hom := by
    apply (cancel_mono (filt.step i.succ).1.arrow).mp
    rw [Category.assoc, hincl, Category.assoc,
      eqToIso_subobject_arrow (congrArg Subtype.val hstep_step),
      Subobject.ofLE_arrow,
      eqToIso_subobject_arrow (congrArg Subtype.val hplus_step)]
  let S_orig := ShortComplex.mk incl proj zero
  let S_new := ShortComplex.mk
    (Subobject.ofLE (H.slopeFiltrationPlusStep X μ).1 (H.slopeFiltrationStep X μ).1
      (H.slopeFiltrationPlusStep_le_slopeFiltrationStep X μ))
    (eb.hom ≫ proj)
    (by rw [← Category.assoc, ← hcomm_ab, Category.assoc, zero, comp_zero])
  have hconf' : E.Conflation S_new :=
    E.conflation_of_iso (S := S_orig)
      (ShortComplex.isoMk (S₁ := S_orig) (S₂ := S_new) ea.symm eb.symm (Iso.refl _)
        (by
          dsimp [S_orig, S_new]
          apply (cancel_epi ea.hom).mp
          apply (cancel_mono eb.hom).mp
          simp only [Iso.hom_inv_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
            hcomm_ab])
        (by dsimp [S_orig, S_new]; rw [Category.comp_id, Iso.inv_hom_id_assoc])) hconf_gr
  exact IsColimit.coconePointUniqueUpToIso
    (E.isKernelCokernelPair _ (H.slopeGraded_conflation X μ)).gIsCokernel
    (E.isKernelCokernelPair _ hconf').gIsCokernel

theorem isZero_slopeGradedObj_of_forall_graded_ne (H : HNCategoryData E D F V) {X : C}
    (hX : ¬ IsZero X) {μ : SlopeSpace V}
    (hne : ∀ i : Fin (H.hnFiltration hX).length,
      H.slope ((H.hnFiltration hX).graded i) ≠ μ) :
    IsZero (H.slopeGradedObj X μ) := by
  have hcard_eq : H.slopeFiltrationPlusIdx hX μ = H.slopeFiltrationIdx hX μ := by
    classical
    dsimp [slopeFiltrationPlusIdx, slopeFiltrationIdx]
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hlt ↦ hlt.le, fun hle ↦ lt_of_le_of_ne hle (Ne.symm (hne i))⟩
  have hstep_eq : H.slopeFiltrationPlusStep X μ = H.slopeFiltrationStep X μ := by
    rw [H.slopeFiltrationPlusStep_of_not_isZero hX μ, H.slopeFiltrationStep_of_not_isZero hX μ]
    congr 1; ext; exact hcard_eq
  have heq_sub : (H.slopeFiltrationPlusStep X μ).1 = (H.slopeFiltrationStep X μ).1 :=
    congrArg Subtype.val hstep_eq
  have h_id : Subobject.ofLE (H.slopeFiltrationPlusStep X μ).1
      (H.slopeFiltrationStep X μ).1
      (H.slopeFiltrationPlusStep_le_slopeFiltrationStep X μ) =
      (eqToIso (congrArg (fun Z : Subobject X ↦ (Z : C)) heq_sub)).hom := by
    apply (cancel_mono (H.slopeFiltrationStep X μ).1.arrow).mp
    rw [Subobject.ofLE_arrow, eqToIso_subobject_arrow heq_sub]
  have : IsIso (Subobject.ofLE (H.slopeFiltrationPlusStep X μ).1
      (H.slopeFiltrationStep X μ).1
      (H.slopeFiltrationPlusStep_le_slopeFiltrationStep X μ)) := by
    rw [h_id]; infer_instance
  have : Epi (H.slopeGradedπ X μ) :=
    (E.isKernelCokernelPair _ (H.slopeGraded_conflation X μ)).epi_g
  have hp0 : H.slopeGradedπ X μ = 0 := by
    apply (cancel_epi (Subobject.ofLE (H.slopeFiltrationPlusStep X μ).1
      (H.slopeFiltrationStep X μ).1
      (H.slopeFiltrationPlusStep_le_slopeFiltrationStep X μ))).mp
    rw [H.slopeFiltrationPlus_ofLE_comp_slopeGradedπ X μ, comp_zero]
  rw [IsZero.iff_id_eq_zero]
  apply (cancel_epi (H.slopeGradedπ X μ)).mp
  rw [hp0, Category.comp_id, comp_zero]

/-- `(6.4)`: `Gr^{(μ)}(X)` is either zero or semistable of slope `μ`, so it defines an object of
`C^{(μ)} = H.SemistableSubcategory μ`. -/
theorem isSemistableOfSlopeProp_slopeGradedObj (H : HNCategoryData E D F V) (X : C)
    (μ : SlopeSpace V) : H.isSemistableOfSlopeProp μ (H.slopeGradedObj X μ) := by
  by_cases hX : IsZero X
  · have hstep_zero : IsZero ((H.slopeFiltrationStep X μ).1 : C) := by
      rw [H.slopeFiltrationStep_of_isZero hX μ]
      exact (HNCategoryData.isZero_coe_iff_eq_bot _).mpr rfl
    have : Epi (H.slopeGradedπ X μ) :=
      (E.isKernelCokernelPair _ (H.slopeGraded_conflation X μ)).epi_g
    refine Or.inl ?_
    rw [IsZero.iff_id_eq_zero]
    apply (cancel_epi (H.slopeGradedπ X μ)).mp
    rw [hstep_zero.eq_of_src (H.slopeGradedπ X μ) 0, Category.comp_id, comp_zero]
  · let filt := H.hnFiltration hX
    by_cases hex : ∃ i : Fin filt.length, H.slope (filt.graded i) = μ
    · obtain ⟨i, hi⟩ := hex
      have hiso : H.slopeGradedObj X μ ≅ filt.graded i :=
        eqToIso (congrArg (H.slopeGradedObj X) hi.symm) ≪≫ H.slopeGradedObj_iso_graded hX i
      exact Or.inr ⟨H.isSemistable_of_iso hiso.symm (filt.graded_semistable i),
        (H.slope_of_iso hiso).trans hi⟩
    · push Not at hex
      exact Or.inl (H.isZero_slopeGradedObj_of_forall_graded_ne hX hex)

/-- `(6.4)`: the associated graded object `Gr^{(μ)}(X)` as an object of `C^{(μ)}`. -/
def slopeGraded (H : HNCategoryData E D F V) (X : C) (μ : SlopeSpace V) :
    H.SemistableSubcategory μ :=
  ⟨H.slopeGradedObj X μ, H.isSemistableOfSlopeProp_slopeGradedObj X μ⟩

/-- Lemma `(6.5)(a)`: if `X, Y : C` are semistable with `μ(Y) < μ(X)`, then `Hom_C(X, Y) = 0`. -/
theorem hom_eq_zero_of_semistable_of_slope_gt (H : HNCategoryData E D F V) {X Y : C}
    (hX : IsSemistable H X) (hY : IsSemistable H Y) (hslope : H.slope Y < H.slope X)
    (f : X ⟶ Y) : f = 0 := by
  by_contra hf
  let _ := H.hasKernel f
  let _ := H.hasImage f
  have himg_ne : ¬ IsZero (Limits.image f) := by
    intro hz; apply hf
    rw [← Limits.image.fac f, hz.eq_of_src (Limits.image.ι f) 0, comp_zero]
  have hX_le_img : H.slope X ≤ H.slope (Limits.image f) := by
    have hconf := H.conflation_kernel_factorThruImage f
    dsimp only at hconf
    by_cases hker_zero : IsZero (kernel f)
    · have : IsIso (Limits.factorThruImage f) :=
        HNCategoryData.isIso_g_of_conflation_of_isZero_X₁ hconf hker_zero
      exact (H.slope_of_iso (asIso (Limits.factorThruImage f))).le
    · let K : Subobject X := Subobject.mk (kernel.ι f)
      have hK_bot : K ≠ ⊥ := fun h0 ↦ hker_zero
        (IsZero.of_iso ((HNCategoryData.isZero_coe_iff_eq_bot K).mpr h0)
          (Subobject.underlyingIso (kernel.ι f)).symm)
      have hK_le : H.slope (kernel f) ≤ H.slope X := by
        rw [← H.slope_of_iso (Subobject.underlyingIso (kernel.ι f))]
        exact H.slope_le_of_isSemistable hX K hK_bot
      exact (H.slope_le_middle_iff_middle_le_right hconf hker_zero himg_ne).mp hK_le
  let imgSub : Subobject Y := Subobject.mk (Limits.image.ι f)
  have himg_bot : imgSub ≠ ⊥ := fun h0 ↦ himg_ne
    (IsZero.of_iso ((HNCategoryData.isZero_coe_iff_eq_bot imgSub).mpr h0)
      (Subobject.underlyingIso (Limits.image.ι f)).symm)
  have himg_le_Y : H.slope (Limits.image f) ≤ H.slope Y := by
    rw [← H.slope_of_iso (Subobject.underlyingIso (Limits.image.ι f))]
    exact H.slope_le_of_isSemistable hY imgSub himg_bot
  exact hslope.not_ge (hX_le_img.trans himg_le_Y)

/-- General filtration form of Lemma `(6.5)(b)`: if `filtX` and `filtY` are HN filtrations of `X`
and `Y` such that every graded slope of `X` is strictly greater than every graded slope of `Y`,
then every morphism `f : X ⟶ Y` vanishes. -/
theorem hom_eq_zero_of_hnFiltration_slopes_gt (H : HNCategoryData E D F V) {X Y : C}
    (filtX : HNFiltration H X) (filtY : HNFiltration H Y)
    (hgt : ∀ (i : Fin filtX.length) (j : Fin filtY.length),
      H.slope (filtY.graded j) < H.slope (filtX.graded i))
    (f : X ⟶ Y) : f = 0 := by
  have hmain : ∀ (N M : ℕ) {X Y : C} (filtX : HNFiltration H X) (filtY : HNFiltration H Y),
      filtX.length = N → filtY.length = M →
      (∀ (i : Fin filtX.length) (j : Fin filtY.length),
        H.slope (filtY.graded j) < H.slope (filtX.graded i)) →
      ∀ f : X ⟶ Y, f = 0 := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ihN =>
      intro M
      induction M using Nat.strong_induction_on with
      | ind M ihM =>
        intro X Y filtX filtY hN hM hgt f
        rcases eq_or_ne N 0 with rfl | hN0
        · exact (filtX.isZero_of_length_eq_zero H hN).eq_of_src f 0
        rcases eq_or_ne M 0 with rfl | hM0
        · exact (filtY.isZero_of_length_eq_zero H hM).eq_of_tgt f 0
        rcases eq_or_ne N 1 with rfl | hN1
        · have hlastX : (⟨1, by omega⟩ : Fin (filtX.length + 1)) = Fin.last filtX.length := by
            ext; exact hN.symm
          have htopX : (filtX.step ⟨1, by omega⟩).1 = ⊤ := by rw [hlastX, filtX.step_last]
          have hX_iso : X ≅ filtX.graded ⟨0, by omega⟩ :=
            (asIso (⊤ : Subobject X).arrow).symm ≪≫
              eqToIso (congrArg (fun Z : Subobject X ↦ (Z : C)) htopX.symm) ≪≫
              filtX.stepOneIsoGradedZero H (by omega)
          have hX_ss : IsSemistable H X :=
            H.isSemistable_of_iso hX_iso.symm (filtX.graded_semistable ⟨0, by omega⟩)
          rcases eq_or_ne M 1 with rfl | hM1
          · have hlastY : (⟨1, by omega⟩ : Fin (filtY.length + 1)) = Fin.last filtY.length := by
              ext; exact hM.symm
            have htopY : (filtY.step ⟨1, by omega⟩).1 = ⊤ := by rw [hlastY, filtY.step_last]
            have hY_iso : Y ≅ filtY.graded ⟨0, by omega⟩ :=
              (asIso (⊤ : Subobject Y).arrow).symm ≪≫
                eqToIso (congrArg (fun Z : Subobject Y ↦ (Z : C)) htopY.symm) ≪≫
                filtY.stepOneIsoGradedZero H (by omega)
            have hY_ss : IsSemistable H Y :=
              H.isSemistable_of_iso hY_iso.symm (filtY.graded_semistable ⟨0, by omega⟩)
            have hslope_gt : H.slope Y < H.slope X := by
              rw [H.slope_of_iso hY_iso, H.slope_of_iso hX_iso]
              exact hgt ⟨0, by omega⟩ ⟨0, by omega⟩
            exact H.hom_eq_zero_of_semistable_of_slope_gt hX_ss hY_ss hslope_gt f
          · let sY := filtY.step ⟨1, by omega⟩
            let filtY_pre := filtY.prefixFiltration H (by omega : 1 ≤ filtY.length)
            let filtY_suf := filtY.suffixQuotFiltration H (by omega : 1 ≤ filtY.length)
            have hlenY_suf : filtY_suf.length = M - 1 := by
              change filtY.length - 1 = M - 1; omega
            have hlenY_pre : filtY_pre.length = 1 := rfl
            have hf_quot : f ≫ sY.quotπ = 0 :=
              ihM (M - 1) (by omega) (X := X) (Y := sY.quotObj) filtX filtY_suf hN hlenY_suf
                (fun i j ↦ hgt i ⟨1 + j.1, by omega⟩) (f ≫ sY.quotπ)
            have hpairY := E.isKernelCokernelPair _ sY.conflation
            let f' : X ⟶ (sY.1 : C) := hpairY.lift f hf_quot
            have hf'_zero : f' = 0 :=
              ihM 1 (by omega) (X := X) (Y := (sY.1 : C)) filtX filtY_pre hN hlenY_pre
                (fun i j ↦ hgt i ⟨j.1, by omega⟩) f'
            rw [← hpairY.lift_f f hf_quot]; change f' ≫ sY.1.arrow = 0; rw [hf'_zero, zero_comp]
        · let sX := filtX.step ⟨1, by omega⟩
          let filtX_pre := filtX.prefixFiltration H (by omega : 1 ≤ filtX.length)
          let filtX_suf := filtX.suffixQuotFiltration H (by omega : 1 ≤ filtX.length)
          have hlenX_pre : filtX_pre.length = 1 := rfl
          have hlenX_suf : filtX_suf.length = N - 1 := by
            change filtX.length - 1 = N - 1; omega
          have hf_sub : sX.1.arrow ≫ f = 0 :=
            ihN 1 (by omega) M (X := (sX.1 : C)) (Y := Y) filtX_pre filtY hlenX_pre hM
              (fun i j ↦ hgt ⟨i.1, by omega⟩ j) (sX.1.arrow ≫ f)
          have hpairX := E.isKernelCokernelPair _ sX.conflation
          let f'' : sX.quotObj ⟶ Y := hpairX.desc f hf_sub
          have hf''_zero : f'' = 0 :=
            ihN (N - 1) (by omega) M (X := sX.quotObj) (Y := Y) filtX_suf filtY hlenX_suf hM
              (fun i j ↦ hgt ⟨1 + i.1, by omega⟩ j) f''
          rw [← hpairX.g_desc f hf_sub]; change sX.quotπ ≫ f'' = 0; rw [hf''_zero, comp_zero]
  exact hmain filtX.length filtY.length filtX filtY rfl rfl hgt f

/-- Lemma `(6.5)(b)`: if all HN slopes of `X` are strictly greater than all HN slopes of `Y`,
then every morphism `f : X ⟶ Y` is zero. -/
theorem hom_eq_zero_of_hnSlopes_gt (H : HNCategoryData E D F V) {X Y : C}
    (hgt : ∀ (hX : ¬ IsZero X) (hY : ¬ IsZero Y)
      (i : Fin (H.hnFiltration hX).length) (j : Fin (H.hnFiltration hY).length),
      H.slope ((H.hnFiltration hY).graded j) < H.slope ((H.hnFiltration hX).graded i))
    (f : X ⟶ Y) : f = 0 := by
  by_cases hX : IsZero X
  · exact hX.eq_of_src f 0
  · by_cases hY : IsZero Y
    · exact hY.eq_of_tgt f 0
    · exact H.hom_eq_zero_of_hnFiltration_slopes_gt (H.hnFiltration hX) (H.hnFiltration hY)
        (hgt hX hY) f

private theorem hom_step_comp_quotπ_eq_zero (H : HNCategoryData E D F V) {X Y : C} (f : X ⟶ Y)
    (idxX : ∀ {Z : C}, ¬ IsZero Z → ℕ)
    (hidxX : ∀ {Z : C} (hZ : ¬ IsZero Z), idxX hZ ≤ (H.hnFiltration hZ).length)
    (stepX : ∀ Z : C, StrictSubobject E Z)
    (hstepX_zero : ∀ {Z : C}, IsZero Z → stepX Z = StrictSubobject.bot E Z)
    (hstepX_ne : ∀ {Z : C} (hZ : ¬ IsZero Z),
      stepX Z = (H.hnFiltration hZ).step ⟨idxX hZ, Nat.lt_succ_of_le (hidxX hZ)⟩)
    (hgt : ∀ (hX : ¬ IsZero X) (hY : ¬ IsZero Y)
      (i : Fin (idxX hX)) (j : Fin ((H.hnFiltration hY).length - idxX hY)),
      H.slope ((H.hnFiltration hY).graded ⟨idxX hY + j.1, by have := j.2; omega⟩) <
        H.slope ((H.hnFiltration hX).graded ⟨i.1, by have := i.2; have := hidxX hX; omega⟩)) :
    ((stepX X).1.arrow ≫ f) ≫ (stepX Y).quotπ = 0 := by
  by_cases hX : IsZero X
  · have h0 : IsZero ((stepX X).1 : C) := by
      rw [hstepX_zero hX]
      exact (HNCategoryData.isZero_coe_iff_eq_bot _).mpr rfl
    exact h0.eq_of_src _ _
  · by_cases hY : IsZero Y
    · have h0 : IsZero (stepX Y).quotObj := by
        have : Epi (stepX Y).quotπ := (E.isKernelCokernelPair _ (stepX Y).conflation).epi_g
        rw [IsZero.iff_id_eq_zero]
        apply (cancel_epi (stepX Y).quotπ).mp
        rw [hY.eq_of_src (stepX Y).quotπ 0, Category.comp_id, comp_zero]
      exact h0.eq_of_tgt _ _
    · let filtX := H.hnFiltration hX
      let filtY := H.hnFiltration hY
      let eX : ((stepX X).1 : C) ≅ ((filtX.step ⟨idxX hX, Nat.lt_succ_of_le (hidxX hX)⟩).1 : C) :=
        eqToIso (congrArg (fun s : StrictSubobject E X ↦ (s.1 : C)) (hstepX_ne hX))
      let eY : (stepX Y).quotObj ≅
          (filtY.step ⟨idxX hY, Nat.lt_succ_of_le (hidxX hY)⟩).quotObj :=
        eqToIso (congrArg StrictSubobject.quotObj (hstepX_ne hY))
      have hg0 : (eX.inv ≫ ((stepX X).1.arrow ≫ f) ≫ (stepX Y).quotπ) ≫ eY.hom = 0 :=
        H.hom_eq_zero_of_hnFiltration_slopes_gt
          (filtX.prefixFiltration H (hidxX hX))
          (filtY.suffixQuotFiltration H (hidxX hY))
          (fun i j ↦ hgt hX hY i j)
          ((eX.inv ≫ ((stepX X).1.arrow ≫ f) ≫ (stepX Y).quotπ) ≫ eY.hom)
      have h1 : (((stepX X).1.arrow ≫ f) ≫ (stepX Y).quotπ) ≫ eY.hom = 0 := by
        apply (cancel_epi eX.inv).mp
        rw [← Category.assoc, hg0, comp_zero]
      exact (cancel_mono eY.hom).mp (by rw [h1, zero_comp])

/-- Lemma `(6.5)(c)` (for `X^{(μ)}`): for any morphism `f : X ⟶ Y` and slope `μ`, the restriction
of `f` to `X^{(μ)}` factors uniquely through `Y^{(μ)}`. -/
theorem slopeFiltration_map_factors (H : HNCategoryData E D F V) {X Y : C} (f : X ⟶ Y)
    (μ : SlopeSpace V) :
    ∃! f_μ : ((H.slopeFiltrationStep X μ).1 : C) ⟶ ((H.slopeFiltrationStep Y μ).1 : C),
      f_μ ≫ (H.slopeFiltrationStep Y μ).1.arrow = (H.slopeFiltrationStep X μ).1.arrow ≫ f := by
  have hcomp_zero :
      ((H.slopeFiltrationStep X μ).1.arrow ≫ f) ≫ (H.slopeFiltrationStep Y μ).quotπ = 0 := by
    have h := hom_step_comp_quotπ_eq_zero H f
      (fun hZ ↦ H.slopeFiltrationIdx hZ μ) (fun hZ ↦ H.slopeFiltrationIdx_le_length hZ μ)
      (fun Z ↦ H.slopeFiltrationStep Z μ) (fun hZ ↦ H.slopeFiltrationStep_of_isZero hZ μ)
      (fun hZ ↦ H.slopeFiltrationStep_of_not_isZero hZ μ) (fun hX hY i j ↦ ?_)
    · exact h
    · have hi : i.1 < H.slopeFiltrationIdx hX μ := i.2
      have hj : j.1 < (H.hnFiltration hY).length - H.slopeFiltrationIdx hY μ := j.2
      have hidxX : H.slopeFiltrationIdx hX μ ≤ (H.hnFiltration hX).length :=
        H.slopeFiltrationIdx_le_length hX μ
      have hge : μ ≤ H.slope ((H.hnFiltration hX).graded ⟨i.1, by omega⟩) :=
        (H.le_slope_graded_iff_lt_slopeFiltrationIdx hX μ ⟨i.1, by omega⟩).mpr hi
      have hlt : H.slope ((H.hnFiltration hY).graded
          ⟨H.slopeFiltrationIdx hY μ + j.1, by omega⟩) < μ := by
        by_contra hnot
        push Not at hnot
        have hlt_idx := (H.le_slope_graded_iff_lt_slopeFiltrationIdx hY μ
          ⟨H.slopeFiltrationIdx hY μ + j.1, by omega⟩).mp hnot
        dsimp at hlt_idx; omega
      exact lt_of_lt_of_le hlt hge
  have hpairY := E.isKernelCokernelPair _ (H.slopeFiltrationStep Y μ).conflation
  refine ⟨hpairY.lift _ hcomp_zero, hpairY.lift_f _ _, fun g hg ↦ ?_⟩
  apply (cancel_mono (H.slopeFiltrationStep Y μ).1.arrow).mp
  rw [hg, hpairY.lift_f]

/-- Lemma `(6.5)(c)` (for `X^{(μ+)}`): for any morphism `f : X ⟶ Y` and slope `μ`, the
restriction of `f` to `X^{(μ+)}` factors uniquely through `Y^{(μ+)}`. -/
theorem slopeFiltrationPlus_map_factors (H : HNCategoryData E D F V) {X Y : C} (f : X ⟶ Y)
    (μ : SlopeSpace V) :
    ∃! f_μ : ((H.slopeFiltrationPlusStep X μ).1 : C) ⟶ ((H.slopeFiltrationPlusStep Y μ).1 : C),
      f_μ ≫ (H.slopeFiltrationPlusStep Y μ).1.arrow =
        (H.slopeFiltrationPlusStep X μ).1.arrow ≫ f := by
  have hcomp_zero :
      ((H.slopeFiltrationPlusStep X μ).1.arrow ≫ f) ≫
        (H.slopeFiltrationPlusStep Y μ).quotπ = 0 := by
    have h := hom_step_comp_quotπ_eq_zero H f
      (fun hZ ↦ H.slopeFiltrationPlusIdx hZ μ) (fun hZ ↦ H.slopeFiltrationPlusIdx_le_length hZ μ)
      (fun Z ↦ H.slopeFiltrationPlusStep Z μ) (fun hZ ↦ H.slopeFiltrationPlusStep_of_isZero hZ μ)
      (fun hZ ↦ H.slopeFiltrationPlusStep_of_not_isZero hZ μ) (fun hX hY i j ↦ ?_)
    · exact h
    · have hi : i.1 < H.slopeFiltrationPlusIdx hX μ := i.2
      have hj : j.1 < (H.hnFiltration hY).length - H.slopeFiltrationPlusIdx hY μ := j.2
      have hidxX : H.slopeFiltrationPlusIdx hX μ ≤ (H.hnFiltration hX).length :=
        H.slopeFiltrationPlusIdx_le_length hX μ
      have hgt : μ < H.slope ((H.hnFiltration hX).graded ⟨i.1, by omega⟩) :=
        (H.lt_slope_graded_iff_lt_slopeFiltrationPlusIdx hX μ ⟨i.1, by omega⟩).mpr hi
      have hle : H.slope ((H.hnFiltration hY).graded
          ⟨H.slopeFiltrationPlusIdx hY μ + j.1, by omega⟩) ≤ μ := by
        by_contra hnot
        push Not at hnot
        have hlt_idx := (H.lt_slope_graded_iff_lt_slopeFiltrationPlusIdx hY μ
          ⟨H.slopeFiltrationPlusIdx hY μ + j.1, by omega⟩).mp hnot
        dsimp at hlt_idx; omega
      exact lt_of_le_of_lt hle hgt
  have hpairY := E.isKernelCokernelPair _ (H.slopeFiltrationPlusStep Y μ).conflation
  refine ⟨hpairY.lift _ hcomp_zero, hpairY.lift_f _ _, fun g hg ↦ ?_⟩
  apply (cancel_mono (H.slopeFiltrationPlusStep Y μ).1.arrow).mp
  rw [hg, hpairY.lift_f]

/-- Induced morphism `X^{(μ)} ⟶ Y^{(μ)}` for `f : X ⟶ Y` `(6.5)(c)`. -/
def slopeFiltrationMap (H : HNCategoryData E D F V) (μ : SlopeSpace V) {X Y : C} (f : X ⟶ Y) :
    ((H.slopeFiltrationStep X μ).1 : C) ⟶ ((H.slopeFiltrationStep Y μ).1 : C) :=
  (H.slopeFiltration_map_factors f μ).choose

@[reassoc (attr := simp)]
theorem slopeFiltrationMap_comp_arrow (H : HNCategoryData E D F V) (μ : SlopeSpace V) {X Y : C}
    (f : X ⟶ Y) :
    H.slopeFiltrationMap μ f ≫ (H.slopeFiltrationStep Y μ).1.arrow =
      (H.slopeFiltrationStep X μ).1.arrow ≫ f :=
  (H.slopeFiltration_map_factors f μ).choose_spec.1

/-- Induced morphism `X^{(μ+)} ⟶ Y^{(μ+)}` for `f : X ⟶ Y` `(6.5)(c)`. -/
def slopeFiltrationPlusMap (H : HNCategoryData E D F V) (μ : SlopeSpace V) {X Y : C} (f : X ⟶ Y) :
    ((H.slopeFiltrationPlusStep X μ).1 : C) ⟶ ((H.slopeFiltrationPlusStep Y μ).1 : C) :=
  (H.slopeFiltrationPlus_map_factors f μ).choose

@[reassoc (attr := simp)]
theorem slopeFiltrationPlusMap_comp_arrow (H : HNCategoryData E D F V) (μ : SlopeSpace V) {X Y : C}
    (f : X ⟶ Y) :
    H.slopeFiltrationPlusMap μ f ≫ (H.slopeFiltrationPlusStep Y μ).1.arrow =
      (H.slopeFiltrationPlusStep X μ).1.arrow ≫ f :=
  (H.slopeFiltrationPlus_map_factors f μ).choose_spec.1

/-- Induced morphism `Gr^{(μ)}(f) : Gr^{(μ)}(X) ⟶ Gr^{(μ)}(Y)` `(6.5)(d)`. -/
def slopeGradedMap (H : HNCategoryData E D F V) (μ : SlopeSpace V) {X Y : C} (f : X ⟶ Y) :
    H.slopeGradedObj X μ ⟶ H.slopeGradedObj Y μ :=
  (E.isKernelCokernelPair _ (H.slopeGraded_conflation X μ)).desc
    (H.slopeFiltrationMap μ f ≫ H.slopeGradedπ Y μ) (by
      have hcomm :
          Subobject.ofLE (H.slopeFiltrationPlusStep X μ).1 (H.slopeFiltrationStep X μ).1
            (H.slopeFiltrationPlusStep_le_slopeFiltrationStep X μ) ≫ H.slopeFiltrationMap μ f =
          H.slopeFiltrationPlusMap μ f ≫
            Subobject.ofLE (H.slopeFiltrationPlusStep Y μ).1 (H.slopeFiltrationStep Y μ).1
              (H.slopeFiltrationPlusStep_le_slopeFiltrationStep Y μ) := by
        apply (cancel_mono (H.slopeFiltrationStep Y μ).1.arrow).mp
        simp [Subobject.ofLE_arrow_assoc]
      rw [← Category.assoc, hcomm, Category.assoc,
        H.slopeFiltrationPlus_ofLE_comp_slopeGradedπ Y μ, comp_zero])

@[reassoc (attr := simp)]
theorem slopeGradedπ_comp_slopeGradedMap (H : HNCategoryData E D F V) (μ : SlopeSpace V)
    {X Y : C} (f : X ⟶ Y) :
    H.slopeGradedπ X μ ≫ H.slopeGradedMap μ f = H.slopeFiltrationMap μ f ≫ H.slopeGradedπ Y μ :=
  (E.isKernelCokernelPair _ (H.slopeGraded_conflation X μ)).g_desc _ _

theorem slopeGradedMap_id (H : HNCategoryData E D F V) (μ : SlopeSpace V) (X : C) :
    H.slopeGradedMap μ (𝟙 X) = 𝟙 (H.slopeGradedObj X μ) := by
  have h1 : H.slopeFiltrationMap μ (𝟙 X) = 𝟙 ((H.slopeFiltrationStep X μ).1 : C) := by
    apply (cancel_mono (H.slopeFiltrationStep X μ).1.arrow).mp; simp
  have : Epi (H.slopeGradedπ X μ) :=
    (E.isKernelCokernelPair _ (H.slopeGraded_conflation X μ)).epi_g
  apply (cancel_epi (H.slopeGradedπ X μ)).mp
  rw [slopeGradedπ_comp_slopeGradedMap, h1, Category.id_comp, Category.comp_id]

theorem slopeGradedMap_comp (H : HNCategoryData E D F V) (μ : SlopeSpace V) {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    H.slopeGradedMap μ (f ≫ g) = H.slopeGradedMap μ f ≫ H.slopeGradedMap μ g := by
  have h1 : H.slopeFiltrationMap μ (f ≫ g) =
      H.slopeFiltrationMap μ f ≫ H.slopeFiltrationMap μ g := by
    apply (cancel_mono (H.slopeFiltrationStep Z μ).1.arrow).mp; simp
  have : Epi (H.slopeGradedπ X μ) :=
    (E.isKernelCokernelPair _ (H.slopeGraded_conflation X μ)).epi_g
  apply (cancel_epi (H.slopeGradedπ X μ)).mp
  rw [slopeGradedπ_comp_slopeGradedMap, h1, Category.assoc, ← slopeGradedπ_comp_slopeGradedMap,
    ← Category.assoc, ← slopeGradedπ_comp_slopeGradedMap, Category.assoc]

/-- Lemma `(6.5)(d)`: for each slope `μ`, the associated graded functor
`Gr^{(μ)} : C ⥤ C^{(μ)}`. -/
def slopeGradedFunctor (H : HNCategoryData E D F V) (μ : SlopeSpace V) :
    C ⥤ H.SemistableSubcategory μ where
  obj X := H.slopeGraded X μ
  map f := ObjectProperty.homMk (H.slopeGradedMap μ f)
  map_id X := ObjectProperty.hom_ext _ (H.slopeGradedMap_id μ X)
  map_comp f g := ObjectProperty.hom_ext _ (H.slopeGradedMap_comp μ f g)

/-- For a semistable object `X`, `Gr^{(μ)}(X)` is zero whenever `μ ≠ μ(X)`. -/
theorem isZero_slopeGradedObj_of_isSemistable_of_ne (H : HNCategoryData E D F V) {X : C}
    (hX : IsSemistable H X) {μ : SlopeSpace V} (hne : H.slope X ≠ μ) :
    IsZero (H.slopeGradedObj X μ) := by
  refine H.isZero_slopeGradedObj_of_forall_graded_ne hX.1 fun i ↦ ?_
  obtain ⟨hlen, _⟩ := H.hnFiltration_unique (H.hnFiltration hX.1) (HNFiltration.ofIsSemistable H hX)
  dsimp only [HNFiltration.ofIsSemistable] at hlen
  have hi0 : i = ⟨0, by omega⟩ := by ext; omega
  have hlast : (⟨1, by omega⟩ : Fin ((H.hnFiltration hX.1).length + 1)) =
      Fin.last (H.hnFiltration hX.1).length := by ext; simp [hlen]
  have htop : ((H.hnFiltration hX.1).step ⟨1, by omega⟩).1 = ⊤ := by
    rw [hlast, (H.hnFiltration hX.1).step_last]
  have hlen1 : 0 < (H.hnFiltration hX.1).length := by omega
  have hiso : (H.hnFiltration hX.1).graded i ≅ X :=
    eqToIso (congrArg (H.hnFiltration hX.1).graded hi0) ≪≫
      ((H.hnFiltration hX.1).stepOneIsoGradedZero H hlen1).symm ≪≫
      eqToIso (congrArg (fun Z : Subobject X ↦ (Z : C)) htop) ≪≫
      asIso (⊤ : Subobject X).arrow
  rw [H.slope_of_iso hiso]
  exact hne

/-- Remark `(6.6)`: any morphism `f : X ⟶ Y` between semistable objects of distinct slopes
induces zero on every associated graded piece `Gr^{(μ)}(f)`. -/
theorem slopeGradedMap_eq_zero_of_isSemistable_of_ne (H : HNCategoryData E D F V) {X Y : C}
    (hX : IsSemistable H X) (hY : IsSemistable H Y) (hne : H.slope X ≠ H.slope Y)
    (f : X ⟶ Y) (μ : SlopeSpace V) : H.slopeGradedMap μ f = 0 := by
  by_cases hμX : H.slope X = μ
  · exact (H.isZero_slopeGradedObj_of_isSemistable_of_ne hY (hμX ▸ hne.symm)).eq_of_tgt _ _
  · exact (H.isZero_slopeGradedObj_of_isSemistable_of_ne hX hμX).eq_of_src _ _

end HNCategoryData

end SlopeFiltrationAndFunctoriality

end

end Papers.arxiv_2003_11950
