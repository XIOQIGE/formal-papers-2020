module

public import Papers.arxiv_2003_11950.HNPolygons

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

/-!
# Harder–Narasimhan Polygons of Filtrations and Short Exact Sequences

Formalization of Section 7 (`HN polygons`, items `(7.4)`–`(7.6)`) of Jonathan Pottharst,
*Harder–Narasimhan theory* (`arXiv:2003.11950v1`).

## Main declarations

- `Papers.arxiv_2003_11950.SemistableFiltration`,
  `Papers.arxiv_2003_11950.semistableFiltrationPolygon`,
  `Papers.arxiv_2003_11950.semistableFiltrationPolygon_objRank`: semistable filtrations of an
  object and their sorted-slope concave polygons `(7.4)`.
- `Papers.arxiv_2003_11950.HNCategoryData.hnPolygon_le_semistableFiltrationPolygon`: majorization
  of the Harder–Narasimhan polygon by the polygon of any semistable filtration `(7.5)`.
- `Papers.arxiv_2003_11950.HNCategoryData.hnPolygon_le_biprod`,
  `Papers.arxiv_2003_11950.HNCategoryData.hnPolygon_biprod_of_slopes_ge`: upper bound on the HN
  polygon of the middle term of a short strict exact sequence by the biproduct HN polygon, and
  concatenation of HN polygons under slope ordering `(7.6)`.

## Source correspondence

Corresponds to `HN.tex` (`arXiv:2003.11950v1`), Section 7:

- `(7.4)`: `SemistableFiltration`, `semistableFiltrationPolygon`.
- `(7.5)`: `HNCategoryData.hnPolygon_le_semistableFiltrationPolygon`,
  `semistableFiltrationPolygon_objRank`.
- `(7.6)`: `HNCategoryData.hnPolygon_le_biprod` (`(7.6)(a)`),
  `HNCategoryData.hnPolygon_biprod_of_slopes_ge` (`(7.6)(b)`).
-/

@[expose] public section

namespace Papers.arxiv_2003_11950

open CategoryTheory CategoryTheory.Limits TauCeti

noncomputable section

/-! ### Sections 7.4–7.5: Semistable filtrations and majorization of the HN polygon -/

section SemistableFiltrations

variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {E : ExactStructure C} {D : Type*} [Category D] [Abelian D] {F : C ⥤ D}
  [F.Additive] [F.Faithful] {V : Type*} [AddCommGroup V] [LinearOrder V]
  [IsOrderedAddMonoid V]

/-- `(7.4)`: a *semistable filtration* of `X : C` is a strict filtration
`0 = F_0 < F_1 < ⋯ < F_M = X` whose successive graded quotients `Gr_i` are semistable. -/
structure SemistableFiltration (H : HNCategoryData E D F V) (X : C) extends
    StrictFiltration E X where
  /-- Chosen graded pieces `Gr_i` (`0 ≤ i < length`) representing `F_{i+1} / F_i`. -/
  graded : Fin length → C
  /-- Conflation `0 → F_i → F_{i+1} → Gr_i → 0` for each step `i`. -/
  graded_conflation :
    ∀ i : Fin length, ∃ (incl : ((step i.castSucc).1 : C) ⟶ ((step i.succ).1 : C))
      (proj : ((step i.succ).1 : C) ⟶ graded i) (zero : incl ≫ proj = 0),
      incl ≫ (step i.succ).1.arrow = (step i.castSucc).1.arrow ∧
        E.Conflation (ShortComplex.mk incl proj zero)
  /-- Each graded piece `Gr_i` is semistable. -/
  graded_semistable : ∀ i : Fin length, IsSemistable H (graded i)

/-- Every Harder–Narasimhan filtration is in particular a semistable filtration. -/
def HNFiltration.toSemistableFiltration {H : HNCategoryData E D F V} {X : C}
    (filt : HNFiltration H X) : SemistableFiltration H X where
  toStrictFiltration := filt.toStrictFiltration
  graded := filt.graded
  graded_conflation := filt.graded_conflation
  graded_semistable := filt.graded_semistable

/-- Unsorted list of `(rk(Gr_i), μ(Gr_i))` pairs of a semistable filtration. -/
def semistablePairs (H : HNCategoryData E D F V) {X : C} (filt : SemistableFiltration H X) :
    List (ℕ × SlopeSpace V) :=
  List.ofFn fun j : Fin filt.length ↦ (H.objRank (filt.graded j), H.slope (filt.graded j))

/-- Sorted list of `(rk(Gr_i), μ(Gr_i))` pairs in nonincreasing order of slope `(7.4)`. -/
def sortedSemistablePairs (H : HNCategoryData E D F V) {X : C}
    (filt : SemistableFiltration H X) : List (ℕ × SlopeSpace V) :=
  (semistablePairs H filt).mergeSort (fun p q ↦ decide (q.2 ≤ p.2))

theorem sortedSemistablePairs_length (H : HNCategoryData E D F V) {X : C}
    (filt : SemistableFiltration H X) :
    (sortedSemistablePairs H filt).length = filt.length := by
  dsimp [sortedSemistablePairs, semistablePairs]; rw [List.length_mergeSort, List.length_ofFn]

/-- Segment widths of a semistable filtration after sorting slopes in nonincreasing order. -/
def sortedWidths (H : HNCategoryData E D F V) {X : C} (filt : SemistableFiltration H X) :
    Fin filt.length → ℕ :=
  fun i ↦ ((sortedSemistablePairs H filt)[i.1]'(by rw [sortedSemistablePairs_length]; exact i.2)).1

/-- Segment slopes of a semistable filtration after sorting in nonincreasing order. -/
def sortedSlopes (H : HNCategoryData E D F V) {X : C} (filt : SemistableFiltration H X) :
    Fin filt.length → SlopeSpace V :=
  fun i ↦ ((sortedSemistablePairs H filt)[i.1]'(by rw [sortedSemistablePairs_length]; exact i.2)).2

theorem antitone_sortedSlopes (H : HNCategoryData E D F V) {X : C}
    (filt : SemistableFiltration H X) :
    Antitone (sortedSlopes H filt) := by
  let r : ℕ × SlopeSpace V → ℕ × SlopeSpace V → Bool := fun p q ↦ decide (q.2 ≤ p.2)
  have hpair : (sortedSemistablePairs H filt).Pairwise (fun p q ↦ r p q = true) :=
    List.pairwise_mergeSort
      (fun a b c hab hbc ↦ decide_eq_true ((of_decide_eq_true hbc).trans (of_decide_eq_true hab)))
      (fun a b ↦ by
        rcases le_total b.2 a.2 with h | h
        · simp [decide_eq_true h]
        · simp [decide_eq_true h]) _
  intro i j hij; rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact of_decide_eq_true (List.Pairwise.rel_get_of_lt hpair (Fin.mk_lt_mk.mp hlt))

private lemma exists_fin_equiv_of_perm {α : Type*} :
    ∀ {l₁ l₂ : List α}, l₁.Perm l₂ →
      ∃ σ : Fin l₁.length ≃ Fin l₂.length, ∀ i : Fin l₁.length, l₁[i.1] = l₂[(σ i).1]
  | [], [], .nil => ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  | _ :: l₁, _ :: l₂, .cons x hp => by
    obtain ⟨σ, hσ⟩ := exists_fin_equiv_of_perm hp
    let e : Fin (x :: l₁).length ≃ Fin (x :: l₂).length :=
      { toFun := Fin.cases 0 (fun j ↦ (σ j).succ)
        invFun := Fin.cases 0 (fun j ↦ (σ.symm j).succ)
        left_inv := fun i ↦ by cases i using Fin.cases <;> simp
        right_inv := fun i ↦ by cases i using Fin.cases <;> simp }
    exact ⟨e, fun i ↦ by cases i using Fin.cases with | zero => rfl | succ j => exact hσ j⟩
  | _ :: _ :: l, _ :: _ :: _, .swap x y _ => by
    let f : Fin (y :: x :: l).length → Fin (x :: y :: l).length :=
      Fin.cases ⟨1, by simp⟩ (Fin.cases 0 (fun k ↦ k.succ.succ))
    have hinv : ∀ i : Fin (y :: x :: l).length, f (f i) = i := fun i ↦ by
      cases i using Fin.cases with | zero => rfl | succ j => cases j using Fin.cases <;> rfl
    exact ⟨⟨f, f, hinv, hinv⟩, fun i ↦ by
      cases i using Fin.cases with | zero => rfl | succ j => cases j using Fin.cases <;> rfl⟩
  | l₁, l₃, .trans h1 h2 => by
    obtain ⟨σ₁, hσ₁⟩ := exists_fin_equiv_of_perm h1
    obtain ⟨σ₂, hσ₂⟩ := exists_fin_equiv_of_perm h2
    exact ⟨σ₁.trans σ₂, fun i ↦ (hσ₁ i).trans (hσ₂ (σ₁ i))⟩

private lemma exists_sorting_equiv (H : HNCategoryData E D F V) {X : C}
    (filt : SemistableFiltration H X) :
    ∃ σ : Fin filt.length ≃ Fin filt.length,
      ∀ i : Fin filt.length,
        sortedWidths H filt i = H.objRank (filt.graded (σ i)) ∧
          sortedSlopes H filt i = H.slope (filt.graded (σ i)) := by
  obtain ⟨σ₀, hσ₀⟩ := exists_fin_equiv_of_perm (List.mergeSort_perm (semistablePairs H filt) _)
  let e₁ : Fin filt.length ≃ Fin (sortedSemistablePairs H filt).length :=
    finCongr (sortedSemistablePairs_length H filt).symm
  let e₂ : Fin (semistablePairs H filt).length ≃ Fin filt.length :=
    finCongr (by dsimp [semistablePairs]; rw [List.length_ofFn])
  let σ : Fin filt.length ≃ Fin filt.length := (e₁.trans σ₀).trans e₂
  refine ⟨σ, fun i ↦ ?_⟩
  have hpair :
      (sortedSemistablePairs H filt)[i.1]'(by rw [sortedSemistablePairs_length]; exact i.2) =
        (H.objRank (filt.graded (σ i)), H.slope (filt.graded (σ i))) :=
    (hσ₀ (e₁ i)).trans (List.getElem_ofFn _)
  exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩

/-- `(7.4)`: the polygon `P(F_•)` associated to a semistable filtration `F_•` by sorting its
graded slopes in nonincreasing order. -/
def semistableFiltrationPolygon (H : HNCategoryData E D F V) {X : C}
    (filt : SemistableFiltration H X) : ℚ → SlopeSpace V :=
  evalConcavePolygon (sortedWidths H filt) (sortedSlopes H filt)

@[simp] theorem semistableFiltrationPolygon_zero (H : HNCategoryData E D F V) {X : C}
    (filt : SemistableFiltration H X) :
    semistableFiltrationPolygon H filt 0 = 0 := evalConcavePolygon_zero _ _

theorem totalWidth_sortedWidths (H : HNCategoryData E D F V) {X : C}
    (filt : SemistableFiltration H X) :
    totalWidth (sortedWidths H filt) = H.objRank X := by
  obtain ⟨σ, hσ⟩ := exists_sorting_equiv H filt; rw [totalWidth_def]
  rw [Finset.sum_congr rfl (fun i _ ↦ (hσ i).1),
    Equiv.sum_comp σ (fun j ↦ H.objRank (filt.graded j)),
    ← H.objRank_eq_sum_graded filt.toStrictFiltration filt.graded filt.graded_conflation]

/-- Proposition `(7.5)` (endpoint coincidence): `P(F_•)(rk(X)) = deg(X)`. -/
theorem semistableFiltrationPolygon_objRank (H : HNCategoryData E D F V) {X : C}
    (filt : SemistableFiltration H X) :
    semistableFiltrationPolygon H filt (H.objRank X : ℚ) = SlopeSpace.ofVal V (H.deg X) := by
  rw [← totalWidth_sortedWidths H filt, semistableFiltrationPolygon, evalConcavePolygon_totalWidth]
  obtain ⟨σ, hσ⟩ := exists_sorting_equiv H filt
  rw [Finset.sum_congr rfl (fun i _ ↦ by rw [(hσ i).1, (hσ i).2]),
    Equiv.sum_comp σ (fun j ↦ (H.objRank (filt.graded j) : ℚ) • H.slope (filt.graded j))]
  by_cases hX : IsZero X
  · have hlen0 : filt.length = 0 := by
      by_contra hne; obtain ⟨k, _⟩ := Nat.exists_eq_succ_of_ne_zero hne
      have hne_gr := H.not_isZero_graded filt.toStrictFiltration filt.graded
        filt.graded_conflation ⟨0, by omega⟩
      have hrk_sum := H.objRank_eq_sum_graded filt.toStrictFiltration filt.graded
        filt.graded_conflation
      have hrk_X0 := H.objRank_zero_of_isZero hX
      have hrk_pos := H.objRank_pos hne_gr
      have hle_sum : H.objRank (filt.graded ⟨0, by omega⟩) ≤
          ∑ i : Fin filt.length, H.objRank (filt.graded i) :=
        Finset.single_le_sum (f := fun i : Fin filt.length ↦ H.objRank (filt.graded i))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin filt.length))
      omega
    have hemp : IsEmpty (Fin filt.length) := by rw [hlen0]; exact Fin.isEmpty
    rw [Finset.sum_eq_zero (fun i _ ↦ (hemp.false i).elim),
      H.deg_zero_of_isZero hX, SlopeSpace.ofVal_zero]
  · rw [← H.slope_eq_sum_graded_smul filt.toStrictFiltration filt.graded filt.graded_conflation hX,
      H.objRank_smul_slope hX]

theorem isConcaveOnRatIcc_semistableFiltrationPolygon (H : HNCategoryData E D F V) {X : C}
    (filt : SemistableFiltration H X) :
    IsConcaveOnRatIcc 0 (H.objRank X : ℚ) (semistableFiltrationPolygon H filt) := by
  rw [← totalWidth_sortedWidths H filt, semistableFiltrationPolygon]
  exact isConcaveOnRatIcc_evalConcavePolygon _ _ (antitone_sortedSlopes H filt)

private theorem semistableFiltrationPolygon_eq_of_antitone (H : HNCategoryData E D F V) {X : C}
    (filt : SemistableFiltration H X)
    (hanti : Antitone (fun i : Fin filt.length ↦ H.slope (filt.graded i)))
    {x : ℚ} (hx : x ∈ ratIcc 0 (H.objRank X : ℚ)) :
    semistableFiltrationPolygon H filt x =
      evalConcavePolygon (fun i ↦ H.objRank (filt.graded i))
        (fun i ↦ H.slope (filt.graded i)) x := by
  let w : Fin filt.length → ℕ := fun i ↦ H.objRank (filt.graded i)
  let μ : Fin filt.length → SlopeSpace V := fun i ↦ H.slope (filt.graded i)
  have hx_w : x ∈ ratIcc 0 (totalWidth w : ℚ) := by
    rw [totalWidth_def]; dsimp [w]
    rwa [← H.objRank_eq_sum_graded filt.toStrictFiltration filt.graded filt.graded_conflation]
  have hx_s : x ∈ ratIcc 0 (totalWidth (sortedWidths H filt) : ℚ) := by
    rw [totalWidth_sortedWidths]; exact hx
  obtain ⟨σ, hσ⟩ := exists_sorting_equiv H filt
  refine le_antisymm ?_ ?_
  · let c : Fin filt.length → ℚ := fun i ↦
      max (0 : ℚ) (min (x - (cumWidth (sortedWidths H filt) i.1 : ℚ)) (sortedWidths H filt i : ℚ))
    have hgr := weighted_sum_le_evalConcavePolygon w μ hanti (fun j ↦ c (σ.symm j))
      (fun _ ↦ le_max_left _ _) (fun j ↦ by
        dsimp [c, w]; have h := (hσ (σ.symm j)).1; rw [Equiv.apply_symm_apply] at h; rw [h]
        exact max_le (Nat.cast_nonneg _) (min_le_right _ _))
    have hsum_c : ∑ j : Fin filt.length, c (σ.symm j) = x := by
      rw [Equiv.sum_comp σ.symm c]; exact sum_overlap_eq_self (sortedWidths H filt) hx_s
    rw [hsum_c] at hgr
    calc semistableFiltrationPolygon H filt x = ∑ i, c i • sortedSlopes H filt i := rfl
      _ = ∑ j, c (σ.symm j) • μ j := by
          rw [← Equiv.sum_comp σ (fun j ↦ c (σ.symm j) • μ j)]
          exact Finset.sum_congr rfl fun i _ ↦ by
            dsimp [μ]; rw [Equiv.symm_apply_apply, (hσ i).2]
      _ ≤ evalConcavePolygon w μ x := hgr
  · let c : Fin filt.length → ℚ := fun j ↦
      max (0 : ℚ) (min (x - (cumWidth w j.1 : ℚ)) (w j : ℚ))
    have hgr := weighted_sum_le_evalConcavePolygon (sortedWidths H filt) (sortedSlopes H filt)
      (antitone_sortedSlopes H filt) (fun i ↦ c (σ i)) (fun _ ↦ le_max_left _ _) (fun i ↦ by
        dsimp [c, w]; rw [(hσ i).1]; exact max_le (Nat.cast_nonneg _) (min_le_right _ _))
    rw [Equiv.sum_comp σ c, sum_overlap_eq_self w hx_w] at hgr
    calc evalConcavePolygon w μ x = ∑ j, c j • μ j := rfl
      _ = ∑ i, c (σ i) • sortedSlopes H filt i := by
          rw [← Equiv.sum_comp σ (fun j ↦ c j • μ j)]
          exact Finset.sum_congr rfl fun i _ ↦ by dsimp [μ]; rw [(hσ i).2]
      _ ≤ semistableFiltrationPolygon H filt x := hgr

private lemma intersection_quotient_bound (H : HNCategoryData E D F V) {X : C}
    (filt : SemistableFiltration H X) (Y : StrictSubobject E X) (j : Fin filt.length) :
    let A := H.infSubobj (filt.step j.castSucc).1 Y.1
    let B := H.infSubobj (filt.step j.succ).1 Y.1
    H.objRank (B : C) - H.objRank (A : C) ≤ H.objRank (filt.graded j) ∧
      SlopeSpace.ofVal V (H.deg (B : C)) - SlopeSpace.ofVal V (H.deg (A : C)) ≤
        ((H.objRank (B : C) - H.objRank (A : C) : ℕ) : ℚ) • H.slope (filt.graded j) := by
  intro A B
  have hAB : A ≤ B := H.le_infSubobj
    ((H.infSubobj_le_left _ _).trans (StrictMono.monotone filt.strictMono (Fin.castSucc_le_succ j)))
    (H.infSubobj_le_right _ _)
  let sA : StrictSubobject E X := ⟨A, H.isStrictSubobject_inf (filt.step j.castSucc).2 Y.2⟩
  let sB : StrictSubobject E X := ⟨B, H.isStrictSubobject_inf (filt.step j.succ).2 Y.2⟩
  let Q := H.quotStrictSubobj sA sB hAB
  obtain ⟨pQ, hzQ, hconfQ, _⟩ := H.quotStrictSubobj_conflation sA sB hAB
  obtain ⟨incl, proj, zero, hincl, hconfF⟩ := filt.graded_conflation j
  have hBA_comp : Subobject.ofLE A B hAB ≫
      (Subobject.ofLE B (filt.step j.succ).1 (H.infSubobj_le_left _ _) ≫ proj) = 0 := by
    rw [← Category.assoc]
    have hcomp : Subobject.ofLE A B hAB ≫
        Subobject.ofLE B (filt.step j.succ).1 (H.infSubobj_le_left _ _) =
        Subobject.ofLE A (filt.step j.castSucc).1 (H.infSubobj_le_left _ _) ≫ incl := by
      apply (cancel_mono (filt.step j.succ).1.arrow).mp
      rw [Category.assoc, Subobject.ofLE_arrow, Subobject.ofLE_arrow, Category.assoc, hincl,
        Subobject.ofLE_arrow]
    rw [hcomp, Category.assoc, zero, comp_zero]
  have hpairQ := E.isKernelCokernelPair _ hconfQ
  let ψ : (Q.1 : C) ⟶ filt.graded j := hpairQ.desc
    (Subobject.ofLE B (filt.step j.succ).1 (H.infSubobj_le_left _ _) ≫ proj) hBA_comp
  have hψ := hpairQ.g_desc
    (Subobject.ofLE B (filt.step j.succ).1 (H.infSubobj_le_left _ _) ≫ proj) hBA_comp
  have hψ_mono : Mono ψ := by
    apply mono_of_mono_map F
    have hscQ := (ExactStructure.abelian_conflation _).mp (H.exact_F.map_conflation hconfQ)
    have hscF := (ExactStructure.abelian_conflation _).mp (H.exact_F.map_conflation hconfF)
    rw [Preadditive.mono_iff_cancel_zero]; intro Z g hg
    have hepi_pQ : Epi (F.map pQ) := (IsKernelCokernelPair.of_shortExact hscQ).epi_g
    let h_desc : F.obj (B : C) ⊞ Z ⟶ F.obj (Q.1 : C) := biprod.desc (F.map pQ) (-g)
    have hepi_desc : Epi h_desc := epi_of_epi_fac (biprod.inl_desc (F.map pQ) (-g))
    let k : kernel h_desc ⟶ F.obj (B : C) ⊞ Z := kernel.ι h_desc
    let w : kernel h_desc ⟶ F.obj (B : C) := k ≫ biprod.fst
    let w' : kernel h_desc ⟶ Z := k ≫ biprod.snd
    have hsq : w ≫ F.map pQ = w' ≫ g := by
      have hk0 : k ≫ h_desc = 0 := kernel.condition h_desc
      have hexp : k ≫ h_desc = w ≫ F.map pQ - w' ≫ g := by
        calc k ≫ h_desc
            = k ≫ biprod.desc (F.map pQ) (-g) := rfl
          _ = k ≫ (biprod.fst ≫ F.map pQ + biprod.snd ≫ (-g)) := by rw [biprod.desc_eq]
          _ = (k ≫ biprod.fst) ≫ F.map pQ - (k ≫ biprod.snd) ≫ g := by
            rw [Preadditive.comp_add, Preadditive.comp_neg, Preadditive.comp_neg,
              ← Category.assoc, ← Category.assoc, ← sub_eq_add_neg]
      exact sub_eq_zero.mp (hexp ▸ hk0)
    have hepi_w' : Epi w' := by
      refine (Preadditive.epi_iff_cancel_zero w').mpr fun W q hq ↦ ?_
      have hfac : k ≫ biprod.desc (0 : F.obj (B : C) ⟶ W) q = 0 := by
        calc k ≫ biprod.desc 0 q = k ≫ (biprod.fst ≫ 0 + biprod.snd ≫ q) := by rw [biprod.desc_eq]
          _ = 0 := by dsimp [w'] at hq; rw [Preadditive.comp_add, comp_zero, comp_zero, zero_add,
              ← Category.assoc, hq]
      let cokerIso := Abelian.epiIsCokernelOfKernel
        (KernelFork.ofι k (kernel.condition h_desc))
        (kernelIsKernel h_desc)
      obtain ⟨u, hu⟩ := CokernelCofork.IsColimit.desc' cokerIso (biprod.desc 0 q) hfac
      change h_desc ≫ u = biprod.desc 0 q at hu
      have hu0 : u = 0 := (cancel_epi (F.map pQ)).mp (by
        rw [comp_zero, ← biprod.inl_desc (F.map pQ) (-g), Category.assoc, hu, biprod.inl_desc])
      calc q = biprod.inr ≫ biprod.desc 0 q := (biprod.inr_desc 0 q).symm
        _ = biprod.inr ≫ h_desc ≫ u := by rw [hu]
        _ = 0 := by rw [hu0, comp_zero]; exact comp_zero
    apply (cancel_epi w').mp; rw [comp_zero]
    have hw_zero : (w ≫ F.map (Subobject.ofLE B (filt.step j.succ).1 (H.infSubobj_le_left _ _))) ≫
        F.map proj = 0 := by
      rw [Category.assoc, ← F.map_comp, ← hψ, F.map_comp, ← Category.assoc, hsq, Category.assoc,
        hg, comp_zero]
    have hpairFF := IsKernelCokernelPair.of_shortExact hscF
    let liftF := hpairFF.lift
      (w ≫ F.map (Subobject.ofLE B (filt.step j.succ).1 (H.infSubobj_le_left _ _))) hw_zero
    have hliftF : liftF ≫ F.map incl =
        w ≫ F.map (Subobject.ofLE B (filt.step j.succ).1 (H.infSubobj_le_left _ _)) :=
      hpairFF.lift_f
        (w ≫ F.map (Subobject.ofLE B (filt.step j.succ).1 (H.infSubobj_le_left _ _))) hw_zero
    let wY : kernel h_desc ⟶ F.obj (Y.1 : C) :=
      w ≫ F.map (Subobject.ofLE B Y.1 (H.infSubobj_le_right _ _))
    let mA : kernel h_desc ⟶ F.obj (((filt.step j.castSucc).1 : C) ⊞ (Y.1 : C)) :=
      liftF ≫ F.map biprod.inl - wY ≫ F.map biprod.inr
    have hcomp_φA : mA ≫ F.map (biprod.desc (filt.step j.castSucc).1.arrow Y.1.arrow) = 0 := by
      have h1 : liftF ≫ F.map (filt.step j.castSucc).1.arrow = w ≫ F.map B.arrow := by
        rw [← hincl, F.map_comp, ← Category.assoc, hliftF, Category.assoc, ← F.map_comp,
          Subobject.ofLE_arrow]
      have h2 : wY ≫ F.map Y.1.arrow = w ≫ F.map B.arrow := by
        dsimp [wY]; rw [Category.assoc, ← F.map_comp, Subobject.ofLE_arrow]
      dsimp [mA]; rw [Preadditive.sub_comp, Category.assoc, Category.assoc, ← F.map_comp,
        ← F.map_comp, biprod.inl_desc, biprod.inr_desc, h1, h2, sub_self]
    have hcomp_sup : mA ≫ F.map (biprod.desc
        ((filt.step j.castSucc).1.ofLE (H.supSubobj (filt.step j.castSucc).1 Y.1)
          (H.le_supSubobj_left _ _))
        (Y.1.ofLE (H.supSubobj (filt.step j.castSucc).1 Y.1) (H.le_supSubobj_right _ _))) =
        0 := by
      have : Mono (F.map (H.supSubobj (filt.step j.castSucc).1 Y.1).arrow) :=
        H.mono_map_of_mono _
      apply (cancel_mono (F.map (H.supSubobj (filt.step j.castSucc).1 Y.1).arrow)).mp
      rw [Category.assoc, ← F.map_comp, zero_comp]
      have hfac_sup : biprod.desc
            ((filt.step j.castSucc).1.ofLE (H.supSubobj (filt.step j.castSucc).1 Y.1)
              (H.le_supSubobj_left _ _))
            (Y.1.ofLE (H.supSubobj (filt.step j.castSucc).1 Y.1) (H.le_supSubobj_right _ _)) ≫
          (H.supSubobj (filt.step j.castSucc).1 Y.1).arrow =
          biprod.desc (filt.step j.castSucc).1.arrow Y.1.arrow := by
        apply biprod.hom_ext' <;> simp
      rw [hfac_sup]; exact hcomp_φA
    have hscA := (ExactStructure.abelian_conflation _).mp
      (H.exact_F.map_conflation (H.conflation_inf_biprod_sup (filt.step j.castSucc).1 Y.1))
    let liftA := (IsKernelCokernelPair.of_shortExact hscA).lift mA hcomp_sup
    have hliftA : liftA ≫ F.map (Subobject.ofLE A B hAB) = w := by
      have hfst := congrArg (· ≫ F.map biprod.fst)
        ((IsKernelCokernelPair.of_shortExact hscA).lift_f mA hcomp_sup)
      dsimp at hfst
      have hmap_fst : F.map (biprod.lift
          (Subobject.ofLE A (filt.step j.castSucc).1 (H.infSubobj_le_left _ _))
          (-Subobject.ofLE A Y.1 (H.infSubobj_le_right _ _))) ≫ F.map biprod.fst =
          F.map (Subobject.ofLE A (filt.step j.castSucc).1 (H.infSubobj_le_left _ _)) := by
        rw [← F.map_comp, biprod.lift_fst]
      have hmA_fst : mA ≫ F.map biprod.fst = liftF := by
        dsimp [mA]; rw [Preadditive.sub_comp, Category.assoc, Category.assoc, ← F.map_comp,
          ← F.map_comp, biprod.inl_fst, biprod.inr_fst, F.map_id, F.map_zero, Category.comp_id,
          comp_zero, sub_zero]
      rw [Category.assoc, hmap_fst, hmA_fst] at hfst
      have : Mono (F.map B.arrow) := H.mono_map_of_mono B.arrow
      apply (cancel_mono (F.map B.arrow)).mp
      rw [Category.assoc, ← F.map_comp, Subobject.ofLE_arrow, ← Subobject.ofLE_arrow
        (H.infSubobj_le_left (filt.step j.castSucc).1 Y.1), F.map_comp, ← Category.assoc, hfst,
        ← hincl, F.map_comp, ← Category.assoc, hliftF, Category.assoc, ← F.map_comp,
        Subobject.ofLE_arrow]
    rw [← hsq, ← hliftA, Category.assoc, ← F.map_comp, hzQ, F.map_zero, comp_zero]
  have hrkQ_eq := H.objRank_add_of_conflation hconfQ; dsimp only at hrkQ_eq
  change H.objRank (B : C) = H.objRank (A : C) + H.objRank (Q.1 : C) at hrkQ_eq
  have hdegQ_eq := H.deg_add_of_conflation hconfQ; dsimp only at hdegQ_eq
  let hQ_sub : Subobject (filt.graded j) := Subobject.mk ψ
  have hQ_iso : (Q.1 : C) ≅ (hQ_sub : C) := (Subobject.underlyingIso ψ).symm
  have hrkQ_le : H.objRank (Q.1 : C) ≤ H.objRank (filt.graded j) := by
    rw [H.objRank_def, H.rk_of_iso (F.mapIso hQ_iso), ← H.objRank_def]
    exact subobj_objRank_le H hQ_sub
  refine ⟨by omega, ?_⟩
  rw [show H.objRank (B : C) - H.objRank (A : C) = H.objRank (Q.1 : C) by omega,
    hdegQ_eq, SlopeSpace.ofVal_add, add_sub_cancel_left]
  by_cases hQ0 : IsZero (Q.1 : C)
  · rw [H.deg_zero_of_isZero hQ0, H.objRank_zero_of_isZero hQ0, SlopeSpace.ofVal_zero,
      Nat.cast_zero, zero_smul]
  · rw [← H.objRank_smul_slope hQ0]
    refine smul_le_smul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [H.slope_of_iso hQ_iso]
    exact H.slope_le_of_isSemistable (filt.graded_semistable j) hQ_sub
      (fun h0 ↦ hQ0 (IsZero.of_iso ((HNCategoryData.isZero_coe_iff_eq_bot hQ_sub).mpr h0) hQ_iso))

private lemma telescoping_filter_lt {M : Type*} [AddCommGroup M] {k : ℕ} (g : ℕ → M) :
    ∀ n ≤ k, ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 < n), (g (j.1 + 1) - g j.1) =
      g n - g 0
  | 0, _ => by simp
  | n + 1, hn => by
    rw [filter_lt_succ hn, Finset.sum_insert (by simp),
      telescoping_filter_lt g n (Nat.le_of_succ_le hn)]; abel

/-- Proposition `(7.5)`: for any semistable filtration `F_•` of a nonzero object `X`,
`HN(X)(x) ≤ P(F_•)(x)` for all `x ∈ [0, rk(X)]_ℚ`, with equality at `x = rk(X)`. -/
theorem HNCategoryData.hnPolygon_le_semistableFiltrationPolygon (H : HNCategoryData E D F V)
    {X : C} (hX : ¬ IsZero X) (filt : SemistableFiltration H X)
    {x : ℚ} (hx : x ∈ ratIcc 0 (H.objRank X : ℚ)) :
    H.hnPolygon hX x ≤ semistableFiltrationPolygon H filt x := by
  have hstep_le : ∀ (Y : StrictSubobject E X),
      SlopeSpace.ofVal V (H.deg (Y.1 : C)) ≤
        semistableFiltrationPolygon H filt (H.objRank (Y.1 : C) : ℚ) := by
    intro Y
    let d : Fin filt.length → ℕ := fun j ↦
      H.objRank (H.infSubobj (filt.step j.succ).1 Y.1 : C) -
        H.objRank (H.infSubobj (filt.step j.castSucc).1 Y.1 : C)
    have htop_inf : H.infSubobj (filt.step (Fin.last filt.length)).1 Y.1 = Y.1 :=
      le_antisymm (H.infSubobj_le_right _ _) (H.le_infSubobj (filt.step_last ▸ le_top) le_rfl)
    have hfilt_all : Finset.univ.filter (fun j : Fin filt.length ↦ j.1 < filt.length) =
        Finset.univ := by ext j; simp
    have hd_sum : ∑ j : Fin filt.length, d j = H.objRank (Y.1 : C) := by
      have htele : ∀ k (hk : k ≤ filt.length),
          ∑ j ∈ Finset.univ.filter (fun j : Fin filt.length ↦ j.1 < k), d j =
            H.objRank (H.infSubobj (filt.step ⟨k, Nat.lt_succ_of_le hk⟩).1 Y.1 : C) := by
        intro k
        induction k with
        | zero =>
          intro hk
          simp only [Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty]
          have hbot : H.infSubobj (filt.step ⟨0, Nat.lt_succ_of_le hk⟩).1 Y.1 = ⊥ :=
            le_bot_iff.mp ((H.infSubobj_le_left _ _).trans filt.step_zero.le)
          exact (H.objRank_zero_of_isZero ((HNCategoryData.isZero_coe_iff_eq_bot _).mpr hbot)).symm
        | succ k ih =>
          intro hk
          rw [filter_lt_succ hk, Finset.sum_insert (by simp), ih (Nat.le_of_succ_le hk)]
          dsimp [d]
          have hAB : H.infSubobj (filt.step (⟨k, hk⟩ : Fin filt.length).castSucc).1 Y.1 ≤
              H.infSubobj (filt.step (⟨k, hk⟩ : Fin filt.length).succ).1 Y.1 :=
            H.le_infSubobj ((H.infSubobj_le_left _ _).trans
              (StrictMono.monotone filt.strictMono (Fin.castSucc_le_succ ⟨k, hk⟩)))
              (H.infSubobj_le_right _ _)
          obtain ⟨_, _, _, hconf⟩ := (ConflationClass.isInflation_iff E.toConflationClass _).mp
            (H.isInflation_ofLE_of_isStrictSubobject hAB
              (H.isStrictSubobject_inf (filt.step (⟨k, hk⟩ : Fin filt.length).castSucc).2 Y.2))
          have hadd := H.objRank_add_of_conflation hconf; dsimp only at hadd
          change H.objRank (H.infSubobj (filt.step ⟨k + 1, Nat.lt_succ_of_le hk⟩).1 Y.1 : C) =
            H.objRank (H.infSubobj (filt.step ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩).1
              Y.1 : C) + H.objRank _ at hadd
          omega
      have hfull := htele filt.length le_rfl
      rw [hfilt_all, show (⟨filt.length, Nat.lt_succ_of_le le_rfl⟩ : Fin (filt.length + 1)) =
        Fin.last filt.length from rfl, htop_inf] at hfull
      exact hfull
    have hdeg_sum : ∑ j : Fin filt.length,
        (SlopeSpace.ofVal V (H.deg (H.infSubobj (filt.step j.succ).1 Y.1 : C)) -
          SlopeSpace.ofVal V (H.deg (H.infSubobj (filt.step j.castSucc).1 Y.1 : C))) =
        SlopeSpace.ofVal V (H.deg (Y.1 : C)) := by
      let g : ℕ → SlopeSpace V := fun n ↦
        if hn : n ≤ filt.length then
          SlopeSpace.ofVal V (H.deg (H.infSubobj (filt.step ⟨n, Nat.lt_succ_of_le hn⟩).1 Y.1 : C))
        else 0
      have htele := telescoping_filter_lt g filt.length le_rfl
      rw [hfilt_all] at htele
      have hcongr : ∑ j : Fin filt.length, (g (j.1 + 1) - g j.1) =
          ∑ j : Fin filt.length,
            (SlopeSpace.ofVal V (H.deg (H.infSubobj (filt.step j.succ).1 Y.1 : C)) -
              SlopeSpace.ofVal V (H.deg (H.infSubobj (filt.step j.castSucc).1 Y.1 : C))) :=
        Finset.sum_congr rfl fun j _ ↦ by
          dsimp [g]; simp only [Nat.succ_le_of_lt j.2, Nat.le_of_lt j.2, ↓reduceDIte]; rfl
      rw [← hcongr, htele]; dsimp [g]; simp only [le_rfl, ↓reduceDIte]
      have hbot : H.infSubobj (filt.step 0).1 Y.1 = ⊥ :=
        le_bot_iff.mp ((H.infSubobj_le_left _ _).trans filt.step_zero.le)
      rw [H.deg_zero_of_isZero ((HNCategoryData.isZero_coe_iff_eq_bot _).mpr hbot),
        SlopeSpace.ofVal_zero, sub_zero, show (⟨filt.length, Nat.lt_succ_self _⟩ :
          Fin (filt.length + 1)) = Fin.last filt.length by rfl, htop_inf]
    obtain ⟨σ, hσ⟩ := exists_sorting_equiv H filt
    have hgreed := weighted_sum_le_evalConcavePolygon (sortedWidths H filt) (sortedSlopes H filt)
      (antitone_sortedSlopes H filt) (fun i ↦ (d (σ i) : ℚ)) (fun _ ↦ Nat.cast_nonneg _)
      (fun i ↦ by rw [(hσ i).1]; exact_mod_cast (intersection_quotient_bound H filt Y (σ i)).1)
    rw [← Nat.cast_sum, Equiv.sum_comp σ d, hd_sum] at hgreed
    calc SlopeSpace.ofVal V (H.deg (Y.1 : C))
        = ∑ j : Fin filt.length,
            (SlopeSpace.ofVal V (H.deg (H.infSubobj (filt.step j.succ).1 Y.1 : C)) -
              SlopeSpace.ofVal V (H.deg (H.infSubobj (filt.step j.castSucc).1 Y.1 : C))) :=
          hdeg_sum.symm
      _ ≤ ∑ j : Fin filt.length, (d j : ℚ) • H.slope (filt.graded j) :=
          Finset.sum_le_sum fun j _ ↦ (intersection_quotient_bound H filt Y j).2
      _ = ∑ i : Fin filt.length, (d (σ i) : ℚ) • sortedSlopes H filt i := by
          rw [← Equiv.sum_comp σ (fun j ↦ (d j : ℚ) • H.slope (filt.graded j))]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [(hσ i).2]
      _ ≤ semistableFiltrationPolygon H filt (H.objRank (Y.1 : C) : ℚ) := hgreed
  obtain ⟨i, t, ht0, ht1, hcomb_x, hcomb_y⟩ := H.hnPolygon_eq_convex_comb_steps hX hx
  let hnFilt := H.hnFiltration hX
  have hX_rk_mem : ∀ k : Fin (hnFilt.length + 1),
      (H.objRank ((hnFilt.step k).1 : C) : ℚ) ∈ ratIcc 0 (H.objRank X : ℚ) := fun k ↦
    ⟨Nat.cast_nonneg _, by exact_mod_cast subobj_objRank_le H (hnFilt.step k).1⟩
  rw [← hcomb_y, ← hcomb_x]
  exact (add_le_add (smul_le_smul_of_nonneg_left (hstep_le (hnFilt.step i.castSucc))
      (sub_nonneg.mpr ht1))
    (smul_le_smul_of_nonneg_left (hstep_le (hnFilt.step i.succ)) ht0)).trans
    ((isConcaveOnRatIcc_semistableFiltrationPolygon H filt)
      (hX_rk_mem i.castSucc) (hX_rk_mem i.succ) ht0 ht1)

end SemistableFiltrations

/-! ### Proposition (7.6): Short strict exact sequences and biproducts -/

section ShortExactPolygons

variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {E : ExactStructure C} {D : Type*} [Category D] [Abelian D] {F : C ⥤ D}
  [F.Additive] [F.Faithful] {V : Type*} [AddCommGroup V] [LinearOrder V]
  [IsOrderedAddMonoid V]

private lemma biprod_subobject_exists (H : HNCategoryData E D F V) {X' X'' : C}
    (Z₁ : Subobject X') (Z₃ : Subobject X'') :
    ∃ W : Subobject (X' ⊞ X''),
      H.objRank (W : C) = H.objRank (Z₁ : C) + H.objRank (Z₃ : C) ∧
        H.deg (W : C) = H.deg (Z₁ : C) + H.deg (Z₃ : C) := by
  let m : (Z₁ : C) ⊞ (Z₃ : C) ⟶ X' ⊞ X'' := biprod.map Z₁.arrow Z₃.arrow
  have hm_mono : Mono m := by
    apply mono_of_mono_map F
    have : Mono (F.map Z₁.arrow) := H.mono_map_of_mono Z₁.arrow
    have : Mono (F.map Z₃.arrow) := H.mono_map_of_mono Z₃.arrow
    have hsc := (ExactStructure.abelian_conflation _).mp
      (H.exact_F.map_conflation (E.conflation_biprodShortComplex (Z₁ : C) (Z₃ : C)))
    rw [Preadditive.mono_iff_cancel_zero]; intro T g hg
    have hg_snd : (g ≫ F.map biprod.snd) ≫ F.map Z₃.arrow = 0 := by
      rw [Category.assoc, ← F.map_comp, ← biprod.map_snd, F.map_comp, ← Category.assoc, hg,
        zero_comp]
    have hg_snd0 : g ≫ F.map biprod.snd = 0 := (cancel_mono (F.map Z₃.arrow)).mp
      (hg_snd.trans (zero_comp).symm)
    let u := (IsKernelCokernelPair.of_shortExact hsc).lift g hg_snd0
    have hu : u ≫ F.map biprod.inl = g := (IsKernelCokernelPair.of_shortExact hsc).lift_f g hg_snd0
    change T ⟶ F.obj (Z₁ : C) at u
    have hu_fst : (u ≫ F.map Z₁.arrow) = 0 := by
      calc u ≫ F.map Z₁.arrow
          = (u ≫ F.map (biprod.inl : (Z₁ : C) ⟶ (Z₁ : C) ⊞ (Z₃ : C))) ≫
              F.map (biprod.fst ≫ Z₁.arrow) := by
            rw [Category.assoc, ← F.map_comp, biprod.inl_fst_assoc]
        _ = g ≫ F.map (biprod.fst ≫ Z₁.arrow) := by rw [hu]
        _ = g ≫ F.map (m ≫ biprod.fst) := by rw [biprod.map_fst]
        _ = (g ≫ F.map m) ≫ F.map biprod.fst := by rw [F.map_comp, Category.assoc]
        _ = 0 := by rw [hg, zero_comp]
    have hu0 : u = 0 := (cancel_mono (F.map Z₁.arrow)).mp (hu_fst.trans zero_comp.symm)
    rw [← hu, hu0, zero_comp]
  let W : Subobject (X' ⊞ X'') := Subobject.mk m
  have hiso : (W : C) ≅ (Z₁ : C) ⊞ (Z₃ : C) := Subobject.underlyingIso m
  have hbp := E.conflation_biprodShortComplex (Z₁ : C) (Z₃ : C)
  exact ⟨W, by rw [H.objRank_def, H.rk_of_iso (F.mapIso hiso), ← H.objRank_def,
      H.objRank_add_of_conflation hbp],
    by rw [H.deg_of_iso hiso, H.deg_add_of_conflation hbp]⟩

/-- Proposition `(7.6)(a)`: for any short strict exact sequence `0 → X' → X → X'' → 0` with
`X'` and `X''` nonzero, `HN(X)(x) ≤ HN(X' ⊞ X'')(x)` for all `x ∈ [0, rk(X)]_ℚ`. -/
theorem HNCategoryData.hnPolygon_le_biprod (H : HNCategoryData E D F V) {S : ShortComplex C}
    (hS : E.Conflation S) (h₁ : ¬ IsZero S.X₁) (_h₃ : ¬ IsZero S.X₃)
    {x : ℚ} (hx : x ∈ ratIcc 0 (H.objRank S.X₂ : ℚ)) :
    let h₂ : ¬ IsZero S.X₂ := H.not_isZero_X₂_of_conflation_of_not_isZero_X₁ hS h₁
    let hBp : ¬ IsZero (S.X₁ ⊞ S.X₃) := H.not_isZero_X₂_of_conflation_of_not_isZero_X₁
      (E.conflation_biprodShortComplex S.X₁ S.X₃) h₁
    H.hnPolygon h₂ x ≤ H.hnPolygon hBp x := by
  intro h₂ hBp
  have hrk_eq : H.objRank S.X₂ = H.objRank (S.X₁ ⊞ S.X₃) := by
    rw [H.objRank_add_of_conflation hS,
      H.objRank_add_of_conflation (E.conflation_biprodShortComplex S.X₁ S.X₃)]
  have : Mono S.f := (E.isKernelCokernelPair S hS).mono_f
  let s₁ : StrictSubobject E S.X₂ :=
    ⟨Subobject.mk S.f, (isStrictSubobject_mk_iff E S.f).mpr (E.isInflation_f hS)⟩
  let hs₁_iso : (s₁.1 : C) ≅ S.X₁ := Subobject.underlyingIso S.f
  have hs₁_arr : hs₁_iso.hom ≫ S.f = s₁.1.arrow := by
    rw [← Subobject.underlyingIso_arrow S.f, Iso.hom_inv_id_assoc]
  have hS'_conf : E.Conflation (ShortComplex.mk s₁.1.arrow S.g
      (by rw [← hs₁_arr, Category.assoc, S.zero, comp_zero])) :=
    E.conflation_of_iso (S := S) (ShortComplex.isoMk hs₁_iso.symm (Iso.refl _) (Iso.refl _)
      (by dsimp; rw [Category.comp_id]; exact (Iso.inv_comp_eq hs₁_iso).mpr hs₁_arr.symm)
      (by dsimp; rw [Category.id_comp, Category.comp_id])) hS
  let eQ : s₁.quotObj ≅ S.X₃ := IsColimit.coconePointUniqueUpToIso
    (E.isKernelCokernelPair _ s₁.conflation).gIsCokernel
    (E.isKernelCokernelPair _ hS'_conf).gIsCokernel
  have hstep_le : ∀ Y : StrictSubobject E S.X₂,
      SlopeSpace.ofVal V (H.deg (Y.1 : C)) ≤ H.hnPolygon hBp (H.objRank (Y.1 : C) : ℚ) := by
    intro Y; by_cases hY0 : Y.1 = ⊥
    · have hz := (HNCategoryData.isZero_coe_iff_eq_bot Y.1).mpr hY0
      rw [H.deg_zero_of_isZero hz, H.objRank_zero_of_isZero hz, SlopeSpace.ofVal_zero,
        Nat.cast_zero, H.hnPolygon_zero hBp]
    · let I := H.infSubobj Y.1 s₁.1; let U := H.supSubobj Y.1 s₁.1; let Usat := H.saturation U
      have hs₁_le_U : s₁.1 ≤ Usat.1 := (H.le_supSubobj_right Y.1 s₁.1).trans (H.le_saturation U)
      let u₁ : Subobject (s₁.1 : C) := restrictSubobject (H.infSubobj_le_right Y.1 s₁.1)
      let Z₁ : Subobject S.X₁ := Subobject.mk (u₁.arrow ≫ hs₁_iso.hom)
      have hZ₁_iso : (Z₁ : C) ≅ (I : C) :=
        Subobject.underlyingIso (u₁.arrow ≫ hs₁_iso.hom) ≪≫ restrictSubobjectIso _
      let u₃ : StrictSubobject E s₁.quotObj := H.quotStrictSubobj s₁ Usat hs₁_le_U
      let Z₃ : Subobject S.X₃ := Subobject.mk (u₃.1.arrow ≫ eQ.hom)
      have hZ₃_iso : (Z₃ : C) ≅ (u₃.1 : C) := Subobject.underlyingIso (u₃.1.arrow ≫ eQ.hom)
      obtain ⟨W, hrkW, hdegW⟩ := biprod_subobject_exists H Z₁ Z₃
      have hconf_IU := H.conflation_inf_biprod_sup Y.1 s₁.1; dsimp only at hconf_IU
      have hrk_add := H.objRank_add_of_conflation hconf_IU
      have hdeg_add := H.deg_add_of_conflation hconf_IU
      have hrk_bp := H.objRank_add_of_conflation
        (E.conflation_biprodShortComplex (Y.1 : C) (s₁.1 : C))
      have hdeg_bp := H.deg_add_of_conflation
        (E.conflation_biprodShortComplex (Y.1 : C) (s₁.1 : C))
      dsimp at hrk_add hdeg_add hrk_bp hdeg_bp
      obtain ⟨_, _, hconf_u₃, _⟩ := H.quotStrictSubobj_conflation s₁ Usat hs₁_le_U
      have hrk_Usat := H.objRank_add_of_conflation hconf_u₃; dsimp only at hrk_Usat
      have hdeg_Usat := H.deg_add_of_conflation hconf_u₃; dsimp only at hdeg_Usat
      have hrk_IU : H.objRank (I : C) + H.objRank (U : C) =
          H.objRank (Y.1 : C) + H.objRank (s₁.1 : C) := by
        dsimp [I, U]; rw [← hrk_add, hrk_bp]
      have hrk_W_Y : H.objRank (W : C) = H.objRank (Y.1 : C) := by
        rw [hrkW, H.objRank_def, H.rk_of_iso (F.mapIso hZ₁_iso), ← H.objRank_def,
          H.objRank_def (Z₃ : C), H.rk_of_iso (F.mapIso hZ₃_iso), ← H.objRank_def]
        have hUs := H.objRank_saturation U
        change H.objRank (Usat.1 : C) = H.objRank (U : C) at hUs
        change H.objRank (Usat.1 : C) = H.objRank (s₁.1 : C) + H.objRank (u₃.1 : C) at hrk_Usat
        change H.objRank (I : C) + H.objRank (U : C) =
          H.objRank (Y.1 : C) + H.objRank (s₁.1 : C) at hrk_IU
        omega
      have hdeg_Y_W : H.deg (Y.1 : C) ≤ H.deg (W : C) := by
        rw [hdegW, H.deg_of_iso hZ₁_iso, H.deg_of_iso hZ₃_iso]
        have h1 : H.deg (I : C) + H.deg (U : C) = H.deg (Y.1 : C) + H.deg (s₁.1 : C) := by
          rw [← hdeg_add, hdeg_bp]
        have h5 : H.deg (I : C) + H.deg (U : C) ≤ H.deg (I : C) + H.deg (Usat : C) :=
          add_le_add_right (H.deg_le_deg_saturation U) (H.deg (I : C))
        rw [hdeg_Usat] at h5
        exact le_of_add_le_add_right (by
          calc H.deg (Y.1 : C) + H.deg (s₁.1 : C)
              = H.deg (I : C) + H.deg (U : C) := h1.symm
            _ ≤ H.deg (I : C) + (H.deg (s₁.1 : C) + H.deg (u₃.1 : C)) := h5
            _ = (H.deg (I : C) + H.deg (u₃.1 : C)) + H.deg (s₁.1 : C) := by abel)
      have hW_bot : W ≠ ⊥ := fun hW0 ↦ by
        have hw_rk0 := H.objRank_zero_of_isZero ((HNCategoryData.isZero_coe_iff_eq_bot W).mpr hW0)
        have hy_pos := H.objRank_pos (HNCategoryData.not_isZero_coe_of_ne_bot hY0); omega
      calc SlopeSpace.ofVal V (H.deg (Y.1 : C)) ≤ SlopeSpace.ofVal V (H.deg (W : C)) :=
            SlopeSpace.ofVal_le_iff.mpr hdeg_Y_W
        _ ≤ H.hnPolygon hBp (H.objRank (W : C) : ℚ) := H.deg_le_hnPolygon_objRank hBp W hW_bot
        _ = H.hnPolygon hBp (H.objRank (Y.1 : C) : ℚ) := by rw [hrk_W_Y]
  obtain ⟨i, t, ht0, ht1, hcomb_x, hcomb_y⟩ := H.hnPolygon_eq_convex_comb_steps h₂ hx
  let hnFilt := H.hnFiltration h₂
  have hBp_rk_mem : ∀ k : Fin (hnFilt.length + 1),
      (H.objRank ((hnFilt.step k).1 : C) : ℚ) ∈ ratIcc 0 (H.objRank (S.X₁ ⊞ S.X₃) : ℚ) :=
    fun k ↦ by
      rw [← hrk_eq]
      exact ⟨Nat.cast_nonneg _, by exact_mod_cast subobj_objRank_le H (hnFilt.step k).1⟩
  rw [← hcomb_y, ← hcomb_x]
  exact (add_le_add (smul_le_smul_of_nonneg_left (hstep_le (hnFilt.step i.castSucc))
      (sub_nonneg.mpr ht1))
    (smul_le_smul_of_nonneg_left (hstep_le (hnFilt.step i.succ)) ht0)).trans
    ((H.isConcaveOnRatIcc_hnPolygon hBp) (hBp_rk_mem i.castSucc) (hBp_rk_mem i.succ) ht0 ht1)

open scoped ZeroObject in
private lemma biprod_map_id_conflation (E : ExactStructure C) (X' : C)
    {Y Z Q : C} (f : Y ⟶ Z) (g : Z ⟶ Q) (hz : f ≫ g = 0)
    (hc : E.Conflation (ShortComplex.mk f g hz)) :
    E.Conflation (ShortComplex.mk (biprod.map (𝟙 X') f) (biprod.snd ≫ g)
      (by rw [← Category.assoc, biprod.map_snd, Category.assoc, hz, comp_zero])) :=
  let eQ : (0 : C) ⊞ Q ≅ Q :=
    { hom := biprod.snd, inv := biprod.inr,
      hom_inv_id := by
        apply biprod.hom_ext'
        · exact (isZero_zero C).eq_of_src _ _
        · simp
      inv_hom_id := by simp }
  E.conflation_of_iso
    (S := (ShortComplex.mk (𝟙 X') (0 : X' ⟶ 0) comp_zero).biprod (ShortComplex.mk f g hz))
    (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) eQ
      (by dsimp [ShortComplex.biprod]; rw [Category.id_comp, Category.comp_id])
      (by dsimp [ShortComplex.biprod, eQ]; rw [Category.id_comp]; apply biprod.hom_ext' <;> simp))
    (E.conflation_biprod (E.conflation_id_zero X') hc)

omit [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C] in
private lemma subobject_eqToHom_arrow {X : C}
    {Z₁ Z₂ : Subobject X} (h : Z₁ = Z₂) :
    eqToHom (congrArg (fun Z : Subobject X ↦ (Z : C)) h) ≫ Z₂.arrow = Z₁.arrow := by
  subst h; simp

omit [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C] in
private lemma subobject_underlyingIso_hom_arrow {X Y : C}
    (f : Y ⟶ X) [Mono f] :
    (Subobject.underlyingIso f).hom ≫ f = (Subobject.mk f).arrow := by
  calc (Subobject.underlyingIso f).hom ≫ f
      = (Subobject.underlyingIso f).hom ≫ ((Subobject.underlyingIso f).inv ≫
          (Subobject.mk f).arrow) := by rw [Subobject.underlyingIso_arrow]
    _ = (Subobject.mk f).arrow := Iso.hom_inv_id_assoc _ _

omit [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C] in
private lemma underlyingIso_eq_arrow {X Y Z : C}
    (f : Y ⟶ X) [Mono f] (g : Z ⟶ X) [Mono g] (h : Subobject.mk f = Subobject.mk g) :
    ((Subobject.underlyingIso g).inv ≫ Subobject.ofLE _ _ (le_of_eq h.symm) ≫
      (Subobject.underlyingIso f).hom) ≫ f = g :=
  calc ((Subobject.underlyingIso g).inv ≫ Subobject.ofLE _ _ (le_of_eq h.symm) ≫
        (Subobject.underlyingIso f).hom) ≫ f
      = (Subobject.underlyingIso g).inv ≫ Subobject.ofLE _ _ (le_of_eq h.symm) ≫
          ((Subobject.underlyingIso f).hom ≫ f) := by simp only [Category.assoc]
    _ = (Subobject.underlyingIso g).inv ≫ Subobject.ofLE _ _ (le_of_eq h.symm) ≫
          (Subobject.mk f).arrow := by rw [subobject_underlyingIso_hom_arrow]
    _ = (Subobject.underlyingIso g).inv ≫ (Subobject.mk g).arrow := by rw [Subobject.ofLE_arrow]
    _ = g := Subobject.underlyingIso_arrow g

private def biprodConcatStep (H : HNCategoryData E D F V) {X' X'' : C}
    (filt₁ : HNFiltration H X') (filt₂ : HNFiltration H X'')
    (k : Fin (filt₁.length + filt₂.length + 1)) : StrictSubobject E (X' ⊞ X'') :=
  if hle : k.1 ≤ filt₁.length then
    ⟨Subobject.mk ((filt₁.step ⟨k.1, Nat.lt_succ_of_le hle⟩).1.arrow ≫ biprod.inl),
      (isStrictSubobject_mk_iff E _).mpr (E.inflations.comp_mem _ _
        (filt₁.step ⟨k.1, Nat.lt_succ_of_le hle⟩).2
        (E.isInflation_f (E.conflation_biprodShortComplex X' X'')))⟩
  else
    let j : Fin (filt₂.length + 1) := ⟨k.1 - filt₁.length, by omega⟩
    have hinf_m : E.IsInflation (biprod.map (𝟙 X') (filt₂.step j).1.arrow) := by
      obtain ⟨Q, p, hz, hc⟩ :=
        (ConflationClass.isInflation_iff E.toConflationClass _).mp (filt₂.step j).2
      exact E.isInflation_f (biprod_map_id_conflation E X' _ p hz hc)
    ⟨Subobject.mk (biprod.map (𝟙 X') (filt₂.step j).1.arrow),
      (isStrictSubobject_mk_iff E _).mpr hinf_m⟩

private lemma biprodConcatStep_of_le (H : HNCategoryData E D F V) {X' X'' : C}
    (filt₁ : HNFiltration H X') (filt₂ : HNFiltration H X'')
    {k : Fin (filt₁.length + filt₂.length + 1)} (hle : k.1 ≤ filt₁.length) :
    (biprodConcatStep H filt₁ filt₂ k).1 =
      Subobject.mk ((filt₁.step ⟨k.1, Nat.lt_succ_of_le hle⟩).1.arrow ≫ biprod.inl) := by
  unfold biprodConcatStep; exact congrArg Subtype.val (dite_eq_left hle)

private lemma biprodConcatStep_of_gt (H : HNCategoryData E D F V) {X' X'' : C}
    (filt₁ : HNFiltration H X') (filt₂ : HNFiltration H X'')
    {k : Fin (filt₁.length + filt₂.length + 1)} (hgt : filt₁.length < k.1) :
    (biprodConcatStep H filt₁ filt₂ k).1 =
      Subobject.mk (biprod.map (𝟙 X')
        (filt₂.step ⟨k.1 - filt₁.length, by omega⟩).1.arrow) := by
  unfold biprodConcatStep
  exact congrArg Subtype.val (dite_eq_right (Nat.not_le.mpr hgt))

private def biprodConcatSemistableFiltration (H : HNCategoryData E D F V) {X' X'' : C}
    (filt₁ : HNFiltration H X') (filt₂ : HNFiltration H X'') :
    SemistableFiltration H (X' ⊞ X'') where
  length := filt₁.length + filt₂.length
  step := biprodConcatStep H filt₁ filt₂
  strictMono := fun a b hab ↦ by
    change (biprodConcatStep H filt₁ filt₂ a).1 < (biprodConcatStep H filt₁ filt₂ b).1
    by_cases ha : a.1 ≤ filt₁.length <;> by_cases hb : b.1 ≤ filt₁.length
    · rw [biprodConcatStep_of_le H filt₁ filt₂ ha, biprodConcatStep_of_le H filt₁ filt₂ hb]
      refine lt_of_le_of_ne (Subobject.mk_le_mk_of_comm (Subobject.ofLE _ _
        (StrictMono.monotone filt₁.strictMono (Fin.mk_le_mk.mpr hab.le)))
        (by rw [← Category.assoc, Subobject.ofLE_arrow])) fun heq ↦ ?_
      have hu := underlyingIso_eq_arrow
        ((filt₁.step ⟨a.1, by omega⟩).1.arrow ≫ biprod.inl)
        ((filt₁.step ⟨b.1, by omega⟩).1.arrow ≫ biprod.inl) heq
      have hmono_inl : Mono (biprod.inl : X' ⟶ X' ⊞ X'') := inferInstance
      exact (filt₁.strictMono (Fin.mk_lt_mk.mpr hab :
        (⟨a.1, by omega⟩ : Fin (filt₁.length + 1)) < ⟨b.1, by omega⟩)).not_ge
        (Subobject.le_of_comm _ (hmono_inl.right_cancellation _ _ (by rw [Category.assoc, hu])))
    · rw [biprodConcatStep_of_le H filt₁ filt₂ ha,
        biprodConcatStep_of_gt H filt₁ filt₂ (Nat.lt_of_not_le hb)]
      refine lt_of_le_of_ne (Subobject.mk_le_mk_of_comm
        (biprod.lift (filt₁.step ⟨a.1, by omega⟩).1.arrow 0)
        (by apply biprod.hom_ext <;> simp)) fun heq ↦ ?_
      have hu := underlyingIso_eq_arrow
        ((filt₁.step ⟨a.1, by omega⟩).1.arrow ≫ biprod.inl)
        (biprod.map (𝟙 X') (filt₂.step ⟨b.1 - filt₁.length, by omega⟩).1.arrow) heq
      have hu_snd := congrArg (· ≫ biprod.snd) hu
      simp only [Category.assoc, biprod.inl_snd, comp_zero, biprod.map_snd] at hu_snd
      have h0 : (filt₂.step ⟨b.1 - filt₁.length, by omega⟩).1.arrow = 0 :=
        (cancel_epi (biprod.snd : X' ⊞ ((filt₂.step ⟨b.1 - filt₁.length, by omega⟩).1 : C) ⟶ _)).mp
          (by rw [comp_zero]; exact hu_snd.symm)
      have hlt0 : (filt₂.step 0).1 < (filt₂.step ⟨b.1 - filt₁.length, by omega⟩).1 :=
        filt₂.strictMono (Fin.mk_lt_mk.mpr (by omega : 0 < b.1 - filt₁.length) :
          (0 : Fin (filt₂.length + 1)) < ⟨b.1 - filt₁.length, by omega⟩)
      rw [filt₂.step_zero] at hlt0
      exact hlt0.ne' (le_bot_iff.mp (Subobject.le_of_comm 0 (by simp [h0])))
    · omega
    · rw [biprodConcatStep_of_gt H filt₁ filt₂ (Nat.lt_of_not_le ha),
        biprodConcatStep_of_gt H filt₁ filt₂ (Nat.lt_of_not_le hb)]
      refine lt_of_le_of_ne (Subobject.mk_le_mk_of_comm
        (biprod.map (𝟙 X') (Subobject.ofLE _ _
          (StrictMono.monotone filt₂.strictMono (Fin.mk_le_mk.mpr (by omega)))))
        (by apply biprod.hom_ext <;> simp)) fun heq ↦ ?_
      let u := (Subobject.underlyingIso _).inv ≫ Subobject.ofLE _ _ (le_of_eq heq.symm) ≫
        (Subobject.underlyingIso _).hom
      have hu : u ≫ biprod.map (𝟙 X') (filt₂.step ⟨a.1 - filt₁.length, by omega⟩).1.arrow =
          biprod.map (𝟙 X') (filt₂.step ⟨b.1 - filt₁.length, by omega⟩).1.arrow :=
        underlyingIso_eq_arrow _ _ heq
      have hu_snd := congrArg (· ≫ biprod.snd) hu
      simp only [Category.assoc, biprod.map_snd] at hu_snd
      exact (filt₂.strictMono (Fin.mk_lt_mk.mpr
        (by omega : a.1 - filt₁.length < b.1 - filt₁.length) :
        (⟨a.1 - filt₁.length, by omega⟩ : Fin (filt₂.length + 1)) <
          ⟨b.1 - filt₁.length, by omega⟩)).not_ge
        (Subobject.le_of_comm (biprod.inr ≫ u ≫ biprod.snd) (by
          rw [Category.assoc, Category.assoc, hu_snd, ← Category.assoc, biprod.inr_snd,
            Category.id_comp]))
  step_zero := by
    rw [biprodConcatStep_of_le H filt₁ filt₂ (Nat.zero_le _)]
    apply (HNCategoryData.isZero_coe_iff_eq_bot _).mp
    exact IsZero.of_iso ((HNCategoryData.isZero_coe_iff_eq_bot _).mpr filt₁.step_zero)
      (Subobject.underlyingIso _)
  step_last := by
    have htop_inv : (asIso (⊤ : Subobject (X' ⊞ X'')).arrow).inv ≫
        (⊤ : Subobject (X' ⊞ X'')).arrow = 𝟙 (X' ⊞ X'') :=
      (asIso (⊤ : Subobject (X' ⊞ X'')).arrow).inv_hom_id
    by_cases hlast : (Fin.last (filt₁.length + filt₂.length)).1 ≤ filt₁.length
    · have hlen2 : filt₂.length = 0 := by dsimp at hlast; omega
      have hX''0 : IsZero X'' := by
        have hidx0 : (0 : Fin (filt₂.length + 1)) = Fin.last filt₂.length :=
          Fin.ext (by dsimp; omega)
        have hbot_eq_top : (⊥ : Subobject X'') = ⊤ :=
          filt₂.step_zero.symm.trans ((congrArg (fun k ↦ (filt₂.step k).1) hidx0).trans
            filt₂.step_last)
        exact IsZero.of_iso ((HNCategoryData.isZero_coe_iff_eq_bot _).mpr hbot_eq_top.symm)
          (asIso (⊤ : Subobject X'').arrow).symm
      rw [biprodConcatStep_of_le H filt₁ filt₂ hlast,
        show (⟨(Fin.last (filt₁.length + filt₂.length)).1, Nat.lt_succ_of_le hlast⟩ :
          Fin (filt₁.length + 1)) = Fin.last filt₁.length from Fin.ext (by dsimp; omega)]
      apply Subobject.eq_of_comm (Subobject.underlyingIso _ ≪≫
        eqToIso (congrArg (fun Z : Subobject X' ↦ (Z : C)) filt₁.step_last) ≪≫
        asIso (⊤ : Subobject X').arrow ≪≫
        { hom := biprod.inl, inv := biprod.fst,
          hom_inv_id := biprod.inl_fst,
          inv_hom_id := by
            apply biprod.hom_ext
            · simp
            · exact hX''0.eq_of_tgt _ _ } ≪≫
        (asIso (⊤ : Subobject (X' ⊞ X'')).arrow).symm)
      have h_eq1 := subobject_eqToHom_arrow filt₁.step_last
      apply biprod.hom_ext
      · simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom, eqToIso.hom, Category.assoc]
        rw [← Category.assoc (asIso (⊤ : Subobject (X' ⊞ X'')).arrow).inv, htop_inv,
          Category.id_comp, biprod.inl_fst, Category.comp_id, h_eq1]
        symm
        calc (Subobject.mk ((filt₁.step (Fin.last filt₁.length)).1.arrow ≫ biprod.inl)).arrow ≫
              biprod.fst
            = ((Subobject.underlyingIso _).hom ≫
                (filt₁.step (Fin.last filt₁.length)).1.arrow ≫ biprod.inl) ≫ biprod.fst := by
              rw [subobject_underlyingIso_hom_arrow]
          _ = (Subobject.underlyingIso _).hom ≫
                (filt₁.step (Fin.last filt₁.length)).1.arrow := by
              rw [Category.assoc, Category.assoc, biprod.inl_fst, Category.comp_id]
      · exact hX''0.eq_of_tgt _ _
    · rw [biprodConcatStep_of_gt H filt₁ filt₂ (Nat.lt_of_not_le hlast),
        show (⟨(Fin.last (filt₁.length + filt₂.length)).1 - filt₁.length, by omega⟩ :
          Fin (filt₂.length + 1)) = Fin.last filt₂.length from Fin.ext (by dsimp; omega)]
      apply Subobject.eq_of_comm (Subobject.underlyingIso _ ≪≫ biprod.mapIso (Iso.refl X')
        (eqToIso (congrArg (fun Z : Subobject X'' ↦ (Z : C)) filt₂.step_last) ≪≫
          asIso (⊤ : Subobject X'').arrow) ≪≫
        (asIso (⊤ : Subobject (X' ⊞ X'')).arrow).symm)
      have h_eq2 := subobject_eqToHom_arrow filt₂.step_last
      let m := biprod.map (𝟙 X') (filt₂.step (Fin.last filt₂.length)).1.arrow
      apply biprod.hom_ext
      · simp only [Iso.trans_hom, Iso.symm_hom, biprod.mapIso_hom, Iso.refl_hom, Category.assoc]
        rw [← Category.assoc (asIso (⊤ : Subobject (X' ⊞ X'')).arrow).inv, htop_inv,
          Category.id_comp, biprod.map_fst, Category.comp_id]
        calc (Subobject.underlyingIso m).hom ≫ biprod.fst
            = (Subobject.underlyingIso m).hom ≫ (biprod.fst ≫ 𝟙 X') := by rw [Category.comp_id]
          _ = ((Subobject.underlyingIso m).hom ≫ m) ≫ biprod.fst := by
              rw [Category.assoc]; dsimp [m]; rw [biprod.map_fst]
          _ = (Subobject.mk m).arrow ≫ biprod.fst := by rw [subobject_underlyingIso_hom_arrow]
      · simp only [Iso.trans_hom, Iso.symm_hom, biprod.mapIso_hom, Iso.refl_hom,
          asIso_hom, eqToIso.hom, Category.assoc]
        rw [← Category.assoc (asIso (⊤ : Subobject (X' ⊞ X'')).arrow).inv, htop_inv,
          Category.id_comp, biprod.map_snd, h_eq2]
        calc (Subobject.underlyingIso m).hom ≫ biprod.snd ≫
              (filt₂.step (Fin.last filt₂.length)).1.arrow
            = ((Subobject.underlyingIso m).hom ≫ m) ≫ biprod.snd := by
              rw [Category.assoc]; dsimp [m]; rw [biprod.map_snd]
          _ = (Subobject.mk m).arrow ≫ biprod.snd := by rw [subobject_underlyingIso_hom_arrow]
  graded := Fin.append filt₁.graded filt₂.graded
  graded_conflation := fun i ↦ by
    by_cases hi : i.1 < filt₁.length
    · let i₁ : Fin filt₁.length := ⟨i.1, hi⟩
      rw [show i = Fin.castAdd filt₂.length i₁ by ext; rfl, Fin.append_left]
      obtain ⟨incl, proj, zero, hincl, hconf⟩ := filt₁.graded_conflation i₁
      have hle₁ : (Fin.castAdd filt₂.length i₁).castSucc.1 ≤ filt₁.length := by
        dsimp [i₁]; omega
      have hle₂ : (Fin.castAdd filt₂.length i₁).succ.1 ≤ filt₁.length := by
        dsimp [i₁]; omega
      rw [biprodConcatStep_of_le H filt₁ filt₂ hle₁, biprodConcatStep_of_le H filt₁ filt₂ hle₂]
      let ea := Subobject.underlyingIso
        ((filt₁.step i₁.castSucc).1.arrow ≫ (biprod.inl : X' ⟶ X' ⊞ X''))
      let eb := Subobject.underlyingIso
        ((filt₁.step i₁.succ).1.arrow ≫ (biprod.inl : X' ⟶ X' ⊞ X''))
      refine ⟨ea.hom ≫ incl ≫ eb.inv, eb.hom ≫ proj, by simp [zero], ?_,
        E.conflation_of_iso (S := ShortComplex.mk incl proj zero)
          (ShortComplex.isoMk ea.symm eb.symm (Iso.refl _)
            (by dsimp; rw [Iso.inv_hom_id_assoc])
            (by dsimp; rw [Category.comp_id, Iso.inv_hom_id_assoc])) hconf⟩
      dsimp [ea, eb]
      have h_inv :
          (Subobject.underlyingIso
            ((filt₁.step i₁.succ).1.arrow ≫ (biprod.inl : X' ⟶ X' ⊞ X''))).inv ≫
          (Subobject.mk ((filt₁.step ⟨(Fin.castAdd filt₂.length i₁).succ.1,
            Nat.lt_succ_of_le hle₂⟩).1.arrow ≫ biprod.inl)).arrow =
          (filt₁.step i₁.succ).1.arrow ≫ biprod.inl :=
        Subobject.underlyingIso_arrow ((filt₁.step i₁.succ).1.arrow ≫ (biprod.inl : X' ⟶ X' ⊞ X''))
      erw [Category.assoc, Category.assoc, h_inv,
        ← Category.assoc incl, hincl, subobject_underlyingIso_hom_arrow]; rfl
    · let i₂ : Fin filt₂.length := ⟨i.1 - filt₁.length, by omega⟩
      rw [show i = Fin.natAdd filt₁.length i₂ by ext; dsimp [i₂]; omega, Fin.append_right]
      obtain ⟨incl, proj, zero, hincl, hconf⟩ := filt₂.graded_conflation i₂
      have hgt₂ : filt₁.length < (Fin.natAdd filt₁.length i₂).succ.1 := by
        simp only [Fin.val_natAdd, Fin.val_succ]; omega
      by_cases h1 : (Fin.natAdd filt₁.length i₂).castSucc.1 ≤ filt₁.length
      · rw [biprodConcatStep_of_le H filt₁ filt₂ h1, biprodConcatStep_of_gt H filt₁ filt₂ hgt₂,
          show (⟨(Fin.natAdd filt₁.length i₂).castSucc.1, Nat.lt_succ_of_le h1⟩ :
            Fin (filt₁.length + 1)) = Fin.last filt₁.length from
            Fin.ext (by dsimp [i₂] at h1 ⊢; omega),
          show (⟨(Fin.natAdd filt₁.length i₂).succ.1 - filt₁.length, by omega⟩ :
            Fin (filt₂.length + 1)) = i₂.succ from
            Fin.ext (by simp only [Fin.val_natAdd, Fin.val_succ]; omega)]
        let ea : ((Subobject.mk ((filt₁.step (Fin.last filt₁.length)).1.arrow ≫ biprod.inl) :
            Subobject (X' ⊞ X'')) : C) ≅ X' := Subobject.underlyingIso _ ≪≫
          eqToIso (congrArg (fun Z : Subobject X' ↦ (Z : C)) filt₁.step_last) ≪≫
          asIso (⊤ : Subobject X').arrow
        let eb := Subobject.underlyingIso (biprod.map (𝟙 X') (filt₂.step i₂.succ).1.arrow)
        have h0_step : IsZero ((filt₂.step i₂.castSucc).1 : C) :=
          (HNCategoryData.isZero_coe_iff_eq_bot _).mpr
            (by rw [show i₂.castSucc = 0 from Fin.ext (by dsimp [i₂] at h1 ⊢; omega),
              filt₂.step_zero])
        have : IsIso proj := HNCategoryData.isIso_g_of_conflation_of_isZero_X₁ hconf h0_step
        let S_bp := ShortComplex.mk (biprod.inl : X' ⟶ X' ⊞ ((filt₂.step i₂.succ).1 : C))
          (biprod.snd ≫ proj) (by rw [biprod.inl_snd_assoc, zero_comp])
        refine ⟨ea.hom ≫ biprod.inl ≫ eb.inv, eb.hom ≫ biprod.snd ≫ proj,
          by rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, biprod.inl_snd_assoc,
            zero_comp, comp_zero],
          by have h_eq1 := subobject_eqToHom_arrow filt₁.step_last
             simp only [ea, eb, Iso.trans_hom, asIso_hom, eqToIso.hom, Category.assoc]
             rw [Subobject.underlyingIso_arrow, biprod.inl_map, Category.id_comp,
               ← Category.assoc _ _ biprod.inl, h_eq1,
               subobject_underlyingIso_hom_arrow],
          E.conflation_of_iso (S := S_bp) (ShortComplex.isoMk ea.symm eb.symm (Iso.refl _)
            (by dsimp [S_bp]; rw [Iso.inv_hom_id_assoc])
            (by dsimp [S_bp]; rw [Category.comp_id, Iso.inv_hom_id_assoc]))
            (E.conflation_of_iso (S := ShortComplex.mk biprod.inl biprod.snd biprod.inl_snd)
              (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (asIso proj)
                (by simp [S_bp]) (by simp [S_bp]))
              (E.conflation_biprodShortComplex _ _))⟩
      · rw [biprodConcatStep_of_gt H filt₁ filt₂ (Nat.lt_of_not_le h1),
          biprodConcatStep_of_gt H filt₁ filt₂ hgt₂,
          show (⟨(Fin.natAdd filt₁.length i₂).castSucc.1 - filt₁.length, by omega⟩ :
            Fin (filt₂.length + 1)) = i₂.castSucc from
            Fin.ext (by simp only [Fin.val_natAdd, Fin.val_castSucc]; omega),
          show (⟨(Fin.natAdd filt₁.length i₂).succ.1 - filt₁.length, by omega⟩ :
            Fin (filt₂.length + 1)) = i₂.succ from
            Fin.ext (by simp only [Fin.val_natAdd, Fin.val_succ]; omega)]
        let ea := Subobject.underlyingIso (biprod.map (𝟙 X') (filt₂.step i₂.castSucc).1.arrow)
        let eb := Subobject.underlyingIso (biprod.map (𝟙 X') (filt₂.step i₂.succ).1.arrow)
        let R₂ := ShortComplex.mk (biprod.map (𝟙 X') incl) (biprod.snd ≫ proj)
          (by rw [← Category.assoc, biprod.map_snd, Category.assoc, zero, comp_zero])
        have hmap_arr : biprod.map (𝟙 X') incl ≫
            biprod.map (𝟙 X') (filt₂.step i₂.succ).1.arrow =
            biprod.map (𝟙 X') (filt₂.step i₂.castSucc).1.arrow := by
          apply biprod.hom_ext <;> simp [hincl]
        refine ⟨ea.hom ≫ biprod.map (𝟙 X') incl ≫ eb.inv, eb.hom ≫ biprod.snd ≫ proj,
          by rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, biprod.map_snd_assoc,
            zero, comp_zero, comp_zero],
          by dsimp [ea, eb]; rw [Category.assoc, Category.assoc, Subobject.underlyingIso_arrow,
            hmap_arr, subobject_underlyingIso_hom_arrow],
          E.conflation_of_iso (S := R₂) (ShortComplex.isoMk ea.symm eb.symm (Iso.refl _)
            (by dsimp [R₂]; rw [Iso.inv_hom_id_assoc])
            (by dsimp [R₂]; rw [Category.comp_id, Iso.inv_hom_id_assoc]))
            (biprod_map_id_conflation E X' incl proj zero hconf)⟩
  graded_semistable := fun i ↦ by
    by_cases hi : i.1 < filt₁.length
    · rw [show i = Fin.castAdd filt₂.length ⟨i.1, hi⟩ by ext; rfl, Fin.append_left]
      exact filt₁.graded_semistable _
    · rw [show i = Fin.natAdd filt₁.length ⟨i.1 - filt₁.length, by omega⟩ by ext; dsimp; omega,
        Fin.append_right]; exact filt₂.graded_semistable _

/-- Proposition `(7.6)(b)`: if every HN slope of `X'` is greater than or equal to every HN slope
of `X''` (where `X', X''` are nonzero), then `HN(X' ⊞ X'')` is obtained by joining `HN(X')` and
`HN(X'')`. -/
theorem HNCategoryData.hnPolygon_biprod_of_slopes_ge (H : HNCategoryData E D F V) {X' X'' : C}
    (hX' : ¬ IsZero X') (hX'' : ¬ IsZero X'')
    (hge : ∀ (i : Fin (H.hnFiltration hX').length) (j : Fin (H.hnFiltration hX'').length),
      H.slope ((H.hnFiltration hX'').graded j) ≤ H.slope ((H.hnFiltration hX').graded i))
    {x : ℚ} (hx : x ∈ ratIcc 0 (H.objRank (X' ⊞ X'') : ℚ)) :
    let hBp : ¬ IsZero (X' ⊞ X'') := H.not_isZero_X₂_of_conflation_of_not_isZero_X₁
      (E.conflation_biprodShortComplex X' X'') hX'
    H.hnPolygon hBp x =
      if x ≤ (H.objRank X' : ℚ) then H.hnPolygon hX' x
      else H.hnPolygon hX'' (x - (H.objRank X' : ℚ)) + SlopeSpace.ofVal V (H.deg X') := by
  intro hBp
  let filt₁ := H.hnFiltration hX'; let filt₂ := H.hnFiltration hX''
  let ssFilt := biprodConcatSemistableFiltration H filt₁ filt₂
  let wApp : Fin (filt₁.length + filt₂.length) → ℕ :=
    Fin.append (hnWidths H filt₁) (hnWidths H filt₂)
  let μApp : Fin (filt₁.length + filt₂.length) → SlopeSpace V :=
    Fin.append (hnSlopes H filt₁) (hnSlopes H filt₂)
  have hw_ss : (fun i : Fin ssFilt.length ↦ H.objRank (ssFilt.graded i)) = wApp := by
    ext i; have hi_lt : i.1 < filt₁.length + filt₂.length := i.2
    let j : Fin (filt₁.length + filt₂.length) := ⟨i.1, hi_lt⟩
    change H.objRank ((Fin.append filt₁.graded filt₂.graded) j) = wApp j
    dsimp [wApp]
    by_cases hlt : i.1 < filt₁.length
    · rw [show j = Fin.castAdd filt₂.length ⟨i.1, hlt⟩ from Fin.ext rfl,
        Fin.append_left, Fin.append_left]; rfl
    · rw [show j = Fin.natAdd filt₁.length ⟨i.1 - filt₁.length, by omega⟩ from
        Fin.ext (by dsimp [j]; omega), Fin.append_right, Fin.append_right]; rfl
  have hμ_ss : (fun i : Fin ssFilt.length ↦ H.slope (ssFilt.graded i)) = μApp := by
    ext i; have hi_lt : i.1 < filt₁.length + filt₂.length := i.2
    let j : Fin (filt₁.length + filt₂.length) := ⟨i.1, hi_lt⟩
    change H.slope ((Fin.append filt₁.graded filt₂.graded) j) = μApp j
    dsimp [μApp]
    by_cases hlt : i.1 < filt₁.length
    · rw [show j = Fin.castAdd filt₂.length ⟨i.1, hlt⟩ from Fin.ext rfl,
        Fin.append_left, Fin.append_left]; rfl
    · rw [show j = Fin.natAdd filt₁.length ⟨i.1 - filt₁.length, by omega⟩ from
        Fin.ext (by dsimp [j]; omega), Fin.append_right, Fin.append_right]; rfl
  have hanti_app : Antitone μApp := fun a b hab ↦ by
    dsimp [μApp]
    by_cases ha : a.1 < filt₁.length <;> by_cases hb : b.1 < filt₁.length
    · rw [show a = Fin.castAdd filt₂.length ⟨a.1, ha⟩ from Fin.ext rfl,
        show b = Fin.castAdd filt₂.length ⟨b.1, hb⟩ from Fin.ext rfl,
        Fin.append_left, Fin.append_left]
      exact antitone_hnSlopes H filt₁ (Fin.mk_le_mk.mpr hab)
    · rw [show a = Fin.castAdd filt₂.length ⟨a.1, ha⟩ from Fin.ext rfl,
        show b = Fin.natAdd filt₁.length ⟨b.1 - filt₁.length, by omega⟩ from
          Fin.ext (by dsimp; omega),
        Fin.append_left, Fin.append_right]; exact hge _ _
    · omega
    · rw [show a = Fin.natAdd filt₁.length ⟨a.1 - filt₁.length, by omega⟩ from
          Fin.ext (by dsimp; omega),
        show b = Fin.natAdd filt₁.length ⟨b.1 - filt₁.length, by omega⟩ from
          Fin.ext (by dsimp; omega),
        Fin.append_right, Fin.append_right]
      exact antitone_hnSlopes H filt₂ (Fin.mk_le_mk.mpr (by omega))
  have h_le_app : H.hnPolygon hBp x ≤ evalConcavePolygon wApp μApp x := by
    have h2 := semistableFiltrationPolygon_eq_of_antitone H ssFilt (hμ_ss ▸ hanti_app) hx
    rw [hw_ss, hμ_ss] at h2; exact h2 ▸ H.hnPolygon_le_semistableFiltrationPolygon hBp ssFilt hx
  have h_app_le : evalConcavePolygon wApp μApp x ≤ H.hnPolygon hBp x := by
    have htot_wApp : (totalWidth wApp : ℚ) = (H.objRank (X' ⊞ X'') : ℚ) := by
      rw [← hw_ss]
      exact congrArg Nat.cast (H.objRank_eq_sum_graded ssFilt.toStrictFiltration ssFilt.graded
        ssFilt.graded_conflation).symm
    obtain ⟨i, hi1, hi2⟩ := exists_segment_of_mem_ratIcc
      (Nat.add_pos_left (filt₁.length_pos H hX') _) wApp (htot_wApp ▸ hx)
    have hcw_step : ∀ k (hk : k ≤ ssFilt.length),
        cumWidth wApp k = H.objRank ((ssFilt.step ⟨k, Nat.lt_succ_of_le hk⟩).1 : C) ∧
          evalConcavePolygon wApp μApp (cumWidth wApp k : ℚ) =
            SlopeSpace.ofVal V (H.deg ((ssFilt.step ⟨k, Nat.lt_succ_of_le hk⟩).1 : C)) := by
      intro k
      induction k with
      | zero =>
        intro hk
        have h0 : IsZero ((ssFilt.step ⟨0, Nat.lt_succ_of_le hk⟩).1 : C) :=
          (HNCategoryData.isZero_coe_iff_eq_bot _).mpr ssFilt.step_zero
        rw [cumWidth_zero, Nat.cast_zero, evalConcavePolygon_zero, H.objRank_zero_of_isZero h0,
          H.deg_zero_of_isZero h0, SlopeSpace.ofVal_zero]; exact ⟨rfl, rfl⟩
      | succ k ih =>
        intro hk
        have hk' : k < filt₁.length + filt₂.length := hk
        obtain ⟨ih_rk, ih_deg⟩ := ih (Nat.le_of_succ_le hk)
        obtain ⟨_, _, _, _, hconf⟩ := ssFilt.graded_conflation ⟨k, hk⟩
        have hrk := H.objRank_add_of_conflation hconf; dsimp only at hrk
        have hdeg := H.deg_add_of_conflation hconf; dsimp only at hdeg
        change H.objRank ((ssFilt.step ⟨k + 1, Nat.lt_succ_of_le hk⟩).1 : C) =
          H.objRank ((ssFilt.step ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩).1 : C) +
            H.objRank (ssFilt.graded ⟨k, hk⟩) at hrk
        change H.deg ((ssFilt.step ⟨k + 1, Nat.lt_succ_of_le hk⟩).1 : C) =
          H.deg ((ssFilt.step ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩).1 : C) +
            H.deg (ssFilt.graded ⟨k, hk⟩) at hdeg
        have hw_k : wApp ⟨k, hk'⟩ = H.objRank (ssFilt.graded ⟨k, hk⟩) :=
          (congrFun hw_ss ⟨k, hk⟩).symm
        have hμ_k : μApp ⟨k, hk'⟩ = H.slope (ssFilt.graded ⟨k, hk⟩) :=
          (congrFun hμ_ss ⟨k, hk⟩).symm
        refine ⟨by rw [cumWidth_succ wApp hk', ih_rk, hw_k, hrk], ?_⟩
        rw [evalConcavePolygon_cumWidth, filter_lt_succ hk', Finset.sum_insert (by simp),
          ← evalConcavePolygon_cumWidth, ih_deg, hw_k, hμ_k,
          H.objRank_smul_slope (H.not_isZero_graded ssFilt.toStrictFiltration ssFilt.graded
            ssFilt.graded_conflation ⟨k, hk⟩), hdeg, SlopeSpace.ofVal_add, add_comm]
    obtain ⟨hrk_cs, hdeg_cs⟩ := hcw_step i.1 (Nat.le_of_lt i.2)
    obtain ⟨hrk_sc, hdeg_sc⟩ := hcw_step (i.1 + 1) (Nat.succ_le_of_lt i.2)
    have hstep_le : ∀ k : Fin (ssFilt.length + 1),
        SlopeSpace.ofVal V (H.deg ((ssFilt.step k).1 : C)) ≤
          H.hnPolygon hBp (H.objRank ((ssFilt.step k).1 : C) : ℚ) := fun k ↦ by
      by_cases hk0 : (ssFilt.step k).1 = ⊥
      · have h0 := (HNCategoryData.isZero_coe_iff_eq_bot _).mpr hk0
        rw [H.deg_zero_of_isZero h0, H.objRank_zero_of_isZero h0, SlopeSpace.ofVal_zero,
          Nat.cast_zero, H.hnPolygon_zero hBp]
      · exact H.deg_le_hnPolygon_objRank hBp (ssFilt.step k).1 hk0
    have hmem : ∀ k : Fin (ssFilt.length + 1),
        (H.objRank ((ssFilt.step k).1 : C) : ℚ) ∈ ratIcc 0 (H.objRank (X' ⊞ X'') : ℚ) := fun k ↦
      ⟨Nat.cast_nonneg _, by exact_mod_cast subobj_objRank_le H (ssFilt.step k).1⟩
    have hseg_end := evalConcavePolygon_segment wApp μApp i
      (by exact_mod_cast cumWidth_mono wApp (Nat.le_succ i.1)) le_rfl
    rw [evalConcavePolygon_segment wApp μApp i hi1 hi2, hdeg_cs]
    have hx₁ : (cumWidth wApp i.1 : ℚ) =
        (H.objRank ((ssFilt.step ⟨i.1, Nat.lt_succ_of_le (Nat.le_of_lt i.2)⟩).1 : C) : ℚ) := by
      exact_mod_cast hrk_cs
    have hx₂ : (cumWidth wApp (i.1 + 1) : ℚ) =
        (H.objRank ((ssFilt.step ⟨i.1 + 1,
          Nat.lt_succ_of_le (Nat.succ_le_of_lt i.2)⟩).1 : C) : ℚ) :=
      by exact_mod_cast hrk_sc
    rw [hx₁] at hi1 ⊢; rw [hx₂] at hi2
    exact (H.isConcaveOnRatIcc_hnPolygon hBp).affine_le (hmem _) (hmem _) hi1 hi2
      (hstep_le _) (hstep_le _)
      (by rw [← hx₁, ← hx₂]; exact eq_sub_of_add_eq' (hdeg_cs ▸ hdeg_sc ▸ hseg_end.symm))
  rw [le_antisymm h_le_app h_app_le]
  dsimp [wApp, μApp]
  rw [evalConcavePolygon_concat, totalWidth_hnWidths]
  change (if x ≤ (H.objRank X' : ℚ) then H.hnPolygon hX' x
    else H.hnPolygon hX'' (x - (H.objRank X' : ℚ)) + H.hnPolygon hX' (H.objRank X' : ℚ)) = _
  rw [H.hnPolygon_objRank hX']

end ShortExactPolygons

end

end Papers.arxiv_2003_11950
