module

/- Source paper attribution (adapted work):
   Title: Local-to-Global Contraction in Simplicial Complexes
   Authors: Heng Guo and Giorgos Mousa
   Source: https://arxiv.org/abs/2012.14317 (arXiv:2012.14317v1, 28 Dec 2020)
   Copyright © 2020 Heng Guo and Giorgos Mousa
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode)
   Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint,
   provided as-is without warranties (see Section 5 of CC BY 4.0) and without endorsement. -/

public import Papers.arxiv_2012_14317.Preliminaries

/-!
# Local Spectral Expanders and Alev–Lau Eigenvalue Bound

Formalizes `(a_0, ..., a_{d-2})`-local-spectral expanders `IsLocalSpectralExpander`, link heredity
`IsLocalSpectralExpander.link`, link variance and Dirichlet energy decompositions, Alev–Lau's
eigenvalue theorem `alevLau_secondEigenvalue_le` (`thm:AL`), and link variance contraction
`l2Var_link_upOp_le` (`eqn:links`).

## Main declarations

* `Papers.arxiv_2012_14317.WeightedSimplicialComplex.IsLocalSpectralExpander`,
  `Papers.arxiv_2012_14317.WeightedSimplicialComplex.IsLocalSpectralExpander.link`:
  local spectral expansion and link heredity.
* `Papers.arxiv_2012_14317.WeightedSimplicialComplex.sum_dist_mul_l2Var_link_one`,
  `Papers.arxiv_2012_14317.WeightedSimplicialComplex.alevLau_secondEigenvalue_le`,
  `Papers.arxiv_2012_14317.WeightedSimplicialComplex.l2Var_link_upOp_le`: Alev–Lau's
  theorem (`thm:AL`) and link variance contraction (`eqn:links`).

## Source correspondence

* `local_contraction_simplicial.tex` (Section 2.2 & Section 3):
  - `IsLocalSpectralExpander`, `alevLau_secondEigenvalue_le` (`thm:AL`),
    `l2Var_link_upOp_le` (`eqn:links`).
-/

@[expose] public section

open Finset Matrix ProbabilityTheory Real
open scoped BigOperators

namespace Papers.arxiv_2012_14317

namespace WeightedSimplicialComplex

section LocalSpectralExpanders

variable {V : Type*} [Fintype V] [DecidableEq V] (C : WeightedSimplicialComplex V)

omit [DecidableEq V] in
private lemma disjoint_face_one {K : WeightedSimplicialComplex V} {u v : K.Face 1} (huv : u ≠ v) :
    Disjoint u.1 v.1 := by
  rw [Finset.disjoint_left]
  intro x hxu hxv
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp u.2.2
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp v.2.2
  rw [ha, Finset.mem_singleton] at hxu
  rw [hb, Finset.mem_singleton] at hxv
  exact huv (Subtype.ext (by rw [ha, hb, ← hxu, ← hxv]))

/-- A pure weighted simplicial complex `C` of dimension `d` is an `a`-local-spectral expander if
for every `0 ≤ k ≤ d - 2` and `S ∈ C(k)`, the non-lazy local walk `G_S` has `λ_2(G_S) ≤ a k`. -/
def IsLocalSpectralExpander (a : ℕ → ℝ) : Prop :=
  ∀ (k : ℕ) (hk : k + 2 ≤ C.dim) (S : C.Face k),
    (C.link S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).localWalk.secondEigenvalue ≤ a k

theorem isLocalSpectralExpander_def (a : ℕ → ℝ) :
    C.IsLocalSpectralExpander a =
      (∀ (k : ℕ) (hk : k + 2 ≤ C.dim) (S : C.Face k),
        (C.link S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).localWalk.secondEigenvalue ≤
          a k) := rfl

@[simp, grind =]
theorem isLocalSpectralExpander_iff (a : ℕ → ℝ) :
    C.IsLocalSpectralExpander a ↔
      ∀ (k : ℕ) (hk : k + 2 ≤ C.dim) (S : C.Face k),
        (C.link S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).localWalk.secondEigenvalue ≤
          a k := Iff.rfl

private def linkEmptyFaceEquiv (hpos : 0 < C.dim) (m : ℕ) :
    (C.link C.isFace_empty hpos).Face m ≃ C.Face m where
  toFun T := ⟨T.1, by simpa using ((C.link_isFace_iff C.isFace_empty hpos).mp T.2.1).2, T.2.2⟩
  invFun S := ⟨S.1, (C.link_isFace_iff C.isFace_empty hpos).mpr
    ⟨Finset.disjoint_empty_right S.1, by simpa using S.2.1⟩, S.2.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

private lemma linkEmpty_weight_eq (hpos : 0 < C.dim) {T : Finset V}
    (hT : (C.link C.isFace_empty hpos).IsFace T) :
    (C.link C.isFace_empty hpos).weight T = C.weight T := by
  rw [C.link_weight_eq C.isFace_empty hpos hT, Finset.empty_union, Finset.card_empty,
    Nat.sub_zero, C.weight_empty, div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
    one_mul]

theorem secondEigenvalue_linkEmpty_localWalk (hdim : 2 ≤ C.dim) :
    (C.link C.isFace_empty
      (by simp; omega : (∅ : Finset V).card < C.dim)).localWalk.secondEigenvalue =
      C.localWalk.secondEigenvalue := by
  have hpos : 0 < C.dim := by omega
  let e := C.linkEmptyFaceEquiv hpos 1
  have hmat : Matrix.reindex e e (C.link C.isFace_empty hpos).localWalk = C.localWalk := by
    ext u v
    dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    by_cases huv : u = v
    · subst huv
      rw [(C.link C.isFace_empty hpos).localWalk_apply_self
        (by change 2 ≤ C.dim - (∅ : Finset V).card; simp; omega), C.localWalk_apply_self hdim]
    · have hne : e.symm u ≠ e.symm v := fun h ↦ huv (e.symm.injective h)
      rw [(C.link C.isFace_empty hpos).localWalk_apply_of_ne _ _ hne,
        C.localWalk_apply_of_ne u v huv]
      have hface_iff : (C.link C.isFace_empty hpos).IsFace ((e.symm u).1 ∪ (e.symm v).1) ↔
          C.IsFace (u.1 ∪ v.1) := by
        rw [C.link_isFace_iff C.isFace_empty hpos]
        simp [e, linkEmptyFaceEquiv]
      split_ifs with h1 h2 h2
      · rw [C.linkEmpty_weight_eq hpos h1, C.linkEmpty_weight_eq hpos (e.symm u).2.1]
        rfl
      · exact absurd (hface_iff.mp h1) h2
      · exact absurd (hface_iff.mpr h2) h1
      · rfl
  rw [← hmat, Matrix.secondEigenvalue_reindex]

private def linkLinkFaceEquiv {m : ℕ} (hm : m < C.dim) (S : C.Face m)
    {j : ℕ} (_hj : j < C.dim - m)
    (T : (C.link S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).Face j)
    (U : C.Face (m + j)) (hU : U.1 = S.1 ∪ T.1) (r : ℕ) :
    ((C.link S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).link T.2.1
      (by have := S.2.2; have := T.2.2; change T.1.card < C.dim - S.1.card; omega)).Face r ≃
      (C.link U.2.1 (by have := U.2.2; omega : U.1.card < C.dim)).Face r where
  toFun W := ⟨W.1, by
    have hS : S.1.card < C.dim := by have := S.2.2; omega
    have hT : T.1.card < (C.link S.2.1 hS).dim := by
      have := S.2.2; have := T.2.2; change T.1.card < C.dim - S.1.card; omega
    have h1 := ((C.link S.2.1 hS).link_isFace_iff T.2.1 hT).mp W.2.1
    have h2 := (C.link_isFace_iff S.2.1 hS).mp h1.2
    have hdis_WS : Disjoint W.1 S.1 := Finset.disjoint_of_subset_left Finset.subset_union_right h2.1
    rw [C.link_isFace_iff]
    refine ⟨hU ▸ Finset.disjoint_union_right.mpr ⟨hdis_WS, h1.1⟩, ?_⟩
    rw [hU, Finset.union_assoc]
    exact h2.2, W.2.2⟩
  invFun W := ⟨W.1, by
    have hS : S.1.card < C.dim := by have := S.2.2; omega
    have hT : T.1.card < (C.link S.2.1 hS).dim := by
      have := S.2.2; have := T.2.2; change T.1.card < C.dim - S.1.card; omega
    have hU' : U.1.card < C.dim := by have := U.2.2; omega
    have h1 := (C.link_isFace_iff U.2.1 hU').mp W.2.1
    have hdis_W : Disjoint W.1 (S.1 ∪ T.1) := hU ▸ h1.1
    rw [Finset.disjoint_union_right] at hdis_W
    have hface_STW : C.IsFace (S.1 ∪ (T.1 ∪ W.1)) := by
      rw [← Finset.union_assoc, ← hU]
      exact h1.2
    rw [(C.link S.2.1 hS).link_isFace_iff]
    refine ⟨hdis_W.2, (C.link_isFace_iff S.2.1 hS).mpr ⟨?_, hface_STW⟩⟩
    exact Finset.disjoint_union_left.mpr ⟨((C.link_isFace_iff S.2.1 hS).mp T.2.1).1, hdis_W.1⟩,
    W.2.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

theorem secondEigenvalue_link_link_localWalk {m : ℕ} (hm : m < C.dim) (S : C.Face m)
    {j : ℕ} (hj : j + 2 ≤ C.dim - m)
    (T : (C.link S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).Face j)
    (U : C.Face (m + j)) (hU : U.1 = S.1 ∪ T.1) :
    ((C.link S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).link T.2.1
      (by have := S.2.2; have := T.2.2
          change T.1.card < C.dim - S.1.card; omega)).localWalk.secondEigenvalue =
      (C.link U.2.1 (by have := U.2.2; omega : U.1.card < C.dim)).localWalk.secondEigenvalue := by
  have hS : S.1.card < C.dim := by have := S.2.2; omega
  let C_S := C.link S.2.1 hS
  have hT : T.1.card < C_S.dim := by
    have := S.2.2; have := T.2.2; change T.1.card < C.dim - S.1.card; omega
  let C_ST := C_S.link T.2.1 hT
  have hU' : U.1.card < C.dim := by have := U.2.2; omega
  let C_U := C.link U.2.1 hU'
  let e := C.linkLinkFaceEquiv hm S (by omega : j < C.dim - m) T U hU 1
  have hwt : ∀ W : Finset V, C_ST.IsFace W → C_ST.weight W = C_U.weight W := fun W hW ↦ by
    have h1 := (C_S.link_isFace_iff T.2.1 hT).mp hW
    rw [C_S.link_weight_eq T.2.1 hT hW,
      C.link_weight_eq S.2.1 hS T.2.1,
      C.link_weight_eq S.2.1 hS h1.2,
      C.link_weight_eq U.2.1 hU'
        ((C.link_isFace_iff U.2.1 hU').mpr (by
          have h2 := (C.link_isFace_iff S.2.1 hS).mp h1.2
          have hdis_WS : Disjoint W S.1 :=
            Finset.disjoint_of_subset_left Finset.subset_union_right h2.1
          refine ⟨hU ▸ Finset.disjoint_union_right.mpr ⟨hdis_WS, h1.1⟩, ?_⟩
          rw [hU, Finset.union_assoc]
          exact h2.2))]
    have hdim_ST : C_ST.dim = C.dim - (m + j) := by
      change (C.dim - S.1.card) - T.1.card = C.dim - (m + j)
      have := S.2.2; have := T.2.2; omega
    have hdim_S : C_S.dim = C.dim - m := by
      change C.dim - S.1.card = C.dim - m
      have := S.2.2; omega
    have hdim_U : C_U.dim = C.dim - (m + j) := by
      change C.dim - U.1.card = C.dim - (m + j)
      have := U.2.2; omega
    change ((C_ST.dim.factorial : ℝ) /
        (((C_S.dim.factorial : ℝ) / C.weight S.1) * C.weight (S.1 ∪ T.1))) *
        (((C_S.dim.factorial : ℝ) / C.weight S.1) * C.weight (S.1 ∪ (T.1 ∪ W))) =
      ((C_U.dim.factorial : ℝ) / C.weight U.1) * C.weight (U.1 ∪ W)
    rw [hdim_ST, hdim_S, hdim_U, ← Finset.union_assoc, ← hU]
    have hfac : ((C.dim - m).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hwS : C.weight S.1 ≠ 0 := (C.weight_pos S.2.1).ne'
    have hwU : C.weight U.1 ≠ 0 := (C.weight_pos U.2.1).ne'
    field_simp [hfac, hwS, hwU]
  have hmat : Matrix.reindex e e C_ST.localWalk = C_U.localWalk := by
    ext u v
    dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    by_cases huv : u = v
    · subst huv
      have hd1 : 2 ≤ C_ST.dim := by
        change 2 ≤ (C.dim - S.1.card) - T.1.card; have := S.2.2; have := T.2.2; omega
      have hd2 : 2 ≤ C_U.dim := by
        change 2 ≤ C.dim - U.1.card; have := U.2.2; omega
      rw [C_ST.localWalk_apply_self hd1, C_U.localWalk_apply_self hd2]
    · have hne : e.symm u ≠ e.symm v := fun h ↦ huv (e.symm.injective h)
      rw [C_ST.localWalk_apply_of_ne _ _ hne, C_U.localWalk_apply_of_ne u v huv]
      have hface_iff : C_ST.IsFace ((e.symm u).1 ∪ (e.symm v).1) ↔ C_U.IsFace (u.1 ∪ v.1) := by
        have h1 := C_S.link_isFace_iff T.2.1 hT (T := (e.symm u).1 ∪ (e.symm v).1)
        have h2 := C.link_isFace_iff S.2.1 hS (T := T.1 ∪ ((e.symm u).1 ∪ (e.symm v).1))
        have h3 := C.link_isFace_iff U.2.1 hU' (T := u.1 ∪ v.1)
        change C_ST.IsFace ((e.symm u).1 ∪ (e.symm v).1) ↔ C_U.IsFace (u.1 ∪ v.1)
        rw [h1, h2, h3]
        have heq_set : U.1 ∪ (u.1 ∪ v.1) = S.1 ∪ (T.1 ∪ ((e.symm u).1 ∪ (e.symm v).1)) := by
          change U.1 ∪ (u.1 ∪ v.1) = S.1 ∪ (T.1 ∪ (u.1 ∪ v.1))
          rw [← Finset.union_assoc S.1 T.1 (u.1 ∪ v.1), congrArg (fun X ↦ X ∪ (u.1 ∪ v.1)) hU]
        have heq_dis : Disjoint (u.1 ∪ v.1) U.1 ↔ Disjoint (u.1 ∪ v.1) (S.1 ∪ T.1) := by
          rw [congrArg (Disjoint (u.1 ∪ v.1)) hU]
        rw [heq_set, heq_dis]
        change (Disjoint (u.1 ∪ v.1) T.1 ∧
            (Disjoint (T.1 ∪ (u.1 ∪ v.1)) S.1 ∧ C.IsFace (S.1 ∪ (T.1 ∪ (u.1 ∪ v.1))))) ↔
          Disjoint (u.1 ∪ v.1) (S.1 ∪ T.1) ∧ C.IsFace (S.1 ∪ (T.1 ∪ (u.1 ∪ v.1)))
        have hdis_iff : (Disjoint (u.1 ∪ v.1) T.1 ∧ Disjoint (T.1 ∪ (u.1 ∪ v.1)) S.1) ↔
            Disjoint (u.1 ∪ v.1) (S.1 ∪ T.1) := by
          refine ⟨fun ⟨huvT, hTuvS⟩ ↦ ?_, fun huvST ↦ ?_⟩
          · exact Finset.disjoint_union_right.mpr
              ⟨Finset.disjoint_of_subset_left Finset.subset_union_right hTuvS, huvT⟩
          · rw [Finset.disjoint_union_right] at huvST
            exact ⟨huvST.2, Finset.disjoint_union_left.mpr
              ⟨((C.link_isFace_iff S.2.1 hS).mp T.2.1).1, huvST.1⟩⟩
        tauto
      split_ifs with h1 h2 h2
      · rw [hwt _ h1, hwt _ (e.symm u).2.1]
        rfl
      · exact absurd (hface_iff.mp h1) h2
      · exact absurd (hface_iff.mpr h2) h1
      · rfl
  rw [← hmat, Matrix.secondEigenvalue_reindex]

theorem IsLocalSpectralExpander.link {a : ℕ → ℝ} (ha : C.IsLocalSpectralExpander a)
    {m : ℕ} (hm : m < C.dim) (S : C.Face m) :
    (C.link S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).IsLocalSpectralExpander
      (fun j ↦ a (m + j)) := by
  intro j hj T
  have hS : S.1.card < C.dim := by have := S.2.2; omega
  have hdisj : Disjoint T.1 S.1 ∧ C.IsFace (S.1 ∪ T.1) :=
    (C.link_isFace_iff S.2.1 hS).mp T.2.1
  let U : C.Face (m + j) := ⟨S.1 ∪ T.1, hdisj.2, by
    have h1 := S.2.2; have h2 := T.2.2
    have h3 := Finset.card_union_of_disjoint hdisj.1.symm
    omega⟩
  have hj' : j + 2 ≤ C.dim - m := by
    have : (C.link S.2.1 hS).dim = C.dim - m := by
      change C.dim - S.1.card = C.dim - m; have := S.2.2; omega
    omega
  rw [C.secondEigenvalue_link_link_localWalk hm S hj' T U rfl]
  exact ha (m + j) (by omega) U

theorem sum_dist_mul_l2Var_link_one {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ C.dim)
    (g : C.Face k → ℝ) :
    (∑ R : C.Face (k - 1), C.dist (k - 1) R *
      l2Var ((C.link R.2.1 (by have := R.2.2; omega : R.1.card < C.dim)).dist 1)
        (fun e ↦ g ⟨R.1 ∪ e.1,
          ((C.link_isFace_iff R.2.1 (by have := R.2.2; omega : R.1.card < C.dim)).mp e.2.1).2,
          by have := R.2.2; have := e.2.2
             rw [Finset.card_union_of_disjoint
               ((C.link_isFace_iff R.2.1 (by omega : R.1.card < C.dim)).mp e.2.1).1.symm]
             omega⟩)) =
      (C.downUpWalk k).dirichletEnergy (C.dist k) g := by
  cases k with
  | zero => omega
  | succ m =>
    change (∑ R : C.Face m, C.dist m R *
        l2Var ((C.link R.2.1 (by have := R.2.2; omega : R.1.card < C.dim)).dist 1)
          (fun e ↦ g ⟨R.1 ∪ e.1,
            ((C.link_isFace_iff R.2.1 (by have := R.2.2; omega : R.1.card < C.dim)).mp e.2.1).2,
            by have := R.2.2; have := e.2.2
               rw [Finset.card_union_of_disjoint
                 ((C.link_isFace_iff R.2.1 (by omega : R.1.card < C.dim)).mp e.2.1).1.symm]
               omega⟩)) =
      (C.downUpWalk (m + 1)).dirichletEnergy (C.dist (m + 1)) g
    have hmean : ∀ R : C.Face m,
        l2Inner ((C.link R.2.1 (by have := R.2.2; omega : R.1.card < C.dim)).dist 1)
          (fun e ↦ g ⟨R.1 ∪ e.1,
            ((C.link_isFace_iff R.2.1 (by have := R.2.2; omega : R.1.card < C.dim)).mp e.2.1).2,
            by have := R.2.2; have := e.2.2
               rw [Finset.card_union_of_disjoint
                 ((C.link_isFace_iff R.2.1 (by omega : R.1.card < C.dim)).mp e.2.1).1.symm]
               omega⟩)
          (fun _ ↦ 1) = (C.upOp m *ᵥ g) R := fun R ↦ by
      have hR : R.1.card < C.dim := by have := R.2.2; omega
      simp only [l2Inner_def, mul_one, Matrix.mulVec, dotProduct, upOp_apply, ite_mul, zero_mul]
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun e _ ↦ ⟨R.1 ∪ e.1,
          ((C.link_isFace_iff R.2.1 hR).mp e.2.1).2,
          by have := R.2.2; have := e.2.2
             rw [Finset.card_union_of_disjoint ((C.link_isFace_iff R.2.1 hR).mp e.2.1).1.symm]
             omega⟩)
        (fun e _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩)
        (fun e₁ _ e₂ _ hEq ↦ by
          have h1 := ((C.link_isFace_iff R.2.1 hR).mp e₁.2.1).1
          have h2 := ((C.link_isFace_iff R.2.1 hR).mp e₂.2.1).1
          exact Subtype.ext (by
            rw [← Finset.union_sdiff_cancel_left h1.symm, ← Finset.union_sdiff_cancel_left h2.symm,
              Subtype.mk.inj hEq]))
        (fun U hU ↦ by
          have hRU : R.1 ⊆ U.1 := (Finset.mem_filter.mp hU).2
          have hcard1 : (U.1 \ R.1).card = 1 := by
            rw [Finset.card_sdiff_of_subset hRU, U.2.2, R.2.2]; omega
          have hface : (C.link R.2.1 hR).IsFace (U.1 \ R.1) :=
            (C.link_isFace_iff R.2.1 hR).mpr
              ⟨Finset.sdiff_disjoint, (Finset.union_sdiff_of_subset hRU).symm ▸ U.2.1⟩
          exact ⟨⟨U.1 \ R.1, hface, hcard1⟩, Finset.mem_univ _,
            Subtype.ext (Finset.union_sdiff_of_subset hRU)⟩)
        (fun e _ ↦ by rw [C.link_dist_one_eq R.2.1 hR e])
    have hnorm : (∑ R : C.Face m, C.dist m R *
        l2Inner ((C.link R.2.1 (by have := R.2.2; omega : R.1.card < C.dim)).dist 1)
          (fun e ↦ g ⟨R.1 ∪ e.1,
            ((C.link_isFace_iff R.2.1 (by have := R.2.2; omega : R.1.card < C.dim)).mp e.2.1).2,
            by have := R.2.2; have := e.2.2
               rw [Finset.card_union_of_disjoint
                 ((C.link_isFace_iff R.2.1 (by omega : R.1.card < C.dim)).mp e.2.1).1.symm]
               omega⟩)
          (fun e ↦ g ⟨R.1 ∪ e.1,
            ((C.link_isFace_iff R.2.1 (by have := R.2.2; omega : R.1.card < C.dim)).mp e.2.1).2,
            by have := R.2.2; have := e.2.2
               rw [Finset.card_union_of_disjoint
                 ((C.link_isFace_iff R.2.1 (by omega : R.1.card < C.dim)).mp e.2.1).1.symm]
               omega⟩)) =
        l2Inner (C.dist (m + 1)) g g := by
      have hrewrite : (∑ R : C.Face m, C.dist m R *
          l2Inner ((C.link R.2.1 (by have := R.2.2; omega : R.1.card < C.dim)).dist 1)
            (fun e ↦ g ⟨R.1 ∪ e.1,
              ((C.link_isFace_iff R.2.1 (by have := R.2.2; omega : R.1.card < C.dim)).mp e.2.1).2,
              by have := R.2.2; have := e.2.2
                 rw [Finset.card_union_of_disjoint
                   ((C.link_isFace_iff R.2.1 (by omega : R.1.card < C.dim)).mp e.2.1).1.symm]
                 omega⟩)
            (fun e ↦ g ⟨R.1 ∪ e.1,
              ((C.link_isFace_iff R.2.1 (by have := R.2.2; omega : R.1.card < C.dim)).mp e.2.1).2,
              by have := R.2.2; have := e.2.2
                 rw [Finset.card_union_of_disjoint
                   ((C.link_isFace_iff R.2.1 (by omega : R.1.card < C.dim)).mp e.2.1).1.symm]
                 omega⟩)) =
          ∑ U : C.Face (m + 1), ∑ R : C.Face m,
            C.dist (m + 1) U * (g U * g U) * C.downStep m U R := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun R _ ↦ ?_
        have hR : R.1.card < C.dim := by have := R.2.2; omega
        simp_rw [l2Inner_def, Finset.mul_sum, downStep_apply, mul_ite, mul_zero]
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun e _ ↦ ⟨R.1 ∪ e.1,
            ((C.link_isFace_iff R.2.1 hR).mp e.2.1).2,
            by have := R.2.2; have := e.2.2
               rw [Finset.card_union_of_disjoint ((C.link_isFace_iff R.2.1 hR).mp e.2.1).1.symm]
               omega⟩)
          (fun e _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩)
          (fun e₁ _ e₂ _ hEq ↦ by
            have h1 := ((C.link_isFace_iff R.2.1 hR).mp e₁.2.1).1
            have h2 := ((C.link_isFace_iff R.2.1 hR).mp e₂.2.1).1
            exact Subtype.ext (by
              rw [← Finset.union_sdiff_cancel_left h1.symm,
                ← Finset.union_sdiff_cancel_left h2.symm, Subtype.mk.inj hEq]))
          (fun U hU ↦ by
            have hRU : R.1 ⊆ U.1 := (Finset.mem_filter.mp hU).2
            refine ⟨⟨U.1 \ R.1, (C.link_isFace_iff R.2.1 hR).mpr
              ⟨Finset.sdiff_disjoint, (Finset.union_sdiff_of_subset hRU).symm ▸ U.2.1⟩,
              by rw [Finset.card_sdiff_of_subset hRU, U.2.2, R.2.2]; omega⟩,
              Finset.mem_univ _, Subtype.ext (Finset.union_sdiff_of_subset hRU)⟩)
          (fun e _ ↦ by
            rw [dist_apply, C.link_dist_one_eq R.2.1 hR e, dist_apply]
            have hwR : C.weight R.1 ≠ 0 := (C.weight_pos R.2.1).ne'
            have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
            rw [Nat.factorial_succ]
            push_cast
            field_simp [hwR, hm1])
      rw [hrewrite, l2Inner_def]
      refine Finset.sum_congr rfl fun U _ ↦ ?_
      rw [← Finset.mul_sum, C.downStep_row_sum m, mul_one]
    have hmean_glob : l2Inner (C.dist m) (C.upOp m *ᵥ g) (fun _ ↦ 1) =
        l2Inner (C.dist (m + 1)) g (fun _ ↦ 1) := by
      simpa [C.levelDown_succ le_rfl] using C.l2Inner_levelDown_one (by omega : m ≤ m + 1) g
    simp_rw [l2Var_def, mul_sub, Finset.sum_sub_distrib, hmean, hnorm,
      ← C.l2Var_levelDown_succ m g, l2Var_def, hmean_glob, l2Inner_def]
    ring

private lemma sum_dist_mul_dirichletEnergy_link_localWalk {k : ℕ} (hk1 : 1 ≤ k)
    (hk2 : k + 1 ≤ C.dim) (g : C.Face k → ℝ) :
    (∑ R : C.Face (k - 1), C.dist (k - 1) R *
      (C.link R.2.1 (by have := R.2.2; omega : R.1.card < C.dim)).localWalk.dirichletEnergy
        ((C.link R.2.1 (by have := R.2.2; omega : R.1.card < C.dim)).dist 1)
        (fun e ↦ g ⟨R.1 ∪ e.1,
          ((C.link_isFace_iff R.2.1 (by have := R.2.2; omega : R.1.card < C.dim)).mp e.2.1).2,
          by have := R.2.2; have := e.2.2
             rw [Finset.card_union_of_disjoint
               ((C.link_isFace_iff R.2.1 (by omega : R.1.card < C.dim)).mp e.2.1).1.symm]
             omega⟩)) =
      (((k + 1 : ℕ) : ℝ) / (k : ℝ)) * (C.upDownWalk k).dirichletEnergy (C.dist k) g := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  let Φ : (R : C.Face (k - 1)) →
      (C.link R.2.1 (by have := R.2.2; omega : R.1.card < C.dim)).Face 1 → C.Face k :=
    fun R e ↦ ⟨R.1 ∪ e.1,
      ((C.link_isFace_iff R.2.1 (by have := R.2.2; omega : R.1.card < C.dim)).mp e.2.1).2,
      by have := R.2.2; have := e.2.2
         rw [Finset.card_union_of_disjoint
           ((C.link_isFace_iff R.2.1 (by omega : R.1.card < C.dim)).mp e.2.1).1.symm]
         omega⟩
  have hL : (∑ R : C.Face (k - 1), C.dist (k - 1) R *
      (C.link R.2.1 (by have := R.2.2; omega : R.1.card < C.dim)).localWalk.dirichletEnergy
        ((C.link R.2.1 (by have := R.2.2; omega : R.1.card < C.dim)).dist 1)
        (fun e ↦ g (Φ R e))) =
      (1 / 2 : ℝ) * ∑ R : C.Face (k - 1),
        ∑ e₁ : (C.link R.2.1 (by have := R.2.2; omega : R.1.card < C.dim)).Face 1,
        ∑ e₂ : (C.link R.2.1 (by have := R.2.2; omega : R.1.card < C.dim)).Face 1,
          if e₁ ≠ e₂ ∧ (C.link R.2.1 (by have := R.2.2; omega : R.1.card < C.dim)).IsFace
              (e₁.1 ∪ e₂.1) then
            (((k - 1).factorial : ℝ) / (C.dim.factorial : ℝ)) * C.weight (R.1 ∪ (e₁.1 ∪ e₂.1)) *
              (g (Φ R e₁) - g (Φ R e₂)) ^ 2
          else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun R _ ↦ ?_
    have hR' : R.1.card < C.dim := by have := R.2.2; omega
    let C_R := C.link R.2.1 hR'
    have hdim_R : 2 ≤ C_R.dim := by
      change 2 ≤ C.dim - R.1.card; have := R.2.2; omega
    rw [C_R.localWalk.dirichletEnergy_eq_half_sum_sq_sub
      (C_R.isStochasticMatrix_localWalk hdim_R)
      (C_R.isReversibleMeasure_localWalk.isStationaryMeasure
        (C_R.isStochasticMatrix_localWalk hdim_R))]
    rw [← mul_assoc, mul_comm (C.dist (k - 1) R) (1 / 2 : ℝ), mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
    by_cases he : e₁ = e₂
    · subst he
      simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, sub_self,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    · have hcond_iff : (e₁ ≠ e₂ ∧ (C.link R.2.1 hR').IsFace (e₁.1 ∪ e₂.1)) ↔
          C_R.IsFace (e₁.1 ∪ e₂.1) := ⟨fun h ↦ h.2, fun h ↦ ⟨he, h⟩⟩
      rw [C_R.localWalk_apply_of_ne e₁ e₂ he]
      simp only [hcond_iff]
      by_cases hface : C_R.IsFace (e₁.1 ∪ e₂.1)
      · simp only [hface, ↓reduceIte]
        rw [dist_apply, C.link_dist_one_eq R.2.1 hR' e₁,
          C.link_weight_eq R.2.1 hR' e₁.2.1,
          C.link_weight_eq R.2.1 hR' hface]
        have hwR : C.weight R.1 ≠ 0 := (C.weight_pos R.2.1).ne'
        have hwe₁ : C.weight (R.1 ∪ e₁.1) ≠ 0 :=
          (C.weight_pos ((C.link_isFace_iff R.2.1 hR').mp e₁.2.1).2).ne'
        have hfR : ((C.dim - R.1.card).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        change ((((k - 1).factorial : ℝ) / (C.dim.factorial : ℝ) * C.weight R.1) *
            ((C.weight (R.1 ∪ e₁.1) / C.weight R.1) *
              ((((C.dim - R.1.card).factorial : ℝ) / C.weight R.1 *
                C.weight (R.1 ∪ (e₁.1 ∪ e₂.1))) /
                (((C.dim - R.1.card).factorial : ℝ) / C.weight R.1 * C.weight (R.1 ∪ e₁.1))) *
              (g (Φ R e₁) - g (Φ R e₂)) ^ 2)) = _
        field_simp [hwR, hwe₁, hfR]
      · simp only [hface, ↓reduceIte, mul_zero, zero_mul]
  have hR : (((k + 1 : ℕ) : ℝ) / (k : ℝ)) * (C.upDownWalk k).dirichletEnergy (C.dist k) g =
      (1 / 2 : ℝ) * ∑ U : C.Face k, ∑ U' : C.Face k,
        if U ≠ U' ∧ C.IsFace (U.1 ∪ U'.1) ∧ (U.1 ∪ U'.1).card = k + 1 then
          (((k - 1).factorial : ℝ) / (C.dim.factorial : ℝ)) * C.weight (U.1 ∪ U'.1) *
            (g U - g U') ^ 2
        else 0 := by
    rw [(C.upDownWalk k).dirichletEnergy_eq_half_sum_sq_sub
      (C.isStochasticMatrix_upDownWalk (by omega : k < C.dim))
      ((C.isReversibleMeasure_upDownWalk k).isStationaryMeasure
        (C.isStochasticMatrix_upDownWalk (by omega : k < C.dim)))]
    rw [← mul_assoc, mul_comm (((k + 1 : ℕ) : ℝ) / (k : ℝ)) (1 / 2 : ℝ), mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun U' _ ↦ ?_
    by_cases hU : U = U'
    · subst hU
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        not_true_eq_false, false_and, ↓reduceIte]
    · have hU_ne : U.1 ≠ U'.1 := fun h ↦ hU (Subtype.ext h)
      have hcard_gt : k < (U.1 ∪ U'.1).card := by
        by_contra hle
        have hsub : U.1 ⊆ U.1 ∪ U'.1 := Finset.subset_union_left
        have hsub' : U'.1 ⊆ U.1 ∪ U'.1 := Finset.subset_union_right
        have heq1 : U.1 = U.1 ∪ U'.1 := Finset.eq_of_subset_of_card_le hsub (by omega)
        have heq2 : U'.1 = U.1 ∪ U'.1 := Finset.eq_of_subset_of_card_le hsub' (by omega)
        exact hU_ne (heq1.trans heq2.symm)
      have hsub_iff : ∀ T : C.Face (k + 1),
          (U.1 ⊆ T.1 ∧ U'.1 ⊆ T.1) ↔ T.1 = U.1 ∪ U'.1 := fun T ↦
        ⟨fun ⟨h1, h2⟩ ↦ (Finset.eq_of_subset_of_card_le (Finset.union_subset h1 h2)
          (by omega)).symm,
         fun hEq ↦ ⟨hEq ▸ Finset.subset_union_left, hEq ▸ Finset.subset_union_right⟩⟩
      simp only [upDownWalk_apply, upOp_apply, downStep_apply]
      split_ifs with hcond
      · obtain ⟨_, hface, hcard1⟩ := hcond
        let T₀ : C.Face (k + 1) := ⟨U.1 ∪ U'.1, hface, hcard1⟩
        have hsingle : (∑ T : C.Face (k + 1),
            (if U.1 ⊆ T.1 then C.weight T.1 / C.weight U.1 else 0) *
            (if U'.1 ⊆ T.1 then (1 : ℝ) / ((k + 1 : ℕ) : ℝ) else 0)) =
            (if U.1 ⊆ T₀.1 then C.weight T₀.1 / C.weight U.1 else 0) *
            (if U'.1 ⊆ T₀.1 then (1 : ℝ) / ((k + 1 : ℕ) : ℝ) else 0) :=
          Finset.sum_eq_single T₀ (fun T _ hTne ↦ by
            split_ifs with h1 h2
            · exact absurd (Subtype.ext ((hsub_iff T).mp ⟨h1, h2⟩)) hTne
            · exact mul_zero _
            · exact zero_mul _
            · exact zero_mul _)
            (fun hmem ↦ absurd (Finset.mem_univ T₀) hmem)
        have hU0 : U.1 ⊆ T₀.1 := Finset.subset_union_left
        have hU0' : U'.1 ⊆ T₀.1 := Finset.subset_union_right
        simp only [hsingle, hU0, hU0', ↓reduceIte, dist_apply]
        have hwU : C.weight U.1 ≠ 0 := (C.weight_pos U.2.1).ne'
        have hfact : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
          rw [show m.succ - 1 = m by rfl, Nat.factorial_succ]
          push_cast; ring
        rw [hfact]
        field_simp [hwU, hk_ne, hk1_ne]
        dsimp only [T₀]
        ring
      · have hzero : (∑ T : C.Face (k + 1),
            (if U.1 ⊆ T.1 then C.weight T.1 / C.weight U.1 else 0) *
            (if U'.1 ⊆ T.1 then (1 : ℝ) / ((k + 1 : ℕ) : ℝ) else 0)) = 0 :=
          Finset.sum_eq_zero fun T _ ↦ by
            split_ifs with h1 h2
            · have hEq := (hsub_iff T).mp ⟨h1, h2⟩
              exact absurd ⟨hU, hEq ▸ T.2.1, hEq ▸ T.2.2⟩ hcond
            · exact mul_zero _
            · exact zero_mul _
            · exact zero_mul _
        simp only [hzero, mul_zero, zero_mul]
  rw [hL, hR]
  congr 1
  have hperR : ∀ R : C.Face (k - 1),
      (∑ e₁ : (C.link R.2.1 (by have := R.2.2; omega : R.1.card < C.dim)).Face 1,
       ∑ e₂ : (C.link R.2.1 (by have := R.2.2; omega : R.1.card < C.dim)).Face 1,
        if e₁ ≠ e₂ ∧ (C.link R.2.1 (by have := R.2.2; omega : R.1.card < C.dim)).IsFace
            (e₁.1 ∪ e₂.1) then
          (((k - 1).factorial : ℝ) / (C.dim.factorial : ℝ)) * C.weight (R.1 ∪ (e₁.1 ∪ e₂.1)) *
            (g (Φ R e₁) - g (Φ R e₂)) ^ 2
        else 0) =
      ∑ U : C.Face k, ∑ U' : C.Face k,
        if (U ≠ U' ∧ C.IsFace (U.1 ∪ U'.1) ∧ (U.1 ∪ U'.1).card = k + 1) ∧
            (R.1 ⊆ U.1 ∧ R.1 ⊆ U'.1) then
          (((k - 1).factorial : ℝ) / (C.dim.factorial : ℝ)) * C.weight (U.1 ∪ U'.1) *
            (g U - g U') ^ 2
        else 0 := fun R ↦ by
    have hR' : R.1.card < C.dim := by have := R.2.2; omega
    let C_R := C.link R.2.1 hR'
    let FL := (Finset.univ : Finset (C_R.Face 1 × C_R.Face 1)).filter fun p ↦
      p.1 ≠ p.2 ∧ C_R.IsFace (p.1.1 ∪ p.2.1)
    let FR := (Finset.univ : Finset (C.Face k × C.Face k)).filter fun q ↦
      (q.1 ≠ q.2 ∧ C.IsFace (q.1.1 ∪ q.2.1) ∧ (q.1.1 ∪ q.2.1).card = k + 1) ∧
        (R.1 ⊆ q.1.1 ∧ R.1 ⊆ q.2.1)
    have hL1 : (∑ e₁ : C_R.Face 1, ∑ e₂ : C_R.Face 1,
        if e₁ ≠ e₂ ∧ C_R.IsFace (e₁.1 ∪ e₂.1) then
          (((k - 1).factorial : ℝ) / (C.dim.factorial : ℝ)) * C.weight (R.1 ∪ (e₁.1 ∪ e₂.1)) *
            (g (Φ R e₁) - g (Φ R e₂)) ^ 2
        else 0) =
        FL.sum fun p ↦
          (((k - 1).factorial : ℝ) / (C.dim.factorial : ℝ)) * C.weight (R.1 ∪ (p.1.1 ∪ p.2.1)) *
            (g (Φ R p.1) - g (Φ R p.2)) ^ 2 := by
      rw [← Finset.sum_product', Finset.univ_product_univ, ← Finset.sum_filter]
    have hR1 : (∑ U : C.Face k, ∑ U' : C.Face k,
        if (U ≠ U' ∧ C.IsFace (U.1 ∪ U'.1) ∧ (U.1 ∪ U'.1).card = k + 1) ∧
            (R.1 ⊆ U.1 ∧ R.1 ⊆ U'.1) then
          (((k - 1).factorial : ℝ) / (C.dim.factorial : ℝ)) * C.weight (U.1 ∪ U'.1) *
            (g U - g U') ^ 2
        else 0) =
        FR.sum fun q ↦
          (((k - 1).factorial : ℝ) / (C.dim.factorial : ℝ)) * C.weight (q.1.1 ∪ q.2.1) *
            (g q.1 - g q.2) ^ 2 := by
      rw [← Finset.sum_product', Finset.univ_product_univ, ← Finset.sum_filter]
    rw [hL1, hR1]
    refine Finset.sum_bij (fun p _ ↦ (Φ R p.1, Φ R p.2)) (fun p hp ↦ ?_)
      (fun p₁ _ p₂ _ hEq ↦ ?_) (fun q hq ↦ ?_) (fun p _ ↦ ?_)
    · obtain ⟨hne, hface⟩ := (Finset.mem_filter.mp hp).2
      have hdisj₁ := ((C.link_isFace_iff R.2.1 hR').mp p.1.2.1).1
      have hdisj₂ := ((C.link_isFace_iff R.2.1 hR').mp p.2.2.1).1
      have hdisj₁₂ : Disjoint p.1.1 p.2.1 := disjoint_face_one hne
      have hPhi_ne : Φ R p.1 ≠ Φ R p.2 := fun h ↦ by
        have heq1 : (R.1 ∪ p.1.1) \ R.1 = p.1.1 := Finset.union_sdiff_cancel_left hdisj₁.symm
        have heq2 : (R.1 ∪ p.2.1) \ R.1 = p.2.1 := Finset.union_sdiff_cancel_left hdisj₂.symm
        exact hne (Subtype.ext (by rw [← heq1, ← heq2, Subtype.mk.inj h]))
      have hunion : (Φ R p.1).1 ∪ (Φ R p.2).1 = R.1 ∪ (p.1.1 ∪ p.2.1) := by
        change (R.1 ∪ p.1.1) ∪ (R.1 ∪ p.2.1) = _
        ext x; simp only [Finset.mem_union]; tauto
      have hface' := (C.link_isFace_iff R.2.1 hR').mp hface
      have hcard_u : ((Φ R p.1).1 ∪ (Φ R p.2).1).card = k + 1 := by
        rw [hunion, Finset.card_union_of_disjoint hface'.1.symm,
          Finset.card_union_of_disjoint hdisj₁₂, R.2.2, p.1.2.2, p.2.2.2]
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨hPhi_ne, hunion ▸ hface'.2, hcard_u⟩,
        Finset.subset_union_left, Finset.subset_union_left⟩
    · have hU1 : (Φ R p₁.1).1 = (Φ R p₂.1).1 := congrArg Subtype.val (Prod.mk.inj hEq).1
      have hU2 : (Φ R p₁.2).1 = (Φ R p₂.2).1 := congrArg Subtype.val (Prod.mk.inj hEq).2
      have hdisj₁₁ := ((C.link_isFace_iff R.2.1 hR').mp p₁.1.2.1).1
      have hdisj₂₁ := ((C.link_isFace_iff R.2.1 hR').mp p₂.1.2.1).1
      have hdisj₁₂ := ((C.link_isFace_iff R.2.1 hR').mp p₁.2.2.1).1
      have hdisj₂₂ := ((C.link_isFace_iff R.2.1 hR').mp p₂.2.2.1).1
      have hv1 : p₁.1 = p₂.1 := Subtype.ext (by
        rw [← Finset.union_sdiff_cancel_left hdisj₁₁.symm,
          ← Finset.union_sdiff_cancel_left hdisj₂₁.symm]
        exact congrArg (· \ R.1) hU1)
      have hv2 : p₁.2 = p₂.2 := Subtype.ext (by
        rw [← Finset.union_sdiff_cancel_left hdisj₁₂.symm,
          ← Finset.union_sdiff_cancel_left hdisj₂₂.symm]
        exact congrArg (· \ R.1) hU2)
      exact Prod.ext hv1 hv2
    · obtain ⟨⟨hne, hface, _⟩, hRU1, hRU2⟩ := (Finset.mem_filter.mp hq).2
      let e₁ : C_R.Face 1 := ⟨q.1.1 \ R.1, (C.link_isFace_iff R.2.1 hR').mpr
        ⟨Finset.sdiff_disjoint, (Finset.union_sdiff_of_subset hRU1).symm ▸ q.1.2.1⟩,
        by rw [Finset.card_sdiff_of_subset hRU1, q.1.2.2, R.2.2]; omega⟩
      let e₂ : C_R.Face 1 := ⟨q.2.1 \ R.1, (C.link_isFace_iff R.2.1 hR').mpr
        ⟨Finset.sdiff_disjoint, (Finset.union_sdiff_of_subset hRU2).symm ▸ q.2.2.1⟩,
        by rw [Finset.card_sdiff_of_subset hRU2, q.2.2.2, R.2.2]; omega⟩
      have he12 : e₁ ≠ e₂ := fun h ↦ hne (Subtype.ext (by
        have h1 : R.1 ∪ e₁.1 = q.1.1 := Finset.union_sdiff_of_subset hRU1
        have h2 : R.1 ∪ e₂.1 = q.2.1 := Finset.union_sdiff_of_subset hRU2
        rw [← h1, ← h2, congrArg Subtype.val h]))
      have hunion_e : R.1 ∪ (e₁.1 ∪ e₂.1) = q.1.1 ∪ q.2.1 := by
        have h1 : R.1 ∪ e₁.1 = q.1.1 := Finset.union_sdiff_of_subset hRU1
        have h2 : R.1 ∪ e₂.1 = q.2.1 := Finset.union_sdiff_of_subset hRU2
        rw [← h1, ← h2, ← Finset.union_union_union_comm, Finset.union_self]
      have hface_e : C_R.IsFace (e₁.1 ∪ e₂.1) := (C.link_isFace_iff R.2.1 hR').mpr
        ⟨Finset.disjoint_union_left.mpr ⟨Finset.sdiff_disjoint, Finset.sdiff_disjoint⟩,
          hunion_e.symm ▸ hface⟩
      have hfst : Φ R e₁ = q.1 := Subtype.ext (Finset.union_sdiff_of_subset hRU1)
      have hsnd : Φ R e₂ = q.2 := Subtype.ext (Finset.union_sdiff_of_subset hRU2)
      refine ⟨(e₁, e₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, he12, hface_e⟩,
        Prod.ext hfst hsnd⟩
    · have hunion : (Φ R p.1).1 ∪ (Φ R p.2).1 = R.1 ∪ (p.1.1 ∪ p.2.1) := by
        change (R.1 ∪ p.1.1) ∪ (R.1 ∪ p.2.1) = _
        ext x; simp only [Finset.mem_union]; tauto
      rw [hunion]
  simp_rw [hperR]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun U' _ ↦ ?_
  by_cases hcond : U ≠ U' ∧ C.IsFace (U.1 ∪ U'.1) ∧ (U.1 ∪ U'.1).card = k + 1
  · have hiff_if : ∀ R : C.Face (k - 1),
        (if (U ≠ U' ∧ C.IsFace (U.1 ∪ U'.1) ∧ (U.1 ∪ U'.1).card = k + 1) ∧
            (R.1 ⊆ U.1 ∧ R.1 ⊆ U'.1) then
          (((k - 1).factorial : ℝ) / (C.dim.factorial : ℝ)) * C.weight (U.1 ∪ U'.1) *
            (g U - g U') ^ 2
        else 0) =
        if R.1 ⊆ U.1 ∧ R.1 ⊆ U'.1 then
          (((k - 1).factorial : ℝ) / (C.dim.factorial : ℝ)) * C.weight (U.1 ∪ U'.1) *
            (g U - g U') ^ 2
        else 0 := fun R ↦ by
      by_cases hRsub : R.1 ⊆ U.1 ∧ R.1 ⊆ U'.1
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hcond, hRsub⟩),
          ite_eq_left_of_eq_true _ _ (eq_true hRsub)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ hRsub h.2)),
          ite_eq_right_of_eq_false _ _ (eq_false hRsub)]
    simp_rw [hiff_if, ite_eq_left_of_eq_true _ _ (eq_true hcond)]
    have hinter_card : (U.1 ∩ U'.1).card = k - 1 := by
      have hsum_c := Finset.card_union_add_card_inter U.1 U'.1
      rw [U.2.2, U'.2.2, hcond.2.2] at hsum_c
      omega
    let R₀ : C.Face (k - 1) :=
      ⟨U.1 ∩ U'.1, C.isFace_subset U.2.1 Finset.inter_subset_left, hinter_card⟩
    have hsingle : (∑ R : C.Face (k - 1),
        if R.1 ⊆ U.1 ∧ R.1 ⊆ U'.1 then
          (((k - 1).factorial : ℝ) / (C.dim.factorial : ℝ)) * C.weight (U.1 ∪ U'.1) *
            (g U - g U') ^ 2
        else 0) =
        if R₀.1 ⊆ U.1 ∧ R₀.1 ⊆ U'.1 then
          (((k - 1).factorial : ℝ) / (C.dim.factorial : ℝ)) * C.weight (U.1 ∪ U'.1) *
            (g U - g U') ^ 2
        else 0 :=
      Finset.sum_eq_single R₀ (fun R _ hRne ↦ by
        split_ifs with hsub
        · have hsub_int : R.1 ⊆ U.1 ∩ U'.1 := Finset.subset_inter hsub.1 hsub.2
          exact absurd (Subtype.ext (Finset.eq_of_subset_of_card_le hsub_int
            (by rw [R.2.2, hinter_card]))) hRne
        · rfl)
        (fun hmem ↦ absurd (Finset.mem_univ R₀) hmem)
    have hR₀_sub : R₀.1 ⊆ U.1 ∧ R₀.1 ⊆ U'.1 :=
      ⟨Finset.inter_subset_left, Finset.inter_subset_right⟩
    rw [hsingle, ite_eq_left_of_eq_true _ _ (eq_true hR₀_sub)]
  · simp_rw [ite_eq_right_of_eq_false _ _ (eq_false (not_and_of_not_left _ hcond)),
      ite_eq_right_of_eq_false _ _ (eq_false hcond), Finset.sum_const_zero]

/-- Alev–Lau's theorem (`\cref{thm:AL}`, Theorem 1.5 of [AL20]): for any
`(a_0, ..., a_{d-2})`-local-spectral expander (`a_i ≤ 1`) and `2 ≤ k ≤ d`,
`λ_2(P_k^∨) ≤ 1 - (1 / k) ∏_{i=0}^{k-2} (1 - a_i)`. -/
theorem alevLau_secondEigenvalue_le {a : ℕ → ℝ} (ha_exp : C.IsLocalSpectralExpander a)
    (ha_le : ∀ i, i + 2 ≤ C.dim → a i ≤ 1) {k : ℕ} (hk1 : 2 ≤ k) (hk2 : k ≤ C.dim) :
    (C.downUpWalk k).secondEigenvalue ≤
      1 - (1 / (k : ℝ)) * ∏ i ∈ Finset.range (k - 1), (1 - a i) := by
  induction k, hk1 using Nat.le_induction with
  | base =>
    simp only [Nat.reduceSub, Finset.range_one, Finset.prod_singleton]
    rw [C.secondEigenvalue_downUpWalk_two hk2, ← secondEigenvalue_linkEmpty_localWalk C hk2]
    have h0 := ha_exp 0 hk2 ⟨∅, C.isFace_empty, Finset.card_empty⟩
    linarith
  | succ k hk ih =>
    have hk2' : k ≤ C.dim := by omega
    have hk_pos : 1 ≤ k := by omega
    have hnt : Nontrivial (C.Face k) := C.nontrivial_face_of_pos_of_lt hk_pos (by omega : k < C.dim)
    have hP_down := C.isStochasticMatrix_downUpWalk hk_pos hk2'
    have hrev_down := C.isReversibleMeasure_downUpWalk hk_pos
    have hP_up := C.isStochasticMatrix_upDownWalk (by omega : k < C.dim)
    have hrev_up := C.isReversibleMeasure_upDownWalk k
    have hπ := C.isProbDist_dist k hk2'
    have hπ_pos := C.dist_pos k
    have hgap_down : (1 / (k : ℝ)) * (∏ i ∈ Finset.range (k - 1), (1 - a i)) ≤
        (C.downUpWalk k).spectralGap := by
      rw [Matrix.spectralGap_def]
      linarith [ih hk2']
    have h1a : 0 ≤ 1 - a (k - 1) := sub_nonneg.mpr (ha_le (k - 1) (by omega))
    have hk_pos_R : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
    have hk1_pos_R : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hvar : ∀ g : C.Face k → ℝ,
        (1 / ((k + 1 : ℕ) : ℝ)) * (∏ i ∈ Finset.range k, (1 - a i)) * l2Var (C.dist k) g ≤
          (C.upDownWalk k).dirichletEnergy (C.dist k) g := fun g ↦ by
      have hpoinc_down := (Matrix.le_spectralGap_iff_forall_mul_l2Var_le
        hP_down hrev_down hπ hπ_pos).mp hgap_down g
      have hlocal : ∀ R : C.Face (k - 1),
          (1 - a (k - 1)) * l2Var
            ((C.link R.2.1 (by have := R.2.2; omega : R.1.card < C.dim)).dist 1)
            (fun e ↦ g ⟨R.1 ∪ e.1,
              ((C.link_isFace_iff R.2.1 (by have := R.2.2; omega : R.1.card < C.dim)).mp e.2.1).2,
              by have := R.2.2; have := e.2.2
                 rw [Finset.card_union_of_disjoint
                   ((C.link_isFace_iff R.2.1 (by omega : R.1.card < C.dim)).mp e.2.1).1.symm]
                 omega⟩) ≤
            (C.link R.2.1 (by have := R.2.2; omega : R.1.card < C.dim)).localWalk.dirichletEnergy
              ((C.link R.2.1 (by have := R.2.2; omega : R.1.card < C.dim)).dist 1)
              (fun e ↦ g ⟨R.1 ∪ e.1,
                ((C.link_isFace_iff R.2.1
                  (by have := R.2.2; omega : R.1.card < C.dim)).mp e.2.1).2,
                by have := R.2.2; have := e.2.2
                   rw [Finset.card_union_of_disjoint
                     ((C.link_isFace_iff R.2.1 (by omega : R.1.card < C.dim)).mp e.2.1).1.symm]
                   omega⟩) := fun R ↦ by
        have hR' : R.1.card < C.dim := by have := R.2.2; omega
        let C_R := C.link R.2.1 hR'
        have hdim_R : 2 ≤ C_R.dim := by change 2 ≤ C.dim - R.1.card; have := R.2.2; omega
        have hgap_R : 1 - a (k - 1) ≤ C_R.localWalk.spectralGap := by
          rw [Matrix.spectralGap_def]
          have ha_R := ha_exp (k - 1) (by omega) ⟨R.1, R.2.1, R.2.2⟩
          linarith
        exact (mul_le_mul_of_nonneg_right hgap_R
            (l2Var_nonneg (C_R.isProbDist_dist 1 (by omega)) _)).trans
          (C_R.localWalk.spectralGap_mul_l2Var_le_dirichletEnergy
            (C_R.isStochasticMatrix_localWalk hdim_R)
            C_R.isReversibleMeasure_localWalk
            (C_R.isProbDist_dist 1 (by omega)) (C_R.dist_pos 1) _)
      have hsum_loc := Finset.sum_le_sum fun R (_ : R ∈ Finset.univ) ↦
        mul_le_mul_of_nonneg_left (hlocal R) (C.dist_nonneg (k - 1) R)
      simp_rw [← mul_assoc, mul_comm (C.dist (k - 1) _) (1 - a (k - 1)), mul_assoc,
        ← Finset.mul_sum] at hsum_loc
      rw [C.sum_dist_mul_l2Var_link_one hk_pos hk2' g,
        C.sum_dist_mul_dirichletEnergy_link_localWalk hk_pos hk2 g] at hsum_loc
      have hcomb : (1 - a (k - 1)) * ((1 / (k : ℝ)) * (∏ i ∈ Finset.range (k - 1), (1 - a i)) *
          l2Var (C.dist k) g) ≤
          (((k + 1 : ℕ) : ℝ) / (k : ℝ)) * (C.upDownWalk k).dirichletEnergy (C.dist k) g :=
        (mul_le_mul_of_nonneg_left hpoinc_down h1a).trans hsum_loc
      have hprod_succ : (∏ i ∈ Finset.range k, (1 - a i)) =
          (∏ i ∈ Finset.range (k - 1), (1 - a i)) * (1 - a (k - 1)) := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        rw [show m.succ - 1 = m by rfl, Finset.prod_range_succ]
      have hmul_k : ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) *
          ((1 - a (k - 1)) * ((1 / (k : ℝ)) * (∏ i ∈ Finset.range (k - 1), (1 - a i)) *
            l2Var (C.dist k) g)) ≤
          ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) *
          ((((k + 1 : ℕ) : ℝ) / (k : ℝ)) * (C.upDownWalk k).dirichletEnergy (C.dist k) g) :=
        mul_le_mul_of_nonneg_left hcomb (div_nonneg hk_pos_R.le hk1_pos_R.le)
      have hL_eq : ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) *
          ((1 - a (k - 1)) * ((1 / (k : ℝ)) * (∏ i ∈ Finset.range (k - 1), (1 - a i)) *
            l2Var (C.dist k) g)) =
          (1 / ((k + 1 : ℕ) : ℝ)) * (∏ i ∈ Finset.range k, (1 - a i)) * l2Var (C.dist k) g := by
        rw [hprod_succ]
        field_simp [hk_pos_R.ne', hk1_pos_R.ne']
      have hR_eq : ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) *
          ((((k + 1 : ℕ) : ℝ) / (k : ℝ)) * (C.upDownWalk k).dirichletEnergy (C.dist k) g) =
          (C.upDownWalk k).dirichletEnergy (C.dist k) g := by
        field_simp [hk_pos_R.ne', hk1_pos_R.ne']
      linarith
    have hgap_up : (1 / ((k + 1 : ℕ) : ℝ)) * (∏ i ∈ Finset.range k, (1 - a i)) ≤
        (C.upDownWalk k).spectralGap :=
      (Matrix.le_spectralGap_iff_forall_mul_l2Var_le hP_up hrev_up hπ hπ_pos).mpr hvar
    have hcos := C.secondEigenvalue_downUpWalk_eq_upDownWalk (Nat.succ_pos k)
    rw [show k.succ - 1 = k by rfl] at hcos
    rw [Matrix.spectralGap_def, ← hcos] at hgap_up
    simp only [Nat.add_sub_cancel]
    linarith

/-- Link variance contraction `\eqref{eqn:links}`: if `λ_2(G_S) ≤ a` with `-1 < a`, then
`(2 / (1 + a)) * Var_{π_{S,1}}(P_{S,1}^↑ g) ≤ Var_{π_{S,2}}(g)` for all `g : C_S(2) → ℝ`. -/
theorem l2Var_link_upOp_le {S : Finset V} (hS : C.IsFace S) (hcard : S.card + 2 ≤ C.dim)
    {a : ℝ} (ha_gt : -1 < a)
    (hloc : (C.link hS (by omega : S.card < C.dim)).localWalk.secondEigenvalue ≤ a)
    (g : (C.link hS (by omega : S.card < C.dim)).Face 2 → ℝ) :
    (2 / (1 + a)) * l2Var ((C.link hS (by omega : S.card < C.dim)).dist 1)
        ((C.link hS (by omega : S.card < C.dim)).upOp 1 *ᵥ g) ≤
      l2Var ((C.link hS (by omega : S.card < C.dim)).dist 2) g := by
  let C_S := C.link hS (by omega : S.card < C.dim)
  have hdim_S : 2 ≤ C_S.dim := by change 2 ≤ C.dim - S.card; omega
  have hspec : (1 - a) / 2 ≤ (C_S.downUpWalk 2).spectralGap := by
    rw [Matrix.spectralGap_def, C_S.secondEigenvalue_downUpWalk_two hdim_S]
    linarith
  have hpoinc : (1 - a) / 2 * l2Var (C_S.dist 2) g ≤
      (C_S.downUpWalk 2).dirichletEnergy (C_S.dist 2) g := by
    rcases subsingleton_or_nontrivial (C_S.Face 2) with hsub | hnt
    · have hconst : ∀ U V : C_S.Face 2, g U = g V := fun U V ↦ congrArg g (Subsingleton.elim U V)
      have hvar0 : l2Var (C_S.dist 2) g = 0 := by
        obtain ⟨U₀⟩ := C_S.nonempty_face_of_le hdim_S
        have hg_eq : g = fun _ ↦ g U₀ := funext fun U ↦ hconst U U₀
        rw [hg_eq]
        simp only [l2Var_def, l2Inner_def, ← Finset.sum_mul,
          (C_S.isProbDist_dist 2 hdim_S).sum_eq_one, one_mul]
        ring
      have hdir0 : (C_S.downUpWalk 2).dirichletEnergy (C_S.dist 2) g = 0 := by
        simp only [Matrix.dirichletEnergy_def, Matrix.dirichletForm_def, l2Inner_def, Pi.sub_apply]
        refine Finset.sum_eq_zero fun U _ ↦ ?_
        have hrow : ((C_S.downUpWalk 2) *ᵥ g) U = g U := by
          simp only [Matrix.mulVec, dotProduct]
          simp_rw [fun V ↦ hconst V U, ← Finset.sum_mul,
            (C_S.isStochasticMatrix_downUpWalk (by omega) hdim_S).row_sum U, one_mul]
        rw [hrow, sub_self, mul_zero, mul_zero]
      rw [hvar0, hdir0, mul_zero]
    · exact (Matrix.le_spectralGap_iff_forall_mul_l2Var_le
        (C_S.isStochasticMatrix_downUpWalk (by omega) hdim_S)
        (C_S.isReversibleMeasure_downUpWalk (by omega))
        (C_S.isProbDist_dist 2 hdim_S) (C_S.dist_pos 2)).mp hspec g
  rw [← C_S.l2Var_levelDown_succ 1 g] at hpoinc
  have h1a : 0 < 1 + a := by linarith
  have hmul1 : l2Var (C_S.dist 1) (C_S.upOp 1 *ᵥ g) ≤
      ((1 + a) / 2) * l2Var (C_S.dist 2) g := by
    linarith
  have hnonneg : (0 : ℝ) ≤ 2 / (1 + a) := div_nonneg (by norm_num) h1a.le
  have hmul2 := mul_le_mul_of_nonneg_left hmul1 hnonneg
  have hcancel : (2 / (1 + a)) * (((1 + a) / 2) * l2Var (C_S.dist 2) g) =
      l2Var (C_S.dist 2) g := by
    field_simp [h1a.ne']
  rw [hcancel] at hmul2
  exact hmul2

end LocalSpectralExpanders

end WeightedSimplicialComplex

end Papers.arxiv_2012_14317
