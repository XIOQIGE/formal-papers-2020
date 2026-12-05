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

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Star-Decompositions, Triad Geometry, Graph Representations, and the `A₁` Counterexample

Formalizes the remainder of Section 2 of Benjamin Nasmith's *An Exceptional Combinatorial Sequence
and Standard Model Particles* (`arXiv:2012.03933`): the star-decomposition `A, B, C, D` of a line
system relative to a star `{a, b, c}`, Properties 1–4 (star-closure generation, star-freeness and
non-negative inner product representatives of `A`, unique triad extension, and the weak
generalized quadrangle property for triads), graph representations `RepresentsGraph` via
`nonOrthGraph`, and the single-line `A₁` counterexample, under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2012_03933

open scoped LinearAlgebra.Projectivization InnerProductSpace
open Projectivization (mk submodule_mk)
open Finset
open Submodule (span span_induction mem_span_singleton smul_mem)

variable {E : Type*} [NormedAddCommGroup E]
private lemma norm1_sq {v : E} (h : ‖v‖ ^ 2 = 1) : ‖v‖ = 1 := by nlinarith [norm_nonneg v]
private lemma nz_norm1 {v : E} (h : ‖v‖ = 1) : v ≠ 0 := norm_ne_zero_iff.mp (h.symm ▸ one_ne_zero)
private lemma norm_s2 {v : E} (h : ‖v‖ ^ 2 = 2) : ‖v‖ = Real.sqrt 2 := by
  rw [← Real.sqrt_sq (norm_nonneg v), h]
variable [InnerProductSpace ℝ E]

private lemma mem_mk_sub {u : E} (hu : u ≠ 0) : u ∈ (mk ℝ u hu).submodule :=
  (mk_eq_iff_mem_submodule hu _).mp rfl
private lemma mem_sub_of_mk_eq {u : E} {hu : u ≠ 0} {l : ℙ ℝ E} (h : mk ℝ u hu = l) :
    u ∈ l.submodule := (mk_eq_iff_mem_submodule hu l).mp h
private lemma mk_smul_eq {r : ℝ} (hr : r ≠ 0) {u : E} (hu : u ≠ 0) :
    mk ℝ (r • u) (smul_ne_zero hr hu) = mk ℝ u hu :=
  (mk_eq_iff_mem_submodule _ _).mpr (smul_mem _ _ (mem_mk_sub hu))
private lemma mk_neg_eq {u : E} (hu : u ≠ 0) : mk ℝ (-u) (neg_ne_zero.mpr hu) = mk ℝ u hu := by
  rw [mk_eq_iff_mem_submodule, neg_mem_iff]; exact mem_mk_sub hu

private lemma inner_pm_half {u v : E} {hu : u ≠ 0} {hv : v ≠ 0} (nu : ‖u‖ = 1) (nv : ‖v‖ = 1)
    (h : lineCosine (mk ℝ u hu) (mk ℝ v hv) = 1 / 2) :
    ⟪u, v⟫_ℝ = 1 / 2 ∨ ⟪u, v⟫_ℝ = -(1 / 2) := by
  rw [lineCosine_eq_abs_inner_of_unit nu nv] at h; exact (abs_eq (by norm_num)).mp h
private lemma exists_unitRep_inner_half {l : ℙ ℝ E} {u₀ : E} (hu₀ : ‖u₀‖ = 1) (hu₀_ne : u₀ ≠ 0)
    (s : ℝ) (hs : s = 1 / 2 ∨ s = -(1 / 2)) (hcos : lineCosine l (mk ℝ u₀ hu₀_ne) = 1 / 2) :
    ∃ (v : E) (hv : v ≠ 0), ‖v‖ = 1 ∧ mk ℝ v hv = l ∧ ⟪v, u₀⟫_ℝ = s := by
  obtain ⟨v, hv0, hv1, rfl⟩ := exists_unitRep l
  rcases inner_pm_half hv1 hu₀ hcos with h | h <;> rcases hs with rfl | rfl
  · exact ⟨v, hv0, hv1, rfl, h⟩
  · exact ⟨-v, neg_ne_zero.mpr hv0, by simpa, mk_neg_eq hv0, by rw [inner_neg_left, h]⟩
  · exact ⟨-v, neg_ne_zero.mpr hv0, by simpa, mk_neg_eq hv0, by rw [inner_neg_left, h]; ring⟩
  · exact ⟨v, hv0, hv1, rfl, h⟩
private lemma inner_of_sum_zero {u₁ u₂ u₃ : E} (h₁ : ‖u₁‖ = 1) (h₂ : ‖u₂‖ = 1) (h₃ : ‖u₃‖ = 1)
    (hsum : u₁ + u₂ + u₃ = 0) :
    ⟪u₁, u₂⟫_ℝ = -(1 / 2) ∧ ⟪u₁, u₃⟫_ℝ = -(1 / 2) ∧ ⟪u₂, u₃⟫_ℝ = -(1 / 2) := by
  have f {a b c : E} (na : ‖a‖ = 1) (nb : ‖b‖ = 1) (nc : ‖c‖ = 1) (he : a + b = -c) :
      ⟪a, b⟫_ℝ = -(1 / 2) := by
    have h := congrArg (· ^ 2) (by rw [he, norm_neg, nc] : ‖a + b‖ = 1)
    rw [norm_add_sq_real, na, nb, one_pow] at h; linarith
  exact ⟨f h₁ h₂ h₃ (eq_neg_of_add_eq_zero_left hsum),
    f h₁ h₃ h₂ (eq_neg_of_add_eq_zero_left (by rw [← hsum]; abel)),
    f h₂ h₃ h₁ (eq_neg_of_add_eq_zero_right (by rw [← hsum]; abel))⟩
private lemma card_three_ne {α : Type*} [DecidableEq α] {a b c : α}
    (h : ({a, b, c} : Finset α).card = 3) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  refine ⟨fun e ↦ ?_, fun e ↦ ?_, fun e ↦ ?_⟩ <;> subst e <;> simp at h
  · have := card_le_two (a := a) (b := c); omega
  · have := card_le_two (a := b) (b := a); omega
  · have := card_le_two (a := a) (b := b); omega
private lemma mk_ne_of_inner_neg_half {a b : E} (ha : a ≠ 0) (hb : b ≠ 0)
    (na : ‖a‖ = 1) (nb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℝ = -(1 / 2)) : mk ℝ a ha ≠ mk ℝ b hb :=
  fun heq ↦ by
    have hcos := (lineCosine_eq_one_iff (mk ℝ a ha) (mk ℝ b hb)).mpr heq
    rw [lineCosine_eq_abs_inner_of_unit na nb, hab] at hcos; norm_num at hcos
private lemma isStar_of_unit_sum_zero [DecidableEq (ℙ ℝ E)] {u₁ u₂ u₃ : E} (h₁ : u₁ ≠ 0)
    (h₂ : u₂ ≠ 0) (h₃ : u₃ ≠ 0) (n₁ : ‖u₁‖ = 1) (n₂ : ‖u₂‖ = 1) (n₃ : ‖u₃‖ = 1)
    (hsum : u₁ + u₂ + u₃ = 0) : IsStar {mk ℝ u₁ h₁, mk ℝ u₂ h₂, mk ℝ u₃ h₃} := by
  obtain ⟨i12, i13, i23⟩ := inner_of_sum_zero n₁ n₂ n₃ hsum
  exact (isStar_iff _).mpr ⟨card_eq_three.mpr ⟨_, _, _, mk_ne_of_inner_neg_half h₁ h₂ n₁ n₂ i12,
    mk_ne_of_inner_neg_half h₁ h₃ n₁ n₃ i13, mk_ne_of_inner_neg_half h₂ h₃ n₂ n₃ i23, rfl⟩,
    u₁, u₂, u₃, h₁, h₂, h₃, n₁, n₂, n₃, rfl, hsum⟩

private structure StarFrame (a b c : ℙ ℝ E) where
  (ua ub uc : E) (ha : ua ≠ 0) (hb : ub ≠ 0) (hc : uc ≠ 0)
  (na : ‖ua‖ = 1) (nb : ‖ub‖ = 1) (nc : ‖uc‖ = 1) (sum : ua + ub + uc = 0)
  (ea : mk ℝ ua ha = a) (eb : mk ℝ ub hb = b) (ec : mk ℝ uc hc = c)
private lemma sf_inners {a b c : ℙ ℝ E} (F : StarFrame a b c) :
    ⟪F.ua, F.ub⟫_ℝ = -(1 / 2) ∧ ⟪F.ua, F.uc⟫_ℝ = -(1 / 2) ∧ ⟪F.ub, F.uc⟫_ℝ = -(1 / 2) :=
  inner_of_sum_zero F.na F.nb F.nc F.sum
private lemma sf_sum_inner {a b c : ℙ ℝ E} (F : StarFrame a b c) (v : E) :
    ⟪v, F.ua⟫_ℝ + ⟪v, F.ub⟫_ℝ + ⟪v, F.uc⟫_ℝ = 0 := by
  rw [← inner_add_right, ← inner_add_right, F.sum, inner_zero_right]
private lemma starFrame_of_isStar [DecidableEq (ℙ ℝ E)] {a b c : ℙ ℝ E} (hS : IsStar {a, b, c}) :
    Nonempty (StarFrame a b c) := by
  obtain ⟨hab, hac, hbc⟩ := card_three_ne hS.card_eq_three
  rcases (isStar_iff _).mp hS with ⟨_, u₁, u₂, u₃, h₁, h₂, h₃, n₁, n₂, n₃, heq, hsum⟩
  have hm : ∀ l ∈ ({a, b, c} : Finset (ℙ ℝ E)),
      l = mk ℝ u₁ h₁ ∨ l = mk ℝ u₂ h₂ ∨ l = mk ℝ u₃ h₃ := fun l hl ↦ by
    simpa only [mem_insert, mem_singleton] using (heq ▸ hl : l ∈ ({_, _, _} : Finset _))
  rcases hm a (by simp) with ha' | ha' | ha' <;> rcases hm b (by simp) with hb' | hb' | hb' <;>
  rcases hm c (by simp) with hc' | hc' | hc'
  all_goals first
    | exact absurd (ha'.trans hb'.symm) hab | exact absurd (ha'.trans hc'.symm) hac
    | exact absurd (hb'.trans hc'.symm) hbc
    | (refine ⟨⟨_, _, _, _, _, _, ?_, ?_, ?_, ?_, ha'.symm, hb'.symm, hc'.symm⟩⟩
       all_goals first | assumption | (rw [← hsum]; abel))

/-! ### 1. Star-Decomposition of a Line System -/

private noncomputable def starFilter (L : Finset (ℙ ℝ E)) (a b c : ℙ ℝ E)
    (P : ℙ ℝ E → Prop) : Finset (ℙ ℝ E) :=
  let _ := Classical.decEq (ℙ ℝ E); let _ := Classical.propDecidable
  (L \ {a, b, c}).filter P
private lemma mem_starFilter {L : Finset (ℙ ℝ E)} {a b c l : ℙ ℝ E} {P : ℙ ℝ E → Prop} :
    l ∈ starFilter L a b c P ↔ l ∈ L ∧ l ≠ a ∧ l ≠ b ∧ l ≠ c ∧ P l := by
  classical
  dsimp [starFilter]; simp [mem_sdiff, mem_insert, mem_singleton, not_or, and_assoc]

/-- Lines in `L \ {a, b, c}` orthogonal only to `a`. -/
noncomputable def starDecompA (L : Finset (ℙ ℝ E)) (a b c : ℙ ℝ E) : Finset (ℙ ℝ E) :=
  starFilter L a b c fun l ↦ LineOrthogonal l a ∧ ¬ LineOrthogonal l b ∧ ¬ LineOrthogonal l c
/-- Lines in `L \ {a, b, c}` orthogonal only to `b`. -/
noncomputable def starDecompB (L : Finset (ℙ ℝ E)) (a b c : ℙ ℝ E) : Finset (ℙ ℝ E) :=
  starFilter L a b c fun l ↦ ¬ LineOrthogonal l a ∧ LineOrthogonal l b ∧ ¬ LineOrthogonal l c
/-- Lines in `L \ {a, b, c}` orthogonal only to `c`. -/
noncomputable def starDecompC (L : Finset (ℙ ℝ E)) (a b c : ℙ ℝ E) : Finset (ℙ ℝ E) :=
  starFilter L a b c fun l ↦ ¬ LineOrthogonal l a ∧ ¬ LineOrthogonal l b ∧ LineOrthogonal l c
/-- Lines in `L \ {a, b, c}` orthogonal to all three of `a, b, c`. -/
noncomputable def starDecompD (L : Finset (ℙ ℝ E)) (a b c : ℙ ℝ E) : Finset (ℙ ℝ E) :=
  starFilter L a b c fun l ↦ LineOrthogonal l a ∧ LineOrthogonal l b ∧ LineOrthogonal l c

@[simp] theorem mem_starDecompA {L : Finset (ℙ ℝ E)} {a b c l : ℙ ℝ E} :
    l ∈ starDecompA L a b c ↔ l ∈ L ∧ l ≠ a ∧ l ≠ b ∧ l ≠ c ∧
      LineOrthogonal l a ∧ ¬ LineOrthogonal l b ∧ ¬ LineOrthogonal l c := mem_starFilter
@[simp] theorem mem_starDecompB {L : Finset (ℙ ℝ E)} {a b c l : ℙ ℝ E} :
    l ∈ starDecompB L a b c ↔ l ∈ L ∧ l ≠ a ∧ l ≠ b ∧ l ≠ c ∧
      ¬ LineOrthogonal l a ∧ LineOrthogonal l b ∧ ¬ LineOrthogonal l c := mem_starFilter
@[simp] theorem mem_starDecompC {L : Finset (ℙ ℝ E)} {a b c l : ℙ ℝ E} :
    l ∈ starDecompC L a b c ↔ l ∈ L ∧ l ≠ a ∧ l ≠ b ∧ l ≠ c ∧
      ¬ LineOrthogonal l a ∧ ¬ LineOrthogonal l b ∧ LineOrthogonal l c := mem_starFilter
@[simp] theorem mem_starDecompD {L : Finset (ℙ ℝ E)} {a b c l : ℙ ℝ E} :
    l ∈ starDecompD L a b c ↔ l ∈ L ∧ l ≠ a ∧ l ≠ b ∧ l ≠ c ∧
      LineOrthogonal l a ∧ LineOrthogonal l b ∧ LineOrthogonal l c := mem_starFilter

theorem starDecomp_disjoint [DecidableEq (ℙ ℝ E)] {L : Finset (ℙ ℝ E)} {a b c : ℙ ℝ E} :
    Disjoint {a, b, c} (starDecompA L a b c) ∧ Disjoint {a, b, c} (starDecompB L a b c) ∧
    Disjoint {a, b, c} (starDecompC L a b c) ∧ Disjoint {a, b, c} (starDecompD L a b c) ∧
    Disjoint (starDecompA L a b c) (starDecompB L a b c) ∧
    Disjoint (starDecompA L a b c) (starDecompC L a b c) ∧
    Disjoint (starDecompA L a b c) (starDecompD L a b c) ∧
    Disjoint (starDecompB L a b c) (starDecompC L a b c) ∧
    Disjoint (starDecompB L a b c) (starDecompD L a b c) ∧
    Disjoint (starDecompC L a b c) (starDecompD L a b c) := by
  simp only [disjoint_left, mem_insert, mem_singleton, mem_starDecompA, mem_starDecompB,
    mem_starDecompC, mem_starDecompD]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro l h1 h2 <;> tauto

theorem starDecomp_union_eq [DecidableEq (ℙ ℝ E)] {L : Finset (ℙ ℝ E)} {a b c : ℙ ℝ E}
    (hL : IsLineSystem L) (hS : IsStar {a, b, c}) (hsub : {a, b, c} ⊆ L) :
    {a, b, c} ∪ starDecompA L a b c ∪ starDecompB L a b c ∪
      starDecompC L a b c ∪ starDecompD L a b c = L := by
  classical
  obtain ⟨hab, hac, hbc⟩ := card_three_ne hS.card_eq_three
  ext l; simp only [mem_union, mem_starDecompA, mem_starDecompB, mem_starDecompC, mem_starDecompD]
  refine ⟨fun h ↦ ?_, fun hlL ↦ ?_⟩
  · rcases h with ((((hl | hl) | hl) | hl) | hl); exacts [hsub hl, hl.1, hl.1, hl.1, hl.1]
  by_cases hlS : l ∈ ({a, b, c} : Finset (ℙ ℝ E))
  · left; left; left; left; exact hlS
  · have h13 := star_orthogonality_one_or_three hL hS hsub (mem_sdiff.mpr ⟨hlL, hlS⟩)
    rw [card_filter, sum_insert (by simp [hab, hac]), sum_insert (by simp [hbc]), sum_singleton]
      at h13
    have hne : l ≠ a ∧ l ≠ b ∧ l ≠ c := by simpa [mem_insert, mem_singleton, not_or] using hlS
    by_cases ha : LineOrthogonal l a <;> by_cases hb : LineOrthogonal l b <;>
      by_cases hc : LineOrthogonal l c <;> simp only [ha, hb, hc, ite_true, ite_false] at h13
    · right; exact ⟨hlL, hne.1, hne.2.1, hne.2.2, ha, hb, hc⟩
    all_goals try omega
    · left; left; left; right; exact ⟨hlL, hne.1, hne.2.1, hne.2.2, ha, hb, hc⟩
    · left; left; right; exact ⟨hlL, hne.1, hne.2.1, hne.2.2, ha, hb, hc⟩
    · left; right; exact ⟨hlL, hne.1, hne.2.1, hne.2.2, ha, hb, hc⟩

/-! ### 2. Properties 1–4 of the Star-Decomposition -/

private structure DecompARep {a b c : ℙ ℝ E} (F : StarFrame a b c) (x : ℙ ℝ E) where
  (u : E) (h0 : u ≠ 0) (nu : ‖u‖ = 1) (eq : mk ℝ u h0 = x)
  (ia : ⟪u, F.ua⟫_ℝ = 0) (ib : ⟪u, F.ub⟫_ℝ = 1 / 2) (ic : ⟪u, F.uc⟫_ℝ = -(1 / 2))

private lemma starFrame_repA [DecidableEq (ℙ ℝ E)] {L : Finset (ℙ ℝ E)} {a b c x : ℙ ℝ E}
    (hL : IsLineSystem L) (hsub : {a, b, c} ⊆ L) (F : StarFrame a b c)
    (hx : x ∈ starDecompA L a b c) : Nonempty (DecompARep F x) := by
  rcases mem_starDecompA.mp hx with ⟨hxL, _, hxb, _, hoa, hob, _⟩
  obtain ⟨ux, hx0, nx, hmk, huxb⟩ := exists_unitRep_inner_half F.nb F.hb (1 / 2) (Or.inl rfl)
    (F.eb ▸ (hL.cosine_eq_zero_or_half hxL (hsub (by simp)) hxb).resolve_left hob)
  have huxa : ⟪ux, F.ua⟫_ℝ = 0 := by
    rw [← lineOrthogonal_mk ux F.ua hx0 F.ha, hmk, F.ea]; exact hoa
  exact ⟨⟨ux, hx0, nx, hmk, huxa, huxb, by linarith [sf_sum_inner F ux]⟩⟩

private lemma starFrame_mem_decompA [DecidableEq (ℙ ℝ E)] {L : Finset (ℙ ℝ E)} {a b c : ℙ ℝ E}
    (hS : IsStar {a, b, c}) (F : StarFrame a b c) {w : E} (hw : w ≠ 0) (hwL : mk ℝ w hw ∈ L)
    (hwa : ⟪w, F.ua⟫_ℝ = 0) (hwb : ⟪w, F.ub⟫_ℝ ≠ 0) (hwc : ⟪w, F.uc⟫_ℝ ≠ 0) :
    mk ℝ w hw ∈ starDecompA L a b c := by
  have hEqui := hS.isEquiangularWith; obtain ⟨hab, hac, _⟩ := card_three_ne hS.card_eq_three
  have ho_a : LineOrthogonal (mk ℝ w hw) a := F.ea ▸ (lineOrthogonal_mk _ _ _ _).mpr hwa
  refine mem_starDecompA.mpr ⟨hwL, fun e ↦ not_lineOrthogonal_self _ (e ▸ ho_a), fun e ↦ ?_,
    fun e ↦ ?_, ho_a, by rw [← F.eb, lineOrthogonal_mk]; exact hwb,
    by rw [← F.ec, lineOrthogonal_mk]; exact hwc⟩
  · have := hEqui.lineCosine_eq (by simp : a ∈ _) (by simp : b ∈ _) hab
    rw [← e, (lineOrthogonal_iff _ _).mp (lineOrthogonal_comm.mp ho_a)] at this; norm_num at this
  · have := hEqui.lineCosine_eq (by simp : a ∈ _) (by simp : c ∈ _) hac
    rw [← e, (lineOrthogonal_iff _ _).mp (lineOrthogonal_comm.mp ho_a)] at this; norm_num at this

private lemma star_step_mem_closed [DecidableEq (ℙ ℝ E)] {M : Finset (ℙ ℝ E)}
    (hM : IsStarClosed M) {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) (nu : ‖u‖ = 1) (nv : ‖v‖ = 1)
    (huv : ⟪u, v⟫_ℝ = 1 / 2) (hp : mk ℝ u hu ∈ M) (hq : mk ℝ v hv ∈ M) :
    ∃ hw : v - u ≠ 0, ‖v - u‖ = 1 ∧ mk ℝ (v - u) hw ∈ M ∧
      IsStar {mk ℝ u hu, mk ℝ v hv, mk ℝ (v - u) hw} := by
  have nw : ‖v - u‖ = 1 := norm1_sq <| by
    rw [norm_sub_sq_real, nv, nu, one_pow, real_inner_comm, huv]; linarith
  have hw := nz_norm1 nw
  have hst0 := isStar_of_unit_sum_zero hu (neg_ne_zero.mpr hv) hw nu (norm_neg v ▸ nv) nw
    (by abel)
  rw [mk_neg_eq hv] at hst0
  exact ⟨hw, nw, ((isStarClosed_iff M).mp hM).2 _ hp _ hq _ (card_three_ne hst0.card_eq_three).1
    (by rw [lineCosine_eq_abs_inner_of_unit nu nv, huv]; norm_num) hst0, hst0⟩

private lemma mem_starClosed_middle [DecidableEq (ℙ ℝ E)] {M : Finset (ℙ ℝ E)}
    (hM : IsStarClosed M) {p q r : ℙ ℝ E} (hp : p ∈ M) (hr : r ∈ M) (hst : IsStar {p, q, r}) :
    q ∈ M := by
  have hpr := (card_three_ne hst.card_eq_three).2.1
  have hst' : IsStar {p, r, q} := by convert hst using 1; ext; simp; tauto
  exact ((isStarClosed_iff M).mp hM).2 p hp r hr q hpr
    (hst.isEquiangularWith.lineCosine_eq (by simp) (by simp) hpr) hst'

private lemma starDecompC_subset_starClosure [DecidableEq (ℙ ℝ E)] {L : Finset (ℙ ℝ E)}
    {a b c : ℙ ℝ E} (hL : IsStarClosed L) (hS : IsStar {a, b, c}) (hsub : {a, b, c} ⊆ L) :
    starDecompC L a b c ⊆ starClosure ({a, b, c} ∪ starDecompA L a b c) := fun x hx ↦ by
  classical
  have hL1_sc : IsStarClosed (starClosure ({a, b, c} ∪ starDecompA L a b c)) :=
    isStarClosed_starClosure
      (hL.isLineSystem.subset (union_subset hsub fun y hy ↦ (mem_starDecompA.mp hy).1))
  obtain ⟨F⟩ := starFrame_of_isStar hS
  rcases mem_starDecompC.mp hx with ⟨hxL, _, hxb, _, _, hnob, hoc⟩
  obtain ⟨v, hv, nv, hmk, hvb⟩ := exists_unitRep_inner_half F.nb F.hb (-(1 / 2)) (Or.inr rfl)
    (F.eb ▸ (hL.isLineSystem.cosine_eq_zero_or_half hxL (hsub (by simp)) hxb).resolve_left hnob)
  have hvc : ⟪v, F.uc⟫_ℝ = 0 := by rw [← lineOrthogonal_mk v F.uc hv F.hc, hmk, F.ec]; exact hoc
  have hva : ⟪v, F.ua⟫_ℝ = 1 / 2 := by linarith [sf_sum_inner F v]
  obtain ⟨hw, _, hwL, hst⟩ := star_step_mem_closed hL (neg_ne_zero.mpr hv) F.hb
    (norm_neg v ▸ nv) F.nb (by rw [inner_neg_left, hvb]; ring) ((mk_neg_eq hv).trans hmk ▸ hxL)
    (F.eb.symm ▸ hsub (by simp))
  have hwA := starFrame_mem_decompA hS F hw hwL
    (by rw [inner_sub_left, inner_neg_left, real_inner_comm F.ua F.ub, (sf_inners F).1, hva]
        ring)
    (by rw [inner_sub_left, inner_neg_left, real_inner_self_eq_norm_mul_norm, F.nb, hvb]
        norm_num)
    (by rw [inner_sub_left, inner_neg_left, (sf_inners F).2.2, hvc]; norm_num)
  exact mem_starClosed_middle hL1_sc (p := b) (r := mk ℝ (F.ub - -v) hw)
    (subset_starClosure _ (mem_union_left _ (by simp)))
    (subset_starClosure _ (mem_union_right _ hwA))
    (by convert hst using 1; ext; simp only [mk_neg_eq hv, hmk, F.eb, mem_insert, mem_singleton]
        tauto)

/-- Property 1: If `L` is an indecomposable star-closed line system containing `{a, b, c}`, then
`L` is the star-closure of `{a, b, c} ∪ starDecompA L a b c`. -/
theorem starClosure_star_union_decompA_eq [DecidableEq (ℙ ℝ E)] {L : Finset (ℙ ℝ E)}
    {a b c : ℙ ℝ E} (hL : IsStarClosed L) (hInd : IsIndecomposable L)
    (hS : IsStar {a, b, c}) (hsub : {a, b, c} ⊆ L) :
    starClosure ({a, b, c} ∪ starDecompA L a b c) = L := by
  classical
  let S : Finset (ℙ ℝ E) := {a, b, c}; let A := starDecompA L a b c; let L₁ := starClosure (S ∪ A)
  have hSA_sub : S ∪ A ⊆ L := union_subset hsub fun x hx ↦ (mem_starDecompA.mp hx).1
  have hL1_sub : L₁ ⊆ L := starClosure_minimal hSA_sub hL
  have hL1_sc := isStarClosed_starClosure (hL.isLineSystem.subset hSA_sub)
  have hS_sub : S ⊆ L₁ := Subset.trans subset_union_left (subset_starClosure _)
  have hA_sub : A ⊆ L₁ := Subset.trans subset_union_right (subset_starClosure _)
  have hC_sub : starDecompC L a b c ⊆ L₁ := starDecompC_subset_starClosure hL hS hsub
  have hB_sub : starDecompB L a b c ⊆ L₁ := by
    have hS' : ({a, c, b} : Finset (ℙ ℝ E)) = {a, b, c} := by ext; simp; tauto
    have h := starDecompC_subset_starClosure hL (hS'.symm ▸ hS) (hS'.symm ▸ hsub)
    rwa [show starDecompA L a c b = A by ext; simp [A]; tauto,
      show starDecompC L a c b = starDecompB L a b c by ext; simp; tauto, hS'] at h
  obtain ⟨F⟩ := starFrame_of_isStar hS; by_contra hne; apply (isIndecomposable_iff L).mp hInd
  refine ⟨L₁, L \ L₁, ⟨a, hS_sub (by simp [S])⟩,
    sdiff_nonempty.mpr (fun h ↦ hne (Subset.antisymm hL1_sub h)),
    disjoint_sdiff_self_right, union_sdiff_of_subset hL1_sub, fun x hx1 y hy2 ↦ ?_⟩
  obtain ⟨hyL, hyn1⟩ := mem_sdiff.mp hy2
  have hyD : y ∈ starDecompD L a b c := by
    have hyU : y ∈ S ∪ A ∪ starDecompB L a b c ∪ starDecompC L a b c ∪ starDecompD L a b c := by
      rwa [starDecomp_union_eq hL.isLineSystem hS hsub]
    simp only [mem_union] at hyU; rcases hyU with ((((h | h) | h) | h) | h)
    exacts [absurd (hS_sub h) hyn1, absurd (hA_sub h) hyn1, absurd (hB_sub h) hyn1,
      absurd (hC_sub h) hyn1, h]
  obtain ⟨_, _, _, _, hya, hyb, hyc⟩ := mem_starDecompD.mp hyD
  have hSA_y (m : ℙ ℝ E) (hm : m ∈ S ∪ A) : LineOrthogonal m y := by
    rcases mem_union.mp hm with hmS | hmA
    · simp only [S, mem_insert, mem_singleton] at hmS
      rcases hmS with rfl | rfl | rfl <;> exact lineOrthogonal_comm.mp (by assumption)
    · by_contra hno; obtain ⟨rx⟩ := starFrame_repA hL.isLineSystem hsub F hmA
      have hcos_ym : lineCosine y m = 1 / 2 := (hL.isLineSystem.cosine_eq_zero_or_half hyL
        (hSA_sub (mem_union_right _ hmA)) (fun h ↦ hyn1 (h ▸ hA_sub hmA))).resolve_left
        (fun ho ↦ hno (lineOrthogonal_comm.mp ho))
      obtain ⟨uy, hy0, ny, hmky, huyx⟩ := exists_unitRep_inner_half rx.nu rx.h0 (1 / 2)
        (Or.inl rfl) (rx.eq.symm ▸ hcos_ym)
      obtain ⟨hw, _, hwL, hst⟩ := star_step_mem_closed hL hy0 rx.h0 ny rx.nu huyx
        (hmky ▸ hyL) (rx.eq.symm ▸ hSA_sub (mem_union_right _ hmA))
      have hy0_f {z : E} {hz : z ≠ 0} {q : ℙ ℝ E} (hq : mk ℝ z hz = q)
          (ho : LineOrthogonal y q) : ⟪uy, z⟫_ℝ = 0 :=
        (lineOrthogonal_mk _ _ hy0 hz).mp (by rwa [hmky, hq])
      have hdiffA : mk ℝ (rx.u - uy) hw ∈ A := starFrame_mem_decompA hS F hw hwL
        (by rw [inner_sub_left, rx.ia, hy0_f F.ea hya, sub_zero])
        (by rw [inner_sub_left, rx.ib, hy0_f F.eb hyb, sub_zero]; norm_num)
        (by rw [inner_sub_left, rx.ic, hy0_f F.ec hyc, sub_zero]; norm_num)
      exact hyn1 (mem_starClosed_middle hL1_sc (hA_sub hmA) (hA_sub hdiffA)
        (by convert hst using 1; ext; simp only [rx.eq, hmky, mem_insert, mem_singleton]; tauto))
  rw [lineOrthogonal_iff_forall_mem_submodule]; intro u hu v hv
  have hspan0 : ∀ w ∈ span ℝ (⋃ m ∈ S ∪ A, (m.submodule : Set E)), ⟪w, v⟫_ℝ = 0 := fun w hw ↦ by
    induction hw using span_induction with
    | mem _ hx => rcases Set.mem_iUnion₂.mp hx with ⟨m, hm, hxm⟩
                  exact (lineOrthogonal_iff_forall_mem_submodule m y).mp (hSA_y m hm) _ hxm v hv
    | zero => exact inner_zero_left v
    | add _ _ _ _ ha' hb' => rw [inner_add_left, ha', hb', add_zero]
    | smul _ _ _ ha' => rw [real_inner_smul_left, ha', mul_zero]
  exact hspan0 u (submodule_le_span_of_mem_starClosure hx1 hu)

/-- Property 2a: `starDecompA L a b c` is star-free. -/
theorem isStarFree_decompA [DecidableEq (ℙ ℝ E)] {L : Finset (ℙ ℝ E)} {a b c : ℙ ℝ E}
    (hL : IsLineSystem L) (hS : IsStar {a, b, c}) (hsub : {a, b, c} ⊆ L) :
    IsStarFree (starDecompA L a b c) := by
  classical
  refine (isStarFree_iff _).mpr
    ⟨hL.subset fun x hx ↦ (mem_starDecompA.mp hx).1, fun S' hS'A hS' ↦ ?_⟩
  obtain ⟨F⟩ := starFrame_of_isStar hS
  rcases (isStar_iff S').mp hS' with ⟨_, v₁, v₂, v₃, hv₁, hv₂, hv₃, nv₁, nv₂, nv₃, rfl, hsum⟩
  have hh {v : E} (hv : v ≠ 0) (nv : ‖v‖ = 1) (hvA : mk ℝ v hv ∈ starDecompA L a b c) :
      ⟪v, F.ub⟫_ℝ = 1 / 2 ∨ ⟪v, F.ub⟫_ℝ = -(1 / 2) := by
    obtain ⟨hxL, _, hxb, _, _, hob, _⟩ := mem_starDecompA.mp hvA
    exact inner_pm_half nv F.nb
      (F.eb ▸ (hL.cosine_eq_zero_or_half hxL (hsub (by simp)) hxb).resolve_left hob)
  have hsum0 : ⟪v₁, F.ub⟫_ℝ + ⟪v₂, F.ub⟫_ℝ + ⟪v₃, F.ub⟫_ℝ = 0 := by
    rw [← inner_add_left, ← inner_add_left, hsum, inner_zero_left]
  rcases hh hv₁ nv₁ (hS'A (by simp)) with e1 | e1 <;>
    rcases hh hv₂ nv₂ (hS'A (by simp)) with e2 | e2 <;>
    rcases hh hv₃ nv₃ (hS'A (by simp)) with e3 | e3 <;> linarith

private lemma decompA_canonical_nonneg {L : Finset (ℙ ℝ E)} (hL : IsLineSystem L)
    {a b c x y : ℙ ℝ E} (F : StarFrame a b c) (rx : DecompARep F x) (ry : DecompARep F y)
    (hxL : x ∈ L) (hyL : y ∈ L) :
    0 ≤ ⟪rx.u, ry.u⟫_ℝ ∧ (x ≠ y → ⟪rx.u, ry.u⟫_ℝ = 0 ∨ ⟪rx.u, ry.u⟫_ℝ = 1 / 2) := by
  by_cases hxy : x = y
  · refine ⟨?_, fun h ↦ absurd hxy h⟩
    rcases eq_or_eq_neg_of_unit_mem_submodule rx.nu ry.nu (mem_sub_of_mk_eq rx.eq)
        (mem_sub_of_mk_eq (ry.eq.trans hxy.symm)) with h | h
    · rw [h, real_inner_self_eq_norm_mul_norm, rx.nu]; norm_num
    · have := ry.ib; rw [h, inner_neg_left, rx.ib] at this; norm_num at this
  · have hcos := hL.cosine_eq_zero_or_half hxL hyL hxy; rw [← rx.eq, ← ry.eq] at hcos
    rcases hcos with h0 | hh
    · rw [lineOrthogonal_mk] at h0; exact ⟨le_of_eq h0.symm, fun _ ↦ Or.inl h0⟩
    · rcases inner_pm_half rx.nu ry.nu hh with hpos | hneg
      · exact ⟨by linarith, fun _ ↦ Or.inr hpos⟩
      · exfalso
        have hsq : ‖rx.u + ry.u - F.ub‖ ^ 2 = 0 := by
          rw [norm_sub_sq_real, norm_add_sq_real, inner_add_left, rx.nu, ry.nu, F.nb,
            rx.ib, ry.ib, hneg]; norm_num
        have hin := congrArg (⟪·, F.ua⟫_ℝ)
          (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)))
        rw [inner_add_left, rx.ia, ry.ia, add_zero, real_inner_comm, (sf_inners F).1] at hin
        norm_num at hin

/-- Property 2b: `starDecompA L a b c` admits unit representatives with all pairwise inner
products non-negative. -/
theorem nonneg_inner_rep_of_decompA [DecidableEq (ℙ ℝ E)] {L : Finset (ℙ ℝ E)} {a b c : ℙ ℝ E}
    (hL : IsLineSystem L) (hS : IsStar {a, b, c}) (hsub : {a, b, c} ⊆ L) :
    ∃ u : starDecompA L a b c → E,
      (∀ x, ‖u x‖ = 1 ∧ ∃ hx : u x ≠ 0, mk ℝ (u x) hx = x.1) ∧ ∀ x y, 0 ≤ ⟪u x, u y⟫_ℝ := by
  obtain ⟨F⟩ := starFrame_of_isStar hS
  let rep : ∀ x : starDecompA L a b c, DecompARep F x.1 :=
    fun x ↦ Classical.choice (starFrame_repA hL hsub F x.2)
  exact ⟨fun x ↦ (rep x).u, fun x ↦ ⟨(rep x).nu, (rep x).h0, (rep x).eq⟩,
    fun x y ↦ (decompA_canonical_nonneg hL F (rep x) (rep y)
      (mem_starDecompA.mp x.2).1 (mem_starDecompA.mp y.2).1).1⟩

/-- A triad is a set of three mutually orthogonal lines. -/
def IsTriad (T : Finset (ℙ ℝ E)) : Prop :=
  T.card = 3 ∧ ∀ l₁ ∈ T, ∀ l₂ ∈ T, l₁ ≠ l₂ → LineOrthogonal l₁ l₂
theorem isTriad_def (T : Finset (ℙ ℝ E)) :
    IsTriad T ↔ T.card = 3 ∧ ∀ l₁ ∈ T, ∀ l₂ ∈ T, l₁ ≠ l₂ → LineOrthogonal l₁ l₂ := by rfl
theorem isTriad_iff [DecidableEq (ℙ ℝ E)] (T : Finset (ℙ ℝ E)) :
    IsTriad T ↔ ∃ l₁ l₂ l₃, l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₂ ≠ l₃ ∧
      T = {l₁, l₂, l₃} ∧ LineOrthogonal l₁ l₂ ∧ LineOrthogonal l₁ l₃ ∧ LineOrthogonal l₂ l₃ := by
  constructor
  · rintro ⟨hcard, horth⟩; obtain ⟨l₁, l₂, l₃, h12, h13, h23, rfl⟩ := card_eq_three.mp hcard
    exact ⟨l₁, l₂, l₃, h12, h13, h23, rfl, horth _ (by simp) _ (by simp) h12,
      horth _ (by simp) _ (by simp) h13, horth _ (by simp) _ (by simp) h23⟩
  · rintro ⟨l₁, l₂, l₃, h12, h13, h23, rfl, o12, o13, o23⟩
    refine ⟨card_eq_three.mpr ⟨_, _, _, h12, h13, h23, rfl⟩, fun a ha b hb hab ↦ ?_⟩
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> try exact absurd rfl hab
    all_goals first | exact o12 | exact o13 | exact o23 |
      exact lineOrthogonal_comm.mp o12 | exact lineOrthogonal_comm.mp o13 |
      exact lineOrthogonal_comm.mp o23

private lemma triad_rep_sum [DecidableEq (ℙ ℝ E)] {L : Finset (ℙ ℝ E)} {a b c x y : ℙ ℝ E}
    (hL : IsStarClosed L) (hS : IsStar {a, b, c}) (hsub : {a, b, c} ⊆ L) (F : StarFrame a b c)
    (rx : DecompARep F x) (ry : DecompARep F y) (hx : x ∈ starDecompA L a b c)
    (hy : y ∈ starDecompA L a b c) (horth : LineOrthogonal x y) :
    ∃ hw : F.ub - rx.u - ry.u - F.uc ≠ 0, ‖F.ub - rx.u - ry.u - F.uc‖ = 1 ∧
      mk ℝ (F.ub - rx.u - ry.u - F.uc) hw ∈ starDecompA L a b c ∧
      IsTriad {x, y, mk ℝ (F.ub - rx.u - ry.u - F.uc) hw} ∧
      ∀ {z : ℙ ℝ E} (rz : DecompARep F z), IsTriad {x, y, z} →
        rz.u = F.ub - rx.u - ry.u - F.uc := by
  have huxy : ⟪rx.u, ry.u⟫_ℝ = 0 := by
    rw [← lineOrthogonal_mk rx.u ry.u rx.h0 ry.h0, rx.eq, ry.eq]; exact horth
  obtain ⟨hab_in, hac_in, hbc_in⟩ := sf_inners F
  obtain ⟨hv1, nv1, hv1L, _⟩ := star_step_mem_closed hL rx.h0 F.hb rx.nu F.nb rx.ib
    (rx.eq.symm ▸ (mem_starDecompA.mp hx).1) (F.eb.symm ▸ hsub (by simp))
  obtain ⟨hv2, nv2, hv2L, _⟩ := star_step_mem_closed hL ry.h0 hv1 ry.nu nv1
    (by rw [inner_sub_right, ry.ib, real_inner_comm, huxy, sub_zero])
    (ry.eq.symm ▸ (mem_starDecompA.mp hy).1) hv1L
  obtain ⟨hw, nw, hwL, _⟩ := star_step_mem_closed hL F.hc hv2 F.nc nv2
    (by simp only [inner_sub_right]; linarith [real_inner_comm F.uc F.ub,
          real_inner_comm F.uc rx.u, real_inner_comm F.uc ry.u, hbc_in, rx.ic, ry.ic])
    (F.ec.symm ▸ hsub (by simp)) hv2L
  have hwA := starFrame_mem_decompA hS F hw hwL
    (by simp only [inner_sub_left]; linarith
          [real_inner_comm F.ub F.ua, real_inner_comm F.uc F.ua, hab_in, hac_in, rx.ia, ry.ia])
    (by simp only [inner_sub_left, real_inner_self_eq_norm_mul_norm, F.nb]
        linarith [real_inner_comm F.uc F.ub, hbc_in, rx.ib, ry.ib])
    (by simp only [inner_sub_left, real_inner_self_eq_norm_mul_norm, F.nc]
        linarith [hbc_in, rx.ic, ry.ic])
  have hoxz : LineOrthogonal x (mk ℝ (F.ub - rx.u - ry.u - F.uc) hw) := by
    have hlo := (lineOrthogonal_mk rx.u _ rx.h0 hw).mpr (by
      simp only [inner_sub_right, real_inner_self_eq_norm_mul_norm, rx.nu]
      linarith [rx.ib, rx.ic, huxy])
    rwa [rx.eq] at hlo
  have hoyz : LineOrthogonal y (mk ℝ (F.ub - rx.u - ry.u - F.uc) hw) := by
    have hlo := (lineOrthogonal_mk ry.u _ ry.h0 hw).mpr (by
      simp only [inner_sub_right, real_inner_self_eq_norm_mul_norm, ry.nu]
      linarith [ry.ib, ry.ic, real_inner_comm rx.u ry.u, huxy])
    rwa [ry.eq] at hlo
  refine ⟨hw, nw, hwA, (isTriad_iff _).mpr
    ⟨_, _, _, fun h ↦ not_lineOrthogonal_self _ (h ▸ horth),
      fun h ↦ not_lineOrthogonal_self x (by simp [← h] at hoxz),
      fun h ↦ not_lineOrthogonal_self y (by simp [← h] at hoyz), rfl, horth, hoxz, hoyz⟩,
    fun {z} rz hT ↦ ?_⟩
  obtain ⟨_, hxz, hyz⟩ := card_three_ne ((isTriad_def _).mp hT).1
  have huzx : ⟪rz.u, rx.u⟫_ℝ = 0 := by
    rw [← lineOrthogonal_mk rz.u rx.u rz.h0 rx.h0, rz.eq, rx.eq]
    exact ((isTriad_def _).mp hT).2 z (by simp) x (by simp) hxz.symm
  have huzy : ⟪rz.u, ry.u⟫_ℝ = 0 := by
    rw [← lineOrthogonal_mk rz.u ry.u rz.h0 ry.h0, rz.eq, ry.eq]
    exact ((isTriad_def _).mp hT).2 z (by simp) y (by simp) hyz.symm
  have hsq : ‖rz.u - (F.ub - rx.u - ry.u - F.uc)‖ ^ 2 = 0 := by
    have hw_in : ⟪rz.u, F.ub - rx.u - ry.u - F.uc⟫_ℝ = 1 := by
      simp only [inner_sub_right]; linarith [rz.ib, rz.ic, huzx, huzy]
    rw [norm_sub_sq_real, rz.nu, nw, hw_in]; norm_num
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

/-- Property 3: Any two distinct orthogonal lines in `starDecompA L a b c` extend uniquely to a
triad in `starDecompA L a b c`. -/
theorem existsUnique_triad_of_orthogonal [DecidableEq (ℙ ℝ E)] {L : Finset (ℙ ℝ E)}
    {a b c x y : ℙ ℝ E} (hL : IsStarClosed L) (hS : IsStar {a, b, c}) (hsub : {a, b, c} ⊆ L)
    (hx : x ∈ starDecompA L a b c) (hy : y ∈ starDecompA L a b c) (horth : LineOrthogonal x y) :
    ∃! z : ℙ ℝ E, z ∈ starDecompA L a b c ∧ IsTriad {x, y, z} := by
  obtain ⟨F⟩ := starFrame_of_isStar hS
  obtain ⟨rx⟩ := starFrame_repA hL.isLineSystem hsub F hx
  obtain ⟨ry⟩ := starFrame_repA hL.isLineSystem hsub F hy
  obtain ⟨_, _, hwA, hT, huniq⟩ := triad_rep_sum hL hS hsub F rx ry hx hy horth
  refine ⟨_, ⟨hwA, hT⟩, fun z ⟨hzA, hTz⟩ ↦ ?_⟩
  obtain ⟨rz⟩ := starFrame_repA hL.isLineSystem hsub F hzA; rw [← rz.eq]; simp [huniq rz hTz]

/-- Property 4: Every triad `T ⊆ starDecompA L a b c` and every line `p ∈ starDecompA L a b c \ T`
has a unique line in `T` orthogonal to `p`. -/
theorem weak_gq_of_triads [DecidableEq (ℙ ℝ E)] {L : Finset (ℙ ℝ E)} {a b c : ℙ ℝ E}
    (hL : IsStarClosed L) (hS : IsStar {a, b, c}) (hsub : {a, b, c} ⊆ L) {T : Finset (ℙ ℝ E)}
    (hT : IsTriad T) (hTA : T ⊆ starDecompA L a b c) {p : ℙ ℝ E}
    (hp : p ∈ starDecompA L a b c \ T) : ∃! q ∈ T, LineOrthogonal p q := by
  classical
  obtain ⟨l₁, l₂, l₃, h12, h13, h23, rfl, o12, o13, o23⟩ := (isTriad_iff T).mp hT
  obtain ⟨hpA, hpT⟩ := mem_sdiff.mp hp; obtain ⟨F⟩ := starFrame_of_isStar hS
  obtain ⟨r1⟩ := starFrame_repA hL.isLineSystem hsub F (hTA (by simp : l₁ ∈ _))
  obtain ⟨r2⟩ := starFrame_repA hL.isLineSystem hsub F (hTA (by simp : l₂ ∈ _))
  obtain ⟨r3⟩ := starFrame_repA hL.isLineSystem hsub F (hTA (by simp : l₃ ∈ _))
  obtain ⟨rp⟩ := starFrame_repA hL.isLineSystem hsub F hpA
  obtain ⟨_, _, _, _, huniq⟩ :=
    triad_rep_sum hL hS hsub F r1 r2 (hTA (by simp)) (hTA (by simp)) o12
  have hu3_eq := huniq r3 ((isTriad_iff _).mpr ⟨_, _, _, h12, h13, h23, rfl, o12, o13, o23⟩)
  have hsum1 : ⟪rp.u, r1.u⟫_ℝ + ⟪rp.u, r2.u⟫_ℝ + ⟪rp.u, r3.u⟫_ℝ = 1 := by
    rw [← inner_add_right, ← inner_add_right, show r1.u + r2.u + r3.u = F.ub - F.uc by
      rw [hu3_eq]; abel, inner_sub_right, rp.ib, rp.ic]; norm_num
  have hstep {q : ℙ ℝ E} (rq : DecompARep F q) (hqT : q ∈ ({l₁, l₂, l₃} : Finset _)) :
      (⟪rp.u, rq.u⟫_ℝ = 0 ∨ ⟪rp.u, rq.u⟫_ℝ = 1 / 2) ∧ (LineOrthogonal p q ↔ ⟪rp.u, rq.u⟫_ℝ = 0) :=
    ⟨(decompA_canonical_nonneg hL.isLineSystem F rp rq (mem_starDecompA.mp hpA).1
      (mem_starDecompA.mp (hTA hqT)).1).2 (fun h ↦ hpT (h ▸ hqT)), by
      have hlo := lineOrthogonal_mk rp.u rq.u rp.h0 rq.h0; rwa [rp.eq, rq.eq] at hlo⟩
  obtain ⟨d1, o1⟩ := hstep r1 (by simp); obtain ⟨d2, o2⟩ := hstep r2 (by simp)
  obtain ⟨d3, o3⟩ := hstep r3 (by simp)
  rcases d1 with e1 | e1 <;> rcases d2 with e2 | e2 <;> rcases d3 with e3 | e3 <;> try linarith
  all_goals
    first
    | refine ⟨l₁, ⟨by simp, o1.mpr e1⟩, fun q ⟨hq, hoq⟩ ↦ ?_⟩
    | refine ⟨l₂, ⟨by simp, o2.mpr e2⟩, fun q ⟨hq, hoq⟩ ↦ ?_⟩
    | refine ⟨l₃, ⟨by simp, o3.mpr e3⟩, fun q ⟨hq, hoq⟩ ↦ ?_⟩
    rcases (by simpa using hq : q = _ ∨ q = _ ∨ q = _) with rfl | rfl | rfl
    all_goals first | rfl | (exact absurd (o1.mp hoq) (by rw [e1]; norm_num)) |
      (exact absurd (o2.mp hoq) (by rw [e2]; norm_num)) |
      (exact absurd (o3.mp hoq) (by rw [e3]; norm_num))

/-! ### 3. Graph Representations and the `A₁` Counterexample -/

/-- A finite set of lines `A` represents a graph `G` if `A` admits `√2`-length representatives
whose off-diagonal Gram matrix equals the adjacency matrix of `G`. -/
def RepresentsGraph (A : Finset (ℙ ℝ E)) {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (f : V ≃ A) (v : V → E),
    (∀ x : V, ‖v x‖ ^ 2 = 2 ∧ ∃ hx : v x ≠ 0, mk ℝ (v x) hx = (f x).1) ∧
    ∀ x y : V, x ≠ y → (G.Adj x y → ⟪v x, v y⟫_ℝ = 1) ∧ (¬ G.Adj x y → ⟪v x, v y⟫_ℝ = 0)
theorem representsGraph_def (A : Finset (ℙ ℝ E)) {V : Type*} (G : SimpleGraph V) :
    RepresentsGraph A G ↔ ∃ (f : V ≃ A) (v : V → E),
      (∀ x : V, ‖v x‖ ^ 2 = 2 ∧ ∃ hx : v x ≠ 0, mk ℝ (v x) hx = (f x).1) ∧
      ∀ x y : V, x ≠ y → (G.Adj x y → ⟪v x, v y⟫_ℝ = 1) ∧ (¬ G.Adj x y → ⟪v x, v y⟫_ℝ = 0) := by
  rfl
theorem representsGraph_iff {A : Finset (ℙ ℝ E)} {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    RepresentsGraph A G ↔ ∃ (f : V ≃ A) (v : V → E),
      (∀ x : V, ‖v x‖ ^ 2 = 2 ∧ ∃ hx : v x ≠ 0, mk ℝ (v x) hx = (f x).1) ∧
      ∀ x y : V, x ≠ y → ⟪v x, v y⟫_ℝ = if G.Adj x y then 1 else 0 := by
  rw [representsGraph_def]
  constructor <;> rintro ⟨f, v, hv, hadj⟩ <;> refine ⟨f, v, hv, fun x y hne ↦ ?_⟩
  · have h := hadj x y hne; split_ifs with ha <;> [exact h.1 ha; exact h.2 ha]
  · have h := hadj x y hne; split_ifs at h with ha
    · exact ⟨fun _ ↦ h, fun hna ↦ absurd ha hna⟩
    · exact ⟨fun ha' ↦ absurd ha' ha, fun _ ↦ h⟩

theorem isLineSystem_of_representsGraph {A : Finset (ℙ ℝ E)} {V : Type*} {G : SimpleGraph V}
    (hrep : RepresentsGraph A G) : IsLineSystem A := by
  obtain ⟨f, v, hv, hadj⟩ := (representsGraph_def A G).mp hrep
  refine (isLineSystem_iff A).mpr fun l₁ hl₁ l₂ hl₂ hne ↦ ?_
  let x := f.symm ⟨l₁, hl₁⟩; let y := f.symm ⟨l₂, hl₂⟩
  have hxy : x ≠ y := fun h ↦ hne (Subtype.ext_iff.mp (f.symm.injective h))
  obtain ⟨hx2, hx0, hmkx⟩ := hv x; obtain ⟨hy2, hy0, hmky⟩ := hv y
  rw [← (by simpa [x] using hmkx : mk ℝ (v x) hx0 = l₁),
    ← (by simpa [y] using hmky : mk ℝ (v y) hy0 = l₂), lineCosine_mk,
    norm_s2 hx2, norm_s2 hy2, Real.mul_self_sqrt (by norm_num)]
  by_cases ha : G.Adj x y
  · right; rw [(hadj x y hxy).1 ha]; norm_num
  · left; rw [(hadj x y hxy).2 ha]; norm_num

theorem isStarFree_of_representsGraph {A : Finset (ℙ ℝ E)} {V : Type*} {G : SimpleGraph V}
    (hrep : RepresentsGraph A G) : IsStarFree A := by
  classical
  refine (isStarFree_iff A).mpr ⟨isLineSystem_of_representsGraph hrep, fun S hSA hS ↦ ?_⟩
  obtain ⟨f, v, hv, hadj⟩ := (representsGraph_def A G).mp hrep
  rcases (isStar_iff S).mp hS with ⟨hcard, u₁, u₂, u₃, h₁, h₂, h₃, n₁, n₂, n₃, rfl, hsum⟩
  obtain ⟨h12, h13, h23⟩ := card_three_ne hcard
  obtain ⟨i12, i13, i23⟩ := inner_of_sum_zero n₁ n₂ n₃ hsum
  let x₁ := f.symm ⟨mk ℝ u₁ h₁, hSA (by simp)⟩; let x₂ := f.symm ⟨mk ℝ u₂ h₂, hSA (by simp)⟩
  let x₃ := f.symm ⟨mk ℝ u₃ h₃, hSA (by simp)⟩
  have hsc {u : E} (hu : u ≠ 0) (x : V) (hx_eq : (f x).1 = mk ℝ u hu) : ∃ r : ℝ, u = r • v x := by
    obtain ⟨_, hx0, hmkx⟩ := hv x
    have hmem : u ∈ (mk ℝ (v x) hx0).submodule := by rw [hmkx, hx_eq]; exact mem_mk_sub hu
    rw [submodule_mk, mem_span_singleton] at hmem; obtain ⟨r, hr⟩ := hmem; exact ⟨r, hr.symm⟩
  obtain ⟨r₁, hr₁⟩ := hsc h₁ x₁ (congrArg Subtype.val (f.apply_symm_apply _))
  obtain ⟨r₂, hr₂⟩ := hsc h₂ x₂ (congrArg Subtype.val (f.apply_symm_apply _))
  obtain ⟨r₃, hr₃⟩ := hsc h₃ x₃ (congrArg Subtype.val (f.apply_symm_apply _))
  have hneg {u w : E} {x y : V} {ru rw' : ℝ} (eu : u = ru • v x) (ew : w = rw' • v y)
      (hxy : x ≠ y) (hin : ⟪u, w⟫_ℝ = -(1 / 2)) : ru * rw' = -(1 / 2) := by
    rw [eu, ew, real_inner_smul_left, real_inner_smul_right] at hin
    by_cases ha : G.Adj x y
    · rw [(hadj x y hxy).1 ha, mul_one] at hin; linarith
    · rw [(hadj x y hxy).2 ha, mul_zero] at hin; norm_num at hin
  have p12 := hneg hr₁ hr₂ (fun h ↦ h12 (Subtype.ext_iff.mp (f.symm.injective h))) i12
  have p13 := hneg hr₁ hr₃ (fun h ↦ h13 (Subtype.ext_iff.mp (f.symm.injective h))) i13
  have p23 := hneg hr₂ hr₃ (fun h ↦ h23 (Subtype.ext_iff.mp (f.symm.injective h))) i23
  have hsq : (r₁ * r₂ * r₃) ^ 2 = -(1 / 8) := by
    calc (r₁ * r₂ * r₃) ^ 2 = (r₁ * r₂) * (r₁ * r₃) * (r₂ * r₃) := by ring
      _ = -(1 / 8) := by rw [p12, p13, p23]; norm_num
  linarith [sq_nonneg (r₁ * r₂ * r₃)]

theorem nonempty_iso_nonOrthGraph_of_representsGraph {A : Finset (ℙ ℝ E)} {V : Type*}
    {G : SimpleGraph V} (hrep : RepresentsGraph A G) : Nonempty (G ≃g nonOrthGraph A) := by
  obtain ⟨f, v, hv, hadj⟩ := (representsGraph_def A G).mp hrep
  refine ⟨⟨f, fun {x y} ↦ ?_⟩⟩; rw [nonOrthGraph_adj]
  by_cases hxy : x = y
  · subst hxy; exact ⟨fun h ↦ absurd rfl h.1, fun h ↦ absurd rfl (G.ne_of_adj h)⟩
  · obtain ⟨_, hx0, hmkx⟩ := hv x; obtain ⟨_, hy0, hmky⟩ := hv y
    have horth : LineOrthogonal (f x).1 (f y).1 ↔ ⟪v x, v y⟫_ℝ = 0 := by
      rw [← hmkx, ← hmky, lineOrthogonal_mk]
    exact ⟨fun ⟨_, hno⟩ ↦ by by_contra hna; exact hno (horth.mpr ((hadj x y hxy).2 hna)),
      fun ha ↦ ⟨f.injective.ne hxy, fun ho ↦ by
        rw [horth, (hadj x y hxy).1 ha] at ho; norm_num at ho⟩⟩

theorem representsGraph_nonOrthGraph_of_nonneg {A : Finset (ℙ ℝ E)} (hA : IsLineSystem A)
    (hpos : ∃ u : A → E, (∀ x, ‖u x‖ = 1 ∧ ∃ hx : u x ≠ 0, mk ℝ (u x) hx = x.1) ∧
      ∀ x y, 0 ≤ ⟪u x, u y⟫_ℝ) : RepresentsGraph A (nonOrthGraph A) := by
  obtain ⟨u, hu, hnonneg⟩ := hpos
  have hspos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine (representsGraph_def A (nonOrthGraph A)).mpr
    ⟨Equiv.refl A, fun x ↦ Real.sqrt 2 • u x, fun x ↦ ?_, fun x y hxy ↦ ?_⟩
  · obtain ⟨nx, hx0, hmk⟩ := hu x
    exact ⟨by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hspos.le, nx, mul_one,
      Real.sq_sqrt (by norm_num)], smul_ne_zero hspos.ne' hx0,
      (mk_smul_eq hspos.ne' hx0).trans hmk⟩
  · obtain ⟨nx, hx0, hmkx⟩ := hu x; obtain ⟨ny, hy0, hmky⟩ := hu y
    have hcos := hA.cosine_eq_zero_or_half x.2 y.2 (fun h ↦ hxy (Subtype.ext h))
    have hline : lineCosine x.1 y.1 = ⟪u x, u y⟫_ℝ := by
      rw [← hmkx, ← hmky, lineCosine_eq_abs_inner_of_unit nx ny, abs_of_nonneg (hnonneg x y)]
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
      Real.mul_self_sqrt (by norm_num), nonOrthGraph_adj]
    refine ⟨fun ⟨_, hno⟩ ↦ by linarith [hline ▸ hcos.resolve_left hno], fun hna ↦ ?_⟩
    have ho : LineOrthogonal x.1 y.1 := by by_contra hno'; exact hna ⟨hxy, hno'⟩
    rw [lineOrthogonal_iff, hline] at ho; linarith

theorem representsGraph_iff_iso_nonOrthGraph {A : Finset (ℙ ℝ E)} {V : Type*} (G : SimpleGraph V)
    (hA : IsLineSystem A)
    (hpos : ∃ u : A → E, (∀ x, ‖u x‖ = 1 ∧ ∃ hx : u x ≠ 0, mk ℝ (u x) hx = x.1) ∧
      ∀ x y, 0 ≤ ⟪u x, u y⟫_ℝ) :
    RepresentsGraph A G ↔ Nonempty (G ≃g nonOrthGraph A) := by
  refine ⟨nonempty_iso_nonOrthGraph_of_representsGraph, fun ⟨e⟩ ↦ ?_⟩
  obtain ⟨f, v, hv, hadj⟩ := (representsGraph_def A (nonOrthGraph A)).mp
    (representsGraph_nonOrthGraph_of_nonneg hA hpos)
  refine (representsGraph_def A G).mpr ⟨e.toEquiv.trans f, fun x ↦ v (e x), fun x ↦ hv (e x),
    fun x y hxy ↦ ⟨fun ha ↦ (hadj _ _ (e.injective.ne hxy)).1 (e.map_rel_iff.mpr ha),
      fun hna ↦ (hadj _ _ (e.injective.ne hxy)).2 (fun ha ↦ hna (e.map_rel_iff.mp ha))⟩⟩

theorem representsGraph_decompA_nonOrthGraph [DecidableEq (ℙ ℝ E)] {L : Finset (ℙ ℝ E)}
    {a b c : ℙ ℝ E} (hL : IsLineSystem L) (hS : IsStar {a, b, c}) (hsub : {a, b, c} ⊆ L) :
    RepresentsGraph (starDecompA L a b c) (nonOrthGraph (starDecompA L a b c)) :=
  representsGraph_nonOrthGraph_of_nonneg
    ((isStarFree_decompA hL hS hsub).isLineSystem) (nonneg_inner_rep_of_decompA hL hS hsub)

/-- Unit basis vector for the single-line `A₁` line system in `ℝ¹`. -/
noncomputable def a1Vec : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
theorem a1Vec_def : a1Vec = WithLp.toLp 2 ![1] := by rfl
theorem a1Vec_norm : ‖a1Vec‖ = 1 :=
  norm1_sq <| by rw [EuclideanSpace.real_norm_sq_eq]; simp [a1Vec]
theorem a1Vec_ne_zero : a1Vec ≠ 0 := nz_norm1 a1Vec_norm

/-- The `A₁` line system consisting of a single line in `ℝ¹`. -/
noncomputable def a1LineSystem : Finset (ℙ ℝ (EuclideanSpace ℝ (Fin 1))) :=
  let _ := Classical.decEq (ℙ ℝ (EuclideanSpace ℝ (Fin 1)))
  {mk ℝ a1Vec a1Vec_ne_zero}
theorem a1LineSystem_def : a1LineSystem = {mk ℝ a1Vec a1Vec_ne_zero} := by
  ext l; dsimp [a1LineSystem]; simp only [mem_singleton]
@[simp] theorem mem_a1LineSystem (l : ℙ ℝ (EuclideanSpace ℝ (Fin 1))) :
    l ∈ a1LineSystem ↔ l = mk ℝ a1Vec a1Vec_ne_zero := by
  dsimp [a1LineSystem]; simp only [mem_singleton]

/-- Counterexample: an indecomposable star-closed line system (`A₁`) need not contain a star. -/
theorem lineSystem_a1_no_star :
    IsIndecomposable a1LineSystem ∧ IsStarClosed a1LineSystem ∧
      a1LineSystem.card = 1 ∧ IsStarFree a1LineSystem := by
  classical
  have hsys : IsLineSystem a1LineSystem := (isLineSystem_iff _).mpr fun l₁ h₁ l₂ h₂ hne ↦ by
    rw [mem_a1LineSystem] at h₁ h₂; exact absurd (h₁.trans h₂.symm) hne
  have hcard : a1LineSystem.card = 1 := by rw [a1LineSystem_def, card_singleton]
  refine ⟨(isIndecomposable_iff _).mpr fun ⟨L₁, L₂, ⟨x, hx⟩, ⟨y, hy⟩, hdisj, hunion, _⟩ ↦ ?_,
    (isStarClosed_iff _).mpr ⟨hsys, fun l₁ h₁ l₂ h₂ _ hne ↦ by
      rw [mem_a1LineSystem] at h₁ h₂; exact absurd (h₁.trans h₂.symm) hne⟩,
    hcard, (isStarFree_iff _).mpr ⟨hsys, fun S hS hstar ↦ by
      have := (card_le_card hS).trans_eq hcard; have := hstar.card_eq_three; omega⟩⟩
  have hx' := (mem_a1LineSystem x).mp (hunion ▸ mem_union_left L₂ hx)
  have hy' := (mem_a1LineSystem y).mp (hunion ▸ mem_union_right L₁ hy)
  exact disjoint_left.mp hdisj hx ((hx'.trans hy'.symm) ▸ hy)

end Papers.arxiv_2012_03933
