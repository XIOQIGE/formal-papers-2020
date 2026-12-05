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

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2012_03933.ProjectiveLines

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Line Systems of Type `(0, 1/2)`, Stars, Star-Closure, and Lemma 2.1

Formalizes the theory of line systems of type `(0, 1/2)` from Section 2 of Benjamin Nasmith's
*An Exceptional Combinatorial Sequence and Standard Model Particles* (`arXiv:2012.03933`):
stars and their planar characterization, unique third star lines (`starThird`), star-closure via
the root lattice `rootLattice`, the non-orthogonality graph `nonOrthGraph`, indecomposability,
star-freeness, and star-orthogonality (Lemma 2.1), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2012_03933

open scoped LinearAlgebra.Projectivization InnerProductSpace
open Projectivization (mk submodule_mk)
open Finset
open Submodule (span span_le subset_span span_mono span_induction mem_span_singleton
  span_singleton_le_iff_mem smul_mem)

variable {E : Type*} [NormedAddCommGroup E]
private lemma norm1_sq {v : E} (h : ‖v‖ ^ 2 = 1) : ‖v‖ = 1 := by nlinarith [norm_nonneg v]
private lemma nz_norm1 {v : E} (h : ‖v‖ = 1) : v ≠ 0 := norm_ne_zero_iff.mp (h.symm ▸ one_ne_zero)
private lemma norm_s2 {v : E} (h : ‖v‖ ^ 2 = 2) : ‖v‖ = Real.sqrt 2 := by
  rw [← Real.sqrt_sq (norm_nonneg v), h]
private lemma nz_sq2 {v : E} (h : ‖v‖ ^ 2 = 2) : v ≠ 0 := fun h0 ↦ by simp [h0] at h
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

/-! ### 1. Line Systems of Type `(0, 1/2)` and Stars -/

/-- A finite set of lines is a line system of type `types`. -/
def IsLineSystemOfType (L : Finset (ℙ ℝ E)) (types : Set ℝ) : Prop :=
  ∀ l₁ ∈ L, ∀ l₂ ∈ L, l₁ ≠ l₂ → lineCosine l₁ l₂ ∈ types
theorem isLineSystemOfType_def : (IsLineSystemOfType : Finset (ℙ ℝ E) → Set ℝ → Prop) =
    fun L types ↦ ∀ l₁ ∈ L, ∀ l₂ ∈ L, l₁ ≠ l₂ → lineCosine l₁ l₂ ∈ types := by rfl
theorem isLineSystemOfType_iff (L : Finset (ℙ ℝ E)) (types : Set ℝ) :
    IsLineSystemOfType L types ↔ ∀ l₁ ∈ L, ∀ l₂ ∈ L, l₁ ≠ l₂ → lineCosine l₁ l₂ ∈ types := by
  rfl
theorem IsLineSystemOfType.subset {L₁ L₂ : Finset (ℙ ℝ E)} {types : Set ℝ}
    (h : IsLineSystemOfType L₂ types) (hsub : L₁ ⊆ L₂) : IsLineSystemOfType L₁ types :=
  fun _ hl₁ _ hl₂ hne ↦ h _ (hsub hl₁) _ (hsub hl₂) hne

/-- A line system of type `(0, 1/2)`: distinct lines are orthogonal (`0`) or at `60°` (`1/2`). -/
def IsLineSystem (L : Finset (ℙ ℝ E)) : Prop := IsLineSystemOfType L {0, (1 : ℝ) / 2}
theorem isLineSystem_def : (IsLineSystem : Finset (ℙ ℝ E) → Prop) =
    fun L ↦ IsLineSystemOfType L {0, (1 : ℝ) / 2} := by rfl
theorem isLineSystem_iff (L : Finset (ℙ ℝ E)) : IsLineSystem L ↔
    ∀ l₁ ∈ L, ∀ l₂ ∈ L, l₁ ≠ l₂ → lineCosine l₁ l₂ = 0 ∨ lineCosine l₁ l₂ = 1 / 2 := by rfl
theorem IsLineSystem.subset {L₁ L₂ : Finset (ℙ ℝ E)} (h : IsLineSystem L₂) (hsub : L₁ ⊆ L₂) :
    IsLineSystem L₁ := IsLineSystemOfType.subset h hsub
theorem IsLineSystem.cosine_eq_zero_or_half {L : Finset (ℙ ℝ E)} (hL : IsLineSystem L)
    {l₁ l₂ : ℙ ℝ E} (h₁ : l₁ ∈ L) (h₂ : l₂ ∈ L) (hne : l₁ ≠ l₂) :
    LineOrthogonal l₁ l₂ ∨ lineCosine l₁ l₂ = 1 / 2 :=
  ((isLineSystem_iff L).mp hL l₁ h₁ l₂ h₂ hne).imp_left (lineOrthogonal_iff l₁ l₂).mpr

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

/-- Three lines at `60°` spanning a plane: `S` has size 3 and is generated by three unit vectors
summing to zero. -/
def IsStar (S : Finset (ℙ ℝ E)) : Prop :=
  S.card = 3 ∧ ∃ (u₁ u₂ u₃ : E) (h₁ : u₁ ≠ 0) (h₂ : u₂ ≠ 0) (h₃ : u₃ ≠ 0),
    ‖u₁‖ = 1 ∧ ‖u₂‖ = 1 ∧ ‖u₃‖ = 1 ∧
    mk ℝ u₁ h₁ ∈ S ∧ mk ℝ u₂ h₂ ∈ S ∧ mk ℝ u₃ h₃ ∈ S ∧ u₁ + u₂ + u₃ = 0
theorem isStar_def (S : Finset (ℙ ℝ E)) :
    IsStar S ↔ S.card = 3 ∧ ∃ (u₁ u₂ u₃ : E) (h₁ : u₁ ≠ 0) (h₂ : u₂ ≠ 0) (h₃ : u₃ ≠ 0),
      ‖u₁‖ = 1 ∧ ‖u₂‖ = 1 ∧ ‖u₃‖ = 1 ∧
      mk ℝ u₁ h₁ ∈ S ∧ mk ℝ u₂ h₂ ∈ S ∧ mk ℝ u₃ h₃ ∈ S ∧ u₁ + u₂ + u₃ = 0 := by rfl
theorem isStar_iff [DecidableEq (ℙ ℝ E)] (S : Finset (ℙ ℝ E)) :
    IsStar S ↔ S.card = 3 ∧ ∃ (u₁ u₂ u₃ : E) (h₁ : u₁ ≠ 0) (h₂ : u₂ ≠ 0) (h₃ : u₃ ≠ 0),
      ‖u₁‖ = 1 ∧ ‖u₂‖ = 1 ∧ ‖u₃‖ = 1 ∧ S = {mk ℝ u₁ h₁, mk ℝ u₂ h₂, mk ℝ u₃ h₃} ∧
      u₁ + u₂ + u₃ = 0 := by
  rw [isStar_def]; constructor
  · rintro ⟨hcard, u₁, u₂, u₃, h₁, h₂, h₃, n₁, n₂, n₃, m₁, m₂, m₃, hsum⟩
    obtain ⟨i12, i13, i23⟩ := inner_of_sum_zero n₁ n₂ n₃ hsum
    have hc3 := card_eq_three.mpr ⟨_, _, _, mk_ne_of_inner_neg_half h₁ h₂ n₁ n₂ i12,
      mk_ne_of_inner_neg_half h₁ h₃ n₁ n₃ i13, mk_ne_of_inner_neg_half h₂ h₃ n₂ n₃ i23, rfl⟩
    exact ⟨hcard, u₁, u₂, u₃, h₁, h₂, h₃, n₁, n₂, n₃, (eq_of_subset_of_card_le
      (by simp [insert_subset_iff, m₁, m₂, m₃]) (by omega)).symm, hsum⟩
  · rintro ⟨hcard, u₁, u₂, u₃, h₁, h₂, h₃, n₁, n₂, n₃, rfl, hsum⟩
    exact ⟨hcard, u₁, u₂, u₃, h₁, h₂, h₃, n₁, n₂, n₃, by simp, by simp, by simp, hsum⟩
theorem IsStar.card_eq_three {S : Finset (ℙ ℝ E)} (hS : IsStar S) : S.card = 3 :=
  ((isStar_def S).mp hS).1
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

theorem IsStar.isEquiangularWith {S : Finset (ℙ ℝ E)} (hS : IsStar S) :
    IsEquiangularWith S (1 / 2) := by
  classical
  rcases (isStar_iff S).mp hS with ⟨_, u₁, u₂, u₃, h₁, h₂, h₃, n₁, n₂, n₃, rfl, hsum⟩
  obtain ⟨h12, h13, h23⟩ := inner_of_sum_zero n₁ n₂ n₃ hsum
  refine (isEquiangularWith_iff _ _).mpr ⟨by norm_num, fun l₁ hl₁ l₂ hl₂ hne ↦ ?_⟩
  simp only [mem_insert, mem_singleton] at hl₁ hl₂
  rcases hl₁ with rfl | rfl | rfl <;> rcases hl₂ with rfl | rfl | rfl <;> try exact absurd rfl hne
  all_goals
    rw [lineCosine_eq_abs_inner_of_unit (by assumption) (by assumption)]
    first | rw [h12] | rw [h13] | rw [h23] | rw [real_inner_comm, h12] |
      rw [real_inner_comm, h13] | rw [real_inner_comm, h23]
    norm_num
theorem IsStar.isLineSystem {S : Finset (ℙ ℝ E)} (hS : IsStar S) : IsLineSystem S :=
  fun _ hl₁ _ hl₂ hne ↦ Or.inr (hS.isEquiangularWith.lineCosine_eq hl₁ hl₂ hne)

private lemma linearIndependent_pair {u₁ u₂ : E} (n₁ : ‖u₁‖ = 1) (n₂ : ‖u₂‖ = 1)
    (hi : ⟪u₁, u₂⟫_ℝ = -(1 / 2)) : LinearIndependent ℝ ![u₁, u₂] := by
  rw [Fintype.linearIndependent_iff]; intro a ha
  have hsq : ‖a 0 • u₁ + a 1 • u₂‖ ^ 2 = 0 := by
    rw [show a 0 • u₁ + a 1 • u₂ = 0 by simpa [Fin.sum_univ_two] using ha, norm_zero]; norm_num
  rw [norm_add_sq_real, norm_smul, norm_smul, n₁, n₂, mul_one, mul_one, real_inner_smul_left,
    real_inner_smul_right, hi, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at hsq
  have ha1 : a 1 = 0 := by nlinarith [sq_nonneg (a 0 - a 1 / 2)]
  have ha0 : a 0 = 0 := by nlinarith
  intro i; fin_cases i <;> assumption
private lemma span_union_three [DecidableEq (ℙ ℝ E)] (l₁ l₂ l₃ : ℙ ℝ E) :
    span ℝ ((l₁.submodule : Set E) ∪ l₂.submodule ∪ l₃.submodule) =
      span ℝ (⋃ l ∈ ({l₁, l₂, l₃} : Finset (ℙ ℝ E)), (l.submodule : Set E)) := by
  apply le_antisymm <;> refine span_le.mpr fun x hx ↦ subset_span ?_
  · rcases hx with (hx | hx) | hx <;> exact Set.mem_iUnion₂.mpr ⟨_, by simp, hx⟩
  · simp only [Set.mem_iUnion, SetLike.mem_coe, mem_insert, mem_singleton] at hx
    rcases hx with ⟨_, rfl | rfl | rfl, hx⟩
    exacts [Or.inl (Or.inl hx), Or.inl (Or.inr hx), Or.inr hx]
private lemma span_three_eq_range [DecidableEq (ℙ ℝ E)] {u₁ u₂ u₃ : E} (h₁ : u₁ ≠ 0)
    (h₂ : u₂ ≠ 0) (h₃ : u₃ ≠ 0) :
    span ℝ (⋃ l ∈ ({mk ℝ u₁ h₁, mk ℝ u₂ h₂, mk ℝ u₃ h₃} : Finset _), (l.submodule : Set E)) =
      span ℝ (Set.range ![u₁, u₂, u₃]) := by
  apply le_antisymm <;> refine span_le.mpr fun x hx ↦ ?_
  · simp only [Set.mem_iUnion, SetLike.mem_coe, mem_insert, mem_singleton] at hx
    rcases hx with ⟨_, rfl | rfl | rfl, hx⟩ <;> rw [submodule_mk, mem_span_singleton] at hx <;>
      rcases hx with ⟨r, rfl⟩
    exacts [smul_mem _ _ (subset_span ⟨0, rfl⟩), smul_mem _ _ (subset_span ⟨1, rfl⟩),
      smul_mem _ _ (subset_span ⟨2, rfl⟩)]
  · rcases hx with ⟨i, rfl⟩; fin_cases i <;>
      exact subset_span (Set.mem_iUnion₂.mpr ⟨mk ℝ _ (by assumption), by simp, mem_mk_sub _⟩)

theorem isStar_iff_pairwise_cosine_and_finrank (S : Finset (ℙ ℝ E)) :
    IsStar S ↔ S.card = 3 ∧ IsEquiangularWith S (1 / 2) ∧
      Module.finrank ℝ (span ℝ (⋃ l ∈ S, (l.submodule : Set E))) = 2 := by
  classical
  constructor
  · intro hS; have hEqui := hS.isEquiangularWith; rw [isStar_iff] at hS
    rcases hS with ⟨hcard, u₁, u₂, u₃, h₁, h₂, h₃, n₁, n₂, n₃, rfl, hsum⟩
    have hli := linearIndependent_pair n₁ n₂ (inner_of_sum_zero n₁ n₂ n₃ hsum).1
    have hspan : span ℝ (Set.range ![u₁, u₂, u₃]) = span ℝ (Set.range ![u₁, u₂]) := by
      refine le_antisymm (span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ ?_)
        (span_mono fun _ ⟨i, hi⟩ ↦ by fin_cases i <;> [exact ⟨0, hi⟩; exact ⟨1, hi⟩])
      fin_cases i
      · exact subset_span ⟨0, rfl⟩
      · exact subset_span ⟨1, rfl⟩
      · rw [eq_neg_of_add_eq_zero_right hsum]
        exact neg_mem (add_mem (subset_span ⟨0, rfl⟩) (subset_span ⟨1, rfl⟩))
    rw [span_three_eq_range, hspan, finrank_span_eq_card hli, Fintype.card_fin]
    exact ⟨hcard, hEqui, rfl⟩
  · rintro ⟨hcard, hEqui, hfin⟩
    obtain ⟨l₁, l₂, l₃, h12, h13, h23, rfl⟩ := card_eq_three.mp hcard
    obtain ⟨u₁, h₁, n₁, rfl⟩ := exists_unitRep l₁
    obtain ⟨u₂, h₂, n₂, rfl, hi12⟩ := exists_unitRep_inner_half n₁ h₁ (-(1 / 2)) (Or.inr rfl)
      (by rw [lineCosine_comm]; exact hEqui.lineCosine_eq (by simp) (by simp) h12)
    obtain ⟨u₃, h₃, n₃, rfl, hi13⟩ := exists_unitRep_inner_half n₁ h₁ (-(1 / 2)) (Or.inr rfl)
      (by rw [lineCosine_comm]; exact hEqui.lineCosine_eq (by simp) (by simp) h13)
    rw [span_three_eq_range] at hfin
    have hli := linearIndependent_pair n₁ n₂ (by rw [real_inner_comm]; exact hi12)
    have hle : span ℝ (Set.range ![u₁, u₂]) ≤ span ℝ (Set.range ![u₁, u₂, u₃]) :=
      span_mono fun _ ⟨i, hi⟩ ↦ by fin_cases i <;> [exact ⟨0, hi⟩; exact ⟨1, hi⟩]
    have : FiniteDimensional ℝ (span ℝ (Set.range ![u₁, u₂, u₃])) :=
      Module.finite_of_finrank_pos (by rw [hfin]; decide)
    have hW_eq := Submodule.eq_of_le_of_finrank_eq hle
      (by rw [finrank_span_eq_card hli, Fintype.card_fin, hfin])
    have hu3 : u₃ ∈ span ℝ ({u₁, u₂} : Set E) := by
      rw [show ({u₁, u₂} : Set E) = Set.range ![u₁, u₂] by ext; simp; tauto]
      exact hW_eq ▸ subset_span ⟨2, rfl⟩
    obtain ⟨c₀, c₁, hc⟩ := Submodule.mem_span_pair.mp hu3
    have hi1 : c₀ - c₁ / 2 = -(1 / 2) := by
      have h := congrArg (⟪·, u₁⟫_ℝ) hc.symm
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_mul_norm, n₁, mul_one, hi12, hi13] at h; linarith
    have hnorm : c₀ ^ 2 + c₁ ^ 2 - c₀ * c₁ = 1 := by
      have h := congrArg (fun v : E ↦ ‖v‖ ^ 2) hc.symm
      rw [norm_add_sq_real, norm_smul, norm_smul, n₁, n₂, n₃, mul_one, mul_one, one_pow,
        real_inner_smul_left, real_inner_smul_right, real_inner_comm, hi12,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h; linarith
    rcases mul_eq_zero.mp (by nlinarith : c₀ * (c₀ + 1) = 0) with rfl | _
    · rw [show c₁ = 1 by linarith, zero_smul, zero_add, one_smul] at hc
      exact absurd ((mk_eq_iff_mem_submodule h₃ _).mpr (hc ▸ mem_mk_sub h₂)) h23.symm
    · rw [show c₀ = -1 by linarith, show c₁ = -1 by linarith, neg_one_smul, neg_one_smul] at hc
      exact (isStar_iff _).mpr
        ⟨hcard, u₁, u₂, u₃, h₁, h₂, h₃, n₁, n₂, n₃, rfl, by rw [← hc]; abel⟩

theorem hexagonLines_isStar : IsStar hexagonLines := by
  classical
  exact (isStar_iff _).mpr ⟨hexagonLines_card, hexagonVec 0, hexagonVec 1, hexagonVec 2,
    hexagonVec_ne_zero 0, hexagonVec_ne_zero 1, hexagonVec_ne_zero 2,
    hexagonVec_norm 0, hexagonVec_norm 1, hexagonVec_norm 2,
    by ext l; simp only [mem_hexagonLines_iff, mem_insert, mem_singleton], hexagonVec_sum⟩

theorem existsUnique_starThird [DecidableEq (ℙ ℝ E)] {l₁ l₂ : ℙ ℝ E} (hne : l₁ ≠ l₂)
    (hcos : lineCosine l₁ l₂ = 1 / 2) : ∃! l₃ : ℙ ℝ E, IsStar {l₁, l₂, l₃} := by
  obtain ⟨u₁, h₁, n₁, rfl⟩ := exists_unitRep l₁
  obtain ⟨u₂, h₂, n₂, rfl, hi12⟩ := exists_unitRep_inner_half n₁ h₁ (-(1 / 2)) (Or.inr rfl)
    (by rw [lineCosine_comm]; exact hcos)
  have n₃ : ‖-(u₁ + u₂)‖ = 1 := norm1_sq <| by
    rw [norm_neg, norm_add_sq_real, n₁, n₂, one_pow, real_inner_comm, hi12]; linarith
  have h₃ := nz_norm1 n₃
  refine ⟨mk ℝ (-(u₁ + u₂)) h₃, isStar_of_unit_sum_zero h₁ h₂ h₃ n₁ n₂ n₃ (by abel),
    fun l₃' hl₃' ↦ ?_⟩
  obtain ⟨F⟩ := starFrame_of_isStar hl₃'; have hv12 := (sf_inners F).1
  rcases eq_or_eq_neg_of_unit_mem_submodule n₁ F.na (mem_mk_sub h₁) (mem_sub_of_mk_eq F.ea) with
      e1 | e1 <;>
  rcases eq_or_eq_neg_of_unit_mem_submodule n₂ F.nb (mem_mk_sub h₂) (mem_sub_of_mk_eq F.eb) with
      e2 | e2
  · rw [← F.ec]; simp [eq_neg_of_add_eq_zero_right F.sum, e1, e2]
  · rw [e1, e2, inner_neg_right, real_inner_comm, hi12] at hv12; norm_num at hv12
  · rw [e1, e2, inner_neg_left, real_inner_comm, hi12] at hv12; norm_num at hv12
  · rw [← F.ec, mk_eq_iff_mem_submodule, show F.uc = -(-(u₁ + u₂)) by
      rw [eq_neg_of_add_eq_zero_right F.sum, e1, e2]; abel]
    exact neg_mem (mem_mk_sub h₃)

/-- The unique third line forming a star with two non-orthogonal lines `l₁, l₂` at `60°`. -/
noncomputable def starThird (l₁ l₂ : ℙ ℝ E) : ℙ ℝ E :=
  let _ := Classical.decEq (ℙ ℝ E)
  if h : l₁ ≠ l₂ ∧ lineCosine l₁ l₂ = 1 / 2 then (existsUnique_starThird h.1 h.2).exists.choose
  else l₁
theorem starThird_isStar [DecidableEq (ℙ ℝ E)] {l₁ l₂ : ℙ ℝ E} (hne : l₁ ≠ l₂)
    (hcos : lineCosine l₁ l₂ = 1 / 2) : IsStar {l₁, l₂, starThird l₁ l₂} := by
  dsimp [starThird]; rw [dite_eq_left_of_eq_true (eq_true ⟨hne, hcos⟩)]
  have hS := (existsUnique_starThird (let _ := Classical.decEq (ℙ ℝ E); hne)
    (let _ := Classical.decEq (ℙ ℝ E); hcos)).exists.choose_spec
  convert hS
theorem starThird_eq_iff [DecidableEq (ℙ ℝ E)] {l₁ l₂ l₃ : ℙ ℝ E} (hne : l₁ ≠ l₂)
    (hcos : lineCosine l₁ l₂ = 1 / 2) : starThird l₁ l₂ = l₃ ↔ IsStar {l₁, l₂, l₃} :=
  ⟨fun h ↦ h ▸ starThird_isStar hne hcos,
   fun h ↦ (existsUnique_starThird hne hcos).unique (starThird_isStar hne hcos) h⟩
theorem starThird_def [DecidableEq (ℙ ℝ E)] (l₁ l₂ : ℙ ℝ E) :
    starThird l₁ l₂ = if h : l₁ ≠ l₂ ∧ lineCosine l₁ l₂ = 1 / 2 then
      (existsUnique_starThird h.1 h.2).exists.choose else l₁ := by
  split_ifs with h
  · exact (starThird_eq_iff h.1 h.2).mpr (existsUnique_starThird h.1 h.2).exists.choose_spec
  · dsimp [starThird]; rw [dite_eq_right_of_eq_false (eq_false h)]
theorem starThird_comm {l₁ l₂ : ℙ ℝ E} (hne : l₁ ≠ l₂) (hcos : lineCosine l₁ l₂ = 1 / 2) :
    starThird l₁ l₂ = starThird l₂ l₁ := by
  classical
  have heq : ({l₂, l₁, starThird l₁ l₂} : Finset (ℙ ℝ E)) = {l₁, l₂, starThird l₁ l₂} := by
    ext; simp only [mem_insert, mem_singleton]; tauto
  rw [eq_comm, starThird_eq_iff hne.symm (lineCosine_comm l₁ l₂ ▸ hcos), heq]
  exact starThird_isStar hne hcos
theorem starThird_submodule_le_sup {l₁ l₂ : ℙ ℝ E} (hne : l₁ ≠ l₂)
    (hcos : lineCosine l₁ l₂ = 1 / 2) :
    (starThird l₁ l₂).submodule ≤ l₁.submodule ⊔ l₂.submodule := by
  classical
  obtain ⟨F⟩ := starFrame_of_isStar (starThird_isStar hne hcos)
  rw [← F.ec, submodule_mk, span_singleton_le_iff_mem, eq_neg_of_add_eq_zero_right F.sum]
  exact neg_mem (add_mem (Submodule.mem_sup_left (mem_sub_of_mk_eq F.ea))
    (Submodule.mem_sup_right (mem_sub_of_mk_eq F.eb)))

/-! ### 2. Star-Closed Line Systems and Star-Closure -/

/-- A line system `L` is star-closed when any pair of non-orthogonal lines in `L` has its third
star line in `L`. -/
def IsStarClosed (L : Finset (ℙ ℝ E)) : Prop :=
  IsLineSystem L ∧ ∀ l₁ ∈ L, ∀ l₂ ∈ L, ∀ l₃ : ℙ ℝ E, l₁ ≠ l₂ → lineCosine l₁ l₂ = 1 / 2 →
    (∃ S : Finset (ℙ ℝ E), l₁ ∈ S ∧ l₂ ∈ S ∧ l₃ ∈ S ∧ IsStar S) → l₃ ∈ L
theorem isStarClosed_def (L : Finset (ℙ ℝ E)) :
    IsStarClosed L ↔ IsLineSystem L ∧ ∀ l₁ ∈ L, ∀ l₂ ∈ L, ∀ l₃ : ℙ ℝ E,
      l₁ ≠ l₂ → lineCosine l₁ l₂ = 1 / 2 →
      (∃ S : Finset (ℙ ℝ E), l₁ ∈ S ∧ l₂ ∈ S ∧ l₃ ∈ S ∧ IsStar S) → l₃ ∈ L := by rfl
theorem isStarClosed_iff [DecidableEq (ℙ ℝ E)] (L : Finset (ℙ ℝ E)) :
    IsStarClosed L ↔ IsLineSystem L ∧ ∀ l₁ ∈ L, ∀ l₂ ∈ L, ∀ l₃ : ℙ ℝ E,
      l₁ ≠ l₂ → lineCosine l₁ l₂ = 1 / 2 → IsStar {l₁, l₂, l₃} → l₃ ∈ L := by
  refine ⟨fun ⟨hL, hcl⟩ ↦ ⟨hL, fun l₁ hl₁ l₂ hl₂ l₃ hne hcos hS ↦
      hcl l₁ hl₁ l₂ hl₂ l₃ hne hcos ⟨_, by simp, by simp, by simp, hS⟩⟩,
    fun ⟨hL, hcl⟩ ↦ ⟨hL, fun l₁ hl₁ l₂ hl₂ l₃ hne hcos ⟨S, m₁, m₂, m₃, hS⟩ ↦ ?_⟩⟩
  by_cases h31 : l₃ = l₁; · exact h31 ▸ hl₁
  by_cases h32 : l₃ = l₂; · exact h32 ▸ hl₂
  have hsub : {l₁, l₂, l₃} ⊆ S := by simp [insert_subset_iff, m₁, m₂, m₃]
  have hcard := card_eq_three.mpr ⟨_, _, _, hne, Ne.symm h31, Ne.symm h32, rfl⟩
  exact hcl l₁ hl₁ l₂ hl₂ l₃ hne hcos ((eq_of_subset_of_card_le hsub (by rw [hcard, hS.1])) ▸ hS)
theorem IsStarClosed.isLineSystem {L : Finset (ℙ ℝ E)} (hL : IsStarClosed L) :
    IsLineSystem L := ((isStarClosed_def L).mp hL).1
theorem IsStarClosed.starThird_mem {L : Finset (ℙ ℝ E)} (hL : IsStarClosed L) {l₁ l₂ : ℙ ℝ E}
    (hl₁ : l₁ ∈ L) (hl₂ : l₂ ∈ L) (hne : l₁ ≠ l₂) (hcos : lineCosine l₁ l₂ = 1 / 2) :
    starThird l₁ l₂ ∈ L := by
  classical
  exact ((isStarClosed_iff L).mp hL).2 l₁ hl₁ l₂ hl₂ _ hne hcos (starThird_isStar hne hcos)

private noncomputable def rVec (l : ℙ ℝ E) : E := Real.sqrt 2 • (exists_unitRep l).choose
private lemma rVec_norm_sq (l : ℙ ℝ E) : ‖rVec l‖ ^ 2 = 2 := by
  dsimp [rVec]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2),
    (exists_unitRep l).choose_spec.2.1, mul_one, Real.sq_sqrt (by norm_num)]
private lemma mk_rVec (l : ℙ ℝ E) : mk ℝ (rVec l) (nz_sq2 (rVec_norm_sq l)) = l :=
  (mk_smul_eq (Real.sqrt_pos.mpr (by norm_num)).ne' _).trans (exists_unitRep l).choose_spec.2.2
private noncomputable def rootLattice (L : Finset (ℙ ℝ E)) : Submodule ℤ E :=
  span ℤ (rVec '' (L : Set (ℙ ℝ E)))

private lemma rootLattice_inner_int {L : Finset (ℙ ℝ E)} (hL : IsLineSystem L)
    {v w : E} (hv : v ∈ rootLattice L) (hw : w ∈ rootLattice L) : ∃ z : ℤ, ⟪v, w⟫_ℝ = z := by
  have hsp {a b : E} (ha : a ∈ rootLattice L) (hb : ∀ l ∈ L, ∃ z : ℤ, ⟪rVec l, b⟫_ℝ = z) :
      ∃ z : ℤ, ⟪a, b⟫_ℝ = z := by
    induction ha using span_induction with
    | mem _ hx => rcases hx with ⟨l, hl, rfl⟩; exact hb l hl
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ hx hy =>
      obtain ⟨p, hp⟩ := hx; obtain ⟨q, hq⟩ := hy; exact ⟨p + q, by simp [inner_add_left, hp, hq]⟩
    | smul p _ _ hx =>
      obtain ⟨q, hq⟩ := hx
      exact ⟨p * q, by rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, hq, Int.cast_mul]⟩
  obtain ⟨z, hz⟩ := hsp hw fun l₂ hl₂ ↦ by
    obtain ⟨z, hz⟩ := hsp hv fun l₁ hl₁ ↦ by
      by_cases heq : l₁ = l₂
      · subst heq
        exact ⟨2, by rw [real_inner_self_eq_norm_mul_norm, ← sq, rVec_norm_sq]; norm_num⟩
      · have hcos := hL.cosine_eq_zero_or_half hl₁ hl₂ heq
        rw [← mk_rVec l₁, ← mk_rVec l₂, lineCosine_mk, norm_s2 (rVec_norm_sq l₁),
          norm_s2 (rVec_norm_sq l₂), Real.mul_self_sqrt (by norm_num)] at hcos
        rcases hcos with h0 | h1
        · rw [lineOrthogonal_mk] at h0; exact ⟨0, by simpa using h0⟩
        · rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp (by linarith) with h | h
          exacts [⟨1, by simpa using h⟩, ⟨-1, by simpa using h⟩]
    exact ⟨z, by rw [real_inner_comm, hz]⟩
  exact ⟨z, by rw [real_inner_comm, hz]⟩

private lemma rootSphere_finite {L : Finset (ℙ ℝ E)} (hL : IsLineSystem L) :
    ({v : E | v ∈ rootLattice L ∧ ‖v‖ ^ 2 = 2}).Finite := by
  classical
  let S := {v : E | v ∈ rootLattice L ∧ ‖v‖ ^ 2 = 2}
  have hcoord (v : S) (l : L) : ∃ z ∈ Icc (-2 : ℤ) 2, ⟪rVec l.1, v.1⟫_ℝ = z := by
    obtain ⟨z, hz⟩ := rootLattice_inner_int hL (subset_span ⟨l.1, l.2, rfl⟩) v.2.1
    have hcs := abs_real_inner_le_norm (rVec l.1) v.1
    rw [norm_s2 (rVec_norm_sq l.1), norm_s2 v.2.2, Real.mul_self_sqrt (by norm_num), hz] at hcs
    exact ⟨z, mem_Icc.mpr (abs_le.mp (by
      exact_mod_cast (by simpa using hcs : |(z : ℝ)| ≤ (2 : ℤ)))), hz⟩
  let φ : S → (L → ↥(Icc (-2 : ℤ) 2)) :=
    fun v l ↦ ⟨(hcoord v l).choose, (hcoord v l).choose_spec.1⟩
  refine Set.finite_coe_iff.mpr (Finite.of_injective φ fun v₁ v₂ heq ↦ ?_)
  have hinner0 : ∀ x ∈ rootLattice L, ⟪x, v₁.1 - v₂.1⟫_ℝ = 0 := fun x hx ↦ by
    induction hx using span_induction with
    | mem _ hy =>
      rcases hy with ⟨l, hl, rfl⟩
      have hch := congrArg Subtype.val (congrFun heq ⟨l, hl⟩); dsimp [φ] at hch
      rw [inner_sub_right, (hcoord v₁ ⟨l, hl⟩).choose_spec.2,
        (hcoord v₂ ⟨l, hl⟩).choose_spec.2, hch, sub_self]
    | zero => simp
    | add _ _ _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul _ _ _ ha => rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, ha, mul_zero]
  have hself := hinner0 _ (sub_mem v₁.2.1 v₂.2.1)
  rw [real_inner_self_eq_norm_mul_norm, mul_self_eq_zero, norm_eq_zero, sub_eq_zero] at hself
  exact Subtype.ext hself

private noncomputable def rootSphereLines {L : Finset (ℙ ℝ E)} (hL : IsLineSystem L) :
    Finset (ℙ ℝ E) :=
  let _ := Classical.decEq (ℙ ℝ E)
  let _ : Finite {v : E | v ∈ rootLattice L ∧ ‖v‖ ^ 2 = 2} := (rootSphere_finite hL).to_subtype
  (Set.finite_range fun v : {v : E | v ∈ rootLattice L ∧ ‖v‖ ^ 2 = 2} ↦
    mk ℝ v.1 (nz_sq2 v.2.2)).toFinset
private lemma mem_rootSphereLines {L : Finset (ℙ ℝ E)} (hL : IsLineSystem L) (l : ℙ ℝ E) :
    l ∈ rootSphereLines hL ↔
      ∃ (v : E) (hv : v ≠ 0), v ∈ rootLattice L ∧ ‖v‖ ^ 2 = 2 ∧ mk ℝ v hv = l := by
  dsimp [rootSphereLines]; rw [Set.Finite.mem_toFinset, Set.mem_range]
  exact ⟨fun ⟨⟨v, hvl, hv2⟩, hmk⟩ ↦ ⟨v, nz_sq2 hv2, hvl, hv2, hmk⟩,
    fun ⟨v, _, hvl, hv2, heq⟩ ↦ ⟨⟨v, hvl, hv2⟩, heq⟩⟩

private lemma isStar_of_sq2_sum_zero [DecidableEq (ℙ ℝ E)] {v₁ v₂ v₃ : E}
    (h₁ : ‖v₁‖ ^ 2 = 2) (h₂ : ‖v₂‖ ^ 2 = 2) (h₃ : ‖v₃‖ ^ 2 = 2) (hs : v₁ + v₂ + v₃ = 0) :
    IsStar {mk ℝ v₁ (nz_sq2 h₁), mk ℝ v₂ (nz_sq2 h₂), mk ℝ v₃ (nz_sq2 h₃)} := by
  have hspos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hinv : (Real.sqrt 2)⁻¹ ≠ 0 := inv_ne_zero hspos.ne'
  have hun {x : E} (hx : ‖x‖ ^ 2 = 2) : ‖(Real.sqrt 2)⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hspos.le),
      norm_s2 hx, inv_mul_cancel₀ hspos.ne']
  have hst := isStar_of_unit_sum_zero (smul_ne_zero hinv (nz_sq2 h₁))
    (smul_ne_zero hinv (nz_sq2 h₂)) (smul_ne_zero hinv (nz_sq2 h₃))
    (hun h₁) (hun h₂) (hun h₃) (by rw [← smul_add, ← smul_add, hs, smul_zero])
  rwa [mk_smul_eq hinv, mk_smul_eq hinv, mk_smul_eq hinv] at hst

private lemma isStarClosed_rootSphereLines {L : Finset (ℙ ℝ E)} (hL : IsLineSystem L) :
    IsStarClosed (rootSphereLines hL) := by
  classical
  have hsys : IsLineSystem (rootSphereLines hL) := fun l₁ hl₁ l₂ hl₂ hne ↦ by
    obtain ⟨v₁, _, hl1, hn1, rfl⟩ := (mem_rootSphereLines hL l₁).mp hl₁
    obtain ⟨v₂, _, hl2, hn2', rfl⟩ := (mem_rootSphereLines hL l₂).mp hl₂
    obtain ⟨z, hz⟩ := rootLattice_inner_int hL hl1 hl2
    have hlt := lineCosine_lt_one_of_ne hne
    rw [lineCosine_mk, norm_s2 hn1, norm_s2 hn2', Real.mul_self_sqrt (by norm_num), hz] at hlt ⊢
    have habs_lt : |z| < 2 := by
      exact_mod_cast (by simpa [Int.cast_abs] using (by linarith : |(z : ℝ)| < 2) : (|z| : ℝ) < 2)
    have := abs_nonneg z
    rcases (by omega : |z| = 0 ∨ |z| = 1) with h0 | h1'
    · left; rw [show (z : ℝ) = 0 by exact_mod_cast abs_eq_zero.mp h0]; simp
    · right; rw [← Int.cast_abs, h1', Int.cast_one]; norm_num
  refine (isStarClosed_iff _).mpr ⟨hsys, fun l₁ hl₁ l₂ hl₂ l₃ hne hcos hS ↦ ?_⟩
  obtain ⟨v₁, hv1, hl1, hn1, rfl⟩ := (mem_rootSphereLines hL l₁).mp hl₁
  obtain ⟨v₂, hv2, hl2, hn2', rfl⟩ := (mem_rootSphereLines hL l₂).mp hl₂
  have hstep {w : E} (hw : w ≠ 0) (hlw : w ∈ rootLattice L) (hnw : ‖w‖ ^ 2 = 2)
      (hmkw : mk ℝ w hw = mk ℝ v₂ hv2) (hin : ⟪v₁, w⟫_ℝ = -1) : l₃ ∈ rootSphereLines hL := by
    have hzn : ‖-(v₁ + w)‖ ^ 2 = 2 := by
      rw [norm_neg, norm_add_sq_real, hn1, hnw, hin]; norm_num
    have hst0 := isStar_of_sq2_sum_zero hn1 hnw hzn (by abel); rw [hmkw] at hst0
    rw [(existsUnique_starThird hne hcos).unique hS hst0, mem_rootSphereLines hL]
    exact ⟨-(v₁ + w), nz_sq2 hzn, neg_mem (add_mem hl1 hlw), hzn, rfl⟩
  rw [lineCosine_mk, norm_s2 hn1, norm_s2 hn2', Real.mul_self_sqrt (by norm_num)] at hcos
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp (by linarith) with hp | hn
  · exact hstep (neg_ne_zero.mpr hv2) (neg_mem hl2) (by simpa) (mk_neg_eq hv2)
      (by rw [inner_neg_right, hp])
  · exact hstep hv2 hl2 hn2' rfl hn

/-- The star-closure of a line system `L`: the smallest star-closed line system containing `L`
(for non-line-systems, totalized as `L`). -/
noncomputable def starClosure (L : Finset (ℙ ℝ E)) : Finset (ℙ ℝ E) :=
  let _ := Classical.propDecidable
  if hL : IsLineSystem L then
    (rootSphereLines hL).filter fun l ↦ ∀ M : Finset (ℙ ℝ E), L ⊆ M → IsStarClosed M → l ∈ M
  else L
private lemma starClosure_of_not {L : Finset (ℙ ℝ E)} (hL : ¬ IsLineSystem L) :
    starClosure L = L := by dsimp [starClosure]; rw [dite_eq_right_of_eq_false (eq_false hL)]
private lemma mem_starClosure_of_isLineSystem {L : Finset (ℙ ℝ E)} (hL : IsLineSystem L)
    (l : ℙ ℝ E) : l ∈ starClosure L ↔
      l ∈ rootSphereLines hL ∧ ∀ M : Finset (ℙ ℝ E), L ⊆ M → IsStarClosed M → l ∈ M := by
  classical
  dsimp [starClosure]; rw [dite_eq_left_of_eq_true (eq_true hL), mem_filter]
theorem subset_starClosure (L : Finset (ℙ ℝ E)) : L ⊆ starClosure L := fun l hl ↦ by
  classical
  by_cases hL : IsLineSystem L
  · rw [mem_starClosure_of_isLineSystem hL]
    exact ⟨(mem_rootSphereLines hL l).mpr ⟨rVec l, nz_sq2 (rVec_norm_sq l),
      subset_span ⟨l, hl, rfl⟩, rVec_norm_sq l, mk_rVec l⟩, fun _ hLM _ ↦ hLM hl⟩
  · rwa [starClosure_of_not hL]
theorem isLineSystem_starClosure {L : Finset (ℙ ℝ E)} (hL : IsLineSystem L) :
    IsLineSystem (starClosure L) :=
  (isStarClosed_rootSphereLines hL).1.subset fun _ hl ↦
    ((mem_starClosure_of_isLineSystem hL _).mp hl).1
theorem isStarClosed_starClosure {L : Finset (ℙ ℝ E)} (hL : IsLineSystem L) :
    IsStarClosed (starClosure L) := by
  classical
  refine (isStarClosed_iff _).mpr ⟨isLineSystem_starClosure hL,
    fun l₁ hl₁ l₂ hl₂ l₃ hne hcos hS ↦ ?_⟩
  rw [mem_starClosure_of_isLineSystem hL] at hl₁ hl₂ ⊢
  exact ⟨((isStarClosed_iff _).mp (isStarClosed_rootSphereLines hL)).2 l₁ hl₁.1 l₂ hl₂.1 l₃
    hne hcos hS, fun M hLM hM ↦ ((isStarClosed_iff M).mp hM).2 l₁ (hl₁.2 M hLM hM) l₂
    (hl₂.2 M hLM hM) l₃ hne hcos hS⟩
theorem starClosure_minimal {L M : Finset (ℙ ℝ E)} (hsub : L ⊆ M) (hM : IsStarClosed M) :
    starClosure L ⊆ M := fun l hl ↦ by
  classical
  by_cases hL : IsLineSystem L
  · exact ((mem_starClosure_of_isLineSystem hL l).mp hl).2 M hsub hM
  · rw [starClosure_of_not hL] at hl; exact hsub hl
theorem isStarClosed_iff_starClosure_eq (L : Finset (ℙ ℝ E)) :
    IsStarClosed L ↔ IsLineSystem L ∧ starClosure L = L :=
  ⟨fun hL ↦ ⟨hL.1, Subset.antisymm (starClosure_minimal Subset.rfl hL) (subset_starClosure L)⟩,
   fun ⟨hL, heq⟩ ↦ heq ▸ isStarClosed_starClosure hL⟩
@[simp] theorem starClosure_idem (L : Finset (ℙ ℝ E)) :
    starClosure (starClosure L) = starClosure L := by
  by_cases hL : IsLineSystem L
  · exact ((isStarClosed_iff_starClosure_eq _).mp (isStarClosed_starClosure hL)).2
  · rw [starClosure_of_not hL, starClosure_of_not hL]
theorem submodule_le_span_of_mem_starClosure {L : Finset (ℙ ℝ E)} {l : ℙ ℝ E}
    (hl : l ∈ starClosure L) : l.submodule ≤ span ℝ (⋃ m ∈ L, (m.submodule : Set E)) := by
  classical
  by_cases hL : IsLineSystem L
  · obtain ⟨_, _, hvlat, _, rfl⟩ :=
      (mem_rootSphereLines hL l).mp ((mem_starClosure_of_isLineSystem hL l).mp hl).1
    rw [submodule_mk, span_singleton_le_iff_mem]
    have hsp : rootLattice L ≤ (span ℝ (⋃ m ∈ L, (m.submodule : Set E))).restrictScalars ℤ :=
      span_le.mpr fun x ⟨m, hm, hm_eq⟩ ↦ hm_eq ▸ subset_span
        (Set.mem_iUnion₂.mpr ⟨m, hm, mem_sub_of_mk_eq (mk_rVec m)⟩)
    exact hsp hvlat
  · rw [starClosure_of_not hL] at hl
    exact fun _ hx ↦ subset_span (Set.mem_iUnion₂.mpr ⟨l, hl, hx⟩)
theorem mem_starClosure_iff {L : Finset (ℙ ℝ E)} (hL : IsLineSystem L) (l : ℙ ℝ E) :
    l ∈ starClosure L ↔ ∀ M : Finset (ℙ ℝ E), L ⊆ M → IsStarClosed M → l ∈ M :=
  ⟨fun hl _ hLM hM ↦ starClosure_minimal hLM hM hl,
   fun h ↦ h (starClosure L) (subset_starClosure L) (isStarClosed_starClosure hL)⟩
theorem starClosure_def {L : Finset (ℙ ℝ E)} (hL : IsLineSystem L) :
    L ⊆ starClosure L ∧ IsStarClosed (starClosure L) ∧
      ∀ M : Finset (ℙ ℝ E), L ⊆ M → IsStarClosed M → starClosure L ⊆ M :=
  ⟨subset_starClosure L, isStarClosed_starClosure hL, fun _ hLM hM ↦ starClosure_minimal hLM hM⟩

/-! ### 3. Non-Orthogonality Graph, Indecomposability, Star-Freeness, and Lemma 2.1 -/

/-- The non-orthogonality graph on a finite set of lines `L`. -/
def nonOrthGraph (L : Finset (ℙ ℝ E)) : SimpleGraph L where
  Adj x y := x ≠ y ∧ ¬ LineOrthogonal x.1 y.1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun ho ↦ h.2 (lineOrthogonal_comm.mp ho)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
theorem nonOrthGraph_def (L : Finset (ℙ ℝ E)) :
    (nonOrthGraph L).Adj = fun x y : L ↦ x ≠ y ∧ ¬ LineOrthogonal x.1 y.1 := by rfl
@[simp] theorem nonOrthGraph_adj (L : Finset (ℙ ℝ E)) (x y : L) :
    (nonOrthGraph L).Adj x y ↔ x ≠ y ∧ ¬ LineOrthogonal x.1 y.1 := by rfl

/-- A line system `L` is indecomposable if it cannot be partitioned into two nonempty mutually
orthogonal subsets. -/
def IsIndecomposable (L : Finset (ℙ ℝ E)) : Prop :=
  ¬ ∃ L₁ L₂ : Finset (ℙ ℝ E), L₁.Nonempty ∧ L₂.Nonempty ∧
    (∀ x, ¬ (x ∈ L₁ ∧ x ∈ L₂)) ∧ (∀ x, x ∈ L ↔ x ∈ L₁ ∨ x ∈ L₂) ∧
    ∀ l₁ ∈ L₁, ∀ l₂ ∈ L₂, LineOrthogonal l₁ l₂
theorem isIndecomposable_def (L : Finset (ℙ ℝ E)) :
    IsIndecomposable L ↔ ¬ ∃ L₁ L₂ : Finset (ℙ ℝ E), L₁.Nonempty ∧ L₂.Nonempty ∧
      (∀ x, ¬ (x ∈ L₁ ∧ x ∈ L₂)) ∧ (∀ x, x ∈ L ↔ x ∈ L₁ ∨ x ∈ L₂) ∧
      ∀ l₁ ∈ L₁, ∀ l₂ ∈ L₂, LineOrthogonal l₁ l₂ := by rfl
theorem isIndecomposable_iff [DecidableEq (ℙ ℝ E)] (L : Finset (ℙ ℝ E)) :
    IsIndecomposable L ↔
      ¬ ∃ L₁ L₂ : Finset (ℙ ℝ E), L₁.Nonempty ∧ L₂.Nonempty ∧ Disjoint L₁ L₂ ∧ L₁ ∪ L₂ = L ∧
        ∀ l₁ ∈ L₁, ∀ l₂ ∈ L₂, LineOrthogonal l₁ l₂ :=
  not_congr ⟨fun ⟨L₁, L₂, h1, h2, hd, hu, ho⟩ ↦ ⟨L₁, L₂, h1, h2,
      disjoint_left.mpr fun x h1' h2' ↦ hd x ⟨h1', h2'⟩, Finset.ext fun x ↦ by simp [hu], ho⟩,
    fun ⟨L₁, L₂, h1, h2, hd, hu, ho⟩ ↦ ⟨L₁, L₂, h1, h2,
      fun x ⟨h1', h2'⟩ ↦ disjoint_left.mp hd h1' h2', fun x ↦ by rw [← hu, mem_union], ho⟩⟩
theorem isIndecomposable_iff_connected {L : Finset (ℙ ℝ E)} (hL : L.Nonempty) :
    IsIndecomposable L ↔ (nonOrthGraph L).Connected := by
  classical
  rw [isIndecomposable_iff]; obtain ⟨x₀, hx₀⟩ := hL; let _ : Nonempty L := ⟨⟨x₀, hx₀⟩⟩
  constructor
  · intro hInd; by_contra hnc
    rw [SimpleGraph.connected_iff_exists_forall_reachable] at hnc; push Not at hnc
    obtain ⟨v, hnv⟩ := hnc ⟨x₀, hx₀⟩
    let L₁ := L.filter fun z ↦ ∃ hz : z ∈ L, (nonOrthGraph L).Reachable ⟨x₀, hx₀⟩ ⟨z, hz⟩
    apply hInd; refine ⟨L₁, L \ L₁, ⟨x₀, mem_filter.mpr ⟨hx₀, hx₀, .refl _⟩⟩,
      ⟨v.1, mem_sdiff.mpr ⟨v.2, fun hv1 ↦ hnv (mem_filter.mp hv1).2.2⟩⟩,
      disjoint_sdiff_self_right, union_sdiff_of_subset (filter_subset _ _),
      fun l₁ hl₁ l₂ hl₂ ↦ ?_⟩
    obtain ⟨_, _, hr1⟩ := mem_filter.mp hl₁; obtain ⟨hl2L, hl2n⟩ := mem_sdiff.mp hl₂
    by_contra hno
    exact hl2n (mem_filter.mpr ⟨hl2L, hl2L, hr1.trans
      ((nonOrthGraph_adj L _ _).mpr ⟨fun heq ↦ by cases heq; exact hl2n hl₁, hno⟩).reachable⟩)
  · rintro hconn ⟨L₁, L₂, ⟨u, hu⟩, ⟨v, hv⟩, hdisj, hunion, horth⟩
    obtain ⟨w⟩ := hconn.preconnected ⟨u, hunion ▸ mem_union_left L₂ hu⟩
      ⟨v, hunion ▸ mem_union_right L₁ hv⟩
    have hcross {a b : L} (wk : (nonOrthGraph L).Walk a b) : a.1 ∈ L₁ → b.1 ∉ L₁ → False := by
      induction wk with
      | nil => exact fun ha hna ↦ hna ha
      | @cons x y z hxy _ ih =>
        intro hx hnz; by_cases hy : y.1 ∈ L₁
        · exact ih hy hnz
        · exact ((nonOrthGraph_adj L x y).mp hxy).2 (horth x.1 hx y.1
            ((mem_union.mp (hunion ▸ y.2)).resolve_left hy))
    exact hcross w hu (disjoint_right.mp hdisj hv)

/-- A line system `L` is star-free when it contains no star. -/
def IsStarFree (L : Finset (ℙ ℝ E)) : Prop := IsLineSystem L ∧ ¬ ∃ S ⊆ L, IsStar S
theorem isStarFree_def (L : Finset (ℙ ℝ E)) :
    IsStarFree L ↔ IsLineSystem L ∧ ¬ ∃ S ⊆ L, IsStar S := by rfl
theorem isStarFree_iff (L : Finset (ℙ ℝ E)) :
    IsStarFree L ↔ IsLineSystem L ∧ ∀ S ⊆ L, ¬ IsStar S := by
  simp only [isStarFree_def, not_exists, not_and]
theorem IsStarFree.isLineSystem {L : Finset (ℙ ℝ E)} (hL : IsStarFree L) :
    IsLineSystem L := ((isStarFree_def L).mp hL).1
theorem isStarFree_iff_span_finrank_three (L : Finset (ℙ ℝ E)) :
    IsStarFree L ↔ IsLineSystem L ∧
      ∀ l₁ ∈ L, ∀ l₂ ∈ L, ∀ l₃ ∈ L, l₁ ≠ l₂ → l₁ ≠ l₃ → l₂ ≠ l₃ →
        ¬ LineOrthogonal l₁ l₂ → ¬ LineOrthogonal l₁ l₃ → ¬ LineOrthogonal l₂ l₃ →
        Module.finrank ℝ (span ℝ ((l₁.submodule : Set E) ∪ l₂.submodule ∪ l₃.submodule)) = 3 := by
  classical
  constructor
  · rintro ⟨hL, hfree⟩; refine ⟨hL, fun l₁ hl1 l₂ hl2 l₃ hl3 h12 h13 h23 ho12 ho13 ho23 ↦ ?_⟩
    have hc12 := (hL.cosine_eq_zero_or_half hl1 hl2 h12).resolve_left ho12
    have hc13 := (hL.cosine_eq_zero_or_half hl1 hl3 h13).resolve_left ho13
    have hc23 := (hL.cosine_eq_zero_or_half hl2 hl3 h23).resolve_left ho23
    obtain ⟨u₁, h₁, n₁, rfl⟩ := exists_unitRep l₁
    obtain ⟨u₂, h₂, n₂, rfl, hi12⟩ := exists_unitRep_inner_half n₁ h₁ (-(1 / 2)) (Or.inr rfl)
      (by rw [lineCosine_comm]; exact hc12)
    obtain ⟨u₃, h₃, n₃, rfl⟩ := exists_unitRep l₃
    rw [span_union_three, span_three_eq_range]
    have : FiniteDimensional ℝ (span ℝ (Set.range ![u₁, u₂, u₃])) :=
      Module.Finite.span_of_finite ℝ (Set.finite_range _)
    have hle3 : Module.finrank ℝ (span ℝ (Set.range ![u₁, u₂, u₃])) ≤ 3 :=
      (finrank_range_le_card (R := ℝ) ![u₁, u₂, u₃]).trans (by simp)
    have hge2 : 2 ≤ Module.finrank ℝ (span ℝ (Set.range ![u₁, u₂, u₃])) := by
      have hli := linearIndependent_pair n₁ n₂ (by rw [real_inner_comm]; exact hi12)
      have h2 := Submodule.finrank_mono (span_mono (R := ℝ) (show (Set.range ![u₁, u₂] : Set E) ⊆
        Set.range ![u₁, u₂, u₃] from fun _ ⟨i, hi⟩ ↦ by
          fin_cases i <;> [exact ⟨0, hi⟩; exact ⟨1, hi⟩]))
      rwa [finrank_span_eq_card hli, Fintype.card_fin] at h2
    have hne2 : Module.finrank ℝ (span ℝ (Set.range ![u₁, u₂, u₃])) ≠ 2 := fun h2 ↦ by
      apply ((isStarFree_iff L).mp ⟨hL, hfree⟩).2 {mk ℝ u₁ h₁, mk ℝ u₂ h₂, mk ℝ u₃ h₃}
        (by simp [insert_subset_iff, hl1, hl2, hl3])
      refine (isStar_iff_pairwise_cosine_and_finrank _).mpr
        ⟨card_eq_three.mpr ⟨_, _, _, h12, h13, h23, rfl⟩,
          (isEquiangularWith_iff _ _).mpr ⟨by norm_num, fun a ha b hb hab ↦ ?_⟩,
          by rw [span_three_eq_range]; exact h2⟩
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        try exact absurd rfl hab
      all_goals first | exact hc12 | exact hc13 | exact hc23 |
        exact (lineCosine_comm _ _).trans hc12 | exact (lineCosine_comm _ _).trans hc13 |
        exact (lineCosine_comm _ _).trans hc23
    omega
  · rintro ⟨hL, h3⟩; refine (isStarFree_iff L).mpr ⟨hL, fun S hSL hS ↦ ?_⟩
    obtain ⟨hcard, hEqui, hfin⟩ := (isStar_iff_pairwise_cosine_and_finrank S).mp hS
    obtain ⟨l₁, l₂, l₃, h12, h13, h23, rfl⟩ := card_eq_three.mp hcard
    have hno {a b : ℙ ℝ E} (h : lineCosine a b = 1 / 2) : ¬ LineOrthogonal a b := fun ho ↦ by
      rw [lineOrthogonal_iff, h] at ho; norm_num at ho
    have h3' := h3 l₁ (hSL (by simp)) l₂ (hSL (by simp)) l₃ (hSL (by simp)) h12 h13 h23
      (hno (hEqui.lineCosine_eq (by simp) (by simp) h12))
      (hno (hEqui.lineCosine_eq (by simp) (by simp) h13))
      (hno (hEqui.lineCosine_eq (by simp) (by simp) h23))
    rw [span_union_three, hfin] at h3'; omega

/-- Lemma 2.1: Every line in a line system `L` outside a star `S ⊆ L` is orthogonal to either
`1` or `3` members of `S`. -/
theorem star_orthogonality_one_or_three [DecidableEq (ℙ ℝ E)] {L S : Finset (ℙ ℝ E)}
    (hL : IsLineSystem L) (hS : IsStar S) (hsub : S ⊆ L) {l : ℙ ℝ E}
    [DecidablePred (LineOrthogonal l)] (hl : l ∈ L \ S) :
    (S.filter (LineOrthogonal l)).card = 1 ∨ (S.filter (LineOrthogonal l)).card = 3 := by
  classical
  rcases (isStar_iff S).mp hS with ⟨hcard, u₁, u₂, u₃, h₁, h₂, h₃, n₁, n₂, n₃, rfl, hsum⟩
  obtain ⟨h12, h13, h23⟩ := card_three_ne hcard
  obtain ⟨v, hv, nv, rfl⟩ := exists_unitRep l; obtain ⟨hlL, hnS⟩ := mem_sdiff.mp hl
  have hin {u : E} (hu : u ≠ 0) (nu : ‖u‖ = 1)
      (huS : mk ℝ u hu ∈ ({mk ℝ u₁ h₁, mk ℝ u₂ h₂, mk ℝ u₃ h₃} : Finset (ℙ ℝ E))) :
      (⟪v, u⟫_ℝ = 0 ↔ LineOrthogonal (mk ℝ v hv) (mk ℝ u hu)) ∧
      (⟪v, u⟫_ℝ = 0 ∨ ⟪v, u⟫_ℝ = 1 / 2 ∨ ⟪v, u⟫_ℝ = -(1 / 2)) := by
    refine ⟨(lineOrthogonal_mk v u hv hu).symm, ?_⟩
    rcases (isLineSystem_iff L).mp hL _ hlL _ (hsub huS) (fun heq ↦ hnS (heq ▸ huS)) with h0 | h1
    · rw [lineCosine_eq_abs_inner_of_unit nv nu, abs_eq_zero] at h0; exact Or.inl h0
    · exact Or.inr (inner_pm_half nv nu h1)
  obtain ⟨ho1, hv1⟩ := hin h₁ n₁ (by simp); obtain ⟨ho2, hv2⟩ := hin h₂ n₂ (by simp)
  obtain ⟨ho3, hv3⟩ := hin h₃ n₃ (by simp)
  have hsum0 : ⟪v, u₁⟫_ℝ + ⟪v, u₂⟫_ℝ + ⟪v, u₃⟫_ℝ = 0 := by
    rw [← inner_add_right, ← inner_add_right, hsum, inner_zero_right]
  rw [card_filter, sum_insert (by simp [h12, h13]), sum_insert (by simp [h23]), sum_singleton]
  simp only [← ho1, ← ho2, ← ho3]
  rcases hv1 with e1 | e1 | e1 <;> rcases hv2 with e2 | e2 | e2 <;>
    rcases hv3 with e3 | e3 | e3 <;>
    (simp only [e1, e2, e3] at hsum0 ⊢; norm_num at hsum0) <;> norm_num

end Papers.arxiv_2012_03933
