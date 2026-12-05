module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Felipe Prieto-Martínez, "A solution to
   two old problems by Menger concerning angle spaces", arXiv:2011.12152 (v3),
   https://arxiv.org/abs/2011.12152v3. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Metric.AngleSpace
public import Papers.arxiv_2011_12152.Basic
public import Papers.arxiv_2011_12152.Trigon
public import Papers.arxiv_2011_12152.TetragonDegenerate
public import Papers.arxiv_2011_12152.TetragonMetrizability
public import Mathlib.Data.Fin.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Section 3 (Part IIIa): Propagated Distance `d_{A,B,λ}(C,D)` for

Formalization of the propagated distance function $d_{A,B,\lambda}(C,D)$ used in the proof of
Theorem  (`manuscript.tex:407-456`, Cases 1–4) of Prieto-Martínez
(`arXiv:2011.12152v3`) under standard Lean axioms:

1. **Non-collinearity of four-point sets**: `NotAllCollinear4 S a b c d` expressing that
   `{a, b, c, d}` contains at least three pairwise distinct non-collinear points, with permutation
   and pullback API.
2. **Propagated distance `propagatedDist`**: defines $d_{A,B,\lambda}(C,D)$ across all cases (with
   diagonal guard `C = D => 0`, degenerate guard `A = B => 0`, intersecting pairs, and disjoint
   pairs `{A, B} ∩ {C, D} = ∅`).
3. **Consistency, positivity, symmetry, scaling, and reciprocity**: proves that in any Euclidean
   angle space satisfying `SatisfiesSecondAxiomOfCollinearity` and `SatisfiesTetragonMetrizability`,
   `propagatedDist` coincides with the distance ratio `(d(C,D) / d(A,B)) * λ` on any local
   3- or 4-point compatible metric (`propagatedDist_eq_dist_ratio`), agrees across all nondegenerate
   sine formulas, and satisfies positivity, symmetry, scaling, reciprocity, and ambient
   compatibility (`propagatedDist_eq_dist_of_isEuclideanCompatible`).
-/

public section

namespace Papers.arxiv_2011_12152

open Metric

/-! ### Four-Point Non-Collinearity Predicate -/

section NotAllCollinear4

/-- Four points `a, b, c, d` are *not all collinear* in `S` if `{a, b, c, d}` contains at least
three pairwise distinct non-collinear points. -/
def NotAllCollinear4 {X : Type*} (S : Metric.AngleSpace X) (a b c d : X) : Prop :=
  ∃ x ∈ ({a, b, c, d} : Set X), ∃ y ∈ ({a, b, c, d} : Set X), ∃ z ∈ ({a, b, c, d} : Set X),
    x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ ¬ S.Collinear x y z

/-- Unfolding characterization of `NotAllCollinear4`. -/
theorem notAllCollinear4_def {X : Type*} (S : Metric.AngleSpace X) (a b c d : X) :
    NotAllCollinear4 S a b c d ↔
      ∃ x ∈ ({a, b, c, d} : Set X), ∃ y ∈ ({a, b, c, d} : Set X),
        ∃ z ∈ ({a, b, c, d} : Set X), x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ ¬ S.Collinear x y z :=
  Iff.rfl

/-- Simplification equivalence for `NotAllCollinear4`. -/
@[simp, grind =]
theorem notAllCollinear4_iff {X : Type*} {S : Metric.AngleSpace X} {a b c d : X} :
    NotAllCollinear4 S a b c d ↔
      ∃ x ∈ ({a, b, c, d} : Set X), ∃ y ∈ ({a, b, c, d} : Set X),
        ∃ z ∈ ({a, b, c, d} : Set X), x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ ¬ S.Collinear x y z :=
  Iff.rfl

private lemma notAllCollinear4_of_subset {X : Type*} {S : Metric.AngleSpace X}
    {a b c d a' b' c' d' : X}
    (hsub : ({a, b, c, d} : Set X) ⊆ {a', b', c', d'})
    (h : NotAllCollinear4 S a b c d) :
    NotAllCollinear4 S a' b' c' d' := by
  obtain ⟨x, hx, y, hy, z, hz, hxy, hyz, hxz, hnd⟩ := h
  exact ⟨x, hsub hx, y, hsub hy, z, hsub hz, hxy, hyz, hxz, hnd⟩

/-- Swapping the first two arguments preserves `NotAllCollinear4`. -/
theorem notAllCollinear4_swap_base {X : Type*} {S : Metric.AngleSpace X} {a b c d : X} :
    NotAllCollinear4 S a b c d ↔ NotAllCollinear4 S b a c d :=
  ⟨notAllCollinear4_of_subset (by intro t ht; simp only [Set.mem_insert_iff,
    Set.mem_singleton_iff] at ht ⊢; tauto),
   notAllCollinear4_of_subset (by intro t ht; simp only [Set.mem_insert_iff,
    Set.mem_singleton_iff] at ht ⊢; tauto)⟩

/-- Swapping the last two arguments preserves `NotAllCollinear4`. -/
theorem notAllCollinear4_swap_target {X : Type*} {S : Metric.AngleSpace X} {a b c d : X} :
    NotAllCollinear4 S a b c d ↔ NotAllCollinear4 S a b d c :=
  ⟨notAllCollinear4_of_subset (by intro t ht; simp only [Set.mem_insert_iff,
    Set.mem_singleton_iff] at ht ⊢; tauto),
   notAllCollinear4_of_subset (by intro t ht; simp only [Set.mem_insert_iff,
    Set.mem_singleton_iff] at ht ⊢; tauto)⟩

/-- Swapping the pairs `(a, b)` and `(c, d)` preserves `NotAllCollinear4`. -/
theorem notAllCollinear4_swap_pairs {X : Type*} {S : Metric.AngleSpace X} {a b c d : X} :
    NotAllCollinear4 S a b c d ↔ NotAllCollinear4 S c d a b :=
  ⟨notAllCollinear4_of_subset (by intro t ht; simp only [Set.mem_insert_iff,
    Set.mem_singleton_iff] at ht ⊢; tauto),
   notAllCollinear4_of_subset (by intro t ht; simp only [Set.mem_insert_iff,
    Set.mem_singleton_iff] at ht ⊢; tauto)⟩

/-- Any non-collinear triple inside `{a, b, c, d}` witnesses `NotAllCollinear4 S a b c d`. -/
theorem notAllCollinear4_of_not_collinear {X : Type*} {S : Metric.AngleSpace X}
    {a b c d x y z : X}
    (hx : x ∈ ({a, b, c, d} : Set X)) (hy : y ∈ ({a, b, c, d} : Set X))
    (hz : z ∈ ({a, b, c, d} : Set X))
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) (hnd : ¬ S.Collinear x y z) :
    NotAllCollinear4 S a b c d :=
  ⟨x, hx, y, hy, z, hz, hxy, hyz, hxz, hnd⟩

/-- Three non-collinear points `a, b, c` witness `NotAllCollinear4 S a b c d` for any `d`. -/
theorem notAllCollinear4_of_triple {X : Type*} {S : Metric.AngleSpace X} {a b c d : X}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (hnd : ¬ S.Collinear a b c) :
    NotAllCollinear4 S a b c d :=
  ⟨a, by simp, b, by simp, c, by simp, hab, hbc, hac, hnd⟩

/-- Pullback equivalence for `NotAllCollinear4`. -/
theorem notAllCollinear4_pullback_iff {V W : Type*} {S : Metric.AngleSpace W}
    {ι : V → W} (hι : Function.Injective ι) {a b c d : V} :
    NotAllCollinear4 (S.pullback ι hι) a b c d ↔ NotAllCollinear4 S (ι a) (ι b) (ι c) (ι d) := by
  constructor
  · rintro ⟨x, hx, y, hy, z, hz, hxy, hyz, hxz, hnd⟩
    have lift : ∀ {t : V}, t ∈ ({a, b, c, d} : Set V) →
        ι t ∈ ({ι a, ι b, ι c, ι d} : Set W) := by
      intro t ht; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢
      rcases ht with rfl | rfl | rfl | rfl <;> simp
    exact ⟨ι x, lift hx, ι y, lift hy, ι z, lift hz,
      hι.ne hxy, hι.ne hyz, hι.ne hxz,
      fun h ↦ hnd ((AngleSpace.pullback_collinear_iff hι).mpr h)⟩
  · rintro ⟨u, hu, v, hv, w, hw, huv, hvw, huw, hnd⟩
    have pull : ∀ {q : W}, q ∈ ({ι a, ι b, ι c, ι d} : Set W) →
        ∃ t ∈ ({a, b, c, d} : Set V), ι t = q := by
      intro q hq; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact ⟨a, by simp, rfl⟩
      · exact ⟨b, by simp, rfl⟩
      · exact ⟨c, by simp, rfl⟩
      · exact ⟨d, by simp, rfl⟩
    obtain ⟨x, hx, rfl⟩ := pull hu
    obtain ⟨y, hy, rfl⟩ := pull hv
    obtain ⟨z, hz, rfl⟩ := pull hw
    exact ⟨x, hx, y, hy, z, hz, fun h ↦ huv (congrArg ι h), fun h ↦ hvw (congrArg ι h),
      fun h ↦ huw (congrArg ι h), fun h ↦ hnd ((AngleSpace.pullback_collinear_iff hι).mp h)⟩

private lemma not_collinear_of_three_mem_notAllCollinear4 {X : Type*} {S : Metric.AngleSpace X}
    {a b c d : X} (hnot : NotAllCollinear4 S a b c d)
    {p q r : X} (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r)
    (hsub : ({a, b, c, d} : Set X) ⊆ {p, q, r}) :
    ¬ S.Collinear p q r := by
  intro hcol
  obtain ⟨x, hx, y, hy, z, hz, hxy, hyz, hxz, hnd⟩ := hnot
  have hmem : ∀ t ∈ ({a, b, c, d} : Set X), t = p ∨ t = q ∨ t = r := fun t ht ↦ by
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hsub ht
  rcases hmem x hx with rfl | rfl | rfl <;>
    rcases hmem y hy with rfl | rfl | rfl <;>
    rcases hmem z hz with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hxy
    | exact absurd rfl hyz
    | exact absurd rfl hxz
    | exact hnd hcol
    | exact hnd hcol.perm_132
    | exact hnd hcol.perm_213
    | exact hnd hcol.perm_231
    | exact hnd hcol.perm_312
    | exact hnd hcol.perm_321

private lemma extract_between_triple {X : Type*} {S : Metric.AngleSpace X} {p q r : X}
    (hc : S.Collinear p q r) :
    ∃ r₁ r₂ r₃ : X, S.between r₁ r₂ r₃ ∧ ({r₁, r₂, r₃} : Set X) = {p, q, r} := by
  rcases S.collinear_iff.mp hc with h | h | h
  · exact ⟨q, p, r, h, by ext z; simp; tauto⟩
  · exact ⟨p, q, r, h, rfl⟩
  · exact ⟨p, r, q, h, by ext z; simp; tauto⟩

private lemma two_common_of_four_subsets {X : Type*} [DecidableEq X]
    {A B C D : X} {p₁ p₂ p₃ q₁ q₂ q₃ : X}
    (hp12 : p₁ ≠ p₂) (hp23 : p₂ ≠ p₃) (hp13 : p₁ ≠ p₃)
    (hq12 : q₁ ≠ q₂) (hq23 : q₂ ≠ q₃) (hq13 : q₁ ≠ q₃)
    (hpSub : ({p₁, p₂, p₃} : Finset X) ⊆ {A, B, C, D})
    (hqSub : ({q₁, q₂, q₃} : Finset X) ⊆ {A, B, C, D}) :
    ∃ u v : X, u ≠ v ∧ u ∈ ({p₁, p₂, p₃} : Set X) ∧ u ∈ ({q₁, q₂, q₃} : Set X) ∧
      v ∈ ({p₁, p₂, p₃} : Set X) ∧ v ∈ ({q₁, q₂, q₃} : Set X) := by
  let P : Finset X := {p₁, p₂, p₃}
  let Q : Finset X := {q₁, q₂, q₃}
  let U : Finset X := {A, B, C, D}
  have hP3 : P.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp [hp12, hp13, hp23]
  have hQ3 : Q.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp [hq12, hq13, hq23]
  have hU4 : U.card ≤ 4 := by
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
  have hUnion : (P ∪ Q).card ≤ 4 :=
    (Finset.card_le_card (Finset.union_subset hpSub hqSub)).trans hU4
  have hInter : 2 ≤ (P ∩ Q).card := by
    have hcard := Finset.card_union_add_card_inter P Q
    omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (P ∩ Q).card)
  rw [Finset.mem_inter] at hu hv
  exact ⟨u, v, huv, by simpa [P] using hu.1, by simpa [Q] using hu.2,
    by simpa [P] using hv.1, by simpa [Q] using hv.2⟩

private lemma not_two_collinear_triples_of_notAllCollinear4 {X : Type*} {S : Metric.AngleSpace X}
    {A B C D : X} (hAB : A ≠ B) (hAC : A ≠ C) (hAD : A ≠ D)
    (hBC : B ≠ C) (hBD : B ≠ D) (hCD : C ≠ D) (hnot : NotAllCollinear4 S A B C D)
    {p₁ p₂ p₃ q₁ q₂ q₃ : X}
    (hp12 : p₁ ≠ p₂) (hp23 : p₂ ≠ p₃) (hp13 : p₁ ≠ p₃)
    (hq12 : q₁ ≠ q₂) (hq23 : q₂ ≠ q₃) (hq13 : q₁ ≠ q₃)
    (hpSub : ({p₁, p₂, p₃} : Set X) ⊆ {A, B, C, D})
    (hqSub : ({q₁, q₂, q₃} : Set X) ⊆ {A, B, C, D})
    (hne : ({p₁, p₂, p₃} : Set X) ≠ {q₁, q₂, q₃})
    (hcol1 : S.Collinear p₁ p₂ p₃) (hcol2 : S.Collinear q₁ q₂ q₃) : False := by
  classical
  have hpSubF : ({p₁, p₂, p₃} : Finset X) ⊆ {A, B, C, D} := fun t ht ↦ by
    simpa using hpSub (by simpa using ht)
  have hqSubF : ({q₁, q₂, q₃} : Finset X) ⊆ {A, B, C, D} := fun t ht ↦ by
    simpa using hqSub (by simpa using ht)
  have hneF : ({p₁, p₂, p₃} : Finset X) ≠ {q₁, q₂, q₃} := fun h ↦
    hne (by ext t; simpa using Finset.ext_iff.mp h t)
  obtain ⟨u, v, huv, huP, huQ, hvP, hvQ⟩ := two_common_of_four_subsets
    hp12 hp23 hp13 hq12 hq23 hq13 hpSubF hqSubF
  obtain ⟨r₁, r₂, r₃, hr, hrset⟩ := extract_between_triple hcol1
  obtain ⟨s₁, s₂, s₃, hs, hsset⟩ := extract_between_triple hcol2
  have huR : u ∈ ({r₁, r₂, r₃} : Set X) := hrset.symm ▸ huP
  have hvR : v ∈ ({r₁, r₂, r₃} : Set X) := hrset.symm ▸ hvP
  have huS : u ∈ ({s₁, s₂, s₃} : Set X) := hsset.symm ▸ huQ
  have hvS : v ∈ ({s₁, s₂, s₃} : Set X) := hsset.symm ▸ hvQ
  have hUnionSub : ({r₁, r₂, r₃, s₁, s₂, s₃} : Set X) ⊆ {A, B, C, D} := by
    intro t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    have hcases : t ∈ ({r₁, r₂, r₃} : Set X) ∨ t ∈ ({s₁, s₂, s₃} : Set X) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
    rcases hcases with htR | htS
    · rw [hrset] at htR; exact hpSub htR
    · rw [hsset] at htS; exact hqSub htS
  have hEq : ({r₁, r₂, r₃, s₁, s₂, s₃} : Finset X) = {A, B, C, D} := by
    refine Finset.eq_of_subset_of_card_le
      (fun t ht ↦ by simpa using hUnionSub (by simpa using ht)) ?_
    have h4 : ({A, B, C, D} : Finset X).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton] <;>
        simp [hAB, hAC, hAD, hBC, hBD, hCD]
    have hR : ({r₁, r₂, r₃} : Finset X) = {p₁, p₂, p₃} := by
      ext t; simpa using Set.ext_iff.mp hrset t
    have hS : ({s₁, s₂, s₃} : Finset X) = {q₁, q₂, q₃} := by
      ext t; simpa using Set.ext_iff.mp hsset t
    have hsub3 : ({p₁, p₂, p₃} : Finset X) ⊂ {p₁, p₂, p₃} ∪ {q₁, q₂, q₃} :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun heq ↦ hneF (by
        have hQP : ({q₁, q₂, q₃} : Finset X) ⊆ {p₁, p₂, p₃} :=
          heq ▸ Finset.subset_union_right
        exact (Finset.eq_of_subset_of_card_le hQP (by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton,
            Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
            simp [hp12, hp13, hp23, hq12, hq13, hq23])).symm)⟩
    have hlt := Finset.card_lt_card hsub3
    have h3 : ({p₁, p₂, p₃} : Finset X).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
        simp [hp12, hp13, hp23]
    have hUnionEq : ({r₁, r₂, r₃, s₁, s₂, s₃} : Finset X) = {r₁, r₂, r₃} ∪ {s₁, s₂, s₃} := by
      ext t; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]; tauto
    rw [hUnionEq, hR, hS]
    omega
  obtain ⟨x, hx, y, hy, z, hz, hxy, hyz, hxz, hnd⟩ := hnot
  have memUnion : ∀ t ∈ ({A, B, C, D} : Set X), t ∈ ({r₁, r₂, r₃, s₁, s₂, s₃} : Set X) := by
    intro t ht
    have hF : t ∈ ({A, B, C, D} : Finset X) := by simpa using ht
    rw [← hEq] at hF
    simpa using hF
  exact hnd ((S.collinear_def _ _ _).mpr
    (S.isStrongBetweenness.strong_trans hr hs u v huv huR huS hvR hvS x y z hxy hyz hxz
      (memUnion x hx) (memUnion y hy) (memUnion z hz)))

private lemma exists_noncollinear_pair_of_four {X : Type*} {S : Metric.AngleSpace X}
    {A B C D : X} (hAB : A ≠ B) (hAC : A ≠ C) (hAD : A ≠ D)
    (hBC : B ≠ C) (hBD : B ≠ D) (hCD : C ≠ D) (hnot : NotAllCollinear4 S A B C D) :
    (¬ S.Collinear A B C ∧ ¬ S.Collinear A C D) ∨
    (¬ S.Collinear A B D ∧ ¬ S.Collinear B C D) ∨
    (¬ S.Collinear A B D ∧ ¬ S.Collinear A C D) ∨
    (¬ S.Collinear A B C ∧ ¬ S.Collinear B C D) := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have not_two : ∀ {p₁ p₂ p₃ q₁ q₂ q₃ : X}, p₁ ≠ p₂ → p₂ ≠ p₃ → p₁ ≠ p₃ →
      q₁ ≠ q₂ → q₂ ≠ q₃ → q₁ ≠ q₃ →
      ({p₁, p₂, p₃} : Set X) ⊆ {A, B, C, D} → ({q₁, q₂, q₃} : Set X) ⊆ {A, B, C, D} →
      ({p₁, p₂, p₃} : Set X) ≠ {q₁, q₂, q₃} →
      S.Collinear p₁ p₂ p₃ → S.Collinear q₁ q₂ q₃ → False :=
    fun hp12 hp23 hp13 hq12 hq23 hq13 hpS hqS hne hc1 hc2 ↦
      not_two_collinear_triples_of_notAllCollinear4 hAB hAC hAD hBC hBD hCD hnot
        hp12 hp23 hp13 hq12 hq23 hq13 hpS hqS hne hc1 hc2
  by_cases hABC : S.Collinear A B C
  · have hABD : ¬ S.Collinear A B D := fun hABD ↦
      not_two hAB hBC hAC hAB hBD hAD
        (by intro t ht; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢; tauto)
        (by intro t ht; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢; tauto)
        (by intro heq
            have : D ∈ ({A, B, C} : Set X) := heq ▸ by simp
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
            rcases this with rfl | rfl | rfl <;>
              first | exact hAD rfl | exact hBD rfl | exact hCD rfl)
        hABC hABD
    have hACD : ¬ S.Collinear A C D := fun hACD ↦
      not_two hAB hBC hAC hAC hCD hAD
        (by intro t ht; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢; tauto)
        (by intro t ht; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢; tauto)
        (by intro heq
            have : D ∈ ({A, B, C} : Set X) := heq ▸ by simp
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
            rcases this with rfl | rfl | rfl <;>
              first | exact hAD rfl | exact hBD rfl | exact hCD rfl)
        hABC hACD
    exact hACD (h3 hABD)
  · have hACD : S.Collinear A C D := by_contra fun hc ↦ absurd (h1 hABC) hc
    have hBCD : S.Collinear B C D := by_contra fun hc ↦ absurd (h4 hABC) hc
    exact not_two hAC hCD hAD hBC hCD hBD
      (by intro t ht; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢; tauto)
      (by intro t ht; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢; tauto)
      (by intro heq
          have : A ∈ ({B, C, D} : Set X) := heq.symm ▸ by simp
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
          rcases this with rfl | rfl | rfl <;>
            first | exact hAB rfl | exact hAC rfl | exact hAD rfl)
      hACD hBCD

end NotAllCollinear4

/-! ### Propagated Distance `d_{A,B,λ}(C,D)` (`manuscript.tex:427–452`) -/

section PropagatedDistDef

private noncomputable def propagatedDistDisjoint {X : Type*} (S : Metric.AngleSpace X)
    (A B : X) (lam : ℝ) (C D : X) : ℝ := by
  classical
  exact
    if ¬ S.Collinear A B C ∧ ¬ S.Collinear A C D then
      (Real.sin (S.angle C A D) / Real.sin (S.angle A D C)) *
        ((Real.sin (S.angle A B C) / Real.sin (S.angle A C B)) * lam)
    else if ¬ S.Collinear A B D ∧ ¬ S.Collinear B C D then
      (Real.sin (S.angle C B D) / Real.sin (S.angle B C D)) *
        ((Real.sin (S.angle B A D) / Real.sin (S.angle A D B)) * lam)
    else if ¬ S.Collinear A B D ∧ ¬ S.Collinear A C D then
      (Real.sin (S.angle C A D) / Real.sin (S.angle A C D)) *
        ((Real.sin (S.angle A B D) / Real.sin (S.angle A D B)) * lam)
    else if ¬ S.Collinear A B C ∧ ¬ S.Collinear B C D then
      (Real.sin (S.angle C B D) / Real.sin (S.angle B D C)) *
        ((Real.sin (S.angle B A C) / Real.sin (S.angle A C B)) * lam)
    else 0

/-- **Propagated distance function** $d_{A,B,\lambda}(C,D)$ (`manuscript.tex:407-456`)
determining `d(C, D)` from `d(A, B) = λ` whenever `A, B, C, D` are not all collinear. Handles
`C = D`, `A = B`, intersecting pairs, and disjoint pairs `{A,B} ∩ {C,D} = ∅`. -/
noncomputable def propagatedDist {X : Type*} (S : Metric.AngleSpace X)
    (A B : X) (lam : ℝ) (C D : X) : ℝ := by
  classical
  exact
    if C = D then 0
    else if A = B then 0
    else if (C = A ∧ D = B) ∨ (C = B ∧ D = A) then lam
    else if A = C then (Real.sin (S.angle A B D) / Real.sin (S.angle A D B)) * lam
    else if A = D then (Real.sin (S.angle A B C) / Real.sin (S.angle A C B)) * lam
    else if B = C then (Real.sin (S.angle B A D) / Real.sin (S.angle A D B)) * lam
    else if B = D then (Real.sin (S.angle B A C) / Real.sin (S.angle A C B)) * lam
    else propagatedDistDisjoint S A B lam C D

/-- Diagonal vanishing `d_{A,B,λ}(C, C) = 0`. -/
@[simp]
theorem propagatedDist_self {X : Type*} (S : Metric.AngleSpace X)
    (A B : X) (lam : ℝ) (C : X) :
    propagatedDist S A B lam C C = 0 := by
  classical
  simp [propagatedDist]

/-- Base-pair evaluation `d_{A,B,λ}(A, B) = λ` for `A ≠ B`. -/
theorem propagatedDist_base {X : Type*} (S : Metric.AngleSpace X)
    {A B : X} (hAB : A ≠ B) (lam : ℝ) :
    propagatedDist S A B lam A B = lam := by
  classical
  simp [propagatedDist, hAB, hAB.symm]

/-- Base-pair evaluation `d_{A,B,λ}(B, A) = λ` for `A ≠ B`. -/
theorem propagatedDist_base_symm {X : Type*} (S : Metric.AngleSpace X)
    {A B : X} (hAB : A ≠ B) (lam : ℝ) :
    propagatedDist S A B lam B A = lam := by
  classical
  simp [propagatedDist, hAB, hAB.symm]

/-- Positive homogeneity in `λ`:
`propagatedDist S A B (c * lam) C D = c * propagatedDist S A B lam C D`. -/
theorem propagatedDist_scale {X : Type*} (S : Metric.AngleSpace X)
    (A B : X) (c lam : ℝ) (C D : X) :
    propagatedDist S A B (c * lam) C D = c * propagatedDist S A B lam C D := by
  classical
  have hdisj : propagatedDistDisjoint S A B (c * lam) C D =
      c * propagatedDistDisjoint S A B lam C D := by
    dsimp only [propagatedDistDisjoint]
    by_cases c1 : ¬ S.Collinear A B C ∧ ¬ S.Collinear A C D
    · simp only [ite_eq_left_of_eq_true _ _ (eq_true c1)]; ring
    simp only [ite_eq_right_of_eq_false _ _ (eq_false c1)]
    by_cases c2 : ¬ S.Collinear A B D ∧ ¬ S.Collinear B C D
    · simp only [ite_eq_left_of_eq_true _ _ (eq_true c2)]; ring
    simp only [ite_eq_right_of_eq_false _ _ (eq_false c2)]
    by_cases c3 : ¬ S.Collinear A B D ∧ ¬ S.Collinear A C D
    · simp only [ite_eq_left_of_eq_true _ _ (eq_true c3)]; ring
    simp only [ite_eq_right_of_eq_false _ _ (eq_false c3)]
    by_cases c4 : ¬ S.Collinear A B C ∧ ¬ S.Collinear B C D
    · simp only [ite_eq_left_of_eq_true _ _ (eq_true c4)]; ring
    · simp only [ite_eq_right_of_eq_false _ _ (eq_false c4), mul_zero]
  dsimp only [propagatedDist]
  by_cases h1 : C = D; · simp [h1]
  simp only [ite_eq_right_of_eq_false _ _ (eq_false h1)]
  by_cases h2 : A = B; · simp [h2]
  simp only [ite_eq_right_of_eq_false _ _ (eq_false h2)]
  by_cases h3 : (C = A ∧ D = B) ∨ (C = B ∧ D = A); · simp [h3]
  simp only [ite_eq_right_of_eq_false _ _ (eq_false h3)]
  by_cases h4 : A = C; · simp only [ite_eq_left_of_eq_true _ _ (eq_true h4)]; ring
  simp only [ite_eq_right_of_eq_false _ _ (eq_false h4)]
  by_cases h5 : A = D; · simp only [ite_eq_left_of_eq_true _ _ (eq_true h5)]; ring
  simp only [ite_eq_right_of_eq_false _ _ (eq_false h5)]
  by_cases h6 : B = C; · simp only [ite_eq_left_of_eq_true _ _ (eq_true h6)]; ring
  simp only [ite_eq_right_of_eq_false _ _ (eq_false h6)]
  by_cases h7 : B = D; · simp only [ite_eq_left_of_eq_true _ _ (eq_true h7)]; ring
  simp only [ite_eq_right_of_eq_false _ _ (eq_false h7)]
  exact hdisj

/-- Pullback invariance for `propagatedDist`. -/
theorem propagatedDist_pullback {V W : Type*} {S : Metric.AngleSpace W}
    (ι : V → W) (hι : Function.Injective ι) (A B : V) (lam : ℝ) (C D : V) :
    propagatedDist (S.pullback ι hι) A B lam C D =
      propagatedDist S (ι A) (ι B) lam (ι C) (ι D) := by
  classical
  simp only [propagatedDist, propagatedDistDisjoint, AngleSpace.pullback_collinear_iff hι,
    AngleSpace.pullback_angle, hι.eq_iff]

private lemma sin_ratio_of_isEuclideanCompatible {Y : Type*} {T : Metric.AngleSpace Y}
    {m : MetricSpace Y} (hm : T.IsEuclideanCompatibleMetric m)
    {p q r : Y} (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) (hnd : ¬ T.Collinear p q r) :
    Real.sin (T.angle p q r) / Real.sin (T.angle p r q) =
      @dist Y m.toDist p r / @dist Y m.toDist p q := by
  have hsin_q := sin_angle_pos_of_not_collinear hpq hqr.symm hpr hnd
  have hsin_r := sin_angle_pos_of_not_collinear hpr hqr hpq (fun hc ↦ hnd hc.perm_132)
  have hd_pq : 0 < @dist Y m.toDist p q := (@dist_pos Y m).mpr hpq
  obtain ⟨_, hs2⟩ := law_of_sines_trigon hm hpq hqr hpr hnd
  rw [T.isAngleFunction.comm hqr hpr] at hs2
  rw [div_eq_div_iff hsin_r.ne' hd_pq.ne']
  have hcross := (div_eq_div_iff hsin_q.ne' hsin_r.ne').mp hs2
  linarith

private lemma sin_ratio_of_isEuclideanCompatible' {Y : Type*} {T : Metric.AngleSpace Y}
    {m : MetricSpace Y} (hm : T.IsEuclideanCompatibleMetric m)
    {p q r : Y} (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) (hnd : ¬ T.Collinear p q r) :
    Real.sin (T.angle p q r) / Real.sin (T.angle q r p) =
      @dist Y m.toDist p r / @dist Y m.toDist p q := by
  rw [T.isAngleFunction.comm hqr hpr]
  exact sin_ratio_of_isEuclideanCompatible hm hpq hqr hpr hnd

private lemma disjoint_formula1_ratio {Y : Type*} {T : Metric.AngleSpace Y}
    {m : MetricSpace Y} (hm : T.IsEuclideanCompatibleMetric m)
    {A B C D : Y} (hAB : A ≠ B) (hAC : A ≠ C) (hAD : A ≠ D)
    (hBC : B ≠ C) (hCD : C ≠ D)
    (h1 : ¬ T.Collinear A B C) (h2 : ¬ T.Collinear A C D) (lam : ℝ) :
    (Real.sin (T.angle C A D) / Real.sin (T.angle A D C)) *
      ((Real.sin (T.angle A B C) / Real.sin (T.angle A C B)) * lam) =
      (@dist Y m.toDist C D / @dist Y m.toDist A B) * lam := by
  have h2' : ¬ T.Collinear C A D := fun h ↦ h2 h.perm_213
  have hd_AC : (@dist Y m.toDist A C) ≠ 0 := ((@dist_pos Y m).mpr hAC).ne'
  rw [sin_ratio_of_isEuclideanCompatible' hm hAC.symm hAD hCD h2',
    sin_ratio_of_isEuclideanCompatible hm hAB hBC hAC h1,
    @dist_comm Y m.toPseudoMetricSpace C A]
  field_simp

private lemma disjoint_formula2_ratio {Y : Type*} {T : Metric.AngleSpace Y}
    {m : MetricSpace Y} (hm : T.IsEuclideanCompatibleMetric m)
    {A B C D : Y} (hAB : A ≠ B) (hAD : A ≠ D)
    (hBC : B ≠ C) (hBD : B ≠ D) (hCD : C ≠ D)
    (h1 : ¬ T.Collinear A B D) (h2 : ¬ T.Collinear B C D) (lam : ℝ) :
    (Real.sin (T.angle C B D) / Real.sin (T.angle B C D)) *
      ((Real.sin (T.angle B A D) / Real.sin (T.angle A D B)) * lam) =
      (@dist Y m.toDist C D / @dist Y m.toDist A B) * lam := by
  have h1' : ¬ T.Collinear B A D := fun h ↦ h1 h.perm_213
  have h2' : ¬ T.Collinear D B C := fun h ↦ h2 h.perm_231
  have hd_BD : (@dist Y m.toDist B D) ≠ 0 := ((@dist_pos Y m).mpr hBD).ne'
  rw [T.isAngleFunction.comm hBC.symm hBD.symm, T.isAngleFunction.comm hBC hCD.symm,
    sin_ratio_of_isEuclideanCompatible hm hBD.symm hBC hCD.symm h2',
    sin_ratio_of_isEuclideanCompatible' hm hAB.symm hAD hBD h1',
    @dist_comm Y m.toPseudoMetricSpace D C, @dist_comm Y m.toPseudoMetricSpace D B,
    @dist_comm Y m.toPseudoMetricSpace B A]
  field_simp

private lemma disjoint_formula3_ratio {Y : Type*} {T : Metric.AngleSpace Y}
    {m : MetricSpace Y} (hm : T.IsEuclideanCompatibleMetric m)
    {A B C D : Y} (hAB : A ≠ B) (hAC : A ≠ C) (hAD : A ≠ D) (hBD : B ≠ D) (hCD : C ≠ D)
    (h1 : ¬ T.Collinear A B D) (h2 : ¬ T.Collinear A C D) (lam : ℝ) :
    (Real.sin (T.angle C A D) / Real.sin (T.angle A C D)) *
      ((Real.sin (T.angle A B D) / Real.sin (T.angle A D B)) * lam) =
      (@dist Y m.toDist C D / @dist Y m.toDist A B) * lam := by
  have h2' : ¬ T.Collinear D A C := fun h ↦ h2 h.perm_231
  have hd_AD : (@dist Y m.toDist A D) ≠ 0 := ((@dist_pos Y m).mpr hAD).ne'
  rw [T.isAngleFunction.comm hAC.symm hAD.symm, T.isAngleFunction.comm hAC hCD.symm,
    sin_ratio_of_isEuclideanCompatible hm hAD.symm hAC hCD.symm h2',
    sin_ratio_of_isEuclideanCompatible hm hAB hBD hAD h1,
    @dist_comm Y m.toPseudoMetricSpace D C, @dist_comm Y m.toPseudoMetricSpace D A]
  field_simp

private lemma disjoint_formula4_ratio {Y : Type*} {T : Metric.AngleSpace Y}
    {m : MetricSpace Y} (hm : T.IsEuclideanCompatibleMetric m)
    {A B C D : Y} (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) (hBD : B ≠ D) (hCD : C ≠ D)
    (h1 : ¬ T.Collinear A B C) (h2 : ¬ T.Collinear B C D) (lam : ℝ) :
    (Real.sin (T.angle C B D) / Real.sin (T.angle B D C)) *
      ((Real.sin (T.angle B A C) / Real.sin (T.angle A C B)) * lam) =
      (@dist Y m.toDist C D / @dist Y m.toDist A B) * lam := by
  have h1' : ¬ T.Collinear B A C := fun h ↦ h1 h.perm_213
  have h2' : ¬ T.Collinear C B D := fun h ↦ h2 h.perm_213
  have hd_BC : (@dist Y m.toDist B C) ≠ 0 := ((@dist_pos Y m).mpr hBC).ne'
  rw [sin_ratio_of_isEuclideanCompatible' hm hBC.symm hBD hCD h2',
    sin_ratio_of_isEuclideanCompatible' hm hAB.symm hAC hBC h1',
    @dist_comm Y m.toPseudoMetricSpace C B, @dist_comm Y m.toPseudoMetricSpace B A]
  field_simp

/-- Fundamental bridge between `propagatedDist` and any Euclidean-compatible metric `m` on `Y`:
whenever `A ≠ B`, `C ≠ D`, and `NotAllCollinear4 T A B C D`, `propagatedDist T A B lam C D`
equals `(d(C, D) / d(A, B)) * λ`. -/
theorem propagatedDist_eq_dist_ratio {Y : Type*} {T : Metric.AngleSpace Y}
    {m : MetricSpace Y} (hm : T.IsEuclideanCompatibleMetric m)
    {A B C D : Y} (hAB : A ≠ B) (hCD : C ≠ D) (hnot : NotAllCollinear4 T A B C D)
    (lam : ℝ) :
    propagatedDist T A B lam C D =
      (@dist Y m.toDist C D / @dist Y m.toDist A B) * lam := by
  classical
  have hd_AB : (@dist Y m.toDist A B) ≠ 0 := ((@dist_pos Y m).mpr hAB).ne'
  dsimp only [propagatedDist]
  rw [ite_eq_right_of_eq_false _ _ (eq_false hCD), ite_eq_right_of_eq_false _ _ (eq_false hAB)]
  by_cases hpair : (C = A ∧ D = B) ∨ (C = B ∧ D = A)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hpair)]
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [div_self hd_AB, one_mul]
    · rw [@dist_comm Y m.toPseudoMetricSpace C D, div_self hd_AB, one_mul]
  rw [ite_eq_right_of_eq_false _ _ (eq_false hpair)]
  by_cases hAC : A = C
  · subst hAC
    have hDA : A ≠ D := hCD
    have hBD : B ≠ D := fun h ↦ hpair (Or.inl ⟨rfl, h.symm⟩)
    have hnd : ¬ T.Collinear A B D :=
      not_collinear_of_three_mem_notAllCollinear4 hnot hAB hBD hDA
        (by intro t ht; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢; tauto)
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl),
      sin_ratio_of_isEuclideanCompatible hm hAB hBD hDA hnd]
  rw [ite_eq_right_of_eq_false _ _ (eq_false hAC)]
  by_cases hAD : A = D
  · subst hAD
    have hCA : A ≠ C := hAC
    have hBC : B ≠ C := fun h ↦ hpair (Or.inr ⟨h.symm, rfl⟩)
    have hnd : ¬ T.Collinear A B C :=
      not_collinear_of_three_mem_notAllCollinear4 hnot hAB hBC hCA
        (by intro t ht; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢; tauto)
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl),
      sin_ratio_of_isEuclideanCompatible hm hAB hBC hCA hnd,
      @dist_comm Y m.toPseudoMetricSpace C A]
  rw [ite_eq_right_of_eq_false _ _ (eq_false hAD)]
  by_cases hBC : B = C
  · subst hBC
    have hBD : B ≠ D := hCD
    have hAD' : A ≠ D := hAD
    have hnd : ¬ T.Collinear B A D :=
      not_collinear_of_three_mem_notAllCollinear4 hnot hAB.symm hAD' hBD
        (by intro t ht; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢; tauto)
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), T.isAngleFunction.comm hAD' hBD,
      sin_ratio_of_isEuclideanCompatible hm hAB.symm hAD' hBD hnd,
      @dist_comm Y m.toPseudoMetricSpace B A]
  rw [ite_eq_right_of_eq_false _ _ (eq_false hBC)]
  by_cases hBD : B = D
  · subst hBD
    have hBC' : B ≠ C := hBC
    have hAC' : A ≠ C := hAC
    have hnd : ¬ T.Collinear B A C :=
      not_collinear_of_three_mem_notAllCollinear4 hnot hAB.symm hAC' hBC'
        (by intro t ht; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢; tauto)
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), T.isAngleFunction.comm hAC' hBC',
      sin_ratio_of_isEuclideanCompatible hm hAB.symm hAC' hBC' hnd,
      @dist_comm Y m.toPseudoMetricSpace B A, @dist_comm Y m.toPseudoMetricSpace C B]
  rw [ite_eq_right_of_eq_false _ _ (eq_false hBD)]
  dsimp only [propagatedDistDisjoint]
  rcases exists_noncollinear_pair_of_four hAB hAC hAD hBC hBD hCD hnot with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, h2⟩)]
    exact disjoint_formula1_ratio hm hAB hAC hAD hBC hCD h1 h2 lam
  · by_cases c1 : ¬ T.Collinear A B C ∧ ¬ T.Collinear A C D
    · rw [ite_eq_left_of_eq_true _ _ (eq_true c1)]
      exact disjoint_formula1_ratio hm hAB hAC hAD hBC hCD c1.1 c1.2 lam
    · rw [ite_eq_right_of_eq_false _ _ (eq_false c1),
        ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, h2⟩)]
      exact disjoint_formula2_ratio hm hAB hAD hBC hBD hCD h1 h2 lam
  · by_cases c1 : ¬ T.Collinear A B C ∧ ¬ T.Collinear A C D
    · rw [ite_eq_left_of_eq_true _ _ (eq_true c1)]
      exact disjoint_formula1_ratio hm hAB hAC hAD hBC hCD c1.1 c1.2 lam
    · rw [ite_eq_right_of_eq_false _ _ (eq_false c1)]
      by_cases c2 : ¬ T.Collinear A B D ∧ ¬ T.Collinear B C D
      · rw [ite_eq_left_of_eq_true _ _ (eq_true c2)]
        exact disjoint_formula2_ratio hm hAB hAD hBC hBD hCD c2.1 c2.2 lam
      · rw [ite_eq_right_of_eq_false _ _ (eq_false c2),
          ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, h2⟩)]
        exact disjoint_formula3_ratio hm hAB hAC hAD hBD hCD h1 h2 lam
  · by_cases c1 : ¬ T.Collinear A B C ∧ ¬ T.Collinear A C D
    · rw [ite_eq_left_of_eq_true _ _ (eq_true c1)]
      exact disjoint_formula1_ratio hm hAB hAC hAD hBC hCD c1.1 c1.2 lam
    · rw [ite_eq_right_of_eq_false _ _ (eq_false c1)]
      by_cases c2 : ¬ T.Collinear A B D ∧ ¬ T.Collinear B C D
      · rw [ite_eq_left_of_eq_true _ _ (eq_true c2)]
        exact disjoint_formula2_ratio hm hAB hAD hBC hBD hCD c2.1 c2.2 lam
      · rw [ite_eq_right_of_eq_false _ _ (eq_false c2)]
        by_cases c3 : ¬ T.Collinear A B D ∧ ¬ T.Collinear A C D
        · rw [ite_eq_left_of_eq_true _ _ (eq_true c3)]
          exact disjoint_formula3_ratio hm hAB hAC hAD hBD hCD c3.1 c3.2 lam
        · rw [ite_eq_right_of_eq_false _ _ (eq_false c3),
            ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, h2⟩)]
          exact disjoint_formula4_ratio hm hAB hAC hBC hBD hCD h1 h2 lam

/-- **Ambient compatibility**: if `S` admits a Euclidean-compatible metric `m`, then
`d(C, D) = propagatedDist S A B (d(A, B)) C D` whenever `A ≠ B` and either `C = D` or
`A, B, C, D` are not all collinear. -/
theorem propagatedDist_eq_dist_of_isEuclideanCompatible {X : Type*} {S : Metric.AngleSpace X}
    {m : MetricSpace X} (hm : S.IsEuclideanCompatibleMetric m)
    {A B C D : X} (hAB : A ≠ B) (hcase : C = D ∨ NotAllCollinear4 S A B C D) :
    @dist X m.toDist C D = propagatedDist S A B (@dist X m.toDist A B) C D := by
  rcases hcase with rfl | hnot
  · simp
  · by_cases hCD : C = D
    · subst hCD; simp
    · rw [propagatedDist_eq_dist_ratio hm hAB hCD hnot]
      have hd : (@dist X m.toDist A B) ≠ 0 := ((@dist_pos X m).mpr hAB).ne'
      rw [div_mul_cancel₀ _ hd]

private lemma exists_pullback_metric_of_notAllCollinear4 {X : Type*} {S : Metric.AngleSpace X}
    (heuc : S.IsEuclidean) (hsac : SatisfiesSecondAxiomOfCollinearity S)
    (hmet : SatisfiesTetragonMetrizability S) {A B C D : X}
    (hAB : A ≠ B) (hCD : C ≠ D) (hnot : NotAllCollinear4 S A B C D) :
    ∃ (k : ℕ) (x : Fin k → X) (hinj : Function.Injective x) (m : MetricSpace (Fin k))
      (iA iB iC iD : Fin k),
      (S.pullback x hinj).IsEuclideanCompatibleMetric m ∧
      x iA = A ∧ x iB = B ∧ x iC = C ∧ x iD = D := by
  by_cases hpair : (C = A ∧ D = B) ∨ (C = B ∧ D = A)
  · exfalso
    obtain ⟨u, hu, v, hv, w, hw, huv, hvw, huw, _⟩ := hnot
    have hmem : ∀ t ∈ ({A, B, C, D} : Set X), t = A ∨ t = B := by
      intro t ht
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ht with rfl | rfl | rfl | rfl <;> tauto
    rcases hmem u hu with rfl | rfl <;> rcases hmem v hv with rfl | rfl <;>
      rcases hmem w hw with rfl | rfl <;> first | exact huv rfl | exact hvw rfl | exact huw rfl
  have trigon_case : ∀ {P : X}, P ≠ A → P ≠ B →
      ({A, B, C, D} : Set X) ⊆ {A, B, P} →
      ∃ m : MetricSpace (Fin 3), ∃ hinj : Function.Injective (![A, B, P] : Fin 3 → X),
        (S.pullback ![A, B, P] hinj).IsEuclideanCompatibleMetric m := by
    intro P hPA hPB _
    have hinj : Function.Injective (![A, B, P] : Fin 3 → X) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
        | rfl | exact absurd hij hAB | exact absurd hij hAB.symm
        | exact absurd hij hPA.symm | exact absurd hij hPA
        | exact absurd hij hPB.symm | exact absurd hij hPB
    exact ⟨Classical.choose (exists_euclideanCompatible_metric_trigon (Fintype.card_fin 3)
      (S.pullback ![A, B, P] hinj) (AngleSpace.isEuclidean_pullback heuc _ hinj)), hinj,
      Classical.choose_spec (exists_euclideanCompatible_metric_trigon (Fintype.card_fin 3)
        (S.pullback ![A, B, P] hinj) (AngleSpace.isEuclidean_pullback heuc _ hinj))⟩
  by_cases hAC : A = C
  · have hDA : D ≠ A := hAC ▸ hCD.symm
    have hDB : D ≠ B := fun h ↦ hpair (Or.inl ⟨hAC.symm, h⟩)
    obtain ⟨m, hinj, hm⟩ := trigon_case hDA hDB
      (by intro t ht; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢;
          rw [← hAC] at ht; tauto)
    exact ⟨3, ![A, B, D], hinj, m, 0, 1, 0, 2, hm, rfl, rfl, hAC, rfl⟩
  by_cases hAD : A = D
  · have hCA : C ≠ A := Ne.symm hAC
    have hCB : C ≠ B := fun h ↦ hpair (Or.inr ⟨h, hAD.symm⟩)
    obtain ⟨m, hinj, hm⟩ := trigon_case hCA hCB
      (by intro t ht; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢;
          rw [← hAD] at ht; tauto)
    exact ⟨3, ![A, B, C], hinj, m, 0, 1, 2, 0, hm, rfl, rfl, rfl, hAD⟩
  by_cases hBC : B = C
  · have hDA : D ≠ A := Ne.symm hAD
    have hDB : D ≠ B := hBC ▸ hCD.symm
    obtain ⟨m, hinj, hm⟩ := trigon_case hDA hDB
      (by intro t ht; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢;
          rw [← hBC] at ht; tauto)
    exact ⟨3, ![A, B, D], hinj, m, 0, 1, 1, 2, hm, rfl, rfl, hBC, rfl⟩
  by_cases hBD : B = D
  · have hCA : C ≠ A := Ne.symm hAC
    have hCB : C ≠ B := Ne.symm hBC
    obtain ⟨m, hinj, hm⟩ := trigon_case hCA hCB
      (by intro t ht; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢;
          rw [← hBD] at ht; tauto)
    exact ⟨3, ![A, B, C], hinj, m, 0, 1, 2, 1, hm, rfl, rfl, rfl, hBD⟩
  let x : Fin 4 → X := ![A, B, C, D]
  have hinj : Function.Injective x := by
    intro i j hij
    match i, j with
    | 0, 0 => rfl | 0, 1 => exact absurd hij hAB
    | 0, 2 => exact absurd hij hAC | 0, 3 => exact absurd hij hAD
    | 1, 0 => exact absurd hij.symm hAB | 1, 1 => rfl
    | 1, 2 => exact absurd hij hBC | 1, 3 => exact absurd hij hBD
    | 2, 0 => exact absurd hij.symm hAC | 2, 1 => exact absurd hij.symm hBC
    | 2, 2 => rfl | 2, 3 => exact absurd hij hCD
    | 3, 0 => exact absurd hij.symm hAD | 3, 1 => exact absurd hij.symm hBD
    | 3, 2 => exact absurd hij.symm hCD | 3, 3 => rfl
  have hnot4 : ∃ i j k : Fin 4, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ ¬ S.Collinear (x i) (x j) (x k) := by
    obtain ⟨u, hu, v, hv, w, hw, huv, hvw, huw, hnd⟩ := hnot
    have exIdx : ∀ t ∈ ({A, B, C, D} : Set X), ∃ i : Fin 4, x i = t := by
      intro t ht; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    obtain ⟨iu, rfl⟩ := exIdx u hu
    obtain ⟨iv, rfl⟩ := exIdx v hv
    obtain ⟨iw, rfl⟩ := exIdx w hw
    exact ⟨iu, iv, iw, fun h ↦ huv (congrArg x h), fun h ↦ hvw (congrArg x h),
      fun h ↦ huw (congrArg x h), hnd⟩
  obtain ⟨⟨m, hm⟩, _⟩ := exists_unique_metric_fin4_of_not_all_collinear heuc hsac hmet hinj hnot4
  exact ⟨4, x, hinj, m, 0, 1, 2, 3, hm, rfl, rfl, rfl, rfl⟩

/-- **Strict positivity** of `propagatedDist S A B lam C D` when `0 < lam`, `A ≠ B`, `C ≠ D`, and
`NotAllCollinear4 S A B C D`. -/
theorem propagatedDist_pos {X : Type*} {S : Metric.AngleSpace X}
    (heuc : S.IsEuclidean) (hsac : SatisfiesSecondAxiomOfCollinearity S)
    (hmet : SatisfiesTetragonMetrizability S)
    {A B C D : X} (hAB : A ≠ B) (hCD : C ≠ D) (hnot : NotAllCollinear4 S A B C D)
    {lam : ℝ} (hlam : 0 < lam) :
    0 < propagatedDist S A B lam C D := by
  obtain ⟨k, x, hinj, m, iA, iB, iC, iD, hm, rfl, rfl, rfl, rfl⟩ :=
    exists_pullback_metric_of_notAllCollinear4 heuc hsac hmet hAB hCD hnot
  rw [← propagatedDist_pullback x hinj,
    propagatedDist_eq_dist_ratio hm (fun h ↦ hAB (congrArg x h)) (fun h ↦ hCD (congrArg x h))
      ((notAllCollinear4_pullback_iff hinj).mpr hnot)]
  have h1 : 0 < @dist (Fin k) m.toDist iC iD :=
    (@dist_pos (Fin k) m).mpr (fun h ↦ hCD (congrArg x h))
  have h2 : 0 < @dist (Fin k) m.toDist iA iB :=
    (@dist_pos (Fin k) m).mpr (fun h ↦ hAB (congrArg x h))
  positivity

/-- **Symmetry in target points**:
`d_{A,B,λ}(C, D) = d_{A,B,λ}(D, C)` whenever `A ≠ B`, `C ≠ D`, and `A, B, C, D` are not all
collinear. -/
theorem propagatedDist_symm {X : Type*} {S : Metric.AngleSpace X}
    (heuc : S.IsEuclidean) (hsac : SatisfiesSecondAxiomOfCollinearity S)
    (hmet : SatisfiesTetragonMetrizability S)
    {A B C D : X} (hAB : A ≠ B) (hCD : C ≠ D) (hnot : NotAllCollinear4 S A B C D) (lam : ℝ) :
    propagatedDist S A B lam C D = propagatedDist S A B lam D C := by
  obtain ⟨k, x, hinj, m, iA, iB, iC, iD, hm, rfl, rfl, rfl, rfl⟩ :=
    exists_pullback_metric_of_notAllCollinear4 heuc hsac hmet hAB hCD hnot
  have hnot_swap : NotAllCollinear4 S (x iA) (x iB) (x iD) (x iC) :=
    notAllCollinear4_swap_target.mp hnot
  rw [← propagatedDist_pullback x hinj, ← propagatedDist_pullback x hinj,
    propagatedDist_eq_dist_ratio hm (fun h ↦ hAB (congrArg x h)) (fun h ↦ hCD (congrArg x h))
      ((notAllCollinear4_pullback_iff hinj).mpr hnot),
    propagatedDist_eq_dist_ratio hm (fun h ↦ hAB (congrArg x h)) (fun h ↦ hCD.symm (congrArg x h))
      ((notAllCollinear4_pullback_iff hinj).mpr hnot_swap),
    @dist_comm (Fin k) m.toPseudoMetricSpace iC iD]

/-- **Symmetry in base points**:
`d_{A,B,λ}(C, D) = d_{B,A,λ}(C, D)` whenever `A ≠ B`, `C ≠ D`, and `A, B, C, D` are not all
collinear. -/
theorem propagatedDist_symm_base {X : Type*} {S : Metric.AngleSpace X}
    (heuc : S.IsEuclidean) (hsac : SatisfiesSecondAxiomOfCollinearity S)
    (hmet : SatisfiesTetragonMetrizability S)
    {A B C D : X} (hAB : A ≠ B) (hCD : C ≠ D) (hnot : NotAllCollinear4 S A B C D) (lam : ℝ) :
    propagatedDist S A B lam C D = propagatedDist S B A lam C D := by
  obtain ⟨k, x, hinj, m, iA, iB, iC, iD, hm, rfl, rfl, rfl, rfl⟩ :=
    exists_pullback_metric_of_notAllCollinear4 heuc hsac hmet hAB hCD hnot
  have hnot_swap : NotAllCollinear4 S (x iB) (x iA) (x iC) (x iD) :=
    notAllCollinear4_swap_base.mp hnot
  rw [← propagatedDist_pullback x hinj, ← propagatedDist_pullback x hinj,
    propagatedDist_eq_dist_ratio hm (fun h ↦ hAB (congrArg x h)) (fun h ↦ hCD (congrArg x h))
      ((notAllCollinear4_pullback_iff hinj).mpr hnot),
    propagatedDist_eq_dist_ratio hm (fun h ↦ hAB.symm (congrArg x h)) (fun h ↦ hCD (congrArg x h))
      ((notAllCollinear4_pullback_iff hinj).mpr hnot_swap),
    @dist_comm (Fin k) m.toPseudoMetricSpace iA iB]

/-- **Reciprocity** between base and target pairs:
if `lam' = d_{A,B,λ}(C, D)`, then `d_{C,D,λ'}(A, B) = λ`. -/
theorem propagatedDist_reciprocal {X : Type*} {S : Metric.AngleSpace X}
    (heuc : S.IsEuclidean) (hsac : SatisfiesSecondAxiomOfCollinearity S)
    (hmet : SatisfiesTetragonMetrizability S)
    {A B C D : X} (hAB : A ≠ B) (hCD : C ≠ D) (hnot : NotAllCollinear4 S A B C D) (lam : ℝ) :
    propagatedDist S C D (propagatedDist S A B lam C D) A B = lam := by
  obtain ⟨k, x, hinj, m, iA, iB, iC, iD, hm, rfl, rfl, rfl, rfl⟩ :=
    exists_pullback_metric_of_notAllCollinear4 heuc hsac hmet hAB hCD hnot
  have hnot_swap : NotAllCollinear4 S (x iC) (x iD) (x iA) (x iB) :=
    notAllCollinear4_swap_pairs.mp hnot
  rw [← propagatedDist_pullback x hinj, ← propagatedDist_pullback x hinj,
    propagatedDist_eq_dist_ratio hm (fun h ↦ hAB (congrArg x h)) (fun h ↦ hCD (congrArg x h))
      ((notAllCollinear4_pullback_iff hinj).mpr hnot),
    propagatedDist_eq_dist_ratio hm (fun h ↦ hCD (congrArg x h)) (fun h ↦ hAB (congrArg x h))
      ((notAllCollinear4_pullback_iff hinj).mpr hnot_swap)]
  have h1 : @dist (Fin k) m.toDist iA iB ≠ 0 :=
    ((@dist_pos (Fin k) m).mpr (fun h ↦ hAB (congrArg x h))).ne'
  have h2 : @dist (Fin k) m.toDist iC iD ≠ 0 :=
    ((@dist_pos (Fin k) m).mpr (fun h ↦ hCD (congrArg x h))).ne'
  field_simp

/-- **Well-definedness across all four disjoint formulas (`manuscript.tex:442-456`)**: when
`A, B, C, D` are pairwise distinct and not all collinear inside a Euclidean angle space `S`
satisfying `SatisfiesSecondAxiomOfCollinearity` and `SatisfiesTetragonMetrizability`, each of
the four sine-ratio formulas whose denominator triangles are non-collinear evaluates to
`propagatedDist S A B lam C D`. -/
theorem propagatedDist_disjoint_formulas_eq {X : Type*} {S : Metric.AngleSpace X}
    (heuc : S.IsEuclidean) (hsac : SatisfiesSecondAxiomOfCollinearity S)
    (hmet : SatisfiesTetragonMetrizability S)
    {A B C D : X} (hAB : A ≠ B) (hAC : A ≠ C) (hAD : A ≠ D)
    (hBC : B ≠ C) (hBD : B ≠ D) (hCD : C ≠ D) (hnot : NotAllCollinear4 S A B C D) (lam : ℝ) :
    (¬ S.Collinear A B C → ¬ S.Collinear A C D →
      (Real.sin (S.angle C A D) / Real.sin (S.angle A D C)) *
        ((Real.sin (S.angle A B C) / Real.sin (S.angle A C B)) * lam) =
      propagatedDist S A B lam C D) ∧
    (¬ S.Collinear A B D → ¬ S.Collinear B C D →
      (Real.sin (S.angle C B D) / Real.sin (S.angle B C D)) *
        ((Real.sin (S.angle B A D) / Real.sin (S.angle A D B)) * lam) =
      propagatedDist S A B lam C D) ∧
    (¬ S.Collinear A B D → ¬ S.Collinear A C D →
      (Real.sin (S.angle C A D) / Real.sin (S.angle A C D)) *
        ((Real.sin (S.angle A B D) / Real.sin (S.angle A D B)) * lam) =
      propagatedDist S A B lam C D) ∧
    (¬ S.Collinear A B C → ¬ S.Collinear B C D →
      (Real.sin (S.angle C B D) / Real.sin (S.angle B D C)) *
        ((Real.sin (S.angle B A C) / Real.sin (S.angle A C B)) * lam) =
      propagatedDist S A B lam C D) := by
  obtain ⟨k, x, hinj, m, iA, iB, iC, iD, hm, rfl, rfl, rfl, rfl⟩ :=
    exists_pullback_metric_of_notAllCollinear4 heuc hsac hmet hAB hCD hnot
  have hratio := propagatedDist_eq_dist_ratio hm (fun h ↦ hAB (congrArg x h))
    (fun h ↦ hCD (congrArg x h)) ((notAllCollinear4_pullback_iff hinj).mpr hnot) lam
  rw [propagatedDist_pullback] at hratio
  have hiAB : iA ≠ iB := fun h ↦ hAB (congrArg x h)
  have hiAC : iA ≠ iC := fun h ↦ hAC (congrArg x h)
  have hiAD : iA ≠ iD := fun h ↦ hAD (congrArg x h)
  have hiBC : iB ≠ iC := fun h ↦ hBC (congrArg x h)
  have hiBD : iB ≠ iD := fun h ↦ hBD (congrArg x h)
  have hiCD : iC ≠ iD := fun h ↦ hCD (congrArg x h)
  have pull_ang : ∀ p q r : Fin k, (S.pullback x hinj).angle p q r = S.angle (x p) (x q) (x r) :=
    fun p q r ↦ AngleSpace.pullback_angle S x hinj p q r
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h1 h2
    have h1' : ¬ (S.pullback x hinj).Collinear iA iB iC :=
      fun hc ↦ h1 ((AngleSpace.pullback_collinear_iff hinj).mp hc)
    have h2' : ¬ (S.pullback x hinj).Collinear iA iC iD :=
      fun hc ↦ h2 ((AngleSpace.pullback_collinear_iff hinj).mp hc)
    rw [hratio, ← pull_ang iC iA iD, ← pull_ang iA iD iC, ← pull_ang iA iB iC,
      ← pull_ang iA iC iB]
    exact disjoint_formula1_ratio hm hiAB hiAC hiAD hiBC hiCD h1' h2' lam
  · intro h1 h2
    have h1' : ¬ (S.pullback x hinj).Collinear iA iB iD :=
      fun hc ↦ h1 ((AngleSpace.pullback_collinear_iff hinj).mp hc)
    have h2' : ¬ (S.pullback x hinj).Collinear iB iC iD :=
      fun hc ↦ h2 ((AngleSpace.pullback_collinear_iff hinj).mp hc)
    rw [hratio, ← pull_ang iC iB iD, ← pull_ang iB iC iD, ← pull_ang iB iA iD,
      ← pull_ang iA iD iB]
    exact disjoint_formula2_ratio hm hiAB hiAD hiBC hiBD hiCD h1' h2' lam
  · intro h1 h2
    have h1' : ¬ (S.pullback x hinj).Collinear iA iB iD :=
      fun hc ↦ h1 ((AngleSpace.pullback_collinear_iff hinj).mp hc)
    have h2' : ¬ (S.pullback x hinj).Collinear iA iC iD :=
      fun hc ↦ h2 ((AngleSpace.pullback_collinear_iff hinj).mp hc)
    rw [hratio, ← pull_ang iC iA iD, ← pull_ang iA iC iD, ← pull_ang iA iB iD,
      ← pull_ang iA iD iB]
    exact disjoint_formula3_ratio hm hiAB hiAC hiAD hiBD hiCD h1' h2' lam
  · intro h1 h2
    have h1' : ¬ (S.pullback x hinj).Collinear iA iB iC :=
      fun hc ↦ h1 ((AngleSpace.pullback_collinear_iff hinj).mp hc)
    have h2' : ¬ (S.pullback x hinj).Collinear iB iC iD :=
      fun hc ↦ h2 ((AngleSpace.pullback_collinear_iff hinj).mp hc)
    rw [hratio, ← pull_ang iC iB iD, ← pull_ang iB iD iC, ← pull_ang iB iA iC,
      ← pull_ang iA iC iB]
    exact disjoint_formula4_ratio hm hiAB hiAC hiBC hiBD hiCD h1' h2' lam

/-- Unconditional non-degenerate joint-hypothesis witness for `NotAllCollinear4` and
`propagatedDist` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem notAllCollinear4_witness_euclideanTwo :
    let S := Metric.AngleSpace.ofInnerProductSpace (EuclideanSpace ℝ (Fin 2))
    ∃ A B C D : EuclideanSpace ℝ (Fin 2),
      A ≠ B ∧ C ≠ D ∧ ¬ S.Collinear A B C ∧ NotAllCollinear4 S A B C D ∧
      0 < propagatedDist S A B 1 C D := by
  intro S
  let A := e2Pt 0 0; let B := e2Pt 3 0; let C := e2Pt 0 4; let D := e2Pt 6 0
  have hAB_d : dist A B = 3 := e2Pt_dist_origin_right 3 (by norm_num)
  have hAC_d : dist A C = 4 := by
    rw [e2Pt_dist]; norm_num; rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hBC_d : dist B C = 5 := by
    rw [e2Pt_dist]; norm_num; rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hCD_sq : dist C D ^ 2 = 52 := by rw [e2Pt_dist_sq]; norm_num
  have hAB : A ≠ B := dist_pos.mp (by rw [hAB_d]; norm_num)
  have hBC : B ≠ C := dist_pos.mp (by rw [hBC_d]; norm_num)
  have hAC : A ≠ C := dist_pos.mp (by rw [hAC_d]; norm_num)
  have hCD : C ≠ D := fun h ↦ by rw [h, dist_self] at hCD_sq; norm_num at hCD_sq
  have hncol : ¬ S.Collinear A B C := by
    simp only [S, AngleSpace.collinear_iff, AngleSpace.ofInnerProductSpace_between]
    rintro (⟨_, _, _, hd⟩ | ⟨_, _, _, hd⟩ | ⟨_, _, _, hd⟩) <;>
      linarith [hd, dist_comm A B, dist_comm B C]
  have hnot : NotAllCollinear4 S A B C D := notAllCollinear4_of_triple hAB hBC hAC hncol
  have hratio := propagatedDist_eq_dist_ratio
    (isEuclideanCompatibleMetric_ofInnerProductSpace (EuclideanSpace ℝ (Fin 2))) hAB hCD hnot 1
  refine ⟨A, B, C, D, hAB, hCD, hncol, hnot, ?_⟩
  rw [hratio, mul_one]; exact div_pos (dist_pos.mpr hCD) (dist_pos.mpr hAB)

end PropagatedDistDef

end Papers.arxiv_2011_12152

end
