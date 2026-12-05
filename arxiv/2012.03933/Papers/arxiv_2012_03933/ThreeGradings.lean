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

public import Mathlib.LinearAlgebra.RootSystem.Base
public import Mathlib.LinearAlgebra.RootSystem.Defs
public import Mathlib.LinearAlgebra.RootSystem.Irreducible
public import PaperLib.LinearAlgebra.RootSystem.Subsystem
public import TauCeti.LinearAlgebra.RootSystem.AffineCartanMatrix
public import TauCeti.LinearAlgebra.RootSystem.CoefficientReflection

import Mathlib.LinearAlgebra.RootSystem.BaseExists
import Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate
import TauCeti.LinearAlgebra.RootSystem.DynkinType
import TauCeti.LinearAlgebra.RootSystem.HighestRoot.Basic
import TauCeti.LinearAlgebra.RootSystem.Positive
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Rational

/-!
# 3-Gradings of Root Systems and Minuscule Coweights

Formalizes the definition and coweight characterization of `3`-gradings from Section 3 of
Benjamin Nasmith's *An Exceptional Combinatorial Sequence and Standard Model Particles*
(`arXiv:2012.03933`):

* `threeGradingPart`, `IsThreeGrading`, `isThreeGrading_iff`, basic cardinality and Levi-closure
  properties (`zero_isSymmetricSet`, `zero_isAddClosed`, `two_mul_ncard_pos_add_ncard_zero`),
  and the `A₁` counterexample (`threeGrading_a1_asymmetric_without_symmetry`) showing that
  omitting the `Φ_{-1} = -Φ₁` symmetry axiom admits asymmetric partitions;
* `IsCoweight`, `IsMinusculeCoweight`, `threeGradingOfCoweight`,
  `isThreeGrading_threeGradingOfCoweight`, `threeGradingOfCoweight_injective`,
  `fundamentalCoweight`, `isMinusculeCoweight_fundamentalCoweight_iff`,
  `exists_minusculeCoweight_of_isThreeGrading`, and
  `threeGradingOfCoweight_fundamentalCoweight_zero_eq_leviSet`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2012_03933

open Set
open scoped TauCeti

section ThreeGradingDefs

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- The `c`-th graded piece of `(Φneg, Φzero, Φpos)`, equal to `∅` when `c ∉ {-1, 0, 1}`. -/
def threeGradingPart (Φneg Φzero Φpos : Set ι) (c : ℤ) : Set ι :=
  if c = -1 then Φneg else if c = 0 then Φzero else if c = 1 then Φpos else ∅

theorem threeGradingPart_def (Φneg Φzero Φpos : Set ι) :
    threeGradingPart Φneg Φzero Φpos = fun c : ℤ ↦
      if c = -1 then Φneg else if c = 0 then Φzero else if c = 1 then Φpos else ∅ := (rfl)

@[simp] theorem threeGradingPart_neg_one (Φneg Φzero Φpos : Set ι) :
    threeGradingPart Φneg Φzero Φpos (-1) = Φneg := by simp [threeGradingPart]

@[simp] theorem threeGradingPart_zero (Φneg Φzero Φpos : Set ι) :
    threeGradingPart Φneg Φzero Φpos 0 = Φzero := by simp [threeGradingPart]

@[simp] theorem threeGradingPart_one (Φneg Φzero Φpos : Set ι) :
    threeGradingPart Φneg Φzero Φpos 1 = Φpos := by simp [threeGradingPart]

@[simp] theorem threeGradingPart_eq_empty (Φneg Φzero Φpos : Set ι) {c : ℤ}
    (hc1 : c ≠ -1) (hc0 : c ≠ 0) (hc2 : c ≠ 1) :
    threeGradingPart Φneg Φzero Φpos c = ∅ := by simp [threeGradingPart, hc1, hc0, hc2]

/-- A 3-grading on a `RootPairing` is a partition `Φ = Φ_{-1} ⊔ Φ₀ ⊔ Φ₁` satisfying
`Φ_{-1} = -Φ₁`, grading sum-closure `Φ ∩ (Φ_a + Φ_b) ⊆ Φ_{a+b}`, and `Φ ∩ (Φ₁ - Φ₁) = Φ₀`. -/
structure IsThreeGrading (P : RootPairing ι R M N) (Φneg Φzero Φpos : Set ι) : Prop where
  union_eq : Φneg ∪ Φzero ∪ Φpos = Set.univ
  disjoint_neg_zero : Disjoint Φneg Φzero
  disjoint_neg_pos : Disjoint Φneg Φpos
  disjoint_zero_pos : Disjoint Φzero Φpos
  symm : ∀ i : ι, i ∈ Φneg ↔ P.reflectionPerm i i ∈ Φpos
  sum_closed : ∀ a ∈ ({-1, 0, 1} : Set ℤ), ∀ b ∈ ({-1, 0, 1} : Set ℤ),
    ∀ i ∈ threeGradingPart Φneg Φzero Φpos a,
    ∀ j ∈ threeGradingPart Φneg Φzero Φpos b,
    ∀ k : ι, P.root k = P.root i + P.root j →
      k ∈ threeGradingPart Φneg Φzero Φpos (a + b)
  zero_iff : ∀ k : ι, k ∈ Φzero ↔ ∃ i ∈ Φpos, ∃ j ∈ Φpos, P.root k = P.root i - P.root j

theorem isThreeGrading_iff (P : RootPairing ι R M N) (Φneg Φzero Φpos : Set ι) :
    IsThreeGrading P Φneg Φzero Φpos ↔
      (Φneg ∪ Φzero ∪ Φpos = Set.univ ∧
        Disjoint Φneg Φzero ∧ Disjoint Φneg Φpos ∧ Disjoint Φzero Φpos ∧
        (∀ i : ι, i ∈ Φneg ↔ P.reflectionPerm i i ∈ Φpos) ∧
        (∀ a ∈ ({-1, 0, 1} : Set ℤ), ∀ b ∈ ({-1, 0, 1} : Set ℤ),
          ∀ i ∈ threeGradingPart Φneg Φzero Φpos a,
          ∀ j ∈ threeGradingPart Φneg Φzero Φpos b,
          ∀ k : ι, P.root k = P.root i + P.root j →
            k ∈ threeGradingPart Φneg Φzero Φpos (a + b)) ∧
        (∀ k : ι, k ∈ Φzero ↔ ∃ i ∈ Φpos, ∃ j ∈ Φpos, P.root k = P.root i - P.root j)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩, fun ⟨a, b, c, d, e, f, g⟩ ↦ ⟨a, b, c, d, e, f, g⟩⟩

lemma IsThreeGrading.pos_iff_neg {P : RootPairing ι R M N} {Φneg Φzero Φpos : Set ι}
    (h : IsThreeGrading P Φneg Φzero Φpos) (i : ι) :
    i ∈ Φpos ↔ P.reflectionPerm i i ∈ Φneg := by
  rw [h.symm, show P.reflectionPerm (P.reflectionPerm i i) (P.reflectionPerm i i) = i from
    P.root.injective (by simp)]

lemma IsThreeGrading.zero_isSymmetricSet {P : RootPairing ι R M N} {Φneg Φzero Φpos : Set ι}
    (h : IsThreeGrading P Φneg Φzero Φpos) : P.IsSymmetricSet Φzero :=
  P.isSymmetricSet_iff.mpr fun _ hk ↦ by
    obtain ⟨i, hi, j, hj, hijk⟩ := (h.zero_iff _).mp hk
    exact (h.zero_iff _).mpr ⟨j, hj, i, hi, by
      rw [P.root_reflectionPerm, P.reflection_apply_self, hijk, neg_sub]⟩

lemma IsThreeGrading.zero_isAddClosed {P : RootPairing ι R M N} {Φneg Φzero Φpos : Set ι}
    (h : IsThreeGrading P Φneg Φzero Φpos) : P.IsAddClosed Φzero :=
  P.isAddClosed_iff.mpr fun i hi j hj k hk ↦ by
    simpa using h.sum_closed 0 (by simp) 0 (by simp) i (by simpa using hi)
      j (by simpa using hj) k hk

lemma IsThreeGrading.ncard_neg_eq_pos {P : RootPairing ι R M N}
    {Φneg Φzero Φpos : Set ι} (h : IsThreeGrading P Φneg Φzero Φpos) :
    Φneg.ncard = Φpos.ncard :=
  Set.ncard_congr (fun i _ ↦ P.reflectionPerm i i) (fun i hi ↦ (h.symm i).mp hi)
    (fun _ _ _ _ hij ↦ P.root.injective (by simpa using congrArg P.root hij))
    (fun j hj ↦ ⟨P.reflectionPerm j j, (h.pos_iff_neg j).mp hj, P.root.injective (by simp)⟩)

lemma IsThreeGrading.two_mul_ncard_pos_add_ncard_zero [Finite ι] {P : RootPairing ι R M N}
    {Φneg Φzero Φpos : Set ι} (h : IsThreeGrading P Φneg Φzero Φpos) :
    2 * Φpos.ncard + Φzero.ncard = Nat.card ι := by
  have h1 := Set.ncard_union_eq h.disjoint_neg_zero (Set.toFinite _) (Set.toFinite _)
  have h2 := Set.ncard_union_eq (Disjoint.union_left h.disjoint_neg_pos h.disjoint_zero_pos)
    (Set.toFinite _) (Set.toFinite _)
  rw [h.union_eq, Set.ncard_univ] at h2; linarith [h.ncard_neg_eq_pos]

/-- Without `Φ_{-1} = -Φ₁`, on `A₁` the partition `(∅, ∅, univ)` satisfies the partition,
grading sum-closure, and `Φ ∩ (Φ₁ - Φ₁) = Φ₀` axioms literally yet fails symmetry. -/
theorem threeGrading_a1_asymmetric_without_symmetry :
    let P := (TauCeti.DynkinType.A 1).rationalRootSystem (by decide)
    let Φneg : Set (Fin (TauCeti.DynkinType.A 1).numRoots) := ∅
    let Φzero : Set (Fin (TauCeti.DynkinType.A 1).numRoots) := ∅
    let Φpos : Set (Fin (TauCeti.DynkinType.A 1).numRoots) := Set.univ
    (Φneg ∪ Φzero ∪ Φpos = Set.univ ∧
      Disjoint Φneg Φzero ∧ Disjoint Φneg Φpos ∧ Disjoint Φzero Φpos) ∧
    (∀ a ∈ ({-1, 0, 1} : Set ℤ), ∀ b ∈ ({-1, 0, 1} : Set ℤ),
      ∀ i ∈ threeGradingPart Φneg Φzero Φpos a,
      ∀ j ∈ threeGradingPart Φneg Φzero Φpos b,
      ∀ k, P.root k = P.root i + P.root j →
        k ∈ threeGradingPart Φneg Φzero Φpos (a + b)) ∧
    (∀ k, k ∈ Φzero ↔ ∃ i ∈ Φpos, ∃ j ∈ Φpos, P.root k = P.root i - P.root j) ∧
    ¬ (∀ i, i ∈ Φneg ↔ P.reflectionPerm i i ∈ Φpos) := by
  let P := (TauCeti.DynkinType.A 1).rationalRootSystem (by decide)
  have hnum : (TauCeti.DynkinType.A 1).numRoots = 2 := TauCeti.DynkinType.numRoots_A 1
  let i0 : Fin (TauCeti.DynkinType.A 1).numRoots := ⟨0, by rw [hnum]; decide⟩
  let i1 : Fin (TauCeti.DynkinType.A 1).numRoots := ⟨1, by rw [hnum]; decide⟩
  have h1 : P.root i1 = -P.root i0 := by
    let x := P.reflectionPerm i0 i0
    have hrx : P.root x = -P.root i0 := by rw [P.root_reflectionPerm, P.reflection_apply_self]
    have hx : x ≠ i0 := fun h0 ↦ P.ne_zero i0 ((smul_eq_zero_iff_right two_ne_zero).mp (by
      rw [h0, ← add_eq_zero_iff_eq_neg, ← two_smul ℚ] at hrx; exact hrx))
    have hxne : (x : ℕ) ≠ 0 := by simpa [i0] using Fin.val_ne_of_ne hx
    have : (x : ℕ) < 2 := hnum ▸ x.isLt
    rw [← show x = i1 from Fin.ext (by change (x : ℕ) = 1; omega)]; exact hrx
  have h01 : ∀ x : Fin (TauCeti.DynkinType.A 1).numRoots,
      ∃ c ∈ ({(1 : ℚ), -1} : Set ℚ), P.root x = c • P.root i0 := fun x ↦ by
    have : (x : ℕ) < 2 := hnum ▸ x.isLt
    rcases show x = i0 ∨ x = i1 from by simp only [Fin.ext_iff, i0, i1]; omega with rfl | rfl
    · exact ⟨1, by simp, (one_smul ℚ _).symm⟩
    · exact ⟨-1, by simp, by rw [h1, neg_one_smul]⟩
  have hno : ∀ i j k, P.root k ≠ P.root i + P.root j := fun i j k h ↦ by
    obtain ⟨ci, hci, rwi⟩ := h01 i; obtain ⟨cj, hcj, rwj⟩ := h01 j; obtain ⟨ck, hck, rwk⟩ := h01 k
    have hc : ci + cj - ck = 0 := by
      by_contra hne; exact P.ne_zero i0 ((smul_eq_zero_iff_right hne).mp (by
        rw [sub_smul, add_smul, ← rwi, ← rwj, ← rwk, h, sub_self]))
    rcases hci with rfl | rfl <;> rcases hcj with rfl | rfl <;> rcases hck with rfl | rfl <;>
      norm_num at hc
  refine ⟨⟨by simp only [empty_union, union_univ], disjoint_empty _, empty_disjoint _,
    empty_disjoint _⟩, ?_, ?_, fun hs ↦ (hs i0).mpr (mem_univ _)⟩
  · intro a ha b hb i hi j hj k hk
    rcases ha with rfl | rfl | rfl <;>
      simp only [threeGradingPart_neg_one, threeGradingPart_zero, threeGradingPart_one,
        mem_empty_iff_false] at hi
    rcases hb with rfl | rfl | rfl <;>
      simp only [threeGradingPart_neg_one, threeGradingPart_zero, threeGradingPart_one,
        mem_empty_iff_false] at hj
    exact (hno i j k hk).elim
  · intro k; simp only [mem_empty_iff_false, mem_univ, true_and, false_iff, not_exists]
    exact fun i j h ↦ hno k j i (by rw [h, sub_add_cancel])

end ThreeGradingDefs

section Coweights

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- A vector `q : N` is a coweight of `P` when `⟨α, q⟩ ∈ ℤ ⊆ R` for every root `α`. -/
def IsCoweight (P : RootPairing ι R M N) (q : N) : Prop :=
  ∀ i : ι, ∃ z : ℤ, P.toLinearMap (P.root i) q = (z : R)

theorem isCoweight_def (P : RootPairing ι R M N) :
    IsCoweight P = fun q : N ↦ ∀ i : ι, ∃ z : ℤ, P.toLinearMap (P.root i) q = (z : R) := (rfl)

@[simp] theorem isCoweight_iff (P : RootPairing ι R M N) (q : N) :
    IsCoweight P q ↔ ∀ i : ι, ∃ z : ℤ, P.toLinearMap (P.root i) q = (z : R) := Iff.rfl

/-- A vector `q : N` is a minuscule coweight of `P` when `⟨α, q⟩ ∈ {-1, 0, 1}` for every root
`α`. -/
def IsMinusculeCoweight (P : RootPairing ι R M N) (q : N) : Prop :=
  ∀ i : ι, P.toLinearMap (P.root i) q ∈ ({-1, 0, 1} : Set R)

theorem isMinusculeCoweight_def (P : RootPairing ι R M N) :
    IsMinusculeCoweight P =
      fun q : N ↦ ∀ i : ι, P.toLinearMap (P.root i) q ∈ ({-1, 0, 1} : Set R) := (rfl)

@[simp] theorem isMinusculeCoweight_iff (P : RootPairing ι R M N) (q : N) :
    IsMinusculeCoweight P q ↔ ∀ i : ι, P.toLinearMap (P.root i) q ∈ ({-1, 0, 1} : Set R) :=
  Iff.rfl

lemma IsMinusculeCoweight.isCoweight {P : RootPairing ι R M N} {q : N}
    (hq : IsMinusculeCoweight P q) : IsCoweight P q := fun i ↦ by
  rcases hq i with h | h | h
  · exact ⟨-1, by simpa using h⟩
  · exact ⟨0, by simpa using h⟩
  · exact ⟨1, by simpa using h⟩

/-- The triple `(Φ_{-1}(q), Φ₀(q), Φ₁(q))` of root index sets cut out by pairing with `q`. -/
def threeGradingOfCoweight (P : RootPairing ι R M N) (q : N) : Set ι × Set ι × Set ι :=
  ({i | P.toLinearMap (P.root i) q = -1},
   {i | P.toLinearMap (P.root i) q = 0},
   {i | P.toLinearMap (P.root i) q = 1})

theorem threeGradingOfCoweight_def (P : RootPairing ι R M N) :
    threeGradingOfCoweight P = fun q : N ↦
      ({i | P.toLinearMap (P.root i) q = -1},
       {i | P.toLinearMap (P.root i) q = 0},
       {i | P.toLinearMap (P.root i) q = 1}) := (rfl)

@[simp] theorem threeGradingOfCoweight_fst (P : RootPairing ι R M N) (q : N) :
    (threeGradingOfCoweight P q).1 = {i | P.toLinearMap (P.root i) q = -1} := (rfl)

@[simp] theorem threeGradingOfCoweight_snd_fst (P : RootPairing ι R M N) (q : N) :
    (threeGradingOfCoweight P q).2.1 = {i | P.toLinearMap (P.root i) q = 0} := (rfl)

@[simp] theorem threeGradingOfCoweight_snd_snd (P : RootPairing ι R M N) (q : N) :
    (threeGradingOfCoweight P q).2.2 = {i | P.toLinearMap (P.root i) q = 1} := (rfl)

private lemma mem_threeGradingPart_ofCoweight {P : RootPairing ι R M N} {q : N}
    {a : ℤ} (ha : a ∈ ({-1, 0, 1} : Set ℤ)) (i : ι) :
    i ∈ threeGradingPart (threeGradingOfCoweight P q).1 (threeGradingOfCoweight P q).2.1
      (threeGradingOfCoweight P q).2.2 a ↔ P.toLinearMap (P.root i) q = (a : R) := by
  rcases ha with rfl | rfl | rfl <;> simp

/-- Every minuscule coweight `q` with `Φ₁(q)` nonempty on a finite irreducible crystallographic
root pairing over a characteristic-zero integral domain induces a `3`-grading. -/
theorem isThreeGrading_threeGradingOfCoweight [CharZero R] [IsDomain R] [Finite ι]
    {P : RootPairing ι R M N} [P.IsCrystallographic] [P.IsIrreducible]
    {q : N} (hq : IsMinusculeCoweight P q)
    (hne : (threeGradingOfCoweight P q).2.2.Nonempty) :
    IsThreeGrading P (threeGradingOfCoweight P q).1 (threeGradingOfCoweight P q).2.1
      (threeGradingOfCoweight P q).2.2 := by
  let Φpos := (threeGradingOfCoweight P q).2.2
  have h10 : (-1 : R) ≠ 0 := by norm_num
  have h11 : (-1 : R) ≠ 1 := by norm_num
  have h01 : (0 : R) ≠ 1 := zero_ne_one
  refine ⟨?_, Set.disjoint_left.mpr fun _ h1 h2 ↦ h10 (h1.symm.trans h2),
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h11 (h1.symm.trans h2),
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h01 (h1.symm.trans h2), ?_, ?_, ?_⟩
  · ext i; simp only [mem_union, mem_univ, iff_true]
    rcases hq i with h | h | h <;> [exact .inl (.inl h); exact .inl (.inr h); exact .inr h]
  · intro i
    have hn : P.toLinearMap (P.root (P.reflectionPerm i i)) q = -P.toLinearMap (P.root i) q := by
      rw [P.root_reflectionPerm]; simp
    simp only [threeGradingOfCoweight_fst, threeGradingOfCoweight_snd_snd, mem_ofPred_eq, hn]
    exact ⟨fun h ↦ by simp [h], fun h ↦ by linear_combination -h⟩
  · intro a ha b hb i hi j hj k hk
    have hkab : P.toLinearMap (P.root k) q = ((a + b : ℤ) : R) := by
      rw [hk, map_add, LinearMap.add_apply, (mem_threeGradingPart_ofCoweight ha i).mp hi,
        (mem_threeGradingPart_ofCoweight hb j).mp hj, Int.cast_add]
    rcases hq k with hc | hc | hc <;> [
      rw [show a + b = -1 from Int.cast_injective (by simpa using hkab.symm.trans hc)];
      rw [show a + b = 0 from Int.cast_injective (by simpa using hkab.symm.trans hc)];
      rw [show a + b = 1 from Int.cast_injective (by simpa using hkab.symm.trans hc)]] <;>
      simpa using hc
  · intro k; refine ⟨fun hk ↦ ?_, fun ⟨i, hi, j, hj, hijk⟩ ↦ ?_⟩
    · let U : Submodule R M := Submodule.span R (P.root '' Φpos)
      have hU_ne : U ≠ ⊥ := fun hbot ↦ by
        obtain ⟨i₀, hi₀⟩ := hne
        have hm : P.root i₀ ∈ U := Submodule.subset_span ⟨i₀, hi₀, rfl⟩
        rw [hbot, Submodule.mem_bot] at hm; exact P.ne_zero i₀ hm
      have hU_inv : ∀ r : ι, U ∈ Module.End.invtSubmodule (P.reflection r) := fun r ↦ by
        rw [Module.End.mem_invtSubmodule]; intro x hx; change P.reflection r x ∈ U
        have addU : P.root r ∈ U → P.reflection r x ∈ U := fun hr ↦
          P.reflection_apply r x ▸ U.sub_mem hx (U.smul_mem _ hr)
        rcases hq r with hr | hr | hr
        · refine addU ?_
          have hm : P.root (P.reflectionPerm r r) ∈ U := Submodule.subset_span ⟨_, by
            change P.toLinearMap (P.root (P.reflectionPerm r r)) q = 1
            rw [P.root_reflectionPerm]; simp [hr], rfl⟩
          rw [P.root_reflectionPerm, P.reflection_apply_self] at hm; simpa using U.neg_mem hm
        · refine Submodule.span_induction ?_ (by simp)
            (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact U.add_mem ha hb)
            (fun c _ _ ha ↦ by rw [map_smul]; exact U.smul_mem c ha) hx
          rintro _ ⟨i, hi, rfl⟩
          rw [← P.root_reflectionPerm]
          refine Submodule.subset_span ⟨P.reflectionPerm r i, ?_, rfl⟩
          change P.toLinearMap (P.root (P.reflectionPerm r i)) q = 1
          rw [P.root_reflectionPerm, P.reflection_apply, map_sub, LinearMap.sub_apply, map_smul,
            LinearMap.smul_apply, hr, smul_eq_mul, mul_zero, sub_zero]; exact hi
        · exact addU (Submodule.subset_span ⟨r, hr, rfl⟩)
      have hU_top :=
        RootPairing.IsIrreducible.eq_top_of_invtSubmodule_reflection (P := P) U hU_inv hU_ne
      obtain ⟨i, hi, hik⟩ : ∃ i ∈ Φpos, P.pairing i k ≠ 0 := by
        by_contra! hall
        have hle : U ≤ LinearMap.ker (P.coroot' k) := Submodule.span_le.mpr <| by
          rintro _ ⟨i, hi, rfl⟩
          simpa [LinearMap.mem_ker, P.root_coroot'_eq_pairing] using hall i hi
        have hker : P.root k ∈ LinearMap.ker (P.coroot' k) := (hU_top ▸ hle) Submodule.mem_top
        simp only [LinearMap.mem_ker, P.root_coroot'_eq_pairing, P.pairing_same] at hker
        exact two_ne_zero hker
      have hik_int : P.pairingIn ℤ i k ≠ 0 :=
        fun h0 ↦ hik (by rw [← P.algebraMap_pairingIn ℤ, h0, map_zero])
      have hk0 : P.toLinearMap (P.root k) q = 0 := hk
      have hi1 : P.toLinearMap (P.root i) q = 1 := hi
      rcases lt_or_gt_of_ne hik_int with hneg | hpos
      · obtain ⟨j, hj⟩ := P.root_add_root_mem_of_pairingIn_neg hneg fun heq ↦ by
          have := congrArg (fun v ↦ P.toLinearMap v q) heq; simp [hk0, hi1] at this
        exact ⟨j, by change P.toLinearMap (P.root j) q = 1; simp [hj, hi1, hk0], i, hi,
          by rw [hj]; abel⟩
      · obtain ⟨j, hj⟩ := P.root_sub_root_mem_of_pairingIn_pos hpos fun heq ↦ by
          subst heq; exact h01 (hk0.symm.trans hi1)
        exact ⟨i, hi, j, by change P.toLinearMap (P.root j) q = 1; simp [hj, hi1, hk0],
          by rw [hj]; abel⟩
    · change P.toLinearMap (P.root k) q = 0
      rw [hijk, map_sub, LinearMap.sub_apply, (hi : P.toLinearMap (P.root i) q = 1),
        (hj : P.toLinearMap (P.root j) q = 1), sub_self]

private lemma eq_zero_of_forall_toLinearMap_root_eq_zero (P : RootPairing ι R M N)
    [P.IsRootSystem] {q : N} (h : ∀ i : ι, P.toLinearMap (P.root i) q = 0) : q = 0 := by
  refine P.toLinearMap.flip.toPerfPair.injective ((LinearMap.ext fun x ↦ ?_).trans
    (map_zero _).symm)
  have hx : x ∈ Submodule.span R (Set.range P.root) :=
    RootPairing.IsRootSystem.span_root_eq_top (P := P) ▸ Submodule.mem_top
  exact Submodule.span_induction (by rintro _ ⟨i, rfl⟩; exact h i) (by simp)
    (fun _ _ _ _ ha hb ↦ by simpa [map_add] using congrArg₂ (· + ·) ha hb)
    (fun c _ _ ha ↦ by simpa [map_smul] using congrArg (c • ·) ha) hx

/-- Uniqueness of the minuscule coweight inducing a given 3-grading of a root system. -/
theorem threeGradingOfCoweight_injective {P : RootPairing ι R M N} [P.IsRootSystem] :
    Function.Injective (fun q : {q : N // IsMinusculeCoweight P q} ↦
      threeGradingOfCoweight P q.1) := by
  rintro ⟨q₁, hq₁⟩ ⟨q₂, _⟩ heq; apply Subtype.ext; apply sub_eq_zero.mp
  refine eq_zero_of_forall_toLinearMap_root_eq_zero P fun i ↦ ?_
  rw [map_sub, sub_eq_zero]
  rcases hq₁ i with h | h | h
  · exact h.trans (show i ∈ (threeGradingOfCoweight P q₂).1 from congrArg Prod.fst heq ▸ h).symm
  · exact h.trans (show i ∈ (threeGradingOfCoweight P q₂).2.1 from
      congrArg (fun x ↦ x.2.1) heq ▸ h).symm
  · exact h.trans (show i ∈ (threeGradingOfCoweight P q₂).2.2 from
      congrArg (fun x ↦ x.2.2) heq ▸ h).symm

theorem threeGradingOfCoweight_pos_nonempty_iff_ne_zero [CharZero R]
    {P : RootPairing ι R M N} [P.IsRootSystem] {q : N} (hq : IsMinusculeCoweight P q) :
    (threeGradingOfCoweight P q).2.2.Nonempty ↔ q ≠ 0 := by
  refine ⟨fun ⟨i, hi⟩ h0 ↦ one_ne_zero ((hi : P.toLinearMap (P.root i) q = 1).symm.trans
    (by simp [h0])), fun hne ↦ ?_⟩
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
  refine hne (eq_zero_of_forall_toLinearMap_root_eq_zero P fun i ↦ ?_)
  rcases hq i with h | h | h
  · have hi : P.reflectionPerm i i ∈ (threeGradingOfCoweight P q).2.2 := by
      change P.toLinearMap (P.root (P.reflectionPerm i i)) q = 1
      rw [P.root_reflectionPerm]; simp [h]
    rw [hemp] at hi; exact hi.elim
  · exact h
  · have hi : i ∈ (threeGradingOfCoweight P q).2.2 := h; rw [hemp] at hi; exact hi.elim

end Coweights

section FundamentalCoweightsAndBijection

variable {ι R M N : Type*} [Field R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- Fundamental coweight `ω_{i₀}^∨` dual to the simple root `i₀ : b.support`. -/
noncomputable def fundamentalCoweight {P : RootPairing ι R M N} [P.IsRootSystem] (b : P.Base)
    (i₀ : b.support) : N :=
  P.toLinearMap.flip.toPerfPair.symm (b.toWeightBasis.coord i₀)

theorem fundamentalCoweight_def {P : RootPairing ι R M N} [P.IsRootSystem] (b : P.Base)
    (i₀ : b.support) :
    fundamentalCoweight b i₀ = P.toLinearMap.flip.toPerfPair.symm (b.toWeightBasis.coord i₀) :=
  (rfl)

theorem toLinearMap_root_fundamentalCoweight_self {P : RootPairing ι R M N} [P.IsRootSystem]
    (b : P.Base) (i₀ : b.support) :
    P.toLinearMap (P.root i₀.1) (fundamentalCoweight b i₀) = 1 := by
  change P.toLinearMap.flip (fundamentalCoweight b i₀) (P.root i₀.1) = 1
  rw [fundamentalCoweight_def, LinearMap.apply_symm_toPerfPair_self, ← b.toWeightBasis_apply i₀,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]

theorem toLinearMap_root_fundamentalCoweight_of_ne {P : RootPairing ι R M N} [P.IsRootSystem]
    (b : P.Base) {i₀ j : b.support} (h : j ≠ i₀) :
    P.toLinearMap (P.root j.1) (fundamentalCoweight b i₀) = 0 := by
  change P.toLinearMap.flip (fundamentalCoweight b i₀) (P.root j.1) = 0
  rw [fundamentalCoweight_def, LinearMap.apply_symm_toPerfPair_self, ← b.toWeightBasis_apply j,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne h.symm]

@[simp] theorem toLinearMap_root_fundamentalCoweight [CharZero R]
    {P : RootPairing ι R M N} [P.IsRootSystem] (b : P.Base) (i₀ : b.support) (k : ι) :
    P.toLinearMap (P.root k) (fundamentalCoweight b i₀) = (b.rootCoefficients k i₀ : R) := by
  classical
  conv_lhs => rw [← b.sum_rootCoefficients_smul_root k]
  simp only [map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply, zsmul_eq_mul]
  rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ by
      rw [toLinearMap_root_fundamentalCoweight_of_ne b hj, mul_zero]) (by simp),
    toLinearMap_root_fundamentalCoweight_self, mul_one]

theorem isMinusculeCoweight_fundamentalCoweight_iff [CharZero R] [Finite ι] [Nonempty ι]
    {P : RootPairing ι R M N} [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    [P.IsIrreducible] (b : P.Base) (i₀ : b.support) :
    IsMinusculeCoweight P (fundamentalCoweight b i₀) ↔ b.affineMarks (some i₀) = 1 := by
  have hm := (b.affineMarks_some_eq_of_root_highestRoot_eq_sum
    (b.sum_rootCoefficients_smul_root b.highestRoot).symm i₀).symm
  constructor
  · intro h
    have hr := h b.highestRoot; rw [toLinearMap_root_fundamentalCoweight, hm] at hr
    have hpos := b.affineMarks_pos (some i₀)
    rcases hr with h' | h' | h'
    · have : b.affineMarks (some i₀) = -1 := Int.cast_injective (α := R) (by simpa using h')
      omega
    · have : b.affineMarks (some i₀) = 0 := Int.cast_injective (α := R) (by simpa using h')
      omega
    · exact Int.cast_injective (α := R) (by simpa using h')
  · intro h k
    have hc_le : ∀ j, b.rootCoefficients j i₀ ≤ 1 := fun j ↦ by
      obtain ⟨f, hf⟩ :=
        (TauCeti.mem_posRootCone P b).mp (b.root_highestRoot_sub_mem_posRootCone j)
      have hhr : ∑ s : b.support, (b.rootCoefficients j s + (f s.1 : ℤ)) • P.root s.1 =
          P.root b.highestRoot := by
        simp only [add_smul, Finset.sum_add_distrib, b.sum_rootCoefficients_smul_root,
          natCast_zsmul]
        rw [Finset.sum_coe_sort b.support (fun x ↦ f x • P.root x), ← hf, add_sub_cancel]
      have hi₀ := congrFun (b.rootCoefficients_eq_iff.mpr hhr) i₀
      have : (0 : ℤ) ≤ f i₀.1 := Int.natCast_nonneg _; omega
    have hpv : ∀ j, b.IsPos j → b.rootCoefficients j i₀ = 0 ∨ b.rootCoefficients j i₀ = 1 :=
      fun j hj ↦ by
        have h0 : 0 ≤ b.rootCoefficients j i₀ := b.zero_le_rootCoefficients_iff.mpr hj i₀
        have := hc_le j; omega
    rw [toLinearMap_root_fundamentalCoweight]
    by_cases hk : b.IsPos k
    · rcases hpv k hk with h0 | h1
      · exact .inr (.inl (by simp [h0]))
      · exact .inr (.inr (by simp [h1]))
    · have hk' : b.IsPos (P.reflectionPerm k k) :=
        (TauCeti.isPos_reflectionPerm_self_iff_mem_negRoots P b k).mpr
          ((TauCeti.mem_negRoots P b k).mpr hk)
      have hneg : b.rootCoefficients k i₀ = -b.rootCoefficients (P.reflectionPerm k k) i₀ := by
        have := congrFun (b.rootCoefficients_reflectionPerm_self k) i₀
        simp only [Pi.neg_apply] at this; omega
      rcases hpv _ hk' with h0 | h1
      · exact .inr (.inl (by simp [hneg, h0]))
      · exact .inl (by simp [hneg, h1])

/-- **Converse of the minuscule-coweight theorem (existence + cominuscule simple node):**
On a finite irreducible reduced crystallographic root pairing over a characteristic-zero field,
every nontrivial 3-grading `(Φneg, Φzero, Φpos)` (`Φpos.Nonempty`) arises from a unique
minuscule coweight `q`, and admits a base `b : P.Base` containing a unique simple root
`i₀ ∈ b.support ∩ Φpos` with `b.affineMarks (some i₀) = 1` and `q = fundamentalCoweight b i₀`. -/
theorem exists_minusculeCoweight_of_isThreeGrading [CharZero R] [Finite ι] [Nonempty ι]
    {P : RootPairing ι R M N} [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]
    {Φneg Φzero Φpos : Set ι} (h3 : IsThreeGrading P Φneg Φzero Φpos)
    (hne : Φpos.Nonempty) :
    ∃ (q : N) (b : P.Base) (i₀ : b.support),
      IsMinusculeCoweight P q ∧
      threeGradingOfCoweight P q = (Φneg, Φzero, Φpos) ∧
      (b.support : Set ι) ∩ Φpos = {i₀.1} ∧
      b.affineMarks (some i₀) = 1 ∧
      q = fundamentalCoweight b i₀ := by
  classical
  have hSymm0 := h3.zero_isSymmetricSet; have hAdd0 := h3.zero_isAddClosed
  let P₀ := P.subsystem (hAdd0.isReflectionClosed hSymm0)
    (P.isPerfectCompl_subrootSpan_subcorootSpan Φzero)
  let b₀ : P₀.Base := (RootPairing.nonempty_base P₀).some
  let ΦzeroPos : Set ι := {i | ∃ hi : i ∈ Φzero, b₀.IsPos ⟨i, hi⟩}
  let Pplus : Set ι := Φpos ∪ ΦzeroPos
  have hsum11 : ∀ i j k, i ∈ Φpos → j ∈ Φpos → P.root k ≠ P.root i + P.root j :=
    fun i j k hi hj hk ↦ by
      simpa using h3.sum_closed 1 (by simp) 1 (by simp) i (by simpa using hi)
        j (by simpa using hj) k hk
  have hsum10 : ∀ i j k, i ∈ Φpos → j ∈ Φzero → P.root k = P.root i + P.root j → k ∈ Φpos :=
    fun i j k hi hj hk ↦ by
      simpa using h3.sum_closed 1 (by simp) 0 (by simp) i (by simpa using hi)
        j (by simpa using hj) k hk
  have hmem3 : ∀ i, i ∈ Φneg ∨ i ∈ Φzero ∨ i ∈ Φpos := fun i ↦ by
    have := h3.union_eq.symm ▸ Set.mem_univ i; rcases this with (h | h) | h <;> tauto
  have hP₀_refl : ∀ {i} (hi : i ∈ Φzero), b₀.IsPos ⟨P.reflectionPerm i i,
      P.isSymmetricSet_iff.mp hSymm0 hi⟩ ↔ ¬ b₀.IsPos ⟨i, hi⟩ := fun {i} hi ↦ by
    rw [← show P₀.reflectionPerm ⟨i, hi⟩ ⟨i, hi⟩ = ⟨P.reflectionPerm i i,
        P.isSymmetricSet_iff.mp hSymm0 hi⟩ from P₀.root.injective (Subtype.ext (by simp [P₀]))]
    exact RootPairing.Base.IsPos.neg_iff_not b₀ ⟨i, hi⟩
  have hSymmP : ∀ i, i ∈ Pplus ↔ P.reflectionPerm i i ∉ Pplus := fun i ↦ by
    have hdn : ∀ x ∈ Φneg, x ∉ Pplus := fun x hx hxp ↦ hxp.elim
      (Set.disjoint_left.mp h3.disjoint_neg_pos hx)
      (fun ⟨hx0, _⟩ ↦ Set.disjoint_left.mp h3.disjoint_neg_zero hx hx0)
    rcases hmem3 i with hn | hz | hp
    · exact ⟨fun h ↦ absurd h (hdn i hn), fun h ↦ absurd (.inl ((h3.symm i).mp hn)) h⟩
    · have hz' := P.isSymmetricSet_iff.mp hSymm0 hz
      refine ⟨fun hiP hnot ↦ hiP.elim (Set.disjoint_left.mp h3.disjoint_zero_pos hz)
        fun ⟨_, hb⟩ ↦ hnot.elim (Set.disjoint_left.mp h3.disjoint_zero_pos hz')
          fun ⟨_, hb'⟩ ↦ ((hP₀_refl hz).mp hb') hb, fun hnot ↦ .inr ⟨hz, by
        by_contra hnb; exact hnot (.inr ⟨hz', (hP₀_refl hz).mpr hnb⟩)⟩⟩
    · exact ⟨fun _ ↦ hdn _ ((h3.pos_iff_neg i).mp hp), fun _ ↦ .inl hp⟩
  have hAddP : P.IsAddClosed Pplus := P.isAddClosed_iff.mpr fun i hi j hj k hk ↦ by
    rcases hi with hip | ⟨hi0, hbi⟩ <;> rcases hj with hjp | ⟨hj0, hbj⟩
    · exact (hsum11 i j k hip hjp hk).elim
    · exact .inl (hsum10 i j k hip hj0 hk)
    · exact .inl (hsum10 j i k hjp hi0 (by rw [hk, add_comm]))
    · exact .inr ⟨P.isAddClosed_iff.mp hAdd0 hi0 hj0 hk,
        RootPairing.Base.IsPos.add hbi hbj (Subtype.ext (by simpa [P₀] using hk))⟩
  have hex_base : ∀ n : ℕ, ∀ b : P.Base, (TauCeti.posRoots P b \ Pplus).ncard = n →
      ∃ b' : P.Base, ∀ i, b'.IsPos i ↔ i ∈ Pplus := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
      intro b hcard
      by_cases hall : ∀ α ∈ b.support, α ∈ Pplus
      · have hfwd : ∀ i, b.IsPos i → i ∈ Pplus := fun i hi ↦
          RootPairing.Base.IsPos.induction_on_add hi hall
            (fun _ _ _ hk hiP hj ↦ P.isAddClosed_iff.mp hAddP hiP (hall _ hj) hk)
        exact ⟨b, fun i ↦ ⟨hfwd i, fun hiP ↦ by
          by_contra hnb
          exact (hSymmP i).mp hiP (hfwd _ ((RootPairing.Base.IsPos.neg_iff_not b i).mpr hnb))⟩⟩
      · push Not at hall; obtain ⟨α, hαS, hαN⟩ := hall
        let e : P.Aut := RootPairing.Equiv.reflection P α
        let b' : P.Base := b.map e
        have hss : TauCeti.posRoots P b' \ Pplus ⊂ TauCeti.posRoots P b \ Pplus := by
          refine Set.ssubset_iff_subset_ne.mpr ⟨fun x ⟨hx', hxN⟩ ↦ ⟨?_, hxN⟩, fun heq ↦ ?_⟩
          · rw [TauCeti.posRoots_map] at hx'; obtain ⟨y, hy, rfl⟩ := hx'
            simp only [e, RootPairing.Equiv.reflection_indexEquiv] at hxN ⊢
            by_cases hyα : y = α
            · subst hyα
              have hneg : P.reflectionPerm y y ∈ Pplus := by
                have := (hSymmP (P.reflectionPerm y y)).mpr
                rw [show P.reflectionPerm (P.reflectionPerm y y) (P.reflectionPerm y y) = y from
                  P.root.injective (by simp)] at this; exact this hαN
              exact (hxN hneg).elim
            · exact ((TauCeti.reflectionPerm_mem_posRoots_diff_singleton_iff P b hαS y).mpr
                ⟨hy, hyα⟩).1
          · have hα_in : α ∈ TauCeti.posRoots P b \ Pplus :=
              ⟨TauCeti.support_subset_posRoots P b hαS, hαN⟩
            rw [← heq, TauCeti.posRoots_map] at hα_in; obtain ⟨⟨y, hy, hyeq⟩, _⟩ := hα_in
            simp only [e, RootPairing.Equiv.reflection_indexEquiv] at hyeq
            have hy' : y = P.reflectionPerm α α := (P.reflectionPerm α).injective (by
              rw [hyeq]; exact P.root.injective (by simp))
            exact TauCeti.reflectionPerm_self_notMem_posRoots P b
              (TauCeti.support_subset_posRoots P b hαS) (hy' ▸ hy)
        exact ihn _ (hcard ▸ Set.ncard_lt_ncard hss (Set.toFinite _)) b' rfl
  obtain ⟨b, hb_isPos⟩ := hex_base _ (RootPairing.nonempty_base P).some rfl
  let c : b.support → R := fun j ↦ if (j.1 : ι) ∈ Φpos then 1 else 0
  let q : N := P.toLinearMap.flip.toPerfPair.symm (b.toWeightBasis.constr R c)
  have hq_supp : ∀ j : b.support,
      P.toLinearMap (P.root j.1) q = if (j.1 : ι) ∈ Φpos then 1 else 0 := fun j ↦ by
    change P.toLinearMap.flip q (P.root j.1) = _
    rw [LinearMap.apply_symm_toPerfPair_self, ← b.toWeightBasis_apply j,
      Module.Basis.constr_basis]
  have hq_pos : ∀ i ∈ Pplus,
      (i ∈ Φpos → P.toLinearMap (P.root i) q = 1) ∧
      (i ∈ ΦzeroPos → P.toLinearMap (P.root i) q = 0) := fun i hiP ↦
    (RootPairing.Base.IsPos.induction_on_add ((hb_isPos i).mpr hiP)
      (p := fun x ↦ x ∈ Pplus ∧ (x ∈ Φpos → P.toLinearMap (P.root x) q = 1) ∧
        (x ∈ ΦzeroPos → P.toLinearMap (P.root x) q = 0))
      (fun j hj ↦ ⟨(hb_isPos j).mp (b.isPos_of_mem_support hj),
        fun hjp ↦ by simpa [hjp] using hq_supp ⟨j, hj⟩,
        fun ⟨hjz, _⟩ ↦ by
          simpa [Set.disjoint_left.mp h3.disjoint_zero_pos hjz] using hq_supp ⟨j, hj⟩⟩)
      (fun i' j' k' hk ⟨hi'P, hi'1, hi'0⟩ hj' ↦ by
        have hj'P := (hb_isPos j').mp (b.isPos_of_mem_support hj')
        have hadd : P.toLinearMap (P.root k') q =
            P.toLinearMap (P.root i') q + P.toLinearMap (P.root j') q := by
          rw [hk, map_add, LinearMap.add_apply]
        refine ⟨P.isAddClosed_iff.mp hAddP hi'P hj'P hk, fun hkp ↦ ?_, fun ⟨hkz, _⟩ ↦ ?_⟩ <;>
          rcases hi'P with hip | hiz <;> rcases hj'P with hjp | hjz
        · exact (hsum11 i' j' k' hip hjp hk).elim
        · have hj0 : P.toLinearMap (P.root j') q = 0 := by
            simpa [Set.disjoint_left.mp h3.disjoint_zero_pos hjz.1] using hq_supp ⟨j', hj'⟩
          rw [hadd, hi'1 hip, hj0, add_zero]
        · have hj1 : P.toLinearMap (P.root j') q = 1 := by simpa [hjp] using hq_supp ⟨j', hj'⟩
          rw [hadd, hi'0 hiz, hj1, zero_add]
        · exact absurd hkp (Set.disjoint_left.mp h3.disjoint_zero_pos
            (P.isAddClosed_iff.mp hAdd0 hiz.1 hjz.1 hk))
        · exact (hsum11 i' j' k' hip hjp hk).elim
        · exact absurd (hsum10 i' j' k' hip hjz.1 hk)
            (Set.disjoint_left.mp h3.disjoint_zero_pos hkz)
        · exact absurd (hsum10 j' i' k' hjp hiz.1 (by rw [hk, add_comm]))
            (Set.disjoint_left.mp h3.disjoint_zero_pos hkz)
        · have hj0 : P.toLinearMap (P.root j') q = 0 := by
            simpa [Set.disjoint_left.mp h3.disjoint_zero_pos hjz.1] using hq_supp ⟨j', hj'⟩
          rw [hadd, hi'0 hiz, hj0, add_zero])).2
  have hval : ∀ i, (i ∈ Φneg → P.toLinearMap (P.root i) q = -1) ∧
      (i ∈ Φzero → P.toLinearMap (P.root i) q = 0) ∧
      (i ∈ Φpos → P.toLinearMap (P.root i) q = 1) := fun i ↦ by
    have hnm : P.toLinearMap (P.root i) q = -P.toLinearMap (P.root (P.reflectionPerm i i)) q := by
      rw [P.root_reflectionPerm]; simp
    refine ⟨fun hin ↦ by
        rw [hnm, (hq_pos _ (.inl ((h3.symm i).mp hin))).1 ((h3.symm i).mp hin)],
      fun hiz ↦ if hb : b₀.IsPos ⟨i, hiz⟩ then (hq_pos i (.inr ⟨hiz, hb⟩)).2 ⟨hiz, hb⟩
        else by
          have hz' := P.isSymmetricSet_iff.mp hSymm0 hiz; have hb' := (hP₀_refl hiz).mpr hb
          rw [hnm, (hq_pos _ (.inr ⟨hz', hb'⟩)).2 ⟨hz', hb'⟩, neg_zero],
      fun hip ↦ (hq_pos _ (.inl hip)).1 hip⟩
  have hq_min : IsMinusculeCoweight P q := fun i ↦ by
    rcases hmem3 i with h | h | h
    · exact .inl ((hval i).1 h)
    · exact .inr (.inl ((hval i).2.1 h))
    · exact .inr (.inr ((hval i).2.2 h))
  have hq_eq : threeGradingOfCoweight P q = (Φneg, Φzero, Φpos) := by
    have h10 : (-1 : R) ≠ 0 := by norm_num
    have h11 : (-1 : R) ≠ 1 := by norm_num
    have h01 : (0 : R) ≠ 1 := zero_ne_one
    refine Prod.ext (Set.ext fun i ↦ ⟨fun hi ↦ ?_, (hval i).1⟩)
      (Prod.ext (Set.ext fun i ↦ ⟨fun hi ↦ ?_, (hval i).2.1⟩)
        (Set.ext fun i ↦ ⟨fun hi ↦ ?_, (hval i).2.2⟩)) <;>
      rcases hmem3 i with h | h | h
    · exact h
    · exact absurd ((hi : P.toLinearMap (P.root i) q = -1).symm.trans ((hval i).2.1 h)) h10
    · exact absurd ((hi : P.toLinearMap (P.root i) q = -1).symm.trans ((hval i).2.2 h)) h11
    · exact absurd (((hval i).1 h).symm.trans hi) h10
    · exact h
    · exact absurd ((hi : P.toLinearMap (P.root i) q = 0).symm.trans ((hval i).2.2 h)) h01
    · exact absurd (((hval i).1 h).symm.trans hi) h11
    · exact absurd (((hval i).2.1 h).symm.trans hi) h01
    · exact h
  obtain ⟨f_hr, hf_pos, h_hr⟩ := b.exists_root_highestRoot_eq_sum_nat
  have hsum_le : ∑ k ∈ b.support.filter (· ∈ Φpos), f_hr k ≤ 1 := by
    have hsq : P.toLinearMap (P.root b.highestRoot) q =
        ((∑ k ∈ b.support.filter (· ∈ Φpos), f_hr k : ℕ) : R) := by
      rw [h_hr, map_sum, LinearMap.sum_apply, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul, hq_supp ⟨k, hk⟩,
        mul_ite, mul_one, mul_zero]
    rcases hq_min b.highestRoot with h | h | h <;>
      [have : ((∑ k ∈ b.support.filter (· ∈ Φpos), f_hr k : ℕ) : ℤ) = -1 :=
          Int.cast_injective (α := R) (by simpa [hsq] using h);
       have : ((∑ k ∈ b.support.filter (· ∈ Φpos), f_hr k : ℕ) : ℤ) = 0 :=
          Int.cast_injective (α := R) (by simpa [hsq] using h);
       have : ((∑ k ∈ b.support.filter (· ∈ Φpos), f_hr k : ℕ) : ℤ) = 1 :=
          Int.cast_injective (α := R) (by simpa [hsq] using h)] <;> omega
  obtain ⟨k₀, hk₀⟩ : (b.support.filter (· ∈ Φpos)).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall0 : ∀ j : b.support, (j.1 : ι) ∉ Φpos := fun j h ↦ by
      have := hemp ▸ Finset.mem_filter.mpr ⟨j.2, h⟩; simp at this
    have hq0 : q = 0 := P.toLinearMap.flip.toPerfPair.injective (by
      rw [map_zero]; exact b.toWeightBasis.ext fun j ↦ by
        rw [LinearMap.zero_apply, b.toWeightBasis_apply j]
        change P.toLinearMap (P.root j.1) q = 0; simpa [hall0 j] using hq_supp j)
    obtain ⟨u, hu⟩ := hne; have hu1 := (hval u).2.2 hu; rw [hq0, map_zero] at hu1
    exact one_ne_zero hu1.symm
  have hk₀_supp := (Finset.mem_filter.mp hk₀).1
  have hk₀_one : f_hr k₀ = 1 := by
    have := Finset.single_le_sum (f := f_hr) (fun _ _ ↦ Nat.zero_le _) hk₀
    have := hf_pos k₀ hk₀_supp; omega
  have hinter : (b.support : Set ι) ∩ Φpos = {k₀} := by
    have hfe : b.support.filter (· ∈ Φpos) = {k₀} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hk₀, fun k hk ↦ by
        by_contra hne_k
        have h2 := Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _) hk₀ hk (Ne.symm hne_k)
          (s := b.support.filter (· ∈ Φpos)) (f := f_hr)
        have := hf_pos k (Finset.mem_filter.mp hk).1; omega⟩
    rw [← Finset.coe_singleton, ← hfe]; ext x; simp
  have hmark : b.affineMarks (some ⟨k₀, hk₀_supp⟩) = 1 := by
    have hsub : P.root b.highestRoot = ∑ i : b.support, (f_hr i.1 : ℤ) • P.root i.1 := by
      rw [h_hr, ← Finset.sum_coe_sort b.support]; simp [natCast_zsmul]
    rw [b.affineMarks_some_eq_of_root_highestRoot_eq_sum hsub ⟨k₀, hk₀_supp⟩]
    exact_mod_cast hk₀_one
  have hq_fc : q = fundamentalCoweight b ⟨k₀, hk₀_supp⟩ := by
    rw [fundamentalCoweight_def]
    refine congrArg P.toLinearMap.flip.toPerfPair.symm (b.toWeightBasis.ext fun j ↦ ?_)
    rw [Module.Basis.constr_basis, Module.Basis.coord_apply, Module.Basis.repr_self]
    have hmem : j.1 ∈ Φpos ↔ j = ⟨k₀, hk₀_supp⟩ := by
      simpa [j.2, Subtype.ext_iff] using congrArg (j.1 ∈ ·) hinter
    by_cases hj : j = ⟨k₀, hk₀_supp⟩
    · subst hj; simp [c, hmem.mpr rfl]
    · simp [c, hmem.not.mpr hj, Finsupp.single_eq_of_ne (Ne.symm hj)]
  exact ⟨q, b, ⟨k₀, hk₀_supp⟩, hq_min, hq_eq, hinter, hmark, hq_fc⟩

theorem threeGradingOfCoweight_fundamentalCoweight_zero_eq_leviSet [CharZero R]
    {P : RootPairing ι R M N} [P.IsRootSystem] (b : P.Base) (i₀ : b.support) :
    (threeGradingOfCoweight P (fundamentalCoweight b i₀)).2.1 =
      P.leviSet ((b.support : Set ι) \ {i₀.1}) := by
  classical
  ext k
  rw [threeGradingOfCoweight_snd_fst, mem_ofPred_eq, toLinearMap_root_fundamentalCoweight,
    Int.cast_eq_zero, P.mem_leviSet_iff]
  refine ⟨fun hk0 ↦ ?_, fun hk ↦ ?_⟩
  · rw [← b.sum_rootCoefficients_smul_root k]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    by_cases hj : j = i₀
    · subst hj; simp [hk0]
    · exact Submodule.smul_mem _ _
        (Submodule.subset_span ⟨j.1, ⟨j.2, fun h ↦ hj (Subtype.ext h)⟩, rfl⟩)
  · have h0 : P.toLinearMap (P.root k) (fundamentalCoweight b i₀) = 0 :=
      Submodule.span_induction (p := fun x _ ↦ P.toLinearMap x (fundamentalCoweight b i₀) = 0)
        (by rintro _ ⟨j, ⟨hjB, hjne⟩, rfl⟩
            exact toLinearMap_root_fundamentalCoweight_of_ne b (i₀ := i₀) (j := ⟨j, hjB⟩)
              fun h' ↦ hjne (congrArg Subtype.val h')) (by simp)
        (fun _ _ _ _ ha hb ↦ by rw [map_add, LinearMap.add_apply, ha, hb, add_zero])
        (fun _ _ _ ha ↦ by rw [map_zsmul, LinearMap.smul_apply, ha, zsmul_zero]) hk
    rwa [toLinearMap_root_fundamentalCoweight, Int.cast_eq_zero] at h0

end FundamentalCoweightsAndBijection

end Papers.arxiv_2012_03933
