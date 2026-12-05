module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Skutin, "Maximal Lie subalgebras
   of locally nilpotent derivations", arXiv:2002.02745v1, https://arxiv.org/abs/2002.02745, DOI:
   https://doi.org/10.1070/SM9360. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.LocallyNilpotent
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.RingTheory.Localization.FractionRing

import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.PlaneFormExtension
import PaperLib.RingTheory.Derivation.Ideal
import TauCeti.RingTheory.Derivation.Algebraic

/-!
# Joint Derivation Kernels, Transcendence Degree, and Subalgebra Localization

Foundational kernel-subalgebra, transcendence-degree, and localization machinery for
A. Skutin, *Maximal Lie subalgebras of locally nilpotent derivations* (`arXiv:2002.02745v1`):

1. **Joint kernel subalgebra $\ker S = \bigcap_{D \in S} \ker D$**: lattice and membership API for
   `Derivation.setKerSubalgebra`, algebraic closedness of `Derivation.kerSubalgebra` and
   `Derivation.setKerSubalgebra` in characteristic zero, vanishing of derivations on domains of
   transcendence degree zero, and strict transcendence-degree drop along proper inclusions of
   subalgebras when the smaller subalgebra is algebraically closed in the ambient domain.
2. **Finite kernel-cutting subsets and tuples**: every subset $S \subseteq \mathrm{Der}_K(B)$ of a
   characteristic-zero domain $B$ of finite transcendence degree admits a finite subset
   $F \subseteq S$ of cardinality at most $\mathrm{trdeg}_K(B) - \mathrm{trdeg}_K(\ker S)$—and an
   exact tuple of length $\mathrm{trdeg}_K(B) - \mathrm{trdeg}_K(\ker S)$—with the same joint
   kernel.
3. **Single nonzero locally nilpotent derivation**: any nonzero locally nilpotent $K$-derivation $D$
   on a characteristic-zero integral domain $B$ satisfies
   $\mathrm{trdeg}_K(\ker D) + 1 = \mathrm{trdeg}_K(B)$, proved by localizing at powers of a
   nonzero plinth element to create a slice.
4. **Localization at $A_0 \setminus \{0\}$ over $\mathrm{Frac}(A_0)$ and same-universe base-field
   reduction**: canonical algebra and scalar-tower structure on $(A_0 \setminus \{0\})^{-1} B$ over
   $\mathrm{Frac}(A_0)$, transcendence-degree additivity
   $\mathrm{trdeg}_K(A_0) + \mathrm{trdeg}_{\mathrm{Frac}(A_0)}((A_0 \setminus \{0\})^{-1} B) =
   \mathrm{trdeg}_K(B)$, extension of derivations vanishing on $A_0$ to
   $\mathrm{Frac}(A_0)$-derivations of $(A_0 \setminus \{0\})^{-1} B$ reducing $\ker S$ to the base
   field $\mathrm{Frac}(\ker S)$, and Lie-algebra isomorphism between $K$-derivations and
   $\bot$-derivations of $B$ preserving transcendence degree in the universe of $B$.

## Main declarations

- **Joint kernel subalgebras and algebraic closedness**:
  `Derivation.setKerSubalgebra`, `Derivation.mem_setKerSubalgebra_iff`,
  `Derivation.setKerSubalgebra_antitone`, `Derivation.setKerSubalgebra_le_kerSubalgebra`,
  `Derivation.setKerSubalgebra_eq_bot_iff`, `Derivation.setKerSubalgebra_eq_top_iff`,
  `Derivation.mem_kerSubalgebra_of_isAlgebraic`, `Derivation.mem_setKerSubalgebra_of_isAlgebraic`,
  `Derivation.eq_zero_of_trdeg_eq_zero`, `Subalgebra.trdeg_add_one_le_of_lt`,
  `Subalgebra.toNat_trdeg_add_one_le_of_lt`.
- **Finite kernel-cutting families and single-LND transcendence degree**:
  `Derivation.exists_finset_setKerSubalgebra_eq`, `Derivation.exists_tuple_kerSubalgebra_eq`,
  `Derivation.trdeg_kerSubalgebra_add_one_eq_of_ne_zero`,
  `Derivation.toNat_trdeg_kerSubalgebra_add_one_eq_of_ne_zero`.
- **Subalgebra localization and same-universe base-field reduction**:
  `Subalgebra.nonZeroSubmonoid`, `Subalgebra.LocDomain`, `Subalgebra.fractionRingToLoc`,
  `Subalgebra.trdeg_add_trdeg_locDomain`, `Subalgebra.trdeg_locDomain_le`,
  `Subalgebra.trdeg_locDomain_lt_aleph0`, `Subalgebra.toNat_trdeg_add_toNat_trdeg_locDomain`,
  `Subalgebra.toNat_trdeg_locDomain_lt_of_pos`,
  `Derivation.localizeSubalgebra`, `Derivation.isLocallyNilpotent_localizeSubalgebra_iff`,
  `Derivation.localizeSubalgebra_eq_iff`, `Derivation.setKerSubalgebra_localizeSubalgebra_eq_bot`,
  `Subalgebra.botAlgEquiv`, `Algebra.trdeg_bot_subalgebra`, `Derivation.botScalarsEquiv`,
  `LieSubalgebra.mapBotScalars`, `Subalgebra.coe_adjoin_bot`.

## Source correspondence

- `arXiv:2002.02745v1`, Section 2 notation (`\ker S` for a family of operators):
  `Derivation.setKerSubalgebra`, `Derivation.mem_setKerSubalgebra_iff`,
  `Derivation.setKerSubalgebra_eq_bot_iff`.
- `arXiv:2002.02745v1`, Section 2, finite kernel-intersection lemma
  (`\ker S = \bigcap_{i=1}^k \ker D_i` with $k = \mathrm{trdeg}(B) - \mathrm{trdeg}(\ker S)$):
  `Derivation.exists_finset_setKerSubalgebra_eq`, `Derivation.exists_tuple_kerSubalgebra_eq`.
- `arXiv:2002.02745v1`, Section 2 and Section 4 transcendence-degree and localization reductions
  ($\mathrm{trdeg}(B) = 0 \implies \mathrm{Der}_K(B) = \{0\}$,
  $\mathrm{trdeg}(\ker D) = \mathrm{trdeg}(B) - 1$, and passage to $(A_0 \setminus \{0\})^{-1} B$
  over $\mathrm{Frac}(A_0)$):
  `Derivation.eq_zero_of_trdeg_eq_zero`,
  `Derivation.trdeg_kerSubalgebra_add_one_eq_of_ne_zero`,
  `Subalgebra.trdeg_add_trdeg_locDomain`, `Derivation.localizeSubalgebra`,
  `Derivation.setKerSubalgebra_localizeSubalgebra_eq_bot`, `Derivation.botScalarsEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2002_02745

open Polynomial

/-! ### 1. Joint kernel subalgebra of a set of derivations -/

namespace Derivation

open _root_.Derivation

section SetKerSubalgebra

variable {R B : Type*} [CommSemiring R] [CommSemiring B] [Algebra R B]

/-- The joint kernel `R`-subalgebra $\ker S = \bigcap_{D \in S} \ker D$ of a set `S` of
`R`-derivations on `B`. -/
def setKerSubalgebra (S : Set (Derivation R B B)) : Subalgebra R B :=
  ⨅ D ∈ S, D.kerSubalgebra

/-- Definitional unfolding of `Derivation.setKerSubalgebra` as an indexed infimum. -/
theorem setKerSubalgebra_def (S : Set (Derivation R B B)) :
    setKerSubalgebra S = ⨅ D ∈ S, D.kerSubalgebra := by
  rfl

@[simp, grind =]
theorem mem_setKerSubalgebra_iff {S : Set (Derivation R B B)} {b : B} :
    b ∈ setKerSubalgebra S ↔ ∀ D ∈ S, D b = 0 := by
  simp [setKerSubalgebra_def, Algebra.mem_iInf]

@[simp]
theorem setKerSubalgebra_empty :
    setKerSubalgebra (∅ : Set (Derivation R B B)) = ⊤ := by
  ext b
  simp

@[simp]
theorem setKerSubalgebra_singleton (D : Derivation R B B) :
    setKerSubalgebra ({D} : Set (Derivation R B B)) = D.kerSubalgebra := by
  ext b
  simp

@[simp]
theorem setKerSubalgebra_insert (D : Derivation R B B) (S : Set (Derivation R B B)) :
    setKerSubalgebra (insert D S) = D.kerSubalgebra ⊓ setKerSubalgebra S := by
  ext b
  simp

@[simp]
theorem setKerSubalgebra_union (S₁ S₂ : Set (Derivation R B B)) :
    setKerSubalgebra (S₁ ∪ S₂) = setKerSubalgebra S₁ ⊓ setKerSubalgebra S₂ := by
  ext b
  simp [or_imp, forall_and]

/-- `Derivation.setKerSubalgebra` reverses inclusions of sets of derivations. -/
theorem setKerSubalgebra_antitone {S₁ S₂ : Set (Derivation R B B)} (h : S₁ ⊆ S₂) :
    setKerSubalgebra S₂ ≤ setKerSubalgebra S₁ := by
  intro b hb
  rw [mem_setKerSubalgebra_iff] at hb ⊢
  exact fun D hD ↦ hb D (h hD)

/-- The joint kernel of `S` is contained in the kernel of every member `D ∈ S`. -/
theorem setKerSubalgebra_le_kerSubalgebra {S : Set (Derivation R B B)} {D : Derivation R B B}
    (hD : D ∈ S) :
    setKerSubalgebra S ≤ D.kerSubalgebra := by
  intro b hb
  rw [mem_kerSubalgebra_iff]
  exact (mem_setKerSubalgebra_iff.mp hb) D hD

/-- The joint kernel subalgebra equals `⊥` if and only if every element annihilated by all
`D ∈ S` lies in the image of `algebraMap R B`. -/
theorem setKerSubalgebra_eq_bot_iff (S : Set (Derivation R B B)) :
    setKerSubalgebra S = ⊥ ↔
      ∀ b : B, (∀ D ∈ S, D b = 0) → b ∈ Set.range (algebraMap R B) := by
  rw [eq_bot_iff]
  refine ⟨fun h b hb ↦ Algebra.mem_bot.mp (h (mem_setKerSubalgebra_iff.mpr hb)),
    fun h b hb ↦ Algebra.mem_bot.mpr (h b (mem_setKerSubalgebra_iff.mp hb))⟩

/-- The joint kernel subalgebra equals `⊤` if and only if every derivation in `S` is zero. -/
theorem setKerSubalgebra_eq_top_iff (S : Set (Derivation R B B)) :
    setKerSubalgebra S = ⊤ ↔ ∀ D ∈ S, D = 0 := by
  rw [eq_top_iff]
  refine ⟨fun h D hD ↦ ?_, fun h b _ ↦ mem_setKerSubalgebra_iff.mpr fun D hD ↦ by simp [h D hD]⟩
  ext b
  exact (mem_setKerSubalgebra_iff.mp (h Algebra.mem_top)) D hD

end SetKerSubalgebra

/-! ### 2. Algebraic closedness of derivation kernels in characteristic zero -/

section AlgebraicClosedness

variable {R B : Type*} [CommRing R] [CommRing B] [IsDomain B] [CharZero B] [Algebra R B]

/-- In an integral domain `B` of characteristic zero, if a derivation `D` vanishes on a subalgebra
`A ≤ D.kerSubalgebra`, then `D.kerSubalgebra` contains every element of `B` algebraic over `A`. -/
theorem mem_kerSubalgebra_of_isAlgebraic (D : Derivation R B B) {A : Subalgebra R B}
    (hA : A ≤ D.kerSubalgebra) {x : B} (hx : IsAlgebraic A x) :
    x ∈ D.kerSubalgebra := by
  rw [mem_kerSubalgebra_iff]
  exact D.apply_eq_zero_of_isAlgebraic (fun b hb ↦ (D.mem_kerSubalgebra_iff b).mp (hA hb)) hx

/-- In an integral domain `B` of characteristic zero, if every derivation in `S` vanishes on a
subalgebra `A ≤ setKerSubalgebra S`, then `setKerSubalgebra S` contains every element of `B`
algebraic over `A`. -/
theorem mem_setKerSubalgebra_of_isAlgebraic (S : Set (Derivation R B B)) {A : Subalgebra R B}
    (hA : A ≤ setKerSubalgebra S) {x : B} (hx : IsAlgebraic A x) :
    x ∈ setKerSubalgebra S := by
  rw [mem_setKerSubalgebra_iff]
  intro D hD
  rw [← mem_kerSubalgebra_iff]
  exact mem_kerSubalgebra_of_isAlgebraic D (hA.trans (setKerSubalgebra_le_kerSubalgebra hD)) hx

end AlgebraicClosedness

section TrdegZero

variable {K B : Type*} [Field K] [CharZero K] [CommRing B] [IsDomain B] [Algebra K B]

/-- Over a characteristic-zero field `K`, if an integral domain `B` has transcendence degree zero
over `K`, then every `K`-derivation of `B` is zero. -/
theorem eq_zero_of_trdeg_eq_zero (hB : Algebra.trdeg K B = 0) (D : Derivation K B B) :
    D = 0 := by
  have hchar : CharZero B := charZero_of_injective_algebraMap (algebraMap K B).injective
  have halg : Algebra.IsAlgebraic K B := trdeg_eq_zero_iff.mp hB
  ext x
  rw [zero_apply, ← mem_kerSubalgebra_iff]
  exact mem_kerSubalgebra_of_isAlgebraic D (bot_le : (⊥ : Subalgebra K B) ≤ D.kerSubalgebra)
    ((Subalgebra.isAlgebraic_bot_iff (algebraMap K B).injective).mpr
      (Algebra.IsAlgebraic.isAlgebraic x))

end TrdegZero

end Derivation

namespace Subalgebra

section StrictTrdegDrop

variable {K B : Type*} [Field K] [CommRing B] [IsDomain B] [Algebra K B]

/-- If `A₁ < A₂` is a strict inclusion of `K`-subalgebras of an integral domain `B` and `A₁` is
algebraically closed in `B`, then `Algebra.trdeg K A₁ + 1 ≤ Algebra.trdeg K A₂`. -/
theorem trdeg_add_one_le_of_lt {A₁ A₂ : Subalgebra K B} (hlt : A₁ < A₂)
    (halg : ∀ x : B, IsAlgebraic A₁ x → x ∈ A₁) :
    Algebra.trdeg K A₁ + 1 ≤ Algebra.trdeg K A₂ := by
  obtain ⟨x, hx₂, hx₁⟩ := IsConcreteLE.exists_of_lt hlt
  let : Algebra A₁ A₂ := (Subalgebra.inclusion hlt.le).toAlgebra
  have hst : IsScalarTower K A₁ A₂ := .of_algebraMap_eq fun _ ↦ rfl
  have hfK : FaithfulSMul K A₁ :=
    (faithfulSMul_iff_algebraMap_injective K A₁).mpr (algebraMap K A₁).injective
  have hfA : FaithfulSMul A₁ A₂ :=
    (faithfulSMul_iff_algebraMap_injective A₁ A₂).mpr (Subalgebra.inclusion_injective hlt.le)
  have hadd : Algebra.trdeg K A₁ + Algebra.trdeg A₁ A₂ = Algebra.trdeg K A₂ :=
    _root_.trdeg_add_eq K A₁ (A := A₂)
  let y : A₂ := ⟨x, hx₂⟩
  have hval : ∀ q : A₁[X], (aeval y q : B) = aeval x q := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial n a =>
      simp only [aeval_monomial, Subalgebra.coe_mul, Subalgebra.coe_pow]
      rfl
  have hy_tr : Transcendental A₁ y := by
    rintro ⟨p, hp0, hpy⟩
    apply hx₁
    apply halg x
    refine ⟨p, hp0, ?_⟩
    rw [← hval p, hpy, ZeroMemClass.coe_zero]
  have hind : AlgebraicIndependent A₁ (fun _ : ULift Unit ↦ y) :=
    algebraicIndependent_unique_type_iff.mpr hy_tr
  have hone : (1 : Cardinal) ≤ Algebra.trdeg A₁ A₂ := by
    simpa using hind.cardinalMk_le_trdeg
  rw [← hadd]
  exact add_le_add_right hone (Algebra.trdeg K A₁)

/-- Natural-number form of `Subalgebra.trdeg_add_one_le_of_lt` when `Algebra.trdeg K B < ℵ₀`. -/
theorem toNat_trdeg_add_one_le_of_lt {A₁ A₂ : Subalgebra K B}
    (hB : Algebra.trdeg K B < Cardinal.aleph0) (hlt : A₁ < A₂)
    (halg : ∀ x : B, IsAlgebraic A₁ x → x ∈ A₁) :
    (Algebra.trdeg K A₁).toNat + 1 ≤ (Algebra.trdeg K A₂).toNat := by
  have hle₂ : Algebra.trdeg K A₂ ≤ Algebra.trdeg K B :=
    _root_.trdeg_le_of_injective A₂.val Subtype.val_injective
  have hle₁ : Algebra.trdeg K A₁ ≤ Algebra.trdeg K B :=
    _root_.trdeg_le_of_injective A₁.val Subtype.val_injective
  obtain ⟨n₁, hn₁⟩ := Cardinal.lt_aleph0.mp (hle₁.trans_lt hB)
  obtain ⟨n₂, hn₂⟩ := Cardinal.lt_aleph0.mp (hle₂.trans_lt hB)
  have hcard := trdeg_add_one_le_of_lt hlt halg
  rw [hn₁, hn₂] at hcard ⊢
  simp only [Cardinal.toNat_natCast]
  exact_mod_cast hcard

end StrictTrdegDrop

end Subalgebra

/-! ### 3. Finite kernel-cutting subsets and tuples -/

namespace Derivation

open _root_.Derivation

section FiniteKernelCutting

variable {K B : Type*} [Field K] [CharZero K] [CommRing B] [IsDomain B] [Algebra K B]

private theorem exists_finset_setKerSubalgebra_eq_aux
    (hB : Algebra.trdeg K B < Cardinal.aleph0) (S : Set (Derivation K B B)) :
    ∀ (m : ℕ) (F : Finset (Derivation K B B)),
      (↑F : Set (Derivation K B B)) ⊆ S →
      (Algebra.trdeg K (setKerSubalgebra (↑F : Set (Derivation K B B)))).toNat -
          (Algebra.trdeg K (setKerSubalgebra S)).toNat ≤ m →
      ∃ F' : Finset (Derivation K B B),
        (↑F' : Set (Derivation K B B)) ⊆ S ∧
        F'.card ≤ F.card +
          ((Algebra.trdeg K (setKerSubalgebra (↑F : Set (Derivation K B B)))).toNat -
            (Algebra.trdeg K (setKerSubalgebra S)).toNat) ∧
        setKerSubalgebra (↑F' : Set (Derivation K B B)) = setKerSubalgebra S := by
  classical
  have hchar : CharZero B := charZero_of_injective_algebraMap (algebraMap K B).injective
  intro m
  induction m with
  | zero =>
    intro F hFS hgap
    refine ⟨F, hFS, Nat.le_add_right _ _, ?_⟩
    have hle : setKerSubalgebra S ≤ setKerSubalgebra (↑F : Set (Derivation K B B)) :=
      setKerSubalgebra_antitone hFS
    by_contra hne
    have hlt : setKerSubalgebra S < setKerSubalgebra (↑F : Set (Derivation K B B)) :=
      lt_of_le_of_ne hle (Ne.symm hne)
    have hdrop := Subalgebra.toNat_trdeg_add_one_le_of_lt hB hlt
      (fun x hx ↦ mem_setKerSubalgebra_of_isAlgebraic S le_rfl hx)
    omega
  | succ m ih =>
    intro F hFS hgap
    have hle : setKerSubalgebra S ≤ setKerSubalgebra (↑F : Set (Derivation K B B)) :=
      setKerSubalgebra_antitone hFS
    by_cases heq : setKerSubalgebra (↑F : Set (Derivation K B B)) = setKerSubalgebra S
    · exact ⟨F, hFS, Nat.le_add_right _ _, heq⟩
    · have hnot_le : ¬ setKerSubalgebra (↑F : Set (Derivation K B B)) ≤ setKerSubalgebra S :=
        fun h ↦ heq (le_antisymm h hle)
      obtain ⟨x, hxF, hxS⟩ := Set.not_subset.mp hnot_le
      rw [SetLike.mem_coe, mem_setKerSubalgebra_iff] at hxS
      push Not at hxS
      obtain ⟨D, hDS, hDx⟩ := hxS
      let F₁ : Finset (Derivation K B B) := insert D F
      have hF₁S : (↑F₁ : Set (Derivation K B B)) ⊆ S := by
        rw [Finset.coe_insert]
        exact Set.insert_subset hDS hFS
      have hF₁_le :
          setKerSubalgebra (↑F₁ : Set (Derivation K B B)) ≤
            setKerSubalgebra (↑F : Set (Derivation K B B)) :=
        setKerSubalgebra_antitone (Finset.coe_subset.mpr (Finset.subset_insert D F))
      have hx_not_F₁ : x ∉ setKerSubalgebra (↑F₁ : Set (Derivation K B B)) := by
        rw [mem_setKerSubalgebra_iff]
        intro hall
        exact hDx (hall D (Finset.mem_coe.mpr (Finset.mem_insert_self D F)))
      have hlt₁ :
          setKerSubalgebra (↑F₁ : Set (Derivation K B B)) <
            setKerSubalgebra (↑F : Set (Derivation K B B)) :=
        lt_of_le_not_ge hF₁_le fun hge ↦ hx_not_F₁ (hge hxF)
      have hdrop₁ := Subalgebra.toNat_trdeg_add_one_le_of_lt hB hlt₁
        (fun y hy ↦ mem_setKerSubalgebra_of_isAlgebraic _ le_rfl hy)
      have hS_le_F₁ : setKerSubalgebra S ≤ setKerSubalgebra (↑F₁ : Set (Derivation K B B)) :=
        setKerSubalgebra_antitone hF₁S
      have htr_S_le_F₁ :
          (Algebra.trdeg K (setKerSubalgebra S)).toNat ≤
            (Algebra.trdeg K (setKerSubalgebra (↑F₁ : Set (Derivation K B B)))).toNat := by
        have hc :
            Algebra.trdeg K (setKerSubalgebra S) ≤
              Algebra.trdeg K (setKerSubalgebra (↑F₁ : Set (Derivation K B B))) :=
          _root_.trdeg_le_of_injective (Subalgebra.inclusion hS_le_F₁)
            (Subalgebra.inclusion_injective hS_le_F₁)
        have hF₁_lt :
            Algebra.trdeg K (setKerSubalgebra (↑F₁ : Set (Derivation K B B))) < Cardinal.aleph0 :=
          (_root_.trdeg_le_of_injective
            (setKerSubalgebra (↑F₁ : Set (Derivation K B B))).val Subtype.val_injective).trans_lt hB
        exact Cardinal.toNat_le_toNat hc hF₁_lt
      have hcard_F₁ : F₁.card ≤ F.card + 1 := Finset.card_insert_le D F
      obtain ⟨F', hF'S, hF'card, hF'ker⟩ := ih F₁ hF₁S (by omega)
      exact ⟨F', hF'S, by omega, hF'ker⟩

/-- For any subset `S` of `K`-derivations on a characteristic-zero domain `B` of finite
transcendence degree over `K`, there exists a finite subset `F ⊆ S` of cardinality at most
`(Algebra.trdeg K B).toNat - (Algebra.trdeg K (setKerSubalgebra S)).toNat` with the same joint
kernel subalgebra. -/
theorem exists_finset_setKerSubalgebra_eq (hB : Algebra.trdeg K B < Cardinal.aleph0)
    (S : Set (Derivation K B B)) :
    ∃ F : Finset (Derivation K B B),
      (↑F : Set (Derivation K B B)) ⊆ S ∧
      F.card ≤ (Algebra.trdeg K B).toNat - (Algebra.trdeg K (setKerSubalgebra S)).toNat ∧
      setKerSubalgebra (↑F : Set (Derivation K B B)) = setKerSubalgebra S := by
  let F₀ : Finset (Derivation K B B) := ∅
  have htop :
      Algebra.trdeg K (setKerSubalgebra (↑F₀ : Set (Derivation K B B))) = Algebra.trdeg K B := by
    rw [Finset.coe_empty, setKerSubalgebra_empty]
    exact (Subalgebra.topEquiv : (⊤ : Subalgebra K B) ≃ₐ[K] B).trdeg_eq
  obtain ⟨F, hFS, hFcard, hFker⟩ :=
    exists_finset_setKerSubalgebra_eq_aux hB S
      ((Algebra.trdeg K B).toNat - (Algebra.trdeg K (setKerSubalgebra S)).toNat) F₀
      (by simp [F₀]) (by rw [htop])
  rw [Finset.card_empty, zero_add, htop] at hFcard
  exact ⟨F, hFS, hFcard, hFker⟩

/-- Tuple form of `Derivation.exists_finset_setKerSubalgebra_eq`: for any `S ⊆ Der_K(B)` on a
characteristic-zero domain `B` of finite transcendence degree, there exists an exact tuple
`D : Fin k → Derivation K B B` of length
`k = (Algebra.trdeg K B).toNat - (Algebra.trdeg K (setKerSubalgebra S)).toNat`
valued in `S` whose kernel intersection equals `setKerSubalgebra S`. -/
theorem exists_tuple_kerSubalgebra_eq (hB : Algebra.trdeg K B < Cardinal.aleph0)
    (S : Set (Derivation K B B)) :
    ∃ D : Fin ((Algebra.trdeg K B).toNat - (Algebra.trdeg K (setKerSubalgebra S)).toNat) →
        Derivation K B B,
      (∀ i, D i ∈ S) ∧ (⨅ i, (D i).kerSubalgebra) = setKerSubalgebra S := by
  classical
  set k := (Algebra.trdeg K B).toNat - (Algebra.trdeg K (setKerSubalgebra S)).toNat
  obtain ⟨F, hFS, hFcard, hFker⟩ := exists_finset_setKerSubalgebra_eq hB S
  rcases F.eq_empty_or_nonempty with rfl | ⟨d₀, hd₀⟩
  · have hS_top : setKerSubalgebra S = ⊤ := by
      simpa using hFker.symm
    have htr : Algebra.trdeg K (setKerSubalgebra S) = Algebra.trdeg K B := by
      rw [hS_top]
      exact (Subalgebra.topEquiv : (⊤ : Subalgebra K B) ≃ₐ[K] B).trdeg_eq
    have hk0 : k = 0 := by
      simp [k, htr]
    refine ⟨fun i ↦ (Nat.not_lt_zero i.1 (hk0 ▸ i.2)).elim,
      fun i ↦ (Nat.not_lt_zero i.1 (hk0 ▸ i.2)).elim, ?_⟩
    have hempty : IsEmpty (Fin k) := ⟨fun i ↦ Nat.not_lt_zero i.1 (hk0 ▸ i.2)⟩
    rw [iInf_of_empty, hS_top]
  · let e : Fin F.card ≃ F := F.equivFin.symm
    let D : Fin k → Derivation K B B := fun i ↦
      if h : i.1 < F.card then (e ⟨i.1, h⟩).1 else d₀
    refine ⟨D, fun i ↦ ?_, ?_⟩
    · dsimp only [D]
      split_ifs with h
      · exact hFS (e ⟨i.1, h⟩).2
      · exact hFS hd₀
    · rw [← hFker]
      ext b
      rw [Algebra.mem_iInf, mem_setKerSubalgebra_iff]
      simp only [mem_kerSubalgebra_iff, Finset.mem_coe]
      refine ⟨fun hall d hd ↦ ?_, fun hall i ↦ ?_⟩
      · let j : Fin F.card := e.symm ⟨d, hd⟩
        have hj_lt : j.1 < k := j.2.trans_le hFcard
        have hDj : D ⟨j.1, hj_lt⟩ = d := by
          dsimp only [D]
          rw [dite_eq_left_of_eq_true (eq_true j.2)]
          exact congrArg Subtype.val (e.apply_symm_apply ⟨d, hd⟩)
        rw [← hDj]
        exact hall ⟨j.1, hj_lt⟩
      · dsimp only [D]
        split_ifs with h
        · exact hall (e ⟨i.1, h⟩).1 (e ⟨i.1, h⟩).2
        · exact hall d₀ hd₀

end FiniteKernelCutting

/-! ### 4. Kernel transcendence degree of a single nonzero locally nilpotent derivation -/

section LocalizationHelpers

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

private theorem localization_mk'_of_forall_mem_ker (M : Submonoid A) (T : Type*) [CommRing T]
    [Algebra R T] [Algebra A T] [IsScalarTower R A T] [IsLocalization M T]
    (D : Derivation R A A) (hM : ∀ m : M, D m.1 = 0) (a : A) (m : M) :
    D.localization M T (IsLocalization.mk' T a m) = IsLocalization.mk' T (D a) m := by
  rw [D.localization_mk' M T a m, hM m, mul_zero, sub_zero, sq]
  apply (IsLocalization.map_units T (m * m)).mul_left_cancel
  rw [IsLocalization.mk'_spec', Submonoid.coe_mul, map_mul, map_mul, mul_assoc,
    IsLocalization.mk'_spec']

private theorem iterate_localization_mk'_of_forall_mem_ker (M : Submonoid A) (T : Type*)
    [CommRing T] [Algebra R T] [Algebra A T] [IsScalarTower R A T] [IsLocalization M T]
    (D : Derivation R A A) (hM : ∀ m : M, D m.1 = 0) (n : ℕ) (a : A) (m : M) :
    (⇑(D.localization M T))^[n] (IsLocalization.mk' T a m) =
      IsLocalization.mk' T ((⇑D)^[n] a) m := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, localization_mk'_of_forall_mem_ker M T D hM, ih,
      ← Function.iterate_succ_apply]

end LocalizationHelpers

section TrdegLocalizationHelper

universe u v in
private theorem trdeg_localization_eq_sameUniv {K : Type u} {A T : Type v} [Field K] [CommRing A]
    [IsDomain A] [Algebra K A] [CommRing T] [IsDomain T] [Algebra K T] [Algebra A T]
    [IsScalarTower K A T] (M : Submonoid A) [IsLocalization M T]
    (hM : M ≤ nonZeroDivisors A) :
    Algebra.trdeg K T = Algebra.trdeg K A := by
  have hfKA : FaithfulSMul K A :=
    (faithfulSMul_iff_algebraMap_injective K A).mpr (algebraMap K A).injective
  have hfAT : FaithfulSMul A T :=
    (faithfulSMul_iff_algebraMap_injective A T).mpr (IsLocalization.injective T hM)
  have halg : Algebra.IsAlgebraic A T := by
    refine ⟨fun z ↦ ?_⟩
    obtain ⟨⟨a, m⟩, rfl⟩ := IsLocalization.mk'_surjective M z
    refine ⟨Polynomial.C m.1 * Polynomial.X - Polynomial.C a, ?_, ?_⟩
    · intro h0
      have hc1 := congrArg (fun p : A[X] ↦ p.coeff 1) h0
      simp only [coeff_sub, coeff_C_mul, coeff_X_one, mul_one, coeff_C_succ, coeff_zero] at hc1
      rw [sub_zero] at hc1
      exact nonZeroDivisors.ne_zero (hM m.2) hc1
    · simp only [map_sub, map_mul, aeval_C, aeval_X]
      rw [IsLocalization.mk'_spec', sub_self]
  have h0 : Algebra.trdeg A T = 0 := _root_.trdeg_eq_zero
  have hadd := _root_.trdeg_add_eq K A (A := T)
  rw [h0, add_zero] at hadd
  exact hadd.symm

end TrdegLocalizationHelper

section SingleNonzeroLND

variable {K B : Type*} [Field K] [CharZero K] [CommRing B] [IsDomain B] [Algebra K B]

/-- Over a characteristic-zero field `K`, any nonzero locally nilpotent `K`-derivation `D` on an
integral domain `B` satisfies `Algebra.trdeg K D.kerSubalgebra + 1 = Algebra.trdeg K B`. -/
theorem trdeg_kerSubalgebra_add_one_eq_of_ne_zero {D : Derivation K B B}
    (hD : D.IsLocallyNilpotent) (hne : D ≠ 0) :
    Algebra.trdeg K D.kerSubalgebra + 1 = Algebra.trdeg K B := by
  have hpl_not_le : ¬ (D.plinthIdeal ≤ ⊥) :=
    fun hle ↦ hne ((D.plinthIdeal_eq_bot_iff hD).mp (eq_bot_iff.mpr hle))
  obtain ⟨c₀, hc₀_mem, hc₀_not_bot⟩ := Set.not_subset.mp hpl_not_le
  have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ hc₀_not_bot (by simp [h0])
  obtain ⟨g, hg⟩ := (D.mem_plinthIdeal_iff c₀).mp hc₀_mem
  let c : B := c₀.1
  have hc_ne : c ≠ 0 := fun h0 ↦ hc₀_ne (Subtype.ext h0)
  have hc_ker : c ∈ D.kerSubalgebra := c₀.2
  let M : Submonoid B := Submonoid.powers c
  have hM_le : M ≤ nonZeroDivisors B :=
    Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hc_ne)
  have hM_ker : ∀ m : M, m.1 ∈ D.kerSubalgebra := by
    rintro ⟨_, k, rfl⟩
    exact D.kerSubalgebra.pow_mem hc_ker k
  have hM_zero : ∀ m : M, D m.1 = 0 := fun m ↦ (D.mem_kerSubalgebra_iff m.1).mp (hM_ker m)
  let Bc := Localization M
  have hdom : IsDomain Bc := IsLocalization.isDomain_localization hM_le
  have hst : IsScalarTower K B Bc := .of_algebraMap_eq' rfl
  let D' : Derivation K Bc Bc := D.localization M Bc
  have hD'_ln : D'.IsLocallyNilpotent := by
    rw [isLocallyNilpotent_iff]
    intro z
    obtain ⟨⟨b, m⟩, rfl⟩ := IsLocalization.mk'_surjective M z
    obtain ⟨n, hn⟩ := (D.isLocallyNilpotent_iff.mp hD) b
    refine ⟨n, ?_⟩
    rw [iterate_localization_mk'_of_forall_mem_ker M Bc D hM_zero n b m, hn,
      IsLocalization.mk'_zero]
  let cM : M := ⟨c, 1, pow_one c⟩
  have hslice : ∃ s' : Bc, D' s' = 1 := by
    refine ⟨IsLocalization.mk' Bc g cM, ?_⟩
    rw [localization_mk'_of_forall_mem_ker M Bc D hM_zero g cM, hg]
    apply (IsLocalization.map_units Bc cM).mul_left_cancel
    rw [IsLocalization.mk'_spec', mul_one]
  have htr_Bc : Algebra.trdeg K Bc = Algebra.trdeg K B :=
    trdeg_localization_eq_sameUniv (K := K) (A := B) (T := Bc) M hM_le
  let j : D.kerSubalgebra →ₐ[K] D'.kerSubalgebra :=
    { toFun a := ⟨algebraMap B Bc a.1, by
        rw [mem_kerSubalgebra_iff, D.localization_algebraMap M Bc a.1,
          (D.mem_kerSubalgebra_iff a.1).mp a.2, map_zero]⟩
      map_one' := Subtype.ext (map_one (algebraMap B Bc))
      map_mul' x y := Subtype.ext (map_mul (algebraMap B Bc) x.1 y.1)
      map_zero' := Subtype.ext (map_zero (algebraMap B Bc))
      map_add' x y := Subtype.ext (map_add (algebraMap B Bc) x.1 y.1)
      commutes' k := Subtype.ext (IsScalarTower.algebraMap_apply K B Bc k).symm }
  have hj_inj : Function.Injective j := fun x y hxy ↦
    Subtype.ext (IsLocalization.injective Bc hM_le (congrArg Subtype.val hxy))
  let : Algebra D.kerSubalgebra D'.kerSubalgebra := j.toAlgebra
  have hst_ker : IsScalarTower K D.kerSubalgebra D'.kerSubalgebra := .of_algebraMap_eq fun _ ↦ rfl
  have hfK_ker : FaithfulSMul K D.kerSubalgebra :=
    (faithfulSMul_iff_algebraMap_injective K D.kerSubalgebra).mpr
      (algebraMap K D.kerSubalgebra).injective
  have hf_ker : FaithfulSMul D.kerSubalgebra D'.kerSubalgebra :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hj_inj
  have halg_ker : Algebra.IsAlgebraic D.kerSubalgebra D'.kerSubalgebra := by
    refine ⟨fun z ↦ ?_⟩
    obtain ⟨⟨b, m⟩, hbm⟩ := IsLocalization.mk'_surjective M z.1
    dsimp only at hbm
    have hDb : b ∈ D.kerSubalgebra := by
      rw [mem_kerSubalgebra_iff]
      have hz0 : D' (IsLocalization.mk' Bc b m) = 0 := by
        rw [hbm]
        exact (D'.mem_kerSubalgebra_iff z.1).mp z.2
      rw [localization_mk'_of_forall_mem_ker M Bc D hM_zero b m,
        IsLocalization.mk'_eq_zero_iff] at hz0
      obtain ⟨m', hm'⟩ := hz0
      exact (mul_eq_zero.mp hm').resolve_left (nonZeroDivisors.ne_zero (hM_le m'.2))
    let m₀ : D.kerSubalgebra := ⟨m.1, hM_ker m⟩
    let b₀ : D.kerSubalgebra := ⟨b, hDb⟩
    refine ⟨Polynomial.C m₀ * Polynomial.X - Polynomial.C b₀, ?_, ?_⟩
    · intro h0
      have hc1 := congrArg (fun p : (D.kerSubalgebra)[X] ↦ (p.coeff 1).1) h0
      simp only [coeff_sub, coeff_C_mul, coeff_X_one, mul_one, coeff_C_succ, coeff_zero] at hc1
      rw [sub_zero] at hc1
      exact nonZeroDivisors.ne_zero (hM_le m.2) hc1
    · apply Subtype.ext
      simp only [map_sub, map_mul, aeval_C, aeval_X, Subalgebra.coe_sub, Subalgebra.coe_mul,
        ZeroMemClass.coe_zero]
      change algebraMap B Bc m.1 * z.1 - algebraMap B Bc b = 0
      rw [← hbm, IsLocalization.mk'_spec', sub_self]
  have htr_ker : Algebra.trdeg K D'.kerSubalgebra = Algebra.trdeg K D.kerSubalgebra := by
    have h0 : Algebra.trdeg D.kerSubalgebra D'.kerSubalgebra = 0 := _root_.trdeg_eq_zero
    have hadd := _root_.trdeg_add_eq K D.kerSubalgebra (A := D'.kerSubalgebra)
    rw [h0, add_zero] at hadd
    exact hadd.symm
  have hmain := D'.trdeg_kerSubalgebra_add_one_eq hD'_ln hslice
  rwa [htr_ker, htr_Bc] at hmain

/-- Natural-number form of `Derivation.trdeg_kerSubalgebra_add_one_eq_of_ne_zero` when
`Algebra.trdeg K B < ℵ₀`. -/
theorem toNat_trdeg_kerSubalgebra_add_one_eq_of_ne_zero
    (hB : Algebra.trdeg K B < Cardinal.aleph0) {D : Derivation K B B}
    (hD : D.IsLocallyNilpotent) (hne : D ≠ 0) :
    (Algebra.trdeg K D.kerSubalgebra).toNat + 1 = (Algebra.trdeg K B).toNat := by
  have hker_lt : Algebra.trdeg K D.kerSubalgebra < Cardinal.aleph0 :=
    (_root_.trdeg_le_of_injective D.kerSubalgebra.val Subtype.val_injective).trans_lt hB
  obtain ⟨n₁, hn₁⟩ := Cardinal.lt_aleph0.mp hker_lt
  obtain ⟨n₂, hn₂⟩ := Cardinal.lt_aleph0.mp hB
  have hcard := trdeg_kerSubalgebra_add_one_eq_of_ne_zero hD hne
  rw [hn₁, hn₂] at hcard ⊢
  simp only [Cardinal.toNat_natCast]
  exact_mod_cast hcard

end SingleNonzeroLND

end Derivation

/-! ### 5. Localization at $A_0 \setminus \{0\}$ over $\mathrm{Frac}(A_0)$ -/

namespace Subalgebra

section SubalgebraLocalization

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]

/-- Multiplicative submonoid $A_0 \setminus \{0\} \subseteq B$ obtained by mapping the
non-zero-divisors of a subalgebra $A_0 \subseteq B$ into $B$. -/
def nonZeroSubmonoid (A₀ : Subalgebra R B) : Submonoid B :=
  (nonZeroDivisors A₀).map A₀.val

/-- Definitional unfolding of `Subalgebra.nonZeroSubmonoid`. -/
theorem nonZeroSubmonoid_def (A₀ : Subalgebra R B) :
    nonZeroSubmonoid A₀ = (nonZeroDivisors A₀).map A₀.val := by
  rfl

/-- Canonical embedding of `nonZeroDivisors A₀` into `A₀.nonZeroSubmonoid`. -/
def toNonZeroSubmonoid (A₀ : Subalgebra R B) (s : nonZeroDivisors A₀) : nonZeroSubmonoid A₀ :=
  ⟨s.1.1, Submonoid.mem_map.mpr ⟨s.1, s.2, rfl⟩⟩

@[simp]
theorem coe_toNonZeroSubmonoid (A₀ : Subalgebra R B) (s : nonZeroDivisors A₀) :
    (toNonZeroSubmonoid A₀ s : B) = s.1.1 := by
  rfl

/-- Localization $(A_0 \setminus \{0\})^{-1} B$ of $B$ at `A₀.nonZeroSubmonoid`. -/
abbrev LocDomain (A₀ : Subalgebra R B) : Type _ :=
  Localization (nonZeroSubmonoid A₀)

/-- Scalar tower `R → B → A₀.LocDomain`. -/
instance instIsScalarTowerBaseLocDomain (A₀ : Subalgebra R B) :
    IsScalarTower R B (LocDomain A₀) :=
  .of_algebraMap_eq' rfl

/-- Scalar tower `A₀ → B → A₀.LocDomain`. -/
instance instIsScalarTowerSubalgebraLocDomain (A₀ : Subalgebra R B) :
    IsScalarTower A₀ B (LocDomain A₀) :=
  .of_algebraMap_eq' rfl

/-- Canonical ring homomorphism $\mathrm{Frac}(A_0) \to (A_0 \setminus \{0\})^{-1} B$ induced by
`IsLocalization.lift` along $A_0 \hookrightarrow (A_0 \setminus \{0\})^{-1} B$. -/
noncomputable def fractionRingToLoc (A₀ : Subalgebra R B) :
    FractionRing A₀ →+* (LocDomain A₀) :=
  IsLocalization.lift (M := nonZeroDivisors A₀) (g := algebraMap A₀ (LocDomain A₀)) fun y ↦ by
    rw [IsScalarTower.algebraMap_apply A₀ B (LocDomain A₀)]
    exact IsLocalization.map_units (LocDomain A₀) (toNonZeroSubmonoid A₀ y)

/-- Definitional unfolding of `Subalgebra.fractionRingToLoc`. -/
theorem fractionRingToLoc_def (A₀ : Subalgebra R B) :
    fractionRingToLoc A₀ =
      IsLocalization.lift (M := nonZeroDivisors A₀) (g := algebraMap A₀ (LocDomain A₀)) (fun y ↦ by
        rw [IsScalarTower.algebraMap_apply A₀ B (LocDomain A₀)]
        exact IsLocalization.map_units (LocDomain A₀) (toNonZeroSubmonoid A₀ y)) := by
  rfl

/-- Canonical $\mathrm{Frac}(A_0)$-algebra structure on `A₀.LocDomain`. -/
noncomputable instance instAlgebraFractionRingLocDomain (A₀ : Subalgebra R B) :
    Algebra (FractionRing A₀) (LocDomain A₀) :=
  (fractionRingToLoc A₀).toAlgebra

@[simp]
theorem fractionRingToLoc_algebraMap (A₀ : Subalgebra R B) (a : A₀) :
    fractionRingToLoc A₀ (algebraMap A₀ (FractionRing A₀) a) = algebraMap B (LocDomain A₀) a.1 := by
  rw [fractionRingToLoc_def, IsLocalization.lift_eq,
    IsScalarTower.algebraMap_apply A₀ B (LocDomain A₀)]
  rfl

@[simp]
theorem algebraMap_fractionRing_locDomain_algebraMap (A₀ : Subalgebra R B) (a : A₀) :
    algebraMap (FractionRing A₀) (LocDomain A₀) (algebraMap A₀ (FractionRing A₀) a) =
      algebraMap B (LocDomain A₀) a.1 :=
  fractionRingToLoc_algebraMap A₀ a

@[simp]
theorem fractionRingToLoc_mk' (A₀ : Subalgebra R B) (a : A₀) (s : nonZeroDivisors A₀) :
    fractionRingToLoc A₀ (IsLocalization.mk' (FractionRing A₀) a s) =
      IsLocalization.mk' (LocDomain A₀) a.1 (toNonZeroSubmonoid A₀ s) := by
  apply (IsLocalization.map_units (LocDomain A₀) (toNonZeroSubmonoid A₀ s)).mul_left_cancel
  rw [IsLocalization.mk'_spec' (LocDomain A₀) a.1 (toNonZeroSubmonoid A₀ s),
    coe_toNonZeroSubmonoid, ← fractionRingToLoc_algebraMap,
    ← map_mul, IsLocalization.mk'_spec', fractionRingToLoc_algebraMap]

@[simp]
theorem algebraMap_fractionRing_locDomain_mk' (A₀ : Subalgebra R B) (a : A₀)
    (s : nonZeroDivisors A₀) :
    algebraMap (FractionRing A₀) (LocDomain A₀) (IsLocalization.mk' (FractionRing A₀) a s) =
      IsLocalization.mk' (LocDomain A₀) a.1 (toNonZeroSubmonoid A₀ s) :=
  fractionRingToLoc_mk' A₀ a s

/-- Scalar tower `A₀ → FractionRing A₀ → A₀.LocDomain`. -/
instance instIsScalarTowerSubalgebraFractionRingLocDomain (A₀ : Subalgebra R B) :
    IsScalarTower A₀ (FractionRing A₀) (LocDomain A₀) :=
  .of_algebraMap_eq fun a ↦ (fractionRingToLoc_algebraMap A₀ a).symm

/-- Scalar tower `R → FractionRing A₀ → A₀.LocDomain`. -/
instance instIsScalarTowerBaseFractionRingLocDomain (A₀ : Subalgebra R B) :
    IsScalarTower R (FractionRing A₀) (LocDomain A₀) :=
  .of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply R A₀ (FractionRing A₀),
      algebraMap_fractionRing_locDomain_algebraMap]
    rfl

end SubalgebraLocalization

section SubalgebraLocalizationDomain

variable {R B : Type*} [CommRing R] [CommRing B] [IsDomain B] [Algebra R B]

@[simp, grind =]
theorem mem_nonZeroSubmonoid_iff (A₀ : Subalgebra R B) {x : B} :
    x ∈ nonZeroSubmonoid A₀ ↔ x ∈ A₀ ∧ x ≠ 0 := by
  rw [nonZeroSubmonoid_def, Submonoid.mem_map]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a.2, fun h0 ↦ nonZeroDivisors.ne_zero ha (Subtype.ext h0)⟩
  · rintro ⟨hxA, hx0⟩
    exact ⟨⟨x, hxA⟩, mem_nonZeroDivisors_of_ne_zero (fun h0 ↦ hx0 (congrArg Subtype.val h0)), rfl⟩

/-- Every element of `A₀.nonZeroSubmonoid` is a non-zero-divisor in the ambient domain `B`. -/
theorem nonZeroSubmonoid_le_nonZeroDivisors (A₀ : Subalgebra R B) :
    nonZeroSubmonoid A₀ ≤ nonZeroDivisors B :=
  fun _ hx ↦ mem_nonZeroDivisors_of_ne_zero ((mem_nonZeroSubmonoid_iff A₀).mp hx).2

/-- When `B` is an integral domain, `A₀.LocDomain` is an integral domain. -/
instance instIsDomainLocDomain (A₀ : Subalgebra R B) : IsDomain (LocDomain A₀) :=
  IsLocalization.isDomain_localization (nonZeroSubmonoid_le_nonZeroDivisors A₀)

/-- Injectivity of `algebraMap B A₀.LocDomain` when `B` is an integral domain. -/
theorem locDomain_algebraMap_injective (A₀ : Subalgebra R B) :
    Function.Injective (algebraMap B (LocDomain A₀)) :=
  IsLocalization.injective (LocDomain A₀) (nonZeroSubmonoid_le_nonZeroDivisors A₀)

/-- Faithful `B`-scalar action on `A₀.LocDomain` when `B` is an integral domain. -/
instance instFaithfulSMulLocDomain (A₀ : Subalgebra R B) : FaithfulSMul B (LocDomain A₀) :=
  (faithfulSMul_iff_algebraMap_injective B (LocDomain A₀)).mpr (locDomain_algebraMap_injective A₀)

/-- Characteristic zero transfers from an integral domain `B` to `A₀.LocDomain`. -/
instance instCharZeroLocDomainOfDomain [CharZero B] (A₀ : Subalgebra R B) :
    CharZero (LocDomain A₀) :=
  charZero_of_injective_algebraMap (locDomain_algebraMap_injective A₀)

end SubalgebraLocalizationDomain

section SubalgebraLocalizationField

variable {K B : Type*} [Field K] [CommRing B] [IsDomain B] [Algebra K B]

/-- Characteristic zero transfers from a base field `K` to `FractionRing A₀` for any
`A₀ : Subalgebra K B` in a domain `B`. -/
scoped instance instCharZeroFractionRingOfField [CharZero K] (A₀ : Subalgebra K B) :
    CharZero (FractionRing A₀) := by
  have hchar : CharZero B := charZero_of_injective_algebraMap (algebraMap K B).injective
  infer_instance

/-- Characteristic zero transfers from a base field `K` to `A₀.LocDomain` for any
`A₀ : Subalgebra K B` in a domain `B`. -/
instance instCharZeroLocDomainOfField [CharZero K] (A₀ : Subalgebra K B) :
    CharZero (LocDomain A₀) := by
  have hchar : CharZero B := charZero_of_injective_algebraMap (algebraMap K B).injective
  infer_instance

/-- **Transcendence-degree tower identity for subalgebra localization**: for any `K`-subalgebra
`A₀` of an integral domain `B` over a field `K`,
`Algebra.trdeg K A₀ + Algebra.trdeg (FractionRing A₀) (LocDomain A₀) = Algebra.trdeg K B`. -/
theorem trdeg_add_trdeg_locDomain (A₀ : Subalgebra K B) :
    Algebra.trdeg K A₀ + Algebra.trdeg (FractionRing A₀) (LocDomain A₀) = Algebra.trdeg K B := by
  have hfKF : FaithfulSMul K (FractionRing A₀) :=
    (faithfulSMul_iff_algebraMap_injective K (FractionRing A₀)).mpr
      (algebraMap K (FractionRing A₀)).injective
  have hfFL : FaithfulSMul (FractionRing A₀) (LocDomain A₀) :=
    (faithfulSMul_iff_algebraMap_injective (FractionRing A₀) (LocDomain A₀)).mpr
      (algebraMap (FractionRing A₀) (LocDomain A₀)).injective
  have htower :
      Algebra.trdeg K (FractionRing A₀) + Algebra.trdeg (FractionRing A₀) (LocDomain A₀) =
        Algebra.trdeg K (LocDomain A₀) :=
    _root_.trdeg_add_eq K (FractionRing A₀) (A := LocDomain A₀)
  have htr_F : Algebra.trdeg K (FractionRing A₀) = Algebra.trdeg K A₀ :=
    Derivation.trdeg_localization_eq_sameUniv (K := K) (A := A₀) (T := FractionRing A₀)
      (nonZeroDivisors A₀) le_rfl
  have htr_L : Algebra.trdeg K (LocDomain A₀) = Algebra.trdeg K B :=
    Derivation.trdeg_localization_eq_sameUniv (K := K) (A := B) (T := LocDomain A₀)
      (nonZeroSubmonoid A₀) (nonZeroSubmonoid_le_nonZeroDivisors A₀)
  rwa [htr_F, htr_L] at htower

/-- Localizing `B` at `A₀ \ {0}` over `FractionRing A₀` does not increase transcendence degree. -/
theorem trdeg_locDomain_le (A₀ : Subalgebra K B) :
    Algebra.trdeg (FractionRing A₀) (LocDomain A₀) ≤ Algebra.trdeg K B := by
  rw [← trdeg_add_trdeg_locDomain A₀]
  exact le_add_self

/-- Finiteness of transcendence degree transfers from `B` over `K` to `A₀.LocDomain` over
`FractionRing A₀`. -/
theorem trdeg_locDomain_lt_aleph0 (A₀ : Subalgebra K B)
    (hB : Algebra.trdeg K B < Cardinal.aleph0) :
    Algebra.trdeg (FractionRing A₀) (LocDomain A₀) < Cardinal.aleph0 :=
  (trdeg_locDomain_le A₀).trans_lt hB

/-- Natural-number form of `Subalgebra.trdeg_add_trdeg_locDomain` when `Algebra.trdeg K B < ℵ₀`. -/
theorem toNat_trdeg_add_toNat_trdeg_locDomain (A₀ : Subalgebra K B)
    (hB : Algebra.trdeg K B < Cardinal.aleph0) :
    (Algebra.trdeg K A₀).toNat + (Algebra.trdeg (FractionRing A₀) (LocDomain A₀)).toNat =
      (Algebra.trdeg K B).toNat := by
  have hA₀ : Algebra.trdeg K A₀ < Cardinal.aleph0 :=
    (_root_.trdeg_le_of_injective A₀.val Subtype.val_injective).trans_lt hB
  have hLoc : Algebra.trdeg (FractionRing A₀) (LocDomain A₀) < Cardinal.aleph0 :=
    trdeg_locDomain_lt_aleph0 A₀ hB
  obtain ⟨n₁, hn₁⟩ := Cardinal.lt_aleph0.mp hA₀
  obtain ⟨n₂, hn₂⟩ := Cardinal.lt_aleph0.mp hLoc
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hB
  have hcard := trdeg_add_trdeg_locDomain A₀
  rw [hn₁, hn₂, hn] at hcard ⊢
  simp only [Cardinal.toNat_natCast]
  exact_mod_cast hcard

/-- If `0 < Algebra.trdeg K A₀` and `Algebra.trdeg K B < ℵ₀`, then `A₀.LocDomain` has strictly
smaller transcendence degree over `FractionRing A₀` than `B` over `K`. -/
theorem toNat_trdeg_locDomain_lt_of_pos (A₀ : Subalgebra K B)
    (hB : Algebra.trdeg K B < Cardinal.aleph0) (hA₀_pos : 0 < Algebra.trdeg K A₀) :
    (Algebra.trdeg (FractionRing A₀) (LocDomain A₀)).toNat < (Algebra.trdeg K B).toNat := by
  have hA₀ : Algebra.trdeg K A₀ < Cardinal.aleph0 :=
    (_root_.trdeg_le_of_injective A₀.val Subtype.val_injective).trans_lt hB
  obtain ⟨n₁, hn₁⟩ := Cardinal.lt_aleph0.mp hA₀
  have hn₁_pos : 0 < n₁ := by
    rw [hn₁] at hA₀_pos
    exact_mod_cast hA₀_pos
  have hsum := toNat_trdeg_add_toNat_trdeg_locDomain A₀ hB
  rw [hn₁, Cardinal.toNat_natCast] at hsum
  omega

end SubalgebraLocalizationField

end Subalgebra

/-! ### 6. Extension of derivations to $(A_0 \setminus \{0\})^{-1} B$ over $\mathrm{Frac}(A_0)$ -/

namespace Derivation

open _root_.Derivation
open scoped _root_.Papers.arxiv_2002_02745.Subalgebra

section LocalizeSubalgebra

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]

private def toSubalgebraDerivation (D : Derivation R B B) (A₀ : Subalgebra R B)
    (hD : A₀ ≤ D.kerSubalgebra) : Derivation A₀ B B where
  toLinearMap :=
    { toFun := D
      map_add' := map_add D
      map_smul' := fun a b ↦ D.map_mul_of_mem_kerSubalgebra_left (hD a.2) b }
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' := D.leibniz

/-- Extension of an `R`-derivation `D : B → B` vanishing on `A₀ : Subalgebra R B` to a
`(FractionRing A₀)`-derivation of `(Subalgebra.LocDomain A₀)`. -/
noncomputable def localizeSubalgebra (D : Derivation R B B) (A₀ : Subalgebra R B)
    (hD : A₀ ≤ D.kerSubalgebra) :
    Derivation (FractionRing A₀) (Subalgebra.LocDomain A₀) (Subalgebra.LocDomain A₀) :=
  let D₀ : Derivation A₀ (Subalgebra.LocDomain A₀) (Subalgebra.LocDomain A₀) :=
    (toSubalgebraDerivation D A₀ hD).localization
      (Subalgebra.nonZeroSubmonoid A₀) (Subalgebra.LocDomain A₀)
  { toLinearMap :=
      { toFun := D₀
        map_add' := map_add D₀
        map_smul' := fun q x ↦ by
          obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A₀) q
          dsimp only
          have hq_zero :
              D₀ (algebraMap (FractionRing A₀) (Subalgebra.LocDomain A₀)
                (IsLocalization.mk' (FractionRing A₀) a s)) = 0 := by
            apply (IsLocalization.map_units (Subalgebra.LocDomain A₀)
              (Subalgebra.toNonZeroSubmonoid A₀ s)).mul_left_cancel
            rw [mul_zero]
            have hmul :
                algebraMap B (Subalgebra.LocDomain A₀) ((Subalgebra.toNonZeroSubmonoid A₀ s) : B) *
                    D₀ (algebraMap (FractionRing A₀) (Subalgebra.LocDomain A₀)
                      (IsLocalization.mk' (FractionRing A₀) a s)) =
                  D₀ (s.1 • algebraMap (FractionRing A₀) (Subalgebra.LocDomain A₀)
                    (IsLocalization.mk' (FractionRing A₀) a s)) := by
              rw [D₀.map_smul, Algebra.smul_def,
                IsScalarTower.algebraMap_apply A₀ B (Subalgebra.LocDomain A₀)]
              rfl
            rw [hmul, Algebra.smul_def,
              IsScalarTower.algebraMap_apply A₀ (FractionRing A₀) (Subalgebra.LocDomain A₀) s.1,
              ← map_mul, IsLocalization.mk'_spec',
              ← IsScalarTower.algebraMap_apply A₀ (FractionRing A₀) (Subalgebra.LocDomain A₀) a]
            exact D₀.map_algebraMap a
          rw [Algebra.smul_def, D₀.leibniz, hq_zero, smul_zero, add_zero,
            RingHom.id_apply, smul_eq_mul, Algebra.smul_def] }
    map_one_eq_zero' := D₀.map_one_eq_zero
    leibniz' := D₀.leibniz }

@[simp, grind =]
theorem localizeSubalgebra_algebraMap (D : Derivation R B B) (A₀ : Subalgebra R B)
    (hD : A₀ ≤ D.kerSubalgebra) (b : B) :
    localizeSubalgebra D A₀ hD (algebraMap B (Subalgebra.LocDomain A₀) b) =
      algebraMap B (Subalgebra.LocDomain A₀) (D b) := by
  change (toSubalgebraDerivation D A₀ hD).localization
      (Subalgebra.nonZeroSubmonoid A₀) (Subalgebra.LocDomain A₀)
    (algebraMap B (Subalgebra.LocDomain A₀) b) = algebraMap B (Subalgebra.LocDomain A₀) (D b)
  exact (toSubalgebraDerivation D A₀ hD).localization_algebraMap
    (Subalgebra.nonZeroSubmonoid A₀) (Subalgebra.LocDomain A₀) b

/-- Uniqueness of `Derivation.localizeSubalgebra`: any `(FractionRing A₀)`-derivation `E` on
`Subalgebra.LocDomain A₀` satisfying `E (algebraMap B _ b) = algebraMap B _ (D b)` equals
`localizeSubalgebra D A₀ hD`. -/
theorem localizeSubalgebra_unique (D : Derivation R B B) (A₀ : Subalgebra R B)
    (hD : A₀ ≤ D.kerSubalgebra)
    {E : Derivation (FractionRing A₀) (Subalgebra.LocDomain A₀) (Subalgebra.LocDomain A₀)}
    (hE : ∀ b : B, E (algebraMap B (Subalgebra.LocDomain A₀) b) =
      algebraMap B (Subalgebra.LocDomain A₀) (D b)) :
    E = localizeSubalgebra D A₀ hD :=
  Derivation.coe_injective <|
    IsLocalization.eq_of_leibniz (Subalgebra.nonZeroSubmonoid A₀) E.leibniz
      (localizeSubalgebra D A₀ hD).leibniz fun b ↦
        (hE b).trans (localizeSubalgebra_algebraMap D A₀ hD b).symm

@[simp, grind =]
theorem localizeSubalgebra_mk' (D : Derivation R B B) (A₀ : Subalgebra R B)
    (hD : A₀ ≤ D.kerSubalgebra) (b : B) (s : Subalgebra.nonZeroSubmonoid A₀) :
    localizeSubalgebra D A₀ hD (IsLocalization.mk' (Subalgebra.LocDomain A₀) b s) =
      IsLocalization.mk' (Subalgebra.LocDomain A₀) (D b) s := by
  have hs_zero : ∀ m : Subalgebra.nonZeroSubmonoid A₀,
      (toSubalgebraDerivation D A₀ hD) m.1 = 0 := by
    rintro ⟨_, hmem⟩
    rw [Subalgebra.nonZeroSubmonoid_def A₀, Submonoid.mem_map] at hmem
    obtain ⟨a, _, rfl⟩ := hmem
    exact (D.mem_kerSubalgebra_iff a.1).mp (hD a.2)
  exact localization_mk'_of_forall_mem_ker
    (Subalgebra.nonZeroSubmonoid A₀) (Subalgebra.LocDomain A₀)
    (toSubalgebraDerivation D A₀ hD) hs_zero b s

/-- Iterates of `D.localizeSubalgebra A₀ hD` commute with `algebraMap B A₀.LocDomain`. -/
theorem iterate_localizeSubalgebra_algebraMap (D : Derivation R B B) (A₀ : Subalgebra R B)
    (hD : A₀ ≤ D.kerSubalgebra) (n : ℕ) (b : B) :
    (⇑(localizeSubalgebra D A₀ hD))^[n] (algebraMap B (Subalgebra.LocDomain A₀) b) =
      algebraMap B (Subalgebra.LocDomain A₀) ((⇑D)^[n] b) := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, localizeSubalgebra_algebraMap, ih,
      ← Function.iterate_succ_apply]

/-- Iterates of `D.localizeSubalgebra A₀ hD` act on fractions `b / s` in the numerators. -/
theorem iterate_localizeSubalgebra_mk' (D : Derivation R B B) (A₀ : Subalgebra R B)
    (hD : A₀ ≤ D.kerSubalgebra) (n : ℕ) (b : B) (s : (Subalgebra.nonZeroSubmonoid A₀)) :
    (⇑(localizeSubalgebra D A₀ hD))^[n] (IsLocalization.mk' (Subalgebra.LocDomain A₀) b s) =
      IsLocalization.mk' (Subalgebra.LocDomain A₀) ((⇑D)^[n] b) s := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, localizeSubalgebra_mk', ih, ← Function.iterate_succ_apply]

@[simp]
theorem localizeSubalgebra_zero (A₀ : Subalgebra R B)
    (h₀ : A₀ ≤ (0 : Derivation R B B).kerSubalgebra) :
    localizeSubalgebra (0 : Derivation R B B) A₀ h₀ = 0 :=
  (localizeSubalgebra_unique (0 : Derivation R B B) A₀ h₀ fun _ ↦ by simp).symm

@[simp]
theorem localizeSubalgebra_add {D₁ D₂ : Derivation R B B} (A₀ : Subalgebra R B)
    (h₁ : A₀ ≤ D₁.kerSubalgebra) (h₂ : A₀ ≤ D₂.kerSubalgebra)
    (h₁₂ : A₀ ≤ (D₁ + D₂).kerSubalgebra) :
    localizeSubalgebra (D₁ + D₂) A₀ h₁₂ =
      localizeSubalgebra D₁ A₀ h₁ + localizeSubalgebra D₂ A₀ h₂ :=
  (localizeSubalgebra_unique (D₁ + D₂) A₀ h₁₂ fun b ↦ by simp [map_add]).symm

@[simp]
theorem localizeSubalgebra_neg {D : Derivation R B B} (A₀ : Subalgebra R B)
    (hD : A₀ ≤ D.kerSubalgebra) (hneg : A₀ ≤ (-D).kerSubalgebra) :
    localizeSubalgebra (-D) A₀ hneg = -localizeSubalgebra D A₀ hD :=
  (localizeSubalgebra_unique (-D) A₀ hneg fun b ↦ by simp [map_neg]).symm

@[simp]
theorem localizeSubalgebra_sub {D₁ D₂ : Derivation R B B} (A₀ : Subalgebra R B)
    (h₁ : A₀ ≤ D₁.kerSubalgebra) (h₂ : A₀ ≤ D₂.kerSubalgebra)
    (h₁₂ : A₀ ≤ (D₁ - D₂).kerSubalgebra) :
    localizeSubalgebra (D₁ - D₂) A₀ h₁₂ =
      localizeSubalgebra D₁ A₀ h₁ - localizeSubalgebra D₂ A₀ h₂ :=
  (localizeSubalgebra_unique (D₁ - D₂) A₀ h₁₂ fun b ↦ by simp [map_sub]).symm

/-- Scaling `D` by `a ∈ A₀` scales `D.localizeSubalgebra A₀ hD` by
`algebraMap A₀ (FractionRing A₀) a`. -/
@[simp]
theorem localizeSubalgebra_smul_of_mem {D : Derivation R B B} (A₀ : Subalgebra R B)
    (a : A₀) (hD : A₀ ≤ D.kerSubalgebra) (haD : A₀ ≤ (a.1 • D).kerSubalgebra) :
    localizeSubalgebra (a.1 • D) A₀ haD =
      algebraMap A₀ (FractionRing A₀) a • localizeSubalgebra D A₀ hD :=
  (localizeSubalgebra_unique (a.1 • D) A₀ haD fun b ↦ by
    simp only [_root_.smul_apply, localizeSubalgebra_algebraMap, Algebra.smul_def, map_mul,
      Subalgebra.algebraMap_fractionRing_locDomain_algebraMap A₀, Algebra.algebraMap_self,
      RingHom.id_apply]).symm

/-- `Derivation.localizeSubalgebra` preserves commutator Lie brackets. -/
theorem localizeSubalgebra_lie {D₁ D₂ : Derivation R B B} (A₀ : Subalgebra R B)
    (h₁ : A₀ ≤ D₁.kerSubalgebra) (h₂ : A₀ ≤ D₂.kerSubalgebra)
    (h₁₂ : A₀ ≤ ⁅D₁, D₂⁆.kerSubalgebra) :
    localizeSubalgebra ⁅D₁, D₂⁆ A₀ h₁₂ =
      ⁅localizeSubalgebra D₁ A₀ h₁, localizeSubalgebra D₂ A₀ h₂⁆ :=
  (localizeSubalgebra_unique ⁅D₁, D₂⁆ A₀ h₁₂ fun b ↦ by
    simp [Derivation.commutator_apply, map_sub]).symm

end LocalizeSubalgebra

section LocalizeSubalgebraDomain

variable {R B : Type*} [CommRing R] [CommRing B] [IsDomain B] [Algebra R B]

/-- Localizing a derivation vanishing on `A₀` preserves and reflects `IsLocallyNilpotent`. -/
theorem isLocallyNilpotent_localizeSubalgebra_iff (D : Derivation R B B) (A₀ : Subalgebra R B)
    (hD : A₀ ≤ D.kerSubalgebra) :
    (localizeSubalgebra D A₀ hD).IsLocallyNilpotent ↔ D.IsLocallyNilpotent := by
  simp only [isLocallyNilpotent_iff]
  refine ⟨fun h b ↦ ?_, fun h z ↦ ?_⟩
  · obtain ⟨n, hn⟩ := h (algebraMap B (Subalgebra.LocDomain A₀) b)
    rw [iterate_localizeSubalgebra_algebraMap] at hn
    exact ⟨n, Subalgebra.locDomain_algebraMap_injective A₀ (hn.trans (map_zero _).symm)⟩
  · obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Subalgebra.nonZeroSubmonoid A₀) z
    obtain ⟨n, hn⟩ := h b
    exact ⟨n, by rw [iterate_localizeSubalgebra_mk', hn, IsLocalization.mk'_zero]⟩

/-- Injectivity of `Derivation.localizeSubalgebra` on an integral domain. -/
@[simp]
theorem localizeSubalgebra_eq_iff {D₁ D₂ : Derivation R B B} (A₀ : Subalgebra R B)
    (h₁ : A₀ ≤ D₁.kerSubalgebra) (h₂ : A₀ ≤ D₂.kerSubalgebra) :
    localizeSubalgebra D₁ A₀ h₁ = localizeSubalgebra D₂ A₀ h₂ ↔ D₁ = D₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  ext b
  apply Subalgebra.locDomain_algebraMap_injective A₀
  rw [← localizeSubalgebra_algebraMap D₁ A₀ h₁ b, h, localizeSubalgebra_algebraMap D₂ A₀ h₂ b]

@[simp]
theorem localizeSubalgebra_eq_zero_iff (D : Derivation R B B) (A₀ : Subalgebra R B)
    (hD : A₀ ≤ D.kerSubalgebra) :
    localizeSubalgebra D A₀ hD = 0 ↔ D = 0 := by
  have h₀ : A₀ ≤ (0 : Derivation R B B).kerSubalgebra := by simp
  rw [← localizeSubalgebra_zero A₀ h₀, localizeSubalgebra_eq_iff]

/-- A fraction `b / s` in `A₀.LocDomain` lies in the kernel of `D.localizeSubalgebra A₀ hD` if and
only if `b` lies in `D.kerSubalgebra`. -/
theorem mem_kerSubalgebra_localizeSubalgebra_mk'_iff (D : Derivation R B B) (A₀ : Subalgebra R B)
    (hD : A₀ ≤ D.kerSubalgebra) (b : B) (s : (Subalgebra.nonZeroSubmonoid A₀)) :
    IsLocalization.mk' (Subalgebra.LocDomain A₀) b s ∈ (localizeSubalgebra D A₀ hD).kerSubalgebra ↔
      b ∈ D.kerSubalgebra := by
  rw [mem_kerSubalgebra_iff, mem_kerSubalgebra_iff, localizeSubalgebra_mk',
    IsLocalization.mk'_eq_zero_iff]
  refine ⟨fun ⟨m, hm⟩ ↦
    (mul_eq_zero.mp hm).resolve_left
      (nonZeroDivisors.ne_zero (Subalgebra.nonZeroSubmonoid_le_nonZeroDivisors A₀ m.2)),
    fun hb ↦ ⟨1, by simp [hb]⟩⟩

/-- When `A₀ = setKerSubalgebra S`, localizing `S` at `A₀ \ {0}` produces a family of
`(FractionRing A₀)`-derivations on `(Subalgebra.LocDomain A₀)` whose joint kernel subalgebra is `⊥`
(i.e. `FractionRing A₀`). -/
theorem setKerSubalgebra_localizeSubalgebra_eq_bot (S : Set (Derivation R B B))
    (A₀ : Subalgebra R B) (hA₀_eq : A₀ = setKerSubalgebra S)
    (hA₀ : ∀ D ∈ S, A₀ ≤ D.kerSubalgebra) :
    setKerSubalgebra
        {localizeSubalgebra D A₀ (hA₀ D hD) | (D : Derivation R B B) (hD : D ∈ S)} = ⊥ := by
  rw [setKerSubalgebra_eq_bot_iff]
  intro z hz
  obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Subalgebra.nonZeroSubmonoid A₀) z
  have hb_ker : b ∈ A₀ := by
    rw [hA₀_eq, mem_setKerSubalgebra_iff]
    intro D hD
    have hzD :
        IsLocalization.mk' (Subalgebra.LocDomain A₀) b s ∈
          (localizeSubalgebra D A₀ (hA₀ D hD)).kerSubalgebra := by
      rw [mem_kerSubalgebra_iff]
      exact hz _ ⟨D, hD, rfl⟩
    exact (D.mem_kerSubalgebra_iff b).mp
      ((mem_kerSubalgebra_localizeSubalgebra_mk'_iff D A₀ (hA₀ D hD) b s).mp hzD)
  obtain ⟨hsA, hs0⟩ := (Subalgebra.mem_nonZeroSubmonoid_iff A₀).mp s.2
  let s₀ : nonZeroDivisors A₀ :=
    ⟨⟨s.1, hsA⟩, mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hs0 (congrArg Subtype.val h0)⟩
  refine ⟨IsLocalization.mk' (FractionRing A₀) ⟨b, hb_ker⟩ s₀, ?_⟩
  rw [Subalgebra.algebraMap_fractionRing_locDomain_mk' A₀]
  rfl

end LocalizeSubalgebraDomain

end Derivation

/-! ### 7. Same-universe base-field reduction via `⊥ : Subalgebra K B` -/

namespace Subalgebra

section BotField

variable {K : Type*} {B : Type*} [Field K] [CommRing B] [Nontrivial B] [Algebra K B]

/-- Canonical `K`-algebra isomorphism `↥(⊥ : Subalgebra K B) ≃ₐ[K] K`. -/
noncomputable def botAlgEquiv : ↥(⊥ : Subalgebra K B) ≃ₐ[K] K :=
  Algebra.botEquivOfInjective (algebraMap K B).injective

@[simp]
theorem botAlgEquiv_symm_apply (k : K) :
    (botAlgEquiv (K := K) (B := B)).symm k = algebraMap K ↥(⊥ : Subalgebra K B) k := by
  rfl

/-- Coercing `(Subalgebra.botAlgEquiv).symm k` to `B` recovers `algebraMap K B k`. -/
theorem coe_botAlgEquiv_symm_apply (k : K) :
    ((botAlgEquiv (K := K) (B := B)).symm k : B) = algebraMap K B k := by
  rfl

/-- `↥(⊥ : Subalgebra K B)` is a field in the universe of `B`, sharing its `CommRing` instance
definitionally with `Subalgebra.toCommRing`. -/
noncomputable scoped instance instFieldBot : Field ↥(⊥ : Subalgebra K B) :=
  let e : ↥(⊥ : Subalgebra K B) ≃+* K := (botAlgEquiv (K := K) (B := B)).toRingEquiv
  { (inferInstance : CommRing ↥(⊥ : Subalgebra K B)),
    (inferInstance : Nontrivial ↥(⊥ : Subalgebra K B)) with
    inv x := e.symm (e x)⁻¹
    mul_inv_cancel x hx := by
      apply e.injective
      rw [map_mul, e.apply_symm_apply, map_one]
      exact mul_inv_cancel₀ fun h0 ↦ hx (e.injective (h0.trans (map_zero e).symm))
    inv_zero := by rw [map_zero, inv_zero, map_zero]
    nnqsmul := _
    nnqsmul_def := fun _ _ ↦ rfl
    qsmul := _
    qsmul_def := fun _ _ ↦ rfl }

/-- Characteristic zero transfers from a base field `K` to `↥(⊥ : Subalgebra K B)` when `B` is
nontrivial. -/
scoped instance instCharZeroBot [CharZero K] : CharZero ↥(⊥ : Subalgebra K B) :=
  charZero_of_injective_algebraMap (algebraMap K ↥(⊥ : Subalgebra K B)).injective

end BotField

section AdjoinBot

variable {R B : Type*} [CommSemiring R] [CommSemiring B] [Algebra R B]

/-- Adjoining a subset `s ⊆ B` over `↥(⊥ : Subalgebra R B)` has the same underlying carrier set
as adjoining `s` over `R`. -/
@[simp]
theorem coe_adjoin_bot (s : Set B) :
    (Algebra.adjoin ↥(⊥ : Subalgebra R B) s : Set B) = (Algebra.adjoin R s : Set B) := by
  ext x
  simp only [SetLike.mem_coe]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · induction hx using Algebra.adjoin_induction with
    | mem b hb => exact Algebra.subset_adjoin hb
    | algebraMap a =>
      obtain ⟨r, hr⟩ := Algebra.mem_bot.mp a.2
      change a.1 ∈ Algebra.adjoin R s
      rw [← hr]
      exact Subalgebra.algebraMap_mem _ r
    | add y z _ _ hy hz => exact Subalgebra.add_mem _ hy hz
    | mul y z _ _ hy hz => exact Subalgebra.mul_mem _ hy hz
  · induction hx using Algebra.adjoin_induction with
    | mem b hb => exact Algebra.subset_adjoin hb
    | algebraMap r =>
      exact Subalgebra.algebraMap_mem (Algebra.adjoin ↥(⊥ : Subalgebra R B) s)
        (algebraMap R ↥(⊥ : Subalgebra R B) r)
    | add y z _ _ hy hz => exact Subalgebra.add_mem _ hy hz
    | mul y z _ _ hy hz => exact Subalgebra.mul_mem _ hy hz

end AdjoinBot

end Subalgebra

namespace Algebra

open scoped _root_.Papers.arxiv_2002_02745.Subalgebra

/-- Replacing a base field `K` by `↥(⊥ : Subalgebra K B)` preserves `Algebra.trdeg` in the
universe of `B`. -/
theorem trdeg_bot_subalgebra {K : Type*} {B : Type*} [Field K] [CommRing B] [Nontrivial B]
    [Algebra K B] :
    Algebra.trdeg ↥(⊥ : Subalgebra K B) B = Algebra.trdeg K B := by
  have hiff : ∀ s : Set B,
      AlgebraicIndepOn ↥(⊥ : Subalgebra K B) _root_.id s ↔ AlgebraicIndepOn K _root_.id s := by
    intro s
    exact algebraicIndependent_ringHom_iff_of_comp_eq
      (Subalgebra.botAlgEquiv (K := K) (B := B)).symm.toRingEquiv
      (RingHom.id B) Function.injective_id (by ext; rfl)
  let e : {s : Set B // AlgebraicIndepOn ↥(⊥ : Subalgebra K B) _root_.id s} ≃
      {s : Set B // AlgebraicIndepOn K _root_.id s} :=
    { toFun x := ⟨x.1, (hiff x.1).mp x.2⟩
      invFun y := ⟨y.1, (hiff y.1).mpr y.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  exact e.iSup_congr fun _ ↦ rfl

end Algebra

namespace Derivation

open _root_.Derivation
open scoped _root_.Papers.arxiv_2002_02745.Subalgebra

section BotScalarsEquiv

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]

/-- Any `A₀`-derivation of `B` for `A₀ : Subalgebra R B` forms a Lie algebra over `R`. -/
scoped instance instLieAlgebraOfSubalgebra (A₀ : Subalgebra R B) :
    LieAlgebra R (Derivation A₀ B B) :=
  { (inferInstance : Module R (Derivation A₀ B B)) with
    lie_smul := fun r D₁ D₂ ↦ by
      ext b
      simp only [commutator_apply, _root_.smul_apply]
      have hr : r • D₂ b = algebraMap R A₀ r • D₂ b :=
        (IsScalarTower.algebraMap_smul A₀ r (D₂ b)).symm
      rw [hr, D₁.map_smul, IsScalarTower.algebraMap_smul A₀ r (D₁ (D₂ b)), smul_sub] }

variable (R B) in
/-- Canonical `R`-Lie algebra isomorphism between `Derivation R B B` and
`Derivation ↥(⊥ : Subalgebra R B) B B`, acting as the identity on underlying functions `B → B`. -/
def botScalarsEquiv :
    Derivation R B B ≃ₗ⁅R⁆ Derivation ↥(⊥ : Subalgebra R B) B B where
  toFun D :=
    { toLinearMap :=
        { toFun := D
          map_add' := map_add D
          map_smul' := fun a b ↦ by
            obtain ⟨r, hr⟩ := Algebra.mem_bot.mp a.2
            have ha0 : a.1 ∈ D.kerSubalgebra := by
              rw [mem_kerSubalgebra_iff, ← hr]
              exact D.map_algebraMap r
            exact D.map_mul_of_mem_kerSubalgebra_left ha0 b }
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := D.leibniz }
  invFun E := E.restrictScalars R
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  map_lie' {_ _} := by ext; rfl

@[simp, grind =]
theorem botScalarsEquiv_apply (D : Derivation R B B) (b : B) :
    botScalarsEquiv R B D b = D b := by
  rfl

@[simp, grind =]
theorem botScalarsEquiv_symm_apply (E : Derivation ↥(⊥ : Subalgebra R B) B B) (b : B) :
    (botScalarsEquiv R B).symm E b = E b := by
  rfl

@[simp]
theorem coe_botScalarsEquiv (D : Derivation R B B) :
    ⇑(botScalarsEquiv R B D) = ⇑D := by
  rfl

@[simp]
theorem coe_botScalarsEquiv_symm (E : Derivation ↥(⊥ : Subalgebra R B) B B) :
    ⇑((botScalarsEquiv R B).symm E) = ⇑E := by
  rfl

/-- Restricting scalars to `⊥ : Subalgebra R B` preserves and reflects `IsLocallyNilpotent`. -/
theorem isLocallyNilpotent_botScalarsEquiv_iff (D : Derivation R B B) :
    (botScalarsEquiv R B D).IsLocallyNilpotent ↔ D.IsLocallyNilpotent := by
  simp only [isLocallyNilpotent_iff, coe_botScalarsEquiv]

@[simp]
theorem coe_kerSubalgebra_botScalarsEquiv (D : Derivation R B B) :
    ((botScalarsEquiv R B D).kerSubalgebra : Set B) = (D.kerSubalgebra : Set B) := by
  ext b
  simp

@[simp]
theorem coe_setKerSubalgebra_image_botScalarsEquiv (S : Set (Derivation R B B)) :
    (setKerSubalgebra (botScalarsEquiv R B '' S) : Set B) =
      (setKerSubalgebra S : Set B) := by
  ext b
  simp

@[simp]
theorem setKerSubalgebra_image_botScalarsEquiv_eq_bot_iff (S : Set (Derivation R B B)) :
    setKerSubalgebra (botScalarsEquiv R B '' S) = ⊥ ↔
      setKerSubalgebra S = ⊥ := by
  simp only [setKerSubalgebra_eq_bot_iff, Set.forall_mem_image, botScalarsEquiv_apply]
  refine ⟨fun h b hb ↦ ?_, fun h b hb ↦ ?_⟩
  · obtain ⟨a, ha⟩ := h b hb
    obtain ⟨r, hr⟩ := Algebra.mem_bot.mp a.2
    exact ⟨r, hr.trans ha⟩
  · obtain ⟨r, hr⟩ := h b hb
    exact ⟨algebraMap R ↥(⊥ : Subalgebra R B) r, hr⟩

end BotScalarsEquiv

end Derivation

namespace LieSubalgebra

open scoped _root_.Papers.arxiv_2002_02745.Subalgebra _root_.Papers.arxiv_2002_02745.Derivation

/-- Transport a Lie subalgebra `L` of `Derivation R B B` across `Derivation.botScalarsEquiv` to a
Lie subalgebra over `↥(⊥ : Subalgebra R B)` of `Derivation ↥(⊥ : Subalgebra R B) B B`. -/
def mapBotScalars {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (L : LieSubalgebra R (Derivation R B B)) :
    LieSubalgebra ↥(⊥ : Subalgebra R B) (Derivation ↥(⊥ : Subalgebra R B) B B) where
  carrier := Derivation.botScalarsEquiv R B '' (L : Set (Derivation R B B))
  add_mem' := by
    rintro _ _ ⟨D₁, h₁, rfl⟩ ⟨D₂, h₂, rfl⟩
    exact ⟨D₁ + D₂, L.add_mem h₁ h₂, map_add _ _ _⟩
  zero_mem' := ⟨0, L.zero_mem, map_zero _⟩
  smul_mem' := by
    rintro a _ ⟨D, hD, rfl⟩
    obtain ⟨r, hr⟩ := Algebra.mem_bot.mp a.2
    refine ⟨r • D, L.smul_mem r hD, ?_⟩
    ext b
    simp only [_root_.smul_apply, Derivation.botScalarsEquiv_apply]
    change r • D b = a.1 • D b
    rw [← hr, IsScalarTower.algebraMap_smul]
  lie_mem' := by
    rintro _ _ ⟨D₁, h₁, rfl⟩ ⟨D₂, h₂, rfl⟩
    exact ⟨⁅D₁, D₂⁆, L.lie_mem h₁ h₂, by ext; rfl⟩

@[simp]
theorem coe_mapBotScalars {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (L : LieSubalgebra R (Derivation R B B)) :
    (mapBotScalars L : Set (Derivation ↥(⊥ : Subalgebra R B) B B)) =
      Derivation.botScalarsEquiv R B '' (L : Set (Derivation R B B)) := by
  rfl

@[simp, grind =]
theorem mem_mapBotScalars_iff {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (L : LieSubalgebra R (Derivation R B B))
    (E : Derivation ↥(⊥ : Subalgebra R B) B B) :
    E ∈ mapBotScalars L ↔ (Derivation.botScalarsEquiv R B).symm E ∈ L := by
  rw [← SetLike.mem_coe, coe_mapBotScalars]
  refine ⟨?_, fun h ↦ ⟨(Derivation.botScalarsEquiv R B).symm E, h,
    (Derivation.botScalarsEquiv R B).apply_symm_apply E⟩⟩
  rintro ⟨D, hD, rfl⟩
  rwa [(Derivation.botScalarsEquiv R B).symm_apply_apply]

end LieSubalgebra

end Papers.arxiv_2002_02745
