module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Xiong, "A short proof of Spectral
   Sequences of Filtered Complexes", arXiv:2002.06394 (v1), https://arxiv.org/abs/2002.06394v1.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Order.Directed
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Order.ModularLattice

/-!
# Modular Lattice Identities and Functorial Zassenhaus Butterfly Lemma

This module formalizes Sections 1, 2, and 6 of Rui Xiong, *A short proof of Spectral Sequences
of Filtered Complexes* (`arXiv:2002.06394v1`).

## Main declarations

- `modular_law`: the modular identity `(A ⊔ B) ⊓ C = A ⊔ (B ⊓ C)` for `A ≤ C`.
- `iSup_sup_inf_of_directed`, `iInf_sup_inf_of_exists_eq_iInf`: exchange of directed suprema
  and bounded-below infima with `A ⊔ (· ⊓ B)` for `A ≤ B`.
- `ButterflyQuot`: the Zassenhaus subquotient `(A ⊔ (D ⊓ B)) / (A ⊔ (C ⊓ B))`.
- `butterflyEquiv`: Zassenhaus' butterfly isomorphism
  `(A ⊔ (D ⊓ B)) / (A ⊔ (C ⊓ B)) ≃ₗ[R] (C ⊔ (B ⊓ D)) / (C ⊔ (A ⊓ D))`.
- `functorialButterfly`: the induced linear map between Zassenhaus subquotients for a linear
  map `f : M →ₗ[R] M'` compatible with `(A, B, C, D)` and `(A', B', C', D')`.
- `functorialButterfly_surjective`, `functorialButterfly_injective`: surjectivity when
  `(B ⊓ D).map f = B' ⊓ D'` and injectivity when `A ⊔ C = (A' ⊔ C').comap f`.
- `adjointButterflyEquiv`: the adjointness isomorphism when `A = A'.comap f`, `B = B'.comap f`,
  `C.map f = C'`, and `D.map f = D'`.
- `extendedButterflyEquiv₁`, `extendedButterflyEquiv₂`, `extendedButterflyEquiv₃`: the
  four-term extended Zassenhaus butterfly isomorphisms through `(B ⊓ D) / ((B ⊓ C) ⊔ (A ⊓ D))`
  and `((A ⊔ D) ⊓ (B ⊔ C)) / (A ⊔ C)`.

## Source correspondence

- : `modular_law`.
- : `iSup_sup_inf_of_directed`, `iInf_sup_inf_of_exists_eq_iInf`.
- : `butterflyEquiv`.
- Section 2 (`Functorial Butterfly`, , ,
  ): `functorialButterfly`, `functorialButterfly_surjective`,
  `functorialButterfly_injective`, `adjointButterflyEquiv`.
- Section 6: `extendedButterflyEquiv₁`, `extendedButterflyEquiv₂`,
  `extendedButterflyEquiv₃`, `extendedButterflyEquiv_comp`.

## Formalization Notes

In the dual butterfly diagram of Section 6 (`arXiv:2002.06394v1`), the labels
`(B ∩ C) + (A ∩ D)` and `B ∩ D` appear swapped in vertical position;
`dual_butterfly_lattice_inclusions` records the true inclusion relations.
-/

public section

namespace Papers.arxiv_2002_06394

universe u v w

section SubmoduleIdentities

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]

/-- Modular law: if `A ≤ C`, then `(A ⊔ B) ⊓ C = A ⊔ (B ⊓ C)`. -/
theorem modular_law {A B C : Submodule R M} (hAC : A ≤ C) :
    (A ⊔ B) ⊓ C = A ⊔ (B ⊓ C) :=
  sup_inf_assoc_of_le B hAC

/-- Exchange of a directed supremum with `A ⊔ (· ⊓ B)` (, first identity). -/
theorem iSup_sup_inf_of_directed {ι : Type w} [Nonempty ι] (C : ι → Submodule R M)
    (hdir : Directed (· ≤ ·) C) {A B : Submodule R M} (_hAB : A ≤ B) :
    (⨆ i, (A ⊔ (C i ⊓ B))) = A ⊔ ((⨆ i, C i) ⊓ B) := by
  apply le_antisymm
  · refine iSup_le fun i ↦ sup_le le_sup_left ?_
    exact le_sup_of_le_right (inf_le_inf_right B (le_iSup C i))
  · refine sup_le ?_ ?_
    · obtain ⟨i₀⟩ := ‹Nonempty ι›
      exact le_iSup_of_le i₀ le_sup_left
    · intro x hx
      rcases Submodule.mem_inf.mp hx with ⟨hxSup, hxB⟩
      rcases (Submodule.mem_iSup_of_directed C hdir).mp hxSup with ⟨i, hxi⟩
      refine Submodule.mem_iSup_of_mem i ?_
      exact Submodule.mem_sup_right (Submodule.mem_inf.mpr ⟨hxi, hxB⟩)

/-- Exchange of a bounded-below infimum with `A ⊔ (· ⊓ B)` (, second identity). -/
theorem iInf_sup_inf_of_exists_eq_iInf {ι : Type w} (C : ι → Submodule R M)
    (hbot : ∃ i₀, C i₀ = ⨅ i, C i) {A B : Submodule R M} :
    (⨅ i, (A ⊔ (C i ⊓ B))) = A ⊔ ((⨅ i, C i) ⊓ B) := by
  apply le_antisymm
  · rcases hbot with ⟨i₀, hi₀⟩
    calc
      (⨅ i, (A ⊔ (C i ⊓ B))) ≤ A ⊔ (C i₀ ⊓ B) := iInf_le _ i₀
      _ = A ⊔ ((⨅ i, C i) ⊓ B) := by rw [hi₀]
  · refine le_iInf fun i ↦ sup_le le_sup_left ?_
    exact le_sup_of_le_right (inf_le_inf_right B (iInf_le C i))

/-- Corollary of `iInf_sup_inf_of_exists_eq_iInf` when `C` attains a minimum element. -/
theorem iInf_sup_inf_of_exists_le {ι : Type w} (C : ι → Submodule R M)
    (hmin : ∃ i₀, ∀ i, C i₀ ≤ C i) {A B : Submodule R M} :
    (⨅ i, (A ⊔ (C i ⊓ B))) = A ⊔ ((⨅ i, C i) ⊓ B) := by
  refine iInf_sup_inf_of_exists_eq_iInf C ?_
  rcases hmin with ⟨i₀, hi₀⟩
  exact ⟨i₀, le_antisymm (le_iInf hi₀) (iInf_le C i₀)⟩

/-- Lattice inclusions in the first butterfly diagram (Section 6). -/
theorem butterfly_lattice_inclusions {A B C D : Submodule R M} (hAB : A ≤ B) (hCD : C ≤ D) :
    A ⊓ D ≤ A ∧
    A ≤ A ⊔ (C ⊓ B) ∧
    A ⊔ (C ⊓ B) ≤ A ⊔ (D ⊓ B) ∧
    A ⊔ (D ⊓ B) ≤ B ∧
    B ⊓ C ≤ C ∧
    C ≤ C ⊔ (A ⊓ D) ∧
    C ⊔ (A ⊓ D) ≤ C ⊔ (B ⊓ D) ∧
    C ⊔ (B ⊓ D) ≤ D ∧
    (B ⊓ C) ⊔ (A ⊓ D) ≤ B ⊓ D ∧
    B ⊓ D ≤ A ⊔ (D ⊓ B) ∧
    B ⊓ D ≤ C ⊔ (B ⊓ D) ∧
    (B ⊓ C) ⊔ (A ⊓ D) ≤ A ⊔ (C ⊓ B) ∧
    (B ⊓ C) ⊔ (A ⊓ D) ≤ C ⊔ (A ⊓ D) := by
  refine ⟨inf_le_left, le_sup_left, sup_le_sup_left (inf_le_inf_right B hCD) A,
    sup_le hAB inf_le_right, inf_le_right, le_sup_left,
    sup_le_sup_left (inf_le_inf_right D hAB) C, sup_le hCD inf_le_right,
    sup_le (inf_le_inf_left B hCD) (inf_le_inf_right D hAB),
    le_sup_of_le_right (by rw [inf_comm]), le_sup_right, ?_, ?_⟩
  · refine sup_le ?_ (le_sup_of_le_left inf_le_left)
    exact le_sup_of_le_right (by rw [inf_comm])
  · refine sup_le (le_sup_of_le_left inf_le_right) ?_
    exact le_sup_of_le_right (by rw [inf_comm])

/-- Lattice inclusions in the dual butterfly diagram (Section 6). -/
theorem dual_butterfly_lattice_inclusions {A B C D : Submodule R M} (hAB : A ≤ B) (hCD : C ≤ D) :
    (B ⊓ C) ⊔ (A ⊓ D) ≤ B ⊓ D ∧
    (B ⊓ C) ⊔ (A ⊓ D) ≤ A ⊔ (C ⊓ B) ∧
    (B ⊓ C) ⊔ (A ⊓ D) ≤ C ⊔ (A ⊓ D) ∧
    B ⊓ D ≤ A ⊔ (D ⊓ B) ∧
    B ⊓ D ≤ C ⊔ (B ⊓ D) ∧
    B ⊓ D ≤ (A ⊔ D) ⊓ (B ⊔ C) ∧
    A ⊔ (C ⊓ B) ≤ A ⊔ C ∧
    C ⊔ (A ⊓ D) ≤ A ⊔ C ∧
    A ⊔ C ≤ (A ⊔ D) ⊓ (B ⊔ C) ∧
    A ⊔ (D ⊓ B) ≤ (A ⊔ D) ⊓ (B ⊔ C) ∧
    C ⊔ (B ⊓ D) ≤ (A ⊔ D) ⊓ (B ⊔ C) := by
  have h1 := butterfly_lattice_inclusions hAB hCD
  refine ⟨h1.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.2.2,
    h1.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.1,
    le_inf (inf_le_of_right_le le_sup_right)
      (inf_le_of_left_le le_sup_left),
    sup_le_sup_left inf_le_left A,
    sup_le le_sup_right (le_sup_of_le_left inf_le_left),
    le_inf (sup_le le_sup_left (le_sup_of_le_right hCD))
      (sup_le (le_sup_of_le_left hAB) le_sup_right),
    le_inf (sup_le le_sup_left (inf_le_of_left_le le_sup_right))
      (sup_le (le_sup_of_le_left hAB) (inf_le_of_right_le le_sup_left)),
    le_inf (sup_le (le_sup_of_le_right hCD) (inf_le_of_right_le le_sup_right))
      (sup_le le_sup_right (inf_le_of_left_le le_sup_left))⟩

private lemma butterfly_left_sup_eq {A B C D : Submodule R M} (hCD : C ≤ D) :
    (B ⊓ D) ⊔ (A ⊔ (C ⊓ B)) = A ⊔ (D ⊓ B) := by
  calc
    (B ⊓ D) ⊔ (A ⊔ (C ⊓ B)) = A ⊔ ((D ⊓ B) ⊔ (C ⊓ B)) := by
      rw [inf_comm B D, sup_left_comm]
    _ = A ⊔ (D ⊓ B) := by
      rw [sup_eq_left.mpr (inf_le_inf_right B hCD)]

private lemma butterfly_left_inf_eq {A B C D : Submodule R M} (hAB : A ≤ B) (hCD : C ≤ D) :
    (B ⊓ D) ⊓ (A ⊔ (C ⊓ B)) = (B ⊓ C) ⊔ (A ⊓ D) := by
  have hCB : C ⊓ B ≤ B ⊓ D := by
    rw [inf_comm C B]
    exact inf_le_inf_left B hCD
  calc
    (B ⊓ D) ⊓ (A ⊔ (C ⊓ B)) = ((C ⊓ B) ⊔ A) ⊓ (B ⊓ D) := by
      rw [inf_comm, sup_comm]
    _ = (C ⊓ B) ⊔ (A ⊓ (B ⊓ D)) := modular_law hCB
    _ = (B ⊓ C) ⊔ (A ⊓ D) := by
      rw [inf_comm C B, ← inf_assoc, inf_eq_left.mpr hAB]

private lemma butterfly_dual_sup_eq {A B C D : Submodule R M} (hAB : A ≤ B) (hCD : C ≤ D) :
    (B ⊓ D) ⊔ (A ⊔ C) = (A ⊔ D) ⊓ (B ⊔ C) := by
  calc
    (B ⊓ D) ⊔ (A ⊔ C) = (A ⊔ (D ⊓ B)) ⊔ C := by
      rw [inf_comm B D, ← sup_assoc, sup_comm A]
    _ = ((A ⊔ D) ⊓ B) ⊔ C := by rw [← modular_law hAB]
    _ = C ⊔ (B ⊓ (A ⊔ D)) := by rw [sup_comm, inf_comm (A ⊔ D) B]
    _ = (C ⊔ B) ⊓ (A ⊔ D) := (modular_law (le_sup_of_le_right hCD)).symm
    _ = (A ⊔ D) ⊓ (B ⊔ C) := by rw [inf_comm, sup_comm C B]

private lemma butterfly_dual_inf_eq {A B C D : Submodule R M} (hAB : A ≤ B) (hCD : C ≤ D) :
    (B ⊓ D) ⊓ (A ⊔ C) = (B ⊓ C) ⊔ (A ⊓ D) := by
  apply le_antisymm
  · intro x hx
    rcases Submodule.mem_inf.mp hx with ⟨⟨hxB, hxD⟩, hxAC⟩
    rcases Submodule.mem_sup.mp hxAC with ⟨a, haA, c, hcC, rfl⟩
    have hcB : c ∈ B := by
      have : a + c - a ∈ B := sub_mem hxB (hAB haA)
      simpa using this
    have haD : a ∈ D := by
      have : a + c - c ∈ D := sub_mem hxD (hCD hcC)
      simpa using this
    exact Submodule.mem_sup.mpr
      ⟨c, Submodule.mem_inf.mpr ⟨hcB, hcC⟩, a, Submodule.mem_inf.mpr ⟨haA, haD⟩, add_comm c a⟩
  · exact sup_le (le_inf (inf_le_inf_left B hCD) (inf_le_of_right_le le_sup_right))
      (le_inf (inf_le_inf_right D hAB) (inf_le_of_left_le le_sup_left))

private noncomputable def quotientComapEquivOfEq (P₁ P₂ Q : Submodule R M) (hP : P₁ = P₂) :
    ((↥P₁) ⧸ Q.comap P₁.subtype) ≃ₗ[R] ((↥P₂) ⧸ Q.comap P₂.subtype) :=
  Submodule.Quotient.equiv (Q.comap P₁.subtype) (Q.comap P₂.subtype)
    (LinearEquiv.ofEq P₁ P₂ hP) (by ext x; simp)

private noncomputable def quotientComapEquivOfEq₂ (P₁ P₂ Q₁ Q₂ : Submodule R M)
    (hP : P₁ = P₂) (hQ : Q₁ = Q₂) :
    ((↥P₁) ⧸ Q₁.comap P₁.subtype) ≃ₗ[R] ((↥P₂) ⧸ Q₂.comap P₂.subtype) :=
  Submodule.Quotient.equiv (Q₁.comap P₁.subtype) (Q₂.comap P₂.subtype)
    (LinearEquiv.ofEq P₁ P₂ hP) (by ext x; simp [hQ])

private noncomputable def quotientInfComapEquiv (P Q R' : Submodule R M) (hQR : P ⊓ Q = R') :
    ((↥P) ⧸ (P.comap P.subtype ⊓ Q.comap P.subtype)) ≃ₗ[R] ((↥P) ⧸ R'.comap P.subtype) :=
  Submodule.quotEquivOfEq
    (P.comap P.subtype ⊓ Q.comap P.subtype)
    (R'.comap P.subtype)
    (by rw [← Submodule.comap_inf, hQR])

/-- The Zassenhaus butterfly subquotient `(A ⊔ (D ⊓ B)) / (A ⊔ (C ⊓ B))`. -/
abbrev ButterflyQuot (A B C D : Submodule R M) :=
  (↥(A ⊔ (D ⊓ B))) ⧸ ((A ⊔ (C ⊓ B)).comap (A ⊔ (D ⊓ B)).subtype)

/-- First step of the extended Zassenhaus lemma:
`(A ⊔ (D ⊓ B)) / (A ⊔ (C ⊓ B)) ≃ₗ[R] (B ⊓ D) / ((B ⊓ C) ⊔ (A ⊓ D))`. -/
noncomputable def extendedButterflyEquiv₁ {A B C D : Submodule R M} (hAB : A ≤ B) (hCD : C ≤ D) :
    ButterflyQuot A B C D ≃ₗ[R]
      ((↥(B ⊓ D)) ⧸ (((B ⊓ C) ⊔ (A ⊓ D)).comap (B ⊓ D).subtype)) :=
  (quotientComapEquivOfEq (A ⊔ (D ⊓ B)) ((B ⊓ D) ⊔ (A ⊔ (C ⊓ B))) (A ⊔ (C ⊓ B))
      (butterfly_left_sup_eq (A := A) (B := B) hCD).symm).trans
    ((LinearMap.quotientInfEquivSupQuotient (B ⊓ D) (A ⊔ (C ⊓ B))).symm.trans
      (quotientInfComapEquiv (B ⊓ D) (A ⊔ (C ⊓ B)) ((B ⊓ C) ⊔ (A ⊓ D))
        (butterfly_left_inf_eq hAB hCD)))

/-- Second step of the extended Zassenhaus lemma:
`(B ⊓ D) / ((B ⊓ C) ⊔ (A ⊓ D)) ≃ₗ[R] ((A ⊔ D) ⊓ (B ⊔ C)) / (A ⊔ C)`. -/
noncomputable def extendedButterflyEquiv₂ {A B C D : Submodule R M} (hAB : A ≤ B) (hCD : C ≤ D) :
    ((↥(B ⊓ D)) ⧸ (((B ⊓ C) ⊔ (A ⊓ D)).comap (B ⊓ D).subtype)) ≃ₗ[R]
      ((↥((A ⊔ D) ⊓ (B ⊔ C))) ⧸ ((A ⊔ C).comap ((A ⊔ D) ⊓ (B ⊔ C)).subtype)) :=
  (quotientInfComapEquiv (B ⊓ D) (A ⊔ C) ((B ⊓ C) ⊔ (A ⊓ D))
      (butterfly_dual_inf_eq hAB hCD)).symm.trans
    ((LinearMap.quotientInfEquivSupQuotient (B ⊓ D) (A ⊔ C)).trans
      (quotientComapEquivOfEq ((B ⊓ D) ⊔ (A ⊔ C)) ((A ⊔ D) ⊓ (B ⊔ C)) (A ⊔ C)
        (butterfly_dual_sup_eq hAB hCD)))

/-- Third step of the extended Zassenhaus lemma:
`((A ⊔ D) ⊓ (B ⊔ C)) / (A ⊔ C) ≃ₗ[R] (C ⊔ (B ⊓ D)) / (C ⊔ (A ⊓ D))`. -/
noncomputable def extendedButterflyEquiv₃ {A B C D : Submodule R M} (hAB : A ≤ B) (hCD : C ≤ D) :
    ((↥((A ⊔ D) ⊓ (B ⊔ C))) ⧸ ((A ⊔ C).comap ((A ⊔ D) ⊓ (B ⊔ C)).subtype)) ≃ₗ[R]
      ButterflyQuot C D A B :=
  let hSup : (A ⊔ D) ⊓ (B ⊔ C) = (C ⊔ B) ⊓ (D ⊔ A) := by
    rw [inf_comm, sup_comm A D, sup_comm B C]
  (quotientComapEquivOfEq₂ ((A ⊔ D) ⊓ (B ⊔ C)) ((C ⊔ B) ⊓ (D ⊔ A)) (A ⊔ C) (C ⊔ A)
      hSup (sup_comm A C)).trans
    ((extendedButterflyEquiv₂ hCD hAB).symm.trans
      (extendedButterflyEquiv₁ hCD hAB).symm)

/-- Zassenhaus' Butterfly Lemma: for `A ≤ B` and `C ≤ D`,
`(A ⊔ (D ⊓ B)) / (A ⊔ (C ⊓ B)) ≃ₗ[R] (C ⊔ (B ⊓ D)) / (C ⊔ (A ⊓ D))`. -/
noncomputable def butterflyEquiv {A B C D : Submodule R M} (hAB : A ≤ B) (hCD : C ≤ D) :
    ButterflyQuot A B C D ≃ₗ[R] ButterflyQuot C D A B :=
  (extendedButterflyEquiv₁ hAB hCD).trans
    ((extendedButterflyEquiv₂ hAB hCD).trans (extendedButterflyEquiv₃ hAB hCD))

/-- Compatibility of the extended Zassenhaus butterfly chain. -/
theorem extendedButterflyEquiv_comp {A B C D : Submodule R M} (hAB : A ≤ B) (hCD : C ≤ D) :
    (extendedButterflyEquiv₁ hAB hCD).trans
      ((extendedButterflyEquiv₂ hAB hCD).trans (extendedButterflyEquiv₃ hAB hCD)) =
      butterflyEquiv hAB hCD := by
  simp only [butterflyEquiv]

@[simp]
theorem extendedButterflyEquiv₁_apply_mk {A B C D : Submodule R M} (hAB : A ≤ B) (hCD : C ≤ D)
    {x : M} (hx : x ∈ B ⊓ D) :
    extendedButterflyEquiv₁ hAB hCD
      (Submodule.Quotient.mk ⟨x, Submodule.mem_sup_right
        (Submodule.mem_inf.mpr ⟨(Submodule.mem_inf.mp hx).2, (Submodule.mem_inf.mp hx).1⟩)⟩) =
      Submodule.Quotient.mk ⟨x, hx⟩ := by
  rw [extendedButterflyEquiv₁, LinearEquiv.trans_apply, LinearEquiv.trans_apply]
  have h0 :
      quotientComapEquivOfEq (A ⊔ (D ⊓ B)) ((B ⊓ D) ⊔ (A ⊔ (C ⊓ B))) (A ⊔ (C ⊓ B))
        (butterfly_left_sup_eq (A := A) (B := B) hCD).symm
        (Submodule.Quotient.mk ⟨x, Submodule.mem_sup_right
          (Submodule.mem_inf.mpr ⟨(Submodule.mem_inf.mp hx).2, (Submodule.mem_inf.mp hx).1⟩)⟩) =
        Submodule.Quotient.mk ⟨x, Submodule.mem_sup_left hx⟩ :=
    rfl
  rw [h0, LinearMap.quotientInfEquivSupQuotient_symm_apply_left (B ⊓ D) (A ⊔ (C ⊓ B))
    ⟨x, Submodule.mem_sup_left hx⟩ hx]
  rfl

@[simp]
theorem extendedButterflyEquiv₂_apply_mk {A B C D : Submodule R M} (hAB : A ≤ B) (hCD : C ≤ D)
    {x : M} (hx : x ∈ B ⊓ D) :
    extendedButterflyEquiv₂ hAB hCD (Submodule.Quotient.mk ⟨x, hx⟩) =
      Submodule.Quotient.mk ⟨x, (dual_butterfly_lattice_inclusions hAB hCD).2.2.2.2.2.1 hx⟩ := by
  rw [extendedButterflyEquiv₂, LinearEquiv.trans_apply, LinearEquiv.trans_apply]
  have h0 :
      (quotientInfComapEquiv (B ⊓ D) (A ⊔ C) ((B ⊓ C) ⊔ (A ⊓ D))
        (butterfly_dual_inf_eq hAB hCD)).symm (Submodule.Quotient.mk ⟨x, hx⟩) =
        Submodule.Quotient.mk ⟨x, hx⟩ :=
    rfl
  rw [h0, LinearMap.quotientInfEquivSupQuotient_apply_mk]
  rfl

@[simp]
theorem extendedButterflyEquiv₃_apply_mk {A B C D : Submodule R M} (hAB : A ≤ B) (hCD : C ≤ D)
    {x : M} (hx : x ∈ B ⊓ D) :
    extendedButterflyEquiv₃ hAB hCD
      (Submodule.Quotient.mk ⟨x, (dual_butterfly_lattice_inclusions hAB hCD).2.2.2.2.2.1 hx⟩) =
      Submodule.Quotient.mk ⟨x, Submodule.mem_sup_right hx⟩ := by
  have hxDB : x ∈ D ⊓ B :=
    Submodule.mem_inf.mpr ⟨(Submodule.mem_inf.mp hx).2, (Submodule.mem_inf.mp hx).1⟩
  rw [extendedButterflyEquiv₃, LinearEquiv.trans_apply, LinearEquiv.trans_apply]
  have h0 :
      quotientComapEquivOfEq₂ ((A ⊔ D) ⊓ (B ⊔ C)) ((C ⊔ B) ⊓ (D ⊔ A)) (A ⊔ C) (C ⊔ A)
        (by rw [inf_comm, sup_comm A D, sup_comm B C]) (sup_comm A C)
        (Submodule.Quotient.mk ⟨x, (dual_butterfly_lattice_inclusions hAB hCD).2.2.2.2.2.1 hx⟩) =
        Submodule.Quotient.mk
          ⟨x, (dual_butterfly_lattice_inclusions hCD hAB).2.2.2.2.2.1 hxDB⟩ :=
    rfl
  rw [h0]
  have h1 :
      (extendedButterflyEquiv₂ hCD hAB).symm
        (Submodule.Quotient.mk
          ⟨x, (dual_butterfly_lattice_inclusions hCD hAB).2.2.2.2.2.1 hxDB⟩) =
        Submodule.Quotient.mk ⟨x, hxDB⟩ :=
    (LinearEquiv.symm_apply_eq _).2 (extendedButterflyEquiv₂_apply_mk hCD hAB hxDB).symm
  rw [h1]
  exact (LinearEquiv.symm_apply_eq _).2
    (extendedButterflyEquiv₁_apply_mk hCD hAB (x := x) hxDB).symm

@[simp]
theorem butterflyEquiv_apply_mk {A B C D : Submodule R M} (hAB : A ≤ B) (hCD : C ≤ D)
    {x : M} (hx : x ∈ D ⊓ B) :
    butterflyEquiv hAB hCD (Submodule.Quotient.mk ⟨x, Submodule.mem_sup_right hx⟩) =
      Submodule.Quotient.mk ⟨x, Submodule.mem_sup_right
        (Submodule.mem_inf.mpr ⟨(Submodule.mem_inf.mp hx).2, (Submodule.mem_inf.mp hx).1⟩)⟩ := by
  have hxBD : x ∈ B ⊓ D :=
    Submodule.mem_inf.mpr ⟨(Submodule.mem_inf.mp hx).2, (Submodule.mem_inf.mp hx).1⟩
  rw [butterflyEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    extendedButterflyEquiv₁_apply_mk hAB hCD hxBD,
    extendedButterflyEquiv₂_apply_mk hAB hCD hxBD,
    extendedButterflyEquiv₃_apply_mk hAB hCD hxBD]

end SubmoduleIdentities

section FunctorialButterfly

variable {R : Type u} [Ring R]
  {M : Type v} [AddCommGroup M] [Module R M]
  {M' : Type w} [AddCommGroup M'] [Module R M']

/-- Compatibility of `A ⊔ (D ⊓ B)` under a linear map `f`. -/
theorem map_sup_inf_le (f : M →ₗ[R] M') {A B D : Submodule R M}
    {A' B' D' : Submodule R M'} (hfA : A.map f ≤ A') (hfB : B.map f ≤ B') (hfD : D.map f ≤ D') :
    (A ⊔ (D ⊓ B)).map f ≤ A' ⊔ (D' ⊓ B') := by
  rw [Submodule.map_sup]
  refine sup_le (le_sup_of_le_left hfA) (le_sup_of_le_right ?_)
  exact (Submodule.map_inf_le (f := f)).trans (inf_le_inf hfD hfB)

/-- Functorial Butterfly (Section 2): a linear map `f : M →ₗ[R] M'` sending `(A, B, C, D)` into
`(A', B', C', D')` induces a linear map between the Zassenhaus subquotients. -/
def functorialButterfly (f : M →ₗ[R] M')
    {A B C D : Submodule R M} {A' B' C' D' : Submodule R M'}
    (hfA : A.map f ≤ A') (hfB : B.map f ≤ B') (hfC : C.map f ≤ C') (hfD : D.map f ≤ D') :
    ButterflyQuot A B C D →ₗ[R] ButterflyQuot A' B' C' D' :=
  let hNum := map_sup_inf_le f hfA hfB hfD
  let hDen := map_sup_inf_le f hfA hfB hfC
  let fNum : ↥(A ⊔ (D ⊓ B)) →ₗ[R] ↥(A' ⊔ (D' ⊓ B')) :=
    (f.comp (A ⊔ (D ⊓ B)).subtype).codRestrict (A' ⊔ (D' ⊓ B')) fun x ↦
      hNum (Submodule.mem_map_of_mem x.2)
  Submodule.mapQ
    ((A ⊔ (C ⊓ B)).comap (A ⊔ (D ⊓ B)).subtype)
    ((A' ⊔ (C' ⊓ B')).comap (A' ⊔ (D' ⊓ B')).subtype)
    fNum
    (by
      intro x hx
      rw [Submodule.mem_comap] at hx ⊢
      exact hDen (Submodule.mem_map_of_mem hx))

@[simp]
theorem functorialButterfly_apply_mk (f : M →ₗ[R] M')
    {A B C D : Submodule R M} {A' B' C' D' : Submodule R M'}
    (hfA : A.map f ≤ A') (hfB : B.map f ≤ B') (hfC : C.map f ≤ C') (hfD : D.map f ≤ D')
    (x : ↥(A ⊔ (D ⊓ B))) :
    functorialButterfly f hfA hfB hfC hfD (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨f x, map_sup_inf_le f hfA hfB hfD (Submodule.mem_map_of_mem x.2)⟩ := by
  simp only [functorialButterfly, Submodule.mapQ_apply]
  rfl

/-- Surjectivity criterion: if `(B ⊓ D).map f = B' ⊓ D'`, then
`functorialButterfly` is surjective. -/
theorem functorialButterfly_surjective (f : M →ₗ[R] M')
    {A B C D : Submodule R M} {A' B' C' D' : Submodule R M'}
    (hfA : A.map f ≤ A') (hfB : B.map f ≤ B') (hfC : C.map f ≤ C') (hfD : D.map f ≤ D')
    (hBD : (B ⊓ D).map f = B' ⊓ D') :
    Function.Surjective (functorialButterfly f hfA hfB hfC hfD) := by
  intro q
  rcases Submodule.Quotient.mk_surjective _ q with ⟨⟨z, hz⟩, rfl⟩
  rcases Submodule.mem_sup.mp hz with ⟨a', ha', x', hx', rfl⟩
  have hx'BD : x' ∈ B' ⊓ D' :=
    Submodule.mem_inf.mpr ⟨(Submodule.mem_inf.mp hx').2, (Submodule.mem_inf.mp hx').1⟩
  rw [← hBD, Submodule.mem_map] at hx'BD
  rcases hx'BD with ⟨y, hyBD, rfl⟩
  have hyDB : y ∈ D ⊓ B :=
    Submodule.mem_inf.mpr ⟨(Submodule.mem_inf.mp hyBD).2, (Submodule.mem_inf.mp hyBD).1⟩
  refine ⟨Submodule.Quotient.mk ⟨y, Submodule.mem_sup_right hyDB⟩, ?_⟩
  rw [functorialButterfly_apply_mk, Submodule.Quotient.eq, Submodule.mem_comap]
  simp only [Submodule.coe_subtype, AddSubgroupClass.coe_sub, sub_add_cancel_right, neg_mem_iff]
  exact Submodule.mem_sup_left ha'

/-- Injectivity criterion: if `A ⊔ C = (A' ⊔ C').comap f`, then
`functorialButterfly` is injective. -/
theorem functorialButterfly_injective (f : M →ₗ[R] M')
    {A B C D : Submodule R M} (hAB : A ≤ B)
    {A' B' C' D' : Submodule R M'}
    (hfA : A.map f ≤ A') (hfB : B.map f ≤ B') (hfC : C.map f ≤ C') (hfD : D.map f ≤ D')
    (hAC : A ⊔ C = (A' ⊔ C').comap f) :
    Function.Injective (functorialButterfly f hfA hfB hfC hfD) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro q hq
  rcases Submodule.Quotient.mk_surjective _ q with ⟨⟨z, hz⟩, rfl⟩
  rw [LinearMap.mem_ker, functorialButterfly_apply_mk, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_comap] at hq
  simp only [Submodule.coe_subtype] at hq
  have hfz : f z ∈ A' ⊔ C' := sup_le_sup_left inf_le_left A' hq
  have hzAC : z ∈ A ⊔ C := by
    rw [hAC, Submodule.mem_comap]
    exact hfz
  have hzB : z ∈ B := sup_le hAB inf_le_right hz
  rcases Submodule.mem_sup.mp hzAC with ⟨a, haA, c, hcC, rfl⟩
  have hcB : c ∈ B := by
    have : a + c - a ∈ B := sub_mem hzB (hAB haA)
    simpa using this
  rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
  exact Submodule.mem_sup.mpr ⟨a, haA, c, Submodule.mem_inf.mpr ⟨hcC, hcB⟩, rfl⟩

/-- Adjointness theorem: if `A = A'.comap f`, `B = B'.comap f`,
`C.map f = C'`, and `D.map f = D'`, then `functorialButterfly` is a linear isomorphism. -/
noncomputable def adjointButterflyEquiv (f : M →ₗ[R] M')
    {A B C D : Submodule R M} {A' B' C' D' : Submodule R M'}
    (hA'B' : A' ≤ B')
    (hA : A = A'.comap f) (hB : B = B'.comap f)
    (hC : C.map f = C') (hD : D.map f = D') :
    ButterflyQuot A B C D ≃ₗ[R] ButterflyQuot A' B' C' D' :=
  have hAB : A ≤ B := by
    rw [hA, hB]
    exact Submodule.comap_mono hA'B'
  have hfA : A.map f ≤ A' := by
    rw [hA]
    exact Submodule.map_comap_le f A'
  have hfB : B.map f ≤ B' := by
    rw [hB]
    exact Submodule.map_comap_le f B'
  have hfC : C.map f ≤ C' := le_of_eq hC
  have hfD : D.map f ≤ D' := le_of_eq hD
  have hBD : (B ⊓ D).map f = B' ⊓ D' := by
    apply le_antisymm
    · exact (Submodule.map_inf_le (f := f)).trans (inf_le_inf hfB hfD)
    · intro y' hy'
      rcases Submodule.mem_inf.mp hy' with ⟨hy'B, hy'D⟩
      have hy'D' : y' ∈ Submodule.map f D := hD.symm ▸ hy'D
      rcases Submodule.mem_map.mp hy'D' with ⟨y, hyD, rfl⟩
      have hyB : y ∈ B := by
        rw [hB, Submodule.mem_comap]
        exact hy'B
      exact Submodule.mem_map.mpr ⟨y, Submodule.mem_inf.mpr ⟨hyB, hyD⟩, rfl⟩
  have hAC : A ⊔ C = (A' ⊔ C').comap f := by
    apply le_antisymm
    · rw [← Submodule.map_le_iff_le_comap, Submodule.map_sup]
      exact sup_le (le_sup_of_le_left hfA) (le_sup_of_le_right hfC)
    · intro x hx
      rw [Submodule.mem_comap, Submodule.mem_sup] at hx
      rcases hx with ⟨a', ha', c', hc', hfx⟩
      have hc'C : c' ∈ Submodule.map f C := hC.symm ▸ hc'
      rcases Submodule.mem_map.mp hc'C with ⟨z, hzC, rfl⟩
      have hxzA : x - z ∈ A := by
        rw [hA, Submodule.mem_comap, map_sub, ← hfx, add_sub_cancel_right]
        exact ha'
      exact Submodule.mem_sup.mpr ⟨x - z, hxzA, z, hzC, sub_add_cancel x z⟩
  LinearEquiv.ofBijective (functorialButterfly f hfA hfB hfC hfD)
    ⟨functorialButterfly_injective f hAB hfA hfB hfC hfD hAC,
      functorialButterfly_surjective f hfA hfB hfC hfD hBD⟩

@[simp]
theorem adjointButterflyEquiv_apply (f : M →ₗ[R] M')
    {A B C D : Submodule R M} {A' B' C' D' : Submodule R M'}
    (hA'B' : A' ≤ B')
    (hA : A = A'.comap f) (hB : B = B'.comap f)
    (hC : C.map f = C') (hD : D.map f = D')
    (q : ButterflyQuot A B C D) :
    adjointButterflyEquiv f hA'B' hA hB hC hD q =
      functorialButterfly f
        (hA ▸ Submodule.map_comap_le f A')
        (hB ▸ Submodule.map_comap_le f B')
        (le_of_eq hC)
        (le_of_eq hD) q := by
  simp only [adjointButterflyEquiv]
  rfl

/-- Naturality of `butterflyEquiv` with respect to `functorialButterfly`. -/
theorem butterflyEquiv_naturality (f : M →ₗ[R] M')
    {A B C D : Submodule R M} (hAB : A ≤ B) (hCD : C ≤ D)
    {A' B' C' D' : Submodule R M'} (hA'B' : A' ≤ B') (hC'D' : C' ≤ D')
    (hfA : A.map f ≤ A') (hfB : B.map f ≤ B') (hfC : C.map f ≤ C') (hfD : D.map f ≤ D')
    (q : ButterflyQuot A B C D) :
    butterflyEquiv hA'B' hC'D' (functorialButterfly f hfA hfB hfC hfD q) =
      functorialButterfly f hfC hfD hfA hfB (butterflyEquiv hAB hCD q) := by
  rcases Submodule.Quotient.mk_surjective _ q with ⟨⟨z, hz⟩, rfl⟩
  rcases Submodule.mem_sup.mp hz with ⟨a, haA, x, hxDB, rfl⟩
  have haKer : (⟨a, Submodule.mem_sup_left haA⟩ : ↥(A ⊔ (D ⊓ B))) ∈
      (A ⊔ (C ⊓ B)).comap (A ⊔ (D ⊓ B)).subtype :=
    Submodule.mem_sup_left haA
  have hqEq :
      (Submodule.Quotient.mk ⟨a + x, hz⟩ : ButterflyQuot A B C D) =
        Submodule.Quotient.mk ⟨x, Submodule.mem_sup_right hxDB⟩ := by
    rw [Submodule.Quotient.eq]
    convert haKer using 1
    ext
    simp
  rw [hqEq, functorialButterfly_apply_mk, butterflyEquiv_apply_mk hAB hCD hxDB,
    functorialButterfly_apply_mk]
  have hfx : f x ∈ D' ⊓ B' :=
    Submodule.mem_inf.mpr
      ⟨hfD (Submodule.mem_map_of_mem (Submodule.mem_inf.mp hxDB).1),
        hfB (Submodule.mem_map_of_mem (Submodule.mem_inf.mp hxDB).2)⟩
  exact butterflyEquiv_apply_mk hA'B' hC'D' hfx

/-- Deduction of surjectivity via the first extended butterfly
representation (, Section 6). -/
theorem functorialButterfly_surjective_of_extended (f : M →ₗ[R] M')
    {A B C D : Submodule R M} (hAB : A ≤ B) (hCD : C ≤ D)
    {A' B' C' D' : Submodule R M'} (hA'B' : A' ≤ B') (hC'D' : C' ≤ D')
    (hfA : A.map f ≤ A') (hfB : B.map f ≤ B') (hfC : C.map f ≤ C') (hfD : D.map f ≤ D')
    (hBD : (B ⊓ D).map f = B' ⊓ D') :
    Function.Surjective (functorialButterfly f hfA hfB hfC hfD) := by
  let midMap :
      (↥(B ⊓ D)) ⧸ (((B ⊓ C) ⊔ (A ⊓ D)).comap (B ⊓ D).subtype) →ₗ[R]
        (↥(B' ⊓ D')) ⧸ (((B' ⊓ C') ⊔ (A' ⊓ D')).comap (B' ⊓ D').subtype) :=
    Submodule.mapQ _ _
      ((f.comp (B ⊓ D).subtype).codRestrict (B' ⊓ D') fun x ↦
        Submodule.mem_inf.mpr
          ⟨hfB (Submodule.mem_map_of_mem (Submodule.mem_inf.mp x.2).1),
            hfD (Submodule.mem_map_of_mem (Submodule.mem_inf.mp x.2).2)⟩)
      (by
        intro x hx
        rw [Submodule.mem_comap] at hx ⊢
        rcases Submodule.mem_sup.mp hx with ⟨u, hu, v, hv, huv⟩
        have hfu : f u ∈ B' ⊓ C' :=
          Submodule.mem_inf.mpr
            ⟨hfB (Submodule.mem_map_of_mem (Submodule.mem_inf.mp hu).1),
              hfC (Submodule.mem_map_of_mem (Submodule.mem_inf.mp hu).2)⟩
        have hfv : f v ∈ A' ⊓ D' :=
          Submodule.mem_inf.mpr
            ⟨hfA (Submodule.mem_map_of_mem (Submodule.mem_inf.mp hv).1),
              hfD (Submodule.mem_map_of_mem (Submodule.mem_inf.mp hv).2)⟩
        have hmap : f x = f u + f v := by
          rw [← map_add]
          exact congrArg f huv.symm
        change f x ∈ (B' ⊓ C') ⊔ (A' ⊓ D')
        rw [hmap]
        exact Submodule.mem_sup.mpr ⟨f u, hfu, f v, hfv, rfl⟩)
  have hMidSurj : Function.Surjective midMap := by
    intro q'
    rcases Submodule.Quotient.mk_surjective _ q' with ⟨⟨y', hy'⟩, rfl⟩
    have hy'Map : y' ∈ (B ⊓ D).map f := hBD.symm ▸ hy'
    rcases Submodule.mem_map.mp hy'Map with ⟨y, hy, rfl⟩
    exact ⟨Submodule.Quotient.mk ⟨y, hy⟩, rfl⟩
  have hComm :
      ∀ q : ButterflyQuot A B C D,
        extendedButterflyEquiv₁ hA'B' hC'D' (functorialButterfly f hfA hfB hfC hfD q) =
          midMap (extendedButterflyEquiv₁ hAB hCD q) := by
    intro q
    rcases Submodule.Quotient.mk_surjective _ q with ⟨⟨z, hz⟩, rfl⟩
    rcases Submodule.mem_sup.mp hz with ⟨a, haA, x, hxDB, rfl⟩
    have hqEq :
        (Submodule.Quotient.mk ⟨a + x, hz⟩ : ButterflyQuot A B C D) =
          Submodule.Quotient.mk ⟨x, Submodule.mem_sup_right hxDB⟩ := by
      rw [Submodule.Quotient.eq, Submodule.mem_comap]
      have : (⟨a + x, hz⟩ - ⟨x, Submodule.mem_sup_right hxDB⟩ : ↥(A ⊔ (D ⊓ B))).1 = a := by simp
      change ((⟨a + x, hz⟩ - ⟨x, Submodule.mem_sup_right hxDB⟩ : ↥(A ⊔ (D ⊓ B))) : M) ∈
        A ⊔ (C ⊓ B)
      rw [this]
      exact Submodule.mem_sup_left haA
    have hxBD : x ∈ B ⊓ D :=
      Submodule.mem_inf.mpr ⟨(Submodule.mem_inf.mp hxDB).2, (Submodule.mem_inf.mp hxDB).1⟩
    rw [hqEq, functorialButterfly_apply_mk,
      extendedButterflyEquiv₁_apply_mk hAB hCD hxBD]
    exact extendedButterflyEquiv₁_apply_mk hA'B' hC'D'
      (Submodule.mem_inf.mpr
        ⟨hfB (Submodule.mem_map_of_mem (Submodule.mem_inf.mp hxBD).1),
          hfD (Submodule.mem_map_of_mem (Submodule.mem_inf.mp hxBD).2)⟩)
  intro q'
  rcases hMidSurj (extendedButterflyEquiv₁ hA'B' hC'D' q') with ⟨m, hm⟩
  refine ⟨(extendedButterflyEquiv₁ hAB hCD).symm m, ?_⟩
  apply (extendedButterflyEquiv₁ hA'B' hC'D').injective
  rw [hComm, LinearEquiv.apply_symm_apply, hm]

/-- Deduction of injectivity via the dual extended butterfly
representation (, Section 6). -/
theorem functorialButterfly_injective_of_extended (f : M →ₗ[R] M')
    {A B C D : Submodule R M} (hAB : A ≤ B) (hCD : C ≤ D)
    {A' B' C' D' : Submodule R M'} (hA'B' : A' ≤ B') (hC'D' : C' ≤ D')
    (hfA : A.map f ≤ A') (hfB : B.map f ≤ B') (hfC : C.map f ≤ C') (hfD : D.map f ≤ D')
    (hAC : A ⊔ C = (A' ⊔ C').comap f) :
    Function.Injective (functorialButterfly f hfA hfB hfC hfD) := by
  let dualEquiv := (extendedButterflyEquiv₁ hAB hCD).trans (extendedButterflyEquiv₂ hAB hCD)
  let dualEquiv' :=
    (extendedButterflyEquiv₁ hA'B' hC'D').trans (extendedButterflyEquiv₂ hA'B' hC'D')
  let dualMap :
      ((↥((A ⊔ D) ⊓ (B ⊔ C))) ⧸ ((A ⊔ C).comap ((A ⊔ D) ⊓ (B ⊔ C)).subtype)) →ₗ[R]
        ((↥((A' ⊔ D') ⊓ (B' ⊔ C'))) ⧸ ((A' ⊔ C').comap ((A' ⊔ D') ⊓ (B' ⊔ C')).subtype)) :=
    Submodule.mapQ _ _
      ((f.comp ((A ⊔ D) ⊓ (B ⊔ C)).subtype).codRestrict ((A' ⊔ D') ⊓ (B' ⊔ C')) fun x ↦
        Submodule.mem_inf.mpr
          ⟨by
              have h1 : f x ∈ Submodule.map f (A ⊔ D) :=
                Submodule.mem_map_of_mem (Submodule.mem_inf.mp x.2).1
              rw [Submodule.map_sup] at h1
              exact sup_le (le_sup_of_le_left hfA) (le_sup_of_le_right hfD) h1,
            by
              have h2 : f x ∈ Submodule.map f (B ⊔ C) :=
                Submodule.mem_map_of_mem (Submodule.mem_inf.mp x.2).2
              rw [Submodule.map_sup] at h2
              exact sup_le (le_sup_of_le_left hfB) (le_sup_of_le_right hfC) h2⟩)
      (by
        intro x hx
        rw [Submodule.mem_comap] at hx ⊢
        have h3 : f x ∈ Submodule.map f (A ⊔ C) := Submodule.mem_map_of_mem hx
        rw [Submodule.map_sup] at h3
        exact sup_le (le_sup_of_le_left hfA) (le_sup_of_le_right hfC) h3)
  have hDualInj : Function.Injective dualMap := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro q hq
    rcases Submodule.Quotient.mk_surjective _ q with ⟨⟨x, hx⟩, rfl⟩
    rw [LinearMap.mem_ker, Submodule.mapQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hq
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, hAC,
      Submodule.mem_comap]
    exact hq
  have hComm :
      ∀ q : ButterflyQuot A B C D,
        dualEquiv' (functorialButterfly f hfA hfB hfC hfD q) = dualMap (dualEquiv q) := by
    intro q
    rcases Submodule.Quotient.mk_surjective _ q with ⟨⟨z, hz⟩, rfl⟩
    rcases Submodule.mem_sup.mp hz with ⟨a, haA, x, hxDB, rfl⟩
    have hqEq :
        (Submodule.Quotient.mk ⟨a + x, hz⟩ : ButterflyQuot A B C D) =
          Submodule.Quotient.mk ⟨x, Submodule.mem_sup_right hxDB⟩ := by
      rw [Submodule.Quotient.eq, Submodule.mem_comap]
      have : (⟨a + x, hz⟩ - ⟨x, Submodule.mem_sup_right hxDB⟩ : ↥(A ⊔ (D ⊓ B))).1 = a := by simp
      change ((⟨a + x, hz⟩ - ⟨x, Submodule.mem_sup_right hxDB⟩ : ↥(A ⊔ (D ⊓ B))) : M) ∈
        A ⊔ (C ⊓ B)
      rw [this]
      exact Submodule.mem_sup_left haA
    have hxBD : x ∈ B ⊓ D :=
      Submodule.mem_inf.mpr ⟨(Submodule.mem_inf.mp hxDB).2, (Submodule.mem_inf.mp hxDB).1⟩
    rw [hqEq, functorialButterfly_apply_mk]
    change (extendedButterflyEquiv₂ hA'B' hC'D')
      ((extendedButterflyEquiv₁ hA'B' hC'D')
        (Submodule.Quotient.mk ⟨f x, map_sup_inf_le f hfA hfB hfD
          (Submodule.mem_map_of_mem (Submodule.mem_sup_right hxDB))⟩)) =
      dualMap ((extendedButterflyEquiv₂ hAB hCD)
        ((extendedButterflyEquiv₁ hAB hCD)
          (Submodule.Quotient.mk ⟨x, Submodule.mem_sup_right hxDB⟩)))
    rw [extendedButterflyEquiv₁_apply_mk hAB hCD hxBD,
      extendedButterflyEquiv₂_apply_mk hAB hCD hxBD,
      extendedButterflyEquiv₁_apply_mk hA'B' hC'D'
        (Submodule.mem_inf.mpr
          ⟨hfB (Submodule.mem_map_of_mem (Submodule.mem_inf.mp hxBD).1),
            hfD (Submodule.mem_map_of_mem (Submodule.mem_inf.mp hxBD).2)⟩),
      extendedButterflyEquiv₂_apply_mk hA'B' hC'D'
        (Submodule.mem_inf.mpr
          ⟨hfB (Submodule.mem_map_of_mem (Submodule.mem_inf.mp hxBD).1),
            hfD (Submodule.mem_map_of_mem (Submodule.mem_inf.mp hxBD).2)⟩)]
    rfl
  intro q₁ q₂ hq
  apply dualEquiv.injective
  apply hDualInj
  rw [← hComm q₁, ← hComm q₂, hq]

end FunctorialButterfly

end Papers.arxiv_2002_06394
