module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kanat Abdukhalikov, Duy Ho, "Extended
   cyclic codes, maximal arcs and ovoids", arXiv:2012.09399, https://arxiv.org/abs/2012.09399.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Projectivization.QuadricOvoid
public import Mathlib.RingTheory.Trace.Defs
public import Papers.arxiv_2012_09399.Defs
public import TauCeti.FieldTheory.Finite.FrobeniusFixed

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Trace.Basic
import Papers.arxiv_2012_09399.PolarGeometry

/-!
# Hyperbolic and Elliptic Quadrics in `PG(3, q)` and the Norm-Trace Presentation

Formalizes Section 5 (`sec-ovoids`, up to Theorem 4) of `arXiv:2012.09399v2`
(`main.tex`) under standard Lean axioms:

1. **Hyperbolic and elliptic quadrics in `PG(3, q)`**: nondegeneracy, point counts
   `(q + 1) ^ 2` and `q ^ 2 + 1`, `isKCap_ellipticQuadric`, and `isOvoid_ellipticQuadric`.
2. **Norm-trace presentation (Theorem 4)**: for a finite-field tower `F ⊆ K ⊆ E` with
   `[K : F] = [E : K] = 2` and `char F = 2`, `quadricNormTraceForm` (`x ↦ Tr_{K/F}(N_{E/K}(x))`),
   nondegeneracy, singular locus, and adapted `F`-basis proving `unitCircleProj` is an elliptic
   quadric of size `q ^ 2 + 1`.

## Source correspondence

* `main.tex` (`arXiv:2012.09399v2`): Section 5 (`sec-ovoids`), Theorem 4.
-/

public section

namespace Papers.arxiv_2012_09399

open Polynomial Set
open scoped LinearAlgebra.Projectivization

/-! ### 1. Hyperbolic and Elliptic Quadrics in `PG(3, q)` -/

section FieldQuadrics
variable (F : Type*) [Field F]

/-- Explicit polar bilinear formula for `hyperbolicQuadForm F`. -/
@[simp, grind =]
theorem polar_hyperbolicQuadForm (x y : Fin 4 → F) :
    QuadraticMap.polar (hyperbolicQuadForm F) x y =
      x 0 * y 1 + x 1 * y 0 + x 2 * y 3 + x 3 * y 2 := by
  simp only [QuadraticMap.polar, hyperbolicQuadForm_apply, Pi.add_apply]; ring

/-- The polar bilinear form of `hyperbolicQuadForm F` has trivial kernel. -/
theorem ker_polarBilin_hyperbolicQuadForm_eq_bot :
    LinearMap.ker (hyperbolicQuadForm F).polarBilin = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro u hu
  have h (i : Fin 4) : QuadraticMap.polar (hyperbolicQuadForm F) u (Pi.single i 1) = 0 :=
    LinearMap.congr_fun (LinearMap.mem_ker.mp hu) (Pi.single i 1)
  ext i; fin_cases i <;> [simpa [Pi.single_apply] using h 1; simpa [Pi.single_apply] using h 0;
    simpa [Pi.single_apply] using h 3; simpa [Pi.single_apply] using h 2]

/-- `hyperbolicQuadForm F` is nondegenerate over every field `F`. -/
theorem hyperbolicQuadForm_nondegenerate : (hyperbolicQuadForm F).Nondegenerate :=
  QuadraticMap.nondegenerate_of_ker_polarBilin_eq_bot (ker_polarBilin_hyperbolicQuadForm_eq_bot F)

/-- Involutive coordinate linear equivalence `![v 2, v 1, v 0, -v 3]` identifying
`Projectivization.ellipticFourForm (-1) (-a)` with `ellipticQuadForm F a`. -/
def ellipticToFourLinearEquiv : (Fin 4 → F) ≃ₗ[F] (Fin 4 → F) where
  toFun v := ![v 2, v 1, v 0, -v 3]
  invFun v := ![v 2, v 1, v 0, -v 3]
  left_inv _ := by ext i; fin_cases i <;> simp
  right_inv _ := by ext i; fin_cases i <;> simp
  map_add' _ _ := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' _ _ := by ext i; fin_cases i <;> simp

/-- Definitional unfolding of `ellipticToFourLinearEquiv`. -/
theorem ellipticToFourLinearEquiv_def :
    ellipticToFourLinearEquiv F =
      { toFun := fun v ↦ ![v 2, v 1, v 0, -v 3], invFun := fun v ↦ ![v 2, v 1, v 0, -v 3]
        left_inv := fun _ ↦ by ext i; fin_cases i <;> simp
        right_inv := fun _ ↦ by ext i; fin_cases i <;> simp
        map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [add_comm]
        map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp } := (rfl)

/-- Coordinate formula for `ellipticToFourLinearEquiv F`. -/
@[simp, grind =]
theorem ellipticToFourLinearEquiv_apply (v : Fin 4 → F) :
    ellipticToFourLinearEquiv F v = ![v 2, v 1, v 0, -v 3] := (rfl)

/-- `ellipticToFourLinearEquiv F` is self-inverse. -/
@[simp]
theorem ellipticToFourLinearEquiv_symm :
    (ellipticToFourLinearEquiv F).symm = ellipticToFourLinearEquiv F := (rfl)

/-- `ellipticQuadForm F a` pulls back along `ellipticToFourLinearEquiv F` to
`Projectivization.ellipticFourForm (-1 : F) (-a)`. -/
theorem ellipticQuadForm_equiv_ellipticFourForm (a : F) (v : Fin 4 → F) :
    ellipticQuadForm F a (ellipticToFourLinearEquiv F v) =
      Projectivization.ellipticFourForm (-1 : F) (-a) v := by
  rw [ellipticToFourLinearEquiv_apply, ellipticQuadForm_apply,
    Projectivization.ellipticFourForm_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- `Projectivization.ellipticFourForm (-1 : F) (-a)` is isometric to `ellipticQuadForm F a`. -/
theorem ellipticQuadForm_equivalent_ellipticFourForm (a : F) :
    (Projectivization.ellipticFourForm (-1 : F) (-a)).Equivalent (ellipticQuadForm F a) :=
  ⟨{ ellipticToFourLinearEquiv F with map_app' := ellipticQuadForm_equiv_ellipticFourForm F a }⟩

omit F in
private lemma poly_eq_sub_neg {K : Type*} [Field K] (a : K) :
    (X ^ 2 + C a * X + 1 : K[X]) = X ^ 2 - C (-a) * X - C (-1) := by simp only [C_neg, C_1]; ring

omit F in
private lemma four_mul_neg_one_add_sq_ne_zero {K : Type*} [Field K] {a : K}
    (hirr : Irreducible (X ^ 2 + C a * X + 1 : K[X])) : 4 * (-1 : K) + (-a) ^ 2 ≠ 0 := by
  by_cases h2 : (2 : K) = 0
  · have ha0 : a ≠ 0 := by
      rintro rfl; rw [C_0, zero_mul, add_zero] at hirr
      have hfac : (X ^ 2 + 1 : K[X]) = (X + 1) * (X + 1) := by
        have : (2 : K[X]) = 0 := by rw [← C_ofNat, h2, C_0]
        linear_combination -this * X
      rcases hirr.isUnit_or_isUnit hfac with hu | hu <;>
        exact absurd (natDegree_eq_zero_of_isUnit hu) (by simp)
    simpa [show (4 : K) = 2 * 2 by norm_num, h2] using pow_ne_zero 2 ha0
  · have : Invertible (2 : K) := invertibleOfNonzero h2
    exact Projectivization.four_mul_add_sq_ne_zero_of_irreducible
      (by rwa [← poly_eq_sub_neg] : Irreducible (X ^ 2 - C (-a) * X - C (-1) : K[X]))

private lemma ellipticQuad_isSimilitude (a : F) :
    QuadraticMap.IsSimilitudeWith (Projectivization.ellipticFourForm (-1 : F) (-a))
      (ellipticQuadForm F a) ((1 : Fˣ) : F) (ellipticToFourLinearEquiv F).toLinearMap :=
  fun x ↦ by simpa using ellipticQuadForm_equiv_ellipticFourForm F a x

/-- When `X ^ 2 + C a * X + 1` is irreducible over `F`, `ellipticQuadForm F a` is
nondegenerate. -/
theorem ellipticQuadForm_nondegenerate {a : F}
    (hirr : Irreducible (X ^ 2 + C a * X + 1 : F[X])) : (ellipticQuadForm F a).Nondegenerate :=
  QuadraticMap.nondegenerate_of_ker_polarBilin_eq_bot <| by
    rw [← (ellipticQuad_isSimilitude F a).map_ker_polarBilin,
      Projectivization.ker_polarBilin_ellipticFourForm_eq_bot
        (four_mul_neg_one_add_sq_ne_zero hirr), Submodule.map_bot]
end FieldQuadrics

private lemma ncard_projectiveQuadric_hyperbolicQuadForm (F : Type*) [Field F] [Fintype F] :
    (Projectivization.projectiveQuadric (hyperbolicQuadForm F)).ncard =
      (Fintype.card F + 1) ^ 2 := by
  let mk4 (v : Fin 4 → F) (i : Fin 4) (hi : v i = 1) :=
    Projectivization.mk F v fun h ↦ one_ne_zero (hi ▸ congrFun h i)
  let g : Option ((F × F) ⊕ (F × Bool)) → ℙ F (Fin 4 → F)
    | none => mk4 ![0, 1, 0, 0] 1 rfl
    | some (.inl p) => mk4 ![1, -(p.1 * p.2), p.1, p.2] 0 rfl
    | some (.inr (x, true)) => mk4 ![0, x, 1, 0] 2 rfl
    | some (.inr (x, false)) => mk4 ![0, x, 0, 1] 3 rfl
  have hg : Function.Injective g := fun u v huv ↦ by
    rcases u with _ | ⟨⟨a, b⟩ | ⟨x, _ | _⟩⟩ <;> rcases v with _ | ⟨⟨a', b'⟩ | ⟨x', _ | _⟩⟩
    all_goals
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff F _ _ _ _).mp huv
      have h (i : Fin 4) := congrFun hc i; simp only [Units.smul_def] at h
      have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; simp_all [c.ne_zero]
  have hrange : Set.range g = Projectivization.projectiveQuadric (hyperbolicQuadForm F) := by
    ext x; refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨_ | ⟨⟨a, b⟩ | ⟨x, _ | _⟩⟩, rfl⟩ <;>
        rw [Projectivization.mk_mem_projectiveQuadric_iff, hyperbolicQuadForm_apply] <;> simp
    · have hmk (u) {v : Fin 4 → F} {hv : v ≠ 0} (hgu : g u = Projectivization.mk F v hv)
          (s : F) (hs : s • x.rep = v) : x ∈ Set.range g :=
        ⟨u, by rw [hgu, ← x.mk_rep, Projectivization.mk_eq_mk_iff']; exact ⟨s, hs⟩⟩
      have hxQ : x.rep 0 * x.rep 1 + x.rep 2 * x.rep 3 = 0 := by
        simpa [hyperbolicQuadForm_apply] using
          Projectivization.mem_projectiveQuadric_iff_rep.mp hx
      by_cases h0 : x.rep 0 = 0
      · by_cases h2 : x.rep 2 = 0
        · by_cases h3 : x.rep 3 = 0
          · have hx1 : x.rep 1 ≠ 0 :=
              fun h1 ↦ x.rep_ne_zero (by ext i; fin_cases i <;> assumption)
            exact hmk none rfl (x.rep 1)⁻¹
              (by ext i; fin_cases i <;> simp [h0, h2, h3, inv_mul_cancel₀ hx1])
          · exact hmk (some (.inr (x.rep 1 / x.rep 3, false))) rfl (x.rep 3)⁻¹
              (by ext i; fin_cases i <;> simp [h0, h2, inv_mul_cancel₀ h3, inv_mul_eq_div])
        · have h3 : x.rep 3 = 0 := (mul_eq_zero.mp (by simpa [h0] using hxQ)).resolve_left h2
          exact hmk (some (.inr (x.rep 1 / x.rep 2, true))) rfl (x.rep 2)⁻¹
            (by ext i; fin_cases i <;> simp [h0, h3, inv_mul_cancel₀ h2, inv_mul_eq_div])
      · have h1 : (x.rep 0)⁻¹ * x.rep 1 = -(x.rep 2 / x.rep 0 * (x.rep 3 / x.rep 0)) := by
          field_simp [h0]; linear_combination hxQ
        exact hmk (some (.inl (x.rep 2 / x.rep 0, x.rep 3 / x.rep 0))) rfl (x.rep 0)⁻¹
          (by ext i; fin_cases i <;> simp [inv_mul_cancel₀ h0, h1, inv_mul_eq_div])
  rw [← hrange, Set.ncard_range_of_injective hg, Nat.card_eq_fintype_card]; simp; ring

private lemma mapEquiv_image_zeroSet_eq_projectiveQuadric {F V W : Type*} [Field F]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (Q : QuadraticForm F W) (e : V ≃ₗ[F] W) :
    Projectivization.mapEquiv e '' {P : ℙ F V | Q (e P.rep) = 0} =
      Projectivization.projectiveQuadric Q := by
  ext p; rw [Set.mem_image_equiv, Set.mem_ofPred_eq]
  conv_rhs => rw [← (Projectivization.mapEquiv e).apply_symm_apply p,
    ← ((Projectivization.mapEquiv e).symm p).mk_rep, Projectivization.mapEquiv_mk,
    Projectivization.mk_mem_projectiveQuadric_iff]

private lemma mapEquiv_ellipticFourForm_eq {F : Type*} [Field F] (a : F) :
    Projectivization.mapEquiv (ellipticToFourLinearEquiv F) ''
      Projectivization.projectiveQuadric (Projectivization.ellipticFourForm (-1 : F) (-a)) =
      Projectivization.projectiveQuadric (ellipticQuadForm F a) := by
  ext p; rw [Set.mem_image_equiv,
    ← Projectivization.mapEquiv_mem_projectiveQuadric_iff_of_isSimilitudeWith
      (ellipticQuad_isSimilitude F a),
    (Projectivization.mapEquiv (ellipticToFourLinearEquiv F)).apply_symm_apply]

/-- Every hyperbolic quadric in `PG(3, q)` contains `(q + 1) ^ 2` points. -/
theorem ncard_hyperbolicQuadric {F : Type*} [Field F] [Fintype F]
    {QSet : Set (ℙ F (Fin 4 → F))} (hQ : IsHyperbolicQuadric F QSet) :
    QSet.ncard = (Fintype.card F + 1) ^ 2 := by
  rw [isHyperbolicQuadric_def] at hQ; obtain ⟨e, rfl⟩ := hQ
  rw [← Set.ncard_image_of_injective _ (Projectivization.mapEquiv e).injective,
    mapEquiv_image_zeroSet_eq_projectiveQuadric, ncard_projectiveQuadric_hyperbolicQuadForm]

/-- When `X ^ 2 + C a * X + 1` is irreducible, the quadric `ellipticQuadForm F a` is a partial
ovoid. -/
theorem ellipticQuadForm_isPartialOvoid {F : Type*} [Field F] {a : F}
    (hirr : Irreducible (X ^ 2 + C a * X + 1 : F[X])) :
    Projectivization.IsPartialOvoid (ellipticQuadForm F a)
      (Projectivization.projectiveQuadric (ellipticQuadForm F a)) := by
  have hirr' : Irreducible (X ^ 2 - C (-a) * X - C (-1) : F[X]) := by rwa [← poly_eq_sub_neg]
  have himg := (Projectivization.isPartialOvoid_projectiveQuadric_ellipticFourForm
    (Projectivization.anisotropic_anisoBinaryForm_of_irreducible
      hirr')).image_mapEquiv_of_isSimilitudeWith (ellipticQuad_isSimilitude F a)
  rwa [mapEquiv_ellipticFourForm_eq] at himg

/-- Every elliptic quadric in `PG(3, q)` contains `q ^ 2 + 1` points. -/
theorem ncard_ellipticQuadric {F : Type*} [Field F] [Fintype F]
    {QSet : Set (ℙ F (Fin 4 → F))} (hQ : IsEllipticQuadric F QSet) :
    QSet.ncard = Fintype.card F ^ 2 + 1 := by
  rw [isEllipticQuadric_def] at hQ; obtain ⟨a, hirr, e, rfl⟩ := hQ
  have hirr' : Irreducible (X ^ 2 - C (-a) * X - C (-1) : F[X]) := by rwa [← poly_eq_sub_neg]
  rw [← Set.ncard_image_of_injective _ (Projectivization.mapEquiv e).injective,
    mapEquiv_image_zeroSet_eq_projectiveQuadric, ← mapEquiv_ellipticFourForm_eq a,
    Set.ncard_image_of_injective _
      (Projectivization.mapEquiv (ellipticToFourLinearEquiv F)).injective,
    Projectivization.ncard_projectiveQuadric_ellipticFourForm
      (Projectivization.anisotropic_anisoBinaryForm_of_irreducible hirr'),
    Nat.card_eq_fintype_card]

private lemma ncard_inter_line_le_two_of_isPartialOvoid {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] {Q : QuadraticForm F V} {O : Set (ℙ F V)}
    (hO : Projectivization.IsPartialOvoid Q O) (L : Submodule F V) (hL : Module.finrank F L = 2) :
    {P : ℙ F V | P ∈ O ∧ P.submodule ≤ L}.ncard ≤ 2 := by
  let T : Set (ℙ F V) := {P : ℙ F V | P ∈ O ∧ P.submodule ≤ L}
  by_cases hsub : T.Subsingleton
  · rcases hsub.eq_empty_or_singleton with h0 | ⟨_, h0⟩ <;> simp [T, h0]
  · rw [Set.not_subsingleton_iff] at hsub; obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := hsub
    have hT_sub : T ⊆ ({p₁, p₂} : Set (ℙ F V)) := fun p₃ hp₃ ↦ by_contra fun hnot ↦ by
      have hmk {p q : ℙ F V} {c : F} (h : c • q.rep = p.rep) : p = q := by
        rw [← p.mk_rep, ← q.mk_rep, Projectivization.mk_eq_mk_iff']; exact ⟨c, h⟩
      have hrepL (p : ℙ F V) (hp : p.submodule ≤ L) : p.rep ∈ L :=
        (Submodule.mk_mem_projectivization_iff L p.rep_ne_zero).mp
          (by simpa [p.mk_rep] using (Submodule.mem_projectivization_iff_submodule_le L p).mpr hp)
      have hli : LinearIndependent F ![p₁.rep, p₂.rep] := Fintype.linearIndependent_iff.mpr
        fun c hc i ↦ by
          have hs : c 0 • p₁.rep + c 1 • p₂.rep = 0 := by simpa [Fin.sum_univ_two] using hc
          have hc0 : c 0 = 0 := by_contra fun h0 ↦ hne <| hmk (c := -(c 0)⁻¹ * c 1) (by
            rw [neg_mul, neg_smul, mul_smul, ← smul_neg, ← eq_neg_of_add_eq_zero_left hs,
              smul_smul, inv_mul_cancel₀ h0, one_smul])
          fin_cases i <;> [exact hc0;
            exact (smul_eq_zero.mp (by simpa [hc0] using hs)).resolve_right p₂.rep_ne_zero]
      have : FiniteDimensional F L := Module.finite_of_finrank_pos (by omega : 0 < _)
      obtain ⟨c₁, c₂, hc⟩ := Submodule.mem_span_pair.mp <| (Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.insert_subset (hrepL _ hp₁.2)
          (Set.singleton_subset_iff.mpr (hrepL _ hp₂.2))))
        (by rw [show ({p₁.rep, p₂.rep} : Set V) = Set.range ![p₁.rep, p₂.rep] by
          ext z; simp [or_comm], finrank_span_eq_card hli, Fintype.card_fin, hL])) ▸
        hrepL p₃ hp₃.2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
      have hc₁ : c₁ ≠ 0 := fun h0 ↦ hnot.2 (hmk (by simpa [h0] using hc))
      have hc₂ : c₂ ≠ 0 := fun h0 ↦ hnot.1 (hmk (by simpa [h0] using hc))
      have hQ3 := hc ▸ Projectivization.mem_projectiveQuadric_iff_rep.mp (hO.1 hp₃.1)
      simp only [QuadraticMap.map_add, QuadraticMap.map_smul, QuadraticMap.polar_smul_left,
        QuadraticMap.polar_smul_right, mul_zero, zero_add, smul_eq_mul,
        Projectivization.mem_projectiveQuadric_iff_rep.mp (hO.1 hp₁.1),
        Projectivization.mem_projectiveQuadric_iff_rep.mp (hO.1 hp₂.1)] at hQ3
      exact hO.2 p₁ hp₁.1 p₂ hp₂.1 hne (Projectivization.arePolarOrthogonal_iff_rep.mpr
        ((mul_eq_zero.mp ((mul_eq_zero.mp hQ3).resolve_left hc₂)).resolve_left hc₁))
    exact (Set.ncard_le_ncard hT_sub (Set.toFinite _)).trans
      ((Set.ncard_insert_le p₁ {p₂}).trans (by simp))

/-- Every elliptic quadric in `PG(3, q)` is a `(q ^ 2 + 1)`-cap (no three points collinear). -/
theorem isKCap_ellipticQuadric {F : Type*} [Field F] [Fintype F]
    {QSet : Set (ℙ F (Fin 4 → F))} (hQ : IsEllipticQuadric F QSet) :
    IsKCap F (Fintype.card F ^ 2 + 1) QSet := by
  rw [isKCap_iff]; refine ⟨ncard_ellipticQuadric hQ, fun L hL ↦ ?_⟩
  rw [isEllipticQuadric_def] at hQ; obtain ⟨a, hirr, e, rfl⟩ := hQ
  let Qe : QuadraticForm F (Fin 4 → F) := (ellipticQuadForm F a).comp e.toLinearMap
  have hsim : QuadraticMap.IsSimilitudeWith (ellipticQuadForm F a) Qe ((1 : Fˣ) : F)
      e.symm.toLinearMap := fun x ↦ by simp [Qe]
  have himg := (ellipticQuadForm_isPartialOvoid hirr).image_mapEquiv_of_isSimilitudeWith hsim
  have hset : Projectivization.mapEquiv e.symm ''
      Projectivization.projectiveQuadric (ellipticQuadForm F a) =
      {P : ℙ F (Fin 4 → F) | Qe P.rep = 0} := by
    ext P; rw [Set.mem_image_equiv]
    exact (Projectivization.mapEquiv_mem_projectiveQuadric_iff_of_isSimilitudeWith hsim
      ((Projectivization.mapEquiv e.symm).symm P)).symm.trans (by
        rw [(Projectivization.mapEquiv e.symm).apply_symm_apply,
          Projectivization.mem_projectiveQuadric_iff_rep, Set.mem_ofPred_eq])
  rw [hset] at himg; exact ncard_inter_line_le_two_of_isPartialOvoid himg L hL

/-- Every elliptic quadric in `PG(3, q)` for `q ≠ 2` is an ovoid. -/
theorem isOvoid_ellipticQuadric {F : Type*} [Field F] [Fintype F]
    {QSet : Set (ℙ F (Fin 4 → F))} (hQ : IsEllipticQuadric F QSet) (hq : Fintype.card F ≠ 2) :
    IsOvoid F QSet := isOvoid_iff.mpr ⟨hq, isKCap_ellipticQuadric hQ⟩

/-! ### 2. Norm-Trace Quadratic Form on a Tower `E / K / F` (Theorem 4) -/

section
variable (F K E : Type*) [Field F] [Field K] [Algebra F K]
  [Field E] [Algebra F E] [Algebra K E] [IsScalarTower F K E]

/-- In a tower of quadratic extensions `E / K / F`, `[E : F] = 4`. -/
theorem finrank_tower_four (hKF : Module.finrank F K = 2) (hEK : Module.finrank K E = 2) :
    Module.finrank F E = 4 := by rw [← Module.finrank_mul_finrank F K E, hKF, hEK]

/-- In a tower `E / K / F` of quadratic extensions of finite fields, `|E| = |F| ^ 4`. -/
theorem card_eq_pow_four_of_tower [Fintype F] [Fintype E]
    (hKF : Module.finrank F K = 2) (hEK : Module.finrank K E = 2) :
    Fintype.card E = Fintype.card F ^ 4 := by
  rw [Module.card_eq_pow_finrank (K := F) (V := E), finrank_tower_four F K E hKF hEK]
end

private lemma quadric_toFun_smul {F K E : Type*} [Field F] [Field K] [Algebra F K]
    [Field E] [Algebra F E] [Algebra K E] [IsScalarTower F K E]
    (hEK : Module.finrank K E = 2) (a : F) (x : E) :
    Algebra.trace F K (Algebra.norm K (a • x)) =
      (a * a) • Algebra.trace F K (Algebra.norm K x) := by
  rw [Algebra.smul_def, IsScalarTower.algebraMap_apply F K E a, map_mul,
    Algebra.norm_algebraMap, hEK, sq, ← map_mul, ← Algebra.smul_def, map_smul]

section NormTraceForm
variable {F K E : Type*} [Field F] [Field K] [Fintype K] [Algebra F K]
  [Field E] [Finite E] [Algebra F E] [Algebra K E] [IsScalarTower F K E]

/-- For quadratic `E / K`, `algebraMap K E (N_{E/K}(x)) = x * x ^ |K|`. -/
theorem algebraMap_norm_eq_mul_frobenius (hEK : Module.finrank K E = 2) (x : E) :
    algebraMap K E (Algebra.norm K x) = x * x ^ Fintype.card K := by
  rw [FiniteField.algebraMap_norm_eq_prod_pow, hEK, Finset.prod_range_succ,
    Finset.prod_range_one, pow_zero, pow_one, pow_one, Nat.card_eq_fintype_card]

/-- For quadratic `E / K`, `algebraMap K E (N_{E/K}(x)) = x ^ (|K| + 1)`. -/
theorem algebraMap_norm_eq_pow_card_add_one (hEK : Module.finrank K E = 2) (x : E) :
    algebraMap K E (Algebra.norm K x) = x ^ (Fintype.card K + 1) := by
  rw [algebraMap_norm_eq_mul_frobenius hEK, mul_comm, ← pow_succ]

/-- For quadratic `E / K`, `algebraMap K E (Tr_{E/K}(x)) = x + x ^ |K|`. -/
theorem algebraMap_trace_eq_add_frobenius (hEK : Module.finrank K E = 2) (x : E) :
    algebraMap K E (Algebra.trace K E x) = x + x ^ Fintype.card K := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow, hEK, Finset.sum_range_succ,
    Finset.sum_range_one, pow_zero, pow_one, pow_one, Nat.card_eq_fintype_card]

private lemma frob_frob_eq_self (hEK : Module.finrank K E = 2) (x : E) :
    (x ^ Fintype.card K) ^ Fintype.card K = x := by
  have : Fintype E := Fintype.ofFinite E
  rw [← pow_mul, ← sq, ← card_eq_sq_of_finrank_two hEK, FiniteField.pow_card]

private lemma norm_add_sub_norm_sub_norm (hEK : Module.finrank K E = 2) (x y : E) :
    Algebra.norm K (x + y) - Algebra.norm K x - Algebra.norm K y =
      Algebra.trace K E (x * y ^ Fintype.card K) := by
  apply (algebraMap K E).injective
  have hφ (z : E) : z ^ Fintype.card K = FiniteField.frobeniusAlgHom K E z := rfl
  rw [map_sub, map_sub, algebraMap_norm_eq_mul_frobenius hEK,
    algebraMap_norm_eq_mul_frobenius hEK, algebraMap_norm_eq_mul_frobenius hEK,
    algebraMap_trace_eq_add_frobenius hEK, hφ (x + y), map_add, hφ (x * _), map_mul]
  simp only [← hφ, frob_frob_eq_self hEK y]; ring
end NormTraceForm

private lemma quadric_polar_eq_natCard {F K E : Type*} [Field F] [Field K] [Finite K]
    [Algebra F K] [Field E] [Finite E] [Algebra F E] [Algebra K E] [IsScalarTower F K E]
    (hEK : Module.finrank K E = 2) (x y : E) :
    QuadraticMap.polar (fun z : E ↦ Algebra.trace F K (Algebra.norm K z)) x y =
      Algebra.trace F E (x * y ^ Nat.card K) := by
  have : Fintype K := .ofFinite K; have : Module.Finite F K := .of_finite
  have : Module.Finite K E := .of_finite; rw [QuadraticMap.polar, ← map_sub, ← map_sub,
    norm_add_sub_norm_sub_norm hEK, Algebra.trace_trace, Nat.card_eq_fintype_card]

section
variable (F K E : Type*) [Field F] [Field K] [Finite K] [Algebra F K]
  [Field E] [Finite E] [Algebra F E] [Algebra K E] [IsScalarTower F K E]

/-- The norm-trace quadratic form `Q(x) = Tr_{K/F}(N_{E/K}(x))` on `E` over `F`. -/
noncomputable def quadricNormTraceForm (hEK : Module.finrank K E = 2) : QuadraticForm F E :=
  QuadraticMap.ofPolar (fun x : E ↦ Algebra.trace F K (Algebra.norm K x)) (quadric_toFun_smul hEK)
    (fun _ _ _ ↦ by simp only [quadric_polar_eq_natCard hEK, add_mul, map_add])
    (fun _ _ _ ↦ by simp only [quadric_polar_eq_natCard hEK, smul_mul_assoc, map_smul])

/-- Definitional evaluation formula for `quadricNormTraceForm`. -/
theorem quadricNormTraceForm_def (hEK : Module.finrank K E = 2) :
    ⇑(quadricNormTraceForm F K E hEK) = fun x : E ↦ Algebra.trace F K (Algebra.norm K x) := (rfl)

/-- Evaluation formula for `quadricNormTraceForm F K E hEK`. -/
@[simp, grind =]
theorem quadricNormTraceForm_apply (hEK : Module.finrank K E = 2) (x : E) :
    quadricNormTraceForm F K E hEK x = Algebra.trace F K (Algebra.norm K x) := (rfl)
end

/-- Membership in `unitCircle K E` is equivalent to `u ^ (q ^ 2 + 1) = 1`. -/
theorem mem_unitCircle_iff_pow_eq_one {F K E : Type*} [Field F] [Fintype F]
    [Field K] [Finite K] [Algebra F K] [Field E] [Finite E] [Algebra K E]
    (hKF : Module.finrank F K = 2) (hEK : Module.finrank K E = 2) {u : E} :
    u ∈ unitCircle K E ↔ u ^ (Fintype.card F ^ 2 + 1) = 1 := by
  have : Fintype K := .ofFinite K
  rw [mem_unitCircle, ← (algebraMap K E).injective.eq_iff, map_one,
    algebraMap_norm_eq_pow_card_add_one hEK, card_eq_sq_of_finrank_two hKF]

section PolarAndNondegen
variable {F K E : Type*} [Field F] [Field K] [Algebra F K]
  [Field E] [Finite E] [Algebra F E] [Algebra K E] [IsScalarTower F K E]

/-- Polar bilinear formula `B(x, y) = Tr_{E/F}(x * y ^ |K|)`. -/
theorem quadricNormTraceForm_polar_eq_trace [Fintype K] (hEK : Module.finrank K E = 2)
    (x y : E) : QuadraticMap.polar (quadricNormTraceForm F K E hEK) x y =
      Algebra.trace F E (x * y ^ Fintype.card K) := by
  rw [quadricNormTraceForm_def, quadric_polar_eq_natCard hEK, Nat.card_eq_fintype_card]

/-- Polar bilinear formula `B(x, y) = Tr_{K/F}(Tr_{E/K}(x * y ^ |K|))`. -/
theorem quadricNormTraceForm_polar [Fintype K] (hEK : Module.finrank K E = 2) (x y : E) :
    QuadraticMap.polar (quadricNormTraceForm F K E hEK) x y =
      Algebra.trace F K (Algebra.trace K E (x * y ^ Fintype.card K)) := by
  have : Module.Finite F K := .of_finite; have : Module.Finite K E := .of_finite
  rw [quadricNormTraceForm_polar_eq_trace, Algebra.trace_trace]

/-- The polar bilinear form of `quadricNormTraceForm F K E hEK` has trivial kernel. -/
theorem ker_polarBilin_quadricNormTraceForm_eq_bot [Finite K] (hEK : Module.finrank K E = 2) :
    LinearMap.ker (quadricNormTraceForm F K E hEK).polarBilin = ⊥ := by
  have : Finite F := .of_injective _ (algebraMap F K).injective
  have : Fintype K := .ofFinite K; have : Module.Finite F E := .of_finite
  rw [Submodule.eq_bot_iff]; intro x hx; refine (traceForm_nondegenerate F E).1 x fun z ↦ ?_
  obtain ⟨y, hy⟩ := Finite.surjective_of_injective (FiniteField.frobeniusAlgHom K E).injective z
  have h0 := LinearMap.congr_fun (LinearMap.mem_ker.mp hx) y
  rw [QuadraticMap.polarBilin_apply_apply, quadricNormTraceForm_polar_eq_trace] at h0
  rwa [Algebra.traceForm_apply, ← hy]

/-- `quadricNormTraceForm F K E hEK` is nondegenerate. -/
theorem quadricNormTraceForm_nondegenerate [Finite K] (hEK : Module.finrank K E = 2) :
    (quadricNormTraceForm F K E hEK).Nondegenerate :=
  QuadraticMap.nondegenerate_of_ker_polarBilin_eq_bot
    (ker_polarBilin_quadricNormTraceForm_eq_bot (F := F) (K := K) (E := E) hEK)
end PolarAndNondegen

private lemma two_eq_zero_of_algebra (F K : Type*) [Field F] [CharP F 2] [Field K]
    [Algebra F K] : (2 : K) = 0 := by
  rw [← map_ofNat (algebraMap F K) 2, ← Nat.cast_ofNat, CharP.cast_eq_zero, map_zero]

private lemma eq_one_of_sq_eq_one_char_two {F R : Type*} [Field F] [CharP F 2] [Field R]
    [Algebra F R] {x : R} (hx : x ^ 2 = 1) : x = 1 :=
  sub_eq_zero.mp <| eq_zero_of_pow_eq_zero (n := 2) <| by
    have h2 := two_eq_zero_of_algebra F R; rw [sub_sq, hx, h2]; simp [one_add_one_eq_two, h2]

private lemma exists_sq_eq_of_char_two {F : Type*} [Field F] [CharP F 2] [Finite F] (n : F) :
    ∃ r : F, r ^ 2 = n :=
  let h2 := two_eq_zero_of_algebra F F
  Finite.surjective_of_injective (fun x y hxy ↦ sub_eq_zero.mp (eq_zero_of_pow_eq_zero (n := 2)
    (by rw [sub_sq, hxy, h2]; simp [← two_mul, h2]))) n

private lemma irreducible_quad_of_anisotropic {F E : Type*} [Field F] [AddCommGroup E]
    [Module F E] (Q : QuadraticForm F E) {W₁ : Submodule F E}
    (hW₁ : ∀ x ∈ W₁, Q x = 0 → x = 0) {e₀ e₁ : E} (he₀ : e₀ ∈ W₁) (he₁ : e₁ ∈ W₁)
    (hli : LinearIndependent F ![e₀, e₁]) (hQ0 : Q e₀ = 1) (hQ1 : Q e₁ = 1) :
    Irreducible (X ^ 2 + C (QuadraticMap.polar Q e₀ e₁) * X + 1 : F[X]) := by
  let p : F[X] := X ^ 2 + C (QuadraticMap.polar Q e₀ e₁) * X + 1
  have hp_deg : p.natDegree = 2 := by dsimp [p]; compute_degree!
  rw [irreducible_iff]
  refine ⟨fun hu ↦ by change IsUnit p at hu; have := natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
  by_contra hnot; push Not at hnot; obtain ⟨f, g, hfg, hf, hg⟩ := hnot; change p = f * g at hfg
  obtain ⟨hf0, hg0⟩ := mul_ne_zero_iff.mp (hfg ▸ (fun h ↦ by simp [h] at hp_deg : p ≠ 0))
  have hnd {u : F[X]} (hu0 : u ≠ 0) (hu : ¬ IsUnit u) : u.natDegree ≠ 0 := fun h ↦
    hu (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hu0, h]; rfl))
  have := hnd hf0 hf; have := hnd hg0 hg
  have hsum : f.natDegree + g.natDegree = 2 := by rw [← natDegree_mul hf0 hg0, ← hfg, hp_deg]
  obtain ⟨t, ht⟩ := exists_root_of_degree_eq_one
    (by rw [degree_eq_natDegree hf0, show f.natDegree = 1 by omega]; rfl)
  have hroot : t ^ 2 + QuadraticMap.polar Q e₀ e₁ * t + 1 = 0 := by
    simpa [p] using show p.IsRoot t by rw [IsRoot.def, hfg, eval_mul, ht, zero_mul]
  simpa using (Fintype.linearIndependent_iff.mp hli ![t, 1] (by
    simpa [Fin.sum_univ_two] using hW₁ _ (W₁.add_mem (W₁.smul_mem t he₀) he₁) (by
      rw [QuadraticMap.map_add Q, QuadraticMap.map_smul, hQ0, hQ1, QuadraticMap.polar_smul_left,
        smul_eq_mul, smul_eq_mul, mul_one]; linear_combination hroot))) 1

private lemma exists_unit_basis_of_anisotropic {F E : Type*} [Field F] [Finite F]
    [CharP F 2] [AddCommGroup E] [Module F E] (Q : QuadraticForm F E) {W₁ : Submodule F E}
    (hW₁ : ∀ x ∈ W₁, Q x = 0 → x = 0) (hfin : Module.finrank F W₁ = 2) :
    ∃ e₀ e₁ : E, e₀ ∈ W₁ ∧ e₁ ∈ W₁ ∧ Q e₀ = 1 ∧ Q e₁ = 1 ∧
      LinearIndependent F ![e₀, e₁] := by
  classical
  have : Module.Finite F W₁ := Module.finite_of_finrank_pos (by omega : 0 < _)
  let b : Module.Basis (Fin 2) F W₁ := (Module.finBasis F W₁).reindex (finCongr hfin)
  have hQne (i : Fin 2) : Q (b i : E) ≠ 0 := fun h ↦ b.ne_zero i (Subtype.ext (hW₁ _ (b i).2 h))
  choose r hr using fun i : Fin 2 ↦ exists_sq_eq_of_char_two (Q (b i : E))
  let e (i : Fin 2) : E := (r i)⁻¹ • (b i : E)
  have hQe (i : Fin 2) : Q (e i) = 1 := by
    rw [QuadraticMap.map_smul, smul_eq_mul, ← sq, inv_pow, hr i, inv_mul_cancel₀ (hQne i)]
  have hli : LinearIndependent F ![e 0, e 1] := Fintype.linearIndependent_iff.mpr fun c hc i ↦
    (mul_eq_zero.mp ((Fintype.linearIndependent_iff.mp b.linearIndependent)
      (fun j ↦ c j * (r j)⁻¹) (Subtype.ext <| by
        simpa [Fin.sum_univ_two, e, smul_smul] using hc) i)).resolve_right
      (inv_ne_zero fun h ↦ hQne i (by simp [← hr i, h]))
  exact ⟨e 0, e 1, W₁.smul_mem _ (b 0).2, W₁.smul_mem _ (b 1).2, hQe 0, hQe 1, hli⟩

private lemma linearIndependent_four_of_disjoint {F E : Type*} [Field F] [AddCommGroup E]
    [Module F E] {W₁ W₂ : Submodule F E} (hdisj : Disjoint W₁ W₂) {e₀ e₁ e₂ e₃ : E}
    (he₀ : e₀ ∈ W₁) (he₁ : e₁ ∈ W₁) (he₂ : e₂ ∈ W₂) (he₃ : e₃ ∈ W₂)
    (h01 : LinearIndependent F ![e₀, e₁]) (h23 : LinearIndependent F ![e₂, e₃]) :
    LinearIndependent F ![e₀, e₁, e₂, e₃] := Fintype.linearIndependent_iff.mpr fun c hc ↦ by
  have hsum : (c 0 • e₀ + c 1 • e₁) + (c 2 • e₂ + c 3 • e₃) = 0 := by
    simpa [Fin.sum_univ_four, add_assoc] using hc
  have hboth : c 0 • e₀ + c 1 • e₁ = 0 := (Submodule.mem_bot F).mp <| hdisj.eq_bot ▸
    Submodule.mem_inf.mpr ⟨W₁.add_mem (W₁.smul_mem _ he₀) (W₁.smul_mem _ he₁),
      (eq_neg_of_add_eq_zero_left hsum) ▸
        W₂.neg_mem (W₂.add_mem (W₂.smul_mem _ he₂) (W₂.smul_mem _ he₃))⟩
  have h01' :=
    Fintype.linearIndependent_iff.mp h01 ![c 0, c 1] (by simpa [Fin.sum_univ_two] using hboth)
  have h23' := Fintype.linearIndependent_iff.mp h23 ![c 2, c 3]
    (by simpa [Fin.sum_univ_two, hboth] using hsum)
  intro i; fin_cases i; exacts [h01' 0, h01' 1, h23' 0, h23' 1]

/-- Projective image of `unitCircle K E` in `ℙ F (Fin 4 → F)` along basis `b`. -/
noncomputable def unitCircleProj (F K E : Type*) [Field F] [Field K] [Field E] [Algebra F E]
    [Algebra K E] [Finite E] (b : Module.Basis (Fin 4) F E) : Set (ℙ F (Fin 4 → F)) :=
  Projectivization.mapEquiv b.equivFun '' Set.range (fun u : {u : E // u ∈ unitCircle K E} ↦
    Projectivization.mk F (u : E) (ne_zero_of_mem_unitCircle u.2))

/-- Definitional unfolding of `unitCircleProj`. -/
theorem unitCircleProj_def (F K E : Type*) [Field F] [Field K] [Field E] [Algebra F E]
    [Algebra K E] [Finite E] (b : Module.Basis (Fin 4) F E) :
    unitCircleProj F K E b = Projectivization.mapEquiv b.equivFun '' Set.range
      (fun u : {u : E // u ∈ unitCircle K E} ↦
        Projectivization.mk F (u : E) (ne_zero_of_mem_unitCircle u.2)) := (rfl)

/-- In char `2`, distinct elements of `unitCircle K E` represent distinct points of `ℙ F E`. -/
theorem injective_mk_unitCircle {F K E : Type*} [Field F] [CharP F 2] [Field K] [Algebra F K]
    [Field E] [Finite E] [Algebra F E] [Algebra K E] [IsScalarTower F K E]
    (hEK : Module.finrank K E = 2) :
    Function.Injective (fun u : {u : E // u ∈ unitCircle K E} ↦
      Projectivization.mk F (u : E) (ne_zero_of_mem_unitCircle u.2)) := by
  rintro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ h
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff F _ _ _ _).mp h
  have hc' : (c : F) • u₂ = u₁ := by simpa [Units.smul_def] using hc
  have hnorm := congrArg (Algebra.norm K) hc'
  rw [Algebra.smul_def, IsScalarTower.algebraMap_apply F K E, map_mul, Algebra.norm_algebraMap,
    hEK, mem_unitCircle.mp hu₂, mul_one, ← map_pow, mem_unitCircle.mp hu₁,
    ← map_one (algebraMap F K)] at hnorm
  exact Subtype.ext <| by
    simpa [eq_one_of_sq_eq_one_char_two (F := F) ((algebraMap F K).injective hnorm)]
      using hc'.symm

section CharTwoTower
variable {F K E : Type*} [Field F] [CharP F 2] [Field K] [Finite K] [Algebra F K]
  [Field E] [Finite E] [Algebra F E] [Algebra K E] [IsScalarTower F K E]

omit [Finite K] in
private lemma trace_one_eq_zero_of_char_two (hKF : Module.finrank F K = 2) :
    Algebra.trace F K (1 : K) = 0 := by
  rw [← map_one (algebraMap F K), Algebra.trace_algebraMap, hKF, nsmul_eq_mul, mul_one]
  exact two_eq_zero_of_algebra F F

private lemma mem_range_algebraMap_of_trace_eq_zero (hKF : Module.finrank F K = 2) {z : K}
    (hz : Algebra.trace F K z = 0) : z ∈ Set.range (algebraMap F K) := by
  have : Finite F := .of_injective _ (algebraMap F K).injective; have : Fintype F := .ofFinite F
  have : Fintype K := .ofFinite K
  rw [← TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap]
  have hsum := algebraMap_trace_eq_add_frobenius hKF z; rw [hz, map_zero] at hsum
  have h2K := two_eq_zero_of_algebra F K; linear_combination hsum + z ^ Fintype.card F * h2K

/-- In char `2`, the zero locus of `quadricNormTraceForm` consists of `F`-multiples of
elements in `unitCircle K E`. -/
theorem zeroSet_quadricNormTraceForm (hKF : Module.finrank F K = 2)
    (hEK : Module.finrank K E = 2) :
    {x : E | quadricNormTraceForm F K E hEK x = 0} =
      {w : E | ∃ (lam : F) (u : E), u ∈ unitCircle K E ∧ w = algebraMap F E lam * u} := by
  have : Finite F := .of_injective _ (algebraMap F K).injective; ext w; constructor
  · intro hw; rw [Set.mem_ofPred_eq, quadricNormTraceForm_apply] at hw
    by_cases hw0 : w = 0
    · exact ⟨0, 1, by rw [mem_unitCircle, map_one], by simp [hw0]⟩
    · obtain ⟨n, hn⟩ := mem_range_algebraMap_of_trace_eq_zero hKF hw
      obtain ⟨lam, hlam⟩ := exists_sq_eq_of_char_two n
      have hn0 : n ≠ 0 :=
        fun h0 ↦ hw0 (by rwa [h0, map_zero, eq_comm, Algebra.norm_eq_zero_iff] at hn)
      refine ⟨lam, (algebraMap F E lam)⁻¹ * w, ?_, (mul_inv_cancel_left₀
        ((_root_.map_ne_zero (algebraMap F E)).mpr fun h0 ↦
          hn0 (by rw [← hlam, h0, zero_pow two_ne_zero])) w).symm⟩
      rw [mem_unitCircle, map_mul, Algebra.norm_inv, IsScalarTower.algebraMap_apply F K E lam,
        Algebra.norm_algebraMap, hEK, ← map_pow, hlam, ← hn,
        inv_mul_cancel₀ ((_root_.map_ne_zero (algebraMap F K)).mpr hn0)]
  · rintro ⟨lam, u, hu, rfl⟩
    rw [Set.mem_ofPred_eq, ← Algebra.smul_def, QuadraticMap.map_smul, quadricNormTraceForm_apply,
      mem_unitCircle.mp hu, trace_one_eq_zero_of_char_two hKF, smul_zero]

private lemma eq_one_of_mem_unitCircle_polar_one_eq_zero
    (hKF : Module.finrank F K = 2) (hEK : Module.finrank K E = 2) {v : E}
    (hv : v ∈ unitCircle K E)
    (hpol : QuadraticMap.polar (quadricNormTraceForm F K E hEK) 1 v = 0) : v = 1 := by
  have : Finite F := .of_injective _ (algebraMap F K).injective; have : Fintype F := .ofFinite F
  have : Fintype K := .ofFinite K; have hv0 : v ≠ 0 := ne_zero_of_mem_unitCircle hv
  have hv_pow : v ^ Fintype.card K = v⁻¹ := eq_inv_of_mul_eq_one_right
    (by rw [← algebraMap_norm_eq_mul_frobenius hEK, mem_unitCircle.mp hv, map_one])
  rw [quadricNormTraceForm_polar, one_mul] at hpol
  obtain ⟨c, hc⟩ := mem_range_algebraMap_of_trace_eq_zero hKF hpol
  have htr : v + v⁻¹ = algebraMap F E c := by
    have h1 := algebraMap_trace_eq_add_frobenius hEK (v ^ Fintype.card K)
    rw [frob_frob_eq_self hEK v, hv_pow] at h1; rw [hv_pow] at hc
    rwa [← hc, ← IsScalarTower.algebraMap_apply F K E c, add_comm, eq_comm] at h1
  have h2E := two_eq_zero_of_algebra F E
  have hq : (v ^ Fintype.card F) ^ 2 + algebraMap F E c * v ^ Fintype.card F + 1 = 0 := by
    simpa [map_add, map_pow, map_mul, AlgHom.commutes, map_one, map_zero,
      FiniteField.coe_frobeniusAlgHom] using congrArg (FiniteField.frobeniusAlgHom F E)
      (show v ^ 2 + algebraMap F E c * v + 1 = 0 by
        rw [← htr, add_mul, inv_mul_cancel₀ hv0]; linear_combination (v ^ 2 + 1) * h2E)
  have hfac : (v ^ Fintype.card F - v) * (v ^ Fintype.card F - v⁻¹) = 0 := by
    rw [show (v ^ Fintype.card F - v) * (v ^ Fintype.card F - v⁻¹) =
      (v ^ Fintype.card F) ^ 2 + (-(v + v⁻¹)) * v ^ Fintype.card F + v * v⁻¹ by ring, show
      -(v + v⁻¹) = algebraMap F E c by rw [htr, neg_eq_iff_add_eq_zero, ← two_mul, h2E, zero_mul],
      mul_inv_cancel₀ hv0, hq]
  have hpow_q2 : v ^ Fintype.card K = v := by
    rw [card_eq_sq_of_finrank_two hKF, sq, pow_mul]; rcases mul_eq_zero.mp hfac with h | h <;>
      have h1 := sub_eq_zero.mp h <;> [rw [h1, h1]; rw [h1, inv_pow, h1, inv_inv]]
  exact eq_one_of_sq_eq_one_char_two (F := F)
    (by rw [show v ^ 2 = v ^ Fintype.card K * v by rw [sq, hpow_q2], hv_pow, inv_mul_cancel₀ hv0])

omit [CharP F 2] in
private lemma exists_mem_unitCircle_ne_one (hKF : Module.finrank F K = 2)
    (hEK : Module.finrank K E = 2) : ∃ v : E, v ∈ unitCircle K E ∧ v ≠ 1 := by
  classical
  have : Finite F := .of_injective _ (algebraMap F K).injective; have : Fintype F := .ofFinite F
  have : Fintype K := .ofFinite K; have : Fintype E := .ofFinite E
  by_contra hno; push Not at hno
  let f : Eˣ → Kˣ := fun u ↦
    Units.mk0 (Algebra.norm K (u : E)) (Algebra.norm_ne_zero_iff.mpr u.ne_zero)
  have hf : Function.Injective f := fun u₁ u₂ hu ↦ mul_inv_eq_one.mp <| Units.ext <| hno _ <|
    mem_unitCircle.mpr <| by
      have heq : Algebra.norm K (u₁ : E) = Algebra.norm K (u₂ : E) := congrArg Units.val hu
      rw [Units.val_mul, map_mul, Units.val_inv_eq_inv_val, Algebra.norm_inv, heq,
        mul_inv_cancel₀ (Algebra.norm_ne_zero_iff.mpr u₂.ne_zero)]
  have hcard := Fintype.card_le_of_injective f hf
  rw [Fintype.card_units, Fintype.card_units, card_eq_sq_of_finrank_two hKF,
    card_eq_pow_four_of_tower F K E hKF hEK] at hcard
  have := Nat.pow_lt_pow_right (Fintype.one_lt_card (α := F)) (by omega : 2 < 4)
  have : 1 ≤ Fintype.card F ^ 2 := Nat.one_le_pow _ _ (Fintype.card_pos : 0 < Fintype.card F)
  omega

private lemma exists_adapted_basis_quadricNormTraceForm
    (hKF : Module.finrank F K = 2) (hEK : Module.finrank K E = 2) :
    ∃ (a : F) (b₀ : Module.Basis (Fin 4) F E),
      Irreducible (X ^ 2 + C a * X + 1 : F[X]) ∧
      ∀ x : E, quadricNormTraceForm F K E hEK x = ellipticQuadForm F a (b₀.equivFun x) := by
  classical
  have : Finite F := .of_injective _ (algebraMap F K).injective
  let Q := quadricNormTraceForm F K E hEK
  obtain ⟨v, hv_mem, hv_ne⟩ := exists_mem_unitCircle_ne_one (F := F) (K := K) (E := E) hKF hEK
  have hB1v : QuadraticMap.polar Q 1 v ≠ 0 :=
    fun h0 ↦ hv_ne (eq_one_of_mem_unitCircle_polar_one_eq_zero hKF hEK hv_mem h0)
  let e₂ : E := 1; let e₃ : E := (QuadraticMap.polar Q 1 v)⁻¹ • v
  have hQe₂ : Q e₂ = 0 := by simp [Q, e₂, map_one, trace_one_eq_zero_of_char_two hKF]
  have hQe₃ : Q e₃ = 0 := by
    simp [Q, e₃, QuadraticMap.map_smul, mem_unitCircle.mp hv_mem,
      trace_one_eq_zero_of_char_two hKF]
  have hBe₂₃ : QuadraticMap.polar Q e₂ e₃ = 1 := by
    rw [QuadraticMap.polar_smul_right, smul_eq_mul, inv_mul_cancel₀ hB1v]
  have hBe₃₂ : QuadraticMap.polar Q e₃ e₂ = 1 := (QuadraticMap.polar_comm Q e₃ e₂).trans hBe₂₃
  let W₁ : Submodule F E := LinearMap.ker (Q.polarBilin e₂) ⊓ LinearMap.ker (Q.polarBilin e₃)
  let W₂ : Submodule F E := Submodule.span F {e₂, e₃}
  have hli₂₃ : LinearIndependent F ![e₂, e₃] := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
    have hs : c 0 • e₂ + c 1 • e₃ = 0 := by simpa [Fin.sum_univ_two] using hc
    fin_cases i <;>
      [simpa [hBe₃₂, QuadraticMap.polar_self, hQe₃] using congrArg (Q.polarBilin e₃) hs;
       simpa [hBe₂₃, QuadraticMap.polar_self, hQe₂] using congrArg (Q.polarBilin e₂) hs]
  have hfinW₂ : Module.finrank F W₂ = 2 := by rw [show W₂ = Submodule.span F (Set.range ![e₂, e₃])
    from congrArg (Submodule.span F) (by ext z; simp [or_comm]),
    finrank_span_eq_card hli₂₃, Fintype.card_fin]
  have hdisj : Disjoint W₁ W₂ := Submodule.disjoint_def.mpr fun x hx₁ hx₂ ↦ by
    rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker] at hx₁
    obtain ⟨c₀, c₁, rfl⟩ := Submodule.mem_span_pair.mp hx₂; simp [by simpa [hBe₃₂,
      QuadraticMap.polar_self, hQe₃] using hx₁.2, by simpa [hBe₂₃, QuadraticMap.polar_self,
      hQe₂] using hx₁.1]
  have hfinW₁ : Module.finrank F W₁ = 2 := by
    let φ := (Q.polarBilin e₂).prod (Q.polarBilin e₃)
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    have hle := Submodule.finrank_add_finrank_le_of_disjoint hdisj
    rw [LinearMap.ker_prod, finrank_tower_four F K E hKF hEK] at hrk
    have : Module.finrank F (LinearMap.range φ) ≤ 2 := by
      simpa [Module.finrank_prod] using Submodule.finrank_le (LinearMap.range φ)
    dsimp only [W₁] at hle ⊢; rw [hfinW₂, finrank_tower_four F K E hKF hEK] at hle; omega
  have hW₁_aniso : ∀ x ∈ W₁, Q x = 0 → x = 0 := fun x hxW₁ hQx ↦ by_contra fun hx0 ↦ by
    obtain ⟨lam, u, hu, hxu⟩ := (Set.ext_iff.mp (zeroSet_quadricNormTraceForm hKF hEK) x).mp hQx
    have huW₁ := (show u = lam⁻¹ • x by rw [hxu, ← Algebra.smul_def, smul_smul,
      inv_mul_cancel₀ fun h0 ↦ hx0 (by rw [hxu, h0, map_zero, zero_mul]), one_smul]) ▸
      W₁.smul_mem lam⁻¹ hxW₁
    rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker] at huW₁
    exact one_ne_zero (hBe₃₂.symm.trans (by
      simpa [e₂, eq_one_of_mem_unitCircle_polar_one_eq_zero hKF hEK hu huW₁.1] using huW₁.2))
  obtain ⟨e₀, e₁, he₀W₁, he₁W₁, hQe₀, hQe₁, hli₀₁⟩ :=
    exists_unit_basis_of_anisotropic Q hW₁_aniso hfinW₁
  let b₀ : Module.Basis (Fin 4) F E := basisOfLinearIndependentOfCardEqFinrank
    (linearIndependent_four_of_disjoint hdisj he₀W₁ he₁W₁ (Submodule.subset_span (by simp))
      (Submodule.subset_span (by simp)) hli₀₁ hli₂₃)
    (by rw [Fintype.card_fin, finrank_tower_four F K E hKF hEK])
  refine ⟨QuadraticMap.polar Q e₀ e₁, b₀,
    irreducible_quad_of_anisotropic Q hW₁_aniso he₀W₁ he₁W₁ hli₀₁ hQe₀ hQe₁, fun x ↦ ?_⟩
  let c : Fin 4 → F := b₀.equivFun x
  have h0 := Submodule.mem_inf.mp he₀W₁; have h1 := Submodule.mem_inf.mp he₁W₁
  have hcross : QuadraticMap.polar Q (c 0 • e₀ + c 1 • e₁) (c 2 • e₂ + c 3 • e₃) = 0 := by
    simp only [QuadraticMap.polar_add_left, QuadraticMap.polar_add_right,
      QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, smul_eq_mul,
      (QuadraticMap.polar_comm Q e₀ e₂).trans h0.1, (QuadraticMap.polar_comm Q e₀ e₃).trans h0.2,
      (QuadraticMap.polar_comm Q e₁ e₂).trans h1.1, (QuadraticMap.polar_comm Q e₁ e₃).trans h1.2,
      mul_zero, add_zero]
  conv_lhs => rw [show x = (c 0 • e₀ + c 1 • e₁) + (c 2 • e₂ + c 3 • e₃) by simpa [c,
    Module.Basis.equivFun_apply, Fin.sum_univ_four, b₀,
    coe_basisOfLinearIndependentOfCardEqFinrank, add_assoc] using (b₀.sum_repr x).symm,
    QuadraticMap.map_add Q, hcross, add_zero]
  rw [QuadraticMap.map_add Q, QuadraticMap.map_add Q]
  simp only [QuadraticMap.map_smul, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right,
    hQe₀, hQe₁, hQe₂, hQe₃, hBe₂₃, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
  rw [ellipticQuadForm_apply]; dsimp [c]; ring

/-- Up to `F`-scaling, the singular locus of `quadricNormTraceForm` equals `unitCircleProj`. -/
theorem unitCircleProj_eq_zeroSet (hKF : Module.finrank F K = 2) (hEK : Module.finrank K E = 2)
    (b : Module.Basis (Fin 4) F E) :
    {P : ℙ F (Fin 4 → F) | quadricNormTraceForm F K E hEK (b.equivFun.symm P.rep) = 0} =
      unitCircleProj F K E b := by
  rw [unitCircleProj_def]; ext P; constructor
  · intro hP
    obtain ⟨lam, u, hu, hwu⟩ := (Set.ext_iff.mp (zeroSet_quadricNormTraceForm hKF hEK) _).mp hP
    have hlam0 : lam ≠ 0 := fun h0 ↦ P.rep_ne_zero (b.equivFun.symm.injective (by simp [hwu, h0]))
    have hrep : P.rep = lam • b.equivFun u := b.equivFun.symm.injective <| by
      rw [map_smul, LinearEquiv.symm_apply_apply, hwu, Algebra.smul_def]
    refine ⟨Projectivization.mk F u (ne_zero_of_mem_unitCircle hu), ⟨⟨u, hu⟩, rfl⟩, by
      rw [Projectivization.mapEquiv_mk, ← P.mk_rep, Projectivization.mk_eq_mk_iff']
      exact ⟨lam⁻¹, by rw [hrep, smul_smul, inv_mul_cancel₀ hlam0, one_smul]⟩⟩
  · rintro ⟨_, ⟨⟨u, hu⟩, rfl⟩, rfl⟩
    rw [Set.mem_ofPred_eq, Projectivization.mapEquiv_mk]
    exact (quadraticForm_rep_eq_zero_iff F
      ((quadricNormTraceForm F K E hEK).comp b.equivFun.symm.toLinearMap) _).mpr
      (by simp [mem_unitCircle.mp hu, trace_one_eq_zero_of_char_two hKF])

/-- **Theorem 4 (`Elliptic quadric` part)**: the zero locus of `quadricNormTraceForm`
in any `F`-basis `b` is an elliptic quadric in `PG(3, q)`. -/
theorem isEllipticQuadric_quadricNormTraceForm (hKF : Module.finrank F K = 2)
    (hEK : Module.finrank K E = 2) (b : Module.Basis (Fin 4) F E) :
    IsEllipticQuadric F
      {P : ℙ F (Fin 4 → F) | quadricNormTraceForm F K E hEK (b.equivFun.symm P.rep) = 0} := by
  obtain ⟨a, b₀, hirr, hQ⟩ :=
    exists_adapted_basis_quadricNormTraceForm (F := F) (K := K) (E := E) hKF hEK
  rw [isEllipticQuadric_def]
  exact ⟨a, hirr, b.equivFun.symm.trans b₀.equivFun, by ext P; simp [hQ]⟩

/-- `unitCircleProj F K E b` is an elliptic quadric in `PG(3, q)`. -/
theorem isEllipticQuadric_unitCircle_tower (hKF : Module.finrank F K = 2)
    (hEK : Module.finrank K E = 2) (b : Module.Basis (Fin 4) F E) :
    IsEllipticQuadric F (unitCircleProj F K E b) :=
  (unitCircleProj_eq_zeroSet hKF hEK b) ▸ isEllipticQuadric_quadricNormTraceForm hKF hEK b

/-- In a char-`2` quadratic tower `E / K / F`, `unitCircleProj F K E b` is a `(q ^ 2 + 1)`-cap. -/
theorem isKCap_unitCircle_tower [Fintype F] (hKF : Module.finrank F K = 2)
    (hEK : Module.finrank K E = 2) (b : Module.Basis (Fin 4) F E) :
    IsKCap F (Fintype.card F ^ 2 + 1) (unitCircleProj F K E b) :=
  isKCap_ellipticQuadric (isEllipticQuadric_unitCircle_tower hKF hEK b)

/-- In a char-`2` quadratic tower `E / K / F` (`q ≠ 2`), `unitCircleProj F K E b` is an ovoid. -/
theorem isOvoid_unitCircle_tower [Fintype F] (hKF : Module.finrank F K = 2)
    (hEK : Module.finrank K E = 2) (b : Module.Basis (Fin 4) F E) (hq : Fintype.card F ≠ 2) :
    IsOvoid F (unitCircleProj F K E b) :=
  isOvoid_ellipticQuadric (isEllipticQuadric_unitCircle_tower hKF hEK b) hq

/-- In a char-`2` quadratic tower `E / K / F`, `|unitCircle K E| = q ^ 2 + 1`. -/
theorem ncard_unitCircle_eq [Fintype F] (hKF : Module.finrank F K = 2)
    (hEK : Module.finrank K E = 2) : (unitCircle K E).ncard = Fintype.card F ^ 2 + 1 := by
  let b := (Module.finBasis F E).reindex (finCongr (finrank_tower_four F K E hKF hEK))
  have hcard := ncard_ellipticQuadric (isEllipticQuadric_unitCircle_tower hKF hEK b)
  rw [unitCircleProj_def, ← Set.range_comp, Set.ncard_range_of_injective
    ((Projectivization.mapEquiv b.equivFun).injective.comp (injective_mk_unitCircle hEK))]
    at hcard; rwa [Set.ncard_def]

end CharTwoTower
end Papers.arxiv_2012_09399
end
