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

public import PaperLib.LinearAlgebra.Projectivization.Subspace
public import Mathlib.RingTheory.Trace.Defs
public import Papers.arxiv_2012_09399.Defs
public import TauCeti.FieldTheory.Finite.FrobeniusFixed

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Polar Coordinates, `PG(2, q)` Incidence, and the Regular Hyperoval `S ∪ {0}`

Finite-field quadratic extension polar representation, projective plane counting and duality in
`PG(2, q)`, and verification that the unit circle together with the origin forms a regular
hyperoval (hyperconic) in `PG(2, 2^m)`.

## Main declarations

* `Papers.«arxiv-2012.09399».card_eq_sq_of_finrank_two`,
  `Papers.«arxiv-2012.09399».frobenius_card_sq`,
  `Papers.«arxiv-2012.09399».norm_kf_eq_mul_frobenius`,
  `Papers.«arxiv-2012.09399».norm_kf_eq_pow`,
  `Papers.«arxiv-2012.09399».trace_kf_eq_add_frobenius`,
  `Papers.«arxiv-2012.09399».trace_kf_eq_zero_iff`:
  quadratic finite-field Frobenius, norm, and trace identities.
* `Papers.«arxiv-2012.09399».mem_unitCircle_iff_pow`,
  `Papers.«arxiv-2012.09399».isCyclic_unitCircleSubgroup`,
  `Papers.«arxiv-2012.09399».natCard_unitCircleSubgroup`,
  `Papers.«arxiv-2012.09399».card_unitCircleSubgroup`,
  `Papers.«arxiv-2012.09399».ncard_unitCircle`,
  `Papers.«arxiv-2012.09399».inter_range_algebraMap_unitCircle`,
  `Papers.«arxiv-2012.09399».existsUnique_polarRep`:
  unit-circle cyclic structure, cardinality `q + 1`, and polar representation `x = λ u`.
* `Papers.«arxiv-2012.09399».kfProjEquiv_mem_dichotomy`,
  `Papers.«arxiv-2012.09399».card_proj3_points`,
  `Papers.«arxiv-2012.09399».ncard_line_points`,
  `Papers.«arxiv-2012.09399».exists_unique_line_of_ne`,
  `Papers.«arxiv-2012.09399».ncard_lines_through_point`,
  `Papers.«arxiv-2012.09399».exists_nonempty_inter_of_lines`,
  `Papers.«arxiv-2012.09399».existsUnique_inter_of_lines_ne`:
  polar point partition and projective plane incidence and counting in `PG(2, q)`.
* `Papers.«arxiv-2012.09399».isHyperoval_affineToProj3_unitCircle_insert_zero`,
  `Papers.«arxiv-2012.09399».isRegularHyperoval_affineToProj3_unitCircle_insert_zero`:
  `S ∪ {0}` is a regular hyperoval in `PG(2, 2^m)`.

## Source correspondence

* `main.tex` (`arXiv:2012.09399v2`): Section 2 (`sec-prelim`) and Section 3 (`sec-hyperovals`).
-/

public section

namespace Papers.arxiv_2012_09399

open Matrix Polynomial Set TauCeti
open scoped LinearAlgebra.Projectivization

/-! ### 1. Finite-Field Quadratic Extensions and Polar Representation -/

section QuadraticExtension

private lemma finite_ext_of_finrank {F K : Type*} [Field F] [Finite F] [Field K]
    [Algebra F K] (hKF : Module.finrank F K = 2) : Finite K := by
  have : Module.Finite F K := Module.finite_of_finrank_pos (by omega)
  exact Module.finite_of_finite F

private lemma charP_two_ext (F K : Type*) [Field F] [CharP F 2] [Field K] [Algebra F K] :
    CharP K 2 :=
  charP_of_injective_algebraMap (algebraMap F K).injective 2

section GeneralChar

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- In a quadratic extension `K / F` of finite fields, `|K| = |F|^2`. -/
theorem card_eq_sq_of_finrank_two [Fintype F] [Fintype K] (hKF : Module.finrank F K = 2) :
    Fintype.card K = Fintype.card F ^ 2 := by
  rw [Module.card_eq_pow_finrank (K := F) (V := K), hKF]

/-- Every element of a quadratic extension `K / F` is fixed by the `q^2`-power Frobenius map. -/
theorem frobenius_card_sq [Fintype F] (hKF : Module.finrank F K = 2) (x : K) :
    x ^ (Fintype.card F ^ 2) = x := by
  have : Finite K := finite_ext_of_finrank hKF
  let _ := Fintype.ofFinite K
  rw [← card_eq_sq_of_finrank_two hKF, FiniteField.pow_card]

/-- In a quadratic extension `K / F`, the `q`-power Frobenius involution satisfies
`(x ^ q) ^ q = x`. -/
theorem frobenius_card_comp_self [Fintype F] (hKF : Module.finrank F K = 2) (x : K) :
    (x ^ Fintype.card F) ^ Fintype.card F = x := by
  rw [← pow_mul, ← sq]; exact frobenius_card_sq hKF x

/-- Base-field elements are fixed by the `q`-power Frobenius map. -/
theorem frobenius_algebraMap [Fintype F] (a : F) :
    (algebraMap F K a) ^ Fintype.card F = algebraMap F K a := by
  rw [← map_pow, FiniteField.pow_card]

/-- In a quadratic extension `K / F`, `N_{K/F}(x) = x * x ^ q` inside `K`. -/
theorem norm_kf_eq_mul_frobenius [Fintype F] (hKF : Module.finrank F K = 2) (x : K) :
    algebraMap F K (Algebra.norm F x) = x * x ^ Fintype.card F := by
  have : Finite K := finite_ext_of_finrank hKF
  rw [FiniteField.algebraMap_norm_eq_prod_pow F K x, hKF, Finset.prod_range_succ,
    Finset.prod_range_one, pow_zero, pow_one, pow_one, Nat.card_eq_fintype_card, mul_comm]

/-- In a quadratic extension `K / F`, `N_{K/F}(x) = x ^ (q + 1)` inside `K`. -/
theorem norm_kf_eq_pow [Fintype F] (hKF : Module.finrank F K = 2) (x : K) :
    algebraMap F K (Algebra.norm F x) = x ^ (Fintype.card F + 1) := by
  rw [norm_kf_eq_mul_frobenius hKF, mul_comm, ← pow_succ]

/-- In a quadratic extension `K / F`, `Tr_{K/F}(x) = x + x ^ q` inside `K`. -/
theorem trace_kf_eq_add_frobenius [Fintype F] (hKF : Module.finrank F K = 2) (x : K) :
    algebraMap F K (Algebra.trace F K x) = x + x ^ Fintype.card F := by
  have : Finite K := finite_ext_of_finrank hKF
  rw [FiniteField.algebraMap_trace_eq_sum_pow F K x, hKF, Finset.sum_range_succ,
    Finset.sum_range_one, pow_zero, pow_one, pow_one, Nat.card_eq_fintype_card, add_comm]

/-- An element `u : K` belongs to the unit circle `S` iff `u ^ (q + 1) = 1`. -/
theorem mem_unitCircle_iff_pow [Fintype F] (hKF : Module.finrank F K = 2) {u : K} :
    u ∈ unitCircle F K ↔ u ^ (Fintype.card F + 1) = 1 := by
  rw [mem_unitCircle, ← (algebraMap F K).injective.eq_iff, norm_kf_eq_pow hKF, map_one]

/-- For `u ∈ unitCircle F K`, its conjugate equals its inverse: `u ^ q = u⁻¹`. -/
theorem frobenius_eq_inv_of_mem_unitCircle [Fintype F] (hKF : Module.finrank F K = 2) {u : K}
    (hu : u ∈ unitCircle F K) : u ^ Fintype.card F = u⁻¹ :=
  eq_inv_of_mul_eq_one_right <| by
    rw [← norm_kf_eq_mul_frobenius hKF, mem_unitCircle.mp hu, map_one]

/-- The unit circle subgroup `unitCircleSubgroup F K ≤ Kˣ` is cyclic. -/
theorem isCyclic_unitCircleSubgroup [Finite K] : IsCyclic (unitCircleSubgroup F K) := by
  let _ := Fintype.ofFinite K; exact inferInstance

/-- The unit circle subgroup `unitCircleSubgroup F K` has `Nat.card` equal to `q + 1`. -/
theorem natCard_unitCircleSubgroup [Fintype F] (hKF : Module.finrank F K = 2) :
    Nat.card (unitCircleSubgroup F K) = Fintype.card F + 1 := by
  classical
  have : Finite K := finite_ext_of_finrank hKF
  let _ := Fintype.ofFinite K
  let φ : Kˣ →* Fˣ := Units.map (Algebra.norm F (S := K) : K →* F)
  let e : Kˣ ⧸ unitCircleSubgroup F K ≃* Fˣ :=
    (unitCircleSubgroup_def F K) ▸
      QuotientGroup.quotientKerEquivOfSurjective φ (FiniteField.unitsMap_norm_surjective F K)
  have hmul := Subgroup.card_mul_index (unitCircleSubgroup F K)
  have hidx : (unitCircleSubgroup F K).index = Fintype.card F - 1 := by
    rw [Subgroup.index_eq_card, Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card,
      Fintype.card_units]
  have hKunits : Nat.card Kˣ = Fintype.card F ^ 2 - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, card_eq_sq_of_finrank_two hKF]
  have hq1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hprod : (Fintype.card F + 1) * (Fintype.card F - 1) = Fintype.card F ^ 2 - 1 := by
    zify [hq1.le, (Nat.one_le_pow 2 (Fintype.card F) Fintype.card_pos)]; ring
  rw [hidx, hKunits, ← hprod] at hmul
  exact Nat.mul_right_cancel (Nat.sub_pos_of_lt hq1) hmul

/-- The unit circle subgroup `unitCircleSubgroup F K` has cardinality `q + 1`. -/
theorem card_unitCircleSubgroup [Fintype F] (hKF : Module.finrank F K = 2)
    [Fintype (unitCircleSubgroup F K)] :
    Fintype.card (unitCircleSubgroup F K) = Fintype.card F + 1 := by
  rw [Fintype.card_eq_nat_card, natCard_unitCircleSubgroup hKF]

/-- The unit circle `unitCircle F K` has cardinality `q + 1`. -/
theorem ncard_unitCircle [Fintype F] (hKF : Module.finrank F K = 2) :
    (unitCircle F K).ncard = Fintype.card F + 1 := by
  have : Module.Finite F K := Module.finite_of_finrank_pos (by omega)
  let f : unitCircleSubgroup F K → K := fun u ↦ ((u : Kˣ) : K)
  have hrange : Set.range f = unitCircle F K := by
    ext u
    refine ⟨fun ⟨⟨v, hv⟩, h⟩ ↦ h ▸ mem_unitCircleSubgroup_iff_mem_unitCircle.mp hv, fun hu ↦ ?_⟩
    exact ⟨⟨Units.mk0 u (ne_zero_of_mem_unitCircle hu),
      mem_unitCircleSubgroup_iff_mem_unitCircle.mpr hu⟩, rfl⟩
  rw [← hrange, ← Set.image_univ,
    Set.ncard_image_of_injective _ (fun a b h ↦ Subtype.ext (Units.ext h)), Set.ncard_univ,
    natCard_unitCircleSubgroup hKF]

private lemma unitCircle_mul_mem {u v : K} (hu : u ∈ unitCircle F K) (hv : v ∈ unitCircle F K) :
    u * v ∈ unitCircle F K := by
  rw [mem_unitCircle, map_mul, mem_unitCircle.mp hu, mem_unitCircle.mp hv, mul_one]

private lemma unitCircle_inv_mem [Module.Finite F K] {u : K} (hu : u ∈ unitCircle F K) :
    u⁻¹ ∈ unitCircle F K := by
  rw [mem_unitCircle, Algebra.norm_inv, mem_unitCircle.mp hu, inv_one]

end GeneralChar

section CharTwoExtension

variable {F K : Type*} [Field F] [Finite F] [CharP F 2] [Field K] [Algebra F K]

/-- In characteristic `2`, `Tr_{K/F}(x) = 0` iff `x ∈ F`. -/
theorem trace_kf_eq_zero_iff (hKF : Module.finrank F K = 2) (x : K) :
    Algebra.trace F K x = 0 ↔ x ∈ Set.range (algebraMap F K) := by
  let _ := Fintype.ofFinite F
  have : CharP K 2 := charP_two_ext F K
  rw [← (algebraMap F K).injective.eq_iff, map_zero, trace_kf_eq_add_frobenius hKF,
    CharTwo.add_eq_zero, eq_comm, TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap]

/-- In characteristic `2`, `F ∩ S = {1}`. -/
theorem inter_range_algebraMap_unitCircle (hKF : Module.finrank F K = 2) (u : K) :
    u ∈ Set.range (algebraMap F K) ∧ u ∈ unitCircle F K ↔ u = 1 := by
  let _ := Fintype.ofFinite F
  have : CharP K 2 := charP_two_ext F K
  refine ⟨fun ⟨huF, huS⟩ ↦ ?_, fun h ↦ h ▸ ⟨⟨1, map_one _⟩, by rw [mem_unitCircle, map_one]⟩⟩
  have hpowq := (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap u).mpr huF
  have hsq : u ^ 2 = 1 := by
    calc
      u ^ 2 = u * u := sq u
      _ = u * u ^ Fintype.card F := by rw [hpowq]
      _ = u ^ (Fintype.card F + 1) := by rw [← pow_succ']
      _ = 1 := (mem_unitCircle_iff_pow hKF).mp huS
  have hsub_sq : (u - 1) ^ 2 = 0 := by
    rw [CharTwo.sub_eq_add, CharTwo.add_sq, hsq, one_pow, CharTwo.add_self_eq_zero]
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub_sq)

/-- Every nonzero element `x : K` admits a unique polar coordinate representation `x = λ u` with
`λ ∈ Fˣ` and `u ∈ unitCircle F K`. -/
theorem existsUnique_polarRep (hKF : Module.finrank F K = 2) {x : K} (hx : x ≠ 0) :
    ∃! p : F × K, p.1 ≠ 0 ∧ p.2 ∈ unitCircle F K ∧ x = algebraMap F K p.1 * p.2 := by
  have : Module.Finite F K := Module.finite_of_finrank_pos (by omega)
  obtain ⟨lam, hlam⟩ := FiniteField.isSquare_of_char_two (ringChar.eq F 2) (Algebra.norm F x)
  have hnorm_ne : Algebra.norm F x ≠ 0 := Algebra.norm_ne_zero_iff.mpr hx
  have hlam_ne : lam ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hlam
    exact hnorm_ne hlam
  let u : K := x * (algebraMap F K lam)⁻¹
  have hlamK_ne : algebraMap F K lam ≠ 0 := (map_ne_zero (algebraMap F K)).mpr hlam_ne
  have hu_mem : u ∈ unitCircle F K := by
    rw [mem_unitCircle, map_mul, Algebra.norm_inv, Algebra.norm_algebraMap, hKF, sq, ← hlam,
      mul_inv_cancel₀ hnorm_ne]
  have hx_eq : x = algebraMap F K lam * u := by
    dsimp [u]; rw [mul_left_comm, mul_inv_cancel₀ hlamK_ne, mul_one]
  refine ⟨(lam, u), ⟨hlam_ne, hu_mem, hx_eq⟩, fun ⟨lam', u'⟩ ⟨hlam'_ne, hu'_mem, hx'_eq⟩ ↦ ?_⟩
  have hu_ne : u ≠ 0 := ne_zero_of_mem_unitCircle hu_mem
  have hlam'K_ne : algebraMap F K lam' ≠ 0 := (map_ne_zero (algebraMap F K)).mpr hlam'_ne
  have hratio : u' * u⁻¹ = algebraMap F K (lam * lam'⁻¹) := by
    have heq : algebraMap F K lam * u = algebraMap F K lam' * u' := hx_eq.symm.trans hx'_eq
    rw [map_mul, map_inv₀]
    calc
      u' * u⁻¹ = (algebraMap F K lam')⁻¹ * (algebraMap F K lam' * u') * u⁻¹ := by
        rw [← mul_assoc, inv_mul_cancel₀ hlam'K_ne, one_mul]
      _ = algebraMap F K lam * (algebraMap F K lam')⁻¹ := by
        rw [← heq, mul_assoc, mul_assoc, mul_inv_cancel₀ hu_ne, mul_one, mul_comm]
  have hu_eq : u' = u := eq_of_mul_inv_eq_one <| (inter_range_algebraMap_unitCircle hKF _).mp
    ⟨⟨lam * lam'⁻¹, hratio.symm⟩, unitCircle_mul_mem hu'_mem (unitCircle_inv_mem hu_mem)⟩
  have hlam_eq : lam' = lam := (algebraMap F K).injective <| mul_right_cancel₀ hu_ne <| by
    rw [hu_eq] at hx'_eq; exact hx'_eq.symm.trans hx_eq
  exact Prod.ext hlam_eq hu_eq

end CharTwoExtension

end QuadraticExtension

/-! ### 2. Polar Point Partition and Projective Plane Counting in `PG(2, q)` -/

section ProjectivePlane

section Partition

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- An affine point `[(w, 1)]` never coincides with a point at infinity `[(u, 0)]`. -/
theorem affineToProj3_ne_kfProjEquiv_infty {ξ : K} (hξ : ξ ∉ Set.range (algebraMap F K))
    (hKF : Module.finrank F K = 2) (w u : K) (hu : u ≠ 0) :
    affineToProj3 hξ hKF w ≠ kfProjEquiv hξ hKF (inftyFieldPoint F u hu) := by
  intro heq
  rw [affineToProj3_def] at heq
  have hinj := (kfProjEquiv hξ hKF).injective heq
  rw [affineFieldPoint_def, inftyFieldPoint_def, Projectivization.mk_eq_mk_iff'] at hinj
  obtain ⟨c, hc⟩ := hinj
  have hsnd := congrArg Prod.snd hc
  simp at hsnd

/-- In characteristic `2`, the infinity embedding `u ↦ [(u, 0)]` is injective on `unitCircle F K`.
-/
theorem eq_of_inftyFieldPoint_eq_of_mem_unitCircle [Finite F] [CharP F 2]
    (hKF : Module.finrank F K = 2) {u₁ u₂ : K} (hu₁ : u₁ ∈ unitCircle F K)
    (hu₂ : u₂ ∈ unitCircle F K) (hu₁0 : u₁ ≠ 0) (hu₂0 : u₂ ≠ 0)
    (h : inftyFieldPoint F u₁ hu₁0 = inftyFieldPoint F u₂ hu₂0) : u₁ = u₂ := by
  have : Module.Finite F K := Module.finite_of_finrank_pos (by omega)
  rw [inftyFieldPoint_def, inftyFieldPoint_def, Projectivization.mk_eq_mk_iff] at h
  obtain ⟨c, hc⟩ := h
  have hfst : (c : F) • u₂ = u₁ := congrArg Prod.fst hc
  have hratio : u₁ * u₂⁻¹ = algebraMap F K (c : F) := by
    rw [← hfst, Algebra.smul_def, mul_assoc, mul_inv_cancel₀ hu₂0, mul_one]
  exact eq_of_mul_inv_eq_one <| (inter_range_algebraMap_unitCircle hKF _).mp
    ⟨⟨(c : F), hratio.symm⟩, unitCircle_mul_mem hu₁ (unitCircle_inv_mem hu₂)⟩

/-- Every point `P : ℙ F (Fin 3 → F)` is either `affineToProj3 hξ hKF w` for a unique `w : K`,
or `kfProjEquiv hξ hKF (inftyFieldPoint F u hu)` for a unique `u ∈ unitCircle F K` (and not both).
-/
theorem kfProjEquiv_mem_dichotomy [Finite F] [CharP F 2] {ξ : K}
    (hξ : ξ ∉ Set.range (algebraMap F K)) (hKF : Module.finrank F K = 2)
    (P : ℙ F (Fin 3 → F)) :
    Xor (∃! w : K, P = affineToProj3 hξ hKF w)
      (∃! u : K, u ∈ unitCircle F K ∧
        ∃ hu : u ≠ 0, P = kfProjEquiv hξ hKF (inftyFieldPoint F u hu)) := by
  have : Module.Finite F K := Module.finite_of_finrank_pos (by omega)
  generalize hQ : (kfProjEquiv hξ hKF).symm P = Q
  have hPQ : P = kfProjEquiv hξ hKF Q := by
    rw [← hQ, (kfProjEquiv hξ hKF).apply_symm_apply]
  clear hQ
  induction Q using Projectivization.ind with | h v hv =>
  rcases v with ⟨w₀, z₀⟩
  by_cases hz : z₀ = 0
  · subst hz
    obtain ⟨⟨lam, u⟩, ⟨_, hu_mem, hw_eq⟩, _⟩ :=
      existsUnique_polarRep hKF (fun hw ↦ hv (Prod.ext hw rfl))
    have hu_ne : u ≠ 0 := ne_zero_of_mem_unitCircle hu_mem
    have hQeq : Projectivization.mk F (w₀, (0 : F)) hv = inftyFieldPoint F u hu_ne := by
      rw [inftyFieldPoint_def, Projectivization.mk_eq_mk_iff']
      exact ⟨lam, Prod.ext (by dsimp; rw [Algebra.smul_def]; exact hw_eq.symm) (by simp)⟩
    have hPeq : P = kfProjEquiv hξ hKF (inftyFieldPoint F u hu_ne) := hPQ.trans (congrArg _ hQeq)
    refine Or.inr ⟨⟨u, ⟨hu_mem, hu_ne, hPeq⟩, fun u' ⟨hu'_mem, hu'_ne, hPeq'⟩ ↦ ?_⟩, ?_⟩
    · exact eq_of_inftyFieldPoint_eq_of_mem_unitCircle hKF hu'_mem hu_mem hu'_ne hu_ne
        ((kfProjEquiv hξ hKF).injective (hPeq'.symm.trans hPeq))
    · rintro ⟨w, hw, _⟩
      exact affineToProj3_ne_kfProjEquiv_infty hξ hKF w u hu_ne (hw.symm.trans hPeq)
  · let w : K := z₀⁻¹ • w₀
    have hQeq : Projectivization.mk F (w₀, z₀) hv = affineFieldPoint F w := by
      rw [affineFieldPoint_def, Projectivization.mk_eq_mk_iff']
      exact ⟨z₀, Prod.ext (by dsimp [w]; rw [smul_smul, mul_inv_cancel₀ hz, one_smul]) (by simp)⟩
    have hPeq : P = affineToProj3 hξ hKF w := by rw [hPQ, hQeq, affineToProj3_def]
    refine Or.inl ⟨⟨w, hPeq, fun w' hw' ↦ affineToProj3_injective hξ hKF (hw'.symm.trans hPeq)⟩,
      ?_⟩
    rintro ⟨u, ⟨_, hu_ne, hPu⟩, _⟩
    exact affineToProj3_ne_kfProjEquiv_infty hξ hKF w u hu_ne (hPeq.symm.trans hPu)

end Partition

section PlaneCounting

variable {F : Type*} [Field F]

/-- The projective plane `PG(2, q)` has `q^2 + q + 1` points. -/
theorem card_proj3_points [Fintype F] :
    Nat.card (ℙ F (Fin 3 → F)) = Fintype.card F ^ 2 + Fintype.card F + 1 := by
  rw [Projectivization.card_of_finrank F (Fin 3 → F) (Module.finrank_fin_fun F),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one,
    Nat.card_eq_fintype_card]; ring

/-- Every projective line `L` (`finrank F L = 2`) contains `q + 1` points. -/
theorem ncard_line_points [Fintype F] {V : Type*} [AddCommGroup V] [Module F V]
    (L : Submodule F V) (hL : Module.finrank F L = 2) :
    {P : ℙ F V | P.submodule ≤ L}.ncard = Fintype.card F + 1 := by
  let f : ℙ F L → ℙ F V := Projectivization.map L.subtype L.subtype_injective
  have hrange : Set.range f = {P : ℙ F V | P.submodule ≤ L} := by
    ext P
    induction P using Projectivization.ind with | h v hv =>
    refine ⟨?_, fun hsub ↦ ?_⟩
    · rintro ⟨Q, hQ⟩
      induction Q using Projectivization.ind with | h w hw =>
      dsimp only [f] at hQ
      rw [Projectivization.map_mk] at hQ
      rw [← hQ, Set.mem_ofPred_eq, Projectivization.submodule_mk,
        Submodule.span_singleton_le_iff_mem]
      exact w.2
    · rw [Set.mem_ofPred_eq, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
        at hsub
      exact ⟨Projectivization.mk F ⟨v, hsub⟩ (fun h ↦ hv (congrArg Subtype.val h)),
        by dsimp only [f]; rw [Projectivization.map_mk]; rfl⟩
  rw [← hrange, ← Set.image_univ, Set.ncard_image_of_injective _
    (Projectivization.map_injective L.subtype L.subtype_injective), Set.ncard_univ,
    Projectivization.card_of_finrank_two F L hL, Nat.card_eq_fintype_card]

/-- Through any two distinct points of `PG(2, q)`, there passes a unique projective line. -/
theorem exists_unique_line_of_ne {P Q : ℙ F (Fin 3 → F)} (hPQ : P ≠ Q) :
    ∃! L : Submodule F (Fin 3 → F),
      Module.finrank F L = 2 ∧ P.submodule ≤ L ∧ Q.submodule ≤ L := by
  let L : Submodule F (Fin 3 → F) := (Projectivization.joinLine P Q).submodule
  have hL2 : Module.finrank F L = 2 :=
    Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr hPQ
  have hPL : P.submodule ≤ L := by
    rw [← Submodule.mem_projectivization_iff_submodule_le,
      Projectivization.Subspace.submodule.symm_apply_apply]
    exact Projectivization.mem_joinLine_left P Q
  have hQL : Q.submodule ≤ L := by
    rw [← Submodule.mem_projectivization_iff_submodule_le,
      Projectivization.Subspace.submodule.symm_apply_apply]
    exact Projectivization.mem_joinLine_right P Q
  refine ⟨L, ⟨hL2, hPL, hQL⟩, fun L' ⟨hL'2, hPL', hQL'⟩ ↦
    Projectivization.line_unique hPQ L' L hL'2 hL2
      ((Submodule.mem_projectivization_iff_submodule_le L' P).mpr hPL')
      ((Submodule.mem_projectivization_iff_submodule_le L' Q).mpr hQL')
      ((Submodule.mem_projectivization_iff_submodule_le L P).mpr hPL)
      ((Submodule.mem_projectivization_iff_submodule_le L Q).mpr hQL)⟩

/-- Through every point `P` of `PG(2, q)`, there pass `q + 1` projective lines. -/
theorem ncard_lines_through_point [Fintype F] (P : ℙ F (Fin 3 → F)) :
    {L : Submodule F (Fin 3 → F) | Module.finrank F L = 2 ∧ P.submodule ≤ L}.ncard =
      Fintype.card F + 1 := by
  let S_lines : Set (Submodule F (Fin 3 → F)) :=
    {L : Submodule F (Fin 3 → F) | Module.finrank F L = 2 ∧ P.submodule ≤ L}
  let S_pts : Set (ℙ F (Module.Dual F (Fin 3 → F))) :=
    {q : ℙ F (Module.Dual F (Fin 3 → F)) | q.submodule ≤ P.submodule.dualAnnihilator}
  have hP_ann_dim : Module.finrank F P.submodule.dualAnnihilator = 2 := by
    have hsum := _root_.Subspace.finrank_add_finrank_dualAnnihilator_eq P.submodule
    rw [P.finrank_submodule, Module.finrank_fin_fun] at hsum; omega
  let ψ : ℙ F (Module.Dual F (Fin 3 → F)) → Submodule F (Fin 3 → F) :=
    fun q ↦ q.submodule.dualCoannihilator
  have hbij : Set.BijOn ψ S_pts S_lines := by
    refine ⟨fun q hq ↦ ⟨?_, fun v hv ↦ ?_⟩, fun q₁ _ q₂ _ heq ↦ ?_, ?_⟩
    · dsimp only [ψ]
      have hsum := _root_.Subspace.finrank_add_finrank_dualCoannihilator_eq q.submodule
      rw [q.finrank_submodule, Module.finrank_fin_fun] at hsum; omega
    · rw [Submodule.mem_dualCoannihilator]
      exact fun φ hφ ↦ (Submodule.mem_dualAnnihilator φ).mp (hq hφ) v hv
    · apply Projectivization.submodule_injective
      rw [← _root_.Subspace.dualCoannihilator_dualAnnihilator_eq (W := q₁.submodule),
        ← _root_.Subspace.dualCoannihilator_dualAnnihilator_eq (W := q₂.submodule)]
      exact congrArg Submodule.dualAnnihilator heq
    · rintro L ⟨hL2, hPL⟩
      have hLann_dim : Module.finrank F L.dualAnnihilator = 1 := by
        have hsum := _root_.Subspace.finrank_add_finrank_dualAnnihilator_eq L
        rw [hL2, Module.finrank_fin_fun] at hsum; omega
      let q := Projectivization.mk'' L.dualAnnihilator hLann_dim
      have hq_sub : q.submodule = L.dualAnnihilator :=
        Projectivization.submodule_mk'' L.dualAnnihilator hLann_dim
      refine ⟨q, fun φ hφ ↦ ?_, by dsimp [ψ]; rw [hq_sub,
        _root_.Subspace.dualAnnihilator_dualCoannihilator_eq]⟩
      rw [hq_sub, Submodule.mem_dualAnnihilator] at hφ
      exact (Submodule.mem_dualAnnihilator φ).mpr fun v hv ↦ hφ v (hPL hv)
  rw [← hbij.ncard_eq, ncard_line_points P.submodule.dualAnnihilator hP_ann_dim]

/-- Any two projective lines in `PG(2, q)` meet in at least one point. -/
theorem exists_nonempty_inter_of_lines {L₁ L₂ : Submodule F (Fin 3 → F)}
    (hL₁ : Module.finrank F L₁ = 2) (hL₂ : Module.finrank F L₂ = 2) :
    ∃ P : ℙ F (Fin 3 → F), P.submodule ≤ L₁ ∧ P.submodule ≤ L₂ := by
  have hlt : Module.finrank F (Fin 3 → F) <
      Module.finrank F L₁.projectivization.submodule +
        Module.finrank F L₂.projectivization.submodule := by
    rw [Projectivization.Subspace.submodule.apply_symm_apply,
      Projectivization.Subspace.submodule.apply_symm_apply, hL₁, hL₂, Module.finrank_fin_fun]
    omega
  obtain ⟨P, hP₁, hP₂⟩ := Projectivization.Subspace.nonempty_inter_of_finrank_lt_add hlt
  exact ⟨P, (Submodule.mem_projectivization_iff_submodule_le L₁ P).mp hP₁,
    (Submodule.mem_projectivization_iff_submodule_le L₂ P).mp hP₂⟩

/-- Any two distinct projective lines in `PG(2, q)` meet in a unique point. -/
theorem existsUnique_inter_of_lines_ne {L₁ L₂ : Submodule F (Fin 3 → F)}
    (hL₁ : Module.finrank F L₁ = 2) (hL₂ : Module.finrank F L₂ = 2) (hne : L₁ ≠ L₂) :
    ∃! P : ℙ F (Fin 3 → F), P.submodule ≤ L₁ ∧ P.submodule ≤ L₂ := by
  obtain ⟨P, hP₁, hP₂⟩ := exists_nonempty_inter_of_lines hL₁ hL₂
  refine ⟨P, ⟨hP₁, hP₂⟩, fun Q ⟨hQ₁, hQ₂⟩ ↦ ?_⟩
  by_contra hQP
  exact hne (Projectivization.line_unique hQP L₁ L₂ hL₁ hL₂
    ((Submodule.mem_projectivization_iff_submodule_le L₁ Q).mpr hQ₁)
    ((Submodule.mem_projectivization_iff_submodule_le L₁ P).mpr hP₁)
    ((Submodule.mem_projectivization_iff_submodule_le L₂ Q).mpr hQ₂)
    ((Submodule.mem_projectivization_iff_submodule_le L₂ P).mpr hP₂))

end PlaneCounting

end ProjectivePlane

/-! ### 3. The Regular Hyperoval `S ∪ {0}` -/

section RegularHyperoval

private lemma ncard_insert_zero_unitCircle {F K : Type*} [Field F] [Fintype F] [Field K]
    [Algebra F K] (hKF : Module.finrank F K = 2) :
    (insert (0 : K) (unitCircle F K)).ncard = Fintype.card F + 2 := by
  have : Finite K := finite_ext_of_finrank hKF
  have h0 : (0 : K) ∉ unitCircle F K := fun h ↦
    zero_ne_one (Algebra.norm_zero (R := F) (S := K) ▸ mem_unitCircle.mp h)
  rw [Set.ncard_insert_of_notMem h0 (Set.toFinite _), ncard_unitCircle hKF]

private lemma not_collinear_three_unitCircle_insert_zero {F K : Type*} [Field F] [Finite F]
    [CharP F 2] [Field K] [Algebra F K] {ξ : K} (hξ : ξ ∉ Set.range (algebraMap F K))
    (hKF : Module.finrank F K = 2) {w₁ w₂ w₃ : K}
    (hw₁ : w₁ ∈ insert (0 : K) (unitCircle F K))
    (hw₂ : w₂ ∈ insert (0 : K) (unitCircle F K))
    (hw₃ : w₃ ∈ insert (0 : K) (unitCircle F K))
    (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h23 : w₂ ≠ w₃)
    {L : Submodule F (Fin 3 → F)} (hL : Module.finrank F L = 2)
    (hP₁ : (affineToProj3 hξ hKF w₁).submodule ≤ L)
    (hP₂ : (affineToProj3 hξ hKF w₂).submodule ≤ L)
    (hP₃ : (affineToProj3 hξ hKF w₃).submodule ≤ L) : False := by
  let _ := Fintype.ofFinite F
  have : Module.Finite F K := Module.finite_of_finrank_pos (by omega)
  have hP12 : affineToProj3 hξ hKF w₁ ≠ affineToProj3 hξ hKF w₂ :=
    (affineToProj3_injective hξ hKF).ne h12
  have : Module.Finite F L := Module.finite_of_finrank_eq_succ hL
  have hL_eq : (affineToProj3 hξ hKF w₁).submodule ⊔ (affineToProj3 hξ hKF w₂).submodule = L :=
    Submodule.eq_of_le_of_finrank_eq (sup_le hP₁ hP₂) <| by
      rw [← Projectivization.submodule_joinLine,
        Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr hP12, hL]
  have hsub : ∀ w : K, (affineToProj3 hξ hKF w).submodule = F ∙ kfLinearEquiv hξ hKF (w, 1) :=
    fun w ↦ by
      rw [affineToProj3_def, affineFieldPoint_def, kfProjEquiv_mk, Projectivization.submodule_mk]
  have hv_mem : kfLinearEquiv hξ hKF (w₃, 1) ∈
      F ∙ kfLinearEquiv hξ hKF (w₁, 1) ⊔ F ∙ kfLinearEquiv hξ hKF (w₂, 1) := by
    rw [← hsub w₁, ← hsub w₂, hL_eq]
    exact hP₃ (by rw [hsub w₃]; exact Submodule.mem_span_singleton_self _)
  obtain ⟨v₁, hv₁, v₂, hv₂, hsum⟩ := Submodule.mem_sup.mp hv_mem
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv₁
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hv₂
  have hpair : a • (w₁, (1 : F)) + b • (w₂, (1 : F)) = (w₃, (1 : F)) :=
    (kfLinearEquiv hξ hKF).injective (by rw [map_add, map_smul, map_smul]; exact hsum)
  have hw_eq : a • w₁ + b • w₂ = w₃ := congrArg Prod.fst hpair
  have hab : a + b = 1 := by simpa using congrArg Prod.snd hpair
  have hc_zero : ∀ {u₁ u₂ : K} {c : F}, u₁ ∈ unitCircle F K → u₂ ∈ unitCircle F K →
      u₁ ≠ u₂ → c • u₁ = u₂ → False := fun {u₁ u₂ c} hu₁ hu₂ hu12 hcu ↦ hu12 <| Eq.symm <|
    eq_of_mul_inv_eq_one <| (inter_range_algebraMap_unitCircle hKF _).mp
      ⟨⟨c, by rw [← hcu, Algebra.smul_def, mul_assoc,
          mul_inv_cancel₀ (ne_zero_of_mem_unitCircle hu₁), mul_one]⟩,
        unitCircle_mul_mem hu₂ (unitCircle_inv_mem hu₁)⟩
  have hcharK : CharP K 2 := charP_two_ext F K
  rcases hw₃ with rfl | hu₃
  · rcases hw₁ with rfl | hu₁; · exact h13 rfl
    rcases hw₂ with rfl | hu₂; · exact h23 rfl
    have ha_ne : a ≠ 0 := by
      rintro rfl
      rw [zero_add] at hab
      rw [zero_smul, zero_add, hab, one_smul] at hw_eq
      exact ne_zero_of_mem_unitCircle hu₂ hw_eq
    have hrel : (a⁻¹ * b) • w₂ = w₁ := by
      have h1 : a • w₁ = b • w₂ := CharTwo.add_eq_zero.mp hw_eq
      rw [mul_smul, ← h1, smul_smul, inv_mul_cancel₀ ha_ne, one_smul]
    exact hc_zero hu₂ hu₁ h12.symm hrel
  · rcases hw₁ with rfl | hu₁
    · rcases hw₂ with rfl | hu₂; · exact h12 rfl
      rw [smul_zero, zero_add] at hw_eq; exact hc_zero hu₂ hu₃ h23 hw_eq
    rcases hw₂ with rfl | hu₂
    · rw [smul_zero, add_zero] at hw_eq; exact hc_zero hu₁ hu₃ h13 hw_eq
    have ha_ne : a ≠ 0 := by
      rintro rfl
      rw [zero_add] at hab
      rw [zero_smul, zero_add, hab, one_smul] at hw_eq
      exact h23 hw_eq
    have hb_ne : b ≠ 0 := by
      rintro rfl
      rw [add_zero] at hab
      rw [zero_smul, add_zero, hab, one_smul] at hw_eq
      exact h13 hw_eq
    have hw₁q : w₁ ^ Fintype.card F = w₁⁻¹ := frobenius_eq_inv_of_mem_unitCircle hKF hu₁
    have hw₂q : w₂ ^ Fintype.card F = w₂⁻¹ := frobenius_eq_inv_of_mem_unitCircle hKF hu₂
    have hnorm3' : (a • w₁ + b • w₂) * (a • w₁⁻¹ + b • w₂⁻¹) = 1 := by
      have hq : w₃ ^ Fintype.card F = a • w₁⁻¹ + b • w₂⁻¹ := by
        rw [← hw_eq]
        simpa [FiniteField.coe_frobeniusAlgHom, hw₁q, hw₂q] using
          map_add (FiniteField.frobeniusAlgHom F K) (a • w₁) (b • w₂)
      rw [← hq, hw_eq, ← norm_kf_eq_mul_frobenius hKF, mem_unitCircle.mp hu₃, map_one]
    have hab_sq : a ^ 2 + b ^ 2 = (1 : F) := by rw [← CharTwo.add_sq, hab, one_pow]
    have hexp : (a • w₁ + b • w₂) * (a • w₁⁻¹ + b • w₂⁻¹) =
        algebraMap F K (a ^ 2 + b ^ 2) +
          algebraMap F K (a * b) * (w₁ * w₂⁻¹ + w₂ * w₁⁻¹) := by
      simp only [Algebra.smul_def, map_add, map_mul, map_pow]
      have h1 : w₁ * w₁⁻¹ = 1 := mul_inv_cancel₀ (ne_zero_of_mem_unitCircle hu₁)
      have h2 : w₂ * w₂⁻¹ = 1 := mul_inv_cancel₀ (ne_zero_of_mem_unitCircle hu₂)
      linear_combination (algebraMap F K a ^ 2) * h1 + (algebraMap F K b ^ 2) * h2
    rw [hnorm3', hab_sq, map_one] at hexp
    have htr : Algebra.trace F K (w₁ * w₂⁻¹) = 0 := by
      have htr_val : algebraMap F K (Algebra.trace F K (w₁ * w₂⁻¹)) = w₁ * w₂⁻¹ + w₂ * w₁⁻¹ := by
        have hinv : (w₂⁻¹) ^ Fintype.card F = w₂ := by rw [inv_pow, hw₂q, inv_inv]
        rw [trace_kf_eq_add_frobenius hKF, mul_pow, hw₁q, hinv, mul_comm w₁⁻¹ w₂]
      have hzero : algebraMap F K (a * b * Algebra.trace F K (w₁ * w₂⁻¹)) = 0 := by
        rw [map_mul, htr_val,
          ← CharTwo.add_cancel_left (1 : K) (algebraMap F K (a * b) * (w₁ * w₂⁻¹ + w₂ * w₁⁻¹)),
          ← hexp, CharTwo.add_self_eq_zero]
      exact (mul_eq_zero.mp ((algebraMap F K).injective
        (hzero.trans (map_zero _).symm))).resolve_left (mul_ne_zero ha_ne hb_ne)
    exact h12 (eq_of_mul_inv_eq_one ((inter_range_algebraMap_unitCircle hKF _).mp
      ⟨(trace_kf_eq_zero_iff hKF _).mp htr, unitCircle_mul_mem hu₁ (unitCircle_inv_mem hu₂)⟩))

/-- `S ∪ {0}` embedded via `affineToProj3 hξ hKF` is a hyperoval in `PG(2, 2^m)`. -/
theorem isHyperoval_affineToProj3_unitCircle_insert_zero {F K : Type*}
    [Field F] [Fintype F] [CharP F 2] [Field K] [Algebra F K]
    {ξ : K} (hξ : ξ ∉ Set.range (algebraMap F K)) (hKF : Module.finrank F K = 2) :
    IsHyperoval F (affineToProj3 hξ hKF '' insert (0 : K) (unitCircle F K)) := by
  classical
  rw [isHyperoval_iff]
  refine ⟨?_, fun L hL ↦ ?_⟩
  · rw [Set.ncard_image_of_injective _ (affineToProj3_injective hξ hKF),
      ncard_insert_zero_unitCircle hKF]
  · let A : Set (ℙ F (Fin 3 → F)) :=
      {P | P ∈ affineToProj3 hξ hKF '' insert (0 : K) (unitCircle F K) ∧ P.submodule ≤ L}
    by_contra hgt
    have h2 : 2 < A.ncard := Nat.lt_of_not_le hgt
    let s : Finset (ℙ F (Fin 3 → F)) := A.toFinite.toFinset
    have hs_card : 2 < s.card := by simpa [s, Set.ncard_eq_toFinset_card A A.toFinite] using h2
    obtain ⟨P₁, hP₁s, P₂, hP₂s, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
    have h_er_pos : 0 < ((s.erase P₁).erase P₂).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12.symm, hP₂s⟩),
        Finset.card_erase_of_mem hP₁s]; omega
    obtain ⟨P₃, hP₃er⟩ := Finset.card_pos.mp h_er_pos
    have hP₃s : P₃ ∈ s := Finset.erase_subset _ _ (Finset.erase_subset _ _ hP₃er)
    have hA : ∀ {P}, P ∈ s → P ∈ A := fun hP ↦ (Set.Finite.mem_toFinset _).mp hP
    obtain ⟨⟨w₁, hw₁, rfl⟩, hL₁⟩ := hA hP₁s
    obtain ⟨⟨w₂, hw₂, rfl⟩, hL₂⟩ := hA hP₂s
    obtain ⟨⟨w₃, hw₃, rfl⟩, hL₃⟩ := hA hP₃s
    exact not_collinear_three_unitCircle_insert_zero hξ hKF hw₁ hw₂ hw₃
      (fun h ↦ h12 (congrArg _ h))
      (fun h ↦ (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hP₃er)).symm (congrArg _ h))
      (fun h ↦ (Finset.ne_of_mem_erase hP₃er).symm (congrArg _ h)) hL hL₁ hL₂ hL₃

private lemma norm_kf_add {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
    (hKF : Module.finrank F K = 2) (x y : K) :
    Algebra.norm F (x + y) =
      Algebra.norm F x + Algebra.norm F y + Algebra.trace F K (x * y ^ Fintype.card F) := by
  apply (algebraMap F K).injective
  simp only [map_add, norm_kf_eq_mul_frobenius hKF, trace_kf_eq_add_frobenius hKF]
  have hfq : (x + y) ^ Fintype.card F = x ^ Fintype.card F + y ^ Fintype.card F := by
    simpa [FiniteField.coe_frobeniusAlgHom] using map_add (FiniteField.frobeniusAlgHom F K) x y
  have hprodq : (x * y ^ Fintype.card F) ^ Fintype.card F = x ^ Fintype.card F * y := by
    rw [mul_pow, frobenius_card_comp_self hKF]
  rw [hfq, hprodq]; ring

private noncomputable def polarCoordLinearMap (F : Type*) {K : Type*} [Field F] [Field K]
    [Algebra F K] (ξ : K) : (Fin 3 → F) →ₗ[F] K where
  toFun v := algebraMap F K (v 0) + v 1 • ξ
  map_add' v w := by simp only [Pi.add_apply, map_add, add_smul]; abel
  map_smul' a v := by
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, Algebra.smul_def]; ring

private noncomputable def polarNormCompanionBilin (F : Type*) {K : Type*} [Field F] [Fintype F]
    [Field K] [Algebra F K] (ξ : K) : LinearMap.BilinForm F (Fin 3 → F) :=
  LinearMap.mk₂ F
    (fun v w ↦ Algebra.trace F K (polarCoordLinearMap F ξ v *
      (polarCoordLinearMap F ξ w) ^ Fintype.card F))
    (fun v₁ v₂ w ↦ by rw [map_add, add_mul, map_add])
    (fun a v w ↦ by rw [map_smul, smul_mul_assoc, map_smul, smul_eq_mul])
    (fun v w₁ w₂ ↦ by
      let φ := FiniteField.frobeniusAlgHom F K
      change Algebra.trace F K (polarCoordLinearMap F ξ v *
        φ (polarCoordLinearMap F ξ (w₁ + w₂))) = _
      rw [map_add, map_add, mul_add, map_add]; rfl)
    (fun a v w ↦ by
      let φ := FiniteField.frobeniusAlgHom F K
      change Algebra.trace F K (polarCoordLinearMap F ξ v *
        φ (polarCoordLinearMap F ξ (a • w))) = _
      rw [map_smul, map_smul, mul_smul_comm, map_smul, smul_eq_mul]; rfl)

private noncomputable def polarHyperovalQuadForm (F : Type*) {K : Type*} [Field F] [Fintype F]
    [CharP F 2] [Field K] [Algebra F K] (hKF : Module.finrank F K = 2) (ξ : K) :
    QuadraticForm F (Fin 3 → F) where
  toFun v := Algebra.norm F (polarCoordLinearMap F ξ v) + v 2 ^ 2
  toFun_smul a v := by
    have : Module.Finite F K := Module.finite_of_finrank_pos (by omega)
    rw [map_smul, Algebra.smul_def, map_mul, Algebra.norm_algebraMap, hKF, Pi.smul_apply,
      smul_eq_mul, mul_pow, ← sq, smul_eq_mul]; ring
  exists_companion' := by
    refine ⟨polarNormCompanionBilin F ξ, fun v w ↦ ?_⟩
    change Algebra.norm F (polarCoordLinearMap F ξ (v + w)) + (v 2 + w 2) ^ 2 = _
    rw [map_add, norm_kf_add hKF, CharTwo.add_sq]
    change _ = (Algebra.norm F (polarCoordLinearMap F ξ v) + v 2 ^ 2) +
      (Algebra.norm F (polarCoordLinearMap F ξ w) + w 2 ^ 2) + polarNormCompanionBilin F ξ v w
    dsimp only [polarNormCompanionBilin, LinearMap.mk₂_apply]; ring

private lemma polarHyperovalQuadForm_apply {F K : Type*} [Field F] [Fintype F] [CharP F 2]
    [Field K] [Algebra F K] (hKF : Module.finrank F K = 2) (ξ : K) (v : Fin 3 → F) :
    polarHyperovalQuadForm F hKF ξ v =
      Algebra.norm F (algebraMap F K (v 0) + v 1 • ξ) + v 2 ^ 2 := rfl

private lemma polarHyperovalQuadForm_polarBilin_apply {F K : Type*} [Field F] [Fintype F]
    [CharP F 2] [Field K] [Algebra F K] (hKF : Module.finrank F K = 2) (ξ : K)
    (v w : Fin 3 → F) :
    (polarHyperovalQuadForm F hKF ξ).polarBilin v w =
      Algebra.trace F K ((algebraMap F K (v 0) + v 1 • ξ) *
        (algebraMap F K (w 0) + w 1 • ξ) ^ Fintype.card F) := by
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar,
    polarHyperovalQuadForm_apply, polarHyperovalQuadForm_apply, polarHyperovalQuadForm_apply,
    Pi.add_apply, Pi.add_apply, Pi.add_apply, map_add (algebraMap F K), add_smul, CharTwo.add_sq]
  have hre : algebraMap F K (v 0) + algebraMap F K (w 0) + (v 1 • ξ + w 1 • ξ) =
      (algebraMap F K (v 0) + v 1 • ξ) + (algebraMap F K (w 0) + w 1 • ξ) := by abel
  rw [hre, norm_kf_add hKF]; ring

/-- `S ∪ {0}` embedded via `affineToProj3 hξ hKF` is a regular hyperoval (hyperconic) in
`PG(2, 2^m)`. -/
theorem isRegularHyperoval_affineToProj3_unitCircle_insert_zero {F K : Type*}
    [Field F] [Finite F] [CharP F 2] [Field K] [Algebra F K]
    {ξ : K} (hξ : ξ ∉ Set.range (algebraMap F K)) (hKF : Module.finrank F K = 2) :
    IsRegularHyperoval F (affineToProj3 hξ hKF '' insert (0 : K) (unitCircle F K)) := by
  let _ := Fintype.ofFinite F
  have : Module.Finite F K := Module.finite_of_finrank_pos (by omega)
  rw [isRegularHyperoval_iff]
  let Q := polarHyperovalQuadForm F hKF ξ
  let N : ℙ F (Fin 3 → F) := affineToProj3 hξ hKF 0
  have hker_iff : ∀ v : Fin 3 → F, v ∈ Q.polarBilin.ker ↔ v 0 = 0 ∧ v 1 = 0 := by
    refine fun v ↦ ⟨fun hv ↦ ?_, fun ⟨hv0, hv1⟩ ↦ ?_⟩
    · have hLv0 : algebraMap F K (v 0) + v 1 • ξ = 0 := by
        by_contra hne
        let y : K := ((algebraMap F K (v 0) + v 1 • ξ)⁻¹ * ξ) ^ Fintype.card F
        let w : Fin 3 → F := ![(polarBasis hξ hKF).repr y 0, (polarBasis hξ hKF).repr y 1, 0]
        have hwq : (algebraMap F K (w 0) + w 1 • ξ) ^ Fintype.card F =
            (algebraMap F K (v 0) + v 1 • ξ)⁻¹ * ξ := by
          dsimp only [w]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [← eq_polarBasis_repr hξ hKF y]
          exact frobenius_card_comp_self hKF _
        have hzero : Q.polarBilin v w = 0 :=
          congrFun (congrArg DFunLike.coe (LinearMap.mem_ker.mp hv)) w
        rw [polarHyperovalQuadForm_polarBilin_apply, hwq, ← mul_assoc,
          mul_inv_cancel₀ hne, one_mul, trace_kf_eq_zero_iff hKF] at hzero
        exact hξ hzero
      have h01 := polarBasis_repr_add_smul hξ hKF (v 0) (v 1)
      rw [hLv0, LinearEquiv.map_zero] at h01
      simp only [Finsupp.zero_apply] at h01
      exact ⟨h01.1.symm, h01.2.symm⟩
    · rw [LinearMap.mem_ker]; apply LinearMap.ext; intro w
      rw [LinearMap.zero_apply, polarHyperovalQuadForm_polarBilin_apply, hv0, hv1, map_zero,
        zero_smul, add_zero, zero_mul, map_zero]
  have hN_ker : N.submodule = Q.polarBilin.ker := by
    have hN_eq : N = Projectivization.mk F ![0, 0, 1] (fun h ↦ one_ne_zero (congrFun h 2)) := by
      dsimp [N]; rw [affineToProj3_eq_mk]; congr 1; ext i; fin_cases i <;> simp
    rw [hN_eq, Projectivization.submodule_mk]; ext v
    rw [hker_iff, Submodule.mem_span_singleton]
    refine ⟨fun ⟨c, hc⟩ ↦ hc ▸ ⟨by simp, by simp⟩, fun ⟨hv0, hv1⟩ ↦ ⟨v 2, ?_⟩⟩
    ext i; fin_cases i <;> simp [hv0, hv1]
  have hQ_rad : Q.radical = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    obtain ⟨hv0, hv1⟩ := (hker_iff v).mp (QuadraticMap.radical_le_ker_polarBilin hv)
    have hvQ := (QuadraticMap.mem_radical_iff'.mp hv).1
    rw [polarHyperovalQuadForm_apply, hv0, hv1, map_zero, zero_smul, add_zero,
      Algebra.norm_zero, zero_add, sq_eq_zero_iff] at hvQ
    ext i; fin_cases i <;> assumption
  have hQ_rank : Module.rank F Q.polarBilin.ker ≤ 1 := by
    rw [← hN_ker, ← N.submodule.finrank_eq_rank, N.finrank_submodule, Nat.cast_one]
  have hQ_eval : ∀ w : K, ∀ z : F,
      Q (kfLinearEquiv hξ hKF (w, z)) = Algebra.norm F w + z ^ 2 := fun w z ↦ by
    rw [kfLinearEquiv_apply, polarHyperovalQuadForm_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← eq_polarBasis_repr hξ hKF w]
  refine ⟨Q, ⟨hQ_rad, hQ_rank⟩, N, hN_ker, ?_⟩
  ext P; constructor
  · rintro ⟨w, rfl | hwS, rfl⟩
    · exact Or.inr rfl
    · refine Or.inl ?_
      rw [Set.mem_ofPred_eq, affineToProj3_def, affineFieldPoint_def, kfProjEquiv_mk,
        quadraticForm_rep_eq_zero_iff F Q, hQ_eval, mem_unitCircle.mp hwS, one_pow,
        CharTwo.add_self_eq_zero]
  · rintro (hQ0 | rfl)
    · rcases kfProjEquiv_mem_dichotomy hξ hKF P with
        ⟨⟨w, rfl, _⟩, _⟩ | ⟨⟨u, ⟨_, hu0, rfl⟩, _⟩, _⟩
      · have hw0 : Q (kfLinearEquiv hξ hKF (w, 1)) = 0 := by
          rw [Set.mem_ofPred_eq, affineToProj3_def, affineFieldPoint_def, kfProjEquiv_mk] at hQ0
          exact (quadraticForm_rep_eq_zero_iff F Q
            ((kfLinearEquiv hξ hKF).map_ne_zero_iff.mpr (by simp))).mp hQ0
        rw [hQ_eval, one_pow, CharTwo.add_eq_zero] at hw0
        exact ⟨w, Or.inr (mem_unitCircle.mpr hw0), rfl⟩
      · exfalso
        have huQ0 : Q (kfLinearEquiv hξ hKF (u, 0)) = 0 := by
          rw [Set.mem_ofPred_eq, inftyFieldPoint_def, kfProjEquiv_mk] at hQ0
          exact (quadraticForm_rep_eq_zero_iff F Q
            ((kfLinearEquiv hξ hKF).map_ne_zero_iff.mpr
              (fun h ↦ hu0 (congrArg Prod.fst h)))).mp hQ0
        rw [hQ_eval, zero_pow (by norm_num : 2 ≠ 0), add_zero] at huQ0
        exact Algebra.norm_ne_zero_iff.mpr hu0 huQ0
    · exact ⟨0, Or.inl rfl, rfl⟩

end RegularHyperoval

end Papers.arxiv_2012_09399

end
