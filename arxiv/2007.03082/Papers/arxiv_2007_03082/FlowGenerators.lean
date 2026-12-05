module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Włodzimierz Bryc, Jacek Wesołowski,
   Agnieszka Zięba, "Flows in near algebras with applications to harnesses", arXiv:2007.03082,
   https://arxiv.org/abs/2007.03082, DOI: https://doi.org/10.4064/cm8549-1-2022. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2007_03082.TwoWayFlows

/-!
# Flow Generators and the Two-Way Flow Characterization

Formalization of the second half of Section 3 (`main.tex` lines 649--788) of
Bryc--Wesołowski--Zięba (*Flows in near algebras with applications to harnesses*,
`arXiv:2007.03082v3`), establishing the complete equivalence between flow generators and two-way
flows:

1. **Flow generators (Definition 3.7, Eq. (3.17))**:
   `DoubleNearAlgebra.IsFlowGenerator` (`isFlowGenerator_def`, `isFlowGenerator_iff`).
2. **Sufficient condition (Proposition 3.8, Eq. (3.18))**:
   `DoubleNearAlgebra.isFlowGenerator_of_suff`.
3. **Generator characterization theorem (Theorem 3.9)**:
   `DoubleNearAlgebra.isTwoWayFlow_of_isFlowGenerator` (sufficiency),
   `DoubleNearAlgebra.isFlowGenerator_of_isTwoWayFlow` (necessity), and
   `DoubleNearAlgebra.isTwoWayFlow_iff_isFlowGenerator` (equivalence).

## Main declarations

- `DoubleNearAlgebra.IsFlowGenerator`, `DoubleNearAlgebra.isFlowGenerator_def`,
  `DoubleNearAlgebra.isFlowGenerator_iff`
- `DoubleNearAlgebra.isFlowGenerator_of_suff`
- `DoubleNearAlgebra.isTwoWayFlow_of_isFlowGenerator`,
  `DoubleNearAlgebra.isFlowGenerator_of_isTwoWayFlow`,
  `DoubleNearAlgebra.isTwoWayFlow_iff_isFlowGenerator`

## Source correspondence

- `main.tex` (Section 3, lines 649--788):
  - Definition 3.7, Eq. (3.17): `IsFlowGenerator`, `isFlowGenerator_def`,
    `isFlowGenerator_iff`
  - Proposition 3.8, Eqs. (3.18), (3.15), (3.19):
    `isFlowGenerator_of_suff`
  - Theorem 3.9, Eqs. (3.20)--(3.22):
    `isTwoWayFlow_of_isFlowGenerator`, `isFlowGenerator_of_isTwoWayFlow`,
    `isTwoWayFlow_iff_isFlowGenerator`
-/

@[expose] public section

namespace Papers.arxiv_2007_03082

namespace DoubleNearAlgebra

open DoubleMonoid (lone rone lmul_assoc lone_lmul lmul_lone rmul_assoc rone_rmul rmul_rone)

/-! ### 1. Flow generator predicate -/

section FlowGeneratorDef

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [DoubleMonoid V]

/-- An element `h : V` is a *flow generator* if `quadCurve h u` is `⋉`-invertible for all
`u > 0`, `w_{ru} = hu.inv ⋉ quadCurve h r` is `⋊`-invertible for all `0 < r < u`, and for
`0 < r < s < u` the product `wrs.inv ⋊ wsuL.inv` is `⋉`-invertible with
`wru.inv ⋊ wsuL.val = z.inv`. -/
def IsFlowGenerator (h : V) : Prop :=
  (∀ u : ℝ, 0 < u → IsLUnit (quadCurve h u)) ∧
  (∀ r u : ℝ, 0 < r → r < u → ∀ hu : LUnit V, hu.val = quadCurve h u →
    IsRUnit (hu.inv ⋉ quadCurve h r)) ∧
  (∀ r s u : ℝ, 0 < r → r < s → s < u →
    ∀ (hs hu : LUnit V), hs.val = quadCurve h s → hu.val = quadCurve h u →
    ∀ (wrs wru : RUnit V) (wsuL : LUnit V),
      wrs.val = hs.inv ⋉ quadCurve h r → wru.val = hu.inv ⋉ quadCurve h r →
      wsuL.val = hu.inv ⋉ quadCurve h s →
      ∃ z : LUnit V, z.val = wrs.inv ⋊ wsuL.inv ∧ wru.inv ⋊ wsuL.val = z.inv)

/-- Definitional expansion of `DoubleNearAlgebra.IsFlowGenerator`. -/
theorem isFlowGenerator_def (h : V) :
    IsFlowGenerator h =
      ((∀ u : ℝ, 0 < u → IsLUnit (quadCurve h u)) ∧
        (∀ r u : ℝ, 0 < r → r < u → ∀ hu : LUnit V, hu.val = quadCurve h u →
          IsRUnit (hu.inv ⋉ quadCurve h r)) ∧
        (∀ r s u : ℝ, 0 < r → r < s → s < u →
          ∀ (hs hu : LUnit V), hs.val = quadCurve h s → hu.val = quadCurve h u →
          ∀ (wrs wru : RUnit V) (wsuL : LUnit V),
            wrs.val = hs.inv ⋉ quadCurve h r → wru.val = hu.inv ⋉ quadCurve h r →
            wsuL.val = hu.inv ⋉ quadCurve h s →
            ∃ z : LUnit V, z.val = wrs.inv ⋊ wsuL.inv ∧ wru.inv ⋊ wsuL.val = z.inv)) := rfl

@[simp, grind =] theorem isFlowGenerator_iff (h : V) :
    IsFlowGenerator h ↔
      (∀ u : ℝ, 0 < u → IsLUnit (quadCurve h u)) ∧
      (∀ r u : ℝ, 0 < r → r < u → ∀ hu : LUnit V, hu.val = quadCurve h u →
        IsRUnit (hu.inv ⋉ quadCurve h r)) ∧
      (∀ r s u : ℝ, 0 < r → r < s → s < u →
        ∀ (hs hu : LUnit V), hs.val = quadCurve h s → hu.val = quadCurve h u →
        ∀ (wrs wru : RUnit V) (wsuL : LUnit V),
          wrs.val = hs.inv ⋉ quadCurve h r → wru.val = hu.inv ⋉ quadCurve h r →
          wsuL.val = hu.inv ⋉ quadCurve h s →
          ∃ z : LUnit V, z.val = wrs.inv ⋊ wsuL.inv ∧ wru.inv ⋊ wsuL.val = z.inv) := Iff.rfl

end FlowGeneratorDef

/-! ### 2. Sufficient condition and generator characterization -/

private theorem triple_smul_eq {V : Type*} [AddCommGroup V] [Module ℝ V] {u v w : V}
    {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ} (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) :
    a₁ • u + b₁ • v + c₁ • w = a₂ • u + b₂ • v + c₂ • w := by rw [ha, hb, hc]

private theorem lunit_w_inv_eq {V : Type*} [DoubleMonoid V] {a b w : LUnit V}
    (hw : w.val = b.inv ⋉ a.val) : w.inv = a.inv ⋉ b.val := by
  have h : w = b⁻¹ * a := LUnit.ext hw
  rw [h]; simp only [LUnit.mul_inv_field, LUnit.inv_inv_field]

private theorem quadCurve_weighted_elim {V : Type*} [AddCommGroup V] [Module ℝ V]
    [DoubleMonoid V] (h : V) {r s u : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) (hu : u ≠ 0)
    (hrs : r ≠ s) (hru : r ≠ u) :
    quadCurve h u = ((u * (u - r)) / (s * (s - r))) • quadCurve h s -
      ((u * (u - s)) / (r * (s - r))) • quadCurve h r + (((u - r) * (u - s)) / (r * s)) • rone := by
  have hsr : s - r ≠ 0 := sub_ne_zero.mpr hrs.symm; have hur : u - r ≠ 0 := sub_ne_zero.mpr hru.symm
  have hsc := congrArg (fun z : V ↦ ((u * (u - r)) / (s * (s - r))) • z)
    (quadCurve_weightedThreePoint h (s := s) hr hu hru)
  simp only [smul_sub, smul_add, smul_smul,
    show u * (u - r) / (s * (s - r)) * (s * (u - s) / (r * (u - r))) =
      u * (u - s) / (r * (s - r)) by field_simp [hs, hsr, hur, hr],
    show u * (u - r) / (s * (s - r)) * (s * (s - r) / (u * (u - r))) = 1 by
      field_simp [hs, hsr, hu, hur],
    show u * (u - r) / (s * (s - r)) * ((u - s) * (s - r) / (r * u)) =
      (u - r) * (u - s) / (r * s) by field_simp [hs, hsr, hr, hu], one_smul] at hsc
  have hsc2 := congrArg (fun z : V ↦ z - (u * (u - s) / (r * (s - r))) • quadCurve h r +
    ((u - r) * (u - s) / (r * s)) • rone) hsc.symm
  rwa [show (u * (u - s) / (r * (s - r))) • quadCurve h r + quadCurve h u -
      ((u - r) * (u - s) / (r * s)) • rone - (u * (u - s) / (r * (s - r))) • quadCurve h r +
      ((u - r) * (u - s) / (r * s)) • rone = quadCurve h u by abel] at hsc2

private theorem quadCurve_fourPoint_elim {V : Type*} [AddCommGroup V] [Module ℝ V]
    [DoubleMonoid V] (h : V) {r s t u : ℝ} (hrs : r ≠ s) (hrt : r ≠ t) (hru : r ≠ u)
    (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u) :
    quadCurve h t = ((t - s) * (t - r) / ((u - s) * (u - r))) • quadCurve h u +
      ((t - r) * (u - t) / ((s - r) * (u - s))) • quadCurve h s -
      ((t - s) * (u - t) / ((s - r) * (u - r))) • quadCurve h r := by
  have hsr : s - r ≠ 0 := sub_ne_zero.mpr hrs.symm; have htr : t - r ≠ 0 := sub_ne_zero.mpr hrt.symm
  have hur : u - r ≠ 0 := sub_ne_zero.mpr hru.symm; have hus : u - s ≠ 0 := sub_ne_zero.mpr hsu.symm
  have hut : u - t ≠ 0 := sub_ne_zero.mpr htu.symm
  have h4sc := congrArg (fun z : V ↦ ((u - t) * (t - s) * (t - r)) • z)
    (quadCurve_fourPoint h hrs hrt hru hst hsu htu)
  simp only [smul_add, smul_smul,
    show (u - t) * (t - s) * (t - r) * ((u - t) * (u - s) * (u - r))⁻¹ =
      (t - s) * (t - r) / ((u - s) * (u - r)) by field_simp [hut, hus, hur],
    show (u - t) * (t - s) * (t - r) * ((u - s) * (t - s) * (s - r))⁻¹ =
      (t - r) * (u - t) / ((s - r) * (u - s)) by field_simp [hus, hsr],
    show (u - t) * (t - s) * (t - r) * ((u - r) * (t - r) * (s - r))⁻¹ =
      (t - s) * (u - t) / ((s - r) * (u - r)) by field_simp [hur, htr, hsr],
    mul_inv_cancel₀ (mul_ne_zero (mul_ne_zero hut (sub_ne_zero.mpr hst.symm)) htr),
    one_smul] at h4sc
  simpa only [add_comm (((t - s) * (u - t) / ((s - r) * (u - r))) • quadCurve h r) (quadCurve h t),
    add_sub_cancel_right] using
    congrArg (fun z : V ↦ z - ((t - s) * (u - t) / ((s - r) * (u - r))) • quadCurve h r) h4sc.symm

private theorem flow_eq_linear_of_generator {V : Type*} [AddCommGroup V] [Module ℝ V]
    [DoubleMonoid V] [DoubleNearAlgebra ℝ V] {h : V} {x : ℝ → ℝ → ℝ → V}
    (hx : ∀ r s u : ℝ, 0 ≤ r → r < s → s < u → ∀ hu : LUnit V, hu.val = quadCurve h u →
      ∀ wru : RUnit V, wru.val = hu.inv ⋉ quadCurve h r →
        x s r u = wru.inv ⋊ (hu.inv ⋉ quadCurve h s))
    {r s u : ℝ} (hr : 0 ≤ r) (hrs : r < s) (hsu : s < u)
    {hu : LUnit V} (hhu : hu.val = quadCurve h u)
    {wru : RUnit V} (hwru : wru.val = hu.inv ⋉ quadCurve h r) :
    x s r u = ((u - s) * (s - r)) • (wru.inv ⋊ (hu.inv ⋉ h)) +
      ((s - r) / (u - r)) • lone + ((u - s) / (u - r)) • rone := by
  have hus : u - s ≠ 0 := sub_ne_zero.mpr hsu.ne'; have hsr : s - r ≠ 0 := sub_ne_zero.mpr hrs.ne'
  have hur : u - r ≠ 0 := sub_ne_zero.mpr (hrs.trans hsu).ne'
  have hst2 : ((u - r) / ((u - s) * (s - r))) • x s r u - (u - s)⁻¹ • lone - (s - r)⁻¹ • rone =
      (u - r) • (wru.inv ⋊ (hu.inv ⋉ h)) := by
    rw [← show (u - s)⁻¹ + (s - r)⁻¹ = (u - r) / ((u - s) * (s - r)) by
        field_simp [hus, hsr]; ring, add_smul,
      ← structure_expr_eq_of_generator hx hr hrs hsu hhu hwru]
    simp only [smul_sub]; abel
  have hsc := congrArg (fun z : V ↦ (((u - s) * (s - r)) / (u - r)) • z) hst2
  simp only [smul_sub, smul_smul,
    show (u - s) * (s - r) / (u - r) * ((u - r) / ((u - s) * (s - r))) = 1 by
      field_simp [hus, hsr, hur],
    show (u - s) * (s - r) / (u - r) * (u - s)⁻¹ = (s - r) / (u - r) by field_simp [hus, hur],
    show (u - s) * (s - r) / (u - r) * (s - r)⁻¹ = (u - s) / (u - r) by field_simp [hsr, hur],
    show (u - s) * (s - r) / (u - r) * (u - r) = (u - s) * (s - r) by field_simp [hur],
    one_smul] at hsc
  rw [← hsc]; abel

/-- Sufficient criterion for flow generators: if `quadCurve h u` is `⋉`-invertible for `u > 0`,
`w_{ru}` is `⋊`-invertible and `w_{ru}⁻¹` is `⋉`-invertible for `0 < r < u`, and
`(u * (u - r))⁻¹ • (w_{ru}⁻¹)⁻¹ + (r * u)⁻¹ • lone - (r * (u - r))⁻¹ • rone` is independent of
`u > r`, then `h` is a flow generator. -/
theorem isFlowGenerator_of_suff {V : Type*} [AddCommGroup V] [Module ℝ V]
    [DoubleMonoid V] [DoubleNearAlgebra ℝ V] {h : V}
    (hL : ∀ u : ℝ, 0 < u → IsLUnit (quadCurve h u))
    (hR : ∀ r u : ℝ, 0 < r → r < u → ∀ hu : LUnit V, hu.val = quadCurve h u →
      IsRUnit (hu.inv ⋉ quadCurve h r))
    (hwL : ∀ r u : ℝ, 0 < r → r < u → ∀ hu : LUnit V, hu.val = quadCurve h u →
      ∀ wru : RUnit V, wru.val = hu.inv ⋉ quadCurve h r → IsLUnit wru.inv)
    (hinv : ∀ r s u : ℝ, 0 < r → r < s → r < u →
      ∀ hs hu : LUnit V, hs.val = quadCurve h s → hu.val = quadCurve h u →
      ∀ wrs wru : RUnit V, wrs.val = hs.inv ⋉ quadCurve h r →
        wru.val = hu.inv ⋉ quadCurve h r →
      ∀ zrs zru : LUnit V, zrs.val = wrs.inv → zru.val = wru.inv →
      (s * (s - r))⁻¹ • zrs.inv + (r * s)⁻¹ • lone - (r * (s - r))⁻¹ • rone =
        (u * (u - r))⁻¹ • zru.inv + (r * u)⁻¹ • lone - (r * (u - r))⁻¹ • rone) :
    IsFlowGenerator h := by
  refine ⟨hL, hR, ?_⟩; intro r s u hr hrs hsu hs hu hhs hhu wrs wru wsuL hwrs hwru hwsuL
  have hs_pos : 0 < s := hr.trans hrs; have hu_pos : 0 < u := hs_pos.trans hsu
  have hsr : s - r ≠ 0 := sub_ne_zero.mpr hrs.ne'
  have hur : u - r ≠ 0 := sub_ne_zero.mpr (hrs.trans hsu).ne'
  let zrs := (hwL r s hr hrs hs hhs wrs hwrs).unit
  let zru := (hwL r u hr (hrs.trans hsu) hu hhu wru hwru).unit
  have hzrs : zrs.val = wrs.inv := IsLUnit.unit_val _
  have hzru : zru.val = wru.inv := IsLUnit.unit_val _
  have heq := hinv r s u hr hrs (hrs.trans hsu) hs hu hhs hhu wrs wru hwrs hwru zrs zru hzrs hzru
  let α : ℝ := (s * (s - r)) / (u * (u - r)); let β : ℝ := -((u - s) * (s - r)) / (r * u)
  let γ : ℝ := (s * (u - s)) / (r * (u - r))
  have hzrs_inv : zrs.inv = α • zru.inv + β • lone + γ • rone := by
    have hsc := congrArg (fun z : V ↦ (s * (s - r)) • z) heq
    simp only [smul_sub, smul_add, smul_smul, mul_inv_cancel₀ (mul_ne_zero hs_pos.ne' hsr),
      one_smul] at hsc
    have hsc' := congrArg (fun z : V ↦ z - (s * (s - r) * (r * s)⁻¹) • lone +
      (s * (s - r) * (r * (s - r))⁻¹) • rone) hsc
    rw [show zrs.inv + (s * (s - r) * (r * s)⁻¹) • lone - (s * (s - r) * (r * (s - r))⁻¹) • rone -
        (s * (s - r) * (r * s)⁻¹) • lone + (s * (s - r) * (r * (s - r))⁻¹) • rone =
        zrs.inv by abel] at hsc'
    rw [hsc', ← show s * (s - r) * (u * (u - r))⁻¹ = α by dsimp [α]; field_simp [hu_pos.ne', hur],
      ← show s * (s - r) * (r * u)⁻¹ - s * (s - r) * (r * s)⁻¹ = β by
        dsimp [β]; field_simp [hr.ne', hs_pos.ne', hu_pos.ne']; ring,
      ← show s * (s - r) * (r * (s - r))⁻¹ - s * (s - r) * (r * (u - r))⁻¹ = γ by
        dsimp [γ]; field_simp [hr.ne', hsr, hur]; ring]
    simp only [sub_smul]; abel
  have hu₂_unit : IsLUnit (β • (zru⁻¹).inv + α • lone + γ • rone) := by
    apply isLUnit_smul_add_smul_add_smul_right (zru⁻¹) α β γ
    left; have hsub := isLUnit_add_rone zrs.isLUnit_inv (-γ); rw [hzrs_inv] at hsub
    simpa only [neg_smul, add_assoc, add_neg_cancel, add_zero, ← LUnit.inv_val zru] using hsub
  let u₂ := hu₂_unit.unit
  have hu₂_val : u₂.val = β • wru.inv + α • lone + γ • rone := by
    rw [hu₂_unit.unit_val, LUnit.inv_inv_field, hzru]
  have hu₂_eq : u₂.val = wru.inv ⋊ wsuL.val := by
    have hw_inner : wsuL.val = α • lone + γ • wru.val + β • rone := by
      rw [hwsuL, quadCurve_weightedThreePoint h (s := s) hr.ne' hu_pos.ne' (hrs.trans hsu).ne,
        DoubleNearAlgebra.lmul_sub ℝ, DoubleNearAlgebra.lmul_add ℝ, DoubleNearAlgebra.lmul_smul,
        DoubleNearAlgebra.lmul_smul, DoubleNearAlgebra.lmul_smul, DoubleNearAlgebra.lmul_rone ℝ,
        ← hhu, hu.inv_lmul_val, ← hwru,
        show ∀ (a b c : ℝ) (v1 v2 v3 : V), a • v1 + b • v2 - c • v3 = b • v2 + a • v1 + (-c) • v3
          from fun _ _ _ _ _ _ ↦ by rw [neg_smul, sub_eq_add_neg]; abel]
      exact triple_smul_eq (by rfl) (by rfl) (by dsimp [β]; simp only [neg_div])
    rw [hw_inner, DoubleNearAlgebra.rmul_add ℝ, DoubleNearAlgebra.rmul_add ℝ,
      DoubleNearAlgebra.rmul_smul, DoubleNearAlgebra.rmul_smul, DoubleNearAlgebra.rmul_smul,
      DoubleNearAlgebra.rmul_lone ℝ, wru.inv_rmul_val, rmul_rone, hu₂_val]; abel
  have hrecip := smul_linv_add_smul_linv_add_smul_rone_eq_lone (zru⁻¹) α β γ
    (u₁ := zrs⁻¹) (u₂ := u₂) (by rw [LUnit.inv_val, LUnit.inv_val, hzrs_inv])
    (by rw [LUnit.inv_inv_field, hzru, hu₂_val])
  rw [LUnit.inv_inv_field, hzrs] at hrecip
  have hα_ne : α ≠ 0 := div_ne_zero (mul_ne_zero hs_pos.ne' hsr) (mul_ne_zero hu_pos.ne' hur)
  have hu₂_inv : u₂.inv = wrs.inv ⋊ wsuL.inv := by
    have hsc := congrArg (fun z : V ↦ α⁻¹ • z) hrecip
    simp only [smul_add, smul_smul, inv_mul_cancel₀ hα_ne, one_smul] at hsc
    rw [lunit_w_inv_eq (a := hs) (b := hu) (w := wsuL) (by rw [hwsuL, hhs]), hhu,
      quadCurve_weighted_elim h hr.ne' hs_pos.ne' hu_pos.ne' hrs.ne (hrs.trans hsu).ne,
      DoubleNearAlgebra.lmul_add ℝ, DoubleNearAlgebra.lmul_sub ℝ, DoubleNearAlgebra.lmul_smul,
      DoubleNearAlgebra.lmul_smul, DoubleNearAlgebra.lmul_smul, DoubleNearAlgebra.lmul_rone ℝ,
      ← hhs, hs.inv_lmul_val, ← hwrs, DoubleNearAlgebra.rmul_add ℝ, DoubleNearAlgebra.rmul_sub ℝ,
      DoubleNearAlgebra.rmul_smul, DoubleNearAlgebra.rmul_smul, DoubleNearAlgebra.rmul_smul,
      DoubleNearAlgebra.rmul_lone ℝ, wrs.inv_rmul_val, rmul_rone,
      show u₂.inv = α⁻¹ • lone - (α⁻¹ * β) • wrs.inv - (α⁻¹ * γ) • rone by rw [← hsc]; abel,
      sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, ← neg_smul, ← neg_smul,
      show -(α⁻¹ * β) = ((u - r) * (u - s)) / (r * s) by
        dsimp [α, β]; field_simp [hs_pos.ne', hsr, hr.ne', hu_pos.ne'],
      show -(α⁻¹ * γ) = -((u * (u - s)) / (r * (s - r))) by
        dsimp [α, γ]; field_simp [hs_pos.ne', hsr, hr.ne', hu_pos.ne'],
      show α⁻¹ = (u * (u - r)) / (s * (s - r)) by dsimp [α]; field_simp, neg_smul]
    abel_nf
  exact ⟨u₂⁻¹, by rw [LUnit.inv_val, hu₂_inv], by rw [LUnit.inv_inv_field, hu₂_eq]⟩

private theorem flow_threePoint_elim {V : Type*} [AddCommGroup V] [Module ℝ V]
    [DoubleMonoid V] [DoubleNearAlgebra ℝ V] {h : V} {x : ℝ → ℝ → ℝ → V}
    (hx : ∀ r s u : ℝ, 0 ≤ r → r < s → s < u → ∀ hu : LUnit V, hu.val = quadCurve h u →
      ∀ wru : RUnit V, wru.val = hu.inv ⋉ quadCurve h r →
        x s r u = wru.inv ⋊ (hu.inv ⋉ quadCurve h s))
    {r s t u : ℝ} (hr : 0 ≤ r) (hrs : r < s) (hst : s < t) (htu : t < u)
    {hu : LUnit V} (hhu : hu.val = quadCurve h u)
    {wru : RUnit V} (hwru : wru.val = hu.inv ⋉ quadCurve h r) :
    x t r u = ((t - r) * (u - t) / ((s - r) * (u - s))) • x s r u +
      ((t - r) * (t - s) / ((u - s) * (u - r))) • lone -
      ((t - s) * (u - t) / ((s - r) * (u - r))) • rone := by
  have hus : u - s ≠ 0 := sub_ne_zero.mpr (hst.trans htu).ne'
  have hsr : s - r ≠ 0 := sub_ne_zero.mpr hrs.ne'
  have hur : u - r ≠ 0 := sub_ne_zero.mpr (hrs.trans (hst.trans htu)).ne'
  have htr : t - r ≠ 0 := sub_ne_zero.mpr (hrs.trans hst).ne'
  have hS : ((u - t) / (u - s)) • x s r u + (((t - s) * (s - r)) / ((u - s) * (u - r))) • lone =
      (((t - s) * (u - t)) / ((t - r) * (u - r))) • rone + ((s - r) / (t - r)) • x t r u := by
    rw [flow_eq_linear_of_generator hx hr hrs (hst.trans htu) hhu hwru,
      flow_eq_linear_of_generator hx hr (hrs.trans hst) htu hhu hwru]
    simp only [smul_add, smul_smul]
    have hrL : ∀ (a b c d : ℝ) (S : V), a • S + b • lone + c • rone + d • lone =
        a • S + (b + d) • lone + c • rone := fun _ _ _ _ _ ↦ by rw [add_smul]; abel
    have hrR : ∀ (a b c d : ℝ) (S : V), a • rone + (b • S + c • lone + d • rone) =
        b • S + c • lone + (a + d) • rone := fun _ _ _ _ _ ↦ by rw [add_smul]; abel
    rw [hrL, hrR]; exact triple_smul_eq (by field_simp [hus, htr])
      (by field_simp [hus, hur, htr]; ring) (by field_simp [hus, hur, htr]; ring)
  have hsc := congrArg (fun z : V ↦ ((t - r) / (s - r)) • z) hS
  simp only [smul_add, smul_smul,
    show (t - r) / (s - r) * ((u - t) / (u - s)) = (t - r) * (u - t) / ((s - r) * (u - s)) by
      field_simp [hsr, hus],
    show (t - r) / (s - r) * ((t - s) * (s - r) / ((u - s) * (u - r))) =
      (t - r) * (t - s) / ((u - s) * (u - r)) by field_simp [hsr, hus, hur],
    show (t - r) / (s - r) * ((t - s) * (u - t) / ((t - r) * (u - r))) =
      (t - s) * (u - t) / ((s - r) * (u - r)) by field_simp [htr, hsr, hur],
    show (t - r) / (s - r) * ((s - r) / (t - r)) = 1 by field_simp [htr, hsr], one_smul] at hsc
  simpa only [add_comm (((t - s) * (u - t) / ((s - r) * (u - r))) • rone) (x t r u),
    add_sub_cancel_right] using
    congrArg (fun z : V ↦ z - ((t - s) * (u - t) / ((s - r) * (u - r))) • rone) hsc.symm

private theorem flow_linear_diff_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    {S lone rone : V} {r s t u : ℝ} (htr : t - r ≠ 0) (hur : u - r ≠ 0) :
    ((s - r) / (t - r)) • (((u - t) * (t - r)) • S + ((t - r) / (u - r)) • lone +
      ((u - t) / (u - r)) • rone) + ((t - s) / (t - r)) • rone =
    (((u - s) * (s - r)) • S + ((s - r) / (u - r)) • lone + ((u - s) / (u - r)) • rone) -
      ((t - s) * (s - r)) • S := by
  simp only [smul_add, smul_smul, add_assoc]
  have h1 : ∀ (a b c d : ℝ), a • S + (b • lone + (c • rone + d • rone)) =
      a • S + b • lone + (c + d) • rone := fun _ _ _ _ ↦ by rw [add_smul]; abel
  have h2 : ∀ (a b c d : ℝ), a • S + (b • lone + c • rone) - d • S =
      (a - d) • S + b • lone + c • rone := fun _ _ _ _ ↦ by rw [sub_smul]; abel
  rw [h1, h2]; exact triple_smul_eq (by field_simp [htr]; ring) (by field_simp [htr, hur])
    (by field_simp [htr, hur]; ring)

/-- Sufficiency: any family `x` generated by a flow generator `h : V` is a two-way flow. -/
theorem isTwoWayFlow_of_isFlowGenerator {V : Type*} [AddCommGroup V] [Module ℝ V]
    [DoubleMonoid V] [DoubleNearAlgebra ℝ V] {h : V} (hg : IsFlowGenerator h)
    {x : ℝ → ℝ → ℝ → V}
    (hx : ∀ r s u : ℝ, 0 ≤ r → r < s → s < u → ∀ hu : LUnit V, hu.val = quadCurve h u →
      ∀ wru : RUnit V, wru.val = hu.inv ⋉ quadCurve h r →
        x s r u = wru.inv ⋊ (hu.inv ⋉ quadCurve h s)) :
    IsTwoWayFlow x := by
  have hpart := isPartialTwoWayFlow_of_generator hg.1 hg.2.1 hx
  refine ⟨?_, ?_, hpart.2.2.1⟩
  · intro r s u hr hrs hsu; refine ⟨?_, hpart.1 r s u hr hrs hsu⟩
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · exact hpart.2.2.2.1 s u hrs hsu
    · let hs := (hg.1 s (hr_pos.trans hrs)).unit
      let hu := (hg.1 u ((hr_pos.trans hrs).trans hsu)).unit
      have hhs : hs.val = quadCurve h s := IsLUnit.unit_val _
      have hhu : hu.val = quadCurve h u := IsLUnit.unit_val _
      let wru := (hg.2.1 r u hr_pos (hrs.trans hsu) hu hhu).unit
      let wsuL : LUnit V := hu⁻¹ * hs
      have hwsuL : wsuL.val = hu.inv ⋉ quadCurve h s := by rw [LUnit.mul_val, LUnit.inv_val, hhs]
      obtain ⟨z, _, hz_inv⟩ := hg.2.2 r s u hr_pos hrs hsu hs hu hhs hhu
        (hg.2.1 r s hr_pos hrs hs hhs).unit wru wsuL (IsRUnit.unit_val _) (IsRUnit.unit_val _) hwsuL
      rw [hx r s u hr hrs hsu hu hhu wru (IsRUnit.unit_val _), ← hwsuL, hz_inv]; exact z.isLUnit_inv
  · intro r s t u hr hrs hst htu; refine ⟨hpart.2.1 r s t u hr hrs hst htu, ?_⟩
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · exact hpart.2.2.2.2 s t u hrs hst htu
    · let hs := (hg.1 s (hr_pos.trans hrs)).unit
      let ht := (hg.1 t ((hr_pos.trans hrs).trans hst)).unit
      let hu := (hg.1 u (((hr_pos.trans hrs).trans hst).trans htu)).unit
      have hhs : hs.val = quadCurve h s := IsLUnit.unit_val _
      have hht : ht.val = quadCurve h t := IsLUnit.unit_val _
      have hhu : hu.val = quadCurve h u := IsLUnit.unit_val _
      let wrs := (hg.2.1 r s hr_pos hrs hs hhs).unit
      let wrt := (hg.2.1 r t hr_pos (hrs.trans hst) ht hht).unit
      let wru := (hg.2.1 r u hr_pos (hrs.trans (hst.trans htu)) hu hhu).unit
      have hwrs : wrs.val = hs.inv ⋉ quadCurve h r := IsRUnit.unit_val _
      have hwrt : wrt.val = ht.inv ⋉ quadCurve h r := IsRUnit.unit_val _
      have hwru : wru.val = hu.inv ⋉ quadCurve h r := IsRUnit.unit_val _
      let wsuL : LUnit V := hu⁻¹ * hs; let wstL : LUnit V := ht⁻¹ * hs
      have hwsuL : wsuL.val = hu.inv ⋉ quadCurve h s := by rw [LUnit.mul_val, LUnit.inv_val, hhs]
      have hwstL : wstL.val = ht.inv ⋉ quadCurve h s := by rw [LUnit.mul_val, LUnit.inv_val, hhs]
      obtain ⟨zsru, hzsru_val, hzsru_inv⟩ := hg.2.2 r s u hr_pos hrs (hst.trans htu)
        hs hu hhs hhu wrs wru wsuL hwrs hwru hwsuL
      obtain ⟨zsrt, hzsrt_val, hzsrt_inv⟩ := hg.2.2 r s t hr_pos hrs hst
        hs ht hhs hht wrs wrt wstL hwrs hwrt hwstL
      have hx_sru : x s r u = zsru.inv := by
        rw [hx r s u hr hrs (hst.trans htu) hu hhu wru hwru, ← hwsuL, hzsru_inv]
      have hx_srt : x s r t = zsrt.inv := by
        rw [hx r s t hr hrs hst ht hht wrt hwrt, ← hwstL, hzsrt_inv]
      have hprod : zsru.val ⋉ x t r u = zsrt.val := by
        have hstep1 : zsru.val ⋉ x t r u = ((t - s) * (t - r) / ((u - s) * (u - r))) • zsru.val +
            ((t - r) * (u - t) / ((s - r) * (u - s))) • lone -
            ((t - s) * (u - t) / ((s - r) * (u - r))) • rone := by
          conv_lhs => rw [flow_threePoint_elim hx hr hrs hst htu hhu hwru]
          rw [DoubleNearAlgebra.lmul_sub ℝ, DoubleNearAlgebra.lmul_add ℝ,
            DoubleNearAlgebra.lmul_smul, DoubleNearAlgebra.lmul_smul, DoubleNearAlgebra.lmul_smul,
            hx_sru, zsru.val_lmul_inv, lmul_lone, DoubleNearAlgebra.lmul_rone ℝ,
            add_comm (((t - r) * (u - t) / ((s - r) * (u - s))) • lone), mul_comm (t - s) (t - r)]
        rw [hstep1, hzsru_val, lunit_w_inv_eq (a := hs) (b := hu) (w := wsuL) (by rw [hwsuL, hhs]),
          hhu, hzsrt_val, lunit_w_inv_eq (a := hs) (b := ht) (w := wstL) (by rw [hwstL, hhs]), hht,
          quadCurve_fourPoint_elim h hrs.ne (hrs.trans hst).ne (hrs.trans (hst.trans htu)).ne
            hst.ne (hst.trans htu).ne htu.ne]
        simp only [DoubleNearAlgebra.lmul_sub ℝ, DoubleNearAlgebra.lmul_add ℝ,
          DoubleNearAlgebra.lmul_smul, ← hhs, hs.inv_lmul_val, ← hwrs,
          DoubleNearAlgebra.rmul_sub ℝ, DoubleNearAlgebra.rmul_add ℝ,
          DoubleNearAlgebra.rmul_smul, wrs.inv_rmul_val, DoubleNearAlgebra.rmul_lone ℝ]
      calc x t r u ⋉ x s r t = (zsru.inv ⋉ (zsru.val ⋉ x t r u)) ⋉ zsrt.inv := by
            rw [hx_srt, ← lmul_assoc zsru.inv, zsru.inv_lmul_val, lone_lmul]
        _ = zsru.inv ⋉ ((zsru.val ⋉ x t r u) ⋉ zsrt.inv) := lmul_assoc _ _ _
        _ = x s r u := by rw [hprod, zsrt.val_lmul_inv, lmul_lone, ← hx_sru]

/-- Necessity: if a family `x` generated by `h` is a two-way flow, then `h` is a flow
generator. -/
theorem isFlowGenerator_of_isTwoWayFlow {V : Type*} [AddCommGroup V] [Module ℝ V]
    [DoubleMonoid V] [DoubleNearAlgebra ℝ V] {h : V}
    (hL : ∀ u : ℝ, 0 < u → IsLUnit (quadCurve h u))
    (hR : ∀ r u : ℝ, 0 < r → r < u → ∀ hu : LUnit V, hu.val = quadCurve h u →
      IsRUnit (hu.inv ⋉ quadCurve h r))
    {x : ℝ → ℝ → ℝ → V}
    (hx_repr : ∀ r s u : ℝ, 0 ≤ r → r < s → s < u → ∀ hu : LUnit V, hu.val = quadCurve h u →
      ∀ wru : RUnit V, wru.val = hu.inv ⋉ quadCurve h r →
        x s r u = wru.inv ⋊ (hu.inv ⋉ quadCurve h s))
    (hx : IsTwoWayFlow x) : IsFlowGenerator h := by
  refine ⟨hL, hR, ?_⟩; intro r t u hr hrt htu ht hu hht hhu wrt wru wtuL hwrt hwru hwtuL
  let s : ℝ := (r + t) / 2; have hrs : r < s := by dsimp [s]; linarith
  have hst : s < t := by dsimp [s]; linarith
  have htr : t - r ≠ 0 := sub_ne_zero.mpr hrt.ne'
  have hur : u - r ≠ 0 := sub_ne_zero.mpr (hrt.trans htu).ne'
  have hut : u - t ≠ 0 := sub_ne_zero.mpr htu.ne'
  have hx_sru := flow_eq_linear_of_generator hx_repr hr.le hrs (hst.trans htu) hhu hwru
  have hx_tru := flow_eq_linear_of_generator hx_repr hr.le hrt htu hhu hwru
  have hflow2 := (hx.2.1 r s t u hr.le hrs hst htu).2
  rw [flow_eq_linear_of_generator hx_repr hr.le hrs hst hht hwrt, DoubleNearAlgebra.lmul_add ℝ,
    DoubleNearAlgebra.lmul_add ℝ, DoubleNearAlgebra.lmul_smul, DoubleNearAlgebra.lmul_smul,
    DoubleNearAlgebra.lmul_smul, lmul_lone, DoubleNearAlgebra.lmul_rone ℝ] at hflow2
  have heq_sru : x t r u ⋉ (wrt.inv ⋊ (ht.inv ⋉ h)) = wru.inv ⋊ (hu.inv ⋉ h) := by
    have h1 := hflow2; conv_lhs at h1 => lhs; rhs; rw [hx_tru]
    rw [hx_sru, add_assoc, flow_linear_diff_eq htr hur] at h1
    have h1' := congrArg (fun z : V ↦ z + ((t - s) * (s - r)) • (wru.inv ⋊ (hu.inv ⋉ h))) h1
    rw [add_assoc (((t - s) * (s - r)) • (x t r u ⋉ _)), sub_add_cancel,
      add_comm (((u - s) * (s - r)) • (wru.inv ⋊ (hu.inv ⋉ h)) + _ + _)] at h1'
    simpa only [smul_smul, inv_mul_cancel₀ (mul_ne_zero (sub_ne_zero.mpr hst.ne')
      (sub_ne_zero.mpr hrs.ne')), one_smul] using
      congrArg (fun z : V ↦ ((t - s) * (s - r))⁻¹ • z) (add_right_cancel h1')
  have hS_xtru : wru.inv ⋊ (hu.inv ⋉ h) = ((u - t) * (t - r))⁻¹ • x t r u -
      ((u - t) * (u - r))⁻¹ • lone - ((t - r) * (u - r))⁻¹ • rone := by
    have hsc := congrArg (fun z : V ↦ ((u - t) * (t - r))⁻¹ • z) hx_tru
    simp only [smul_add, smul_smul,
      show ((u - t) * (t - r))⁻¹ * ((u - t) * (t - r)) = 1 from
        inv_mul_cancel₀ (mul_ne_zero hut htr), one_smul,
      show ((u - t) * (t - r))⁻¹ * ((t - r) / (u - r)) = ((u - t) * (u - r))⁻¹ by
        field_simp [hut, htr, hur],
      show ((u - t) * (t - r))⁻¹ * ((u - t) / (u - r)) = ((t - r) * (u - r))⁻¹ by
        field_simp [hut, htr, hur]] at hsc
    rw [hsc]; abel
  let xtruL := (hx.1 r t u hr.le hrt htu).1.unit
  have hxtruL : xtruL.val = x t r u := IsLUnit.unit_val _
  have hxtru_inv_eq : xtruL.inv = wrt.inv ⋊ wtuL.inv := by
    have hcancel := congrArg (fun z : V ↦ xtruL.inv ⋉ z) (by
      rw [hxtruL, heq_sru, hS_xtru]
      simp only [DoubleNearAlgebra.lmul_sub ℝ, DoubleNearAlgebra.lmul_smul,
        ← hxtruL, xtruL.val_lmul_inv, lmul_lone, DoubleNearAlgebra.lmul_rone ℝ] :
      xtruL.val ⋉ (wrt.inv ⋊ (ht.inv ⋉ h)) = xtruL.val ⋉
        (((u - t) * (t - r))⁻¹ • lone - ((u - t) * (u - r))⁻¹ • xtruL.inv -
          ((t - r) * (u - r))⁻¹ • rone))
    simp only [← lmul_assoc, xtruL.inv_lmul_val, lone_lmul] at hcancel
    have hsolve := congrArg (fun z : V ↦ ((u - t) * (u - r)) • z) hcancel
    simp only [smul_sub, smul_smul, mul_inv_cancel₀ (mul_ne_zero hut hur), one_smul,
      show (u - t) * (u - r) * ((u - t) * (t - r))⁻¹ = (u - r) / (t - r) by
        field_simp [hut, hur, htr],
      show (u - t) * (u - r) * ((t - r) * (u - r))⁻¹ = (u - t) / (t - r) by
        field_simp [hut, hur, htr]] at hsolve
    have h3pt : quadCurve h u = ((u - r) / (t - r)) • quadCurve h t -
        ((u - t) / (t - r)) • quadCurve h r - ((u - t) * (u - r)) • h := by
      rw [quadCurve_threePoint h (r := r) (s := u) (u := t) hrt.ne,
        show (t - u) / (t - r) = -((u - t) / (t - r)) by ring,
        show (t - u) * (u - r) = -((u - t) * (u - r)) by ring, neg_smul, neg_smul]; abel
    rw [lunit_w_inv_eq (a := ht) (b := hu) (w := wtuL) (by rw [hwtuL, hht]), hhu, h3pt]
    simp only [DoubleNearAlgebra.lmul_sub ℝ, DoubleNearAlgebra.lmul_smul, ← hht, ht.inv_lmul_val,
      ← hwrt, DoubleNearAlgebra.rmul_sub ℝ, DoubleNearAlgebra.rmul_smul, wrt.inv_rmul_val,
      DoubleNearAlgebra.rmul_lone ℝ]
    rw [show xtruL.inv = ((u - r) / (t - r)) • lone - ((u - t) / (t - r)) • rone -
        ((u - t) * (u - r)) • (wrt.inv ⋊ (ht.inv ⋉ h)) by rw [hsolve]; abel]
  refine ⟨xtruL⁻¹, by rw [LUnit.inv_val, hxtru_inv_eq], ?_⟩
  rw [LUnit.inv_inv_field, hxtruL, hwtuL]; exact (hx_repr r t u hr.le hrt htu hu hhu wru hwru).symm

/-- Equivalence: a family `x` generated by `h : V` is a two-way flow if and only if `h` is a
flow generator. -/
theorem isTwoWayFlow_iff_isFlowGenerator {V : Type*} [AddCommGroup V] [Module ℝ V]
    [DoubleMonoid V] [DoubleNearAlgebra ℝ V] {h : V}
    (hL : ∀ u : ℝ, 0 < u → IsLUnit (quadCurve h u))
    (hR : ∀ r u : ℝ, 0 < r → r < u → ∀ hu : LUnit V, hu.val = quadCurve h u →
      IsRUnit (hu.inv ⋉ quadCurve h r))
    {x : ℝ → ℝ → ℝ → V}
    (hx : ∀ r s u : ℝ, 0 ≤ r → r < s → s < u → ∀ hu : LUnit V, hu.val = quadCurve h u →
      ∀ wru : RUnit V, wru.val = hu.inv ⋉ quadCurve h r →
        x s r u = wru.inv ⋊ (hu.inv ⋉ quadCurve h s)) :
    IsTwoWayFlow x ↔ IsFlowGenerator h :=
  ⟨isFlowGenerator_of_isTwoWayFlow hL hR hx, fun hg ↦ isTwoWayFlow_of_isFlowGenerator hg hx⟩

end DoubleNearAlgebra

end Papers.arxiv_2007_03082
