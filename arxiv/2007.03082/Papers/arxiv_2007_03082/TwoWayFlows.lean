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

public import Papers.arxiv_2007_03082.DoubleNearAlgebras

/-!
# Two-Way Flows and Generator Factorization in Double Near Algebras

Formalization of the first half of Section 3 (`main.tex` lines 458--648) of
Bryc--Wesołowski--Zięba (*Flows in near algebras with applications to harnesses*,
`arXiv:2007.03082v3`):

1. **Two-way flows and affine baseline (Definition 3.2, Eqs. (3.2)--(3.4))**:
   `DoubleNearAlgebra.IsTwoWayFlow` on `x : ℝ → ℝ → ℝ → V` (`0 ≤ r < s < u`) and the affine
   baseline `DoubleNearAlgebra.affineTwoWayFlow`, proved to be a two-way flow in
   `DoubleNearAlgebra.isTwoWayFlow_affineTwoWayFlow`.
2. **Quadratic interpolation curves (Eqs. (3.5), (3.14)--(3.16))**:
   `DoubleNearAlgebra.quadCurve h r`, together with `quadCurve_zero`, `quadCurve_one`,
   `quadCurve_threePoint`, `quadCurve_weightedThreePoint`, and `quadCurve_fourPoint`.
3. **Uniqueness, factorization, and partial converse (Theorem 3.3, Eq. (3.6),
   Remark 3.4, Proposition 3.6)**:
   `DoubleNearAlgebra.existsUnique_generator_of_twoWayFlow_core`,
   `DoubleNearAlgebra.existsUnique_generator_of_isTwoWayFlow`,
   `DoubleNearAlgebra.structure_expr_eq_of_generator`, and
   `DoubleNearAlgebra.isPartialTwoWayFlow_of_generator`.

## Main declarations

- `DoubleNearAlgebra.IsTwoWayFlow`, `DoubleNearAlgebra.isTwoWayFlow_def`,
  `DoubleNearAlgebra.isTwoWayFlow_iff`, `DoubleNearAlgebra.affineTwoWayFlow`,
  `DoubleNearAlgebra.affineTwoWayFlow_def`, `DoubleNearAlgebra.isTwoWayFlow_affineTwoWayFlow`
- `DoubleNearAlgebra.quadCurve`, `DoubleNearAlgebra.quadCurve_def`,
  `DoubleNearAlgebra.quadCurve_zero`, `DoubleNearAlgebra.quadCurve_one`,
  `DoubleNearAlgebra.quadCurve_threePoint`, `DoubleNearAlgebra.quadCurve_weightedThreePoint`,
  `DoubleNearAlgebra.quadCurve_fourPoint`
- `DoubleNearAlgebra.existsUnique_generator_of_twoWayFlow_core`,
  `DoubleNearAlgebra.existsUnique_generator_of_isTwoWayFlow`,
  `DoubleNearAlgebra.structure_expr_eq_of_generator`,
  `DoubleNearAlgebra.isPartialTwoWayFlow_of_generator`

## Source correspondence

- `main.tex` (Section 3, lines 458--648):
  - Definition 3.2, Eqs. (3.2)--(3.4): `IsTwoWayFlow`, `affineTwoWayFlow`,
    `isTwoWayFlow_affineTwoWayFlow`
  - Eqs. (3.5), (3.14)--(3.16) (Lemma 3.5): `quadCurve`,
    `quadCurve_zero`, `quadCurve_one`, `quadCurve_threePoint`, `quadCurve_weightedThreePoint`,
    `quadCurve_fourPoint`
  - Theorem 3.3, Eqs. (3.6)--(3.8), Remark 3.4: `existsUnique_generator_of_twoWayFlow_core`,
    `existsUnique_generator_of_isTwoWayFlow`
  - Proposition 3.6: `structure_expr_eq_of_generator`, `isPartialTwoWayFlow_of_generator`
-/

@[expose] public section

namespace Papers.arxiv_2007_03082

namespace DoubleNearAlgebra

open DoubleMonoid (lone rone lmul_assoc lone_lmul lmul_lone rmul_assoc rone_rmul rmul_rone)

/-! ### 1. Two-way flows and the affine baseline -/

section TwoWayFlows
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [DoubleMonoid V]

/-- A family `x : ℝ → ℝ → ℝ → V` (`x s r u` for `0 ≤ r < s < u`) is a *two-way flow* on
`[0, ∞)` if for all `0 ≤ r < s < t < u`: `x s r u` is both `⋉`- and `⋊`-invertible,
`x s r u ⋊ x t s u = x t r u`, `x t r u ⋉ x s r t = x s r u`, and
`(u - s)⁻¹ • (x s r u - lone) + (s - r)⁻¹ • (x s r u - rone)` is independent of `s ∈ (r, u)`. -/
def IsTwoWayFlow (x : ℝ → ℝ → ℝ → V) : Prop :=
  (∀ r s u : ℝ, 0 ≤ r → r < s → s < u → IsLUnit (x s r u) ∧ IsRUnit (x s r u)) ∧
  (∀ r s t u : ℝ, 0 ≤ r → r < s → s < t → t < u →
    x s r u ⋊ x t s u = x t r u ∧ x t r u ⋉ x s r t = x s r u) ∧
  (∀ r s₁ s₂ u : ℝ, 0 ≤ r → r < s₁ → s₁ < u → r < s₂ → s₂ < u →
    (u - s₁)⁻¹ • (x s₁ r u - lone) + (s₁ - r)⁻¹ • (x s₁ r u - rone) =
      (u - s₂)⁻¹ • (x s₂ r u - lone) + (s₂ - r)⁻¹ • (x s₂ r u - rone))

/-- Definitional expansion of `DoubleNearAlgebra.IsTwoWayFlow`. -/
theorem isTwoWayFlow_def (x : ℝ → ℝ → ℝ → V) :
    IsTwoWayFlow x =
      ((∀ r s u : ℝ, 0 ≤ r → r < s → s < u → IsLUnit (x s r u) ∧ IsRUnit (x s r u)) ∧
        (∀ r s t u : ℝ, 0 ≤ r → r < s → s < t → t < u →
          x s r u ⋊ x t s u = x t r u ∧ x t r u ⋉ x s r t = x s r u) ∧
        (∀ r s₁ s₂ u : ℝ, 0 ≤ r → r < s₁ → s₁ < u → r < s₂ → s₂ < u →
          (u - s₁)⁻¹ • (x s₁ r u - lone) + (s₁ - r)⁻¹ • (x s₁ r u - rone) =
            (u - s₂)⁻¹ • (x s₂ r u - lone) + (s₂ - r)⁻¹ • (x s₂ r u - rone))) := rfl

@[simp, grind =] theorem isTwoWayFlow_iff (x : ℝ → ℝ → ℝ → V) :
    IsTwoWayFlow x ↔
      (∀ r s u : ℝ, 0 ≤ r → r < s → s < u → IsLUnit (x s r u) ∧ IsRUnit (x s r u)) ∧
      (∀ r s t u : ℝ, 0 ≤ r → r < s → s < t → t < u →
        x s r u ⋊ x t s u = x t r u ∧ x t r u ⋉ x s r t = x s r u) ∧
      (∀ r s₁ s₂ u : ℝ, 0 ≤ r → r < s₁ → s₁ < u → r < s₂ → s₂ < u →
        (u - s₁)⁻¹ • (x s₁ r u - lone) + (s₁ - r)⁻¹ • (x s₁ r u - rone) =
          (u - s₂)⁻¹ • (x s₂ r u - lone) + (s₂ - r)⁻¹ • (x s₂ r u - rone)) := Iff.rfl

end TwoWayFlows

/-- The affine baseline family `((u - s) / (u - r)) • rone + ((s - r) / (u - r)) • lone`
associated with the zero generator. -/
noncomputable def affineTwoWayFlow (V : Type*) [AddCommGroup V] [Module ℝ V] [DoubleMonoid V]
    (s r u : ℝ) : V :=
  ((u - s) / (u - r)) • rone + ((s - r) / (u - r)) • lone

/-- Definitional formula for `DoubleNearAlgebra.affineTwoWayFlow`. -/
theorem affineTwoWayFlow_def (V : Type*) [AddCommGroup V] [Module ℝ V] [DoubleMonoid V]
    (s r u : ℝ) :
    affineTwoWayFlow V s r u = ((u - s) / (u - r)) • rone + ((s - r) / (u - r)) • lone := rfl

private theorem isLUnit_smul_lone {V : Type*} [AddCommGroup V] [Module ℝ V] [DoubleMonoid V]
    [DoubleNearAlgebra ℝ V] {c : ℝ} (hc : c ≠ 0) : IsLUnit (c • (lone : V)) :=
  ⟨⟨c • lone, c⁻¹ • lone,
    by rw [DoubleNearAlgebra.lmul_smul, lmul_lone, smul_smul, inv_mul_cancel₀ hc, one_smul],
    by rw [DoubleNearAlgebra.lmul_smul, lmul_lone, smul_smul, mul_inv_cancel₀ hc, one_smul]⟩, rfl⟩

private theorem isRUnit_smul_rone {V : Type*} [AddCommGroup V] [Module ℝ V] [DoubleMonoid V]
    [DoubleNearAlgebra ℝ V] {c : ℝ} (hc : c ≠ 0) : IsRUnit (c • (rone : V)) :=
  ⟨⟨c • rone, c⁻¹ • rone,
    by rw [DoubleNearAlgebra.rmul_smul, rmul_rone, smul_smul, inv_mul_cancel₀ hc, one_smul],
    by rw [DoubleNearAlgebra.rmul_smul, rmul_rone, smul_smul, mul_inv_cancel₀ hc, one_smul]⟩, rfl⟩

private theorem pair_smul_eq {V : Type*} [AddCommGroup V] [Module ℝ V] {u v : V}
    {a₁ b₁ a₂ b₂ : ℝ} (ha : a₁ = a₂) (hb : b₁ = b₂) :
    a₁ • u + b₁ • v = a₂ • u + b₂ • v := by rw [ha, hb]

private theorem triple_smul_eq {V : Type*} [AddCommGroup V] [Module ℝ V] {u v w : V}
    {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ} (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) :
    a₁ • u + b₁ • v + c₁ • w = a₂ • u + b₂ • v + c₂ • w := by rw [ha, hb, hc]

/-- The affine baseline `affineTwoWayFlow V` is a two-way flow in every double near algebra
over `ℝ`. -/
theorem isTwoWayFlow_affineTwoWayFlow {V : Type*} [AddCommGroup V] [Module ℝ V]
    [DoubleMonoid V] [DoubleNearAlgebra ℝ V] : IsTwoWayFlow (affineTwoWayFlow V) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r s u _ hrs hsu; have hur : u - r ≠ 0 := sub_ne_zero.mpr (hrs.trans hsu).ne'
    have hL := isLUnit_add_rone (isLUnit_smul_lone (V := V)
      (div_ne_zero (sub_ne_zero.mpr hrs.ne') hur)) ((u - s) / (u - r))
    have hR := isRUnit_add_lone (isRUnit_smul_rone (V := V)
      (div_ne_zero (sub_ne_zero.mpr hsu.ne') hur)) ((s - r) / (u - r))
    rw [add_comm] at hL
    exact ⟨by simpa only [affineTwoWayFlow_def] using hL,
      by simpa only [affineTwoWayFlow_def] using hR⟩
  · intro r s t u _ hrs hst htu
    have hur : u - r ≠ 0 := sub_ne_zero.mpr (hrs.trans (hst.trans htu)).ne'
    have hus : u - s ≠ 0 := sub_ne_zero.mpr (hst.trans htu).ne'
    have htr : t - r ≠ 0 := sub_ne_zero.mpr (hrs.trans hst).ne'
    refine ⟨?_, ?_⟩
    · simp only [affineTwoWayFlow_def, DoubleNearAlgebra.rmul_add ℝ, DoubleNearAlgebra.rmul_smul,
        rmul_rone, DoubleNearAlgebra.rmul_lone ℝ, smul_add, smul_smul, add_assoc, ← add_smul]
      exact pair_smul_eq (by field_simp [hur, hus]) (by field_simp [hur, hus]; ring)
    · simp only [affineTwoWayFlow_def, DoubleNearAlgebra.lmul_add ℝ, DoubleNearAlgebra.lmul_smul,
        DoubleNearAlgebra.lmul_rone ℝ, lmul_lone, smul_add, smul_smul, ← add_assoc, ← add_smul]
      exact pair_smul_eq (by field_simp [hur, htr]; ring) (by field_simp [hur, htr])
  · intro r s₁ s₂ u _ hrs₁ hs₁u hrs₂ hs₂u
    have hzero : ∀ s : ℝ, r < s → s < u → (u - s)⁻¹ • (affineTwoWayFlow V s r u - lone) +
        (s - r)⁻¹ • (affineTwoWayFlow V s r u - rone) = 0 := by
      intro s hrs hsu; have hur : u - r ≠ 0 := sub_ne_zero.mpr (hrs.trans hsu).ne'
      have hus : u - s ≠ 0 := sub_ne_zero.mpr hsu.ne'
      have hsr : s - r ≠ 0 := sub_ne_zero.mpr hrs.ne'
      simp only [affineTwoWayFlow_def, smul_sub, smul_add, smul_smul]
      have hre : ∀ (a b c d e f : ℝ), (a • (rone : V) + b • lone - c • lone) +
          (d • rone + e • lone - f • rone) = (a + d - f) • rone + (b - c + e) • lone :=
        fun _ _ _ _ _ _ ↦ by simp only [add_smul, sub_smul]; abel
      rw [hre, pair_smul_eq (a₂ := 0) (b₂ := 0) (by field_simp [hus, hsr, hur]; ring)
        (by field_simp [hus, hsr, hur]; ring), zero_smul, zero_smul, add_zero]
    rw [hzero s₁ hrs₁ hs₁u, hzero s₂ hrs₂ hs₂u]

/-! ### 2. Quadratic interpolation curves -/

section QuadCurve

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [DoubleMonoid V]

/-- The quadratic interpolation curve `h_r = r(1 - r) • h + (1 - r) • rone + r • lone`
associated with a generator element `h : V`. -/
noncomputable def quadCurve (h : V) (r : ℝ) : V :=
  (r * (1 - r)) • h + (1 - r) • rone + r • lone

/-- Definitional formula for `DoubleNearAlgebra.quadCurve`. -/
theorem quadCurve_def (h : V) (r : ℝ) :
    quadCurve h r = (r * (1 - r)) • h + (1 - r) • rone + r • lone := rfl

@[simp, grind =] theorem quadCurve_zero (h : V) : quadCurve h 0 = rone := by
  simp only [quadCurve_def, zero_mul, zero_smul, sub_zero, one_smul, zero_add, add_zero]

@[simp, grind =] theorem quadCurve_one (h : V) : quadCurve h 1 = lone := by
  simp only [quadCurve_def, sub_self, mul_zero, zero_smul, add_zero, zero_add, one_smul]

private theorem quad_add_lincomb (h : V) (a1 b1 c1 a2 b2 c2 : ℝ) :
    (a1 • h + b1 • (rone : V) + c1 • lone) + (a2 • h + b2 • rone + c2 • lone) =
      (a1 + a2) • h + (b1 + b2) • rone + (c1 + c2) • lone := by
  simp only [add_smul]; abel

/-- Three-point interpolation identity for `quadCurve h`. -/
theorem quadCurve_threePoint (h : V) {r s u : ℝ} (hru : r ≠ u) :
    quadCurve h s = ((u - s) / (u - r)) • quadCurve h r + ((s - r) / (u - r)) • quadCurve h u +
      ((u - s) * (s - r)) • h := by
  have hur : u - r ≠ 0 := sub_ne_zero.mpr hru.symm
  simp only [quadCurve_def, smul_add, smul_smul, quad_add_lincomb]
  have hrng : ∀ (a b c d : ℝ), (a • h + b • (rone : V) + c • lone) + d • h =
      (a + d) • h + b • rone + c • lone := fun _ _ _ _ ↦ by rw [add_smul]; abel
  rw [hrng]
  exact (triple_smul_eq (by field_simp [hur]; ring) (by field_simp [hur]; ring)
    (by field_simp [hur]; ring)).symm

/-- Weighted three-point interpolation identity for `quadCurve h`. -/
theorem quadCurve_weightedThreePoint (h : V) {r s u : ℝ} (hr : r ≠ 0) (hu : u ≠ 0) (hru : r ≠ u) :
    quadCurve h s = ((s * (u - s)) / (r * (u - r))) • quadCurve h r +
      ((s * (s - r)) / (u * (u - r))) • quadCurve h u - (((u - s) * (s - r)) / (r * u)) • rone := by
  have hur : u - r ≠ 0 := sub_ne_zero.mpr hru.symm
  simp only [quadCurve_def, smul_add, smul_smul, quad_add_lincomb]
  have hrng : ∀ (a b c d : ℝ), (a • h + b • (rone : V) + c • lone) - d • rone =
      a • h + (b - d) • rone + c • lone := fun _ _ _ _ ↦ by rw [sub_smul]; abel
  rw [hrng]
  exact (triple_smul_eq (by field_simp [hr, hu, hur]; ring) (by field_simp [hr, hu, hur]; ring)
    (by field_simp [hr, hu, hur]; ring)).symm

/-- Four-point Lagrange divided-difference identity for `quadCurve h`. -/
theorem quadCurve_fourPoint (h : V) {r s t u : ℝ} (hrs : r ≠ s) (hrt : r ≠ t) (hru : r ≠ u)
    (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u) :
    ((u - t) * (u - s) * (u - r))⁻¹ • quadCurve h u +
        ((u - s) * (t - s) * (s - r))⁻¹ • quadCurve h s =
      ((u - r) * (t - r) * (s - r))⁻¹ • quadCurve h r +
        ((u - t) * (t - s) * (t - r))⁻¹ • quadCurve h t := by
  have hsr : s - r ≠ 0 := sub_ne_zero.mpr hrs.symm
  have htr : t - r ≠ 0 := sub_ne_zero.mpr hrt.symm
  have hur : u - r ≠ 0 := sub_ne_zero.mpr hru.symm
  have hts : t - s ≠ 0 := sub_ne_zero.mpr hst.symm
  have hus : u - s ≠ 0 := sub_ne_zero.mpr hsu.symm
  have hut : u - t ≠ 0 := sub_ne_zero.mpr htu.symm
  simp only [quadCurve_def, smul_add, smul_smul, quad_add_lincomb]
  exact triple_smul_eq (by field_simp [hsr, htr, hur, hts, hus, hut]; ring)
    (by field_simp [hsr, htr, hur, hts, hus, hut]; ring)
    (by field_simp [hsr, htr, hur, hts, hus, hut]; ring)

end QuadCurve

/-! ### 3. Uniqueness, factorization, and partial converse -/

private theorem generator_core_curve_exists {V : Type*} [AddCommGroup V] [Module ℝ V]
    [DoubleMonoid V] [DoubleNearAlgebra ℝ V] {x : ℝ → ℝ → ℝ → V}
    (hrate0 : ∀ s₁ s₂ u : ℝ, 0 < s₁ → s₁ < u → 0 < s₂ → s₂ < u →
      (u - s₁)⁻¹ • (x s₁ 0 u - lone) + s₁⁻¹ • (x s₁ 0 u - rone) =
        (u - s₂)⁻¹ • (x s₂ 0 u - lone) + s₂⁻¹ • (x s₂ 0 u - rone))
    (hcocycle2_0 : ∀ s t u : ℝ, 0 < s → s < t → t < u → x t 0 u ⋉ x s 0 t = x s 0 u) :
    ∃ h : V,
      (∀ s : ℝ, 0 < s → s < 1 → x s 0 1 = quadCurve h s) ∧
      (∀ s : ℝ, 1 < s → ∀ xs : LUnit V, xs.val = x 1 0 s → xs.inv = quadCurve h s) := by
  let q : ℝ → ℝ → V := fun t u ↦ (u - t)⁻¹ • (x t 0 u - lone) + t⁻¹ • (x t 0 u - rone)
  let g : ℝ → V := fun u ↦ q (u / 2) u
  have hg_eq : ∀ t u : ℝ, 0 < t → t < u → q t u = g u := fun t u ht htu ↦
    hrate0 t (u / 2) u ht htu (half_pos (ht.trans htu)) (half_lt_self (ht.trans htu))
  have hq_exp : ∀ t u : ℝ, 0 < t → t < u →
      q t u = (u / ((u - t) * t)) • x t 0 u - (u - t)⁻¹ • lone - t⁻¹ • rone := fun t u ht htu ↦ by
    rw [← show (u - t)⁻¹ + t⁻¹ = u / ((u - t) * t) by
      field_simp [sub_ne_zero.mpr htu.ne', ht.ne']; ring]
    simp only [q, smul_sub, add_smul]; abel
  have hx_of_g : ∀ t u : ℝ, 0 < t → t < u →
      x t 0 u = (((u - t) * t) / u) • g u + (t / u) • lone + ((u - t) / u) • rone := by
    intro t u ht htu; have hut_ne : u - t ≠ 0 := sub_ne_zero.mpr htu.ne'
    have hu_ne : u ≠ 0 := (ht.trans htu).ne'
    have hsc := congrArg (fun z : V ↦ ((u - t) * t / u) • z) (hq_exp t u ht htu)
    simp only [smul_sub, smul_smul, hg_eq t u ht htu,
      show (u - t) * t / u * (u / ((u - t) * t)) = 1 by field_simp [hut_ne, ht.ne', hu_ne],
      show (u - t) * t / u * (u - t)⁻¹ = t / u by field_simp [hut_ne, hu_ne],
      show (u - t) * t / u * t⁻¹ = (u - t) / u by field_simp [ht.ne', hu_ne], one_smul] at hsc
    rw [hsc]; abel
  have hcompat_g : ∀ t u : ℝ, 0 < t → t < u → t⁻¹ • (x t 0 u ⋉ g t) = u⁻¹ • g u := by
    intro t u ht htu; let s := t / 2; have hs_pos : 0 < s := half_pos ht
    have hst : s < t := half_lt_self ht; have hu_ne : u ≠ 0 := (ht.trans htu).ne'
    have hcoc := hcocycle2_0 s t u hs_pos hst htu
    rw [hx_of_g s t hs_pos hst, hx_of_g s u hs_pos (hst.trans htu)] at hcoc
    simp only [DoubleNearAlgebra.lmul_add ℝ, DoubleNearAlgebra.lmul_smul, lmul_lone,
      DoubleNearAlgebra.lmul_rone ℝ] at hcoc
    have hstep : (((t - s) * s) / t) • (x t 0 u ⋉ g t) + (s / t * (((u - t) * t) / u)) • g u +
        (s / u) • lone + ((u - s) / u) • rone =
        (((u - s) * s) / u) • g u + (s / u) • lone + ((u - s) / u) • rone := by
      calc (((t - s) * s) / t) • (x t 0 u ⋉ g t) + (s / t * (((u - t) * t) / u)) • g u +
            (s / u) • lone + ((u - s) / u) • rone
          = ((t - s) * s / t) • (x t 0 u ⋉ g t) + (s / t) • x t 0 u + ((t - s) / t) • rone := by
            rw [hx_of_g t u ht htu]; simp only [smul_add, smul_smul]
            rw [add_assoc (((t - s) * s / t) • _), add_assoc (((t - s) * s / t) • _),
              add_assoc (((t - s) * s / t) • _),
              show ∀ (a b c d : ℝ) (v1 v2 v3 : V), a • v1 + b • v2 + c • v3 + d • v3 =
                a • v1 + (b • v2 + (c + d) • v3) from fun _ _ _ _ _ _ _ ↦ by rw [add_smul]; abel,
              show s / t * (t / u) = s / u by field_simp [ht.ne', hu_ne],
              show s / t * ((u - t) / u) + (t - s) / t = (u - s) / u by
                field_simp [ht.ne', hu_ne]; ring]; abel
        _ = (((u - s) * s) / u) • g u + (s / u) • lone + ((u - s) / u) • rone := hcoc
    have hcancel : (((t - s) * s) / t) • (x t 0 u ⋉ g t) = (((t - s) * s) / u) • g u := by
      rw [← show ((u - s) * s / u - s / t * ((u - t) * t / u)) = (t - s) * s / u by
        field_simp [ht.ne', hu_ne]; ring, sub_smul, ← add_right_cancel (add_right_cancel hstep)]
      abel
    simpa only [smul_smul, show ((t - s) * s)⁻¹ * ((t - s) * s / t) = t⁻¹ by
        field_simp [sub_ne_zero.mpr hst.ne', hs_pos.ne', ht.ne'],
      show ((t - s) * s)⁻¹ * ((t - s) * s / u) = u⁻¹ by
        field_simp [sub_ne_zero.mpr hst.ne', hs_pos.ne', hu_ne]] using
      congrArg (fun z : V ↦ ((t - s) * s)⁻¹ • z) hcancel
  have hx_inv_g : ∀ t u : ℝ, 0 < t → t < u → ∀ xtu : LUnit V, xtu.val = x t 0 u →
      xtu.inv = (-(((u - t) * u) / t)) • g t + (u / t) • lone - ((u - t) / t) • rone := by
    intro t u ht htu xtu hxtu; have hut_ne : u - t ≠ 0 := sub_ne_zero.mpr htu.ne'
    have hu_ne : u ≠ 0 := (ht.trans htu).ne'
    have hRHS : u⁻¹ • g u = xtu.val ⋉
        (((u - t) * t)⁻¹ • lone - (u * (u - t))⁻¹ • xtu.inv - (u * t)⁻¹ • rone) := by
      rw [← hg_eq t u ht htu, hq_exp t u ht htu, smul_sub, smul_sub, smul_smul, smul_smul,
        smul_smul, show u⁻¹ * (u / ((u - t) * t)) = ((u - t) * t)⁻¹ by
          field_simp [hu_ne, hut_ne, ht.ne'],
        show u⁻¹ * (u - t)⁻¹ = (u * (u - t))⁻¹ by field_simp [hu_ne, hut_ne],
        show u⁻¹ * t⁻¹ = (u * t)⁻¹ by field_simp [hu_ne, ht.ne'],
        DoubleNearAlgebra.lmul_sub ℝ, DoubleNearAlgebra.lmul_sub ℝ, DoubleNearAlgebra.lmul_smul,
        DoubleNearAlgebra.lmul_smul, DoubleNearAlgebra.lmul_smul, hxtu, ← hxtu, xtu.val_lmul_inv,
        lmul_lone, DoubleNearAlgebra.lmul_rone ℝ]
    have hcancel := congrArg (fun z : V ↦ xtu.inv ⋉ z) (by
      conv_lhs => rw [hxtu, DoubleNearAlgebra.lmul_smul, hcompat_g t u ht htu, hRHS] :
      xtu.val ⋉ (t⁻¹ • g t) = xtu.val ⋉
        (((u - t) * t)⁻¹ • lone - (u * (u - t))⁻¹ • xtu.inv - (u * t)⁻¹ • rone))
    simp only [← lmul_assoc, xtu.inv_lmul_val, lone_lmul] at hcancel
    have hsc := congrArg (fun z : V ↦ (u * (u - t)) • z) hcancel
    simp only [smul_sub, smul_smul,
      show u * (u - t) * ((u - t) * t)⁻¹ = u / t by field_simp [hu_ne, hut_ne, ht.ne'],
      show u * (u - t) * (u * (u - t))⁻¹ = 1 by field_simp [hu_ne, hut_ne],
      show u * (u - t) * (u * t)⁻¹ = (u - t) / t by field_simp [hu_ne, hut_ne, ht.ne'],
      show u * (u - t) * t⁻¹ = ((u - t) * u) / t by field_simp [hu_ne, hut_ne, ht.ne'],
      one_smul] at hsc
    have hsub := congrArg (fun z : V ↦ (u / t) • (lone : V) - ((u - t) / t) • rone - z) hsc
    rw [show (u / t) • (lone : V) - ((u - t) / t) • rone -
        ((u / t) • lone - xtu.inv - ((u - t) / t) • rone) = xtu.inv by abel] at hsub
    rw [← hsub, neg_smul]; abel
  refine ⟨g 1, fun s hs hs1 ↦ ?_, fun s hs1 xs hxs ↦ ?_⟩
  · rw [hx_of_g s 1 hs hs1, quadCurve_def, add_assoc, add_comm ((s / 1) • lone), ← add_assoc]
    exact triple_smul_eq (by ring) (by ring) (by ring)
  · rw [hx_inv_g 1 s zero_lt_one hs1 xs hxs, quadCurve_def, sub_eq_add_neg, add_assoc,
      add_comm ((s / 1) • lone), ← add_assoc, ← neg_smul]
    exact triple_smul_eq (by ring) (by ring) (by ring)

/-- Sharp generator factorization: assuming `⋉`- and `⋊`-invertibility of `x s 0 u`, the
structure condition and second flow equation at `r = 0`, and the first flow equation on
`0 ≤ r < s < u`, there exists a unique `h : V` generating `x` via
`x s r u = (hu.inv ⋉ quadCurve h r)⁻¹ ⋊ (hu.inv ⋉ quadCurve h s)`. -/
theorem existsUnique_generator_of_twoWayFlow_core {V : Type*} [AddCommGroup V] [Module ℝ V]
    [DoubleMonoid V] [DoubleNearAlgebra ℝ V] {x : ℝ → ℝ → ℝ → V}
    (hL : ∀ s u : ℝ, 0 < s → s < u → IsLUnit (x s 0 u))
    (hR : ∀ s u : ℝ, 0 < s → s < u → IsRUnit (x s 0 u))
    (hrate0 : ∀ s₁ s₂ u : ℝ, 0 < s₁ → s₁ < u → 0 < s₂ → s₂ < u →
      (u - s₁)⁻¹ • (x s₁ 0 u - lone) + s₁⁻¹ • (x s₁ 0 u - rone) =
        (u - s₂)⁻¹ • (x s₂ 0 u - lone) + s₂⁻¹ • (x s₂ 0 u - rone))
    (hcocycle2_0 : ∀ s t u : ℝ, 0 < s → s < t → t < u → x t 0 u ⋉ x s 0 t = x s 0 u)
    (hcocycle1 : ∀ r s t u : ℝ, 0 ≤ r → r < s → s < t → t < u → x s r u ⋊ x t s u = x t r u) :
    ∃! h : V,
      (∀ u : ℝ, 0 < u → IsLUnit (quadCurve h u)) ∧
      (∀ r u : ℝ, 0 ≤ r → r < u → ∀ hu : LUnit V, hu.val = quadCurve h u →
        IsRUnit (hu.inv ⋉ quadCurve h r)) ∧
      (∀ r s u : ℝ, 0 ≤ r → r < s → s < u →
        ∀ hu : LUnit V, hu.val = quadCurve h u →
        ∀ wru : RUnit V, wru.val = hu.inv ⋉ quadCurve h r →
        x s r u = wru.inv ⋊ (hu.inv ⋉ quadCurve h s)) := by
  classical
  let w : ℝ → ℝ → V := fun s u ↦ if 0 < s then x s 0 u else rone
  have hw_pos : ∀ {s u : ℝ}, 0 < s → w s u = x s 0 u := fun hs ↦ by simp [w, hs]
  have hw_zero : ∀ {u : ℝ}, w 0 u = rone := by simp [w]
  have hw_RUnit : ∀ r u : ℝ, 0 ≤ r → r < u → IsRUnit (w r u) := fun r u hr hru ↦
    hr.eq_or_lt.elim (fun h0 ↦ by rw [← h0, hw_zero]; exact isRUnit_rone)
      (fun hp ↦ by rw [hw_pos hp]; exact hR r u hp hru)
  have hx_w : ∀ r s u : ℝ, 0 ≤ r → r < s → s < u →
      ∀ wru : RUnit V, wru.val = w r u → x s r u = wru.inv ⋊ w s u := by
    intro r s u hr hrs hsu wru hw; rcases eq_or_lt_of_le hr with rfl | hr_pos
    · have hw1 : wru = 1 := RUnit.ext (by rw [hw, hw_zero, RUnit.one_val])
      rw [hw1, RUnit.one_inv, hw_pos hrs, rone_rmul]
    · have hcoc := hcocycle1 0 r s u le_rfl hr_pos hrs hsu
      rw [← hw_pos hr_pos, ← hw, ← hw_pos (hr_pos.trans hrs)] at hcoc
      rw [← rone_rmul (x s r u), ← wru.inv_rmul_val, rmul_assoc, hcoc]
  let v : ℝ → V := fun s ↦
    if hs0 : s ≤ 0 then rone else if hs1 : s < 1 then x s 0 1 else if hs1' : s = 1 then lone
    else (hL 1 s zero_lt_one (lt_of_le_of_ne (not_lt.mp hs1) (Ne.symm hs1'))).unit.inv
  have hv_zero : v 0 = rone := by simp [v]
  have hv_lt : ∀ {s : ℝ}, 0 < s → s < 1 → v s = x s 0 1 := fun hs0 hs1 ↦ by
    simp [v, not_le.mpr hs0, hs1]
  have hv_one : v 1 = lone := by simp [v]
  have hv_gt : ∀ {s : ℝ} (hs1 : 1 < s), v s = (hL 1 s zero_lt_one hs1).unit.inv := fun hs1 ↦ by
    simp [v, not_le.mpr (zero_lt_one.trans hs1), not_lt.mpr hs1.le, hs1.ne']
  have hv_LUnit : ∀ u : ℝ, 0 < u → IsLUnit (v u) := fun u hu ↦ by
    rcases lt_trichotomy u 1 with hu1 | rfl | hu1
    · rw [hv_lt hu hu1]; exact hL u 1 hu hu1
    · rw [hv_one]; exact isLUnit_lone
    · rw [hv_gt hu1]; exact (hL 1 u zero_lt_one hu1).unit.isLUnit_inv
  have hw_v : ∀ s u : ℝ, 0 ≤ s → s < u → ∀ vu : LUnit V, vu.val = v u → w s u = vu.inv ⋉ v s := by
    intro s u hs hsu vu hvu; rcases eq_or_lt_of_le hs with rfl | hs_pos
    · rw [hw_zero, hv_zero, DoubleNearAlgebra.lmul_rone ℝ]
    · rw [hw_pos hs_pos]; rcases lt_trichotomy u 1 with hu1 | rfl | hu1
      · have hcoc := hcocycle2_0 s u 1 hs_pos hsu hu1
        rw [← hv_lt (hs_pos.trans hsu) hu1, ← hvu, ← hv_lt hs_pos (hsu.trans hu1)] at hcoc
        rw [← lone_lmul (x s 0 u), ← vu.inv_lmul_val, lmul_assoc, hcoc]
      · have hvu1 : vu = 1 := LUnit.ext (by rw [hvu, hv_one, LUnit.one_val])
        rw [hvu1, LUnit.one_inv, lone_lmul, hv_lt hs_pos hsu]
      · have hvu_inv : vu.inv = x 1 0 u := by
          have h1 : vu = (hL 1 u zero_lt_one hu1).unit⁻¹ :=
            LUnit.ext (by rw [hvu, hv_gt hu1, LUnit.inv_val])
          rw [h1, LUnit.inv_inv_field, IsLUnit.unit_val]
        rcases lt_trichotomy s 1 with hs1 | rfl | hs1
        · rw [hv_lt hs_pos hs1, hvu_inv, hcocycle2_0 s 1 u hs_pos hs1 hu1]
        · rw [hv_one, hvu_inv, lmul_lone]
        · let xs := (hL 1 s zero_lt_one hs1).unit
          rw [← lmul_lone (x s 0 u), ← xs.val_lmul_inv, ← lmul_assoc, IsLUnit.unit_val,
            hcocycle2_0 1 s u zero_lt_one hs1 hsu, ← hvu_inv, hv_gt hs1]
  obtain ⟨h, hlt, hgt⟩ := generator_core_curve_exists hrate0 hcocycle2_0
  have hv_eq_quad : ∀ s : ℝ, 0 ≤ s → v s = quadCurve h s := fun s hs ↦ by
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · rw [hv_zero, quadCurve_zero]
    · rcases lt_trichotomy s 1 with hs1 | rfl | hs1
      · rw [hv_lt hs_pos hs1, hlt s hs_pos hs1]
      · rw [hv_one, quadCurve_one]
      · rw [hv_gt hs1, hgt s hs1 _ (IsLUnit.unit_val _)]
  refine ⟨h, ⟨fun u hu ↦ by rw [← hv_eq_quad u hu.le]; exact hv_LUnit u hu,
    fun r u hr hru hu hhu ↦ by
      rw [← hv_eq_quad r hr,
        ← hw_v r u hr hru hu (hhu.trans (hv_eq_quad u (hr.trans_lt hru).le).symm)]
      exact hw_RUnit r u hr hru,
    fun r s u hr hrs hsu hu hhu wru hwru ↦ by
      have hvu := hhu.trans (hv_eq_quad u (hr.trans_lt (hrs.trans hsu)).le).symm
      rw [hx_w r s u hr hrs hsu wru
          (by rw [hwru, ← hv_eq_quad r hr, ← hw_v r u hr (hrs.trans hsu) hu hvu]),
        hw_v s u (hr.trans_lt hrs).le hsu hu hvu, hv_eq_quad s (hr.trans_lt hrs).le]⟩, ?_⟩
  rintro h' ⟨_, _, hx'⟩
  have eq_h' := hx' 0 (1 / 2) 1 le_rfl (by norm_num) (by norm_num) 1
    (by rw [LUnit.one_val, quadCurve_one]) 1
    (by rw [RUnit.one_val, LUnit.one_inv, quadCurve_zero, DoubleNearAlgebra.lmul_rone ℝ])
  rw [RUnit.one_inv, LUnit.one_inv, rone_rmul, lone_lmul] at eq_h'
  have hquad := eq_h'.symm.trans (by
    rw [← hv_eq_quad (1 / 2) (by norm_num), hv_lt (by norm_num) (by norm_num)] :
    x (1 / 2) 0 1 = quadCurve h (1 / 2))
  simp only [quadCurve_def] at hquad
  have hsmul := congrArg (fun z : V ↦ z - ((1 - 1 / 2 : ℝ) • rone + (1 / 2 : ℝ) • lone)) hquad
  simp only [add_assoc, add_sub_cancel_right, show (1 / 2 : ℝ) * (1 - 1 / 2) = 1 / 4 by norm_num]
    at hsmul
  simpa only [smul_smul, show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, one_smul]
    using congrArg (fun z : V ↦ (4 : ℝ) • z) hsmul

/-- Every two-way flow `x` is uniquely generated by an element `h : V` with `quadCurve h u`
`⋉`-invertible for `u > 0` and `hu.inv ⋉ quadCurve h r` `⋊`-invertible for `0 ≤ r < u` via
`x s r u = (hu.inv ⋉ quadCurve h r)⁻¹ ⋊ (hu.inv ⋉ quadCurve h s)`. -/
theorem existsUnique_generator_of_isTwoWayFlow {V : Type*} [AddCommGroup V] [Module ℝ V]
    [DoubleMonoid V] [DoubleNearAlgebra ℝ V] {x : ℝ → ℝ → ℝ → V} (hx : IsTwoWayFlow x) :
    ∃! h : V,
      (∀ u : ℝ, 0 < u → IsLUnit (quadCurve h u)) ∧
      (∀ r u : ℝ, 0 ≤ r → r < u → ∀ hu : LUnit V, hu.val = quadCurve h u →
        IsRUnit (hu.inv ⋉ quadCurve h r)) ∧
      (∀ r s u : ℝ, 0 ≤ r → r < s → s < u →
        ∀ hu : LUnit V, hu.val = quadCurve h u →
        ∀ wru : RUnit V, wru.val = hu.inv ⋉ quadCurve h r →
        x s r u = wru.inv ⋊ (hu.inv ⋉ quadCurve h s)) :=
  existsUnique_generator_of_twoWayFlow_core
    (fun s u hs hsu ↦ (hx.1 0 s u le_rfl hs hsu).1)
    (fun s u hs hsu ↦ (hx.1 0 s u le_rfl hs hsu).2)
    (fun s₁ s₂ u hs₁ hs₁u hs₂ hs₂u ↦ by
      simpa only [sub_zero] using hx.2.2 0 s₁ s₂ u le_rfl hs₁ hs₁u hs₂ hs₂u)
    (fun s t u hs hst htu ↦ (hx.2.1 0 s t u le_rfl hs hst htu).2)
    (fun r s t u hr hrs hst htu ↦ (hx.2.1 r s t u hr hrs hst htu).1)

private theorem isRUnit_w_zero {V : Type*} [AddCommGroup V] [Module ℝ V] [DoubleMonoid V]
    [DoubleNearAlgebra ℝ V] {h : V} (hu : LUnit V) : IsRUnit (hu.inv ⋉ quadCurve h 0) := by
  rw [quadCurve_zero, DoubleNearAlgebra.lmul_rone ℝ]; exact isRUnit_rone

private theorem quadCurve_threePoint_diff {V : Type*} [AddCommGroup V] [Module ℝ V]
    [DoubleMonoid V] (h : V) {r s u : ℝ} (hrs : r ≠ s) (hsu : s ≠ u) (hru : r ≠ u) :
    ((u - r) / ((u - s) * (s - r))) • quadCurve h s - (u - s)⁻¹ • quadCurve h u -
        (s - r)⁻¹ • quadCurve h r = (u - r) • h := by
  have hsr : s - r ≠ 0 := sub_ne_zero.mpr hrs.symm; have hus : u - s ≠ 0 := sub_ne_zero.mpr hsu.symm
  have hur : u - r ≠ 0 := sub_ne_zero.mpr hru.symm
  rw [quadCurve_threePoint h hru, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
    show ∀ (a b c d e : ℝ) (qr qu qh : V), a • qr + b • qu + c • qh - d • qu - e • qr =
      (a - e) • qr + (b - d) • qu + c • qh from fun _ _ _ _ _ _ _ _ ↦ by simp [sub_smul]; abel,
    show (u - r) / ((u - s) * (s - r)) * ((u - s) / (u - r)) - (s - r)⁻¹ = 0 by
      field_simp [hsr, hus, hur]; ring,
    show (u - r) / ((u - s) * (s - r)) * ((s - r) / (u - r)) - (u - s)⁻¹ = 0 by
      field_simp [hsr, hus, hur]; ring,
    show (u - r) / ((u - s) * (s - r)) * ((u - s) * (s - r)) = u - r by field_simp [hsr, hus],
    zero_smul, zero_smul, zero_add, zero_add]

/-- Structure-condition difference quotient expressed explicitly in terms of the generator `h`
for any family factored through `quadCurve h`. -/
theorem structure_expr_eq_of_generator {V : Type*} [AddCommGroup V] [Module ℝ V]
    [DoubleMonoid V] [DoubleNearAlgebra ℝ V] {h : V} {x : ℝ → ℝ → ℝ → V}
    (hx : ∀ r s u : ℝ, 0 ≤ r → r < s → s < u → ∀ hu : LUnit V, hu.val = quadCurve h u →
      ∀ wru : RUnit V, wru.val = hu.inv ⋉ quadCurve h r →
        x s r u = wru.inv ⋊ (hu.inv ⋉ quadCurve h s))
    {r s u : ℝ} (hr : 0 ≤ r) (hrs : r < s) (hsu : s < u)
    {hu : LUnit V} (hhu : hu.val = quadCurve h u)
    {wru : RUnit V} (hwru : wru.val = hu.inv ⋉ quadCurve h r) :
    (u - s)⁻¹ • (x s r u - lone) + (s - r)⁻¹ • (x s r u - rone) =
      (u - r) • (wru.inv ⋊ (hu.inv ⋉ h)) := by
  have hc : (u - s)⁻¹ + (s - r)⁻¹ = (u - r) / ((u - s) * (s - r)) := by
    field_simp [sub_ne_zero.mpr hsu.ne', sub_ne_zero.mpr hrs.ne']; ring
  calc (u - s)⁻¹ • (x s r u - lone) + (s - r)⁻¹ • (x s r u - rone)
      = ((u - s)⁻¹ + (s - r)⁻¹) • x s r u - (u - s)⁻¹ • lone - (s - r)⁻¹ • rone := by
        simp only [smul_sub, add_smul]; abel
    _ = wru.inv ⋊ (hu.inv ⋉ (((u - r) / ((u - s) * (s - r))) • quadCurve h s -
          (u - s)⁻¹ • quadCurve h u - (s - r)⁻¹ • quadCurve h r)) := by
        rw [hc, hx r s u hr hrs hsu hu hhu wru hwru]
        nth_rw 1 [show (lone : V) = wru.inv ⋊ (hu.inv ⋉ quadCurve h u) by
          rw [← hhu, hu.inv_lmul_val, DoubleNearAlgebra.rmul_lone ℝ]]
        rw [show (rone : V) = wru.inv ⋊ (hu.inv ⋉ quadCurve h r) by rw [← hwru, wru.inv_rmul_val]]
        simp only [DoubleNearAlgebra.rmul_sub ℝ, DoubleNearAlgebra.lmul_sub ℝ,
          DoubleNearAlgebra.rmul_smul, DoubleNearAlgebra.lmul_smul]
    _ = (u - r) • (wru.inv ⋊ (hu.inv ⋉ h)) := by
        rw [quadCurve_threePoint_diff h hrs.ne hsu.ne (hrs.trans hsu).ne,
          DoubleNearAlgebra.lmul_smul, DoubleNearAlgebra.rmul_smul]

/-- Partial converse: if `quadCurve h u` is `⋉`-invertible for `u > 0` and
`hu.inv ⋉ quadCurve h r` is `⋊`-invertible for `0 < r < u`, then the generated family `x` is
`⋊`-invertible, satisfies the first flow equation and the structure condition, and `x s 0 u` is
`⋉`-invertible and satisfies the second flow equation at `r = 0`. -/
theorem isPartialTwoWayFlow_of_generator {V : Type*} [AddCommGroup V] [Module ℝ V]
    [DoubleMonoid V] [DoubleNearAlgebra ℝ V] {h : V}
    (hL : ∀ u : ℝ, 0 < u → IsLUnit (quadCurve h u))
    (hR : ∀ r u : ℝ, 0 < r → r < u → ∀ hu : LUnit V, hu.val = quadCurve h u →
      IsRUnit (hu.inv ⋉ quadCurve h r))
    {x : ℝ → ℝ → ℝ → V}
    (hx : ∀ r s u : ℝ, 0 ≤ r → r < s → s < u → ∀ hu : LUnit V, hu.val = quadCurve h u →
      ∀ wru : RUnit V, wru.val = hu.inv ⋉ quadCurve h r →
        x s r u = wru.inv ⋊ (hu.inv ⋉ quadCurve h s)) :
    (∀ r s u : ℝ, 0 ≤ r → r < s → s < u → IsRUnit (x s r u)) ∧
    (∀ r s t u : ℝ, 0 ≤ r → r < s → s < t → t < u → x s r u ⋊ x t s u = x t r u) ∧
    (∀ r s₁ s₂ u : ℝ, 0 ≤ r → r < s₁ → s₁ < u → r < s₂ → s₂ < u →
      (u - s₁)⁻¹ • (x s₁ r u - lone) + (s₁ - r)⁻¹ • (x s₁ r u - rone) =
        (u - s₂)⁻¹ • (x s₂ r u - lone) + (s₂ - r)⁻¹ • (x s₂ r u - rone)) ∧
    (∀ s u : ℝ, 0 < s → s < u → IsLUnit (x s 0 u)) ∧
    (∀ s t u : ℝ, 0 < s → s < t → t < u → x t 0 u ⋉ x s 0 t = x s 0 u) := by
  have hR0 : ∀ r u : ℝ, 0 ≤ r → r < u → ∀ hu : LUnit V, hu.val = quadCurve h u →
      IsRUnit (hu.inv ⋉ quadCurve h r) := fun r u hr hru hu hhu ↦
    hr.eq_or_lt.elim (fun h0 ↦ by subst h0; exact isRUnit_w_zero hu) (fun hp ↦ hR r u hp hru hu hhu)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r s u hr hrs hsu; let hu := (hL u (hr.trans_lt (hrs.trans hsu))).unit
    let wru := (hR0 r u hr (hrs.trans hsu) hu (IsLUnit.unit_val _)).unit
    let wsu := (hR s u (hr.trans_lt hrs) hsu hu (IsLUnit.unit_val _)).unit
    have hwsu : wsu.val = hu.inv ⋉ quadCurve h s := IsRUnit.unit_val _
    rw [hx r s u hr hrs hsu hu (IsLUnit.unit_val _) wru (IsRUnit.unit_val _), ← hwsu]
    exact ⟨wru⁻¹ * wsu, by simp only [RUnit.mul_val, RUnit.inv_val]⟩
  · intro r s t u hr hrs hst htu
    let hu := (hL u (hr.trans_lt (hrs.trans (hst.trans htu)))).unit
    let wru := (hR0 r u hr (hrs.trans (hst.trans htu)) hu (IsLUnit.unit_val _)).unit
    let wsu := (hR s u (hr.trans_lt hrs) (hst.trans htu) hu (IsLUnit.unit_val _)).unit
    have hwsu : wsu.val = hu.inv ⋉ quadCurve h s := IsRUnit.unit_val _
    rw [hx r s u hr hrs (hst.trans htu) hu (IsLUnit.unit_val _) wru (IsRUnit.unit_val _),
      hx s t u (hr.trans_lt hrs).le hst htu hu (IsLUnit.unit_val _) wsu hwsu,
      hx r t u hr (hrs.trans hst) htu hu (IsLUnit.unit_val _) wru (IsRUnit.unit_val _),
      rmul_assoc, ← hwsu, ← rmul_assoc wsu.val, wsu.val_rmul_inv, rone_rmul]
  · intro r s₁ s₂ u hr hrs₁ hs₁u hrs₂ hs₂u
    let hu := (hL u (hr.trans_lt (hrs₁.trans hs₁u))).unit
    let wru := (hR0 r u hr (hrs₁.trans hs₁u) hu (IsLUnit.unit_val _)).unit
    rw [structure_expr_eq_of_generator hx hr hrs₁ hs₁u (hu := hu) (wru := wru) (IsLUnit.unit_val _)
        (IsRUnit.unit_val _),
      structure_expr_eq_of_generator hx hr hrs₂ hs₂u (hu := hu) (wru := wru) (IsLUnit.unit_val _)
        (IsRUnit.unit_val _)]
  · intro s u hs hsu; let hu := (hL u (hs.trans hsu)).unit; let hsL := (hL s hs).unit
    have hhsL : hsL.val = quadCurve h s := IsLUnit.unit_val _
    rw [hx 0 s u le_rfl hs hsu hu (IsLUnit.unit_val _) 1
        (by rw [RUnit.one_val, quadCurve_zero, DoubleNearAlgebra.lmul_rone ℝ]),
      RUnit.one_inv, rone_rmul, ← hhsL]
    exact ⟨hu⁻¹ * hsL, by simp only [LUnit.mul_val, LUnit.inv_val]⟩
  · intro s t u hs hst htu
    let hu := (hL u (hs.trans (hst.trans htu))).unit; let htL := (hL t (hs.trans hst)).unit
    have hhtL : htL.val = quadCurve h t := IsLUnit.unit_val _
    have hw0 : ∀ a : LUnit V, (1 : RUnit V).val = a.inv ⋉ quadCurve h 0 := fun _ ↦ by
      rw [RUnit.one_val, quadCurve_zero, DoubleNearAlgebra.lmul_rone ℝ]
    rw [hx 0 t u le_rfl (hs.trans hst) htu hu (IsLUnit.unit_val _) 1 (hw0 hu),
      hx 0 s t le_rfl hs hst htL hhtL 1 (hw0 htL),
      hx 0 s u le_rfl hs (hst.trans htu) hu (IsLUnit.unit_val _) 1 (hw0 hu),
      RUnit.one_inv, rone_rmul, rone_rmul, ← hhtL, lmul_assoc, ← lmul_assoc htL.val,
      htL.val_lmul_inv, lone_lmul, rone_rmul]

end DoubleNearAlgebra

end Papers.arxiv_2007_03082
