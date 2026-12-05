module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Gournay, "Balancing non-rectangular
   tables", arXiv:2004.09260 (v3), https://arxiv.org/abs/2004.09260. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.UniqueErgodicity
public import Papers.arxiv_2004_09260.Geometry

import Mathlib.Analysis.Real.Pi.Irrational

/-!
# Touchdown Lemma and Idealised Table-Turning Theorem (`arXiv:2004.09260v3`)

This module formalizes Section 2 of Antoine Gournay, *Balancing non-rectangular tables*
(`arXiv:2004.09260v3`, `wobbly28.tex`):

1. **Rotated 3D coplanarity equivalence**: `DiagonalIntersection.coplanar_lifted_feet_at_iff`
   extends 3D coplanarity of vertically lifted foot positions from `θ = 0` to any rotation angle
   `θ : AddCircle (2 * Real.pi)` via planar rotation around the circumcenter.
2. **Diagonal touchdown heights and Touchdown Lemma (Lemma 2.1)**: `diagHeightAC`, `diagHeightBD`,
   `IsBalancedAt`, `WobblesAt`, `isBalancedAt_iff_diagHeight_eq`, and `wobblesAt_imp_diagHeight_ne`
   proving that wobbling at angle `θ` implies `h_{BD}(θ) ≠ h_{AC}(θ)`.
3. **Idealised Table-Turning Theorem (Theorem 2.2)**: `exists_not_wobblesAt_of_continuous` proves
   that for continuous, rotationally translation-equivariant leg heights `h_E(θ) = h_A(θ + θ_E)`,
   there exists a stabilizing rotation angle `θ`, using connectedness and compactness of `ℝ / 2πℤ`
   together with Kronecker–Weyl uniform equidistribution
   (`AddCircle.tendstoUniformly_cesaro_add_left`) for the irrational rotation
   `θ₀ = (1 : AddCircle (2 * Real.pi))`.
4. **Idealised vertical-drop terrain model (Remark 2.3(b))**: `IsIdealisedBalanced` and
   `exists_idealisedBalanced_of_continuous` specialize Theorem 2.2 to `h_E(θ) = f(footPos E θ)`.
   The rigid-body equal hovering model on Lipschitz terrains is developed in `RigidCoordinates.lean`
   and `EqualHovering.lean` (Section 4).

## Main declarations

* `Papers.arxiv_2004_09260.DiagonalIntersection.coplanar_lifted_feet_at_iff`
* `Papers.arxiv_2004_09260.diagHeightAC`, `Papers.arxiv_2004_09260.diagHeightBD`,
  `Papers.arxiv_2004_09260.IsBalancedAt`, `Papers.arxiv_2004_09260.WobblesAt`,
  `Papers.arxiv_2004_09260.isBalancedAt_iff_diagHeight_eq`,
  `Papers.arxiv_2004_09260.wobblesAt_imp_diagHeight_ne`
* `Papers.arxiv_2004_09260.exists_not_wobblesAt_of_continuous`
* `Papers.arxiv_2004_09260.IsIdealisedBalanced`,
  `Papers.arxiv_2004_09260.exists_idealisedBalanced_of_continuous`

## Source correspondence

* Section 2.2 (`wobbly28.tex`, lines 287–309): `DiagonalIntersection.coplanar_lifted_feet_at_iff`,
  `diagHeightAC`, `diagHeightBD`, `IsBalancedAt`, `WobblesAt`, `isBalancedAt_iff_diagHeight_eq`,
  `wobblesAt_imp_diagHeight_ne` (Lemma 2.1).
* Section 2.3 (`wobbly28.tex`, lines 313–375): `exists_not_wobblesAt_of_continuous` (Theorem 2.2),
  `IsIdealisedBalanced`, `exists_idealisedBalanced_of_continuous` (Remark 2.3(b)).
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2004_09260

/-! ### 1. Rotated 3D Coplanarity Equivalence -/

section RotatedCoplanarity

private noncomputable def rot3DLinear (θ : AddCircle (2 * Real.pi)) :
    EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let c : ℂ := (AddCircle.toCircle θ : ℂ)
  have hc : c.re ^ 2 + c.im ^ 2 = 1 := by
    have hnorm : Complex.normSq c = 1 := by
      rw [Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
    rw [Complex.normSq_apply] at hnorm
    linarith [sq c.re, sq c.im]
  { toFun := fun v ↦ WithLp.toLp 2 ![c.re * v 0 - c.im * v 1, c.im * v 0 + c.re * v 1, v 2]
    invFun := fun w ↦ WithLp.toLp 2 ![c.re * w 0 + c.im * w 1, -c.im * w 0 + c.re * w 1, w 2]
    left_inv := fun v ↦ by
      ext i; fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination (v 0) * hc
      · simp only [Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination (v 1) * hc
      · simp
    right_inv := fun w ↦ by
      ext i; fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination (w 0) * hc
      · simp only [Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination (w 1) * hc
      · simp
    map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
    map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp <;> ring }

private noncomputable def rot3DAffine (T : CyclicTable) (θ : AddCircle (2 * Real.pi)) :
    EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let z₀ : EuclideanSpace ℝ (Fin 3) := lift3D T.center 0
  { toFun := fun p ↦ z₀ +ᵥ rot3DLinear θ (p -ᵥ z₀)
    invFun := fun q ↦ z₀ +ᵥ (rot3DLinear θ).symm (q -ᵥ z₀)
    left_inv := fun p ↦ by simp [vadd_eq_add, vsub_eq_sub]
    right_inv := fun q ↦ by simp [vadd_eq_add, vsub_eq_sub]
    linear := rot3DLinear θ
    map_vadd' := fun p v ↦ by
      simp only [Equiv.coe_fn_mk, vadd_eq_add, vsub_eq_sub]
      rw [show (v + p) - z₀ = v + (p - z₀) by abel, map_add]
      abel }

private theorem rot3DAffine_lift3D_footPos (T : CyclicTable) (θ : AddCircle (2 * Real.pi))
    (E : TableLeg) (z : ℝ) :
    rot3DAffine T θ (lift3D (T.footPos E 0) z) = lift3D (T.footPos E θ) z := by
  ext i; fin_cases i
  · simp [rot3DAffine, rot3DLinear, lift3D_def, CyclicTable.footPos_def, unitCirclePoint_def,
      AddCircle.toCircle_add, zero_add, Circle.coe_mul, Complex.mul_re, Complex.mul_im,
      vadd_eq_add, vsub_eq_sub]
    ring
  · simp [rot3DAffine, rot3DLinear, lift3D_def, CyclicTable.footPos_def, unitCirclePoint_def,
      AddCircle.toCircle_add, zero_add, Circle.coe_mul, Complex.mul_re, Complex.mul_im,
      vadd_eq_add, vsub_eq_sub]
    ring
  · simp [rot3DAffine, rot3DLinear, lift3D_def, vadd_eq_add, vsub_eq_sub]

private theorem coplanar_affineEquiv_image_iff
    {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]
    (e : P ≃ᵃ[ℝ] P) (S : Set P) :
    Coplanar ℝ (e '' S) ↔ Coplanar ℝ S := by
  have hvsub : ∀ x y : P, e x -ᵥ e y = e.linear (x -ᵥ y) := by
    intro x y
    have h := e.map_vadd y (x -ᵥ y)
    rw [vsub_vadd] at h
    rw [h, vadd_vsub]
  have hvec : vectorSpan ℝ (e '' S) = (vectorSpan ℝ S).map e.linear.toLinearMap := by
    rw [vectorSpan_def, vectorSpan_def, Submodule.map_span]
    congr 1
    ext v
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨x -ᵥ y, ⟨x, hx, y, hy, rfl⟩, (hvsub x y).symm⟩
    · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      exact ⟨e x, ⟨x, hx, rfl⟩, e y, ⟨y, hy, rfl⟩, hvsub x y⟩
  rw [coplanar_iff_finrank_le_two, coplanar_iff_finrank_le_two, hvec,
    LinearEquiv.finrank_map_eq]

/-- Lifted feet `{lift3D (T.footPos .A θ) zA, …, lift3D (T.footPos .D θ) zD}` at rotation angle
`θ` are coplanar in `ℝ³` if and only if `τ * zA + (1 - τ) * zC = μ * zB + (1 - μ) * zD` (`§2.2`). -/
theorem DiagonalIntersection.coplanar_lifted_feet_at_iff {T : CyclicTable}
    (d : DiagonalIntersection T) (hinj : Function.Injective T.initAngle)
    (θ : AddCircle (2 * Real.pi)) (zA zB zC zD : ℝ) :
    Coplanar ℝ
      ({lift3D (T.footPos .A θ) zA, lift3D (T.footPos .B θ) zB,
        lift3D (T.footPos .C θ) zC, lift3D (T.footPos .D θ) zD} :
        Set (EuclideanSpace ℝ (Fin 3))) ↔
      d.τ * zA + (1 - d.τ) * zC = d.μ * zB + (1 - d.μ) * zD := by
  have himg :
      (rot3DAffine T θ) ''
        ({lift3D (T.footPos .A 0) zA, lift3D (T.footPos .B 0) zB,
          lift3D (T.footPos .C 0) zC, lift3D (T.footPos .D 0) zD} :
          Set (EuclideanSpace ℝ (Fin 3))) =
        {lift3D (T.footPos .A θ) zA, lift3D (T.footPos .B θ) zB,
          lift3D (T.footPos .C θ) zC, lift3D (T.footPos .D θ) zD} := by
    simp [Set.image_insert_eq, Set.image_singleton, rot3DAffine_lift3D_footPos]
  rw [← himg, coplanar_affineEquiv_image_iff]
  exact d.coplanar_lifted_feet_iff hinj zA zB zC zD

end RotatedCoplanarity

/-! ### 2. Diagonal Touchdown Heights, Stability, and the Touchdown Lemma (Lemma 2.1) -/

section TouchdownLemma

/-- Vertical height `h_{AC}(θ) = τ h_A(θ) + (1 - τ) h_C(θ)` of the diagonal intersection `X`
after an `AC`-touchdown at rotation angle `θ` (`§2.2`). -/
def diagHeightAC {T : CyclicTable} (d : DiagonalIntersection T)
    (h : TableLeg → AddCircle (2 * Real.pi) → ℝ) (θ : AddCircle (2 * Real.pi)) : ℝ :=
  d.τ * h .A θ + (1 - d.τ) * h .C θ

/-- Unapplied unfolding lemma for `diagHeightAC`. -/
theorem diagHeightAC_def {T : CyclicTable} (d : DiagonalIntersection T)
    (h : TableLeg → AddCircle (2 * Real.pi) → ℝ) :
    diagHeightAC d h = fun θ ↦ d.τ * h .A θ + (1 - d.τ) * h .C θ := by
  ext θ; rw [diagHeightAC]

/-- Evaluation lemma for `diagHeightAC`. -/
@[simp]
theorem diagHeightAC_apply {T : CyclicTable} (d : DiagonalIntersection T)
    (h : TableLeg → AddCircle (2 * Real.pi) → ℝ) (θ : AddCircle (2 * Real.pi)) :
    diagHeightAC d h θ = d.τ * h .A θ + (1 - d.τ) * h .C θ := by
  rw [diagHeightAC]

/-- Vertical height `h_{BD}(θ) = μ h_B(θ) + (1 - μ) h_D(θ)` of the diagonal intersection `X`
after a `BD`-touchdown at rotation angle `θ` (`§2.2`). -/
def diagHeightBD {T : CyclicTable} (d : DiagonalIntersection T)
    (h : TableLeg → AddCircle (2 * Real.pi) → ℝ) (θ : AddCircle (2 * Real.pi)) : ℝ :=
  d.μ * h .B θ + (1 - d.μ) * h .D θ

/-- Unapplied unfolding lemma for `diagHeightBD`. -/
theorem diagHeightBD_def {T : CyclicTable} (d : DiagonalIntersection T)
    (h : TableLeg → AddCircle (2 * Real.pi) → ℝ) :
    diagHeightBD d h = fun θ ↦ d.μ * h .B θ + (1 - d.μ) * h .D θ := by
  ext θ; rw [diagHeightBD]

/-- Evaluation lemma for `diagHeightBD`. -/
@[simp]
theorem diagHeightBD_apply {T : CyclicTable} (d : DiagonalIntersection T)
    (h : TableLeg → AddCircle (2 * Real.pi) → ℝ) (θ : AddCircle (2 * Real.pi)) :
    diagHeightBD d h θ = d.μ * h .B θ + (1 - d.μ) * h .D θ := by
  rw [diagHeightBD]

private theorem continuous_diagHeightAC {T : CyclicTable} (d : DiagonalIntersection T)
    {h : TableLeg → AddCircle (2 * Real.pi) → ℝ} (hcont : ∀ E, Continuous (h E)) :
    Continuous (diagHeightAC d h) := by
  rw [diagHeightAC_def]
  exact (continuous_const.mul (hcont .A)).add (continuous_const.mul (hcont .C))

private theorem continuous_diagHeightBD {T : CyclicTable} (d : DiagonalIntersection T)
    {h : TableLeg → AddCircle (2 * Real.pi) → ℝ} (hcont : ∀ E, Continuous (h E)) :
    Continuous (diagHeightBD d h) := by
  rw [diagHeightBD_def]
  exact (continuous_const.mul (hcont .B)).add (continuous_const.mul (hcont .D))

/-- A cyclic table `T` with leg touchdown heights `h` is balanced (does not wobble) at rotation
angle `θ` when the four lifted foot positions `(footPos E θ, h E θ)` in `ℝ³` lie on a common
plane (`§2.1`, `§2.2`). -/
def IsBalancedAt (T : CyclicTable) (h : TableLeg → AddCircle (2 * Real.pi) → ℝ)
    (θ : AddCircle (2 * Real.pi)) : Prop :=
  Coplanar ℝ
    ({lift3D (T.footPos .A θ) (h .A θ), lift3D (T.footPos .B θ) (h .B θ),
      lift3D (T.footPos .C θ) (h .C θ), lift3D (T.footPos .D θ) (h .D θ)} :
      Set (EuclideanSpace ℝ (Fin 3)))

/-- Unapplied unfolding lemma for `IsBalancedAt`. -/
theorem isBalancedAt_def (T : CyclicTable) (h : TableLeg → AddCircle (2 * Real.pi) → ℝ) :
    IsBalancedAt T h = fun θ ↦
      Coplanar ℝ
        ({lift3D (T.footPos .A θ) (h .A θ), lift3D (T.footPos .B θ) (h .B θ),
          lift3D (T.footPos .C θ) (h .C θ), lift3D (T.footPos .D θ) (h .D θ)} :
          Set (EuclideanSpace ℝ (Fin 3))) := by
  ext θ; rw [IsBalancedAt]

/-- Logical characterization of `IsBalancedAt`. -/
@[simp]
theorem isBalancedAt_iff (T : CyclicTable) (h : TableLeg → AddCircle (2 * Real.pi) → ℝ)
    (θ : AddCircle (2 * Real.pi)) :
    IsBalancedAt T h θ ↔
      Coplanar ℝ
        ({lift3D (T.footPos .A θ) (h .A θ), lift3D (T.footPos .B θ) (h .B θ),
          lift3D (T.footPos .C θ) (h .C θ), lift3D (T.footPos .D θ) (h .D θ)} :
          Set (EuclideanSpace ℝ (Fin 3))) :=
  Iff.rfl

/-- A cyclic table `T` with leg touchdown heights `h` wobbles at rotation angle `θ` when its four
lifted foot positions are not coplanar in `ℝ³` (`§2.2`). -/
def WobblesAt (T : CyclicTable) (h : TableLeg → AddCircle (2 * Real.pi) → ℝ)
    (θ : AddCircle (2 * Real.pi)) : Prop :=
  ¬ IsBalancedAt T h θ

/-- Unapplied unfolding lemma for `WobblesAt`. -/
theorem wobblesAt_def (T : CyclicTable) (h : TableLeg → AddCircle (2 * Real.pi) → ℝ) :
    WobblesAt T h = fun θ ↦ ¬ IsBalancedAt T h θ := by
  ext θ; rw [WobblesAt]

/-- Logical characterization of `WobblesAt`. -/
@[simp]
theorem wobblesAt_iff (T : CyclicTable) (h : TableLeg → AddCircle (2 * Real.pi) → ℝ)
    (θ : AddCircle (2 * Real.pi)) :
    WobblesAt T h θ ↔ ¬ IsBalancedAt T h θ :=
  Iff.rfl

/-- At any rotation angle `θ`, the table `T` is balanced if and only if the two diagonal
intersection heights `diagHeightBD d h θ` and `diagHeightAC d h θ` agree (`§2.2`). -/
theorem isBalancedAt_iff_diagHeight_eq {T : CyclicTable} (hinj : Function.Injective T.initAngle)
    (d : DiagonalIntersection T) (h : TableLeg → AddCircle (2 * Real.pi) → ℝ)
    (θ : AddCircle (2 * Real.pi)) :
    IsBalancedAt T h θ ↔ diagHeightBD d h θ = diagHeightAC d h θ := by
  rw [isBalancedAt_iff, d.coplanar_lifted_feet_at_iff hinj θ, diagHeightAC_apply,
    diagHeightBD_apply, eq_comm]

/-- **Touchdown Lemma** (Lemma 2.1, `§2.2`, `wobbly28.tex`, lines 287–292): if the table wobbles
at rotation angle `θ`, then the diagonal intersection heights `h_{BD}(θ)` and `h_{AC}(θ)` are
distinct. -/
theorem wobblesAt_imp_diagHeight_ne {T : CyclicTable} (hinj : Function.Injective T.initAngle)
    (d : DiagonalIntersection T) (h : TableLeg → AddCircle (2 * Real.pi) → ℝ)
    (θ : AddCircle (2 * Real.pi)) (hwob : WobblesAt T h θ) :
    diagHeightBD d h θ ≠ diagHeightAC d h θ := by
  rw [wobblesAt_iff, isBalancedAt_iff_diagHeight_eq hinj d h θ] at hwob
  exact hwob

end TouchdownLemma

/-! ### 3. Table-Turning Theorem via Kronecker–Weyl Equidistribution (Theorem 2.2) -/

section TableTurningTheorem

private lemma addOrderOf_one_addCircle_two_pi_eq_zero :
    addOrderOf ((1 : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
  by_contra hne
  have hfin : IsOfFinAddOrder ((1 : ℝ) : AddCircle (2 * Real.pi)) := by
    rw [← addOrderOf_pos_iff]
    exact Nat.pos_of_ne_zero hne
  rw [isOfFinAddOrder_iff_nsmul_eq_zero] at hfin
  rcases hfin with ⟨n, hn, hzero⟩
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_one, AddCircle.coe_eq_zero_iff] at hzero
  rcases hzero with ⟨k, hk⟩
  have hk0 : k ≠ 0 := by
    intro h0
    subst h0
    simp at hk
    exact hn.ne' (Nat.cast_eq_zero.mp hk.symm)
  rw [zsmul_eq_mul] at hk
  have hpi : Real.pi = ((n : ℚ) / (2 * (k : ℚ)) : ℚ) := by
    have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk0
    push_cast
    field_simp [hkR]
    linarith
  exact irrational_pi ⟨(n : ℚ) / (2 * (k : ℚ)), hpi.symm⟩

private lemma exists_pos_margin_of_continuous_ne_zero
    {g : AddCircle (2 * Real.pi) → ℝ} (hg : Continuous g) (hne : ∀ θ, g θ ≠ 0) :
    ∃ ε > 0, (∀ θ, ε < g θ) ∨ (∀ θ, g θ < -ε) := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hsign : (∀ θ, 0 < g θ) ∨ (∀ θ, g θ < 0) := by
    have hdisj : Disjoint (g ⁻¹' Set.Ioi 0) (g ⁻¹' Set.Iio 0) :=
      Set.disjoint_left.mpr fun θ h1 h2 ↦ lt_asymm h1 h2
    have huniv : Set.univ ⊆ g ⁻¹' Set.Ioi 0 ∪ g ⁻¹' Set.Iio 0 := by
      intro θ _
      rcases lt_or_gt_of_ne (hne θ) with hlt | hgt
      · exact Or.inr hlt
      · exact Or.inl hgt
    rcases isConnected_univ.2.subset_or_subset (isOpen_Ioi.preimage hg) (isOpen_Iio.preimage hg)
      hdisj huniv with hpos | hneg
    · exact Or.inl fun θ ↦ hpos (Set.mem_univ θ)
    · exact Or.inr fun θ ↦ hneg (Set.mem_univ θ)
  rcases hsign with hpos | hneg
  · obtain ⟨θ₀, _, hmin⟩ :=
      isCompact_univ.exists_isMinOn Set.univ_nonempty hg.continuousOn
    refine ⟨g θ₀ / 2, half_pos (hpos θ₀), Or.inl fun θ ↦ ?_⟩
    have hle : g θ₀ ≤ g θ := hmin (Set.mem_univ θ)
    linarith [hpos θ₀]
  · obtain ⟨θ₀, _, hmax⟩ :=
      isCompact_univ.exists_isMaxOn Set.univ_nonempty hg.continuousOn
    refine ⟨-g θ₀ / 2, by linarith [hneg θ₀], Or.inr fun θ ↦ ?_⟩
    have hle : g θ ≤ g θ₀ := hmax (Set.mem_univ θ)
    linarith [hneg θ₀]

private lemma tendsto_cesaro_Icc_of_tendsto_cesaro_range
    {g : AddCircle (2 * Real.pi) → ℝ} (hg : Continuous g)
    (a : AddCircle (2 * Real.pi)) {L : ℝ}
    (hrange : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, g (k • a)) atTop (nhds L)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N, g (i • a)) atTop (nhds L) := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  have hinv : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * (2 * |M|)) atTop (nhds 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (2 * |M|)
  have hdiff_zero : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * (g (N • a) - g 0)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hinv
    rw [norm_mul, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
    gcongr
    have h1 : ‖g (N • a)‖ ≤ |M| := (hM (N • a) (Set.mem_univ _)).trans (le_abs_self M)
    have h2 : ‖g 0‖ ≤ |M| := (hM 0 (Set.mem_univ _)).trans (le_abs_self M)
    calc
      ‖g (N • a) - g 0‖ ≤ ‖g (N • a)‖ + ‖g 0‖ := norm_sub_le _ _
      _ ≤ |M| + |M| := add_le_add h1 h2
      _ = 2 * |M| := by ring
  have hev : ∀ᶠ N : ℕ in atTop,
      (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N, g (i • a) =
        (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, g (k • a) + (N : ℝ)⁻¹ * (g (N • a) - g 0) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hsum : ∑ i ∈ Finset.Icc 1 N, g (i • a) =
        (∑ k ∈ Finset.range N, g (k • a)) + (g (N • a) - g 0) := by
      have hrange_eq : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
        ext x
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        omega
      have h0_not_mem : (0 : ℕ) ∉ Finset.Icc 1 N := by simp
      have h1 : ∑ k ∈ Finset.range (N + 1), g (k • a) =
          g 0 + ∑ i ∈ Finset.Icc 1 N, g (i • a) := by
        rw [hrange_eq, Finset.sum_insert h0_not_mem, zero_nsmul]
      rw [Finset.sum_range_succ] at h1
      linarith
    rw [hsum, mul_add]
  simpa using (hrange.add hdiff_zero).congr' (hev.mono fun _ h ↦ h.symm)

private lemma integral_diagHeight_diff_eq_zero {T : CyclicTable}
    (d : DiagonalIntersection T) (h : TableLeg → AddCircle (2 * Real.pi) → ℝ)
    (hcont : ∀ E, Continuous (h E))
    (htrans : ∀ E θ, h E θ = h .A (θ + T.initAngle E)) :
    ∫ θ, (diagHeightBD d h θ - diagHeightAC d h θ) ∂
      (@AddCircle.haarAddCircle (2 * Real.pi) ⟨by positivity⟩) = 0 := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let μ : Measure (AddCircle (2 * Real.pi)) := AddCircle.haarAddCircle
  have hint_eq : ∀ E : TableLeg, ∫ θ, h E θ ∂μ = ∫ θ, h .A θ ∂μ := by
    intro E
    calc
      ∫ θ, h E θ ∂μ = ∫ θ, h .A (θ + T.initAngle E) ∂μ := by
        simp_rw [htrans E]
      _ = ∫ θ, h .A θ ∂μ := MeasureTheory.integral_add_right_eq_self (h .A) (T.initAngle E)
  have hint_leg : ∀ E : TableLeg, Integrable (h E) μ := fun E ↦
    (hcont E).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace (h E))
  have hint_BD : ∫ θ, diagHeightBD d h θ ∂μ = ∫ θ, h .A θ ∂μ := by
    have hfun : (fun θ ↦ diagHeightBD d h θ) =
        fun θ ↦ d.μ * h .B θ + (1 - d.μ) * h .D θ := funext (diagHeightBD_apply d h)
    rw [hfun, integral_add ((hint_leg .B).const_mul d.μ) ((hint_leg .D).const_mul (1 - d.μ)),
      integral_const_mul, integral_const_mul, hint_eq .B, hint_eq .D]
    ring
  have hint_AC : ∫ θ, diagHeightAC d h θ ∂μ = ∫ θ, h .A θ ∂μ := by
    have hfun : (fun θ ↦ diagHeightAC d h θ) =
        fun θ ↦ d.τ * h .A θ + (1 - d.τ) * h .C θ := funext (diagHeightAC_apply d h)
    rw [hfun, integral_add ((hint_leg .A).const_mul d.τ) ((hint_leg .C).const_mul (1 - d.τ)),
      integral_const_mul, integral_const_mul, hint_eq .C]
    ring
  rw [integral_sub (continuous_diagHeightBD d hcont |>.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (continuous_diagHeightAC d hcont |>.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)), hint_BD, hint_AC, sub_self]

/-- **Table-Turning Theorem** (Theorem 2.2, `§2.3`, `wobbly28.tex`, lines 313–367): if the leg
touchdown height functions `h_E` are continuous and satisfy rotational translation equivariance
`h_E(θ) = h_A(θ + θ_E)`, then there exists a rotation angle `θ : ℝ / 2πℤ` at which the table does
not wobble (`¬ WobblesAt T h θ` and `diagHeightBD d h θ = diagHeightAC d h θ`). -/
theorem exists_not_wobblesAt_of_continuous {T : CyclicTable}
    (hinj : Function.Injective T.initAngle) (d : DiagonalIntersection T)
    (h : TableLeg → AddCircle (2 * Real.pi) → ℝ)
    (hcont : ∀ E, Continuous (h E))
    (htrans : ∀ E θ, h E θ = h .A (θ + T.initAngle E)) :
    ∃ θ : AddCircle (2 * Real.pi),
      ¬ WobblesAt T h θ ∧ diagHeightBD d h θ = diagHeightAC d h θ := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  by_contra hno
  push Not at hno
  let hΔ : AddCircle (2 * Real.pi) → ℝ := fun θ ↦ diagHeightBD d h θ - diagHeightAC d h θ
  have hΔ_cont : Continuous hΔ :=
    (continuous_diagHeightBD d hcont).sub (continuous_diagHeightAC d hcont)
  have hΔ_ne : ∀ θ : AddCircle (2 * Real.pi), hΔ θ ≠ 0 := by
    intro θ hzero
    have heq : diagHeightBD d h θ = diagHeightAC d h θ := sub_eq_zero.mp hzero
    have hbal : ¬ WobblesAt T h θ := by
      rw [wobblesAt_iff, not_not, isBalancedAt_iff_diagHeight_eq hinj d h θ]
      exact heq
    exact hno θ hbal heq
  obtain ⟨ε, hε, hbound⟩ := exists_pos_margin_of_continuous_ne_zero hΔ_cont hΔ_ne
  let θ₀ : AddCircle (2 * Real.pi) := ((1 : ℝ) : AddCircle (2 * Real.pi))
  have hθ₀ : addOrderOf θ₀ = 0 := addOrderOf_one_addCircle_two_pi_eq_zero
  let fΔ : C(AddCircle (2 * Real.pi), ℝ) := ⟨hΔ, hΔ_cont⟩
  have hunif := AddCircle.tendstoUniformly_cesaro_add_left hθ₀ fΔ
  have hrange : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, hΔ (k • θ₀))
      atTop (nhds (∫ θ, hΔ θ ∂AddCircle.haarAddCircle)) := by
    simpa [fΔ] using hunif.tendsto_at 0
  have hIcc : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N, hΔ (i • θ₀))
      atTop (nhds 0) := by
    have hlim := tendsto_cesaro_Icc_of_tendsto_cesaro_range hΔ_cont θ₀ hrange
    rwa [integral_diagHeight_diff_eq_zero d h hcont htrans] at hlim
  rcases hbound with hpos | hneg
  · have hge : ∀ᶠ N : ℕ in atTop, ε ≤ (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N, hΔ (i • θ₀) := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hsum : (N : ℝ) * ε ≤ ∑ i ∈ Finset.Icc 1 N, hΔ (i • θ₀) := by
        calc
          (N : ℝ) * ε = ∑ _ ∈ Finset.Icc 1 N, ε := by simp
          _ ≤ ∑ i ∈ Finset.Icc 1 N, hΔ (i • θ₀) :=
            Finset.sum_le_sum fun i _ ↦ (hpos (i • θ₀)).le
      rw [le_inv_mul_iff₀ hNpos]
      linarith
    linarith [ge_of_tendsto hIcc hge]
  · have hle : ∀ᶠ N : ℕ in atTop, (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N, hΔ (i • θ₀) ≤ -ε := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hsum : ∑ i ∈ Finset.Icc 1 N, hΔ (i • θ₀) ≤ (N : ℝ) * (-ε) := by
        calc
          ∑ i ∈ Finset.Icc 1 N, hΔ (i • θ₀) ≤ ∑ _ ∈ Finset.Icc 1 N, (-ε) :=
            Finset.sum_le_sum fun i _ ↦ (hneg (i • θ₀)).le
          _ = (N : ℝ) * (-ε) := by simp
      rw [inv_mul_le_iff₀ hNpos]
      linarith
    linarith [le_of_tendsto hIcc hle]

end TableTurningTheorem

/-! ### 4. Idealised Vertical-Drop Terrain Model (Remark 2.3(b)) -/

section IdealisedTerrainModel

/-- A cyclic table `T` is balanced in the idealised vertical-drop model of Remark 2.3(b) on a
terrain graph `z = f(x, y)` at rotation angle `θ` when the four vertically lifted foot positions
`(footPos E θ, f (footPos E θ))` in `ℝ³` are coplanar. (For the rigid-body model accounting for
tilted shadows, see `RigidCoordinates.lean` and `EqualHovering.lean`.) -/
def IsIdealisedBalanced (T : CyclicTable) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (θ : AddCircle (2 * Real.pi)) : Prop :=
  IsBalancedAt T (fun E φ ↦ f (T.footPos E φ)) θ

/-- Unapplied unfolding lemma for `IsIdealisedBalanced`. -/
theorem isIdealisedBalanced_def (T : CyclicTable) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsIdealisedBalanced T f = fun θ ↦ IsBalancedAt T (fun E φ ↦ f (T.footPos E φ)) θ := by
  ext θ; rw [IsIdealisedBalanced]

/-- Logical characterization of `IsIdealisedBalanced`. -/
@[simp]
theorem isIdealisedBalanced_iff (T : CyclicTable) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (θ : AddCircle (2 * Real.pi)) :
    IsIdealisedBalanced T f θ ↔ IsBalancedAt T (fun E φ ↦ f (T.footPos E φ)) θ :=
  Iff.rfl

private theorem continuous_unitCirclePoint : Continuous unitCirclePoint := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hre : Continuous (fun ψ : AddCircle (2 * Real.pi) ↦ (AddCircle.toCircle ψ : ℂ).re) :=
    Complex.continuous_re.comp (continuous_subtype_val.comp AddCircle.continuous_toCircle)
  have him : Continuous (fun ψ : AddCircle (2 * Real.pi) ↦ (AddCircle.toCircle ψ : ℂ).im) :=
    Complex.continuous_im.comp (continuous_subtype_val.comp AddCircle.continuous_toCircle)
  have heq : unitCirclePoint = fun ψ : AddCircle (2 * Real.pi) ↦
      (WithLp.toLp 2 ![(AddCircle.toCircle ψ : ℂ).re, (AddCircle.toCircle ψ : ℂ).im] :
        EuclideanSpace ℝ (Fin 2)) :=
    funext unitCirclePoint_def
  rw [heq]
  refine (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact hre
  · exact him

private theorem continuous_footPos (T : CyclicTable) (E : TableLeg) :
    Continuous (fun θ : AddCircle (2 * Real.pi) ↦ T.footPos E θ) := by
  have heq : (fun θ : AddCircle (2 * Real.pi) ↦ T.footPos E θ) =
      fun θ ↦ T.center + T.radius • unitCirclePoint (θ + T.initAngle E) :=
    funext (T.footPos_def E)
  have hshift : Continuous (fun θ : AddCircle (2 * Real.pi) ↦ θ + T.initAngle E) :=
    continuous_id.add continuous_const
  have hsmul : Continuous (fun θ : AddCircle (2 * Real.pi) ↦
      T.radius • unitCirclePoint (θ + T.initAngle E)) :=
    (continuous_const (y := T.radius)).smul (continuous_unitCirclePoint.comp hshift)
  rw [heq]
  exact continuous_const.add hsmul

/-- **Idealised Vertical-Drop Balancing** (Theorem 2.2 and Remark 2.3(b), `wobbly28.tex`, lines
313–375): for any cyclic table `T` with injective leg angles, interior diagonal intersection `d`,
and continuous terrain `f : ℝ² → ℝ`, there exists a rotation angle `θ` at which the vertically
lifted terrain contact points are coplanar. -/
theorem exists_idealisedBalanced_of_continuous {T : CyclicTable}
    (hinj : Function.Injective T.initAngle) (d : DiagonalIntersection T)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Continuous f) :
    ∃ θ : AddCircle (2 * Real.pi), IsIdealisedBalanced T f θ := by
  let h : TableLeg → AddCircle (2 * Real.pi) → ℝ := fun E φ ↦ f (T.footPos E φ)
  have hcont : ∀ E, Continuous (h E) := fun E ↦ hf.comp (continuous_footPos T E)
  have htrans : ∀ E φ, h E φ = h .A (φ + T.initAngle E) := fun E φ ↦ by
    dsimp only [h]
    rw [T.footPos_translation]
  obtain ⟨θ, hwob, _⟩ := exists_not_wobblesAt_of_continuous hinj d h hcont htrans
  rw [wobblesAt_iff, not_not] at hwob
  exact ⟨θ, hwob⟩

end IdealisedTerrainModel

end Papers.arxiv_2004_09260
