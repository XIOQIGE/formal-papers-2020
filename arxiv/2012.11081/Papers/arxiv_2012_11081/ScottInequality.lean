module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mizan R. Khan, Riaz R. Khan, "To count
   clean triangles we count on $imph(n)$", arXiv:2012.11081, https://arxiv.org/abs/2012.11081.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_11081.Defs

import Mathlib.Tactic

/-!
# Scott's Inequality for Lattice Triangles

This module formalizes Section 2 of Mizan R. Khan and Riaz R. Khan, *"To count clean triangles we
count on $imph(n)$"* (`arXiv:2012.11081`), establishing the horizontal-base unimodular normal form
for lattice triangles and Scott's boundary-versus-interior inequality under standard Lean axioms.

## Main declarations

* `UnimodularEquivTriangle.ncard_latticePoints_interior_eq` and
  `UnimodularEquivTriangle.ncard_latticePoints_frontier_eq`: preservation of interior and boundary
  lattice-point counts under unimodular equivalence.
* `unimod_map`: every planar lattice triangle is unimodularly equivalent to one with vertices
  `(0, 0)`, `(b, 0)`, `(m, h)` satisfying `0 < b`, `0 < h`, `0 ≤ m < h`, `gcd(m, h) ≤ b`, and
  `gcd(m - b, h) ≤ b`.
* `fig1_example`: explicit unimodular equivalence between `(0, 0), (-3, -3), (2, 4)` and
  `(0, 0), (3, 0), (2, 2)`.
* `scott_inequality`: if a planar lattice triangle `T` has `I ≥ 1` interior lattice points and
  `B` boundary lattice points, then `B ≤ 2 * I + 7`.
* `fig2_extreme_case` and `fig2_extreme_case_equality`: the triangle `(1, 1), (1, 4), (4, 1)`
  satisfies `I = 1`, `B = 9`, attaining equality `B = 2 * I + 7`.

## Source correspondence

* `main.tex` (`arXiv:2012.11081`, Section 2):
  - Lemma (, `main.tex:96-134`): `unimod_map`.
  - Unimodular equivalence example (, `main.tex:136`): `fig1_example`.
  - Extreme-case equality witness (, `main.tex:173-197`):
    `fig2_extreme_case`, `fig2_extreme_case_equality`.
  - Theorem (Scott, , `main.tex:199-240`):
    `scott_inequality_lower_bound`, `scott_inequality_reduced`, `scott_inequality`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_11081

open Set EuclideanGeometry AlgebraicGeometry Polygon

/-! ### Unimodular Invariance of Lattice-Point Counts -/

section UnimodularInvariance

/-- Unimodular equivalence preserves the number of interior lattice points of a lattice
triangle. -/
theorem UnimodularEquivTriangle.ncard_latticePoints_interior_eq
    {T₁ T₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (h : UnimodularEquivTriangle T₁ T₂) :
    (Polygon.latticePoints (interior T₁.closedInterior)).ncard =
      (Polygon.latticePoints (interior T₂.closedInterior)).ncard := by
  obtain ⟨_, _, f, himg⟩ := unimodularEquivTriangle_iff_exists_intAffineEquiv.mp h
  have hf_int : intAffineEquivToEuclidean f '' interior T₁.closedInterior =
      interior T₂.closedInterior := by
    rw [(intAffineEquivToEuclidean_isHomeomorph f).image_interior, himg]
  have hpts : latticePoints (interior T₂.closedInterior) =
      f '' latticePoints (interior T₁.closedInterior) := by
    rw [← hf_int, latticePoints_image_intAffineEquivToEuclidean]
  rw [hpts, Set.ncard_image_of_injective _ f.injective]

/-- Unimodular equivalence preserves the number of boundary lattice points of a lattice
triangle. -/
theorem UnimodularEquivTriangle.ncard_latticePoints_frontier_eq
    {T₁ T₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (h : UnimodularEquivTriangle T₁ T₂) :
    (Polygon.latticePoints (frontier T₁.closedInterior)).ncard =
      (Polygon.latticePoints (frontier T₂.closedInterior)).ncard := by
  obtain ⟨_, _, f, himg⟩ := unimodularEquivTriangle_iff_exists_intAffineEquiv.mp h
  have hf_fr : intAffineEquivToEuclidean f '' frontier T₁.closedInterior =
      frontier T₂.closedInterior := by
    rw [(intAffineEquivToEuclidean_isHomeomorph f).image_frontier, himg]
  have hpts : latticePoints (frontier T₂.closedInterior) =
      f '' latticePoints (frontier T₁.closedInterior) := by
    rw [← hf_fr, latticePoints_image_intAffineEquivToEuclidean]
  rw [hpts, Set.ncard_image_of_injective _ f.injective]

end UnimodularInvariance

/-! ### Unimodular Horizontal-Base Normal Form (`main.tex:96-136`) -/

section UnimodularNormalForm

private lemma latticeTriangle_cyclic_rot (a b c : Fin 2 → ℤ) :
    latticeTriangle b c a = latticeTriangle a b c := by
  simp only [latticeTriangle_def]
  congr 1
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private lemma intDet2_cyclic_rot (a b c : Fin 2 → ℤ) :
    intDet2 (b - a) (c - a) = intDet2 (c - b) (a - b) := by
  simp only [intDet2_def, Pi.sub_apply]
  ring

private lemma exists_max_edge_perm (v₀ v₁ v₂ : Fin 2 → ℤ)
    (hdet : intDet2 (v₁ - v₀) (v₂ - v₀) ≠ 0) :
    ∃ p q r : Fin 2 → ℤ,
      latticeTriangle p q r = latticeTriangle v₀ v₁ v₂ ∧
      intDet2 (q - p) (r - p) ≠ 0 ∧
      Int.gcd (r 0 - q 0) (r 1 - q 1) ≤ Int.gcd (q 0 - p 0) (q 1 - p 1) ∧
      Int.gcd (p 0 - r 0) (p 1 - r 1) ≤ Int.gcd (q 0 - p 0) (q 1 - p 1) := by
  let g₀₁ := Int.gcd (v₁ 0 - v₀ 0) (v₁ 1 - v₀ 1)
  let g₁₂ := Int.gcd (v₂ 0 - v₁ 0) (v₂ 1 - v₁ 1)
  let g₂₀ := Int.gcd (v₀ 0 - v₂ 0) (v₀ 1 - v₂ 1)
  by_cases h1 : g₁₂ ≤ g₀₁ ∧ g₂₀ ≤ g₀₁
  · exact ⟨v₀, v₁, v₂, rfl, hdet, h1.1, h1.2⟩
  · by_cases h2 : g₀₁ ≤ g₁₂ ∧ g₂₀ ≤ g₁₂
    · refine ⟨v₁, v₂, v₀, latticeTriangle_cyclic_rot v₀ v₁ v₂, ?_, h2.2, h2.1⟩
      rwa [← intDet2_cyclic_rot v₀ v₁ v₂]
    · have h3 : g₀₁ ≤ g₂₀ ∧ g₁₂ ≤ g₂₀ := by omega
      refine ⟨v₂, v₀, v₁, ?_, ?_, h3.1, h3.2⟩
      · rw [latticeTriangle_cyclic_rot v₁ v₂ v₀, latticeTriangle_cyclic_rot v₀ v₁ v₂]
      · rwa [← intDet2_cyclic_rot v₁ v₂ v₀, ← intDet2_cyclic_rot v₀ v₁ v₂]

private def reflectYIntEquiv : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) where
  toFun z := ![z 0, -z 1]
  invFun z := ![z 0, -z 1]
  left_inv z := by ext i; fin_cases i <;> simp
  right_inv z := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp; ring
  map_smul' c x := by ext i; fin_cases i <;> simp

private def shearXIntEquiv (qd : ℤ) : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) where
  toFun z := ![z 0 - qd * z 1, z 1]
  invFun z := ![z 0 + qd * z 1, z 1]
  left_inv z := by ext i; fin_cases i <;> simp
  right_inv z := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp; ring
  map_smul' c x := by ext i; fin_cases i <;> simp; ring

private lemma intLength_pair_eq_gcd (x y : Fin 2 → ℤ) :
    ZLattice.intLength x y = Int.gcd (y 0 - x 0) (y 1 - x 1) := by
  rw [ZLattice.intLength_def]

/-- **Horizontal-base unimodular normal form** (, `main.tex:96-105`): every
planar lattice triangle `T` is unimodularly equivalent to a lattice triangle with vertices
`(0, 0)`, `(b, 0)`, `(m, h)` satisfying `0 < b`, `0 < h`, `0 ≤ m < h`, `gcd(m, h) ≤ b`, and
`gcd(m - b, h) ≤ b`. -/
theorem unimod_map (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hT : T.toPolygon.IsLatticePolygon) :
    ∃ (b m h : ℤ) (hdet : intDet2 (![b, 0] - ![0, 0]) (![m, h] - ![0, 0]) ≠ 0),
      0 < b ∧ 0 < h ∧ 0 ≤ m ∧ m < h ∧
      (Int.gcd m h : ℤ) ≤ b ∧ (Int.gcd (m - b) h : ℤ) ≤ b ∧
      UnimodularEquivTriangle T (Polygon.mkLatticeTriangle ![0, 0] ![b, 0] ![m, h] hdet) := by
  obtain ⟨v₀, v₁, v₂, hdet₀, rfl⟩ := exists_vertices_of_isLatticePolygon T hT
  obtain ⟨p, q, r, htri, hdet_pqr, hle₁, hle₂⟩ := exists_max_edge_perm v₀ v₁ v₂ hdet₀
  let u : Fin 2 → ℤ := q - p
  have hu_ne : u ≠ 0 := fun hu ↦ hdet_pqr (by
    change intDet2 u (r - p) ≠ 0 at hdet_pqr
    rw [hu, intDet2_def] at hdet_pqr
    simp at hdet_pqr)
  let bNat : ℕ := Int.gcd (u 0) (u 1)
  let b : ℤ := (bNat : ℤ)
  have hbNat_pos : 0 < bNat := by
    by_contra hle
    have h0 : bNat = 0 := by omega
    have hzero := Int.gcd_eq_zero_iff.mp h0
    apply hu_ne
    ext i
    fin_cases i
    · exact hzero.1
    · exact hzero.2
  have hb_pos : 0 < b := Int.natCast_pos.mpr hbNat_pos
  let w : Fin 2 → ℤ := ZLattice.primitiveDir u
  have hw_prim : ZLattice.IsPrimitiveVec w := ZLattice.isPrimitiveVec_primitiveDir hu_ne
  have hw_mul : b • w = u := ZLattice.intLength_smul_primitiveDir u
  obtain ⟨C, hC⟩ := ZLattice.isPrimitiveVec_iff_exists_gl.mp hw_prim
  let eC : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) := (Matrix.GeneralLinearGroup.toLin C).toLinearEquiv
  have heC_inv : eC.symm w = ![1, 0] :=
    eC.injective (by rw [eC.apply_symm_apply]; exact hC.symm)
  let f₀ : (Fin 2 → ℤ) ≃ᵃ[ℤ] (Fin 2 → ℤ) :=
    (AffineEquiv.vaddConst ℤ (-p)).trans eC.symm.toAffineEquiv
  have hf₀p : f₀ p = ![0, 0] := by
    rw [AffineEquiv.trans_apply, AffineEquiv.vaddConst_apply, vadd_eq_add, add_neg_cancel,
      LinearEquiv.coe_toAffineEquiv, map_zero]
    ext i; fin_cases i <;> rfl
  have hf₀q : f₀ q = ![b, 0] := by
    rw [AffineEquiv.trans_apply, AffineEquiv.vaddConst_apply, vadd_eq_add, ← sub_eq_add_neg,
      LinearEquiv.coe_toAffineEquiv]
    change eC.symm u = ![b, 0]
    rw [← hw_mul, map_smul, heC_inv]
    ext i; fin_cases i <;> simp
  let a₁ : ℤ := f₀ r 0
  let a₂ : ℤ := f₀ r 1
  have hf₀r : f₀ r = ![a₁, a₂] := by ext i; fin_cases i <;> rfl
  have hdet_f₀ : intDet2 (f₀ q - f₀ p) (f₀ r - f₀ p) = b * a₂ := by
    rw [hf₀p, hf₀q, hf₀r, intDet2_def]
    simp
  have hnat_a₂ : (intDet2 (q - p) (r - p)).natAbs = (b * a₂).natAbs := by
    rw [← natAbs_intDet2_affineEquiv f₀ p q r, hdet_f₀]
  have ha₂_ne : a₂ ≠ 0 := by
    intro ha₂0
    rw [ha₂0, mul_zero, Int.natAbs_zero, Int.natAbs_eq_zero] at hnat_a₂
    exact hdet_pqr hnat_a₂
  have hex_f₁ : ∃ (f₁ : (Fin 2 → ℤ) ≃ᵃ[ℤ] (Fin 2 → ℤ)) (h : ℤ),
      0 < h ∧ f₁ p = ![0, 0] ∧ f₁ q = ![b, 0] ∧ f₁ r = ![a₁, h] := by
    rcases lt_or_gt_of_ne ha₂_ne with ha₂_neg | ha₂_pos
    · refine ⟨f₀.trans reflectYIntEquiv.toAffineEquiv, -a₂, by omega, ?_, ?_, ?_⟩
      · simp [hf₀p, reflectYIntEquiv]
      · simp [hf₀q, reflectYIntEquiv]
      · simp [hf₀r, reflectYIntEquiv]
    · exact ⟨f₀, a₂, ha₂_pos, hf₀p, hf₀q, hf₀r⟩
  obtain ⟨f₁, h, hh_pos, hf₁p, hf₁q, hf₁r⟩ := hex_f₁
  let qd : ℤ := a₁ / h
  let m : ℤ := a₁ % h
  have hm_nonneg : 0 ≤ m := Int.emod_nonneg a₁ hh_pos.ne'
  have hm_lt : m < h := Int.emod_lt_of_pos a₁ hh_pos
  have hm_eq : a₁ - qd * h = m := by
    have hdiv := Int.ediv_mul_add_emod a₁ h
    change qd * h + m = a₁ at hdiv
    linarith
  let f : (Fin 2 → ℤ) ≃ᵃ[ℤ] (Fin 2 → ℤ) := f₁.trans (shearXIntEquiv qd).toAffineEquiv
  have hfp : f p = ![0, 0] := by
    simp [f, hf₁p, shearXIntEquiv]
  have hfq : f q = ![b, 0] := by
    simp [f, hf₁q, shearXIntEquiv]
  have hfr : f r = ![m, h] := by
    simp [f, hf₁r, shearXIntEquiv, hm_eq]
  have hgcd_mh : (Int.gcd m h : ℤ) ≤ b := by
    have hlen : ZLattice.intLength (f p) (f r) = ZLattice.intLength p r :=
      ZLattice.intLength_affineEquiv f p r
    rw [hfp, hfr, intLength_pair_eq_gcd, intLength_pair_eq_gcd] at hlen
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] at hlen
    have hcomm : Int.gcd (r 0 - p 0) (r 1 - p 1) = Int.gcd (p 0 - r 0) (p 1 - r 1) := by
      rw [show r 0 - p 0 = -(p 0 - r 0) by ring, show r 1 - p 1 = -(p 1 - r 1) by ring,
        Int.gcd_neg, Int.gcd_comm, Int.gcd_neg, Int.gcd_comm]
    have hle' : Int.gcd m h ≤ bNat := by
      rw [hlen, hcomm]
      exact hle₂
    dsimp only [b]
    exact_mod_cast hle'
  have hgcd_mbh : (Int.gcd (m - b) h : ℤ) ≤ b := by
    have hlen : ZLattice.intLength (f q) (f r) = ZLattice.intLength q r :=
      ZLattice.intLength_affineEquiv f q r
    rw [hfq, hfr, intLength_pair_eq_gcd, intLength_pair_eq_gcd] at hlen
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] at hlen
    have hle' : Int.gcd (m - b) h ≤ bNat := by
      rw [hlen]
      exact hle₁
    dsimp only [b]
    exact_mod_cast hle'
  have hdet : intDet2 (![b, 0] - ![0, 0]) (![m, h] - ![0, 0]) ≠ 0 := by
    rw [intDet2_def]
    simp only [Pi.sub_apply, sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul]
    nlinarith
  refine ⟨b, m, h, hdet, hb_pos, hh_pos, hm_nonneg, hm_lt, hgcd_mh, hgcd_mbh, ?_⟩
  rw [unimodularEquivTriangle_iff_exists_intAffineEquiv]
  refine ⟨mkLatticeTriangle_isLatticePolygon v₀ v₁ v₂ hdet₀,
    mkLatticeTriangle_isLatticePolygon ![0, 0] ![b, 0] ![m, h] hdet, f, ?_⟩
  rw [mkLatticeTriangle_closedInterior, mkLatticeTriangle_closedInterior, ← htri,
    image_latticeTriangle_intAffineEquivToEuclidean, hfp, hfq, hfr]

private def fig1LinearEquiv : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) where
  toFun z := ![-3 * z 0 + 2 * z 1, -z 0 + z 1]
  invFun z := ![-z 0 + 2 * z 1, -z 0 + 3 * z 1]
  left_inv z := by
    ext i
    fin_cases i <;> simp <;> ring
  right_inv z := by
    ext i
    fin_cases i <;> simp <;> ring
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp <;> ring

/-- Nondegeneracy determinant for the left-hand triangle `(0, 0), (-3, -3), (2, 4)` in Scott's
normal-form example (`main.tex:136`). -/
theorem intDet2_fig1_lhs :
    intDet2 ((![-3, -3] : Fin 2 → ℤ) - ![0, 0]) (![2, 4] - ![0, 0]) ≠ 0 := by
  rw [intDet2_def]
  decide

/-- Nondegeneracy determinant for the right-hand triangle `(0, 0), (3, 0), (2, 2)` in Scott's
normal-form example (`main.tex:136`). -/
theorem intDet2_fig1_rhs :
    intDet2 ((![3, 0] : Fin 2 → ℤ) - ![0, 0]) (![2, 2] - ![0, 0]) ≠ 0 := by
  rw [intDet2_def]
  decide

/-- Explicit example illustrating `unimod_map` (`main.tex:136`, ):
the triangle with vertices `(0, 0)`, `(-3, -3)`, `(2, 4)` is unimodularly equivalent to the
triangle with vertices `(0, 0)`, `(3, 0)`, `(2, 2)`. -/
theorem fig1_example :
    UnimodularEquivTriangle
      (Polygon.mkLatticeTriangle ![0, 0] ![-3, -3] ![2, 4] intDet2_fig1_lhs)
      (Polygon.mkLatticeTriangle ![0, 0] ![3, 0] ![2, 2] intDet2_fig1_rhs) := by
  rw [unimodularEquivTriangle_iff_exists_intAffineEquiv]
  refine ⟨mkLatticeTriangle_isLatticePolygon _ _ _ _,
    mkLatticeTriangle_isLatticePolygon _ _ _ _, fig1LinearEquiv.toAffineEquiv, ?_⟩
  rw [mkLatticeTriangle_closedInterior, mkLatticeTriangle_closedInterior,
    image_latticeTriangle_intAffineEquivToEuclidean]
  have h0 : fig1LinearEquiv.toAffineEquiv ![0, 0] = ![0, 0] := by
    ext i; fin_cases i <;> simp [fig1LinearEquiv]
  have h1 : fig1LinearEquiv.toAffineEquiv ![-3, -3] = ![3, 0] := by
    ext i; fin_cases i <;> simp [fig1LinearEquiv]
  have h2 : fig1LinearEquiv.toAffineEquiv ![2, 4] = ![2, 2] := by
    ext i; fin_cases i <;> simp [fig1LinearEquiv]
  rw [h0, h1, h2]

end UnimodularNormalForm

/-! ### Scott's Inequality and the Extreme Equality Witness (`main.tex:173-240`) -/

section ScottInequality

private lemma intDet2_reduced_triangle (b m h : ℤ) :
    intDet2 (![b, 0] - ![0, 0]) (![m, h] - ![0, 0]) = b * h := by
  rw [intDet2_def]
  simp

/-- If the reduced lattice triangle `(0, 0), (b, 0), (m, h)` with `0 < h` contains at least one
interior lattice point, then `2 ≤ h` (`main.tex:213`). -/
theorem two_le_height_of_interior_nonempty {b m h : ℤ} (hh : 0 < h)
    (hdet : intDet2 (![b, 0] - ![0, 0]) (![m, h] - ![0, 0]) ≠ 0)
    (hI : 1 ≤
      (Polygon.latticePoints (interior (latticeTriangle ![0, 0] ![b, 0] ![m, h]))).ncard) :
    2 ≤ h := by
  have hne : (latticePoints (interior (latticeTriangle ![0, 0] ![b, 0] ![m, h]))).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨z, hz⟩ := hne
  rw [mem_latticePoints, mem_interior_latticeTriangle_iff hdet] at hz
  obtain ⟨α, β, hα, hβ, hαβ, hz_eq⟩ := hz
  have hz1 : (z 1 : ℝ) = β * (h : ℝ) := by
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hz_eq
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      intToEuclidean_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero] at h1
    linarith
  have hh_real : (0 : ℝ) < (h : ℝ) := Int.cast_pos.mpr hh
  have hz1_pos : (0 : ℝ) < (z 1 : ℝ) := by
    rw [hz1]
    exact mul_pos hβ hh_real
  have hz1_lt : (z 1 : ℝ) < (h : ℝ) := by
    rw [hz1]
    nlinarith
  have hz1_int_pos : 0 < z 1 := by exact_mod_cast hz1_pos
  have hz1_int_lt : z 1 < h := by exact_mod_cast hz1_lt
  omega

/-- Boundary lattice-point formula for the reduced lattice triangle `(0, 0), (b, 0), (m, h)`
when `0 < b` (`main.tex:219-223`). -/
theorem reduced_triangle_frontier_eq_gcd {b m h : ℤ} (hb : 0 < b)
    (hdet : intDet2 (![b, 0] - ![0, 0]) (![m, h] - ![0, 0]) ≠ 0) :
    ((Polygon.latticePoints (frontier (latticeTriangle ![0, 0] ![b, 0] ![m, h]))).ncard : ℤ) =
      b + (Int.gcd m h : ℤ) + (Int.gcd (m - b) h : ℤ) := by
  rw [ncard_latticePoints_frontier_latticeTriangle_eq_gcd hdet]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, zero_sub, Int.gcd_zero_right]
  have hgn : Int.gcd (-m) (-h) = Int.gcd m h := by
    rw [Int.gcd_neg, Int.gcd_comm, Int.gcd_neg, Int.gcd_comm]
  have hbn : (b.natAbs : ℤ) = b := Int.natAbs_of_nonneg hb.le
  simp only [Nat.cast_add, hgn, hbn]
  ring

/-- The quadratic lower bound `(b - 3) * (h - 3) - 7 ≤ 2 * I - B` for a reduced lattice
triangle `(0, 0), (b, 0), (m, h)` satisfying `0 < b`, `0 < h`, and `gcd(m, h) ≤ b`
(`main.tex:224-230`). -/
theorem scott_inequality_lower_bound {b m h : ℤ} (hb : 0 < b) (hh : 0 < h)
    (hg1 : (Int.gcd m h : ℤ) ≤ b)
    (hdet : intDet2 (![b, 0] - ![0, 0]) (![m, h] - ![0, 0]) ≠ 0) :
    (b - 3) * (h - 3) - 7 ≤
      2 * ((Polygon.latticePoints
          (interior (latticeTriangle ![0, 0] ![b, 0] ![m, h]))).ncard : ℤ) -
        ((Polygon.latticePoints
          (frontier (latticeTriangle ![0, 0] ![b, 0] ![m, h]))).ncard : ℤ) := by
  have hpick := pick_latticeTriangle_interior_nat ![0, 0] ![b, 0] ![m, h] hdet
  have hpick_int := congrArg (Nat.cast (R := ℤ)) hpick
  push_cast at hpick_int
  rw [intDet2_reduced_triangle, abs_of_nonneg (mul_nonneg hb.le hh.le)] at hpick_int
  have hB : ((latticePoints (frontier (latticeTriangle ![0, 0] ![b, 0] ![m, h]))).ncard : ℤ) =
      b + (Int.gcd m h : ℤ) + (Int.gcd (m - b) h : ℤ) :=
    reduced_triangle_frontier_eq_gcd hb hdet
  have hh_mh : (Int.gcd m h : ℤ) ≤ h := Int.le_of_dvd hh (Int.gcd_dvd_right m h)
  have hh_mbh : (Int.gcd (m - b) h : ℤ) ≤ h := Int.le_of_dvd hh (Int.gcd_dvd_right (m - b) h)
  have h2B : 2 * ((latticePoints (frontier
      (latticeTriangle ![0, 0] ![b, 0] ![m, h]))).ncard : ℤ) ≤ 3 * (b + h) := by
    linarith
  nlinarith

/-- Scott's inequality for a reduced lattice triangle `(0, 0), (b, 0), (m, h)` satisfying the
conclusions of `unimod_map` and having at least one interior lattice point
(`main.tex:208-240`). -/
theorem scott_inequality_reduced {b m h : ℤ} (hb : 0 < b) (hh : 0 < h)
    (hg1 : (Int.gcd m h : ℤ) ≤ b) (hg2 : (Int.gcd (m - b) h : ℤ) ≤ b)
    (hdet : intDet2 (![b, 0] - ![0, 0]) (![m, h] - ![0, 0]) ≠ 0)
    (hI : 1 ≤
      (Polygon.latticePoints (interior (latticeTriangle ![0, 0] ![b, 0] ![m, h]))).ncard) :
    (Polygon.latticePoints (frontier (latticeTriangle ![0, 0] ![b, 0] ![m, h]))).ncard ≤
      2 * (Polygon.latticePoints
        (interior (latticeTriangle ![0, 0] ![b, 0] ![m, h]))).ncard + 7 := by
  have hh2 : 2 ≤ h := two_le_height_of_interior_nonempty hh hdet hI
  let I : ℤ :=
    ((latticePoints (interior (latticeTriangle ![0, 0] ![b, 0] ![m, h]))).ncard : ℤ)
  let B : ℤ :=
    ((latticePoints (frontier (latticeTriangle ![0, 0] ![b, 0] ![m, h]))).ncard : ℤ)
  have hI1 : 1 ≤ I := by
    dsimp only [I]
    exact_mod_cast hI
  have hpick := pick_latticeTriangle_interior_nat ![0, 0] ![b, 0] ![m, h] hdet
  have hpick_int := congrArg (Nat.cast (R := ℤ)) hpick
  push_cast at hpick_int
  rw [intDet2_reduced_triangle, abs_of_nonneg (mul_nonneg hb.le hh.le)] at hpick_int
  have hB : B = b + (Int.gcd m h : ℤ) + (Int.gcd (m - b) h : ℤ) :=
    reduced_triangle_frontier_eq_gcd hb hdet
  have hquad : (b - 3) * (h - 3) - 7 ≤ 2 * I - B :=
    scott_inequality_lower_bound hb hh hg1 hdet
  have hineq : B ≤ 2 * I + 7 := by
    by_cases hnonneg : (b ≥ 3 ∧ h ≥ 3) ∨ (b ≤ 2 ∧ h ≤ 2) ∨ b = 3 ∨ h = 3
    · have hprod : 0 ≤ (b - 3) * (h - 3) := by
        rcases hnonneg with ⟨hb3, hh3⟩ | ⟨hb2, hh2'⟩ | rfl | rfl
        · exact mul_nonneg (by omega) (by omega)
        · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
        · simp
        · simp
      linarith
    · have hsplit : (b ≤ 2 ∧ 4 ≤ h) ∨ (4 ≤ b ∧ h = 2) := by omega
      rcases hsplit with ⟨hb2, hh4⟩ | ⟨hb4, hh2_eq⟩
      · have hB6 : B ≤ 6 := by linarith
        linarith
      · have hh_mh : (Int.gcd m h : ℤ) ≤ 2 := by
          have := Int.le_of_dvd hh (Int.gcd_dvd_right m h)
          omega
        have hh_mbh : (Int.gcd (m - b) h : ℤ) ≤ 2 := by
          have := Int.le_of_dvd hh (Int.gcd_dvd_right (m - b) h)
          omega
        have hBb4 : B ≤ b + 4 := by linarith
        have h2IB : 2 * I - B = 2 * b - 2 * B + 2 := by
          have hbh : b * h = 2 * b := by rw [hh2_eq]; ring
          linarith
        linarith
  dsimp only [I, B] at hineq
  exact_mod_cast hineq

/-- **Scott's inequality for lattice triangles** (, `main.tex:199-206`):
if a lattice triangle `T` in `ℝ²` has at least one interior lattice point (`I ≥ 1`), then its
boundary lattice-point count `B` satisfies `B ≤ 2 * I + 7`. -/
theorem scott_inequality (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hT : T.toPolygon.IsLatticePolygon)
    (hI : 1 ≤ (Polygon.latticePoints (interior T.closedInterior)).ncard) :
    (Polygon.latticePoints (frontier T.closedInterior)).ncard ≤
      2 * (Polygon.latticePoints (interior T.closedInterior)).ncard + 7 := by
  obtain ⟨b, m, h, hdet, hb, hh, _, _, hg1, hg2, hequiv⟩ := unimod_map T hT
  have hI_eq := hequiv.ncard_latticePoints_interior_eq
  have hB_eq := hequiv.ncard_latticePoints_frontier_eq
  rw [mkLatticeTriangle_closedInterior] at hI_eq hB_eq
  rw [hI_eq, hB_eq]
  exact scott_inequality_reduced hb hh hg1 hg2 hdet (hI_eq ▸ hI)

/-- Nondegeneracy determinant for Scott's extreme-case right triangle `(1, 1), (1, 4), (4, 1)`
(`main.tex:173-197`). -/
theorem intDet2_fig2 :
    intDet2 ((![1, 4] : Fin 2 → ℤ) - ![1, 1]) (![4, 1] - ![1, 1]) ≠ 0 := by
  rw [intDet2_def]
  decide

/-- Extreme equality witness (`main.tex:173-197`, ): the right triangle
with vertices `(1, 1)`, `(1, 4)`, `(4, 1)` contains `I = 1` interior lattice point and `B = 9`
boundary lattice points. -/
theorem fig2_extreme_case :
    let T := Polygon.mkLatticeTriangle ![1, 1] ![1, 4] ![4, 1] intDet2_fig2
    (Polygon.latticePoints (interior T.closedInterior)).ncard = 1 ∧
      (Polygon.latticePoints (frontier T.closedInterior)).ncard = 9 := by
  intro T
  have hB : (latticePoints (frontier T.closedInterior)).ncard = 9 := by
    dsimp only [T]
    rw [mkLatticeTriangle_closedInterior,
      ncard_latticePoints_frontier_latticeTriangle_eq_gcd intDet2_fig2]
    decide
  have hI : (latticePoints (interior T.closedInterior)).ncard = 1 := by
    have hpick := pick_latticeTriangle_interior_nat ![1, 1] ![1, 4] ![4, 1] intDet2_fig2
    have hdet : (intDet2 ((![1, 4] : Fin 2 → ℤ) - ![1, 1]) (![4, 1] - ![1, 1])).natAbs = 9 := by
      rw [intDet2_def]
      decide
    dsimp only [T] at hB ⊢
    rw [mkLatticeTriangle_closedInterior] at hB ⊢
    rw [hB, hdet] at hpick
    omega
  exact ⟨hI, hB⟩

/-- The extreme-case triangle `(1, 1), (1, 4), (4, 1)` attains equality `B = 2 * I + 7` in
`scott_inequality` (`main.tex:174-176, 195`). -/
theorem fig2_extreme_case_equality :
    let T := Polygon.mkLatticeTriangle ![1, 1] ![1, 4] ![4, 1] intDet2_fig2
    (Polygon.latticePoints (frontier T.closedInterior)).ncard =
      2 * (Polygon.latticePoints (interior T.closedInterior)).ncard + 7 := by
  intro T
  have ⟨hI, hB⟩ := fig2_extreme_case
  dsimp only [T]
  rw [hI, hB]

end ScottInequality

end Papers.arxiv_2012_11081
