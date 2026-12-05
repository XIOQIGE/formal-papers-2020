module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murad Alim, "Difference equation for the
   Gromov-Witten potential of the resolved conifold", arXiv:2011.12759,
   https://arxiv.org/abs/2011.12759, DOI: https://doi.org/10.1016/j.geomphys.2022.104688.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2011_12759.Potential

/-!
# Difference Equation for Gopakumar-Vafa Resummation

Formalization of Section 4 (and the multivariate constant/non-constant split of Section 2) of
Murad Alim, *Difference equation for the Gromov-Witten potential of the resolved conifold*
(`arXiv:2011.12759`, DOI `10.1016/j.geomphys.2022.104688`), verified under standard Lean axioms:

1. Multivariate constant/non-constant decomposition on `LaurentSeries (MvPowerSeries σ A)`.
2. Multivariate polylogarithms `singleVarPolylog` and `mvPolylogSum` over arbitrary `σ`.
3. Genus-zero GV potential `gvGenusZeroPotential`, direct trigonometric resummation
   `gvGenusZeroResummed`, transpose bridge `laurentMvPowerTranspose_gvGenusZeroPotential`, and full
   all-genus GV resummation `gvResummed` specializing to genus zero when `n h = 0` (`h ≥ 1`).
4. **Corollary 3**: splitting `F_{GV₀} = F_{β ≠ α} + F_{β = α}`, annihilation of the
   `t^α`-independent part, and the multivariate difference equation stated both directly on the
   defining trigonometric resummations `gvGenusZeroResummed` / `gvResummed`
   (`gvGenusZeroResummed_difference_equation`, `gvGenusZeroResummed_difference_equation_pos_cone`,
   `gvResummed_difference_equation_of_higher_genus_zero`) and on the genus-expanded potential
   `gvGenusZeroPotential`, together with the recursive PDE and multi-class non-vacuity witness.
5. Additive-cone obstruction (`[λ^2 q^2]` obstruction `= n^0_2`), instantiated on the quintic
   threefold (`n^0_2 = 609250`).

## Main declarations

* `Papers.arxiv_2011_12759.mvConstMapPart`, `Papers.arxiv_2011_12759.mvNonConstMapPart`:
  multivariate constant/non-constant map decomposition.
* `Papers.arxiv_2011_12759.singleVarPolylog`, `Papers.arxiv_2011_12759.mvPolylogSum`:
  multivariate formal polylogarithms.
* `Papers.arxiv_2011_12759.gvGenusZeroPrepotential`,
  `Papers.arxiv_2011_12759.gvGenusZeroPotential`,
  `Papers.arxiv_2011_12759.gvGenusZeroResummed`,
  `Papers.arxiv_2011_12759.gvResummed`,
  `Papers.arxiv_2011_12759.laurentMvPowerTranspose_gvGenusZeroPotential`:
  all-genus and genus-zero Gopakumar-Vafa resummations and transpose equivalence.
* `Papers.arxiv_2011_12759.mvResummedSymmSecondDiff`,
  `Papers.arxiv_2011_12759.gvGenusZeroResummed_difference_equation`,
  `Papers.arxiv_2011_12759.gvGenusZeroResummed_difference_equation_int_complex`,
  `Papers.arxiv_2011_12759.gvGenusZeroResummed_difference_equation_pos_cone`,
  `Papers.arxiv_2011_12759.gvResummed_difference_equation_of_higher_genus_zero`,
  `Papers.arxiv_2011_12759.gv_genus_zero_difference_equation`,
  `Papers.arxiv_2011_12759.gv_genus_zero_difference_equation_pos_cone`,
  `Papers.arxiv_2011_12759.gv_genus_zero_recursive_pde`:
  Corollary 3 on both the trigonometric GV resummation and the genus-expanded potential.
* `Papers.arxiv_2011_12759.additiveConeGVGenusZero`,
  `Papers.arxiv_2011_12759.additiveConeGVGenusZero_symmSecondDiff_ne_rhs_of_ne_zero`,
  `Papers.arxiv_2011_12759.quintic_additiveConeGVGenusZero_symmSecondDiff_ne_rhs`:
  rank-1 additive-cone sharpness obstruction and quintic instantiation.

## Source correspondence

Source file: `main.tex` (`arXiv:2011.12759`):

* Section 2, eq. (2.2) (lines 149-151): `mvConstMapPart`, `mvNonConstMapPart`,
  `mvConstMapPart_add_mvNonConstMapPart`.
* Section 4, eq. (4.1) (lines 228-230): `gvResummed`, `gvResummed_of_higher_genus_zero`.
* Section 4, display (line 232): `gvGenusZeroResummed`,
  `laurentMvPowerTranspose_gvGenusZeroPotential`.
* Section 4, Corollary 3, eq. (4.2) (lines 234-241):
  `gvGenusZeroResummed_difference_equation`,
  `gvGenusZeroResummed_difference_equation_int_complex`,
  `gvGenusZeroResummed_difference_equation_pos_cone`,
  `gvResummed_difference_equation_of_higher_genus_zero`,
  `gv_genus_zero_difference_equation`,
  `gv_genus_zero_difference_equation_int_complex`,
  `gv_genus_zero_difference_equation_pos_cone`, `gv_genus_zero_recursive_pde`.
* Section 4, eq. (4.4) & proof (lines 249-254): `gvGenusZeroPotential_split`,
  `mvSymmSecondDiff_gvGenusZeroPotentialWithout_eq_zero`,
  `mvSymmSecondDiff_gvSingleClassPotential`.

## Formalization Notes

Equation (4.3) (`main.tex:246`) in the proof of Corollary 3 prints the constant term of the
Laurent expansion of `(2 sin(s / 2))^{-2}` as `-1 / 12` rather than `+1 / 12`; the proof here uses
the repaired `+1 / 12` constant term from `LaurentSeries.sinSqInvLaurent` (matching the `g = 1`
coefficient `+1 / 12` used in Equation (4.4), `main.tex:250-251`). See
`README.md#formalization-notes` and `Papers/arxiv_2011_12759/Errata.lean`.
-/

public section

open scoped Nat PowerSeries

namespace Papers.arxiv_2011_12759

section MvConstantMapSplit

variable {σ A : Type*} [CommRing A]

/-- Constant-map part `F_{β = 0}` of `F ∈ (MvPowerSeries σ A)⸨λ⸩`. -/
noncomputable def mvConstMapPart (F : LaurentSeries (MvPowerSeries σ A)) :
    LaurentSeries (MvPowerSeries σ A) :=
  HahnSeries.ofSuppBddBelow
    (fun r : ℤ ↦ MvPowerSeries.C (MvPowerSeries.constantCoeff (F.coeff r)))
    ⟨F.order, fun r hr ↦ by
      by_contra hlt
      exact hr (by simp [HahnSeries.coeff_eq_zero_of_lt_order (not_le.mp hlt)])⟩

/-- Non-constant-map part `\tilde{F} = F - F_{β = 0}` of `F ∈ (MvPowerSeries σ A)⸨λ⸩`. -/
noncomputable def mvNonConstMapPart (F : LaurentSeries (MvPowerSeries σ A)) :
    LaurentSeries (MvPowerSeries σ A) :=
  F - mvConstMapPart F

/-- Definitional expansion of `mvNonConstMapPart`. -/
theorem mvNonConstMapPart_def (F : LaurentSeries (MvPowerSeries σ A)) :
    mvNonConstMapPart F = F - mvConstMapPart F := by rfl

/-- Coefficient formula for `mvConstMapPart`. -/
@[simp, grind =]
theorem coeff_mvConstMapPart (F : LaurentSeries (MvPowerSeries σ A)) (r : ℤ) :
    (mvConstMapPart F).coeff r = MvPowerSeries.C (MvPowerSeries.constantCoeff (F.coeff r)) := by
  rfl

/-- Coefficient formula for `mvNonConstMapPart`. -/
@[simp, grind =]
theorem coeff_mvNonConstMapPart (F : LaurentSeries (MvPowerSeries σ A)) (r : ℤ) :
    (mvNonConstMapPart F).coeff r =
      F.coeff r - MvPowerSeries.C (MvPowerSeries.constantCoeff (F.coeff r)) := by rfl

/-- Decomposition `F = F_{β = 0} + \tilde{F}` for any multivariate GW potential `F`. -/
theorem mvConstMapPart_add_mvNonConstMapPart (F : LaurentSeries (MvPowerSeries σ A)) :
    mvConstMapPart F + mvNonConstMapPart F = F := by
  rw [mvNonConstMapPart_def, add_sub_cancel]

/-- Every `λ`-coefficient of `mvNonConstMapPart F` has zero constant term. -/
@[grind =]
theorem constantCoeff_coeff_mvNonConstMapPart (F : LaurentSeries (MvPowerSeries σ A)) (r : ℤ) :
    MvPowerSeries.constantCoeff ((mvNonConstMapPart F).coeff r) = 0 := by simp

end MvConstantMapSplit

section MvPolylog

private lemma eq_of_eq_single_ne_zero {σ : Type*} {d : σ →₀ ℕ} {β₁ β₂ : σ}
    (hne₁ : d β₁ ≠ 0) (h₂ : d = Finsupp.single β₂ (d β₂)) : β₁ = β₂ := by
  by_contra hne
  exact hne₁ (by rw [h₂, Finsupp.single_eq_of_ne hne])

private lemma exists_single_of_ne_zero {σ : Type*} (β : σ) {k : ℕ} (hk : k ≠ 0) :
    ∃ γ : σ, Finsupp.single β k = Finsupp.single γ ((Finsupp.single β k) γ) ∧
      (Finsupp.single β k) γ ≠ 0 :=
  ⟨β, by simp, by simpa using hk⟩

/-- Formal polylogarithm `Li_s(q^α) = ∑_{k ≥ 1} k^{-s} q^{k α}` in coordinate `α : σ`. -/
noncomputable def singleVarPolylog {σ : Type*} (A : Type*) [CommRing A] [Algebra ℚ A]
    (α : σ) (s : ℤ) : MvPowerSeries σ A :=
  fun (d : σ →₀ ℕ) ↦ by
    classical
    exact if d = Finsupp.single α (d α) ∧ d α ≠ 0 then algebraMap ℚ A ((d α : ℚ) ^ (-s)) else 0

/-- Formal multivariate polylogarithm sum `∑_{β : σ} c β · Li_s(q^β)` over arbitrary `σ`. -/
noncomputable def mvPolylogSum {σ A : Type*} [CommRing A] [Algebra ℚ A]
    (c : σ → A) (s : ℤ) : MvPowerSeries σ A :=
  fun (d : σ →₀ ℕ) ↦ by
    classical
    exact if h : ∃ β : σ, d = Finsupp.single β (d β) ∧ d β ≠ 0 then
      c h.choose * algebraMap ℚ A ((d h.choose : ℚ) ^ (-s))
    else 0

variable {σ A : Type*} [CommRing A] [Algebra ℚ A]

/-- General coefficient formula for `singleVarPolylog`. -/
@[simp, grind =]
theorem coeff_singleVarPolylog (α : σ) (s : ℤ) (d : σ →₀ ℕ) :
    MvPowerSeries.coeff d (singleVarPolylog A α s) =
      by classical exact
        if d = Finsupp.single α (d α) ∧ d α ≠ 0 then algebraMap ℚ A ((d α : ℚ) ^ (-s))
        else 0 := by rfl

/-- Single-coordinate coefficient formula for `singleVarPolylog`. -/
@[grind =]
theorem coeff_single_singleVarPolylog (α : σ) (s : ℤ) (k : ℕ) :
    MvPowerSeries.coeff (Finsupp.single α k) (singleVarPolylog A α s) =
      if k = 0 then 0 else algebraMap ℚ A ((k : ℚ) ^ (-s)) := by
  classical
  rw [coeff_singleVarPolylog, Finsupp.single_eq_same]
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · simp [hk]

/-- Partial Euler derivation on `singleVarPolylog`: `θ_α Li_s(q^α) = Li_{s - 1}(q^α)`. -/
theorem mvEulerTheta_singleVarPolylog (α : σ) (s : ℤ) :
    MvPowerSeries.mvEulerTheta A α (singleVarPolylog A α s) = singleVarPolylog A α (s - 1) := by
  classical
  refine MvPowerSeries.ext fun d ↦ ?_
  rw [MvPowerSeries.coeff_mvEulerTheta, coeff_singleVarPolylog, coeff_singleVarPolylog]
  split_ifs with h
  · rw [nsmul_eq_mul, show (d α : A) = algebraMap ℚ A (d α : ℚ) by simp, ← map_mul]
    congr 1
    rw [show -(s - 1) = 1 + (-s) by ring, zpow_add₀ (Nat.cast_ne_zero.mpr h.2), zpow_one]
  · rw [smul_zero]

/-- Single-coordinate coefficient formula for `mvPolylogSum`. -/
@[simp, grind =]
theorem coeff_single_mvPolylogSum (c : σ → A) (s : ℤ) (β : σ) (k : ℕ) :
    MvPowerSeries.coeff (Finsupp.single β k) (mvPolylogSum c s) =
      if k = 0 then 0 else c β * algebraMap ℚ A ((k : ℚ) ^ (-s)) := by
  classical
  change (if h : ∃ γ : σ, Finsupp.single β k = Finsupp.single γ ((Finsupp.single β k) γ) ∧
      (Finsupp.single β k) γ ≠ 0 then
    c h.choose * algebraMap ℚ A (((Finsupp.single β k) h.choose : ℚ) ^ (-s)) else 0) = _
  rcases eq_or_ne k 0 with rfl | hk
  · rw [ite_eq_left rfl, dite_eq_right]; rintro ⟨_, _, hne⟩; exact hne (by simp)
  · have hex := exists_single_of_ne_zero β hk
    have hβ : hex.choose = β :=
      eq_of_eq_single_ne_zero hex.choose_spec.2 (by simp)
    rw [ite_eq_right hk, dite_eq_left hex, hβ, Finsupp.single_eq_same]

/-- Every non-single-axis multi-index coefficient of `mvPolylogSum` vanishes. -/
theorem coeff_mvPolylogSum_eq_zero_of_not_single (c : σ → A) (s : ℤ) {d : σ →₀ ℕ}
    (hd : ¬ ∃ β : σ, d = Finsupp.single β (d β) ∧ d β ≠ 0) :
    MvPowerSeries.coeff d (mvPolylogSum c s) = 0 := by
  classical
  change (if h : ∃ β : σ, d = Finsupp.single β (d β) ∧ d β ≠ 0 then _ else 0) = 0
  rw [dite_eq_right hd]

/-- The constant term of `mvPolylogSum c s` vanishes. -/
@[simp, grind =]
theorem constantCoeff_mvPolylogSum (c : σ → A) (s : ℤ) :
    MvPowerSeries.constantCoeff (mvPolylogSum c s) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact coeff_mvPolylogSum_eq_zero_of_not_single c s (fun ⟨_, _, hne⟩ ↦ hne rfl)

/-- Additivity of `mvPolylogSum` in its weight function. -/
theorem mvPolylogSum_add (c₁ c₂ : σ → A) (s : ℤ) :
    mvPolylogSum (c₁ + c₂) s = mvPolylogSum c₁ s + mvPolylogSum c₂ s := by
  refine MvPowerSeries.ext fun d ↦ ?_
  by_cases h : ∃ β : σ, d = Finsupp.single β (d β) ∧ d β ≠ 0
  · obtain ⟨β, hd, hne⟩ := h
    rw [hd, map_add, coeff_single_mvPolylogSum, coeff_single_mvPolylogSum,
      coeff_single_mvPolylogSum]
    simp [hne, add_mul]
  · rw [map_add, coeff_mvPolylogSum_eq_zero_of_not_single _ _ h,
      coeff_mvPolylogSum_eq_zero_of_not_single _ _ h,
      coeff_mvPolylogSum_eq_zero_of_not_single _ _ h, add_zero]

/-- Partial Euler derivation on `mvPolylogSum`: `θ_α (∑_β c β Li_s(q^β)) = c α • Li_{s-1}(q^α)`. -/
theorem mvEulerTheta_mvPolylogSum (α : σ) (c : σ → A) (s : ℤ) :
    MvPowerSeries.mvEulerTheta A α (mvPolylogSum c s) = c α • singleVarPolylog A α (s - 1) := by
  classical
  refine MvPowerSeries.ext fun d ↦ ?_
  rw [MvPowerSeries.coeff_mvEulerTheta, map_smul, coeff_singleVarPolylog, smul_eq_mul]
  by_cases h : ∃ β : σ, d = Finsupp.single β (d β) ∧ d β ≠ 0
  · obtain ⟨β, hd, hne⟩ := h
    by_cases hβα : β = α
    · subst hβα
      rw [hd, Finsupp.single_eq_same, coeff_single_mvPolylogSum, ite_eq_right hne,
        ite_eq_left ⟨rfl, hne⟩, nsmul_eq_mul, show (d β : A) = algebraMap ℚ A (d β : ℚ) by simp,
        mul_left_comm (algebraMap ℚ A (d β : ℚ)), ← map_mul]
      congr 2
      rw [show -(s - 1) = 1 + (-s) by ring, zpow_add₀ (Nat.cast_ne_zero.mpr hne), zpow_one]
    · simp [show d α = 0 by rw [hd, Finsupp.single_eq_of_ne (Ne.symm hβα)]]
  · rw [coeff_mvPolylogSum_eq_zero_of_not_single _ _ h, smul_zero,
      ite_eq_right (fun ha ↦ h ⟨α, ha⟩), mul_zero]

end MvPolylog

section GopakumarVafaResummation

variable {σ A : Type*} [CommRing A] [Algebra ℚ A]

/-- Genus-zero prepotential `\tilde{F}^0(t) = ∑_β n_β^0 Li_3(q^β)`. -/
noncomputable def gvGenusZeroPrepotential (n₀ : σ → A) : MvPowerSeries σ A :=
  mvPolylogSum n₀ 3

/-- Genus-`g` contribution of genus-zero GV invariants: `c_g ∑_β n_β^0 Li_{3 - 2g}(q^β)`. -/
noncomputable def gvGenusPotential (n₀ : σ → A) (g : ℕ) : MvPowerSeries σ A :=
  conifoldGenusCoeff A g • mvPolylogSum n₀ (3 - 2 * (g : ℤ))

/-- Genus-zero GV contribution `\tilde{F}_{GV₀}(λ, t) = ∑_{g ≥ 0} λ^{2g - 2} F^g_{GV₀}`. -/
noncomputable def gvGenusZeroPotential (n₀ : σ → A) : LaurentSeries (MvPowerSeries σ A) :=
  evenGenusLaurent (gvGenusPotential n₀)

/-- Direct trigonometric GV resummation `∑_β n_β^0 ∑_{k ≥ 1} (1 / k) (2 sin(k λ / 2))^{-2} q^{k β}`
in `MvPowerSeries σ (LaurentSeries A)`. -/
noncomputable def gvGenusZeroResummed (n₀ : σ → A) : MvPowerSeries σ (LaurentSeries A) :=
  fun (d : σ →₀ ℕ) ↦ by
    classical
    exact if h : ∃ β : σ, d = Finsupp.single β (d β) ∧ d β ≠ 0 then
      HahnSeries.C (n₀ h.choose * algebraMap ℚ A (1 / (d h.choose : ℚ))) *
        LaurentSeries.rescaleUnit (LaurentSeries.natUnit A (Nat.pos_of_ne_zero h.choose_spec.2))
          (LaurentSeries.sinSqInvLaurent A)
    else 0

/-- Definitional expansion of `gvGenusZeroPrepotential`. -/
theorem gvGenusZeroPrepotential_def (n₀ : σ → A) :
    gvGenusZeroPrepotential n₀ = mvPolylogSum n₀ 3 := by rfl

/-- Definitional expansion of `gvGenusPotential`. -/
theorem gvGenusPotential_def (n₀ : σ → A) (g : ℕ) :
    gvGenusPotential n₀ g = conifoldGenusCoeff A g • mvPolylogSum n₀ (3 - 2 * (g : ℤ)) := by rfl

/-- At genus `0`, `gvGenusPotential n₀ 0 = gvGenusZeroPrepotential n₀`. -/
@[simp, grind =]
theorem gvGenusPotential_zero (n₀ : σ → A) :
    gvGenusPotential n₀ 0 = gvGenusZeroPrepotential n₀ := by
  simp [gvGenusPotential_def, gvGenusZeroPrepotential_def]

/-- Definitional expansion of `gvGenusZeroPotential`. -/
theorem gvGenusZeroPotential_def (n₀ : σ → A) :
    gvGenusZeroPotential n₀ = evenGenusLaurent (gvGenusPotential n₀) := by rfl

/-- General Laurent coefficient formula for `gvGenusZeroPotential`. -/
@[simp, grind =]
theorem coeff_gvGenusZeroPotential (n₀ : σ → A) (r : ℤ) :
    (gvGenusZeroPotential n₀).coeff r =
      if (-2 : ℤ) ≤ r ∧ Even (r + 2).toNat then gvGenusPotential n₀ ((r + 2).toNat / 2) else 0 :=
  coeff_evenGenusLaurent (gvGenusPotential n₀) r

/-- Genus-`g` coefficient `[λ^{2g - 2}]` of `gvGenusZeroPotential n₀`. -/
@[grind =]
theorem coeff_two_mul_sub_two_gvGenusZeroPotential (n₀ : σ → A) (g : ℕ) :
    (gvGenusZeroPotential n₀).coeff (2 * (g : ℤ) - 2) = gvGenusPotential n₀ g :=
  coeff_two_mul_sub_two_evenGenusLaurent (gvGenusPotential n₀) g

/-- Single-coordinate mode formula for `gvGenusZeroResummed`. -/
theorem coeff_single_gvGenusZeroResummed (n₀ : σ → A) (β : σ) {k : ℕ} (hk : 0 < k) :
    MvPowerSeries.coeff (Finsupp.single β k) (gvGenusZeroResummed n₀) =
      HahnSeries.C (n₀ β * algebraMap ℚ A (1 / (k : ℚ))) *
        LaurentSeries.rescaleUnit (LaurentSeries.natUnit A hk)
          (LaurentSeries.sinSqInvLaurent A) := by
  classical
  have hex := exists_single_of_ne_zero β hk.ne'
  change (if h : ∃ γ : σ, Finsupp.single β k = Finsupp.single γ ((Finsupp.single β k) γ) ∧
      (Finsupp.single β k) γ ≠ 0 then _ else 0) = _
  rw [dite_eq_left hex]
  have hβ : hex.choose = β :=
    eq_of_eq_single_ne_zero hex.choose_spec.2 (by simp)
  have hk_eq : (Finsupp.single β k) hex.choose = k := by rw [hβ, Finsupp.single_eq_same]
  rw [show LaurentSeries.natUnit A (Nat.pos_of_ne_zero hex.choose_spec.2) =
      LaurentSeries.natUnit A hk by ext; simp [LaurentSeries.coe_natUnit, hk_eq], hk_eq, hβ]

/-- Any non-single-axis multi-index coefficient of `gvGenusZeroResummed` vanishes. -/
theorem coeff_gvGenusZeroResummed_eq_zero_of_not_single (n₀ : σ → A) {d : σ →₀ ℕ}
    (hd : ¬ ∃ β : σ, d = Finsupp.single β (d β) ∧ d β ≠ 0) :
    MvPowerSeries.coeff d (gvGenusZeroResummed n₀) = 0 := by
  classical
  change (if h : ∃ β : σ, d = Finsupp.single β (d β) ∧ d β ≠ 0 then _ else 0) = 0
  rw [dite_eq_right hd]

/-- Transpose bridge theorem: the Laurent-expanded genus-zero GV potential equals the direct
trigonometric resummation `gvGenusZeroResummed n₀`. -/
theorem laurentMvPowerTranspose_gvGenusZeroPotential (n₀ : σ → A) :
    LaurentSeries.laurentMvPowerTranspose σ A (gvGenusZeroPotential n₀) =
      gvGenusZeroResummed n₀ := by
  refine MvPowerSeries.ext fun d ↦ ?_
  by_cases h : ∃ β : σ, d = Finsupp.single β (d β) ∧ d β ≠ 0
  · obtain ⟨β, hd, hne⟩ := h
    have hk : 0 < d β := Nat.pos_of_ne_zero hne
    rw [hd, coeff_single_gvGenusZeroResummed n₀ β hk]
    have hmode : MvPowerSeries.coeff (Finsupp.single β (d β))
        (LaurentSeries.laurentMvPowerTranspose σ A (gvGenusZeroPotential n₀)) =
        HahnSeries.C (n₀ β) * PowerSeries.coeff (d β)
          (LaurentSeries.laurentPowerTranspose A (conifoldPotential A)) := by
      ext r
      rw [LaurentSeries.coeff_coeff_laurentMvPowerTranspose, HahnSeries.C_apply,
        HahnSeries.coeff_single_mul, sub_zero, LaurentSeries.coeff_coeff_laurentPowerTranspose,
        coeff_gvGenusZeroPotential, coeff_conifoldPotential]
      split_ifs
      · rw [gvGenusPotential_def, map_smul, coeff_single_mvPolylogSum,
          coeff_conifoldGenusPotential, ite_eq_right hne, ite_eq_right hne, smul_eq_mul,
          show -(3 - 2 * (((r + 2).toNat / 2 : ℕ) : ℤ)) =
            2 * (((r + 2).toNat / 2 : ℕ) : ℤ) - 3 by ring]
        ring
      · simp
    rw [hmode, coeff_transpose_conifoldPotential hk, ← mul_assoc, ← map_mul]
  · rw [coeff_gvGenusZeroResummed_eq_zero_of_not_single n₀ h]
    ext r
    rw [LaurentSeries.coeff_coeff_laurentMvPowerTranspose, coeff_gvGenusZeroPotential,
      HahnSeries.coeff_zero]
    split_ifs
    · rw [gvGenusPotential_def, map_smul, coeff_mvPolylogSum_eq_zero_of_not_single _ _ h, smul_zero]
    · simp

/-- Single-mode Laurent series for the all-genus GV resummation at multiplicity `k > 0`. -/
noncomputable def gvResummedMode (c : ℕ → A) {k : ℕ} (hk : 0 < k) : LaurentSeries A :=
  HahnSeries.ofSuppBddBelow
    (fun r : ℤ ↦
      ∑ h ∈ Finset.range ((r + 2).toNat / 2 + 1),
        c h * algebraMap ℚ A (1 / (k : ℚ)) *
          (LaurentSeries.rescaleUnit (LaurentSeries.natUnit A hk)
            (match h with
              | 0 => LaurentSeries.sinSqInvLaurent A
              | h' + 1 =>
                HahnSeries.ofPowerSeries ℤ A (PowerSeries.sinSqSeries A) ^ h')).coeff r)
    ⟨-2, fun r hr ↦ by
      by_contra hlt
      have hrlt : r < -2 := not_le.mp hlt
      apply hr; dsimp only
      rw [show (r + 2).toNat = 0 by omega, Nat.zero_div, zero_add, Finset.sum_range_one,
        LaurentSeries.coeff_rescaleUnit, LaurentSeries.coeff_sinSqInvLaurent]
      simp [show r ≠ -2 by omega, show ¬ (0 : ℤ) ≤ r by omega]⟩

/-- Coefficient formula for `gvResummedMode`. -/
@[simp, grind =]
theorem coeff_gvResummedMode (c : ℕ → A) {k : ℕ} (hk : 0 < k) (r : ℤ) :
    (gvResummedMode c hk).coeff r =
      ∑ h ∈ Finset.range ((r + 2).toNat / 2 + 1),
        c h * algebraMap ℚ A (1 / (k : ℚ)) *
          (LaurentSeries.rescaleUnit (LaurentSeries.natUnit A hk)
            (match h with
              | 0 => LaurentSeries.sinSqInvLaurent A
              | h' + 1 =>
                HahnSeries.ofPowerSeries ℤ A (PowerSeries.sinSqSeries A) ^ h')).coeff r := by rfl

/-- Full all-genus Gopakumar-Vafa resummation
`∑_β ∑_{h ≥ 0} n^h_β ∑_{k ≥ 1} (1 / k) (2 sin(k λ / 2))^{2h - 2} q^{k β}`. -/
noncomputable def gvResummed (n : ℕ → σ → A) : MvPowerSeries σ (LaurentSeries A) :=
  fun (d : σ →₀ ℕ) ↦ by
    classical
    exact if h : ∃ β : σ, d = Finsupp.single β (d β) ∧ d β ≠ 0 then
      gvResummedMode (fun g ↦ n g h.choose) (Nat.pos_of_ne_zero h.choose_spec.2)
    else 0

/-- Single-coordinate mode formula for `gvResummed`. -/
theorem coeff_single_gvResummed (n : ℕ → σ → A) (β : σ) {k : ℕ} (hk : 0 < k) :
    MvPowerSeries.coeff (Finsupp.single β k) (gvResummed n) =
      gvResummedMode (fun g ↦ n g β) hk := by
  classical
  have hex := exists_single_of_ne_zero β hk.ne'
  change (if h : ∃ γ : σ, Finsupp.single β k = Finsupp.single γ ((Finsupp.single β k) γ) ∧
      (Finsupp.single β k) γ ≠ 0 then _ else 0) = _
  rw [dite_eq_left hex]
  have hβ : hex.choose = β :=
    eq_of_eq_single_ne_zero hex.choose_spec.2 (by simp)
  have hk_eq : (Finsupp.single β k) hex.choose = k := by rw [hβ, Finsupp.single_eq_same]
  have hu : LaurentSeries.natUnit A (Nat.pos_of_ne_zero hex.choose_spec.2) =
      LaurentSeries.natUnit A hk := by ext; simp [LaurentSeries.coe_natUnit, hk_eq]
  ext r; simp only [coeff_gvResummedMode]
  exact Finset.sum_congr rfl fun g _ ↦ by rw [hu, hk_eq, hβ]

/-- When all higher-genus GV invariants vanish (`n h = 0` for `h ≥ 1`), `gvResummed n` reduces to
`gvGenusZeroResummed (n 0)`. -/
theorem gvResummed_of_higher_genus_zero (n : ℕ → σ → A) (hn : ∀ h : ℕ, 1 ≤ h → n h = 0) :
    gvResummed n = gvGenusZeroResummed (n 0) := by
  classical
  refine MvPowerSeries.ext fun d ↦ ?_
  by_cases h : ∃ β : σ, d = Finsupp.single β (d β) ∧ d β ≠ 0
  · obtain ⟨β, hd, hne⟩ := h
    have hk : 0 < d β := Nat.pos_of_ne_zero hne
    rw [hd, coeff_single_gvResummed n β hk, coeff_single_gvGenusZeroResummed (n 0) β hk]
    ext r
    rw [coeff_gvResummedMode, HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero,
      Finset.sum_eq_single 0]
    · intro g _ hg0; simp [hn g (Nat.pos_of_ne_zero hg0)]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) hnot
  · change (if h' : ∃ β : σ, d = Finsupp.single β (d β) ∧ d β ≠ 0 then _ else 0) = _
    rw [dite_eq_right h, coeff_gvGenusZeroResummed_eq_zero_of_not_single (n 0) h]

end GopakumarVafaResummation

section SplittingAndCorollary

variable {σ A : Type*} [CommRing A]

/-- Scaled multivariate formal derivation `(1 / 2π) ∂_{t^α} = i · θ_α` on `MvPowerSeries σ A`. -/
noncomputable def mvScaledDerivT (α : σ) (i : A) :
    MvPowerSeries σ A →ₗ[A] MvPowerSeries σ A :=
  i • MvPowerSeries.mvEulerTheta A α

/-- Definitional expansion of `mvScaledDerivT`. -/
theorem mvScaledDerivT_def (α : σ) (i : A) :
    mvScaledDerivT α i = i • MvPowerSeries.mvEulerTheta A α := by rfl

/-- Pointwise evaluation of `mvScaledDerivT`. -/
@[simp, grind =]
theorem mvScaledDerivT_apply (α : σ) (i : A) (f : MvPowerSeries σ A) :
    mvScaledDerivT α i f = i • MvPowerSeries.mvEulerTheta A α f := by rfl

/-- Iterating `mvScaledDerivT α i` `k` times multiplies `θ_α^k` by `i^k`. -/
theorem pow_mvScaledDerivT (α : σ) (i : A) (k : ℕ) (f : MvPowerSeries σ A) :
    (mvScaledDerivT α i ^ k) f = i ^ k • (MvPowerSeries.mvEulerTheta A α ^ k) f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, mvScaledDerivT_apply, map_smul, pow_succ', smul_smul,
      pow_succ', mul_apply_eq_comp]

/-- Coefficient formula for `(mvScaledDerivT α i ^ k) f`. -/
@[simp, grind =]
theorem coeff_pow_mvScaledDerivT (α : σ) (i : A) (k : ℕ) (d : σ →₀ ℕ) (f : MvPowerSeries σ A) :
    MvPowerSeries.coeff d ((mvScaledDerivT α i ^ k) f) =
      i ^ k * (d α : A) ^ k * MvPowerSeries.coeff d f := by
  rw [pow_mvScaledDerivT, map_smul, MvPowerSeries.coeff_pow_mvEulerTheta, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_pow, mul_assoc]

variable [Algebra ℚ A]

/-- Multivariate symmetric second-difference operator in coordinate `t^α`. -/
noncomputable def mvSymmSecondDiff (α : σ) (i : A) (F : LaurentSeries (MvPowerSeries σ A)) :
    MvPowerSeries σ (LaurentSeries A) :=
  LaurentSeries.laurentMvPowerShift A α i F - 2 * LaurentSeries.laurentMvPowerShift A α 0 F +
    LaurentSeries.laurentMvPowerShift A α (-i) F

/-- Definitional expansion of `mvSymmSecondDiff`. -/
theorem mvSymmSecondDiff_def (α : σ) (i : A) (F : LaurentSeries (MvPowerSeries σ A)) :
    mvSymmSecondDiff α i F =
      LaurentSeries.laurentMvPowerShift A α i F - 2 * LaurentSeries.laurentMvPowerShift A α 0 F +
        LaurentSeries.laurentMvPowerShift A α (-i) F := by rfl

/-- Mode-by-mode formula for `mvSymmSecondDiff α i F` at `[q^d]`. -/
@[simp, grind =]
theorem coeff_mvSymmSecondDiff (α : σ) (i : A) (F : LaurentSeries (MvPowerSeries σ A))
    (d : σ →₀ ℕ) :
    MvPowerSeries.coeff d (mvSymmSecondDiff α i F) =
      (LaurentSeries.expLaurent A (d α • i) - 2 + LaurentSeries.expLaurent A (d α • (-i))) *
        MvPowerSeries.coeff d (LaurentSeries.laurentMvPowerTranspose σ A F) := by
  rw [mvSymmSecondDiff_def, map_add, map_sub,
    show (2 : MvPowerSeries σ (LaurentSeries A)) * LaurentSeries.laurentMvPowerShift A α 0 F =
      MvPowerSeries.C (2 : LaurentSeries A) * LaurentSeries.laurentMvPowerShift A α 0 F from rfl,
    MvPowerSeries.coeff_C_mul, LaurentSeries.coeff_laurentMvPowerShift,
    LaurentSeries.coeff_laurentMvPowerShift, LaurentSeries.coeff_laurentMvPowerShift,
    nsmul_zero, LaurentSeries.expLaurent_zero, one_mul]
  ring

/-- `mvSymmSecondDiff α i` is additive. -/
theorem mvSymmSecondDiff_add (α : σ) (i : A) (F G : LaurentSeries (MvPowerSeries σ A)) :
    mvSymmSecondDiff α i (F + G) = mvSymmSecondDiff α i F + mvSymmSecondDiff α i G := by
  simp only [mvSymmSecondDiff_def, map_add]; ring

/-- The `β ≠ α` part of `gvGenusZeroPotential n₀` (setting the invariant at `α` to `0`). -/
noncomputable def gvGenusZeroPotentialWithout (n₀ : σ → A) (α : σ) :
    LaurentSeries (MvPowerSeries σ A) := by
  classical exact gvGenusZeroPotential (fun β ↦ if β = α then 0 else n₀ β)

/-- The single-class `β = α` part of `gvGenusZeroPotential n₀`. -/
noncomputable def gvSingleClassPotential (n₀ : σ → A) (α : σ) :
    LaurentSeries (MvPowerSeries σ A) := by
  classical exact gvGenusZeroPotential (fun β ↦ if β = α then n₀ α else 0)

/-- Definitional expansion of `gvGenusZeroPotentialWithout`. -/
theorem gvGenusZeroPotentialWithout_def (n₀ : σ → A) (α : σ) :
    gvGenusZeroPotentialWithout n₀ α =
      by classical exact gvGenusZeroPotential (fun β ↦ if β = α then 0 else n₀ β) := by rfl

/-- Definitional expansion of `gvSingleClassPotential`. -/
theorem gvSingleClassPotential_def (n₀ : σ → A) (α : σ) :
    gvSingleClassPotential n₀ α =
      by classical exact gvGenusZeroPotential (fun β ↦ if β = α then n₀ α else 0) := by rfl

/-- Decomposition of `gvGenusZeroPotential n₀` into its `β ≠ α` and `β = α` parts. -/
theorem gvGenusZeroPotential_split (n₀ : σ → A) (α : σ) :
    gvGenusZeroPotential n₀ =
      gvGenusZeroPotentialWithout n₀ α + gvSingleClassPotential n₀ α := by
  classical
  rw [gvGenusZeroPotentialWithout_def, gvSingleClassPotential_def, gvGenusZeroPotential_def,
    gvGenusZeroPotential_def, gvGenusZeroPotential_def, ← evenGenusLaurent_add]
  congr 1; funext g
  rw [Pi.add_apply, gvGenusPotential_def, gvGenusPotential_def, gvGenusPotential_def, ← smul_add,
    ← mvPolylogSum_add]
  congr 2; funext β; by_cases h : β = α <;> simp [h]

/-- The `t^α`-independent part `gvGenusZeroPotentialWithout n₀ α` is annihilated by
`mvSymmSecondDiff α i`. -/
theorem mvSymmSecondDiff_gvGenusZeroPotentialWithout_eq_zero (i : A) (n₀ : σ → A) (α : σ) :
    mvSymmSecondDiff α i (gvGenusZeroPotentialWithout n₀ α) = 0 := by
  classical
  have hzero : ∀ (r : ℤ) (d : σ →₀ ℕ), d α ≠ 0 →
      MvPowerSeries.coeff d ((gvGenusZeroPotentialWithout n₀ α).coeff r) = 0 := by
    intro r d hdα
    rw [gvGenusZeroPotentialWithout_def, coeff_gvGenusZeroPotential]
    split_ifs
    · rw [gvGenusPotential_def, map_smul]
      by_cases h : ∃ β : σ, d = Finsupp.single β (d β) ∧ d β ≠ 0
      · obtain ⟨β, hd, hne⟩ := h
        have hβα : β = α := by
          by_contra hne'; exact hdα (by rw [hd, Finsupp.single_eq_of_ne (Ne.symm hne')])
        subst hβα; rw [hd, coeff_single_mvPolylogSum]; simp [hne]
      · rw [coeff_mvPolylogSum_eq_zero_of_not_single _ _ h, smul_zero]
    · simp
  rw [mvSymmSecondDiff_def,
    LaurentSeries.laurentMvPowerShift_eq_transpose_of_coeff_eq_zero α i hzero,
    LaurentSeries.laurentMvPowerShift_eq_transpose_of_coeff_eq_zero α 0 hzero,
    LaurentSeries.laurentMvPowerShift_eq_transpose_of_coeff_eq_zero α (-i) hzero]
  ring

/-- Difference equation for the single-class `β = α` part `gvSingleClassPotential n₀ α`. -/
theorem mvSymmSecondDiff_gvSingleClassPotential {i : A} (hi : i ^ 2 = -1) (n₀ : σ → A) (α : σ) :
    mvSymmSecondDiff α i (gvSingleClassPotential n₀ α) =
      LaurentSeries.laurentMvPowerTranspose σ A
        (HahnSeries.C ((mvScaledDerivT α i ^ 2) (n₀ α • singleVarPolylog A α 3))) := by
  classical
  refine MvPowerSeries.ext fun d ↦ ?_
  rw [coeff_mvSymmSecondDiff, gvSingleClassPotential_def,
    laurentMvPowerTranspose_gvGenusZeroPotential, LaurentSeries.laurentMvPowerTranspose_C,
    MvPowerSeries.coeff_map, coeff_pow_mvScaledDerivT, map_smul, coeff_singleVarPolylog,
    smul_eq_mul]
  by_cases hd : d = Finsupp.single α (d α) ∧ d α ≠ 0
  · have hk : 0 < d α := Nat.pos_of_ne_zero hd.2
    have hcoeff : MvPowerSeries.coeff d
        (gvGenusZeroResummed (fun β ↦ if β = α then n₀ α else 0)) =
        HahnSeries.C (n₀ α * algebraMap ℚ A (1 / (d α : ℚ))) *
          LaurentSeries.rescaleUnit (LaurentSeries.natUnit A hk)
            (LaurentSeries.sinSqInvLaurent A) := by
      conv_lhs => rw [hd.1]
      simpa using coeff_single_gvGenusZeroResummed (fun β ↦ if β = α then n₀ α else 0) α hk
    rw [hcoeff, LaurentSeries.expLaurent_nsmul_add_neg_sub_two hi hk, neg_mul,
      mul_left_comm (LaurentSeries.rescaleUnit _ (HahnSeries.ofPowerSeries ℤ A _)),
      LaurentSeries.rescaleUnit_sinSqSeries_mul_sinSqInvLaurent hk, mul_one, ← map_neg,
      ite_eq_left hd, hi, neg_one_mul, neg_mul]
    congr 2
    rw [show (d α : A) ^ 2 = algebraMap ℚ A ((d α : ℚ) ^ 2) by simp,
      mul_left_comm (algebraMap ℚ A ((d α : ℚ) ^ 2)), ← map_mul]
    congr 2
    rw [one_div, ← zpow_neg_one, ← zpow_natCast (d α : ℚ) 2,
      ← zpow_add₀ (Nat.cast_ne_zero.mpr hd.2)]
    norm_num
  · rw [ite_eq_right hd, mul_zero, mul_zero, map_zero]
    have hzero : MvPowerSeries.coeff d
        (gvGenusZeroResummed (fun β ↦ if β = α then n₀ α else 0)) = 0 := by
      by_cases h : ∃ β : σ, d = Finsupp.single β (d β) ∧ d β ≠ 0
      · obtain ⟨β, hdb, hne⟩ := h
        have hβα : β ≠ α := fun hEq ↦ hd (hEq ▸ ⟨hdb, hne⟩)
        rw [hdb, coeff_single_gvGenusZeroResummed _ β (Nat.pos_of_ne_zero hne)]; simp [hβα]
      · exact coeff_gvGenusZeroResummed_eq_zero_of_not_single _ h
    rw [hzero, mul_zero]

/-- Symmetric second-difference operator in coordinate `t^α` acting directly on resummed series
`G ∈ MvPowerSeries σ (LaurentSeries A)` via `q^α ↦ q^α e^{± i λ}`. -/
noncomputable def mvResummedSymmSecondDiff (α : σ) (i : A)
    (G : MvPowerSeries σ (LaurentSeries A)) : MvPowerSeries σ (LaurentSeries A) :=
  MvPowerSeries.mvRescaleCoord α (LaurentSeries.expLaurent A i) G - 2 * G +
    MvPowerSeries.mvRescaleCoord α (LaurentSeries.expLaurent A (-i)) G

/-- Definitional expansion of `mvResummedSymmSecondDiff`. -/
theorem mvResummedSymmSecondDiff_def (α : σ) (i : A)
    (G : MvPowerSeries σ (LaurentSeries A)) :
    mvResummedSymmSecondDiff α i G =
      MvPowerSeries.mvRescaleCoord α (LaurentSeries.expLaurent A i) G - 2 * G +
        MvPowerSeries.mvRescaleCoord α (LaurentSeries.expLaurent A (-i)) G := by rfl

/-- Mode-by-mode formula for `mvResummedSymmSecondDiff α i G` at `[q^d]`. -/
@[simp, grind =]
theorem coeff_mvResummedSymmSecondDiff (α : σ) (i : A)
    (G : MvPowerSeries σ (LaurentSeries A)) (d : σ →₀ ℕ) :
    MvPowerSeries.coeff d (mvResummedSymmSecondDiff α i G) =
      (LaurentSeries.expLaurent A (d α • i) - 2 + LaurentSeries.expLaurent A (d α • (-i))) *
        MvPowerSeries.coeff d G := by
  rw [mvResummedSymmSecondDiff_def, map_add, map_sub,
    show (2 : MvPowerSeries σ (LaurentSeries A)) * G =
      MvPowerSeries.C (2 : LaurentSeries A) * G from rfl,
    MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_mvRescaleCoord,
    MvPowerSeries.coeff_mvRescaleCoord, ← LaurentSeries.expLaurent_nsmul,
    ← LaurentSeries.expLaurent_nsmul]
  ring

/-- Compatibility of `mvSymmSecondDiff` and `mvResummedSymmSecondDiff` across
`LaurentSeries.laurentMvPowerTranspose`. -/
theorem mvSymmSecondDiff_eq_mvResummedSymmSecondDiff_transpose (α : σ) (i : A)
    (F : LaurentSeries (MvPowerSeries σ A)) :
    mvSymmSecondDiff α i F =
      mvResummedSymmSecondDiff α i (LaurentSeries.laurentMvPowerTranspose σ A F) := by
  refine MvPowerSeries.ext fun d ↦ ?_
  rw [coeff_mvSymmSecondDiff, coeff_mvResummedSymmSecondDiff]

/-- Difference equation for the genus-expanded genus-zero GV potential `gvGenusZeroPotential`. -/
theorem gv_genus_zero_difference_equation {i : A} (hi : i ^ 2 = -1) (n₀ : σ → A) (α : σ) :
    mvSymmSecondDiff α i (gvGenusZeroPotential n₀) =
      LaurentSeries.laurentMvPowerTranspose σ A
        (HahnSeries.C ((mvScaledDerivT α i ^ 2) (gvGenusZeroPrepotential n₀))) := by
  rw [gvGenusZeroPotential_split n₀ α, mvSymmSecondDiff_add,
    mvSymmSecondDiff_gvGenusZeroPotentialWithout_eq_zero, zero_add,
    mvSymmSecondDiff_gvSingleClassPotential hi]
  congr 2
  have h1 : MvPowerSeries.mvEulerTheta A α (n₀ α • singleVarPolylog A α 3) =
      MvPowerSeries.mvEulerTheta A α (gvGenusZeroPrepotential n₀) := by
    rw [map_smul, mvEulerTheta_singleVarPolylog, gvGenusZeroPrepotential_def,
      mvEulerTheta_mvPolylogSum]
  rw [pow_mvScaledDerivT, pow_mvScaledDerivT,
    show (MvPowerSeries.mvEulerTheta A α ^ 2) =
      MvPowerSeries.mvEulerTheta A α * MvPowerSeries.mvEulerTheta A α from pow_two _,
    mul_apply_eq_comp, mul_apply_eq_comp, h1]

/-- Difference equation stated directly on the defining trigonometric Gopakumar-Vafa resummation
`gvGenusZeroResummed n₀`, proved via the Laurent expansion bridge
`laurentMvPowerTranspose_gvGenusZeroPotential`. -/
theorem gvGenusZeroResummed_difference_equation {i : A} (hi : i ^ 2 = -1) (n₀ : σ → A) (α : σ) :
    mvResummedSymmSecondDiff α i (gvGenusZeroResummed n₀) =
      MvPowerSeries.map HahnSeries.C
        ((mvScaledDerivT α i ^ 2) (gvGenusZeroPrepotential n₀)) := by
  rw [← laurentMvPowerTranspose_gvGenusZeroPotential,
    ← mvSymmSecondDiff_eq_mvResummedSymmSecondDiff_transpose,
    gv_genus_zero_difference_equation hi, LaurentSeries.laurentMvPowerTranspose_C]

/-- Difference equation for the full all-genus Gopakumar-Vafa resummation `gvResummed n` whenever
all higher-genus GV invariants vanish (`n h = 0` for `h ≥ 1`). -/
theorem gvResummed_difference_equation_of_higher_genus_zero {i : A} (hi : i ^ 2 = -1)
    (n : ℕ → σ → A) (hn : ∀ h : ℕ, 1 ≤ h → n h = 0) (α : σ) :
    mvResummedSymmSecondDiff α i (gvResummed n) =
      MvPowerSeries.map HahnSeries.C
        ((mvScaledDerivT α i ^ 2) (gvGenusZeroPrepotential (n 0))) := by
  rw [gvResummed_of_higher_genus_zero n hn]
  exact gvGenusZeroResummed_difference_equation hi (n 0) α

/-- Specialization of `gvGenusZeroResummed_difference_equation` to integer GV invariants over
`ℂ`. -/
theorem gvGenusZeroResummed_difference_equation_int_complex (n₀ : σ → ℤ) (α : σ) :
    mvResummedSymmSecondDiff α Complex.I (gvGenusZeroResummed (fun β ↦ (n₀ β : ℂ))) =
      MvPowerSeries.map HahnSeries.C
        ((mvScaledDerivT α Complex.I ^ 2)
          (gvGenusZeroPrepotential (fun β ↦ (n₀ β : ℂ)))) :=
  gvGenusZeroResummed_difference_equation Complex.I_sq (fun β ↦ (n₀ β : ℂ)) α

/-- Specialization of `gvGenusZeroResummed_difference_equation` to an ordered abelian group `H`
(such as `H_2(X, ℤ)`) and a positive curve class `α ∈ H` (`0 < α`), indexing formal variables
`t^β` by the positive cone `{β : H // 0 < β}`. -/
theorem gvGenusZeroResummed_difference_equation_pos_cone {H : Type*} [AddCommGroup H]
    [PartialOrder H] (n₀ : H → ℤ) {α : H} (hα : 0 < α) :
    mvResummedSymmSecondDiff ⟨α, hα⟩ Complex.I
      (gvGenusZeroResummed (fun β : {β : H // 0 < β} ↦ (n₀ β.1 : ℂ))) =
      MvPowerSeries.map HahnSeries.C
        ((mvScaledDerivT ⟨α, hα⟩ Complex.I ^ 2)
          (gvGenusZeroPrepotential (fun β : {β : H // 0 < β} ↦ (n₀ β.1 : ℂ)))) :=
  gvGenusZeroResummed_difference_equation_int_complex (fun β : {β : H // 0 < β} ↦ n₀ β.1) ⟨α, hα⟩

/-- Specialization of the genus-zero GV difference equation to integer GV invariants over `ℂ`. -/
theorem gv_genus_zero_difference_equation_int_complex (n₀ : σ → ℤ) (α : σ) :
    mvSymmSecondDiff α Complex.I (gvGenusZeroPotential (fun β ↦ (n₀ β : ℂ))) =
      LaurentSeries.laurentMvPowerTranspose σ ℂ
        (HahnSeries.C ((mvScaledDerivT α Complex.I ^ 2)
          (gvGenusZeroPrepotential (fun β ↦ (n₀ β : ℂ))))) :=
  gv_genus_zero_difference_equation Complex.I_sq (fun β ↦ (n₀ β : ℂ)) α

/-- Specialization of the genus-zero GV difference equation to an ordered abelian group `H`
(such as `H_2(X, ℤ)`) and a positive curve class `α ∈ H` (`0 < α`), indexing the formal variables
`t^β` by the positive cone `{β : H // 0 < β}`. -/
theorem gv_genus_zero_difference_equation_pos_cone {H : Type*} [AddCommGroup H]
    [PartialOrder H] (n₀ : H → ℤ) {α : H} (hα : 0 < α) :
    mvSymmSecondDiff ⟨α, hα⟩ Complex.I
      (gvGenusZeroPotential (fun β : {β : H // 0 < β} ↦ (n₀ β.1 : ℂ))) =
      LaurentSeries.laurentMvPowerTranspose {β : H // 0 < β} ℂ
        (HahnSeries.C ((mvScaledDerivT ⟨α, hα⟩ Complex.I ^ 2)
          (gvGenusZeroPrepotential (fun β : {β : H // 0 < β} ↦ (n₀ β.1 : ℂ))))) :=
  gv_genus_zero_difference_equation_int_complex (fun β : {β : H // 0 < β} ↦ n₀ β.1) ⟨α, hα⟩

/-- Genus-by-genus recursive PDE for `gvGenusPotential n₀` (`g ≥ 1`). -/
theorem gv_genus_zero_recursive_pde {i : A} (hi : i ^ 2 = -1) (n₀ : σ → A) (α : σ) {g : ℕ}
    (hg : 1 ≤ g) :
    ∑ k ∈ Finset.range (g + 1),
      algebraMap ℚ A (((2 * g - 2 * k + 2)! : ℚ)⁻¹) •
        (mvScaledDerivT α i ^ (2 * g - 2 * k + 2)) (gvGenusPotential n₀ k) = 0 := by
  refine MvPowerSeries.ext fun d ↦ ?_
  have hdiff := congrArg (fun G : MvPowerSeries σ (LaurentSeries A) ↦
    (MvPowerSeries.coeff d G).coeff (2 * (g : ℤ))) (gv_genus_zero_difference_equation hi n₀ α)
  rw [LaurentSeries.coeff_coeff_laurentMvPowerTranspose, HahnSeries.C_apply,
    HahnSeries.coeff_single_of_ne (by omega), map_zero, mvSymmSecondDiff_def,
    LaurentSeries.coeff_symmSecondDiff_laurentMvPowerShift α i (gvGenusZeroPotential n₀)
      (-2) (2 * (g : ℤ)) (fun k hk ↦ coeff_evenGenusLaurent_of_lt_neg_two _ hk) d,
    show (2 * (g : ℤ) - (-2 : ℤ)).toNat / 2 = g + 1 by omega] at hdiff
  have hmul := congrArg (algebraMap ℚ A (2 : ℚ)⁻¹ * ·) hdiff
  rw [mul_zero, ← mul_assoc, (map_ofNat (algebraMap ℚ A) 2).symm, ← map_mul,
    show (2 : ℚ)⁻¹ * 2 = 1 by norm_num, map_one, one_mul] at hmul
  rw [map_zero, map_sum, ← hmul]
  refine Finset.sum_bij (fun k _ ↦ g + 1 - k)
    (fun k hk ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hk; omega))
    (fun k₁ hk₁ k₂ hk₂ heq ↦ by rw [Finset.mem_range] at hk₁ hk₂; omega)
    (fun m hm ↦ ⟨g + 1 - m, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hm; omega),
      by rw [Finset.mem_Icc] at hm; omega⟩)
    (fun k hk ↦ ?_)
  rw [Finset.mem_range] at hk
  rw [show 2 * (g + 1 - k) = 2 * g - 2 * k + 2 by omega,
    show 2 * (g : ℤ) - 2 * ((g + 1 - k : ℕ) : ℤ) = 2 * (k : ℤ) - 2 by omega,
    coeff_two_mul_sub_two_gvGenusZeroPotential, map_smul, pow_mvScaledDerivT, map_smul,
    smul_eq_mul, smul_eq_mul, mul_assoc]

/-- Multi-class non-vacuity witness (`σ = Fin 2`, `n₀ = ![2, 5]`, `α = 0` over `ℂ`). -/
theorem gv_genus_zero_multi_class_witness :
    let n₀ : Fin 2 → ℂ := ![2, 5]
    gvGenusZeroPotentialWithout n₀ 0 ≠ 0 ∧
      MvPowerSeries.map (HahnSeries.C : ℂ →+* LaurentSeries ℂ)
        ((mvScaledDerivT (0 : Fin 2) Complex.I ^ 2)
          (gvGenusZeroPrepotential n₀)) ≠ 0 ∧
      mvResummedSymmSecondDiff (0 : Fin 2) Complex.I (gvGenusZeroResummed n₀) =
        MvPowerSeries.map HahnSeries.C
          ((mvScaledDerivT (0 : Fin 2) Complex.I ^ 2)
            (gvGenusZeroPrepotential n₀)) := by
  dsimp only
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, gvGenusZeroResummed_difference_equation Complex.I_sq ![2, 5] 0⟩
  · have hc := congrArg (fun F : LaurentSeries (MvPowerSeries (Fin 2) ℂ) ↦
      MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 1) (F.coeff (-2))) h
    rw [HahnSeries.coeff_zero, map_zero, gvGenusZeroPotentialWithout_def,
      show (-2 : ℤ) = 2 * ((0 : ℕ) : ℤ) - 2 by norm_num,
      coeff_two_mul_sub_two_gvGenusZeroPotential, gvGenusPotential_zero,
      gvGenusZeroPrepotential_def, coeff_single_mvPolylogSum] at hc
    norm_num at hc
  · have hc := congrArg (fun G : MvPowerSeries (Fin 2) (LaurentSeries ℂ) ↦
      (MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 1) G).coeff 0) h
    rw [map_zero, HahnSeries.coeff_zero, MvPowerSeries.coeff_map,
      HahnSeries.C_apply, HahnSeries.coeff_single_same, coeff_pow_mvScaledDerivT,
      Finsupp.single_eq_same, gvGenusZeroPrepotential_def, coeff_single_mvPolylogSum] at hc
    norm_num [Complex.I_sq] at hc

end SplittingAndCorollary

section AdditiveConeObstruction

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- Univariate genus-zero GV potential on the rank-1 additive cone `ℕ_{>0}` (`q^{d} = q^d`),
whose genus-`g` coefficient at `[q^m]` is `∑ d ∣ m, n₀ d · [q^{m / d}] \tilde{F}^g_{con}`. -/
noncomputable def additiveConeGVGenusZero (n₀ : ℕ → A) : LaurentSeries (A⟦X⟧) :=
  evenGenusLaurent fun g ↦ PowerSeries.mk fun m ↦
    ∑ d ∈ m.divisors, n₀ d * PowerSeries.coeff (m / d) (conifoldGenusPotential A g)

/-- Definitional expansion of `additiveConeGVGenusZero`. -/
theorem additiveConeGVGenusZero_def (n₀ : ℕ → A) :
    additiveConeGVGenusZero n₀ = evenGenusLaurent fun g ↦ PowerSeries.mk fun m ↦
      ∑ d ∈ m.divisors, n₀ d * PowerSeries.coeff (m / d) (conifoldGenusPotential A g) := by rfl

/-- Coefficient formula for the genus-`g` term of `additiveConeGVGenusZero n₀`. -/
@[simp, grind =]
theorem coeff_coeff_two_mul_sub_two_additiveConeGVGenusZero (n₀ : ℕ → A) (g m : ℕ) :
    PowerSeries.coeff m ((additiveConeGVGenusZero n₀).coeff (2 * (g : ℤ) - 2)) =
      ∑ d ∈ m.divisors, n₀ d * PowerSeries.coeff (m / d) (conifoldGenusPotential A g) := by
  rw [additiveConeGVGenusZero_def, coeff_two_mul_sub_two_evenGenusLaurent, PowerSeries.coeff_mk]

/-- For `n₀ = fun d ↦ if d = 1 then 1 else 0`, `additiveConeGVGenusZero n₀ = conifoldPotential A`.
-/
theorem additiveConeGVGenusZero_single_one :
    additiveConeGVGenusZero (fun d ↦ if d = 1 then (1 : A) else 0) = conifoldPotential A := by
  rw [additiveConeGVGenusZero_def, conifoldPotential_def]
  congr 1; funext g; ext m; rw [PowerSeries.coeff_mk]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [Finset.sum_eq_single 1 (fun _ _ h ↦ by simp [h])
      (fun h ↦ absurd (Nat.one_mem_divisors.mpr hm) h)]; simp

/-- Exact `[λ^2 q^2]` obstruction on the additive rank-1 cone:
`[λ^2 q^2] symmSecondDiff i (additiveConeGVGenusZero n₀) = n₀ 2`. -/
theorem coeff_two_coeff_two_symmSecondDiff_additiveConeGVGenusZero {i : A} (hi : i ^ 2 = -1)
    (n₀ : ℕ → A) :
    (PowerSeries.coeff 2 (symmSecondDiff i (additiveConeGVGenusZero n₀))).coeff 2 = n₀ 2 := by
  rw [symmSecondDiff_def, LaurentSeries.coeff_symmSecondDiff_laurentPowerShift i
    (additiveConeGVGenusZero n₀) (-2) 2 (fun k hk ↦ coeff_evenGenusLaurent_of_lt_neg_two _ hk) 2,
    show (2 - (-2 : ℤ)).toNat / 2 = 2 by decide, show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide,
    Finset.sum_pair (by decide)]
  simp only [PowerSeries.coeff_pow_eulerTheta, nsmul_eq_mul, Nat.cast_pow, Nat.cast_one,
    Nat.cast_ofNat]
  have hdiv : (2 : ℕ).divisors = {1, 2} := by decide
  have hc0 : PowerSeries.coeff 2 ((additiveConeGVGenusZero n₀).coeff (2 - 2 * 1)) =
      n₀ 1 * algebraMap ℚ A (1 / 24 : ℚ) + n₀ 2 * algebraMap ℚ A (1 / 12 : ℚ) := by
    rw [show (2 - 2 * 1 : ℤ) = 2 * ((1 : ℕ) : ℤ) - 2 by norm_num,
      coeff_coeff_two_mul_sub_two_additiveConeGVGenusZero, hdiv, Finset.sum_pair (by decide)]
    simp only [coeff_conifoldGenusPotential, conifoldGenusCoeff_one, show (2 : ℕ) / 1 = 2 by rfl,
      show (2 : ℕ) / 2 = 1 by rfl, show (2 : ℕ) ≠ 0 by decide, one_ne_zero, ↓reduceIte, ← map_mul]
    congr 2 <;> norm_num
  have hcm2 : PowerSeries.coeff 2 ((additiveConeGVGenusZero n₀).coeff (2 - 2 * 2)) =
      n₀ 1 * algebraMap ℚ A (1 / 8 : ℚ) + n₀ 2 := by
    rw [show (2 - 2 * 2 : ℤ) = 2 * ((0 : ℕ) : ℤ) - 2 by norm_num,
      coeff_coeff_two_mul_sub_two_additiveConeGVGenusZero, hdiv, Finset.sum_pair (by decide)]
    simp only [coeff_conifoldGenusPotential, conifoldGenusCoeff_zero, one_mul,
      show (2 : ℕ) / 1 = 2 by rfl, show (2 : ℕ) / 2 = 1 by rfl, show (2 : ℕ) ≠ 0 by decide,
      one_ne_zero, ↓reduceIte]
    congr 1; · congr 2; norm_num
    · norm_num
  rw [hc0, hcm2, show i ^ (2 * 2) = 1 by rw [pow_mul, hi]; norm_num,
    show i ^ (2 * 1) = -1 by simpa using hi,
    show algebraMap ℚ A (((2 * 1)! : ℚ)⁻¹) = algebraMap ℚ A (1 / 2) by
      congr 1; norm_num [Nat.factorial],
    show algebraMap ℚ A (((2 * 2)! : ℚ)⁻¹) = algebraMap ℚ A (1 / 24) by
      congr 1; norm_num [Nat.factorial],
    show (2 : A) ^ (2 * 1) = algebraMap ℚ A 4 by rw [map_ofNat]; norm_num,
    show (2 : A) ^ (2 * 2) = algebraMap ℚ A 16 by rw [map_ofNat]; norm_num]
  trans n₀ 1 * algebraMap ℚ A (2 * (-(1 / 2 * 4 * (1 / 24)) + 1 / 24 * 16 * (1 / 8))) +
      n₀ 2 * algebraMap ℚ A (2 * (-(1 / 2 * 4 * (1 / 12)) + 1 / 24 * 16))
  · simp only [map_add, map_mul, map_neg, map_ofNat]; ring
  · norm_num

/-- Sharpness / obstruction theorem: on the rank-1 additive cone `ℕ_{>0}`, the univariate
difference equation fails whenever `n₀ 2 ≠ 0`. -/
theorem additiveConeGVGenusZero_symmSecondDiff_ne_rhs_of_ne_zero {i : A} (hi : i ^ 2 = -1)
    {n₀ : ℕ → A} (hn₂ : n₀ 2 ≠ 0) :
    symmSecondDiff i (additiveConeGVGenusZero n₀) ≠
      LaurentSeries.laurentPowerTranspose A
        (HahnSeries.C ((scaledDerivT i ^ 2) ((additiveConeGVGenusZero n₀).coeff (-2)))) := by
  intro h
  have hc := congrArg (fun G : (LaurentSeries A)⟦X⟧ ↦ (PowerSeries.coeff 2 G).coeff 2) h
  rw [coeff_two_coeff_two_symmSecondDiff_additiveConeGVGenusZero hi n₀,
    LaurentSeries.coeff_coeff_laurentPowerTranspose, HahnSeries.C_apply,
    HahnSeries.coeff_single_of_ne (by decide : (2 : ℤ) ≠ 0), map_zero] at hc
  exact hn₂ hc

/-- Concrete obstruction on the quintic threefold (`n^0_2 = 609250 ≠ 0`): the rank-1 additive
univariate genus-zero GV potential of the quintic fails the univariate difference equation. -/
theorem quintic_additiveConeGVGenusZero_symmSecondDiff_ne_rhs :
    symmSecondDiff Complex.I
        (additiveConeGVGenusZero fun d ↦ (AlgebraicGeometry.quinticGopakumarVafaSeq d : ℂ)) ≠
      LaurentSeries.laurentPowerTranspose ℂ
        (HahnSeries.C ((scaledDerivT Complex.I ^ 2)
          ((additiveConeGVGenusZero fun d ↦
            (AlgebraicGeometry.quinticGopakumarVafaSeq d : ℂ)).coeff (-2)))) := by
  refine additiveConeGVGenusZero_symmSecondDiff_ne_rhs_of_ne_zero Complex.I_sq ?_
  rw [AlgebraicGeometry.quinticGopakumarVafaSeq_two]; norm_num

end AdditiveConeObstruction

end Papers.arxiv_2011_12759
