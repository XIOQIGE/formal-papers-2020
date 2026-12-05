module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahbub Alam, Anish Ghosh, Shucheng Yu,
   "Quantitative Diophantine approximation with congruence conditions", arXiv:2011.06360v2
   (congruence_dio_v2.tex), https://arxiv.org/abs/2011.06360v2,
   DOI: https://doi.org/10.5802/jtnb.1161. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Homogeneous.AffineSiegelTransform
public import PaperLib.Dynamics.Homogeneous.SLParabolicHaar

import PaperLib.Dynamics.Homogeneous.AffineSiegelVariance
import PaperLib.MeasureTheory.Measure.SchmidtCounting
import Papers.arxiv_2011_06360.VolumeAndBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Algebra.Monoid

/-!
# Generic Lattice Counting with Congruence Conditions and Parabolic–Unipotent Pullback

This module formalizes Sections 2.1, 2.2, and 2.5 of Alam, Ghosh, and Yu (`arXiv:2011.06360v2`),
working entirely under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2011_06360.affineCosetSet`, `Papers.arxiv_2011_06360.congruenceLatticeSet`:
  the affine lattice `g (ℤ^d + v / N)` and scaled congruence lattice `g (N ℤ^d + v)`.
* `Papers.arxiv_2011_06360.equ_first_moment`, `Papers.arxiv_2011_06360.equ_variance_bound`:
  the Marklof–Strömbergsson first moment formula and Ghosh–Kelmer–Yu linear variance bound on
  `SL(d, ℝ) ⧸ Γ_{N, v}`.
* `Papers.arxiv_2011_06360.prop_schmidtcounting`,
  `Papers.arxiv_2011_06360.prop_schmidtcounting_general`,
  `Papers.arxiv_2011_06360.prop_schmidtcounting_counterexample_bounded_volume`: Schmidt's
  counting theorem for generic affine lattices in `SL(d, ℝ)` (repaired diverging-volume form with
  constant `1`, general form with lattice-dependent constant `K_g`, and bounded-volume
  counterexample to a `g`-independent `O_ε` error constant).
* `Papers.arxiv_2011_06360.cor_schmidtcounting`, `Papers.arxiv_2011_06360.prop_countingfinal`:
  scaling to congruence lattices `g (N ℤ^d + v)` and Fubini pullback along the parabolic–unipotent
  Haar decomposition of `SL(m + n, ℝ)`.

## Source correspondence

* Source: `congruence_dio_v2.tex` (`arXiv:2011.06360v2`)
  - Section 2.1 (`(equ:first)`, `(equ:variancebound)`): `equ_first_moment`, `equ_variance_bound`
  - Section 2.2, Proposition: `prop_schmidtcounting`,
    `prop_schmidtcounting_general`, `prop_schmidtcounting_counterexample_bounded_volume`
  - Section 2.2, Corollary: `cor_schmidtcounting`
  - Section 2.5, Proposition: `prop_countingfinal`

## Formalization notes

Proposition 2.1 omits the diverging-volume hypothesis
`\lim_{T → ∞} |A_T| = ∞` required for a `g`-independent `O_ε` error constant; see
`prop_schmidtcounting_counterexample_bounded_volume` and `Papers/arxiv_2011_06360/README.md`
(`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2011_06360

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal Matrix MatrixGroups Pointwise

/-! ### Part 1: Affine and Congruence Lattice Sets and Counting Identities -/

/-- The affine lattice `g (ℤ^d + v / N) ⊆ ℝ^d`. -/
@[expose] noncomputable def affineCosetSet {d : ℕ} (v : Fin d → ℤ) (N : ℕ) (g : SL(d, ℝ)) :
    Set (Fin d → ℝ) :=
  (fun z : Fin d → ℤ ↦ g.1.mulVec fun i ↦ (z i : ℝ) + (v i : ℝ) / (N : ℝ)) '' Set.univ

/-- Definitional unfolding of `affineCosetSet`. -/
theorem affineCosetSet_def {d : ℕ} (v : Fin d → ℤ) (N : ℕ) (g : SL(d, ℝ)) :
    affineCosetSet v N g =
      (fun z : Fin d → ℤ ↦ g.1.mulVec fun i ↦ (z i : ℝ) + (v i : ℝ) / (N : ℝ)) '' Set.univ := rfl

/-- The scaled congruence lattice `g (N ℤ^d + v) ⊆ ℝ^d`. -/
@[expose] def congruenceLatticeSet {d : ℕ} (v : Fin d → ℤ) (N : ℕ) (g : SL(d, ℝ)) :
    Set (Fin d → ℝ) :=
  (fun z : Fin d → ℤ ↦ g.1.mulVec fun i ↦ (N : ℝ) * (z i : ℝ) + (v i : ℝ)) '' Set.univ

/-- Definitional unfolding of `congruenceLatticeSet`. -/
theorem congruenceLatticeSet_def {d : ℕ} (v : Fin d → ℤ) (N : ℕ) (g : SL(d, ℝ)) :
    congruenceLatticeSet v N g =
      (fun z : Fin d → ℤ ↦ g.1.mulVec fun i ↦ (N : ℝ) * (z i : ℝ) + (v i : ℝ)) '' Set.univ := rfl

/-- For every `A ⊆ ℝ^d` not containing `0`, the cardinality `#(g (ℤ^d + v / N) ∩ A)` equals
`Dynamics.affineLatticeMeasure d v N (QuotientGroup.mk g) A`. -/
theorem affineCosetSet_inter_encard_eq_affineLatticeMeasure {d : ℕ}
    (v : Fin d → ℤ) (N : ℕ) (g : SL(d, ℝ)) {A : Set (Fin d → ℝ)} (h0 : (0 : Fin d → ℝ) ∉ A) :
    ((affineCosetSet v N g ∩ A).encard : ℝ≥0∞) =
      Dynamics.affineLatticeMeasure d v N (QuotientGroup.mk g) A := by
  rw [Dynamics.affineLatticeMeasure_mk_apply_of_notMem d v N g h0,
    Dynamics.shiftedLatticeCount_eq_encard]
  rfl

/-- Scaling identity `#(g (N ℤ^d + v) ∩ A) = #(g (ℤ^d + v / N) ∩ N⁻¹ • A)` for `N ≠ 0`. -/
theorem congruenceLatticeSet_inter_encard_eq_affineCosetSet {d : ℕ}
    (v : Fin d → ℤ) {N : ℕ} (hN : N ≠ 0) (g : SL(d, ℝ)) (A : Set (Fin d → ℝ)) :
    (congruenceLatticeSet v N g ∩ A).encard =
      (affineCosetSet v N g ∩ ((N : ℝ)⁻¹ • A)).encard := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  let φ : (Fin d → ℝ) → (Fin d → ℝ) := fun x ↦ (N : ℝ)⁻¹ • x
  have hφ_inj : Function.Injective φ := smul_right_injective (Fin d → ℝ) (inv_ne_zero hN_ne)
  rw [← hφ_inj.encard_image]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_inter_iff, congruenceLatticeSet_def, affineCosetSet_def,
    Set.mem_smul_set, Set.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨⟨z, rfl⟩, hyA⟩, rfl⟩
    refine ⟨⟨z, ?_⟩, _, hyA, rfl⟩
    dsimp only [φ]
    rw [← Matrix.mulVec_smul]
    congr 1; ext i
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [hN_ne]
  · rintro ⟨⟨z, hz⟩, y, hyA, rfl⟩
    refine ⟨(N : ℝ) • φ y, ⟨⟨z, ?_⟩, ?_⟩, ?_⟩
    · have h1 : (N : ℝ) • (g.1.mulVec fun i ↦ (z i : ℝ) + (v i : ℝ) / (N : ℝ)) =
          (N : ℝ) • φ y := congrArg ((N : ℝ) • ·) hz
      rw [← Matrix.mulVec_smul] at h1
      refine (Eq.trans ?_ h1)
      congr 1; ext i
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp [hN_ne]
    · dsimp only [φ]; rwa [smul_inv_smul₀ hN_ne]
    · dsimp only [φ]; rw [smul_inv_smul₀ hN_ne]

/-! ### Part 2: First Moment Formula and Variance Bound on `SL(d, ℝ) ⧸ Γ_{N, v}` -/

/-- Marklof–Strömbergsson first moment formula: for `d ≥ 2`, `N ≥ 1`, and any
Lebesgue-integrable `f : ℝ^d → ℂ`, the integral of the affine Siegel transform over
`SL(d, ℝ) ⧸ Γ_{N, v}` equals `∫ f`. -/
theorem equ_first_moment {d : ℕ} (hd : 2 ≤ d) (v : Fin d → ℤ) {N : ℕ} (hN : 1 ≤ N)
    {f : (Fin d → ℝ) → ℂ} (hf : Integrable f (volume : Measure (Fin d → ℝ))) :
    ∫ x, Dynamics.affineSiegelTransform (v := v) (N := N) f x
        ∂(Dynamics.affineQuotientMeasure (by omega : 1 ≤ d) v N) =
      ∫ w, f w :=
  Dynamics.integral_affineSiegelTransform_eq hd v (by omega) hf

/-- Ghosh–Kelmer–Yu linear variance bound: for `d ≥ 3`, `N ≥ 1`, and every bounded Borel set
`A ⊆ ℝ^d` (where `Dynamics.affineLatticeMeasure` counts nonzero affine lattice points in
`A \ {0}`), the variance of the affine lattice count over `SL(d, ℝ) ⧸ Γ_{N, v}` is bounded by
`8 * N^d * |A|`. -/
theorem equ_variance_bound {d : ℕ} (hd : 3 ≤ d) (v : Fin d → ℤ) {N : ℕ} (hN : 1 ≤ N)
    {A : Set (Fin d → ℝ)} (hA_meas : MeasurableSet A) (hA_bdd : Bornology.IsBounded A) :
    ∫ x, ((Dynamics.affineLatticeMeasure d v N x A).toReal - (volume A).toReal) ^ 2
        ∂(Dynamics.affineQuotientMeasure (by omega : 1 ≤ d) v N) ≤
      8 * (N : ℝ) ^ d * (volume A).toReal :=
  Dynamics.affineLatticeCount_variance_le hd v (by omega) hA_meas hA_bdd

/-! ### Part 3: Schmidt's Counting Theorem for Generic Affine Lattices -/

/-- Schmidt's counting theorem for generic affine lattices (diverging-volume form): for `d ≥ 3`,
`N ≥ 1`, `v ∈ ℤ^d`, and any increasing family `{A_T}_{T > 0}` of bounded Borel subsets of
`ℝ^d \ {0}` with `|A_T| → ∞`, for every `ε > 0` and every left Haar measure `μ` on `SL(d, ℝ)`,
for `μ`-a.e. `g`, there exists `T_g > 0` such that for all `T > T_g`,
`|#(g (ℤ^d + v / N) ∩ A_T) - |A_T|| ≤ |A_T| ^ (1 / 2 + ε)`. -/
theorem prop_schmidtcounting {d : ℕ} (hd : 3 ≤ d) (v : Fin d → ℤ) {N : ℕ} (hN : 1 ≤ N)
    (μ : Measure SL(d, ℝ)) [μ.IsHaarMeasure]
    (A : ℝ → Set (Fin d → ℝ))
    (hA_meas : ∀ T, 0 < T → MeasurableSet (A T))
    (hA_bdd : ∀ T, 0 < T → Bornology.IsBounded (A T))
    (hA_zero : ∀ T, 0 < T → (0 : Fin d → ℝ) ∉ A T)
    (hA_mono : ∀ ⦃S T⦄, 0 < S → S ≤ T → A S ⊆ A T)
    (hA_top : Tendsto (fun T ↦ (volume (A T)).toReal) atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ g ∂μ, ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T, T₀ < T →
      |(((affineCosetSet v N g ∩ A T).encard : ℝ≥0∞).toReal) - (volume (A T)).toReal| ≤
        (volume (A T)).toReal ^ ((1 / 2 : ℝ) + ε) := by
  have hd1 : 1 ≤ d := by omega
  have hN0 : N ≠ 0 := by omega
  have hae_quot := PaperLib.MeasureTheory.schmidt_counting_ae_of_tendsto_atTop
    (Dynamics.affineQuotientMeasure hd1 v N) hd1
    (Dynamics.affineLatticeMeasure d v N)
    (fun S hS ↦ Dynamics.measurable_affineLatticeMeasure_apply d v N hS)
    (fun S hS _ ↦ Dynamics.lintegral_affineLatticeMeasure_eq_volume (by omega) v hN0 hS)
    (C := 8 * (N : ℝ) ^ d) (by positivity)
    (fun S hS hSbdd _ ↦ Dynamics.affineLatticeCount_variance_lintegral_le hd v hN0 hS hSbdd)
    A hA_meas hA_bdd hA_zero hA_mono hA_top hε
  filter_upwards [Dynamics.ae_sl_of_ae_affineQuotient hd1 v hN0 μ hae_quot]
    with g ⟨T₀, hT₀, hbound⟩
  refine ⟨T₀, hT₀, fun T hT ↦ ?_⟩
  have hT_pos : 0 < T := hT₀.trans hT
  rw [affineCosetSet_inter_encard_eq_affineLatticeMeasure v N g (hA_zero T hT_pos)]
  exact hbound T hT

/-- Schmidt's counting theorem for generic affine lattices (general bounded-volume form): without
the diverging-volume assumption `|A_T| → ∞`, the error bound holds for `μ`-a.e. `g ∈ SL(d, ℝ)`
with a lattice-dependent constant `K_g > 0`. -/
theorem prop_schmidtcounting_general {d : ℕ} (hd : 3 ≤ d) (v : Fin d → ℤ) {N : ℕ} (hN : 1 ≤ N)
    (μ : Measure SL(d, ℝ)) [μ.IsHaarMeasure]
    (A : ℝ → Set (Fin d → ℝ))
    (hA_meas : ∀ T, 0 < T → MeasurableSet (A T))
    (hA_bdd : ∀ T, 0 < T → Bornology.IsBounded (A T))
    (hA_zero : ∀ T, 0 < T → (0 : Fin d → ℝ) ∉ A T)
    (hA_mono : ∀ ⦃S T⦄, 0 < S → S ≤ T → A S ⊆ A T)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ g ∂μ, ∃ K : ℝ, 0 < K ∧ ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T, T₀ < T →
      |(((affineCosetSet v N g ∩ A T).encard : ℝ≥0∞).toReal) - (volume (A T)).toReal| ≤
        K * (volume (A T)).toReal ^ ((1 / 2 : ℝ) + ε) := by
  have hd1 : 1 ≤ d := by omega
  have hN0 : N ≠ 0 := by omega
  have hae_quot := PaperLib.MeasureTheory.schmidt_counting_ae
    (Dynamics.affineQuotientMeasure hd1 v N) hd1
    (Dynamics.affineLatticeMeasure d v N)
    (fun S hS ↦ Dynamics.measurable_affineLatticeMeasure_apply d v N hS)
    (fun S hS _ ↦ Dynamics.lintegral_affineLatticeMeasure_eq_volume (by omega) v hN0 hS)
    (C := 8 * (N : ℝ) ^ d) (by positivity)
    (fun S hS hSbdd _ ↦ Dynamics.affineLatticeCount_variance_lintegral_le hd v hN0 hS hSbdd)
    A hA_meas hA_bdd hA_zero hA_mono hε
  filter_upwards [Dynamics.ae_sl_of_ae_affineQuotient hd1 v hN0 μ hae_quot]
    with g ⟨K, hK, T₀, hT₀, hbound⟩
  refine ⟨K, hK, T₀, hT₀, fun T hT ↦ ?_⟩
  have hT_pos : 0 < T := hT₀.trans hT
  rw [affineCosetSet_inter_encard_eq_affineLatticeMeasure v N g (hA_zero T hT_pos)]
  exact hbound T hT

/-- Counterexample to a `g`-independent `O_ε` constant when `sup_T |A_T| < ∞`:
for every `d ≥ 3`, `N = 1`, `v = e_1` (satisfying `gcd(v, N) = 1`), and any left Haar measure `μ`
on `SL(d, ℝ)`, the strictly increasing family of bounded open annuli
`A_T = {x ∈ ℝ^d | 1 < ‖x‖ < 2 - (2 + T)⁻¹} ⊆ ℝ^d \ {0}` satisfies every bounded-family
hypothesis, yet for every `ε > 0` and every `g`-independent constant `C > 0`, the bound
`|#(g (ℤ^d + v / 1) ∩ A_T) - |A_T|| ≤ C |A_T| ^ (1 / 2 + ε)` fails on a nonempty open (hence
positive-Haar-measure) subset of `SL(d, ℝ)`. -/
theorem prop_schmidtcounting_counterexample_bounded_volume {d : ℕ} (hd : 3 ≤ d)
    (μ : Measure SL(d, ℝ)) [μ.IsHaarMeasure] :
    ∃ (v : Fin d → ℤ) (A : ℝ → Set (Fin d → ℝ)),
      (∀ T, 0 < T → MeasurableSet (A T)) ∧
      (∀ T, 0 < T → Bornology.IsBounded (A T)) ∧
      (∀ T, 0 < T → (0 : Fin d → ℝ) ∉ A T) ∧
      (∀ ⦃S T⦄, 0 < S → S < T → A S ⊂ A T) ∧
      ∀ (ε C : ℝ), 0 < ε → 0 < C →
        ¬ (∀ᵐ g ∂μ, ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T, T₀ < T →
          |(((affineCosetSet v 1 g ∩ A T).encard : ℝ≥0∞).toReal) - (volume (A T)).toReal| ≤
            C * (volume (A T)).toReal ^ ((1 / 2 : ℝ) + ε)) := by
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  let i2 : Fin d := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  have h02 : i0 ≠ i2 := by intro h; have := congrArg Fin.val h; simp [i0, i2] at this
  have h12 : i1 ≠ i2 := by intro h; have := congrArg Fin.val h; simp [i1, i2] at this
  let v : Fin d → ℤ := Pi.single i0 1
  let A : ℝ → Set (Fin d → ℝ) := fun T ↦ {x : Fin d → ℝ | 1 < ‖x‖ ∧ ‖x‖ < 2 - (2 + T)⁻¹}
  have hA_open : ∀ T, IsOpen (A T) := fun T ↦
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hA_sub_ball : ∀ T, 0 < T → A T ⊆ Metric.ball (0 : Fin d → ℝ) 2 := fun T hT x hx ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    have hinv_pos : 0 < (2 + T)⁻¹ := inv_pos.mpr (by linarith)
    linarith [hx.2]
  have hvol_ball2 : volume (Metric.ball (0 : Fin d → ℝ) 2) = ENNReal.ofReal ((4 : ℝ) ^ d) := by
    have hball : Metric.ball (0 : Fin d → ℝ) 2 = Set.univ.pi (fun _ : Fin d ↦ Set.Ioo (-2) 2) := by
      ext x
      simp only [Metric.mem_ball, dist_zero_right, Set.mem_univ_pi, Set.mem_Ioo,
        pi_norm_lt_iff (by norm_num : (0 : ℝ) < 2), Real.norm_eq_abs, abs_lt]
    rw [hball, Real.volume_pi_Ioo]
    simp only [sub_neg_eq_add, show (2 : ℝ) + 2 = 4 by norm_num, Finset.prod_const, Finset.card_fin]
    exact (ENNReal.ofReal_pow (by norm_num) d).symm
  refine ⟨v, A, fun T _ ↦ (hA_open T).measurableSet,
    fun T hT ↦ Metric.isBounded_ball.subset (hA_sub_ball T hT),
    fun T _ h0 ↦ by have h1 := h0.1; rw [norm_zero] at h1; linarith, ?_, ?_⟩
  · intro S T hS hST
    have hlt : 2 - (2 + S)⁻¹ < 2 - (2 + T)⁻¹ := by
      have : (2 + T)⁻¹ < (2 + S)⁻¹ := inv_strictAnti₀ (by linarith) (by linarith)
      linarith
    refine ⟨fun x hx ↦ ⟨hx.1, hx.2.trans hlt⟩, fun hsub ↦ ?_⟩
    let r : ℝ := (2 - (2 + S)⁻¹ + (2 - (2 + T)⁻¹)) / 2
    have hr_gt1 : 1 < r := by
      have hSinv : (2 + S)⁻¹ < 1 / 2 := by
        rw [inv_lt_comm₀ (by linarith) (by norm_num)]; linarith
      dsimp only [r]; linarith
    have hr_gtS : 2 - (2 + S)⁻¹ < r := by dsimp only [r]; linarith
    have hr_ltT : r < 2 - (2 + T)⁻¹ := by dsimp only [r]; linarith
    let x : Fin d → ℝ := Pi.single i0 r
    have hnormx : ‖x‖ = r := by
      rw [Pi.norm_single, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have hxT : x ∈ A T := ⟨by rw [hnormx]; exact hr_gt1, by rw [hnormx]; exact hr_ltT⟩
    have hxS := (hsub hxT).2
    rw [hnormx] at hxS
    linarith
  · intro ε C hε hC hae
    let M : ℕ := ⌈(4 : ℝ) ^ d + C * ((4 : ℝ) ^ d) ^ ((1 / 2 : ℝ) + ε)⌉₊ + 1
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hM_gt : (4 : ℝ) ^ d + C * ((4 : ℝ) ^ d) ^ ((1 / 2 : ℝ) + ε) < (M : ℝ) := by
      have hle := Nat.le_ceil ((4 : ℝ) ^ d + C * ((4 : ℝ) ^ d) ^ ((1 / 2 : ℝ) + ε))
      dsimp only [M]
      push_cast
      linarith
    let α : Fin d → ℝ := fun i ↦
      if i = i0 then (2 * (M : ℝ))⁻¹
      else if i = i1 then 5 / 4
      else if i = i2 then (8 / 5) * (M : ℝ)
      else 1
    have hdet : (Matrix.diagonal α).det = 1 := by
      rw [Matrix.det_diagonal]
      have hprod_sub : ∏ i ∈ ({i0, i1, i2} : Finset (Fin d)), α i = 1 := by
        rw [Finset.prod_insert (by simp [h01, h02]),
          Finset.prod_insert (by simp [h12]), Finset.prod_singleton]
        simp only [α, ↓reduceIte, h01.symm, h02.symm, h12.symm]
        field_simp [hM_pos.ne']
        ring
      rw [← Finset.prod_subset (Finset.subset_univ ({i0, i1, i2} : Finset (Fin d))) fun i _ hi ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [α, hi.1, hi.2.1, hi.2.2]]
      exact hprod_sub
    let g₀ : SL(d, ℝ) := ⟨Matrix.diagonal α, hdet⟩
    let zfun : Fin M → Fin d → ℤ := fun k ↦ (k.1 : ℤ) • Pi.single i0 1 + Pi.single i1 1
    let ufun : Fin M → Fin d → ℝ := fun k i ↦ (zfun k i : ℝ) + (v i : ℝ) / (1 : ℕ)
    have hufun_eval : ∀ (k : Fin M) (i : Fin d),
        ufun k i = if i = i0 then ((k.1 : ℝ) + 1) else if i = i1 then 1 else 0 := fun k i ↦ by
      dsimp only [ufun, zfun, v]
      by_cases hi0 : i = i0
      · subst hi0; simp [h01]
      · by_cases hi1 : i = i1
        · subst hi1; simp [hi0]
        · simp [hi0, hi1]
    have hcont_act : ∀ k : Fin M, Continuous (fun g : SL(d, ℝ) ↦ g.1.mulVec (ufun k)) := fun k ↦
      continuous_pi fun i ↦ by
        simp only [Matrix.mulVec, dotProduct]
        have hval : Continuous (fun g : SL(d, ℝ) ↦ g.1) := continuous_subtype_val
        exact continuous_finsetSum Finset.univ fun j _ ↦
          ((continuous_apply j).comp ((continuous_apply i).comp hval)).mul continuous_const
    let U : Set SL(d, ℝ) :=
      ⋂ k : Fin M, {g : SL(d, ℝ) | 1 < ‖g.1.mulVec (ufun k)‖ ∧ ‖g.1.mulVec (ufun k)‖ < 3 / 2}
    have hU_open : IsOpen U := isOpen_iInter_of_finite fun k ↦
      (isOpen_lt continuous_const (continuous_norm.comp (hcont_act k))).inter
        (isOpen_lt (continuous_norm.comp (hcont_act k)) continuous_const)
    have hg₀_mem : g₀ ∈ U := by
      refine Set.mem_iInter.mpr fun k ↦ ?_
      have hcoord : ∀ i : Fin d,
          g₀.1.mulVec (ufun k) i =
            if i = i0 then ((k.1 : ℝ) + 1) / (2 * (M : ℝ))
            else if i = i1 then 5 / 4
            else 0 := fun i ↦ by
        change (Matrix.diagonal α *ᵥ ufun k) i = _
        rw [Matrix.mulVec_diagonal, hufun_eval k i]
        by_cases hi0 : i = i0
        · subst hi0; simp [α, div_eq_inv_mul]
        · by_cases hi1 : i = i1
          · subst hi1; simp [α, hi0]
          · simp [α, hi0, hi1]
      have hnorm_le : ‖g₀.1.mulVec (ufun k)‖ ≤ 5 / 4 := by
        rw [pi_norm_le_iff_of_nonneg (by norm_num)]
        intro i
        rw [hcoord i, Real.norm_eq_abs]
        split_ifs
        · have hk_le : (k.1 : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast k.2
          rw [abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
          linarith
        · norm_num
        · norm_num
      have hnorm_ge : 5 / 4 ≤ ‖g₀.1.mulVec (ufun k)‖ := by
        have hle := norm_le_pi_norm (g₀.1.mulVec (ufun k)) i1
        rw [hcoord i1] at hle
        simp only [h01.symm, ↓reduceIte, Real.norm_eq_abs,
          abs_of_pos (by norm_num : (0 : ℝ) < 5 / 4)] at hle
        exact hle
      have hnorm_eq : ‖g₀.1.mulVec (ufun k)‖ = 5 / 4 := le_antisymm hnorm_le hnorm_ge
      change 1 < ‖g₀.1.mulVec (ufun k)‖ ∧ ‖g₀.1.mulVec (ufun k)‖ < 3 / 2
      rw [hnorm_eq]; norm_num
    have hU_pos : μ U ≠ 0 := hU_open.measure_ne_zero μ ⟨g₀, hg₀_mem⟩
    have hU_bad : ∀ g ∈ U, ¬ (∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T, T₀ < T →
        |(((affineCosetSet v 1 g ∩ A T).encard : ℝ≥0∞).toReal) - (volume (A T)).toReal| ≤
          C * (volume (A T)).toReal ^ ((1 / 2 : ℝ) + ε)) := by
      rintro g hgU ⟨T₀, hT₀, hbound⟩
      let T : ℝ := T₀ + 1
      have hT_gt : T₀ < T := by dsimp only [T]; linarith
      have hT_pos : 0 < T := hT₀.trans hT_gt
      have h32_lt : (3 / 2 : ℝ) < 2 - (2 + T)⁻¹ := by
        have hinv : (2 + T)⁻¹ < 1 / 2 := by
          rw [inv_lt_comm₀ (by linarith) (by norm_num)]; linarith
        linarith
      let ι : Fin M → Fin d → ℝ := fun k ↦ g.1.mulVec (ufun k)
      have hι_inj : Function.Injective ι := by
        intro k₁ k₂ h
        have h1 := congrArg (g⁻¹.1.mulVec ·) h
        dsimp only [ι] at h1
        have hcancel : ∀ w : Fin d → ℝ, g⁻¹.1.mulVec (g.1.mulVec w) = w := fun w ↦ by
          rw [Matrix.mulVec_mulVec]
          have hmul : g⁻¹.1 * g.1 = 1 := congrArg Subtype.val (inv_mul_cancel g)
          rw [hmul, Matrix.one_mulVec]
        rw [hcancel, hcancel] at h1
        have h0 := congrFun h1 i0
        rw [hufun_eval k₁ i0, hufun_eval k₂ i0] at h0
        simp only [↓reduceIte] at h0
        exact Fin.ext (by exact_mod_cast add_right_cancel h0)
      have hι_maps : Set.range ι ⊆ affineCosetSet v 1 g ∩ A T := by
        rintro _ ⟨k, rfl⟩
        have hgk := Set.mem_iInter.mp hgU k
        exact ⟨⟨zfun k, Set.mem_univ _, rfl⟩, ⟨hgk.1, hgk.2.trans h32_lt⟩⟩
      have hcnt_ne_top : ((affineCosetSet v 1 g ∩ A T).encard : ℝ≥0∞) ≠ ⊤ := by
        rw [affineCosetSet_inter_encard_eq_affineLatticeMeasure v 1 g
          (fun h0 ↦ by have h1 := h0.1; rw [norm_zero] at h1; linarith),
          Dynamics.affineLatticeMeasure_mk_apply]
        have hsub : A T \ {0} ⊆ Metric.ball (0 : Fin d → ℝ) 2 :=
          Set.sdiff_subset.trans (hA_sub_ball T hT_pos)
        exact ((Dynamics.shiftedLatticeCount_mono_set _ hsub g).trans
          (Dynamics.shiftedLatticeCount_ball_le_siegelEnvelope g _ (by norm_num))).trans_lt
          ENNReal.ofReal_lt_top |>.ne
      have hM_le_encard : (M : ℝ≥0∞) ≤ ((affineCosetSet v 1 g ∩ A T).encard : ℝ≥0∞) := by
        have h1 : (M : ℕ∞) ≤ (affineCosetSet v 1 g ∩ A T).encard := by
          calc
            (M : ℕ∞) = (Set.univ : Set (Fin M)).encard := by simp
            _ = (Set.range ι).encard := by
                rw [← Set.image_univ, hι_inj.encard_image]
            _ ≤ (affineCosetSet v 1 g ∩ A T).encard := Set.encard_le_encard hι_maps
        exact_mod_cast h1
      have hM_le_real : (M : ℝ) ≤ ((affineCosetSet v 1 g ∩ A T).encard : ℝ≥0∞).toReal := by
        have h2 := ENNReal.toReal_mono hcnt_ne_top hM_le_encard
        rwa [ENNReal.toReal_natCast] at h2
      have hvol_le : (volume (A T)).toReal ≤ (4 : ℝ) ^ d := by
        have h1 := ENNReal.toReal_mono (by rw [hvol_ball2]; exact ENNReal.ofReal_ne_top)
          (measure_mono (hA_sub_ball T hT_pos))
        rwa [hvol_ball2, ENNReal.toReal_ofReal (by positivity)] at h1
      have hpow_le : (volume (A T)).toReal ^ ((1 / 2 : ℝ) + ε) ≤
          ((4 : ℝ) ^ d) ^ ((1 / 2 : ℝ) + ε) :=
        Real.rpow_le_rpow ENNReal.toReal_nonneg hvol_le (by positivity)
      have hbd := hbound T hT_gt
      have hdiff_le : ((affineCosetSet v 1 g ∩ A T).encard : ℝ≥0∞).toReal -
          (volume (A T)).toReal ≤ C * (volume (A T)).toReal ^ ((1 / 2 : ℝ) + ε) :=
        (le_abs_self _).trans hbd
      have hC_le : C * (volume (A T)).toReal ^ ((1 / 2 : ℝ) + ε) ≤
          C * ((4 : ℝ) ^ d) ^ ((1 / 2 : ℝ) + ε) :=
        mul_le_mul_of_nonneg_left hpow_le hC.le
      linarith
    have hnull : μ U = 0 := measure_mono_null (fun g hg ↦ hU_bad g hg) (ae_iff.mp hae)
    exact hU_pos hnull

/-! ### Part 4: Scaling to Congruence Lattices and Parabolic–Unipotent Pullback -/

/-- Congruence-lattice asymptotic counting theorem: for `d ≥ 3`, `N ≥ 1`, `v ∈ ℤ^d`, and any
increasing family `{A_T}_{T > 0}` of bounded Borel subsets of `ℝ^d \ {0}` with `|A_T| → ∞`, for
any left Haar measure `μ` on `SL(d, ℝ)` and `μ`-a.e. `g ∈ SL(d, ℝ)`,
`#(g (N ℤ^d + v) ∩ A_T) / (N^(-d) * |A_T|) → 1` as `T → ∞`. -/
theorem cor_schmidtcounting {d : ℕ} (hd : 3 ≤ d) (v : Fin d → ℤ) {N : ℕ} (hN : 1 ≤ N)
    (μ : Measure SL(d, ℝ)) [μ.IsHaarMeasure]
    (A : ℝ → Set (Fin d → ℝ))
    (hA_meas : ∀ T, 0 < T → MeasurableSet (A T))
    (hA_bdd : ∀ T, 0 < T → Bornology.IsBounded (A T))
    (hA_zero : ∀ T, 0 < T → (0 : Fin d → ℝ) ∉ A T)
    (hA_mono : ∀ ⦃S T⦄, 0 < S → S ≤ T → A S ⊆ A T)
    (hA_top : Tendsto (fun T ↦ (volume (A T)).toReal) atTop atTop) :
    ∀ᵐ g ∂μ, Tendsto (fun T ↦
        (((congruenceLatticeSet v N g ∩ A T).encard : ℝ≥0∞).toReal) /
          ((N : ℝ)⁻¹ ^ d * (volume (A T)).toReal))
      atTop (𝓝 1) := by
  have hN0 : N ≠ 0 := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let B : ℝ → Set (Fin d → ℝ) := fun T ↦ (N : ℝ)⁻¹ • A T
  have hB_meas : ∀ T, 0 < T → MeasurableSet (B T) := fun T hT ↦ by
    simpa [B] using (hA_meas T hT).const_smul (Units.mk0 (N : ℝ)⁻¹ (inv_ne_zero hN_pos.ne'))
  have hB_bdd : ∀ T, 0 < T → Bornology.IsBounded (B T) := fun T hT ↦ by
    obtain ⟨R, hR⟩ := (hA_bdd T hT).subset_closedBall (0 : Fin d → ℝ)
    refine (Metric.isBounded_closedBall (x := (0 : Fin d → ℝ))
      (r := (N : ℝ)⁻¹ * max R 0)).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hN_pos)]
    have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
    exact mul_le_mul_of_nonneg_left (hxR.trans (le_max_left R 0)) (inv_nonneg.mpr hN_pos.le)
  have hB_zero : ∀ T, 0 < T → (0 : Fin d → ℝ) ∉ B T := fun T hT ⟨x, hx, hx0⟩ ↦ by
    have hx_zero : x = 0 := (smul_eq_zero.mp hx0).resolve_left (inv_ne_zero hN_pos.ne')
    exact hA_zero T hT (hx_zero ▸ hx)
  have hB_mono : ∀ ⦃S T⦄, 0 < S → S ≤ T → B S ⊆ B T := fun S T hS hST ↦
    Set.smul_set_mono (hA_mono hS hST)
  have hB_vol : ∀ T, 0 < T →
      (volume (B T)).toReal = (N : ℝ)⁻¹ ^ d * (volume (A T)).toReal := fun T _ ↦ by
    dsimp only [B]
    rw [Measure.addHaar_smul, Module.finrank_fin_fun, abs_pow, abs_of_pos (inv_pos.mpr hN_pos),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have hB_top : Tendsto (fun T ↦ (volume (B T)).toReal) atTop atTop := by
    have hmul := Filter.Tendsto.const_mul_atTop (pow_pos (inv_pos.mpr hN_pos) d) hA_top
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact (hB_vol T hT).symm
  have hae := prop_schmidtcounting hd v hN μ B hB_meas hB_bdd hB_zero hB_mono hB_top
    (ε := 1 / 4) (by norm_num)
  filter_upwards [hae] with g ⟨T₀, hT₀, hbound⟩
  have hdecay : Tendsto (fun T ↦ (volume (B T)).toReal ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hB_top
  have hsub : Tendsto (fun T ↦
      (((congruenceLatticeSet v N g ∩ A T).encard : ℝ≥0∞).toReal) /
        ((N : ℝ)⁻¹ ^ d * (volume (A T)).toReal) - 1) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hdecay
    filter_upwards [eventually_gt_atTop T₀, hB_top.eventually_gt_atTop (0 : ℝ)] with T hT hVpos
    have hTpos : 0 < T := hT₀.trans hT
    rw [Real.norm_eq_abs, congruenceLatticeSet_inter_encard_eq_affineCosetSet v hN0 g (A T),
      ← hB_vol T hTpos]
    have hdiv_eq :
        (((affineCosetSet v N g ∩ B T).encard : ℝ≥0∞).toReal) / (volume (B T)).toReal - 1 =
        ((((affineCosetSet v N g ∩ B T).encard : ℝ≥0∞).toReal) - (volume (B T)).toReal) /
          (volume (B T)).toReal := by
      rw [sub_div, div_self hVpos.ne']
    rw [hdiv_eq, abs_div, abs_of_pos hVpos]
    calc
      |(((affineCosetSet v N g ∩ B T).encard : ℝ≥0∞).toReal) - (volume (B T)).toReal| /
          (volume (B T)).toReal
        ≤ (volume (B T)).toReal ^ ((1 / 2 : ℝ) + 1 / 4) / (volume (B T)).toReal :=
          div_le_div_of_nonneg_right (hbound T hT) hVpos.le
      _ = (volume (B T)).toReal ^ (-(1 / 4 : ℝ)) := by
          rw [← Real.rpow_sub_one hVpos.ne']; ring_nf
  simpa using hsub.add_const (1 : ℝ)

private lemma locallyCompactSpace_slReal_paper (d : ℕ) : LocallyCompactSpace SL(d, ℝ) := by
  have _ : LocallyCompactSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin d → Fin d → ℝ))
  exact Matrix.SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace

/-- Parabolic–unipotent Fubini pullback of congruence-lattice asymptotic counting: for
`d = m + n ≥ 3`, `N ≥ 1`, `v ∈ ℤ^d`, an increasing family `{A_T}_{T > 0}` of bounded Borel subsets
of `ℝ^d \ {0}` with `|A_T| → ∞`, and any left Haar measure `μH` on the block lower-triangular
parabolic subgroup `Dynamics.blockLowerParabolic m n`, for `μH`-almost every `h` and Lebesgue-almost
every `ϑ ∈ M_{m × n}(ℝ)`,
`#(h u(ϑ) (N ℤ^(m + n) + v) ∩ A_T) / (N^(-(m + n)) * |A_T|) → 1` as `T → ∞`. -/
theorem prop_countingfinal {m n : ℕ} (hd : 3 ≤ m + n) (v : Fin (m + n) → ℤ) {N : ℕ} (hN : 1 ≤ N)
    (μH : Measure (Dynamics.blockLowerParabolic m n)) [μH.IsHaarMeasure]
    (A : ℝ → Set (Fin (m + n) → ℝ))
    (hA_meas : ∀ T, 0 < T → MeasurableSet (A T))
    (hA_bdd : ∀ T, 0 < T → Bornology.IsBounded (A T))
    (hA_zero : ∀ T, 0 < T → (0 : Fin (m + n) → ℝ) ∉ A T)
    (hA_mono : ∀ ⦃S T⦄, 0 < S → S ≤ T → A S ⊆ A T)
    (hA_top : Tendsto (fun T ↦ (volume (A T)).toReal) atTop atTop) :
    ∀ᵐ h ∂μH, ∀ᵐ ϑ ∂(volume : Measure (Matrix (Fin m) (Fin n) ℝ)),
      Tendsto (fun T ↦
          (((congruenceLatticeSet v N (h.1 * Dynamics.blockUpperUnipotent m n ϑ) ∩ A T).encard :
              ℝ≥0∞).toReal) /
            ((N : ℝ)⁻¹ ^ (m + n) * (volume (A T)).toReal))
        atTop (𝓝 1) := by
  let _ : LocallyCompactSpace SL(m + n, ℝ) := locallyCompactSpace_slReal_paper (m + n)
  let μG : Measure SL(m + n, ℝ) := Measure.haar
  have hae_sl := cor_schmidtcounting hd v hN μG A hA_meas hA_bdd hA_zero hA_mono hA_top
  exact Dynamics.ae_parabolic_unipotent_of_ae_sl (μG := μG) (μH := μH) hae_sl

end Papers.arxiv_2011_06360
