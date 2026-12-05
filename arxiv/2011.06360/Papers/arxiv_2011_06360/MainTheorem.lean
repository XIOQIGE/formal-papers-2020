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

public import Papers.arxiv_2011_06360.LatticeCounting
public import Papers.arxiv_2011_06360.Perturbation

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Quantitative Khintchine–Groshev Theorem with Congruence Conditions

This module proves the main theorem (`thm:mainresult`) of Alam, Ghosh, and Yu (`arXiv:2011.06360v2`,
Section 3) together with its explicit norm specializations (`rmk:const`) and an intended-domain
non-vacuity verification, all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2011_06360.IsMinIntNormalized`: the integer-minimum normalization condition
  `\min_{w ∈ ℤ^n \ {0}} ν(w) = 1` (`equ:norma`), verified for `supNorm` and `lpNorm`.
* `Papers.arxiv_2011_06360.toReal_diophantineCount_eq_ncard`: finiteness-justified equality
  between the `ℝ≥0∞`-to-`ℝ` coercion of `diophantineCount` and `Set.ncard`.
* `Papers.arxiv_2011_06360.thm_mainresult`: quantitative Khintchine–Groshev asymptotic formula
  with congruence conditions for `d = m + n ≥ 3`, arbitrary positive-definite norms `ν₁, ν₂`,
  continuous non-increasing diverging `ψ : [1, ∞) → (0, ∞)`, and arbitrary `(v, N) ∈ ℤ^d × ℕ`
  with `N ≥ 1`.
* `Papers.arxiv_2011_06360.rmk_const_schmidt_main_term`: specialization to `N = n = 1` and
  supremum norms recovering the main term `2 ^ (m + 1) * ∑_{1 ≤ t < T} ψ(t)` of Schmidt's
  asymptotic formula for `m ≥ 2`.
* `Papers.arxiv_2011_06360.rmk_const_lpNorm_asymptotic`: specialization to `L^p`-norms with
  explicit Gamma-function unit ball volumes.
* `Papers.arxiv_2011_06360.intended_domain_nonvacuity_example`: concrete instantiation of all
  hypotheses of `thm_mainresult` (including `IsMinIntNormalized`) on `m = 2`, `n = 1`, `N = 3`,
  `v = ![1, 2, 1]`, `ψ(t) = 1 / t`, and supremum norms.

## Source correspondence

* Source: `congruence_dio_v2.tex` (`arXiv:2011.06360v2`)
  - Equation `(equ:norma)`: `IsMinIntNormalized`
  - Theorem (, equations `(equ:dipe)`, `(equ:asyfor)`): `thm_mainresult`
    (strictly generalizes the paper statement by omitting the unused normalization `(equ:norma)`
    on `ν₂`)
  - Remark: `rmk_const_schmidt_main_term`, `rmk_const_lpNorm_asymptotic`
    (combining with `unitBallVolume_supNorm` and `unitBallVolume_lpNorm` in `VolumeAndBalls.lean`)

## Formalization notes

None in Section 3; `thm_mainresult` generalizes Theorem 1 by omitting
the unused normalization `(equ:norma)` on `ν₂` (see `Papers/arxiv_2011_06360/README.md`,
`## Formalization Notes`, for both this and Proposition 2.1).
-/

public section

namespace Papers.arxiv_2011_06360

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal Matrix MatrixGroups Pointwise

/-! ### Part 1: Integer-Minimum Normalization and Counting Bridges -/

/-- Normalization condition `\min_{w ∈ ℤ^n \ {0}} ν(w) = 1` on a norm `ν` on `ℝ^n`. -/
@[expose] def IsMinIntNormalized {n : ℕ} (ν : Seminorm ℝ (Fin n → ℝ)) : Prop :=
  (∀ w : Fin n → ℤ, w ≠ 0 → 1 ≤ ν (fun j ↦ (w j : ℝ))) ∧
  ∃ w : Fin n → ℤ, w ≠ 0 ∧ ν (fun j ↦ (w j : ℝ)) = 1

/-- Definitional unfolding of `IsMinIntNormalized`. -/
theorem isMinIntNormalized_def {n : ℕ} (ν : Seminorm ℝ (Fin n → ℝ)) :
    IsMinIntNormalized ν ↔
      (∀ w : Fin n → ℤ, w ≠ 0 → 1 ≤ ν (fun j ↦ (w j : ℝ))) ∧
      ∃ w : Fin n → ℤ, w ≠ 0 ∧ ν (fun j ↦ (w j : ℝ)) = 1 := Iff.rfl

/-- Characterization of `IsMinIntNormalized`. -/
theorem isMinIntNormalized_iff {n : ℕ} (ν : Seminorm ℝ (Fin n → ℝ)) :
    IsMinIntNormalized ν ↔
      (∀ w : Fin n → ℤ, w ≠ 0 → 1 ≤ ν (fun j ↦ (w j : ℝ))) ∧
      ∃ w : Fin n → ℤ, w ≠ 0 ∧ ν (fun j ↦ (w j : ℝ)) = 1 := Iff.rfl

/-- The supremum norm on `ℝ^n` (`1 ≤ n`) satisfies the integer-minimum normalization. -/
theorem isMinIntNormalized_supNorm {n : ℕ} (hn : 1 ≤ n) :
    IsMinIntNormalized (supNorm n) := by
  constructor
  · intro w hw
    obtain ⟨j, hj⟩ : ∃ j : Fin n, w j ≠ 0 := by
      by_contra h
      push Not at h
      exact hw (funext h)
    have hj_ge : (1 : ℝ) ≤ |(w j : ℝ)| := by
      have : (1 : ℤ) ≤ |w j| := Int.one_le_abs hj
      exact_mod_cast this
    have hle : |(w j : ℝ)| ≤ ‖(fun i ↦ (w i : ℝ))‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (fun i ↦ (w i : ℝ)) j
    rw [supNorm_apply]
    exact hj_ge.trans hle
  · let j0 : Fin n := ⟨0, by omega⟩
    refine ⟨Pi.single j0 1, ?_, ?_⟩
    · intro h
      have h0 := congrFun h j0
      simp at h0
    · have hcast : (fun j : Fin n ↦ ((Pi.single (M := fun _ : Fin n ↦ ℤ) j0 1 j : ℤ) : ℝ)) =
          Pi.single j0 (1 : ℝ) := by
        funext j
        by_cases hj : j = j0
        · subst hj; simp
        · simp [hj]
      rw [supNorm_apply, hcast, Pi.norm_single, norm_one]

/-- Every `L^p`-norm on `ℝ^n` (`1 ≤ n`, `1 ≤ p`) satisfies the integer-minimum normalization. -/
theorem isMinIntNormalized_lpNorm {n : ℕ} (hn : 1 ≤ n) (p : ℝ) (hp : 1 ≤ p) :
    IsMinIntNormalized (lpNorm n p hp) := by
  have hp0 : 0 < p := by linarith
  constructor
  · intro w hw
    obtain ⟨j, hj⟩ : ∃ j : Fin n, w j ≠ 0 := by
      by_contra h
      push Not at h
      exact hw (funext h)
    have hj_ge : (1 : ℝ) ≤ |(w j : ℝ)| := by
      have : (1 : ℤ) ≤ |w j| := Int.one_le_abs hj
      exact_mod_cast this
    have hpow_ge : (1 : ℝ) ≤ |(w j : ℝ)| ^ p := Real.one_le_rpow hj_ge hp0.le
    have hsum_ge : (1 : ℝ) ≤ ∑ i : Fin n, |(w i : ℝ)| ^ p :=
      hpow_ge.trans (Finset.single_le_sum (f := fun i ↦ |(w i : ℝ)| ^ p)
        (fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (Finset.mem_univ j))
    rw [lpNorm_apply]
    exact Real.one_le_rpow hsum_ge (inv_nonneg.mpr hp0.le)
  · let j0 : Fin n := ⟨0, by omega⟩
    refine ⟨Pi.single j0 1, ?_, ?_⟩
    · intro h
      have h0 := congrFun h j0
      simp at h0
    · rw [lpNorm_apply]
      have hsum :
          ∑ i : Fin n, |((Pi.single (M := fun _ : Fin n ↦ ℤ) j0 1 i : ℤ) : ℝ)| ^ p = 1 := by
        rw [Finset.sum_eq_single j0]
        · simp [Real.one_rpow]
        · intro i _ hi
          simp [hi, Real.zero_rpow hp0.ne']
        · intro h
          exact (h (Finset.mem_univ j0)).elim
      rw [hsum, Real.one_rpow]

/-- For bounded Diophantine solution sets, the `ℝ≥0∞`-to-`ℝ` coercion of `diophantineCount`
agrees with the finite cardinality `Set.ncard`. -/
theorem toReal_diophantineCount_eq_ncard {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {ψ : ℝ → ℝ} (hψ_anti : AntitoneOn ψ (Set.Ici 1))
    (ν₁ : Seminorm ℝ (Fin m → ℝ)) (hν₁ : ∀ x, ν₁ x = 0 → x = 0)
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (hν₂ : ∀ y, ν₂ y = 0 → y = 0)
    (v : Fin (m + n) → ℤ) (N : ℕ) (ϑ : Matrix (Fin m) (Fin n) ℝ) (T : ℝ) :
    ((diophantineCount ψ ν₁ ν₂ v N ϑ T : ℝ≥0∞).toReal) =
      ((diophantineSolutions ψ ν₁ ν₂ v N ϑ T).ncard : ℝ) := by
  have hfin := diophantineSolutions_finite hm hn hψ_anti ν₁ hν₁ ν₂ hν₂ v N ϑ T
  rw [diophantineCount_def, Set.ncard_def, hfin.encard_eq_coe_toFinset_card]
  simp

/-- Equating `diophantineCount` with the intersection cardinality of `congruenceLatticeSet`
for the unipotent element `Dynamics.blockUpperUnipotent m n ϑ`. -/
theorem diophantineCount_eq_congruenceLatticeSet_encard {m n : ℕ}
    (ψ : ℝ → ℝ) (ν₁ : Seminorm ℝ (Fin m → ℝ)) (ν₂ : Seminorm ℝ (Fin n → ℝ))
    (v : Fin (m + n) → ℤ) (N : ℕ) (ϑ : Matrix (Fin m) (Fin n) ℝ) (T : ℝ) :
    diophantineCount ψ ν₁ ν₂ v N ϑ T =
      (congruenceLatticeSet v N (Dynamics.blockUpperUnipotent m n ϑ) ∩
        targetSetVec ψ ν₁ ν₂ T).encard := by
  rw [diophantineCount_def, diophantineCount_eq_encard_inter, congruenceLatticeSet_def]

private lemma sl_mulVec_injective {d : ℕ} (g : SL(d, ℝ)) :
    Function.Injective (fun w : Fin d → ℝ ↦ g.1.mulVec w) := by
  intro w₁ w₂ hw
  have h := congrArg (g⁻¹.1.mulVec ·) hw
  have hmul : g⁻¹.1 * g.1 = 1 := congrArg Subtype.val (inv_mul_cancel g)
  simpa only [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec] using h

private lemma congruenceLatticeSet_mul_inter_image_encard {d : ℕ}
    (v : Fin d → ℤ) (N : ℕ) (h g : SL(d, ℝ)) (S : Set (Fin d → ℝ)) :
    (congruenceLatticeSet v N (h * g) ∩ (h.1.mulVec '' S)).encard =
      (congruenceLatticeSet v N g ∩ S).encard := by
  have hinj := sl_mulVec_injective h
  rw [← hinj.encard_image (s := congruenceLatticeSet v N g ∩ S), Set.image_inter hinj]
  congr 2
  ext w
  simp only [congruenceLatticeSet_def, Set.mem_image, Set.mem_univ, true_and,
    Matrix.SpecialLinearGroup.coe_mul]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨_, ⟨z, rfl⟩, Matrix.mulVec_mulVec _ _ _⟩
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨z, (Matrix.mulVec_mulVec _ _ _).symm⟩

private lemma congruenceLatticeSet_inter_encard_ne_top_of_isBounded {d : ℕ}
    (v : Fin d → ℤ) {N : ℕ} (hN : 1 ≤ N) (g : SL(d, ℝ))
    {A : Set (Fin d → ℝ)} (hA_bdd : Bornology.IsBounded A) (hA_zero : (0 : Fin d → ℝ) ∉ A) :
    ((congruenceLatticeSet v N g ∩ A).encard : ℝ≥0∞) ≠ ⊤ := by
  have hN0 : N ≠ 0 := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let B : Set (Fin d → ℝ) := (N : ℝ)⁻¹ • A
  have hB_zero : (0 : Fin d → ℝ) ∉ B := fun ⟨x, hx, hx0⟩ ↦
    hA_zero ((smul_eq_zero.mp hx0).resolve_left (inv_ne_zero hN_pos.ne') ▸ hx)
  obtain ⟨R, hR⟩ := hA_bdd.subset_closedBall (0 : Fin d → ℝ)
  let R' : ℝ := max ((N : ℝ)⁻¹ * max R 0 + 1) 1
  have hR'_ge1 : 1 ≤ R' := le_max_right _ _
  have hB_sub : B \ {0} ⊆ Metric.ball (0 : Fin d → ℝ) R' := by
    rintro _ ⟨⟨x, hx, rfl⟩, -⟩
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hN_pos)]
    have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
    have hle : (N : ℝ)⁻¹ * ‖x‖ ≤ (N : ℝ)⁻¹ * max R 0 :=
      mul_le_mul_of_nonneg_left (hxR.trans (le_max_left R 0)) (inv_nonneg.mpr hN_pos.le)
    have hlt : (N : ℝ)⁻¹ * max R 0 < R' :=
      lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)
    exact hle.trans_lt hlt
  rw [congruenceLatticeSet_inter_encard_eq_affineCosetSet v hN0 g A,
    affineCosetSet_inter_encard_eq_affineLatticeMeasure v N g hB_zero,
    Dynamics.affineLatticeMeasure_mk_apply]
  exact ((Dynamics.shiftedLatticeCount_mono_set _ hB_sub g).trans
    (Dynamics.shiftedLatticeCount_ball_le_siegelEnvelope g _ hR'_ge1)).trans_lt
    ENNReal.ofReal_lt_top |>.ne

private lemma tendsto_volume_targetSetVec_div_partialSumPsi {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {ψ : ℝ → ℝ} (hψ_cont : ContinuousOn ψ (Set.Ici 1))
    (hψ_anti : AntitoneOn ψ (Set.Ici 1))
    (hψ_nonneg : ∀ r ∈ Set.Ici (1 : ℝ), 0 ≤ ψ r)
    (hψ_div : ¬ Summable (fun t : ℕ ↦ ψ ((t + 1 : ℕ) : ℝ)))
    (ν₁ : Seminorm ℝ (Fin m → ℝ)) (hν₁ : ∀ x, ν₁ x = 0 → x = 0)
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (hν₂ : ∀ y, ν₂ y = 0 → y = 0) :
    Tendsto (fun T : ℝ ↦
        (volume (targetSetVec ψ ν₁ ν₂ T)).toReal /
          (unitBallVolume ν₁ * unitBallVolume ν₂ * partialSumPsi ψ T))
      atTop (𝓝 1) := by
  have hsum_top := tendsto_partialSumPsi_atTop hψ_nonneg hψ_div
  have hν₁_ne := (unitBallVolume_pos ν₁ hν₁).ne'
  have hν₂_ne := (unitBallVolume_pos ν₂ hν₂).ne'
  have hdecay : Tendsto (fun T : ℝ ↦ ψ 1 / partialSumPsi ψ T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsum_top
  have hsub : Tendsto (fun T : ℝ ↦
      (volume (targetSetVec ψ ν₁ ν₂ T)).toReal /
        (unitBallVolume ν₁ * unitBallVolume ν₂ * partialSumPsi ψ T) - 1) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hdecay
    filter_upwards [eventually_ge_atTop (1 : ℝ), hsum_top.eventually_gt_atTop (0 : ℝ)]
      with T hT hSpos
    rw [volume_targetSetVec_eq hm hn hψ_cont hψ_nonneg ν₁ hν₁ ν₂ hν₂ hT]
    have hsimp : unitBallVolume ν₁ * unitBallVolume ν₂ * (∫ r in (1 : ℝ)..T, ψ r) /
        (unitBallVolume ν₁ * unitBallVolume ν₂ * partialSumPsi ψ T) - 1 =
        ((∫ r in (1 : ℝ)..T, ψ r) - partialSumPsi ψ T) / partialSumPsi ψ T := by
      field_simp [hν₁_ne, hν₂_ne, hSpos.ne']
    rw [hsimp, Real.norm_eq_abs, abs_div, abs_of_pos hSpos]
    exact div_le_div_of_nonneg_right
      (abs_integral_sub_partialSumPsi_le hψ_cont hψ_anti hψ_nonneg hT) hSpos.le
  simpa using hsub.add_const (1 : ℝ)

/-! ### Part 2: Proof of the Main Theorem -/

private lemma exists_good_parabolic_perturbation {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hd : 3 ≤ m + n) {ψ : ℝ → ℝ} (hψ_cont : ContinuousOn ψ (Set.Ici 1))
    (hψ_anti : AntitoneOn ψ (Set.Ici 1)) (hψ_pos : ∀ r, 1 ≤ r → 0 < ψ r)
    (hψ_div : ¬ Summable (fun t : ℕ ↦ ψ ((t + 1 : ℕ) : ℝ)))
    (v : Fin (m + n) → ℤ) {N : ℕ} (hN : 1 ≤ N)
    (ν₁ : Seminorm ℝ (Fin m → ℝ)) (hν₁ : ∀ x, ν₁ x = 0 → x = 0)
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (hν₂ : ∀ y, ν₂ y = 0 → y = 0)
    {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε < 1 / 2)
    (hpert_ε : ∃ Hε : Set (Dynamics.blockLowerParabolic m n),
      IsOpen Hε ∧ (1 : Dynamics.blockLowerParabolic m n) ∈ Hε ∧
      ∀ h ∈ Hε, ∀ T : ℝ, 10 < T →
        lowerPerturbedSet ψ ν₁ ν₂ T ε ⊆ h.1.1.mulVec '' targetSetVec ψ ν₁ ν₂ T ∧
        h.1.1.mulVec '' targetSetVec ψ ν₁ ν₂ T ⊆ upperPerturbedSet ψ ν₁ ν₂ T ε) :
    ∃ h : Dynamics.blockLowerParabolic m n,
      (∀ T : ℝ, 10 < T →
        lowerPerturbedSet ψ ν₁ ν₂ T ε ⊆ h.1.1.mulVec '' targetSetVec ψ ν₁ ν₂ T ∧
        h.1.1.mulVec '' targetSetVec ψ ν₁ ν₂ T ⊆ upperPerturbedSet ψ ν₁ ν₂ T ε) ∧
      (∀ᵐ ϑ ∂(volume : Measure (Matrix (Fin m) (Fin n) ℝ)),
        Tendsto (fun T ↦
            (((congruenceLatticeSet v N (h.1 * Dynamics.blockUpperUnipotent m n ϑ) ∩
                lowerPerturbedSet ψ ν₁ ν₂ T ε).encard : ℝ≥0∞).toReal) /
              ((N : ℝ)⁻¹ ^ (m + n) * (volume (lowerPerturbedSet ψ ν₁ ν₂ T ε)).toReal))
          atTop (𝓝 1) ∧
        Tendsto (fun T ↦
            (((congruenceLatticeSet v N (h.1 * Dynamics.blockUpperUnipotent m n ϑ) ∩
                upperPerturbedSet ψ ν₁ ν₂ T ε).encard : ℝ≥0∞).toReal) /
              ((N : ℝ)⁻¹ ^ (m + n) * (volume (upperPerturbedSet ψ ν₁ ν₂ T ε)).toReal))
          atTop (𝓝 1)) := by
  obtain ⟨Hε, hHε_open, h1_mem, hHε_incl⟩ := hpert_ε
  have hψ_nn : ∀ r ∈ Set.Ici (1 : ℝ), 0 ≤ ψ r := fun r hr ↦ (hψ_pos r hr).le
  let _ : LocallyCompactSpace (Dynamics.blockLowerParabolic m n) :=
    Dynamics.locallyCompactSpace_blockLowerParabolic m n
  let _ : SigmaCompactSpace (Dynamics.blockLowerParabolic m n) :=
    Dynamics.sigmaCompactSpace_blockLowerParabolic m n
  let μH : Measure (Dynamics.blockLowerParabolic m n) := Measure.haar
  have hae_lo := prop_countingfinal hd v hN μH
    (fun T ↦ lowerPerturbedSet ψ ν₁ ν₂ T ε)
    (fun T _ ↦ measurableSet_lowerPerturbedSet hψ_cont ν₁ ν₂ T hε0.le)
    (fun T _ ↦ isBounded_lowerPerturbedSet hm hn hψ_anti ν₁ hν₁ ν₂ hν₂ T hε0.le)
    (fun T _ ↦ zero_notMem_lowerPerturbedSet hn ψ ν₁ ν₂ T ε)
    (fun _ _ _ hST ↦ lowerPerturbedSet_mono ψ ν₁ ν₂ hε0.le hST)
    (tendsto_volume_lowerPerturbedSet_atTop hm hn hψ_cont hψ_anti hψ_nn hψ_div
      ν₁ hν₁ ν₂ hν₂ hε0 hε_half)
  have hae_hi := prop_countingfinal hd v hN μH
    (fun T ↦ upperPerturbedSet ψ ν₁ ν₂ T ε)
    (fun T _ ↦ measurableSet_upperPerturbedSet hψ_cont ν₁ ν₂ T hε0.le hε_half.le)
    (fun T _ ↦ isBounded_upperPerturbedSet hm hn hψ_anti ν₁ hν₁ ν₂ hν₂ T hε0.le hε_half.le)
    (fun T _ ↦ zero_notMem_upperPerturbedSet hn ψ ν₁ ν₂ T ε)
    (fun _ _ _ hST ↦ upperPerturbedSet_mono ψ ν₁ ν₂ hε0.le hST)
    (tendsto_volume_upperPerturbedSet_atTop hm hn hψ_cont hψ_anti hψ_nn hψ_div
      ν₁ hν₁ ν₂ hν₂ hε0 hε_half)
  let Good : Set (Dynamics.blockLowerParabolic m n) :=
    {h | ∀ᵐ ϑ ∂(volume : Measure (Matrix (Fin m) (Fin n) ℝ)),
      Tendsto (fun T ↦
          (((congruenceLatticeSet v N (h.1 * Dynamics.blockUpperUnipotent m n ϑ) ∩
              lowerPerturbedSet ψ ν₁ ν₂ T ε).encard : ℝ≥0∞).toReal) /
            ((N : ℝ)⁻¹ ^ (m + n) * (volume (lowerPerturbedSet ψ ν₁ ν₂ T ε)).toReal))
        atTop (𝓝 1) ∧
      Tendsto (fun T ↦
          (((congruenceLatticeSet v N (h.1 * Dynamics.blockUpperUnipotent m n ϑ) ∩
              upperPerturbedSet ψ ν₁ ν₂ T ε).encard : ℝ≥0∞).toReal) /
            ((N : ℝ)⁻¹ ^ (m + n) * (volume (upperPerturbedSet ψ ν₁ ν₂ T ε)).toReal))
        atTop (𝓝 1)}
  have hae_both : ∀ᵐ h ∂μH, h ∈ Good := by
    filter_upwards [hae_lo, hae_hi] with h hlo hhi
    exact hlo.and hhi
  have hHε_pos : μH Hε ≠ 0 := hHε_open.measure_ne_zero μH ⟨1, h1_mem⟩
  have hnonempty : (Hε ∩ Good).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    exact hHε_pos (measure_mono_null
      (Set.disjoint_iff_inter_eq_empty.mpr hempty).subset_compl_right (ae_iff.mp hae_both))
  obtain ⟨h, hh_mem, hh_good⟩ := hnonempty
  exact ⟨h, hHε_incl h hh_mem, hh_good⟩

private lemma tendsto_diophantineCount_div_volume_targetSetVec {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {ψ : ℝ → ℝ} (hψ_cont : ContinuousOn ψ (Set.Ici 1))
    (hψ_anti : AntitoneOn ψ (Set.Ici 1)) (hψ_pos : ∀ r, 1 ≤ r → 0 < ψ r)
    (hψ_div : ¬ Summable (fun t : ℕ ↦ ψ ((t + 1 : ℕ) : ℝ)))
    (v : Fin (m + n) → ℤ) {N : ℕ} (hN : 1 ≤ N)
    (ν₁ : Seminorm ℝ (Fin m → ℝ)) (hν₁ : ∀ x, ν₁ x = 0 → x = 0)
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (hν₂ : ∀ y, ν₂ y = 0 → y = 0)
    (ϑ : Matrix (Fin m) (Fin n) ℝ)
    (ε : ℕ → ℝ) (hε_pos : ∀ ℓ, 0 < ε ℓ) (hε_half : ∀ ℓ, ε ℓ < 1 / 2)
    (hε_zero : Tendsto ε atTop (𝓝 0))
    (h : ℕ → Dynamics.blockLowerParabolic m n)
    (hh_incl : ∀ ℓ, ∀ T : ℝ, 10 < T →
      lowerPerturbedSet ψ ν₁ ν₂ T (ε ℓ) ⊆ (h ℓ).1.1.mulVec '' targetSetVec ψ ν₁ ν₂ T ∧
      (h ℓ).1.1.mulVec '' targetSetVec ψ ν₁ ν₂ T ⊆ upperPerturbedSet ψ ν₁ ν₂ T (ε ℓ))
    (hϑ : ∀ ℓ,
      Tendsto (fun T ↦
          (((congruenceLatticeSet v N ((h ℓ).1 * Dynamics.blockUpperUnipotent m n ϑ) ∩
              lowerPerturbedSet ψ ν₁ ν₂ T (ε ℓ)).encard : ℝ≥0∞).toReal) /
            ((N : ℝ)⁻¹ ^ (m + n) * (volume (lowerPerturbedSet ψ ν₁ ν₂ T (ε ℓ))).toReal))
        atTop (𝓝 1) ∧
      Tendsto (fun T ↦
          (((congruenceLatticeSet v N ((h ℓ).1 * Dynamics.blockUpperUnipotent m n ϑ) ∩
              upperPerturbedSet ψ ν₁ ν₂ T (ε ℓ)).encard : ℝ≥0∞).toReal) /
            ((N : ℝ)⁻¹ ^ (m + n) * (volume (upperPerturbedSet ψ ν₁ ν₂ T (ε ℓ))).toReal))
        atTop (𝓝 1)) :
    Tendsto (fun T : ℝ ↦
        ((diophantineCount ψ ν₁ ν₂ v N ϑ T : ℝ≥0∞).toReal) /
          ((N : ℝ)⁻¹ ^ (m + n) * (volume (targetSetVec ψ ν₁ ν₂ T)).toReal))
      atTop (𝓝 1) := by
  have hψ_nn : ∀ r ∈ Set.Ici (1 : ℝ), 0 ≤ ψ r := fun r hr ↦ (hψ_pos r hr).le
  have hNd_pos : (0 : ℝ) < (N : ℝ)⁻¹ ^ (m + n) :=
    pow_pos (inv_pos.mpr (Nat.cast_pos.mpr (by omega))) (m + n)
  have hE_top : Tendsto (fun T ↦ (volume (targetSetVec ψ ν₁ ν₂ T)).toReal) atTop atTop :=
    tendsto_volume_targetSetVec_atTop hm hn hψ_cont hψ_anti hψ_nn hψ_div ν₁ hν₁ ν₂ hν₂
  have h1ε_lim : Tendsto (fun ℓ : ℕ ↦ 1 + ε ℓ) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add hε_zero
  have hupper_lim : Tendsto (fun ℓ : ℕ ↦ (1 + ε ℓ) ^ 2) atTop (𝓝 1) := by
    simpa using h1ε_lim.pow 2
  have hlower_lim : Tendsto (fun ℓ : ℕ ↦ (1 + ε ℓ)⁻¹ ^ 2) atTop (𝓝 1) := by
    simpa using (h1ε_lim.inv₀ (by norm_num)).pow 2
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨ℓ, hℓ_hi, hℓ_lo⟩ :=
    ((Metric.tendsto_nhds.mp hupper_lim (δ / 2) (half_pos hδ)).and
      (Metric.tendsto_nhds.mp hlower_lim (δ / 2) (half_pos hδ))).exists
  rw [Real.dist_eq] at hℓ_hi hℓ_lo
  have h1ε_hi : (1 + ε ℓ) ^ 2 < 1 + δ / 2 := by linarith [(abs_lt.mp hℓ_hi).2]
  have h1ε_lo : 1 - δ / 2 < (1 + ε ℓ)⁻¹ ^ 2 := by linarith [(abs_lt.mp hℓ_lo).1]
  have hprod_hi : Tendsto (fun T : ℝ ↦
      ((((congruenceLatticeSet v N ((h ℓ).1 * Dynamics.blockUpperUnipotent m n ϑ) ∩
          upperPerturbedSet ψ ν₁ ν₂ T (ε ℓ)).encard : ℝ≥0∞).toReal) /
        ((N : ℝ)⁻¹ ^ (m + n) * (volume (upperPerturbedSet ψ ν₁ ν₂ T (ε ℓ))).toReal)) *
      ((volume (upperPerturbedSet ψ ν₁ ν₂ T (ε ℓ))).toReal /
        (volume (targetSetVec ψ ν₁ ν₂ T)).toReal))
      atTop (𝓝 ((1 + ε ℓ) ^ 2)) := by
    simpa using (hϑ ℓ).2.mul (tendsto_volume_upperPerturbedSet_div hm hn hψ_cont hψ_anti hψ_nn
      hψ_div ν₁ hν₁ ν₂ hν₂ (hε_pos ℓ) (hε_half ℓ))
  have hprod_lo : Tendsto (fun T : ℝ ↦
      ((((congruenceLatticeSet v N ((h ℓ).1 * Dynamics.blockUpperUnipotent m n ϑ) ∩
          lowerPerturbedSet ψ ν₁ ν₂ T (ε ℓ)).encard : ℝ≥0∞).toReal) /
        ((N : ℝ)⁻¹ ^ (m + n) * (volume (lowerPerturbedSet ψ ν₁ ν₂ T (ε ℓ))).toReal)) *
      ((volume (lowerPerturbedSet ψ ν₁ ν₂ T (ε ℓ))).toReal /
        (volume (targetSetVec ψ ν₁ ν₂ T)).toReal))
      atTop (𝓝 ((1 + ε ℓ)⁻¹ ^ 2)) := by
    simpa using (hϑ ℓ).1.mul (tendsto_volume_lowerPerturbedSet_div hm hn hψ_cont hψ_anti hψ_nn
      hψ_div ν₁ hν₁ ν₂ hν₂ (hε_pos ℓ) (hε_half ℓ))
  have hvol_hi_top := tendsto_volume_upperPerturbedSet_atTop hm hn hψ_cont hψ_anti hψ_nn hψ_div
    ν₁ hν₁ ν₂ hν₂ (hε_pos ℓ) (hε_half ℓ)
  have hvol_lo_top := tendsto_volume_lowerPerturbedSet_atTop hm hn hψ_cont hψ_anti hψ_nn hψ_div
    ν₁ hν₁ ν₂ hν₂ (hε_pos ℓ) (hε_half ℓ)
  filter_upwards [eventually_gt_atTop (10 : ℝ), hE_top.eventually_gt_atTop (0 : ℝ),
    hvol_hi_top.eventually_gt_atTop (0 : ℝ), hvol_lo_top.eventually_gt_atTop (0 : ℝ),
    hprod_hi.eventually (gt_mem_nhds (by linarith : (1 + ε ℓ) ^ 2 < 1 + δ)),
    hprod_lo.eventually (lt_mem_nhds (by linarith : 1 - δ < (1 + ε ℓ)⁻¹ ^ 2))]
    with T hT hEpos hVhi_pos hVlo_pos hhi_lt hlo_gt
  have ⟨hincl_lo, hincl_hi⟩ := hh_incl ℓ T hT
  have hcnt_eq : (diophantineCount ψ ν₁ ν₂ v N ϑ T : ℝ≥0∞) =
      ((congruenceLatticeSet v N ((h ℓ).1 * Dynamics.blockUpperUnipotent m n ϑ) ∩
        ((h ℓ).1.1.mulVec '' targetSetVec ψ ν₁ ν₂ T)).encard : ℝ≥0∞) := by
    rw [diophantineCount_eq_congruenceLatticeSet_encard,
      congruenceLatticeSet_mul_inter_image_encard]
  have hhi_ne_top : ((congruenceLatticeSet v N
      ((h ℓ).1 * Dynamics.blockUpperUnipotent m n ϑ) ∩
      upperPerturbedSet ψ ν₁ ν₂ T (ε ℓ)).encard : ℝ≥0∞) ≠ ⊤ :=
    congruenceLatticeSet_inter_encard_ne_top_of_isBounded v hN _
      (isBounded_upperPerturbedSet hm hn hψ_anti ν₁ hν₁ ν₂ hν₂ T (hε_pos ℓ).le (hε_half ℓ).le)
      (zero_notMem_upperPerturbedSet hn ψ ν₁ ν₂ T (ε ℓ))
  have hmid_ne_top : (diophantineCount ψ ν₁ ν₂ v N ϑ T : ℝ≥0∞) ≠ ⊤ := by
    exact_mod_cast diophantineCount_ne_top hm hn hψ_anti ν₁ hν₁ ν₂ hν₂ v N ϑ T
  have hle_hi : ((diophantineCount ψ ν₁ ν₂ v N ϑ T : ℝ≥0∞).toReal) ≤
      ((congruenceLatticeSet v N ((h ℓ).1 * Dynamics.blockUpperUnipotent m n ϑ) ∩
        upperPerturbedSet ψ ν₁ ν₂ T (ε ℓ)).encard : ℝ≥0∞).toReal :=
    ENNReal.toReal_mono hhi_ne_top (by
      rw [hcnt_eq]; exact_mod_cast Set.encard_le_encard (Set.inter_subset_inter_right _ hincl_hi))
  have hle_lo : ((congruenceLatticeSet v N ((h ℓ).1 * Dynamics.blockUpperUnipotent m n ϑ) ∩
        lowerPerturbedSet ψ ν₁ ν₂ T (ε ℓ)).encard : ℝ≥0∞).toReal ≤
      ((diophantineCount ψ ν₁ ν₂ v N ϑ T : ℝ≥0∞).toReal) :=
    ENNReal.toReal_mono hmid_ne_top (by
      rw [hcnt_eq]; exact_mod_cast Set.encard_le_encard (Set.inter_subset_inter_right _ hincl_lo))
  have hdenom_pos : 0 < (N : ℝ)⁻¹ ^ (m + n) * (volume (targetSetVec ψ ν₁ ν₂ T)).toReal :=
    mul_pos hNd_pos hEpos
  have hhi_eq : (((congruenceLatticeSet v N ((h ℓ).1 * Dynamics.blockUpperUnipotent m n ϑ) ∩
        upperPerturbedSet ψ ν₁ ν₂ T (ε ℓ)).encard : ℝ≥0∞).toReal) /
        ((N : ℝ)⁻¹ ^ (m + n) * (volume (targetSetVec ψ ν₁ ν₂ T)).toReal) =
      ((((congruenceLatticeSet v N ((h ℓ).1 * Dynamics.blockUpperUnipotent m n ϑ) ∩
          upperPerturbedSet ψ ν₁ ν₂ T (ε ℓ)).encard : ℝ≥0∞).toReal) /
        ((N : ℝ)⁻¹ ^ (m + n) * (volume (upperPerturbedSet ψ ν₁ ν₂ T (ε ℓ))).toReal)) *
      ((volume (upperPerturbedSet ψ ν₁ ν₂ T (ε ℓ))).toReal /
        (volume (targetSetVec ψ ν₁ ν₂ T)).toReal) := by
    field_simp [hNd_pos.ne', hEpos.ne', hVhi_pos.ne']
  have hlo_eq : (((congruenceLatticeSet v N ((h ℓ).1 * Dynamics.blockUpperUnipotent m n ϑ) ∩
        lowerPerturbedSet ψ ν₁ ν₂ T (ε ℓ)).encard : ℝ≥0∞).toReal) /
        ((N : ℝ)⁻¹ ^ (m + n) * (volume (targetSetVec ψ ν₁ ν₂ T)).toReal) =
      ((((congruenceLatticeSet v N ((h ℓ).1 * Dynamics.blockUpperUnipotent m n ϑ) ∩
          lowerPerturbedSet ψ ν₁ ν₂ T (ε ℓ)).encard : ℝ≥0∞).toReal) /
        ((N : ℝ)⁻¹ ^ (m + n) * (volume (lowerPerturbedSet ψ ν₁ ν₂ T (ε ℓ))).toReal)) *
      ((volume (lowerPerturbedSet ψ ν₁ ν₂ T (ε ℓ))).toReal /
        (volume (targetSetVec ψ ν₁ ν₂ T)).toReal) := by
    field_simp [hNd_pos.ne', hEpos.ne', hVlo_pos.ne']
  have hratio_hi := (div_le_div_of_nonneg_right hle_hi hdenom_pos.le).trans_lt (hhi_eq ▸ hhi_lt)
  have hratio_lo := (hlo_eq ▸ hlo_gt).trans_le (div_le_div_of_nonneg_right hle_lo hdenom_pos.le)
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Main Theorem** (`thm:mainresult`): quantitative Khintchine–Groshev theorem with congruence
conditions. Let `d = m + n ≥ 3` with `m, n ≥ 1`, let `ψ : [1, ∞) → (0, ∞)` be continuous and
non-increasing with `∑_{t ≥ 1} ψ(t) = ∞`, let `(v, N) ∈ ℤ^d × ℕ` with `N ≥ 1`, and let `ν₁, ν₂`
be norms on `ℝ^m` and `ℝ^n`. Then for Lebesgue-almost every `ϑ ∈ M_{m × n}(ℝ)`,
`N(ϑ, T) / (N^(-d) * c_{ν₁} * c_{ν₂} * ∑_{1 ≤ t < T} ψ(t)) → 1` as `T → ∞`. -/
theorem thm_mainresult {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hd : 3 ≤ m + n)
    {ψ : ℝ → ℝ} (hψ_cont : ContinuousOn ψ (Set.Ici 1))
    (hψ_anti : AntitoneOn ψ (Set.Ici 1))
    (hψ_pos : ∀ r, 1 ≤ r → 0 < ψ r)
    (hψ_div : ¬ Summable (fun t : ℕ ↦ ψ ((t + 1 : ℕ) : ℝ)))
    (v : Fin (m + n) → ℤ) {N : ℕ} (hN : 1 ≤ N)
    (ν₁ : Seminorm ℝ (Fin m → ℝ)) (hν₁ : ∀ x, ν₁ x = 0 → x = 0)
    (ν₂ : Seminorm ℝ (Fin n → ℝ)) (hν₂ : ∀ y, ν₂ y = 0 → y = 0) :
    ∀ᵐ ϑ ∂(volume : Measure (Matrix (Fin m) (Fin n) ℝ)),
      Tendsto (fun T : ℝ ↦
          ((diophantineCount ψ ν₁ ν₂ v N ϑ T : ℝ≥0∞).toReal) /
            ((N : ℝ)⁻¹ ^ (m + n) * unitBallVolume ν₁ * unitBallVolume ν₂ *
              partialSumPsi ψ T))
        atTop (𝓝 1) := by
  have hψ_nn : ∀ r ∈ Set.Ici (1 : ℝ), 0 ≤ ψ r := fun r hr ↦ (hψ_pos r hr).le
  have hNd_pos : (0 : ℝ) < (N : ℝ)⁻¹ ^ (m + n) :=
    pow_pos (inv_pos.mpr (Nat.cast_pos.mpr (by omega))) (m + n)
  obtain ⟨c₀, hc₀_pos, hc₀_lt, hpert⟩ :=
    lemma_parabolic_perturbation hm hn hψ_anti hψ_pos ν₁ hν₁ ν₂ hν₂
  let ε : ℕ → ℝ := fun ℓ ↦ c₀ / ((ℓ : ℝ) + 2)
  have hε_pos : ∀ ℓ : ℕ, 0 < ε ℓ := fun ℓ ↦ div_pos hc₀_pos (by positivity)
  have hε_lt_c₀ : ∀ ℓ : ℕ, ε ℓ < c₀ := fun ℓ ↦
    (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
  have hε_half : ∀ ℓ : ℕ, ε ℓ < 1 / 2 := fun ℓ ↦ (hε_lt_c₀ ℓ).trans hc₀_lt
  have hε_zero : Tendsto ε atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hexists_h := fun ℓ : ℕ ↦
    exists_good_parabolic_perturbation hm hn hd hψ_cont hψ_anti hψ_pos hψ_div v hN
      ν₁ hν₁ ν₂ hν₂ (hε_pos ℓ) (hε_half ℓ) (hpert (ε ℓ) (hε_pos ℓ) (hε_lt_c₀ ℓ))
  choose h hh_incl hh_ae using hexists_h
  have hE_top := tendsto_volume_targetSetVec_atTop hm hn hψ_cont hψ_anti hψ_nn hψ_div ν₁ hν₁ ν₂ hν₂
  have hvol_sum :=
    tendsto_volume_targetSetVec_div_partialSumPsi hm hn hψ_cont hψ_anti hψ_nn hψ_div
      ν₁ hν₁ ν₂ hν₂
  have hsum_top := tendsto_partialSumPsi_atTop hψ_nn hψ_div
  have hν₁_ne := (unitBallVolume_pos ν₁ hν₁).ne'
  have hν₂_ne := (unitBallVolume_pos ν₂ hν₂).ne'
  filter_upwards [ae_all_iff.mpr hh_ae] with ϑ hϑ
  have hE_ratio := tendsto_diophantineCount_div_volume_targetSetVec hm hn hψ_cont hψ_anti hψ_pos
    hψ_div v hN ν₁ hν₁ ν₂ hν₂ ϑ ε hε_pos hε_half hε_zero h hh_incl hϑ
  have hmul : Tendsto (fun T : ℝ ↦
      (((diophantineCount ψ ν₁ ν₂ v N ϑ T : ℝ≥0∞).toReal) /
        ((N : ℝ)⁻¹ ^ (m + n) * (volume (targetSetVec ψ ν₁ ν₂ T)).toReal)) *
      ((volume (targetSetVec ψ ν₁ ν₂ T)).toReal /
        (unitBallVolume ν₁ * unitBallVolume ν₂ * partialSumPsi ψ T)))
      atTop (𝓝 1) := by
    simpa using hE_ratio.mul hvol_sum
  refine hmul.congr' ?_
  filter_upwards [hE_top.eventually_gt_atTop (0 : ℝ),
    hsum_top.eventually_gt_atTop (0 : ℝ)] with T hEpos hSpos
  field_simp [hNd_pos.ne', hEpos.ne', hν₁_ne, hν₂_ne, hSpos.ne']

/-! ### Part 3: Explicit Norm Specializations and Intended-Domain Verification -/

/-- Schmidt specialization: taking `N = n = 1`, `v = 0`, and supremum norms on `ℝ^m` and `ℝ^1`
(`m ≥ 2`), `thm_mainresult` recovers the main term `2 ^ (m + 1) * ∑_{1 ≤ t < T} ψ(t)` of
Schmidt's asymptotic formula. -/
theorem rmk_const_schmidt_main_term {m : ℕ} (hm : 2 ≤ m)
    {ψ : ℝ → ℝ} (hψ_cont : ContinuousOn ψ (Set.Ici 1))
    (hψ_anti : AntitoneOn ψ (Set.Ici 1))
    (hψ_pos : ∀ r, 1 ≤ r → 0 < ψ r)
    (hψ_div : ¬ Summable (fun t : ℕ ↦ ψ ((t + 1 : ℕ) : ℝ))) :
    ∀ᵐ ϑ ∂(volume : Measure (Matrix (Fin m) (Fin 1) ℝ)),
      Tendsto (fun T : ℝ ↦
          ((diophantineCount ψ (supNorm m) (supNorm 1) 0 1 ϑ T : ℝ≥0∞).toReal) /
            (2 ^ (m + 1) * partialSumPsi ψ T))
        atTop (𝓝 1) := by
  have hmain := thm_mainresult (by omega : 1 ≤ m) le_rfl (by omega : 3 ≤ m + 1)
    hψ_cont hψ_anti hψ_pos hψ_div 0 le_rfl
    (supNorm m) (supNorm_pos_def m) (supNorm 1) (supNorm_pos_def 1)
  filter_upwards [hmain] with ϑ hϑ
  refine hϑ.congr fun T ↦ ?_
  rw [unitBallVolume_supNorm m, unitBallVolume_supNorm 1]
  congr 1
  simp [pow_succ]

/-- `L^p`-norm specialization: for `L^{p₁}`-norm on `ℝ^m` and `L^{p₂}`-norm on `ℝ^n`
(`p₁, p₂ ≥ 1`), the asymptotic prefactor evaluates explicitly in terms of the Gamma function. -/
theorem rmk_const_lpNorm_asymptotic {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hd : 3 ≤ m + n)
    {ψ : ℝ → ℝ} (hψ_cont : ContinuousOn ψ (Set.Ici 1))
    (hψ_anti : AntitoneOn ψ (Set.Ici 1))
    (hψ_pos : ∀ r, 1 ≤ r → 0 < ψ r)
    (hψ_div : ¬ Summable (fun t : ℕ ↦ ψ ((t + 1 : ℕ) : ℝ)))
    (v : Fin (m + n) → ℤ) {N : ℕ} (hN : 1 ≤ N)
    {p₁ p₂ : ℝ} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) :
    ∀ᵐ ϑ ∂(volume : Measure (Matrix (Fin m) (Fin n) ℝ)),
      Tendsto (fun T : ℝ ↦
          ((diophantineCount ψ (lpNorm m p₁ hp₁) (lpNorm n p₂ hp₂) v N ϑ T : ℝ≥0∞).toReal) /
            ((N : ℝ)⁻¹ ^ (m + n) *
              (2 ^ m * Real.Gamma (1 + 1 / p₁) ^ m / Real.Gamma (1 + (m : ℝ) / p₁)) *
              (2 ^ n * Real.Gamma (1 + 1 / p₂) ^ n / Real.Gamma (1 + (n : ℝ) / p₂)) *
              partialSumPsi ψ T))
        atTop (𝓝 1) := by
  have hmain := thm_mainresult hm hn hd hψ_cont hψ_anti hψ_pos hψ_div v hN
    (lpNorm m p₁ hp₁) (lpNorm_pos_def m p₁ hp₁)
    (lpNorm n p₂ hp₂) (lpNorm_pos_def n p₂ hp₂)
  filter_upwards [hmain] with ϑ hϑ
  simpa only [unitBallVolume_lpNorm m hm p₁ hp₁, unitBallVolume_lpNorm n hn p₂ hp₂] using hϑ

/-- Intended-domain non-vacuity check: all hypotheses of `thm_mainresult` (together with the
integer-minimum normalization `IsMinIntNormalized`) are simultaneously satisfied for `m = 2`,
`n = 1` (`d = 3`), nontrivial congruence class `v = ![1, 2, 1] (mod 3)`, critical approximating
function `ψ(t) = 1 / t`, and supremum norms on `ℝ^2` and `ℝ^1`. -/
theorem intended_domain_nonvacuity_example :
    IsMinIntNormalized (supNorm 1) ∧
    ∀ᵐ ϑ ∂(volume : Measure (Matrix (Fin 2) (Fin 1) ℝ)),
      Tendsto (fun T : ℝ ↦
          ((diophantineCount (fun t : ℝ ↦ 1 / t) (supNorm 2) (supNorm 1)
              ![1, 2, 1] 3 ϑ T : ℝ≥0∞).toReal) /
            ((8 / 27 : ℝ) * partialSumPsi (fun t : ℝ ↦ 1 / t) T))
        atTop (𝓝 1) := by
  refine ⟨isMinIntNormalized_supNorm le_rfl, ?_⟩
  have hcont : ContinuousOn (fun t : ℝ ↦ 1 / t) (Set.Ici 1) :=
    continuousOn_const.div continuousOn_id fun t ht ↦ (lt_of_lt_of_le one_pos ht).ne'
  have hanti : AntitoneOn (fun t : ℝ ↦ 1 / t) (Set.Ici 1) := fun a ha b _ hab ↦
    one_div_le_one_div_of_le (lt_of_lt_of_le one_pos ha) hab
  have hpos : ∀ r : ℝ, 1 ≤ r → 0 < 1 / r := fun r hr ↦ one_div_pos.mpr (lt_of_lt_of_le one_pos hr)
  have hdiv : ¬ Summable (fun t : ℕ ↦ 1 / ((t + 1 : ℕ) : ℝ)) := by
    intro hs
    have hshift : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) :=
      (summable_nat_add_iff 1).mp (by simpa [Nat.cast_add, Nat.cast_one] using hs)
    exact Real.not_summable_one_div_natCast hshift
  have hmain := thm_mainresult (m := 2) (n := 1) (N := 3) (by norm_num) le_rfl (by norm_num)
    hcont hanti hpos hdiv ![1, 2, 1] (by norm_num)
    (supNorm 2) (supNorm_pos_def 2) (supNorm 1) (supNorm_pos_def 1)
  filter_upwards [hmain] with ϑ hϑ
  refine hϑ.congr fun T ↦ ?_
  rw [unitBallVolume_supNorm 2, unitBallVolume_supNorm 1]
  congr 1
  ring

end Papers.arxiv_2011_06360
