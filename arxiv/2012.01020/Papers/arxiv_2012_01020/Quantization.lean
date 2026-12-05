module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jalal Arabneydi and Amir G. Aghdam,
   "A Certainty Equivalence Result in Team-Optimal Control of Mean-Field Coupled Markov Chains",
   arXiv:2012.01020 (v1), https://arxiv.org/abs/2012.01020v1. Original paper copyright (c) 2020
   Jalal Arabneydi and Amir G. Aghdam, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2012_01020.CertaintyEquivalence

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Uniform Quantization of the Mean-Field Dynamic Program and Intended-Domain Witnesses

Formalization of the uniform quantization scheme and quantized certainty-equivalence optimality
result from Section III of Jalal Arabneydi and Amir G. Aghdam,
*"A Certainty Equivalence Result in Team-Optimal Control of Mean-Field Coupled Markov Chains"*
(`arXiv:2012.01020v1`), together with domain counterexamples for unextended simplex quantizers and
concrete non-degenerate mean-field coupled Markov chain models witnessing all hypotheses and main
results simultaneously.

## Main declarations

- **Nearest-point uniform quantizers**:
  `IsNearestQuantizer`, `nearestQuantizer`,
  `isNearestQuantizer_nearestQuantizer`, `exists_isNearestQuantizer`,
  `IsNearestQuantizer.norm_sub_le_of_mem_unitCube`,
  `IsNearestQuantizer.norm_sub_le_one_div_of_mem_discreteSimplex`,
  `IsNearestQuantizer.norm_apply_sub_le_of_mem_unitCube`.
- **Simplex and unit-cube domain counterexamples**:
  `quantizeDomainCounterexampleModel`,
  `isMeanFieldLipschitz_quantizeDomainCounterexampleModel`,
  `hatF_nearestQuantizer_notMem_discreteSimplex_counterexample`,
  `norm_sub_nearestQuantizer_gt_one_div_off_unitCube`.
- **Quantized dynamic program and selector synthesis**:
  `MeanFieldModel.hatVQ`, `MeanFieldModel.IsHatVQArgmin`,
  `MeanFieldModel.optQuantPolicy`, `MeanFieldModel.quantMeanFieldPath`,
  `MeanFieldModel.hatVQ_zero_eq_sum_hatC`,
  `MeanFieldModel.quantMeanFieldFromSelector`,
  `MeanFieldModel.quantStrategyFromSelector`,
  `MeanFieldModel.quantCertaintyEquivStrategy`.
- **Value-function quantization error, trajectory concentration, and **:
  `MeanFieldModel.exists_abs_hatVQ_sub_hatV_le`,
  `MeanFieldModel.abs_hatVQ_zero_sub_hatV_zero_le`,
  `MeanFieldModel.quantTrajGapConst`,
  `IsPopulationRealization.integral_norm_decentralizedMeanFieldPath_sub_quantMeanFieldPath_le`,
  `MeanFieldModel.quantCertaintyEquivGapConst`,
  `MeanFieldModel.abs_decentralizedCost_quantStrategyFromSelector_sub_optimalMFSCost_le`,
  `MeanFieldModel.quantizedCertaintyEquivalence_selector_isBigO`,
  `MeanFieldModel.quantizedCertaintyEquivalence_canonical_isBigO`.
- **Intended-domain non-vacuity witnesses**:
  `coupledCongestionModel`, `nonvacuity_coupledCongestionModel`,
  `finiteNoiseCongestionModel`, `nonvacuity_finiteNoiseCongestionModel`.

## Source correspondence

- Section III,  and `\eqref{eq:value-function-Vz-cor}`:
  `IsNearestQuantizer`, `nearestQuantizer`,
  `IsNearestQuantizer.norm_sub_le_one_div_of_mem_discreteSimplex`,
  `MeanFieldModel.hatVQ`, `MeanFieldModel.IsHatVQArgmin`, `MeanFieldModel.optQuantPolicy`,
  `MeanFieldModel.quantMeanFieldPath`, `MeanFieldModel.quantMeanFieldFromSelector`,
  `MeanFieldModel.quantStrategyFromSelector`, `MeanFieldModel.quantCertaintyEquivStrategy`,
  `MeanFieldModel.exists_abs_hatVQ_sub_hatV_le`,
  `MeanFieldModel.quantizedCertaintyEquivalence_selector_isBigO`,
  `MeanFieldModel.quantizedCertaintyEquivalence_canonical_isBigO`.

## Formalization Notes

In `arXiv:2012.01020v1`,  declares the nearest-point quantizer with domain
$Q : \Delta(\mathcal{X}) \to \mathcal{Q}_n$ and then defines the quantized recursion via
$\hat{z}_{t+1} = Q(\hat{f}_t(\hat{z}_t, \gamma_t))$ for $\hat{z}_t \in \mathcal{Q}_n$. Because
coordinates in $\mathcal{Q}_n = \{0, 1/n, \dots, 1\}^{\mathcal{X}}$ need not sum to $1$,
$\hat{z}_1 = Q(\mathbb{P}(x_1))$ can have coordinate sum greater than $1$, pushing
$\hat{f}_0(\hat{z}_1, \gamma_0)$ outside both $\Delta(\mathcal{X})$ (`discreteSimplex X`) and
$\mathcal{I}(\mathcal{X}) = [0, 1]^{\mathcal{X}}$ (`unitCube X`) for arbitrarily large $n$
(`hatF_nearestQuantizer_notMem_discreteSimplex_counterexample`), and vectors outside `unitCube X`
can have distance to $\mathcal{Q}_n$ strictly exceeding $1 / n$
(`norm_sub_nearestQuantizer_gt_one_div_off_unitCube`). Defining $Q$ on the ambient vector space
$\mathbb{R}^{\mathcal{X}} \to \mathcal{Q}_n$ (`IsNearestQuantizer`) makes
$\hat{z}_{t+1} = Q(\hat{f}_t(\hat{z}_t, \gamma_t))$ globally well-defined while preserving both the
$\mathcal{O}(1 / n)$ value-function error bound (`exists_abs_hatVQ_sub_hatV_le`) and the
$\mathcal{O}(1 / \sqrt{n})$ team-optimality rate (`quantizedCertaintyEquivalence_selector_isBigO`)
under `IsMeanFieldLipschitz` alone.
-/

@[expose] public section

open MeasureTheory PaperLib
open scoped Asymptotics ENNReal

namespace Papers.arxiv_2012_01020

/-! ### Private Infimum, Telescoping, and Rate Helpers -/

private lemma bddBelow_range_of_finite {α : Type*} [Finite α] (f : α → ℝ) :
    BddBelow (Set.range f) := (Set.finite_range f).bddBelow

private lemma exists_eq_ciInf_of_finite {α : Type*} [Finite α] [Nonempty α] (f : α → ℝ) :
    ∃ a : α, f a = ⨅ x : α, f x := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  obtain ⟨a, _, ha⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  exact ⟨a, le_antisymm (le_ciInf fun x ↦ ha x (Finset.mem_univ x))
    (ciInf_le (bddBelow_range_of_finite f) a)⟩

private lemma ciInf_le_of_finite {α : Type*} [Finite α] (f : α → ℝ) (a : α) :
    (⨅ x : α, f x) ≤ f a := ciInf_le (bddBelow_range_of_finite f) a

private lemma abs_ciInf_sub_ciInf_le {α : Type*} [Finite α] [Nonempty α] (f g : α → ℝ)
    {B : ℝ} (h : ∀ a : α, |f a - g a| ≤ B) : |(⨅ a : α, f a) - (⨅ a : α, g a)| ≤ B := by
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · obtain ⟨a, ha⟩ := exists_eq_ciInf_of_finite g
    linarith [ciInf_le_of_finite f a, (le_abs_self _).trans (h a)]
  · obtain ⟨a, ha⟩ := exists_eq_ciInf_of_finite f
    linarith [ciInf_le_of_finite g a, (neg_le_abs _).trans (h a)]

private lemma fin_sum_castSucc_sub_succ {T : ℕ} (f : Fin (T + 1) → ℝ) :
    (∑ t : Fin T, (f t.castSucc - f t.succ)) = f 0 - f (Fin.last T) := by
  induction T with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun k : Fin (m + 1) ↦ f k.castSucc)
    simp only [Fin.castSucc_zero] at hprev
    have hsucc : ∀ t : Fin m, (t.castSucc).succ = (t.succ).castSucc := fun _ ↦ rfl
    simp_rw [hsucc]; rw [hprev]
    have hlast : (Fin.last m).succ = Fin.last (m + 1) := rfl
    rw [hlast]; ring

private lemma isBigO_const_div_sqrt {C : ℝ} (hC : 0 ≤ C) :
    (fun n : ℕ ↦ C / Real.sqrt n) =O[Filter.atTop] fun n : ℕ ↦ 1 / Real.sqrt n := by
  refine Asymptotics.IsBigO.of_bound C (Filter.eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩)
  have hsn : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n
  rw [Real.norm_of_nonneg (div_nonneg hC hsn), Real.norm_of_nonneg (div_nonneg zero_le_one hsn),
    div_eq_mul_one_div]

private lemma one_div_natCast_le_one_div_sqrt {n : ℕ} (hn : 0 < n) :
    1 / (n : ℝ) ≤ 1 / Real.sqrt n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsqrt_le : Real.sqrt n ≤ (n : ℝ) :=
    (Real.sqrt_le_sqrt (by nlinarith : (n : ℝ) ≤ (n : ℝ) ^ 2)).trans_eq
      (Real.sqrt_sq (zero_le_one.trans hn1))
  exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (zero_lt_one.trans_le hn1)) hsqrt_le

private lemma one_div_two_mul_natCast_le_sqrt {n : ℕ} (hn : 0 < n) :
    1 / (2 * (n : ℝ)) ≤ 1 / (2 * Real.sqrt n) := by
  have h := one_div_natCast_le_one_div_sqrt hn
  calc 1 / (2 * (n : ℝ)) = (1 / 2 : ℝ) * (1 / (n : ℝ)) := by ring
    _ ≤ (1 / 2 : ℝ) * (1 / Real.sqrt n) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = 1 / (2 * Real.sqrt n) := by ring

/-! ### Nearest-Point Uniform Quantizer on Ambient Space -/

section NearestQuantizer

variable {X : Type*} [Fintype X]

/-- Predicate stating that `Q : (X → ℝ) → (X → ℝ)` maps every ambient vector `z : X → ℝ` to a
nearest point in the uniformly `1 / n`-quantized unit cube `quantizedCube X n` with respect to the
supremum norm. -/
def IsNearestQuantizer (n : ℕ) (Q : (X → ℝ) → (X → ℝ)) : Prop :=
  ∀ z : X → ℝ, Q z ∈ quantizedCube X n ∧ ∀ zHat ∈ quantizedCube X n, ‖z - Q z‖ ≤ ‖z - zHat‖

lemma isNearestQuantizer_def (n : ℕ) (Q : (X → ℝ) → (X → ℝ)) :
    IsNearestQuantizer n Q ↔ ∀ z : X → ℝ, Q z ∈ quantizedCube X n ∧
      ∀ zHat ∈ quantizedCube X n, ‖z - Q z‖ ≤ ‖z - zHat‖ := Iff.rfl

@[simp, grind =]
lemma isNearestQuantizer_iff {n : ℕ} {Q : (X → ℝ) → (X → ℝ)} :
    IsNearestQuantizer n Q ↔ ∀ z : X → ℝ, Q z ∈ quantizedCube X n ∧
      ∀ zHat ∈ quantizedCube X n, ‖z - Q z‖ ≤ ‖z - zHat‖ := Iff.rfl

namespace IsNearestQuantizer

variable {n : ℕ} {Q : (X → ℝ) → (X → ℝ)}

/-- A nearest-point quantizer maps every vector into `quantizedCube X n`. -/
theorem mem_quantizedCube (hQ : IsNearestQuantizer n Q) (z : X → ℝ) :
    Q z ∈ quantizedCube X n := (hQ z).1

/-- A nearest-point quantizer maps every vector into `unitCube X`. -/
theorem mem_unitCube (hQ : IsNearestQuantizer n Q) (z : X → ℝ) :
    Q z ∈ unitCube X := quantizedCube_subset_unitCube (hQ.mem_quantizedCube z)

/-- Minimality of `Q z` among all points `zHat ∈ quantizedCube X n`. -/
theorem norm_sub_le (hQ : IsNearestQuantizer n Q) (z : X → ℝ) {zHat : X → ℝ}
    (hzHat : zHat ∈ quantizedCube X n) : ‖z - Q z‖ ≤ ‖z - zHat‖ := (hQ z).2 zHat hzHat

/-- Sharp `1 / (2 * n)` uniform rounding bound for any nearest-point quantizer over `unitCube X`
(`0 < n`). -/
theorem norm_sub_le_of_mem_unitCube (hn : 0 < n) (hQ : IsNearestQuantizer n Q)
    {z : X → ℝ} (hz : z ∈ unitCube X) : ‖z - Q z‖ ≤ 1 / (2 * (n : ℝ)) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let k : X → ℕ := fun x ↦ min n ⌊(n : ℝ) * z x + 1 / 2⌋₊
  let zHat : X → ℝ := fun x ↦ (k x : ℝ) / (n : ℝ)
  have hzHat : zHat ∈ quantizedCube X n :=
    mem_quantizedCube_iff.mpr fun x ↦ ⟨k x, min_le_left n _, rfl⟩
  refine (hQ.norm_sub_le z hzHat).trans ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun x ↦ ?_)
  have hzx := mem_unitCube_iff.mp hz x
  have hy_nonneg : 0 ≤ (n : ℝ) * z x + 1 / 2 := by have := hzx.1; positivity
  have hfl_le : (⌊(n : ℝ) * z x + 1 / 2⌋₊ : ℝ) ≤ (n : ℝ) * z x + 1 / 2 := Nat.floor_le hy_nonneg
  have hlt_fl : (n : ℝ) * z x + 1 / 2 < (⌊(n : ℝ) * z x + 1 / 2⌋₊ : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hk_cast : (k x : ℝ) = min (n : ℝ) (⌊(n : ℝ) * z x + 1 / 2⌋₊ : ℝ) := by simp [k]
  have hk_upper : (k x : ℝ) ≤ (n : ℝ) * z x + 1 / 2 := hk_cast ▸ (min_le_right _ _).trans hfl_le
  have hk_lower : (n : ℝ) * z x - 1 / 2 ≤ (k x : ℝ) := by
    rw [hk_cast]
    exact le_min (by linarith [mul_le_mul_of_nonneg_left hzx.2 hnR.le]) (by linarith)
  rw [Pi.sub_apply, Real.norm_eq_abs,
    show z x - zHat x = ((n : ℝ) * z x - (k x : ℝ)) / (n : ℝ) by dsimp [zHat]; field_simp,
    abs_div, abs_of_pos hnR]
  have habs : |(n : ℝ) * z x - (k x : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  exact (div_le_div_of_nonneg_right habs hnR.le).trans_eq (by ring)

/-- Uniform `1 / n` quantization bound over `unitCube X` (`0 < n`). -/
theorem norm_sub_le_one_div_of_mem_unitCube (hn : 0 < n) (hQ : IsNearestQuantizer n Q)
    {z : X → ℝ} (hz : z ∈ unitCube X) : ‖z - Q z‖ ≤ 1 / (n : ℝ) :=
  (hQ.norm_sub_le_of_mem_unitCube hn hz).trans <|
    one_div_le_one_div_of_le (Nat.cast_pos.mpr hn) (by linarith)

/-- Sharp `1 / (2 * n)` quantization error bound over `ProbabilityTheory.discreteSimplex X`
(`0 < n`). -/
theorem norm_sub_le_of_mem_discreteSimplex (hn : 0 < n) (hQ : IsNearestQuantizer n Q)
    {z : X → ℝ} (hz : z ∈ ProbabilityTheory.discreteSimplex X) :
    ‖z - Q z‖ ≤ 1 / (2 * (n : ℝ)) :=
  hQ.norm_sub_le_of_mem_unitCube hn (discreteSimplex_subset_unitCube hz)

/-- Uniform `1 / n` quantization error bound $\sup_{z \in \Delta(\mathcal{X})} \|z - Q(z)\|_\infty
\le 1 / n$ matching  (`0 < n`). -/
theorem norm_sub_le_one_div_of_mem_discreteSimplex (hn : 0 < n) (hQ : IsNearestQuantizer n Q)
    {z : X → ℝ} (hz : z ∈ ProbabilityTheory.discreteSimplex X) : ‖z - Q z‖ ≤ 1 / (n : ℝ) :=
  hQ.norm_sub_le_one_div_of_mem_unitCube hn (discreteSimplex_subset_unitCube hz)

/-- Ambient comparison bound: for any ambient vector `w : X → ℝ` (not necessarily in `unitCube X`)
and any reference point `z' ∈ unitCube X`, `‖Q w - z'‖ ≤ 2 * ‖w - z'‖ + 1 / (2 * n)`. -/
theorem norm_apply_sub_le_of_mem_unitCube (hn : 0 < n) (hQ : IsNearestQuantizer n Q)
    (w : X → ℝ) {z' : X → ℝ} (hz' : z' ∈ unitCube X) :
    ‖Q w - z'‖ ≤ 2 * ‖w - z'‖ + 1 / (2 * (n : ℝ)) := by
  have hcomp : ‖w - Q w‖ ≤ ‖w - z'‖ + 1 / (2 * (n : ℝ)) :=
    (hQ.norm_sub_le w (hQ.mem_quantizedCube z')).trans <|
      (norm_sub_le_norm_sub_add_norm_sub w z' (Q z')).trans <|
        add_le_add le_rfl (hQ.norm_sub_le_of_mem_unitCube hn hz')
  calc ‖Q w - z'‖ ≤ ‖Q w - w‖ + ‖w - z'‖ := norm_sub_le_norm_sub_add_norm_sub (Q w) w z'
    _ = ‖w - Q w‖ + ‖w - z'‖ := by rw [norm_sub_rev (Q w) w]
    _ ≤ (‖w - z'‖ + 1 / (2 * (n : ℝ))) + ‖w - z'‖ := add_le_add hcomp le_rfl
    _ = 2 * ‖w - z'‖ + 1 / (2 * (n : ℝ)) := by ring

end IsNearestQuantizer

end NearestQuantizer

/-- Canonical nearest-point uniform quantizer mapping every `z : X → ℝ` to a supremum-norm
minimizer over `quantizedCubeFinset X n`. -/
noncomputable def nearestQuantizer (X : Type*) [Fintype X] (n : ℕ) (z : X → ℝ) : X → ℝ :=
  (Finset.exists_min_image (quantizedCubeFinset X n) (fun zHat ↦ ‖z - zHat‖)
    (quantizedCubeFinset_nonempty X n)).choose

/-- `nearestQuantizer X n` satisfies `IsNearestQuantizer n` for every finite `X` and `n : ℕ`. -/
theorem isNearestQuantizer_nearestQuantizer (X : Type*) [Fintype X] (n : ℕ) :
    IsNearestQuantizer n (nearestQuantizer X n) := fun z ↦ by
  have hspec := (Finset.exists_min_image (quantizedCubeFinset X n) (fun zHat ↦ ‖z - zHat‖)
    (quantizedCubeFinset_nonempty X n)).choose_spec
  exact ⟨mem_quantizedCubeFinset.mp hspec.1,
    fun zHat hzHat ↦ hspec.2 zHat (mem_quantizedCubeFinset.mpr hzHat)⟩

/-- `nearestQuantizer X n z` belongs to `quantizedCube X n`. -/
theorem nearestQuantizer_mem_quantizedCube (X : Type*) [Fintype X] (n : ℕ) (z : X → ℝ) :
    nearestQuantizer X n z ∈ quantizedCube X n :=
  (isNearestQuantizer_nearestQuantizer X n).mem_quantizedCube z

/-- Existence of a nearest-point quantizer into `quantizedCube X n` for every finite `X` and
`n : ℕ`. -/
theorem exists_isNearestQuantizer (X : Type*) [Fintype X] (n : ℕ) :
    ∃ Q : (X → ℝ) → (X → ℝ), IsNearestQuantizer n Q :=
  ⟨nearestQuantizer X n, isNearestQuantizer_nearestQuantizer X n⟩

/-! ### Domain Counterexamples for Unextended Simplex Quantizers -/

/-- Three-state, two-step deterministic model with uniform initial distribution `(1/3, 1/3, 1/3)`
and transitions concentrating mass at state `0`, witnessing that for every `n = 3 * k + 2` and
every nearest-point quantizer `Q`, `hatF 0 (Q initLaw) γ` leaves both `discreteSimplex (Fin 3)`
and `unitCube (Fin 3)`. -/
noncomputable def quantizeDomainCounterexampleModel : MeanFieldModel (Fin 3) Unit Unit 2 where
  step _ _ _ _ _ := 0
  cost _ _ _ _ := 0
  initLaw _ := 1 / 3
  noiseLaw _ := ⟨Measure.dirac (), Measure.dirac.isProbabilityMeasure⟩
  measurableSet_step_eq _ _ _ _ y := by by_cases h : (0 : Fin 3) = y <;> simp [h]
  cost_nonneg _ _ _ _ := le_rfl
  initLaw_nonneg _ := by norm_num
  sum_initLaw := by simp [Finset.sum_const]

/-- `quantizeDomainCounterexampleModel` satisfies `IsMeanFieldLipschitz`. -/
theorem isMeanFieldLipschitz_quantizeDomainCounterexampleModel :
    quantizeDomainCounterexampleModel.IsMeanFieldLipschitz := by
  rw [MeanFieldModel.isMeanFieldLipschitz_def]
  refine ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, ?_, ?_⟩
  · intro t y x u z₁ _ z₂ _
    have htr : quantizeDomainCounterexampleModel.transProb t y x u z₁ =
        quantizeDomainCounterexampleModel.transProb t y x u z₂ := by
      simp [MeanFieldModel.transProb_def, quantizeDomainCounterexampleModel]
    rw [htr, sub_self, abs_zero, one_mul]; exact norm_nonneg _
  · intro t x u z₁ _ z₂ _
    change |(0 : ℝ) - 0| ≤ 1 * ‖z₁ - z₂‖
    simp [norm_nonneg]

/-- Domain counterexample for unextended $Q : \Delta(\mathcal{X}) \to \mathcal{Q}_n$: for every
`k : ℕ`, setting `n := 3 * k + 2`, any nearest-point quantizer
`Q` maps `quantizeDomainCounterexampleModel.initLaw` uniquely to `fun _ ↦ (k + 1) / n`, and the
resulting one-step iterate `hatF 0 (Q initLaw) (fun _ ↦ ())` has coordinate `0` equal to
`1 + 1 / n > 1`, so it belongs neither to `ProbabilityTheory.discreteSimplex (Fin 3)` nor to
`unitCube (Fin 3)`. -/
theorem hatF_nearestQuantizer_notMem_discreteSimplex_counterexample (k : ℕ)
    {Q : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hQ : IsNearestQuantizer (3 * k + 2) Q) :
    let n : ℕ := 3 * k + 2
    let zHat₁ : Fin 3 → ℝ := Q quantizeDomainCounterexampleModel.initLaw
    zHat₁ = (fun _ ↦ ((k : ℝ) + 1) / (n : ℝ)) ∧
      quantizeDomainCounterexampleModel.hatF 0 zHat₁ (fun _ ↦ ()) ∉
        ProbabilityTheory.discreteSimplex (Fin 3) ∧
      quantizeDomainCounterexampleModel.hatF 0 zHat₁ (fun _ ↦ ()) ∉ unitCube (Fin 3) := by
  let n : ℕ := 3 * k + 2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_eq : (n : ℝ) = 3 * (k : ℝ) + 2 := by dsimp [n]; push_cast; ring
  let z₀ : Fin 3 → ℝ := quantizeDomainCounterexampleModel.initLaw
  let zStar : Fin 3 → ℝ := fun _ ↦ ((k : ℝ) + 1) / (n : ℝ)
  have hzStar_mem : zStar ∈ quantizedCube (Fin 3) n :=
    mem_quantizedCube_iff.mpr fun _ ↦ ⟨k + 1, by omega, by simp [zStar]⟩
  have hnorm_star : ‖z₀ - zStar‖ ≤ 1 / (3 * (n : ℝ)) := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro x; rw [Pi.sub_apply, Real.norm_eq_abs]
    have hdiff : z₀ x - zStar x = -1 / (3 * (n : ℝ)) := by
      change (1 / 3 : ℝ) - ((k : ℝ) + 1) / (n : ℝ) = -1 / (3 * (n : ℝ))
      have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
      field_simp; rw [hn_eq]; ring
    rw [hdiff, neg_div, abs_neg, abs_of_pos (by positivity)]
  have hnorm_Q : ‖z₀ - Q z₀‖ ≤ 1 / (3 * (n : ℝ)) :=
    (hQ.norm_sub_le z₀ hzStar_mem).trans hnorm_star
  have hQ_eq : Q z₀ = zStar := by
    ext x
    obtain ⟨m, _, hmx⟩ := mem_quantizedCube_iff.mp (hQ.mem_quantizedCube z₀) x
    have hpi : |z₀ x - Q z₀ x| ≤ ‖z₀ - Q z₀‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (z₀ - Q z₀) x
    have hx_le : |z₀ x - Q z₀ x| ≤ 1 / (3 * (n : ℝ)) := hpi.trans hnorm_Q
    rw [hmx] at hx_le
    change |(1 / 3 : ℝ) - (m : ℝ) / (n : ℝ)| ≤ 1 / (3 * (n : ℝ)) at hx_le
    have h3n_pos : (0 : ℝ) < 3 * (n : ℝ) := by positivity
    have hmul : |(n : ℝ) - 3 * (m : ℝ)| ≤ 1 := by
      have hrew : (1 / 3 : ℝ) - (m : ℝ) / (n : ℝ) =
          ((n : ℝ) - 3 * (m : ℝ)) / (3 * (n : ℝ)) := by
        have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
        field_simp
      rw [hrew, abs_div, abs_of_pos h3n_pos, div_le_div_iff_of_pos_right h3n_pos] at hx_le
      exact hx_le
    rw [hn_eq, abs_le] at hmul
    have hm_gt : k < m := by
      by_contra hle; push Not at hle
      linarith [show (m : ℝ) ≤ k from Nat.cast_le.mpr hle]
    have hm_lt : m < k + 2 := by
      by_contra hge; push Not at hge
      linarith [show (k : ℝ) + 2 ≤ m by exact_mod_cast hge]
    have hmk : m = k + 1 := by omega
    simp [hmx, hmk, zStar, n]
  have hhatF_zero :
      quantizeDomainCounterexampleModel.hatF 0 (Q z₀) (fun _ ↦ ()) 0 = 1 + 1 / (n : ℝ) := by
    rw [hQ_eq, MeanFieldModel.hatF_apply]
    have htr : ∀ x : Fin 3, quantizeDomainCounterexampleModel.transProb 0 0 x () zStar = 1 :=
      fun x ↦ by
        rw [MeanFieldModel.transProb_def]
        have hset : {w : Unit | quantizeDomainCounterexampleModel.step 0 x () w zStar = 0} =
            Set.univ := by ext w; simp [quantizeDomainCounterexampleModel]
        simp [hset]
    simp_rw [htr, mul_one]
    simp only [zStar, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
    field_simp; rw [hn_eq]; ring
  have hnot_cube : quantizeDomainCounterexampleModel.hatF 0 (Q z₀) (fun _ ↦ ()) ∉
      unitCube (Fin 3) := fun hmem ↦ by
    have hle := (mem_unitCube_iff.mp hmem 0).2
    rw [hhatF_zero] at hle
    linarith [div_pos zero_lt_one hn_pos]
  exact ⟨hQ_eq, fun hmem ↦ hnot_cube (discreteSimplex_subset_unitCube hmem), hnot_cube⟩

/-- Outside `unitCube`, the `1 / n` rounding bound fails for every nearest-point quantizer: for
every `n ≥ 2` and every `Q` satisfying `IsNearestQuantizer n Q` on `Fin 3`, the off-cube vector
`w = fun _ ↦ 2` satisfies `1 / n < ‖w - Q w‖`. -/
theorem norm_sub_nearestQuantizer_gt_one_div_off_unitCube {n : ℕ} (hn : 2 ≤ n)
    {Q : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hQ : IsNearestQuantizer n Q) :
    let w : Fin 3 → ℝ := fun _ ↦ 2
    1 / (n : ℝ) < ‖w - Q w‖ := by
  let w : Fin 3 → ℝ := fun _ ↦ 2
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlt1 : 1 / (n : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hQw : Q w 0 ≤ 1 := (mem_unitCube_iff.mp (hQ.mem_unitCube w) 0).2
  have hcoord : |w 0 - Q w 0| ≤ ‖w - Q w‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (w - Q w) 0
  have h1le : (1 : ℝ) ≤ |w 0 - Q w 0| :=
    (by dsimp [w]; linarith : (1 : ℝ) ≤ w 0 - Q w 0).trans (le_abs_self _)
  linarith

/-! ### Quantized Mean-Field Dynamic Program and Selector Synthesis -/

section QuantizedDP

variable {X U W : Type*} [Fintype X] [Fintype U] [MeasurableSpace W] {T : ℕ}

/-- Quantized deterministic mean-field value function $\hat{V}^Q_k(\hat{z})$ defined by backward
dynamic programming with quantized state transition $Q \circ \hat{f}_t$ from terminal value
$\hat{V}^Q_{T+1}(\hat{z}) = 0$ (`\eqref{eq:value-function-Vz-cor}`). -/
noncomputable def MeanFieldModel.hatVQ (M : MeanFieldModel X U W T)
    (Q : (X → ℝ) → (X → ℝ)) : Fin (T + 1) → (X → ℝ) → ℝ :=
  Fin.reverseInduction (fun _ ↦ 0)
    (fun t Vnext zHat ↦ ⨅ γ : X → U, (M.hatC t zHat γ + Vnext (Q (M.hatF t zHat γ))))

lemma MeanFieldModel.hatVQ_def (M : MeanFieldModel X U W T) (Q : (X → ℝ) → (X → ℝ)) :
    M.hatVQ Q = Fin.reverseInduction (fun _ ↦ 0)
      (fun t Vnext zHat ↦ ⨅ γ : X → U, (M.hatC t zHat γ + Vnext (Q (M.hatF t zHat γ)))) := rfl

@[simp, grind =] theorem MeanFieldModel.hatVQ_last (M : MeanFieldModel X U W T)
    (Q : (X → ℝ) → (X → ℝ)) (zHat : X → ℝ) : M.hatVQ Q (Fin.last T) zHat = 0 := by
  simp [MeanFieldModel.hatVQ]

@[simp, grind =] theorem MeanFieldModel.hatVQ_castSucc (M : MeanFieldModel X U W T)
    (Q : (X → ℝ) → (X → ℝ)) (t : Fin T) (zHat : X → ℝ) :
    M.hatVQ Q t.castSucc zHat =
      ⨅ γ : X → U, (M.hatC t zHat γ + M.hatVQ Q t.succ (Q (M.hatF t zHat γ))) := by
  simp [MeanFieldModel.hatVQ]

/-- Bellman sub-optimality inequality for `M.hatVQ Q` at step `t` and local policy `γ : X → U`. -/
theorem MeanFieldModel.hatVQ_castSucc_le (M : MeanFieldModel X U W T) (Q : (X → ℝ) → (X → ℝ))
    (t : Fin T) (zHat : X → ℝ) (γ : X → U) :
    M.hatVQ Q t.castSucc zHat ≤ M.hatC t zHat γ + M.hatVQ Q t.succ (Q (M.hatF t zHat γ)) := by
  rw [M.hatVQ_castSucc]; exact ciInf_le_of_finite _ γ

/-- Under `IsNearestQuantizer n Q`, `M.hatVQ Q k zHat` is nonnegative for `zHat ∈ unitCube X`. -/
theorem MeanFieldModel.hatVQ_nonneg (M : MeanFieldModel X U W T) [Nonempty U]
    {n : ℕ} {Q : (X → ℝ) → (X → ℝ)} (hQ : IsNearestQuantizer n Q)
    (k : Fin (T + 1)) {zHat : X → ℝ} (hzHat : zHat ∈ unitCube X) : 0 ≤ M.hatVQ Q k zHat := by
  induction k using Fin.reverseInduction generalizing zHat with
  | last => simp
  | cast t ih =>
    rw [M.hatVQ_castSucc]
    exact le_ciInf fun γ ↦ add_nonneg (M.hatC_nonneg t hzHat γ) (ih (hQ.mem_unitCube _))

/-- Predicate stating that local policy `γ : X → U` attains the minimum in the quantized Bellman
equation `\eqref{eq:value-function-Vz-cor}` at `(t, zHat)`. -/
def MeanFieldModel.IsHatVQArgmin (M : MeanFieldModel X U W T) (Q : (X → ℝ) → (X → ℝ))
    (t : Fin T) (zHat : X → ℝ) (γ : X → U) : Prop :=
  M.hatC t zHat γ + M.hatVQ Q t.succ (Q (M.hatF t zHat γ)) = M.hatVQ Q t.castSucc zHat

lemma MeanFieldModel.isHatVQArgmin_def (M : MeanFieldModel X U W T) (Q : (X → ℝ) → (X → ℝ))
    (t : Fin T) (zHat : X → ℝ) (γ : X → U) :
    M.IsHatVQArgmin Q t zHat γ ↔ M.hatC t zHat γ + M.hatVQ Q t.succ (Q (M.hatF t zHat γ)) =
      M.hatVQ Q t.castSucc zHat := Iff.rfl

/-- Characterization of `M.IsHatVQArgmin Q t zHat γ` via pairwise optimality over `γ' : X → U`. -/
theorem MeanFieldModel.isHatVQArgmin_iff_forall_le (M : MeanFieldModel X U W T)
    (Q : (X → ℝ) → (X → ℝ)) (t : Fin T) (zHat : X → ℝ) (γ : X → U) :
    M.IsHatVQArgmin Q t zHat γ ↔ ∀ γ' : X → U,
      M.hatC t zHat γ + M.hatVQ Q t.succ (Q (M.hatF t zHat γ)) ≤
        M.hatC t zHat γ' + M.hatVQ Q t.succ (Q (M.hatF t zHat γ')) := by
  let _ : Nonempty (X → U) := ⟨γ⟩
  rw [M.isHatVQArgmin_def]
  refine ⟨fun h γ' ↦ h ▸ M.hatVQ_castSucc_le Q t zHat γ',
    fun h ↦ le_antisymm ?_ (M.hatVQ_castSucc_le Q t zHat γ)⟩
  rw [M.hatVQ_castSucc]; exact le_ciInf h

/-- Existence of a minimizing local policy in the quantized Bellman equation when `Nonempty U`. -/
theorem MeanFieldModel.exists_isHatVQArgmin (M : MeanFieldModel X U W T) [Nonempty U]
    (Q : (X → ℝ) → (X → ℝ)) (t : Fin T) (zHat : X → ℝ) :
    ∃ γ : X → U, M.IsHatVQArgmin Q t zHat γ := by
  simp only [MeanFieldModel.isHatVQArgmin_def, MeanFieldModel.hatVQ_castSucc]
  exact exists_eq_ciInf_of_finite _

/-- Chosen quantized Bellman minimizer $\psi^Q_t(\hat{z})$ (`\eqref{eq:value-function-Vz-cor}`). -/
noncomputable def MeanFieldModel.optQuantPolicy (M : MeanFieldModel X U W T) [Nonempty U]
    (Q : (X → ℝ) → (X → ℝ)) (t : Fin T) (zHat : X → ℝ) : X → U :=
  (M.exists_isHatVQArgmin Q t zHat).choose

/-- `M.optQuantPolicy Q t zHat` attains `M.IsHatVQArgmin Q t zHat`. -/
theorem MeanFieldModel.isHatVQArgmin_optQuantPolicy (M : MeanFieldModel X U W T) [Nonempty U]
    (Q : (X → ℝ) → (X → ℝ)) (t : Fin T) (zHat : X → ℝ) :
    M.IsHatVQArgmin Q t zHat (M.optQuantPolicy Q t zHat) :=
  (M.exists_isHatVQArgmin Q t zHat).choose_spec

/-- Quantized deterministic mean-field trajectory $\hat{z}_0 = Q(\mathbb{P}(x_1))$,
$\hat{z}_{t+1} = Q(\hat{f}_t(\hat{z}_t, \gamma_t))$. -/
noncomputable def MeanFieldModel.quantMeanFieldPath (M : MeanFieldModel X U W T)
    (Q : (X → ℝ) → (X → ℝ)) (γ : DecentralizedStrategy X U T) : Fin (T + 1) → X → ℝ :=
  Fin.induction (Q M.initLaw) fun t zHat ↦ Q (M.hatF t zHat (γ t))

lemma MeanFieldModel.quantMeanFieldPath_def (M : MeanFieldModel X U W T)
    (Q : (X → ℝ) → (X → ℝ)) (γ : DecentralizedStrategy X U T) :
    M.quantMeanFieldPath Q γ =
      Fin.induction (Q M.initLaw) fun t zHat ↦ Q (M.hatF t zHat (γ t)) := rfl

@[simp, grind =] theorem MeanFieldModel.quantMeanFieldPath_zero (M : MeanFieldModel X U W T)
    (Q : (X → ℝ) → (X → ℝ)) (γ : DecentralizedStrategy X U T) :
    M.quantMeanFieldPath Q γ 0 = Q M.initLaw := by simp [MeanFieldModel.quantMeanFieldPath]

@[simp, grind =] theorem MeanFieldModel.quantMeanFieldPath_succ (M : MeanFieldModel X U W T)
    (Q : (X → ℝ) → (X → ℝ)) (γ : DecentralizedStrategy X U T) (t : Fin T) :
    M.quantMeanFieldPath Q γ t.succ =
      Q (M.hatF t (M.quantMeanFieldPath Q γ t.castSucc) (γ t)) := by
  simp [MeanFieldModel.quantMeanFieldPath]

/-- Under `IsNearestQuantizer n Q`, `M.quantMeanFieldPath Q γ k ∈ quantizedCube X n`. -/
theorem MeanFieldModel.quantMeanFieldPath_mem_quantizedCube (M : MeanFieldModel X U W T)
    {n : ℕ} {Q : (X → ℝ) → (X → ℝ)} (hQ : IsNearestQuantizer n Q)
    (γ : DecentralizedStrategy X U T) (k : Fin (T + 1)) :
    M.quantMeanFieldPath Q γ k ∈ quantizedCube X n := by
  cases k using Fin.cases with
  | zero => simpa using hQ.mem_quantizedCube M.initLaw
  | succ t => simpa using hQ.mem_quantizedCube _

/-- Under `IsNearestQuantizer n Q`, `M.quantMeanFieldPath Q γ k ∈ unitCube X`. -/
theorem MeanFieldModel.quantMeanFieldPath_mem_unitCube (M : MeanFieldModel X U W T)
    {n : ℕ} {Q : (X → ℝ) → (X → ℝ)} (hQ : IsNearestQuantizer n Q)
    (γ : DecentralizedStrategy X U T) (k : Fin (T + 1)) :
    M.quantMeanFieldPath Q γ k ∈ unitCube X :=
  quantizedCube_subset_unitCube (M.quantMeanFieldPath_mem_quantizedCube hQ γ k)

/-- Dynamic programming lower bound for `M.hatVQ Q` along `M.quantMeanFieldPath Q γ`. -/
theorem MeanFieldModel.hatVQ_zero_le_sum_hatC (M : MeanFieldModel X U W T)
    (Q : (X → ℝ) → (X → ℝ)) (γ : DecentralizedStrategy X U T) :
    M.hatVQ Q 0 (Q M.initLaw) ≤
      ∑ t : Fin T, M.hatC t (M.quantMeanFieldPath Q γ t.castSucc) (γ t) := by
  let f : Fin (T + 1) → ℝ := fun k ↦ M.hatVQ Q k (M.quantMeanFieldPath Q γ k)
  have hs := fin_sum_castSucc_sub_succ f
  simp only [f, M.quantMeanFieldPath_zero, M.hatVQ_last, sub_zero] at hs
  rw [← hs]; refine Finset.sum_le_sum fun t _ ↦ ?_
  have hle := M.hatVQ_castSucc_le Q t (M.quantMeanFieldPath Q γ t.castSucc) (γ t)
  rw [M.quantMeanFieldPath_succ]; linarith

/-- Dynamic programming verification identity for `M.hatVQ Q`: if `γ t` attains `M.IsHatVQArgmin Q`
along `M.quantMeanFieldPath Q γ` at every step `t`, then `M.hatVQ Q 0 (Q M.initLaw)` equals the
cumulative cost along the quantized path. -/
theorem MeanFieldModel.hatVQ_zero_eq_sum_hatC (M : MeanFieldModel X U W T)
    (Q : (X → ℝ) → (X → ℝ)) {γ : DecentralizedStrategy X U T}
    (hOpt : ∀ t : Fin T, M.IsHatVQArgmin Q t (M.quantMeanFieldPath Q γ t.castSucc) (γ t)) :
    M.hatVQ Q 0 (Q M.initLaw) =
      ∑ t : Fin T, M.hatC t (M.quantMeanFieldPath Q γ t.castSucc) (γ t) := by
  let f : Fin (T + 1) → ℝ := fun k ↦ M.hatVQ Q k (M.quantMeanFieldPath Q γ k)
  have hs := fin_sum_castSucc_sub_succ f
  simp only [f, M.quantMeanFieldPath_zero, M.hatVQ_last, sub_zero] at hs
  rw [← hs]; refine Finset.sum_congr rfl fun t _ ↦ ?_
  have heq := (M.isHatVQArgmin_def Q t (M.quantMeanFieldPath Q γ t.castSucc) (γ t)).mp (hOpt t)
  rw [M.quantMeanFieldPath_succ]; linarith

/-- Offline quantized mean-field trajectory $\hat{z}_0 = Q(\mathbb{P}(x_1))$,
$\hat{z}_{t+1} = Q(\hat{f}_t(\hat{z}_t, \psi_t(\hat{z}_t)))$ induced by selector `ψ`. -/
noncomputable def MeanFieldModel.quantMeanFieldFromSelector (M : MeanFieldModel X U W T)
    (Q : (X → ℝ) → (X → ℝ)) (ψ : Fin T → (X → ℝ) → (X → U)) : Fin (T + 1) → X → ℝ :=
  Fin.induction (Q M.initLaw) fun t zHat ↦ Q (M.hatF t zHat (ψ t zHat))

lemma MeanFieldModel.quantMeanFieldFromSelector_def (M : MeanFieldModel X U W T)
    (Q : (X → ℝ) → (X → ℝ)) (ψ : Fin T → (X → ℝ) → (X → U)) :
    M.quantMeanFieldFromSelector Q ψ =
      Fin.induction (Q M.initLaw) fun t zHat ↦ Q (M.hatF t zHat (ψ t zHat)) := rfl

@[simp, grind =]
theorem MeanFieldModel.quantMeanFieldFromSelector_zero (M : MeanFieldModel X U W T)
    (Q : (X → ℝ) → (X → ℝ)) (ψ : Fin T → (X → ℝ) → (X → U)) :
    M.quantMeanFieldFromSelector Q ψ 0 = Q M.initLaw := by
  simp [MeanFieldModel.quantMeanFieldFromSelector]

@[simp, grind =]
theorem MeanFieldModel.quantMeanFieldFromSelector_succ (M : MeanFieldModel X U W T)
    (Q : (X → ℝ) → (X → ℝ)) (ψ : Fin T → (X → ℝ) → (X → U)) (t : Fin T) :
    M.quantMeanFieldFromSelector Q ψ t.succ =
      Q (M.hatF t (M.quantMeanFieldFromSelector Q ψ t.castSucc)
        (ψ t (M.quantMeanFieldFromSelector Q ψ t.castSucc))) := by
  simp [MeanFieldModel.quantMeanFieldFromSelector]

/-- Under `IsNearestQuantizer n Q`, `M.quantMeanFieldFromSelector Q ψ k` belongs to
`quantizedCube X n` at every step `k : Fin (T + 1)`. -/
theorem MeanFieldModel.quantMeanFieldFromSelector_mem_quantizedCube
    (M : MeanFieldModel X U W T) {n : ℕ} {Q : (X → ℝ) → (X → ℝ)} (hQ : IsNearestQuantizer n Q)
    (ψ : Fin T → (X → ℝ) → (X → U)) (k : Fin (T + 1)) :
    M.quantMeanFieldFromSelector Q ψ k ∈ quantizedCube X n := by
  cases k using Fin.cases with
  | zero => simpa using hQ.mem_quantizedCube M.initLaw
  | succ t => simpa using hQ.mem_quantizedCube _

/-- Offline fully decentralized quantized strategy $g_t(x) = \psi_t(\hat{z}_t)(x)$ synthesized from
quantizer `Q` and policy selector `ψ`. -/
noncomputable def MeanFieldModel.quantStrategyFromSelector (M : MeanFieldModel X U W T)
    (Q : (X → ℝ) → (X → ℝ)) (ψ : Fin T → (X → ℝ) → (X → U)) : DecentralizedStrategy X U T :=
  fun t x ↦ ψ t (M.quantMeanFieldFromSelector Q ψ t.castSucc) x

lemma MeanFieldModel.quantStrategyFromSelector_def (M : MeanFieldModel X U W T)
    (Q : (X → ℝ) → (X → ℝ)) (ψ : Fin T → (X → ℝ) → (X → U)) :
    M.quantStrategyFromSelector Q ψ =
      fun t x ↦ ψ t (M.quantMeanFieldFromSelector Q ψ t.castSucc) x := rfl

@[simp, grind =]
lemma MeanFieldModel.quantStrategyFromSelector_apply (M : MeanFieldModel X U W T)
    (Q : (X → ℝ) → (X → ℝ)) (ψ : Fin T → (X → ℝ) → (X → U)) (t : Fin T) (x : X) :
    M.quantStrategyFromSelector Q ψ t x =
      ψ t (M.quantMeanFieldFromSelector Q ψ t.castSucc) x := rfl

/-- The quantized trajectory induced by `M.quantStrategyFromSelector Q ψ` equals
`M.quantMeanFieldFromSelector Q ψ`. -/
@[simp]
theorem MeanFieldModel.quantMeanFieldPath_quantStrategyFromSelector (M : MeanFieldModel X U W T)
    (Q : (X → ℝ) → (X → ℝ)) (ψ : Fin T → (X → ℝ) → (X → U)) :
    M.quantMeanFieldPath Q (M.quantStrategyFromSelector Q ψ) =
      M.quantMeanFieldFromSelector Q ψ := by
  funext k; induction k using Fin.induction with
  | zero => simp
  | succ t ih =>
    rw [M.quantMeanFieldPath_succ, M.quantMeanFieldFromSelector_succ, ih,
      M.quantStrategyFromSelector_def]

/-- Whenever `Q` is a nearest-point quantizer and `ψ` minimizes `M.hatVQ Q` on `quantizedCube X n`,
`M.quantStrategyFromSelector Q ψ` attains `M.IsHatVQArgmin Q` along its quantized trajectory. -/
theorem MeanFieldModel.isHatVQArgmin_quantStrategyFromSelector (M : MeanFieldModel X U W T)
    {n : ℕ} {Q : (X → ℝ) → (X → ℝ)} (hQ : IsNearestQuantizer n Q)
    {ψ : Fin T → (X → ℝ) → (X → U)}
    (hψ : ∀ (t : Fin T), ∀ zHat ∈ quantizedCube X n, M.IsHatVQArgmin Q t zHat (ψ t zHat))
    (t : Fin T) :
    M.IsHatVQArgmin Q t (M.quantMeanFieldPath Q (M.quantStrategyFromSelector Q ψ) t.castSucc)
      (M.quantStrategyFromSelector Q ψ t) := by
  rw [M.quantMeanFieldPath_quantStrategyFromSelector, M.quantStrategyFromSelector_def]
  exact hψ t _ (M.quantMeanFieldFromSelector_mem_quantizedCube hQ ψ t.castSucc)

/-- Canonical offline quantized certainty-equivalence strategy synthesized from
`M.optQuantPolicy Q`. -/
noncomputable def MeanFieldModel.quantCertaintyEquivStrategy (M : MeanFieldModel X U W T)
    [Nonempty U] (Q : (X → ℝ) → (X → ℝ)) : DecentralizedStrategy X U T :=
  M.quantStrategyFromSelector Q (M.optQuantPolicy Q)

lemma MeanFieldModel.quantCertaintyEquivStrategy_def (M : MeanFieldModel X U W T)
    [Nonempty U] (Q : (X → ℝ) → (X → ℝ)) :
    M.quantCertaintyEquivStrategy Q = M.quantStrategyFromSelector Q (M.optQuantPolicy Q) := rfl

@[simp, grind =]
lemma MeanFieldModel.quantCertaintyEquivStrategy_apply (M : MeanFieldModel X U W T)
    [Nonempty U] (Q : (X → ℝ) → (X → ℝ)) (t : Fin T) (x : X) :
    M.quantCertaintyEquivStrategy Q t x =
      M.optQuantPolicy Q t (M.quantMeanFieldFromSelector Q (M.optQuantPolicy Q) t.castSucc) x := rfl

/-- Under `IsNearestQuantizer n Q`, `M.quantCertaintyEquivStrategy Q` attains `M.IsHatVQArgmin Q`
along its quantized trajectory at every step `t`. -/
theorem MeanFieldModel.isHatVQArgmin_quantCertaintyEquivStrategy (M : MeanFieldModel X U W T)
    [Nonempty U] {n : ℕ} {Q : (X → ℝ) → (X → ℝ)} (hQ : IsNearestQuantizer n Q) (t : Fin T) :
    M.IsHatVQArgmin Q t (M.quantMeanFieldPath Q (M.quantCertaintyEquivStrategy Q) t.castSucc)
      (M.quantCertaintyEquivStrategy Q t) :=
  M.isHatVQArgmin_quantStrategyFromSelector hQ
    (fun s zHat _ ↦ M.isHatVQArgmin_optQuantPolicy Q s zHat) t

end QuantizedDP

/-! ### Value-Function Quantization Error, Trajectory Concentration, and Repaired Corollary -/

section QuantizedOptimality

variable {X U W : Type*} [Fintype X] [Fintype U] [MeasurableSpace W] {T : ℕ}

/-- Backward-induction `O(1 / n)` approximation bound between the quantized dynamic programming
value function `M.hatVQ Q` on `quantizedCube X n` and the unquantized deterministic value function
`M.hatV` on `ProbabilityTheory.discreteSimplex X`. -/
theorem MeanFieldModel.exists_abs_hatVQ_sub_hatV_le
    (M : MeanFieldModel X U W T) [Nonempty U] (hLip : M.IsMeanFieldLipschitz) :
    ∃ L D : Fin (T + 1) → ℝ,
      (∀ k, 0 < L k) ∧ (∀ k, 0 ≤ D k) ∧
      ∀ {n : ℕ}, 0 < n → ∀ {Q : (X → ℝ) → (X → ℝ)}, IsNearestQuantizer n Q →
        ∀ (k : Fin (T + 1)),
          ∀ zHat ∈ quantizedCube X n,
          ∀ z ∈ ProbabilityTheory.discreteSimplex X,
            |M.hatVQ Q k zHat - M.hatV k z| ≤ L k * ‖zHat - z‖ + D k / (n : ℝ) := by
  let L : Fin (T + 1) → ℝ := Fin.reverseInduction (motive := fun _ ↦ ℝ) 1
    (fun t Lt1 ↦ M.hatCLipConst hLip t + 2 * Lt1 * M.hatFLipConst hLip t)
  let D : Fin (T + 1) → ℝ := Fin.reverseInduction (motive := fun _ ↦ ℝ) 0
    (fun t Dt1 ↦ Dt1 + L t.succ / 2)
  have hL_last : L (Fin.last T) = 1 := by simp [L]
  have hL_cast : ∀ t : Fin T,
      L t.castSucc = M.hatCLipConst hLip t + 2 * L t.succ * M.hatFLipConst hLip t := fun t ↦ by
    simp [L]
  have hD_last : D (Fin.last T) = 0 := by simp [D]
  have hD_cast : ∀ t : Fin T, D t.castSucc = D t.succ + L t.succ / 2 := fun t ↦ by simp [D]
  have hL_pos : ∀ k : Fin (T + 1), 0 < L k := fun k ↦ by
    induction k using Fin.reverseInduction with
    | last => rw [hL_last]; exact zero_lt_one
    | cast t ih =>
      rw [hL_cast]
      have := M.hatCLipConst_pos hLip t; have := M.hatFLipConst_pos hLip t; positivity
  have hD_nonneg : ∀ k : Fin (T + 1), 0 ≤ D k := fun k ↦ by
    induction k using Fin.reverseInduction with
    | last => rw [hD_last]
    | cast t ih => rw [hD_cast]; have := (hL_pos t.succ).le; positivity
  refine ⟨L, D, hL_pos, hD_nonneg, fun {n} hn {Q} hQ k ↦ ?_⟩
  induction k using Fin.reverseInduction with
  | last =>
    intro zHat _ z _
    rw [M.hatVQ_last, M.hatV_last, sub_self, abs_zero, hL_last, hD_last, one_mul, zero_div,
      add_zero]
    exact norm_nonneg _
  | cast t ih =>
    intro zHat hzHat z hz
    rw [M.hatVQ_castSucc, M.hatV_castSucc, hL_cast, hD_cast]
    refine abs_ciInf_sub_ciInf_le _ _ fun γ ↦ ?_
    have hzHat_cube : zHat ∈ unitCube X := quantizedCube_subset_unitCube hzHat
    have hz_cube : z ∈ unitCube X := discreteSimplex_subset_unitCube hz
    have hc := M.abs_hatC_sub_le hLip t γ hzHat_cube hz_cube
    let w : X → ℝ := M.hatF t zHat γ
    let z' : X → ℝ := M.hatF t z γ
    have hz' : z' ∈ ProbabilityTheory.discreteSimplex X := M.hatF_mem_discreteSimplex t hz γ
    have hstep_V := ih (Q w) (hQ.mem_quantizedCube w) z' hz'
    have hQw : ‖Q w - z'‖ ≤ 2 * (M.hatFLipConst hLip t * ‖zHat - z‖) + 1 / (2 * (n : ℝ)) :=
      (hQ.norm_apply_sub_le_of_mem_unitCube hn w (discreteSimplex_subset_unitCube hz')).trans <|
        add_le_add (mul_le_mul_of_nonneg_left
          (M.norm_hatF_sub_le hLip t γ hzHat_cube hz_cube) zero_le_two) le_rfl
    have hLt : 0 ≤ L t.succ := (hL_pos t.succ).le
    calc |(M.hatC t zHat γ + M.hatVQ Q t.succ (Q w)) - (M.hatC t z γ + M.hatV t.succ z')|
        ≤ |M.hatC t zHat γ - M.hatC t z γ| + |M.hatVQ Q t.succ (Q w) - M.hatV t.succ z'| := by
          rw [show (M.hatC t zHat γ + M.hatVQ Q t.succ (Q w)) -
              (M.hatC t z γ + M.hatV t.succ z') = (M.hatC t zHat γ - M.hatC t z γ) +
              (M.hatVQ Q t.succ (Q w) - M.hatV t.succ z') by ring]
          exact abs_add_le _ _
      _ ≤ M.hatCLipConst hLip t * ‖zHat - z‖ +
            (L t.succ * ‖Q w - z'‖ + D t.succ / (n : ℝ)) := add_le_add hc hstep_V
      _ ≤ M.hatCLipConst hLip t * ‖zHat - z‖ +
            (L t.succ * (2 * (M.hatFLipConst hLip t * ‖zHat - z‖) + 1 / (2 * (n : ℝ))) +
              D t.succ / (n : ℝ)) := by gcongr
      _ = (M.hatCLipConst hLip t + 2 * L t.succ * M.hatFLipConst hLip t) * ‖zHat - z‖ +
            (D t.succ + L t.succ / 2) / (n : ℝ) := by simp only [div_eq_mul_inv, mul_inv]; ring

/-- Positive `1 / n` rate constant bounding the initial value quantization error
`|M.hatVQ Q 0 (Q M.initLaw) - M.hatV 0 M.initLaw|` under `M.IsMeanFieldLipschitz`. -/
noncomputable def MeanFieldModel.quantValueGapConst (M : MeanFieldModel X U W T) [Nonempty U]
    (hLip : M.IsMeanFieldLipschitz) : ℝ :=
  (M.exists_abs_hatVQ_sub_hatV_le hLip).choose 0 / 2 +
    (M.exists_abs_hatVQ_sub_hatV_le hLip).choose_spec.choose 0

lemma MeanFieldModel.quantValueGapConst_def (M : MeanFieldModel X U W T) [Nonempty U]
    (hLip : M.IsMeanFieldLipschitz) :
    M.quantValueGapConst hLip = (M.exists_abs_hatVQ_sub_hatV_le hLip).choose 0 / 2 +
      (M.exists_abs_hatVQ_sub_hatV_le hLip).choose_spec.choose 0 := rfl

/-- `M.quantValueGapConst hLip` is strictly positive. -/
theorem MeanFieldModel.quantValueGapConst_pos (M : MeanFieldModel X U W T) [Nonempty U]
    (hLip : M.IsMeanFieldLipschitz) : 0 < M.quantValueGapConst hLip := by
  rw [M.quantValueGapConst_def]
  have hspec := (M.exists_abs_hatVQ_sub_hatV_le hLip).choose_spec.choose_spec
  have := hspec.1 0; have := hspec.2.1 0; positivity

/-- Sharp `O(1 / n)` bound between the initial quantized value `M.hatVQ Q 0 (Q M.initLaw)` and the
deterministic initial value `M.hatV 0 M.initLaw` (`0 < n`). -/
theorem MeanFieldModel.abs_hatVQ_zero_sub_hatV_zero_le (M : MeanFieldModel X U W T) [Nonempty U]
    (hLip : M.IsMeanFieldLipschitz) {n : ℕ} (hn : 0 < n)
    {Q : (X → ℝ) → (X → ℝ)} (hQ : IsNearestQuantizer n Q) :
    |M.hatVQ Q 0 (Q M.initLaw) - M.hatV 0 M.initLaw| ≤
      M.quantValueGapConst hLip / (n : ℝ) := by
  let L₀ := (M.exists_abs_hatVQ_sub_hatV_le hLip).choose 0
  let D₀ := (M.exists_abs_hatVQ_sub_hatV_le hLip).choose_spec.choose 0
  let hspec := (M.exists_abs_hatVQ_sub_hatV_le hLip).choose_spec.choose_spec
  have hbd : |M.hatVQ Q 0 (Q M.initLaw) - M.hatV 0 M.initLaw| ≤
      L₀ * ‖Q M.initLaw - M.initLaw‖ + D₀ / (n : ℝ) :=
    hspec.2.2 hn hQ 0 (Q M.initLaw) (hQ.mem_quantizedCube M.initLaw) M.initLaw
      M.initLaw_mem_discreteSimplex
  have hinit_round : ‖Q M.initLaw - M.initLaw‖ ≤ 1 / (2 * (n : ℝ)) := by
    rw [norm_sub_rev]; exact hQ.norm_sub_le_of_mem_unitCube hn M.initLaw_mem_unitCube
  have hL0 : 0 ≤ L₀ := (hspec.1 0).le
  calc |M.hatVQ Q 0 (Q M.initLaw) - M.hatV 0 M.initLaw|
      ≤ L₀ * ‖Q M.initLaw - M.initLaw‖ + D₀ / (n : ℝ) := hbd
    _ ≤ L₀ * (1 / (2 * (n : ℝ))) + D₀ / (n : ℝ) := by gcongr
    _ = M.quantValueGapConst hLip / (n : ℝ) := by
        rw [M.quantValueGapConst_def]; dsimp only [L₀, D₀]
        simp only [div_eq_mul_inv, mul_inv]; ring

/-- Forward-recursively defined `1 / √n` concentration constant bounding
$\mathbb{E}[\|\hat{m}_k - \hat{z}_k\|_\infty]$ between the empirical mean-field trajectory and the
quantized trajectory `M.quantMeanFieldPath Q γ`. -/
noncomputable def MeanFieldModel.quantTrajGapConst (M : MeanFieldModel X U W T)
    (hLip : M.IsMeanFieldLipschitz) : Fin (T + 1) → ℝ :=
  Fin.induction ((Fintype.card X : ℝ) / 2 + 1 / 2)
    (fun t Ct ↦ 2 * M.hatFLipConst hLip t * Ct + (Fintype.card X : ℝ) / 2 + 1 / 2)

lemma MeanFieldModel.quantTrajGapConst_def (M : MeanFieldModel X U W T)
    (hLip : M.IsMeanFieldLipschitz) :
    M.quantTrajGapConst hLip = Fin.induction ((Fintype.card X : ℝ) / 2 + 1 / 2)
      (fun t Ct ↦ 2 * M.hatFLipConst hLip t * Ct + (Fintype.card X : ℝ) / 2 + 1 / 2) := rfl

@[simp] theorem MeanFieldModel.quantTrajGapConst_zero (M : MeanFieldModel X U W T)
    (hLip : M.IsMeanFieldLipschitz) :
    M.quantTrajGapConst hLip 0 = (Fintype.card X : ℝ) / 2 + 1 / 2 := by
  simp [MeanFieldModel.quantTrajGapConst]

@[simp] theorem MeanFieldModel.quantTrajGapConst_succ (M : MeanFieldModel X U W T)
    (hLip : M.IsMeanFieldLipschitz) (t : Fin T) :
    M.quantTrajGapConst hLip t.succ =
      2 * M.hatFLipConst hLip t * M.quantTrajGapConst hLip t.castSucc +
        (Fintype.card X : ℝ) / 2 + 1 / 2 := by simp [MeanFieldModel.quantTrajGapConst]

/-- `M.quantTrajGapConst hLip k` is strictly positive for every `k : Fin (T + 1)`. -/
theorem MeanFieldModel.quantTrajGapConst_pos (M : MeanFieldModel X U W T)
    (hLip : M.IsMeanFieldLipschitz) (k : Fin (T + 1)) : 0 < M.quantTrajGapConst hLip k := by
  induction k using Fin.induction with
  | zero => rw [M.quantTrajGapConst_zero]; positivity
  | succ t ih => rw [M.quantTrajGapConst_succ]; have := M.hatFLipConst_pos hLip t; positivity

namespace MeanFieldModel.IsPopulationRealization

private lemma sum_measureReal_mfsStatePath_eq_one
    {M : MeanFieldModel X U W T} {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {xInit : Ω → Fin n → X} {noise : Fin T → Ω → Fin n → W}
    (hReal : M.IsPopulationRealization n P xInit noise) (g : MFSStrategy X U T) (k : Fin (T + 1)) :
    ∑ xs : Fin n → X, P.real {ω | M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) k = xs} = 1 := by
  have _ : IsProbabilityMeasure P := hReal.isProbabilityMeasure
  simpa only [mul_one, integral_const, probReal_univ, smul_eq_mul] using
    (hReal.integral_comp_mfsStatePath_eq g k (fun _ ↦ (1 : ℝ))).symm

/-- Forward quantized-trajectory concentration bound: under any nearest-point quantizer `Q`
(`0 < n`), any decentralized strategy `γ`, and any population realization `hReal`, the expected
supremum-norm deviation between `M.decentralizedMeanFieldPath γ` and `M.quantMeanFieldPath Q γ` at
step `k` is at most `M.quantTrajGapConst hLip k / √n`. -/
theorem integral_norm_decentralizedMeanFieldPath_sub_quantMeanFieldPath_le
    {M : MeanFieldModel X U W T} (hLip : M.IsMeanFieldLipschitz)
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {xInit : Ω → Fin n → X} {noise : Fin T → Ω → Fin n → W}
    (hReal : M.IsPopulationRealization n P xInit noise) (hn : 0 < n)
    {Q : (X → ℝ) → (X → ℝ)} (hQ : IsNearestQuantizer n Q)
    (γ : DecentralizedStrategy X U T) (k : Fin (T + 1)) :
    ∫ ω, ‖M.decentralizedMeanFieldPath γ (xInit ω) (fun s ↦ noise s ω) k -
        M.quantMeanFieldPath Q γ k‖ ∂P ≤
      M.quantTrajGapConst hLip k / Real.sqrt n := by
  let g := DecentralizedStrategy.toMFSStrategy γ
  induction k using Fin.induction with
  | zero =>
    simp_rw [M.decentralizedMeanFieldPath_apply, M.decentralizedStatePath_def,
      M.quantMeanFieldPath_zero, M.quantTrajGapConst_zero]
    rw [hReal.integral_comp_mfsStatePath_eq g 0 (fun xs ↦ ‖empiricalDist xs - Q M.initLaw‖)]
    have hinit_int : ∑ xs : Fin n → X,
        P.real {ω | M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) 0 = xs} *
          ‖empiricalDist xs - M.initLaw‖ ≤ (Fintype.card X : ℝ) / (2 * Real.sqrt n) := by
      rw [← hReal.integral_comp_mfsStatePath_eq g 0 (fun xs ↦ ‖empiricalDist xs - M.initLaw‖)]
      simpa only [M.mfsStatePath_zero] using hReal.integral_norm_initMeanField_sub_le hn
    have hround := (hQ.norm_sub_le_of_mem_unitCube hn M.initLaw_mem_unitCube).trans
      (one_div_two_mul_natCast_le_sqrt hn)
    calc ∑ xs : Fin n → X, P.real {ω | M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) 0 = xs} *
            ‖empiricalDist xs - Q M.initLaw‖
        ≤ ∑ xs : Fin n → X, P.real {ω | M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) 0 = xs} *
            (‖empiricalDist xs - M.initLaw‖ + 1 / (2 * Real.sqrt n)) :=
          Finset.sum_le_sum fun xs _ ↦ mul_le_mul_of_nonneg_left
            ((norm_sub_le_norm_sub_add_norm_sub _ M.initLaw _).trans (add_le_add le_rfl hround))
            measureReal_nonneg
      _ = (∑ xs : Fin n → X, P.real {ω | M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) 0 = xs} *
            ‖empiricalDist xs - M.initLaw‖) + 1 / (2 * Real.sqrt n) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
            hReal.sum_measureReal_mfsStatePath_eq_one g 0, one_mul]
      _ ≤ (Fintype.card X : ℝ) / (2 * Real.sqrt n) + 1 / (2 * Real.sqrt n) :=
          add_le_add hinit_int le_rfl
      _ = ((Fintype.card X : ℝ) / 2 + 1 / 2) / Real.sqrt n := by
          simp only [div_eq_mul_inv, mul_inv]; ring
  | succ t ih =>
    let zHat := M.quantMeanFieldPath Q γ t.castSucc
    let c : ℝ := (Fintype.card X : ℝ) / (2 * Real.sqrt n) + 1 / (2 * Real.sqrt n)
    have hzHat_cube : zHat ∈ unitCube X := M.quantMeanFieldPath_mem_unitCube hQ γ t.castSucc
    simp_rw [M.decentralizedMeanFieldPath_apply, M.decentralizedStatePath_def] at ih ⊢
    rw [M.quantMeanFieldPath_succ, M.quantTrajGapConst_succ,
      hReal.integral_comp_mfsStatePath_pair_eq g t
        (fun _ ys ↦ ‖empiricalDist ys - Q (M.hatF t zHat (γ t))‖)]
    rw [hReal.integral_comp_mfsStatePath_eq g t.castSucc
      (fun xs ↦ ‖empiricalDist xs - zHat‖)] at ih
    have hinner : ∀ xs : Fin n → X,
        ∑ ys : Fin n → X,
            (∏ i : Fin n, M.transProb t (ys i) (xs i) (g t (xs i) (empiricalDist xs))
              (empiricalDist xs)) * ‖empiricalDist ys - Q (M.hatF t zHat (γ t))‖ ≤
          2 * M.hatFLipConst hLip t * ‖empiricalDist xs - zHat‖ + c := fun xs ↦ by
      let m := empiricalDist xs
      have hm_simplex : m ∈ ProbabilityTheory.discreteSimplex X :=
        empiricalDist_mem_discreteSimplex hn xs
      have hQ_sub : ‖M.hatF t m (γ t) - Q (M.hatF t zHat (γ t))‖ ≤
          2 * M.hatFLipConst hLip t * ‖m - zHat‖ + 1 / (2 * Real.sqrt n) := by
        rw [norm_sub_rev]
        calc ‖Q (M.hatF t zHat (γ t)) - M.hatF t m (γ t)‖
            ≤ 2 * ‖M.hatF t zHat (γ t) - M.hatF t m (γ t)‖ + 1 / (2 * (n : ℝ)) :=
              hQ.norm_apply_sub_le_of_mem_unitCube hn _
                (discreteSimplex_subset_unitCube (M.hatF_mem_discreteSimplex t hm_simplex (γ t)))
          _ ≤ 2 * (M.hatFLipConst hLip t * ‖zHat - m‖) + 1 / (2 * Real.sqrt n) :=
              add_le_add (mul_le_mul_of_nonneg_left
                (M.norm_hatF_sub_le hLip t (γ t) hzHat_cube
                  (discreteSimplex_subset_unitCube hm_simplex)) zero_le_two)
                (one_div_two_mul_natCast_le_sqrt hn)
          _ = 2 * M.hatFLipConst hLip t * ‖m - zHat‖ + 1 / (2 * Real.sqrt n) := by
              rw [norm_sub_rev zHat m, mul_assoc]
      have hprob_nonneg : ∀ ys : Fin n → X,
          0 ≤ ∏ i : Fin n, M.transProb t (ys i) (xs i) (γ t (xs i)) m := fun ys ↦
        Finset.prod_nonneg fun i _ ↦ M.transProb_nonneg t (ys i) (xs i) (γ t (xs i)) m
      simp_rw [show ∀ i, g t (xs i) (empiricalDist xs) = γ t (xs i) from fun _ ↦ rfl]
      calc ∑ ys : Fin n → X, (∏ i : Fin n, M.transProb t (ys i) (xs i) (γ t (xs i)) m) *
              ‖empiricalDist ys - Q (M.hatF t zHat (γ t))‖
          ≤ ∑ ys : Fin n → X, (∏ i : Fin n, M.transProb t (ys i) (xs i) (γ t (xs i)) m) *
              (‖empiricalDist ys - M.hatF t m (γ t)‖ +
                (2 * M.hatFLipConst hLip t * ‖m - zHat‖ + 1 / (2 * Real.sqrt n))) :=
            Finset.sum_le_sum fun ys _ ↦ mul_le_mul_of_nonneg_left
              ((norm_sub_le_norm_sub_add_norm_sub _ (M.hatF t m (γ t)) _).trans
                (add_le_add le_rfl hQ_sub)) (hprob_nonneg ys)
        _ = (∑ ys : Fin n → X, (∏ i : Fin n, M.transProb t (ys i) (xs i) (γ t (xs i)) m) *
              ‖empiricalDist ys - M.hatF t m (γ t)‖) +
              (2 * M.hatFLipConst hLip t * ‖m - zHat‖ + 1 / (2 * Real.sqrt n)) := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
              M.sum_prod_transProb_eq_one, one_mul]
        _ ≤ (Fintype.card X : ℝ) / (2 * Real.sqrt n) +
              (2 * M.hatFLipConst hLip t * ‖m - zHat‖ + 1 / (2 * Real.sqrt n)) :=
            add_le_add (M.sum_transProb_norm_empiricalDist_sub_hatF_le hn t xs (γ t)) le_rfl
        _ = 2 * M.hatFLipConst hLip t * ‖m - zHat‖ + c := by dsimp [c]; ring
    have h2F_nonneg : 0 ≤ 2 * M.hatFLipConst hLip t := by
      have := M.hatFLipConst_pos hLip t; positivity
    have hsplit : (∑ xs : Fin n → X,
        P.real {ω | M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) t.castSucc = xs} *
          (2 * M.hatFLipConst hLip t * ‖empiricalDist xs - zHat‖ + c)) =
        2 * M.hatFLipConst hLip t * (∑ xs : Fin n → X,
          P.real {ω | M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) t.castSucc = xs} *
            ‖empiricalDist xs - zHat‖) + c := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        hReal.sum_measureReal_mfsStatePath_eq_one g t.castSucc, one_mul]
      congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun xs _ ↦ by ring
    calc ∑ xs : Fin n → X,
            P.real {ω | M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) t.castSucc = xs} *
              ∑ ys : Fin n → X, (∏ i : Fin n, M.transProb t (ys i) (xs i)
                (g t (xs i) (empiricalDist xs)) (empiricalDist xs)) *
                ‖empiricalDist ys - Q (M.hatF t zHat (γ t))‖
        ≤ ∑ xs : Fin n → X,
            P.real {ω | M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) t.castSucc = xs} *
              (2 * M.hatFLipConst hLip t * ‖empiricalDist xs - zHat‖ + c) :=
          Finset.sum_le_sum fun xs _ ↦ mul_le_mul_of_nonneg_left (hinner xs) measureReal_nonneg
      _ = 2 * M.hatFLipConst hLip t * (∑ xs : Fin n → X,
            P.real {ω | M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) t.castSucc = xs} *
              ‖empiricalDist xs - zHat‖) + c := hsplit
      _ ≤ 2 * M.hatFLipConst hLip t * (M.quantTrajGapConst hLip t.castSucc / Real.sqrt n) + c :=
          add_le_add (mul_le_mul_of_nonneg_left ih h2F_nonneg) le_rfl
      _ = (2 * M.hatFLipConst hLip t * M.quantTrajGapConst hLip t.castSucc +
            (Fintype.card X : ℝ) / 2 + 1 / 2) / Real.sqrt n := by
          dsimp [c]; simp only [div_eq_mul_inv, mul_inv]; ring

end MeanFieldModel.IsPopulationRealization

universe u in
/-- Existence of positive trajectory-deviation constants `C_qtraj : Fin (T + 1) → ℝ` depending only
on `M` and `hLip` bounding the expected deviation between `M.decentralizedMeanFieldPath` and
`M.quantMeanFieldPath` across all `n > 0`, nearest-point quantizers `Q`, strategies `γ`, and
population realizations. -/
theorem MeanFieldModel.exists_integral_norm_sub_quantMeanFieldPath_le
    (M : MeanFieldModel X U W T) (hLip : M.IsMeanFieldLipschitz) :
    ∃ C_qtraj : Fin (T + 1) → ℝ, (∀ k, 0 < C_qtraj k) ∧
      ∀ (γ : DecentralizedStrategy X U T) {n : ℕ}, 0 < n →
        ∀ {Q : (X → ℝ) → (X → ℝ)}, IsNearestQuantizer n Q →
        ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
          (xInit : Ω → Fin n → X) (noise : Fin T → Ω → Fin n → W),
          M.IsPopulationRealization n P xInit noise →
          ∀ k : Fin (T + 1),
            ∫ ω, ‖M.decentralizedMeanFieldPath γ (xInit ω) (fun s ↦ noise s ω) k -
                M.quantMeanFieldPath Q γ k‖ ∂P ≤
              C_qtraj k / Real.sqrt n := by
  refine ⟨M.quantTrajGapConst hLip, M.quantTrajGapConst_pos hLip, ?_⟩
  intro γ n hn Q hQ Ω _ P xInit noise hReal k
  exact hReal.integral_norm_decentralizedMeanFieldPath_sub_quantMeanFieldPath_le hLip hn hQ γ k

/-- Positive `1 / √n` rate constant bounding the gap between `M.decentralizedCost` and the
cumulative cost along `M.quantMeanFieldPath Q γ`. -/
noncomputable def MeanFieldModel.quantDecentralizedCostGapConst (M : MeanFieldModel X U W T)
    (hLip : M.IsMeanFieldLipschitz) : ℝ :=
  (∑ t : Fin T, M.hatCLipConst hLip t * M.quantTrajGapConst hLip t.castSucc) + 1

lemma MeanFieldModel.quantDecentralizedCostGapConst_def (M : MeanFieldModel X U W T)
    (hLip : M.IsMeanFieldLipschitz) :
    M.quantDecentralizedCostGapConst hLip =
      (∑ t : Fin T, M.hatCLipConst hLip t * M.quantTrajGapConst hLip t.castSucc) + 1 := rfl

/-- `M.quantDecentralizedCostGapConst hLip` is strictly positive. -/
theorem MeanFieldModel.quantDecentralizedCostGapConst_pos (M : MeanFieldModel X U W T)
    (hLip : M.IsMeanFieldLipschitz) : 0 < M.quantDecentralizedCostGapConst hLip := by
  rw [M.quantDecentralizedCostGapConst_def]
  have hsum : 0 ≤ ∑ t : Fin T, M.hatCLipConst hLip t * M.quantTrajGapConst hLip t.castSucc :=
    Finset.sum_nonneg fun t _ ↦ mul_nonneg (M.hatCLipConst_pos hLip t).le
      (M.quantTrajGapConst_pos hLip t.castSucc).le
  linarith

/-- Uniform `O(1 / √n)` evaluation bound between `M.decentralizedCost` and the cumulative cost along
`M.quantMeanFieldPath Q γ` under any nearest-point quantizer `Q` (`0 < n`). -/
theorem MeanFieldModel.IsPopulationRealization.abs_decentralizedCost_sub_sum_hatC_quant_le
    {M : MeanFieldModel X U W T} (hLip : M.IsMeanFieldLipschitz)
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {xInit : Ω → Fin n → X} {noise : Fin T → Ω → Fin n → W}
    (hReal : M.IsPopulationRealization n P xInit noise) (hn : 0 < n)
    {Q : (X → ℝ) → (X → ℝ)} (hQ : IsNearestQuantizer n Q)
    (γ : DecentralizedStrategy X U T) :
    |M.decentralizedCost P xInit noise γ -
        ∑ t : Fin T, M.hatC t (M.quantMeanFieldPath Q γ t.castSucc) (γ t)| ≤
      M.quantDecentralizedCostGapConst hLip / Real.sqrt n := by
  let g := DecentralizedStrategy.toMFSStrategy γ
  rw [hReal.decentralizedCost_eq_sum_integral_hatC hn γ, ← Finset.sum_sub_distrib]
  have hterm : ∀ t : Fin T,
      |(∫ ω, M.hatC t
            (M.decentralizedMeanFieldPath γ (xInit ω) (fun s ↦ noise s ω) t.castSucc) (γ t) ∂P) -
          M.hatC t (M.quantMeanFieldPath Q γ t.castSucc) (γ t)| ≤
        M.hatCLipConst hLip t * (M.quantTrajGapConst hLip t.castSucc / Real.sqrt n) := fun t ↦ by
    let zHat := M.quantMeanFieldPath Q γ t.castSucc
    let p : (Fin n → X) → ℝ := fun xs ↦
      P.real {ω | M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) t.castSucc = xs}
    have hzHat : zHat ∈ unitCube X := M.quantMeanFieldPath_mem_unitCube hQ γ t.castSucc
    have hK₄ : 0 ≤ M.hatCLipConst hLip t := (M.hatCLipConst_pos hLip t).le
    have htraj : ∑ xs : Fin n → X, p xs * ‖empiricalDist xs - zHat‖ ≤
        M.quantTrajGapConst hLip t.castSucc / Real.sqrt n := by
      dsimp only [p]
      rw [← hReal.integral_comp_mfsStatePath_eq g t.castSucc
        (fun xs ↦ ‖empiricalDist xs - zHat‖)]
      simpa only [M.decentralizedMeanFieldPath_apply, M.decentralizedStatePath_def] using
        hReal.integral_norm_decentralizedMeanFieldPath_sub_quantMeanFieldPath_le
          hLip hn hQ γ t.castSucc
    simp_rw [M.decentralizedMeanFieldPath_apply, M.decentralizedStatePath_def]
    rw [hReal.integral_comp_mfsStatePath_eq g t.castSucc
      (fun xs ↦ M.hatC t (empiricalDist xs) (γ t))]
    have hsub : (∑ xs : Fin n → X, p xs * M.hatC t (empiricalDist xs) (γ t)) -
        M.hatC t zHat (γ t) =
        ∑ xs : Fin n → X, p xs * (M.hatC t (empiricalDist xs) (γ t) - M.hatC t zHat (γ t)) := by
      dsimp only [p]
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        hReal.sum_measureReal_mfsStatePath_eq_one g t.castSucc, one_mul]
    change |(∑ xs : Fin n → X, p xs * M.hatC t (empiricalDist xs) (γ t)) -
        M.hatC t zHat (γ t)| ≤ _
    rw [hsub]
    have hpull : (∑ xs : Fin n → X, p xs * (M.hatCLipConst hLip t * ‖empiricalDist xs - zHat‖)) =
        M.hatCLipConst hLip t * ∑ xs : Fin n → X, p xs * ‖empiricalDist xs - zHat‖ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun xs _ ↦ by ring
    calc |∑ xs : Fin n → X, p xs * (M.hatC t (empiricalDist xs) (γ t) - M.hatC t zHat (γ t))|
        ≤ ∑ xs : Fin n → X, p xs * |M.hatC t (empiricalDist xs) (γ t) - M.hatC t zHat (γ t)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun xs _ ↦ by
            rw [abs_mul, abs_of_nonneg (by dsimp [p]; exact measureReal_nonneg)])
      _ ≤ ∑ xs : Fin n → X, p xs * (M.hatCLipConst hLip t * ‖empiricalDist xs - zHat‖) :=
          Finset.sum_le_sum fun xs _ ↦ mul_le_mul_of_nonneg_left
            (M.abs_hatC_sub_le hLip t (γ t) (empiricalDist_mem_unitCube xs) hzHat)
            (by dsimp [p]; exact measureReal_nonneg)
      _ = M.hatCLipConst hLip t * ∑ xs : Fin n → X, p xs * ‖empiricalDist xs - zHat‖ := hpull
      _ ≤ M.hatCLipConst hLip t * (M.quantTrajGapConst hLip t.castSucc / Real.sqrt n) :=
          mul_le_mul_of_nonneg_left htraj hK₄
  calc |∑ t : Fin T,
          ((∫ ω, M.hatC t
              (M.decentralizedMeanFieldPath γ (xInit ω) (fun s ↦ noise s ω) t.castSucc) (γ t) ∂P) -
            M.hatC t (M.quantMeanFieldPath Q γ t.castSucc) (γ t))|
      ≤ ∑ t : Fin T, M.hatCLipConst hLip t *
          (M.quantTrajGapConst hLip t.castSucc / Real.sqrt n) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ hterm t)
    _ = (∑ t : Fin T, M.hatCLipConst hLip t * M.quantTrajGapConst hLip t.castSucc) /
          Real.sqrt n := by simp_rw [← mul_div_assoc]; rw [← Finset.sum_div]
    _ ≤ M.quantDecentralizedCostGapConst hLip / Real.sqrt n := by
        rw [M.quantDecentralizedCostGapConst_def]; gcongr; linarith

/-- For any strategy `γ` attaining `M.IsHatVQArgmin Q` along `M.quantMeanFieldPath Q γ`,
`|M.decentralizedCost P xInit noise γ - M.hatVQ Q 0 (Q M.initLaw)| ≤ C / √n` (`0 < n`). -/
theorem MeanFieldModel.IsPopulationRealization.abs_decentralizedCost_sub_hatVQ_le
    {M : MeanFieldModel X U W T} (hLip : M.IsMeanFieldLipschitz)
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {xInit : Ω → Fin n → X} {noise : Fin T → Ω → Fin n → W}
    (hReal : M.IsPopulationRealization n P xInit noise) (hn : 0 < n)
    {Q : (X → ℝ) → (X → ℝ)} (hQ : IsNearestQuantizer n Q)
    {γ : DecentralizedStrategy X U T}
    (hOpt : ∀ t : Fin T, M.IsHatVQArgmin Q t (M.quantMeanFieldPath Q γ t.castSucc) (γ t)) :
    |M.decentralizedCost P xInit noise γ - M.hatVQ Q 0 (Q M.initLaw)| ≤
      M.quantDecentralizedCostGapConst hLip / Real.sqrt n := by
  rw [M.hatVQ_zero_eq_sum_hatC Q hOpt]
  exact hReal.abs_decentralizedCost_sub_sum_hatC_quant_le hLip hn hQ γ

/-- Combined positive `1 / √n` error constant bounding the team-optimality gap of any quantized
certainty-equivalence strategy, depending only on `M` and `hLip`. -/
noncomputable def MeanFieldModel.quantCertaintyEquivGapConst (M : MeanFieldModel X U W T)
    [Nonempty U] (hLip : M.IsMeanFieldLipschitz) : ℝ :=
  M.quantDecentralizedCostGapConst hLip + M.quantValueGapConst hLip + M.optimalGapConst hLip

lemma MeanFieldModel.quantCertaintyEquivGapConst_def (M : MeanFieldModel X U W T)
    [Nonempty U] (hLip : M.IsMeanFieldLipschitz) :
    M.quantCertaintyEquivGapConst hLip =
      M.quantDecentralizedCostGapConst hLip + M.quantValueGapConst hLip +
        M.optimalGapConst hLip := rfl

/-- `M.quantCertaintyEquivGapConst hLip` is strictly positive. -/
theorem MeanFieldModel.quantCertaintyEquivGapConst_pos (M : MeanFieldModel X U W T)
    [Nonempty U] (hLip : M.IsMeanFieldLipschitz) : 0 < M.quantCertaintyEquivGapConst hLip :=
  add_pos (add_pos (M.quantDecentralizedCostGapConst_pos hLip) (M.quantValueGapConst_pos hLip))
    (M.optimalGapConst_pos hLip)

/-- Explicit `C / √n` optimality bound for any decentralized strategy `γ` attaining
`M.IsHatVQArgmin Q` along `M.quantMeanFieldPath Q γ` under a nearest-point quantizer `Q`. -/
theorem MeanFieldModel.abs_decentralizedCost_sub_optimalMFSCost_le_of_isHatVQArgmin
    (M : MeanFieldModel X U W T) [Nonempty U] (hLip : M.IsMeanFieldLipschitz)
    {n : ℕ} (hn : 0 < n) {Q : (X → ℝ) → (X → ℝ)} (hQ : IsNearestQuantizer n Q)
    {γ : DecentralizedStrategy X U T}
    (hOpt : ∀ t : Fin T, M.IsHatVQArgmin Q t (M.quantMeanFieldPath Q γ t.castSucc) (γ t))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (xInit : Ω → Fin n → X) (noise : Fin T → Ω → Fin n → W)
    (hReal : M.IsPopulationRealization n P xInit noise) :
    |M.decentralizedCost P xInit noise γ - M.optimalMFSCost P xInit noise| ≤
      M.quantCertaintyEquivGapConst hLip / Real.sqrt n := by
  have h1 := hReal.abs_decentralizedCost_sub_hatVQ_le hLip hn hQ hOpt
  have h2 : |M.hatVQ Q 0 (Q M.initLaw) - M.hatV 0 M.initLaw| ≤
      M.quantValueGapConst hLip / Real.sqrt n :=
    (M.abs_hatVQ_zero_sub_hatV_zero_le hLip hn hQ).trans <| by
      rw [div_eq_mul_one_div (M.quantValueGapConst hLip) (n : ℝ),
        div_eq_mul_one_div (M.quantValueGapConst hLip) (Real.sqrt n)]
      exact mul_le_mul_of_nonneg_left (one_div_natCast_le_one_div_sqrt hn)
        (M.quantValueGapConst_pos hLip).le
  have h3 := hReal.abs_optimalMFSCost_sub_hatV_le hLip hn
  calc |M.decentralizedCost P xInit noise γ - M.optimalMFSCost P xInit noise|
      = |(M.decentralizedCost P xInit noise γ - M.hatVQ Q 0 (Q M.initLaw)) +
          (M.hatVQ Q 0 (Q M.initLaw) - M.hatV 0 M.initLaw) -
          (M.optimalMFSCost P xInit noise - M.hatV 0 M.initLaw)| := by ring_nf
    _ ≤ |M.decentralizedCost P xInit noise γ - M.hatVQ Q 0 (Q M.initLaw)| +
          |M.hatVQ Q 0 (Q M.initLaw) - M.hatV 0 M.initLaw| +
          |M.optimalMFSCost P xInit noise - M.hatV 0 M.initLaw| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ M.quantDecentralizedCostGapConst hLip / Real.sqrt n +
          M.quantValueGapConst hLip / Real.sqrt n +
          M.optimalGapConst hLip / Real.sqrt n := add_le_add (add_le_add h1 h2) h3
    _ = M.quantCertaintyEquivGapConst hLip / Real.sqrt n := by
        rw [M.quantCertaintyEquivGapConst_def, add_div, add_div]

/-- Any decentralized strategy `γ` attaining `M.IsHatVQArgmin Q` along `M.quantMeanFieldPath Q γ`
under `IsNearestQuantizer n Q` (`0 < n`) satisfies `M.IsProblemSolution` with error `C / √n`. -/
theorem MeanFieldModel.isProblemSolution_of_isHatVQArgmin
    (M : MeanFieldModel X U W T) [Nonempty U] (hLip : M.IsMeanFieldLipschitz)
    {n : ℕ} (hn : 0 < n) {Q : (X → ℝ) → (X → ℝ)} (hQ : IsNearestQuantizer n Q)
    {γ : DecentralizedStrategy X U T}
    (hOpt : ∀ t : Fin T, M.IsHatVQArgmin Q t (M.quantMeanFieldPath Q γ t.castSucc) (γ t)) :
    M.IsProblemSolution n γ (M.quantCertaintyEquivGapConst hLip / Real.sqrt n) :=
  ((M.isPopulationRealization_canonical n).isProblemSolution_iff γ _).mpr
    (M.abs_decentralizedCost_sub_optimalMFSCost_le_of_isHatVQArgmin hLip hn hQ hOpt _ _ _
      (M.isPopulationRealization_canonical n))

/-- Trajectory-argmin `O(1 / √n)` quantized certainty-equivalence bound. -/
theorem MeanFieldModel.quantizedCertaintyEquivalence_isBigO
    (M : MeanFieldModel X U W T) [Nonempty U] (hLip : M.IsMeanFieldLipschitz)
    (Q : ℕ → (X → ℝ) → (X → ℝ)) (hQ : ∀ n, 0 < n → IsNearestQuantizer n (Q n))
    (γ : ℕ → DecentralizedStrategy X U T)
    (hOpt : ∀ n, 0 < n → ∀ t : Fin T,
      M.IsHatVQArgmin (Q n) t (M.quantMeanFieldPath (Q n) (γ n) t.castSucc) (γ n t)) :
    ∃ ε : ℕ → ℝ, (ε =O[Filter.atTop] fun n : ℕ ↦ 1 / Real.sqrt n) ∧
      ∀ {n : ℕ}, 0 < n → M.IsProblemSolution n (γ n) (ε n) :=
  ⟨fun n ↦ M.quantCertaintyEquivGapConst hLip / Real.sqrt n,
    isBigO_const_div_sqrt (M.quantCertaintyEquivGapConst_pos hLip).le,
    fun {n} hn ↦ M.isProblemSolution_of_isHatVQArgmin hLip hn (hQ n hn) (hOpt n hn)⟩

/-- Explicit `C / √n` bound for `M.quantStrategyFromSelector (Q n) (ψ n)` synthesized from any
nearest-point quantizers `Q n` and quantized Bellman minimizer selectors `ψ n`. -/
theorem MeanFieldModel.abs_decentralizedCost_quantStrategyFromSelector_sub_optimalMFSCost_le
    (M : MeanFieldModel X U W T) [Nonempty U] (hLip : M.IsMeanFieldLipschitz)
    (Q : ℕ → (X → ℝ) → (X → ℝ)) (hQ : ∀ n, 0 < n → IsNearestQuantizer n (Q n))
    (ψ : ℕ → Fin T → (X → ℝ) → (X → U))
    (hψ : ∀ n, 0 < n → ∀ t, ∀ zHat ∈ quantizedCube X n, M.IsHatVQArgmin (Q n) t zHat (ψ n t zHat))
    {n : ℕ} (hn : 0 < n) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (xInit : Ω → Fin n → X) (noise : Fin T → Ω → Fin n → W)
    (hReal : M.IsPopulationRealization n P xInit noise) :
    |M.decentralizedCost P xInit noise (M.quantStrategyFromSelector (Q n) (ψ n)) -
        M.optimalMFSCost P xInit noise| ≤ M.quantCertaintyEquivGapConst hLip / Real.sqrt n :=
  M.abs_decentralizedCost_sub_optimalMFSCost_le_of_isHatVQArgmin hLip hn (hQ n hn)
    (M.isHatVQArgmin_quantStrategyFromSelector (hQ n hn) (hψ n hn)) P xInit noise hReal

/-- Repaired quantized certainty-equivalence theorem in selector-family form: under
`M.IsMeanFieldLipschitz`, for any family of nearest-point
quantizers `Q n` on the ambient space `X → ℝ` and quantized Bellman minimizers `ψ n` over
`quantizedCube X n`, `M.quantStrategyFromSelector (Q n) (ψ n)` solves the finite-population team
problem within an `O(1 / √n)` optimality gap. -/
theorem MeanFieldModel.quantizedCertaintyEquivalence_selector_isBigO
    (M : MeanFieldModel X U W T) [Nonempty U] (hLip : M.IsMeanFieldLipschitz)
    (Q : ℕ → (X → ℝ) → (X → ℝ)) (hQ : ∀ n, 0 < n → IsNearestQuantizer n (Q n))
    (ψ : ℕ → Fin T → (X → ℝ) → (X → U))
    (hψ : ∀ n, 0 < n → ∀ t, ∀ zHat ∈ quantizedCube X n, M.IsHatVQArgmin (Q n) t zHat (ψ n t zHat)) :
    ∃ ε : ℕ → ℝ, (ε =O[Filter.atTop] fun n : ℕ ↦ 1 / Real.sqrt n) ∧
      ∀ {n : ℕ}, 0 < n → M.IsProblemSolution n (M.quantStrategyFromSelector (Q n) (ψ n)) (ε n) :=
  M.quantizedCertaintyEquivalence_isBigO hLip Q hQ
    (fun n ↦ M.quantStrategyFromSelector (Q n) (ψ n))
    (fun n hn ↦ M.isHatVQArgmin_quantStrategyFromSelector (hQ n hn) (hψ n hn))

/-- Direct asymptotic `O(1 / √n)` optimality gap for `M.quantStrategyFromSelector (Q n) (ψ n)` along
any sequence of population realizations `(Ω k, P k, xInit k, noise k)`. -/
theorem MeanFieldModel.isBigO_decentralizedCost_quantStrategyFromSelector_sub_optimalMFSCost
    (M : MeanFieldModel X U W T) [Nonempty U] (hLip : M.IsMeanFieldLipschitz)
    (Q : ℕ → (X → ℝ) → (X → ℝ)) (hQ : ∀ n, 0 < n → IsNearestQuantizer n (Q n))
    (ψ : ℕ → Fin T → (X → ℝ) → (X → U))
    (hψ : ∀ n, 0 < n → ∀ t, ∀ zHat ∈ quantizedCube X n, M.IsHatVQArgmin (Q n) t zHat (ψ n t zHat))
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    (xInit : ∀ k, Ω k → Fin k → X) (noise : ∀ k, Fin T → Ω k → Fin k → W)
    (hReal : ∀ k, M.IsPopulationRealization k (P k) (xInit k) (noise k)) :
    (fun n : ℕ ↦ M.decentralizedCost (P n) (xInit n) (noise n)
        (M.quantStrategyFromSelector (Q n) (ψ n)) -
      M.optimalMFSCost (P n) (xInit n) (noise n)) =O[Filter.atTop] fun n : ℕ ↦ 1 / Real.sqrt n := by
  refine Asymptotics.IsBigO.of_bound (M.quantCertaintyEquivGapConst hLip) ?_
  refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg n)),
    ← mul_div_assoc, mul_one]
  exact M.abs_decentralizedCost_quantStrategyFromSelector_sub_optimalMFSCost_le hLip Q hQ ψ hψ hn
    (P n) (xInit n) (noise n) (hReal n)

/-- Explicit `C / √n` optimality bound for the canonical quantized strategy
`M.quantCertaintyEquivStrategy (nearestQuantizer X n)`. -/
theorem MeanFieldModel.abs_decentralizedCost_quantCertaintyEquivStrategy_sub_optimalMFSCost_le
    (M : MeanFieldModel X U W T) [Nonempty U] (hLip : M.IsMeanFieldLipschitz) {n : ℕ} (hn : 0 < n)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (xInit : Ω → Fin n → X) (noise : Fin T → Ω → Fin n → W)
    (hReal : M.IsPopulationRealization n P xInit noise) :
    |M.decentralizedCost P xInit noise (M.quantCertaintyEquivStrategy (nearestQuantizer X n)) -
        M.optimalMFSCost P xInit noise| ≤ M.quantCertaintyEquivGapConst hLip / Real.sqrt n :=
  M.abs_decentralizedCost_sub_optimalMFSCost_le_of_isHatVQArgmin hLip hn
    (isNearestQuantizer_nearestQuantizer X n)
    (M.isHatVQArgmin_quantCertaintyEquivStrategy (isNearestQuantizer_nearestQuantizer X n))
    P xInit noise hReal

/-- Unconditional canonical quantized certainty-equivalence theorem:
assuming only `[Nonempty U]` and `M.IsMeanFieldLipschitz`, the canonical quantized strategy
`M.quantCertaintyEquivStrategy (nearestQuantizer X n)` solves the finite-population team problem
within an `O(1 / √n)` optimality gap. -/
theorem MeanFieldModel.quantizedCertaintyEquivalence_canonical_isBigO
    (M : MeanFieldModel X U W T) [Nonempty U] (hLip : M.IsMeanFieldLipschitz) :
    ∃ ε : ℕ → ℝ, (ε =O[Filter.atTop] fun n : ℕ ↦ 1 / Real.sqrt n) ∧
      ∀ {n : ℕ}, 0 < n →
        M.IsProblemSolution n (M.quantCertaintyEquivStrategy (nearestQuantizer X n)) (ε n) :=
  M.quantizedCertaintyEquivalence_selector_isBigO hLip (nearestQuantizer X)
    (fun n _ ↦ isNearestQuantizer_nearestQuantizer X n)
    (fun n ↦ M.optQuantPolicy (nearestQuantizer X n))
    (fun n _ t zHat _ ↦ M.isHatVQArgmin_optQuantPolicy (nearestQuantizer X n) t zHat)

end QuantizedOptimality

end Papers.arxiv_2012_01020

end

public section

open MeasureTheory
open scoped Asymptotics ENNReal

namespace Papers.arxiv_2012_01020

/-! ### Joint Intended-Domain Non-Vacuity Witnesses -/

private lemma abs_clamp_unit_sub_le (a b : ℝ) :
    |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |a - b| := by
  have hmin : ∀ c u v : ℝ, |min c u - min c v| ≤ |u - v| := fun c u v ↦ by
    rcases le_total c u with hu | hu <;> rcases le_total c v with hv | hv <;>
      simp only [min_eq_left, min_eq_right, hu, hv]
    · simp
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · exact le_rfl
  have hmax : ∀ c u v : ℝ, |max c u - max c v| ≤ |u - v| := fun c u v ↦ by
    rcases le_total c u with hu | hu <;> rcases le_total c v with hv | hv <;>
      simp only [max_eq_left, max_eq_right, hu, hv]
    · exact le_rfl
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · simp
  exact (hmax 0 (min 1 a) (min 1 b)).trans (hmin 1 a b)

private lemma abs_add_sq_sub_le {X : Type*} [Fintype X] {R : ℝ} (hR : 1 ≤ R) (c : ℝ) (x : X)
    {z₁ z₂ : X → ℝ} (hz₁ : z₁ ∈ Set.Icc (0 : X → ℝ) (fun _ ↦ R))
    (hz₂ : z₂ ∈ Set.Icc (0 : X → ℝ) (fun _ ↦ R)) :
    |(c + (z₁ x) ^ 2) - (c + (z₂ x) ^ 2)| ≤ 2 * R * ‖z₁ - z₂‖ := by
  rw [show (c + (z₁ x) ^ 2) - (c + (z₂ x) ^ 2) = (z₁ x + z₂ x) * (z₁ x - z₂ x) by ring, abs_mul,
    abs_of_nonneg (add_nonneg (hz₁.1 x) (hz₂.1 x))]
  have hcoord : |z₁ x - z₂ x| ≤ ‖z₁ - z₂‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (z₁ - z₂) x
  exact mul_le_mul (by linarith [hz₁.2 x, hz₂.2 x]) hcoord (abs_nonneg _) (by linarith)

private noncomputable def uniformUnitInterval : ProbabilityMeasure ℝ :=
  ⟨MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1),
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; simp⟩⟩

private lemma uniformUnitInterval_real_apply {s : Set ℝ} (hs : MeasurableSet s) :
    (uniformUnitInterval : Measure ℝ).real s = (volume (s ∩ Set.Icc (0 : ℝ) 1)).toReal := by
  rw [Measure.real]
  change (volume.restrict (Set.Icc (0 : ℝ) 1) s).toReal = _
  rw [Measure.restrict_apply hs]

private noncomputable def coupledThreshold (x u : Fin 2) (z : Fin 2 → ℝ) : ℝ :=
  1 / 4 + 1 / 4 * max 0 (min 1 (z 0)) + if x = u then 1 / 4 else 0

private lemma coupledThreshold_mem_Icc (x u : Fin 2) (z : Fin 2 → ℝ) :
    coupledThreshold x u z ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp only [coupledThreshold]
  have h0 : 0 ≤ max 0 (min 1 (z 0)) := le_max_left _ _
  have h1 : max 0 (min 1 (z 0)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  by_cases hxu : x = u <;> simp only [hxu, ↓reduceIte, Set.mem_Icc] <;>
    exact ⟨by linarith, by linarith⟩

/-- Non-degenerate 2-state, 2-action, 2-step mean-field coupled Markov chain with `Uniform[0, 1]`
real local noise and genuine mean-field coupling in both state transition probabilities and
individual quadratic congestion costs. -/
noncomputable def coupledCongestionModel : MeanFieldModel (Fin 2) (Fin 2) ℝ 2 where
  step _ x u w z := if w ≤ coupledThreshold x u z then 0 else 1
  cost _ x u z := (if u = 1 then (1 : ℝ) else 1 / 2) + (z x) ^ 2
  initLaw := ![1 / 3, 2 / 3]
  noiseLaw _ := uniformUnitInterval
  measurableSet_step_eq _ x u z y := by
    have hy : y = 0 ∨ y = 1 := by fin_cases y <;> simp
    rcases hy with rfl | rfl
    · have hset : {w : ℝ | (if w ≤ coupledThreshold x u z then (0 : Fin 2) else 1) = 0} =
          Set.Iic (coupledThreshold x u z) := by ext w; simp
      rw [hset]; exact measurableSet_Iic
    · have hset : {w : ℝ | (if w ≤ coupledThreshold x u z then (0 : Fin 2) else 1) = 1} =
          Set.Ioi (coupledThreshold x u z) := by ext w; simp
      rw [hset]; exact measurableSet_Ioi
  cost_nonneg _ _ u _ := by
    have hu : 0 ≤ (if u = 1 then (1 : ℝ) else 1 / 2) := by split_ifs <;> norm_num
    positivity
  initLaw_nonneg x := by fin_cases x <;> norm_num
  sum_initLaw := by norm_num [Fin.sum_univ_two]

private lemma coupledCongestionModel_transProb_zero (t : Fin 2) (x u : Fin 2) (z : Fin 2 → ℝ) :
    coupledCongestionModel.transProb t 0 x u z = coupledThreshold x u z := by
  rw [MeanFieldModel.transProb_def]
  have hθ := coupledThreshold_mem_Icc x u z
  have hset : {w : ℝ | coupledCongestionModel.step t x u w z = 0} =
      Set.Iic (coupledThreshold x u z) := by ext w; simp [coupledCongestionModel]
  have hinter : Set.Iic (coupledThreshold x u z) ∩ Set.Icc (0 : ℝ) 1 =
      Set.Icc 0 (coupledThreshold x u z) := by
    ext w; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hθ.2⟩⟩
  have hnoise : coupledCongestionModel.noiseLaw t = uniformUnitInterval := rfl
  rw [hnoise, hset, uniformUnitInterval_real_apply measurableSet_Iic, hinter, Real.volume_Icc,
    sub_zero, ENNReal.toReal_ofReal hθ.1]

private lemma coupledCongestionModel_transProb_one (t : Fin 2) (x u : Fin 2) (z : Fin 2 → ℝ) :
    coupledCongestionModel.transProb t 1 x u z = 1 - coupledThreshold x u z := by
  have hsum := coupledCongestionModel.sum_transProb t x u z
  rw [Fin.sum_univ_two, coupledCongestionModel_transProb_zero] at hsum; linarith

/-- `coupledCongestionModel` satisfies `IsBoxLipschitz`. -/
theorem isBoxLipschitz_coupledCongestionModel : coupledCongestionModel.IsBoxLipschitz := by
  rw [MeanFieldModel.isBoxLipschitz_def]
  intro R hR
  refine ⟨fun _ ↦ 1, fun _ ↦ 2 * R, fun _ ↦ zero_lt_one, fun _ ↦ by linarith, ?_, ?_⟩
  · intro t y x u z₁ _ z₂ _
    have hdiff : |coupledThreshold x u z₁ - coupledThreshold x u z₂| ≤ ‖z₁ - z₂‖ := by
      have hsub : coupledThreshold x u z₁ - coupledThreshold x u z₂ =
          (1 / 4 : ℝ) * (max 0 (min 1 (z₁ 0)) - max 0 (min 1 (z₂ 0))) := by
        dsimp only [coupledThreshold]; ring
      have hcoord : |z₁ 0 - z₂ 0| ≤ ‖z₁ - z₂‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (z₁ - z₂) 0
      rw [hsub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      have hcl := (abs_clamp_unit_sub_le (z₁ 0) (z₂ 0)).trans hcoord
      linarith [norm_nonneg (z₁ - z₂)]
    rw [one_mul]
    have hy : y = 0 ∨ y = 1 := by fin_cases y <;> simp
    rcases hy with rfl | rfl
    · rw [coupledCongestionModel_transProb_zero, coupledCongestionModel_transProb_zero]
      exact hdiff
    · rw [coupledCongestionModel_transProb_one, coupledCongestionModel_transProb_one,
        show (1 - coupledThreshold x u z₁) - (1 - coupledThreshold x u z₂) =
          -(coupledThreshold x u z₁ - coupledThreshold x u z₂) by ring, abs_neg]
      exact hdiff
  · intro _ x _ z₁ hz₁ z₂ hz₂
    exact abs_add_sq_sub_le hR _ x hz₁ hz₂

/-- `coupledCongestionModel` satisfies `IsMeanFieldLipschitz`. -/
theorem isMeanFieldLipschitz_coupledCongestionModel :
    coupledCongestionModel.IsMeanFieldLipschitz :=
  isBoxLipschitz_coupledCongestionModel.isMeanFieldLipschitz

/-- Joint intended-domain non-vacuity witness on `coupledCongestionModel`: verifies
`IsBoxLipschitz`, `IsMeanFieldLipschitz`, genuine mean-field dependence in both `transProb` and
`cost`, Lipschitz continuity of `hatV` on `unitCube (Fin 2)`,
certainty-equivalence optimality, and quantized
certainty-equivalence optimality. -/
theorem nonvacuity_coupledCongestionModel :
    coupledCongestionModel.IsBoxLipschitz ∧ coupledCongestionModel.IsMeanFieldLipschitz ∧
    coupledCongestionModel.transProb 0 0 0 0 ![1, 0] ≠
      coupledCongestionModel.transProb 0 0 0 0 ![0, 1] ∧
    coupledCongestionModel.cost 0 0 0 ![1, 0] ≠ coupledCongestionModel.cost 0 0 0 ![0, 1] ∧
    (∃ K : Fin 3 → ℝ, (∀ k, 0 < K k) ∧ ∀ k, ∀ z₁ ∈ unitCube (Fin 2), ∀ z₂ ∈ unitCube (Fin 2),
      |coupledCongestionModel.hatV k z₁ - coupledCongestionModel.hatV k z₂| ≤ K k * ‖z₁ - z₂‖) ∧
    (∃ ε : ℕ → ℝ, (ε =O[Filter.atTop] fun n : ℕ ↦ 1 / Real.sqrt n) ∧ ∀ {n : ℕ}, 0 < n →
      coupledCongestionModel.IsProblemSolution n
        coupledCongestionModel.certaintyEquivStrategy (ε n)) ∧
    (∃ ε : ℕ → ℝ, (ε =O[Filter.atTop] fun n : ℕ ↦ 1 / Real.sqrt n) ∧ ∀ {n : ℕ}, 0 < n →
      coupledCongestionModel.IsProblemSolution n
        (coupledCongestionModel.quantCertaintyEquivStrategy (nearestQuantizer (Fin 2) n))
        (ε n)) := by
  refine ⟨isBoxLipschitz_coupledCongestionModel, isMeanFieldLipschitz_coupledCongestionModel,
    ?_, ?_,
    coupledCongestionModel.exists_lipschitz_hatV_unitCube_of_isBoxLipschitz
      isBoxLipschitz_coupledCongestionModel,
    coupledCongestionModel.certaintyEquivalence_canonical_isBigO
      isMeanFieldLipschitz_coupledCongestionModel,
    coupledCongestionModel.quantizedCertaintyEquivalence_canonical_isBigO
      isMeanFieldLipschitz_coupledCongestionModel⟩
  · rw [coupledCongestionModel_transProb_zero, coupledCongestionModel_transProb_zero]
    norm_num [coupledThreshold]
  · norm_num [coupledCongestionModel]

/-- Non-degenerate finite-noise 2-state, 2-action, 2-step mean-field coupled Markov chain with
`Bernoulli(1 / 2)` noise on `W = Fin 2`, controlled stochastic transitions, and quadratic mean-field
congestion costs. -/
noncomputable def finiteNoiseCongestionModel : MeanFieldModel (Fin 2) (Fin 2) (Fin 2) 2 where
  step _ x u w _ := if u = 0 then x else x + w
  cost _ x u z := (if u = 1 then (1 / 4 : ℝ) else 1 / 2) + (z x) ^ 2
  initLaw := ![1 / 3, 2 / 3]
  noiseLaw _ := TauCeti.Probability.empiricalMeasureOfFintype (id : Fin 2 → Fin 2)
  measurableSet_step_eq _ _ _ _ _ := by trivial
  cost_nonneg _ _ u _ := by
    have hu : 0 ≤ (if u = 1 then (1 / 4 : ℝ) else 1 / 2) := by split_ifs <;> norm_num
    positivity
  initLaw_nonneg x := by fin_cases x <;> norm_num
  sum_initLaw := by norm_num [Fin.sum_univ_two]

/-- `finiteNoiseCongestionModel` satisfies `IsBoxLipschitz`. -/
theorem isBoxLipschitz_finiteNoiseCongestionModel :
    finiteNoiseCongestionModel.IsBoxLipschitz := by
  rw [MeanFieldModel.isBoxLipschitz_def]; intro R hR
  refine ⟨fun _ ↦ 1, fun _ ↦ 2 * R, fun _ ↦ zero_lt_one, fun _ ↦ by linarith, ?_, ?_⟩
  · intro t y x u z₁ _ z₂ _
    have htr : finiteNoiseCongestionModel.transProb t y x u z₁ =
        finiteNoiseCongestionModel.transProb t y x u z₂ := by
      simp [MeanFieldModel.transProb_def, finiteNoiseCongestionModel]
    rw [htr, sub_self, abs_zero, one_mul]; exact norm_nonneg _
  · intro _ x _ z₁ hz₁ z₂ hz₂; exact abs_add_sq_sub_le hR _ x hz₁ hz₂

/-- `finiteNoiseCongestionModel` satisfies `IsMeanFieldLipschitz`. -/
theorem isMeanFieldLipschitz_finiteNoiseCongestionModel :
    finiteNoiseCongestionModel.IsMeanFieldLipschitz :=
  isBoxLipschitz_finiteNoiseCongestionModel.isMeanFieldLipschitz

/-- Joint intended-domain non-vacuity witness on `finiteNoiseCongestionModel`: verifies
`IsBoxLipschitz`, `IsMeanFieldLipschitz`, nontrivial stochastic transitions, nontrivial mean-field
cost coupling, finite-noise empirical operator concentration,
Lipschitz continuity of `hatV` on `unitCube (Fin 2)`,
certainty-equivalence optimality, and quantized
certainty-equivalence optimality. -/
theorem nonvacuity_finiteNoiseCongestionModel :
    finiteNoiseCongestionModel.IsBoxLipschitz ∧ finiteNoiseCongestionModel.IsMeanFieldLipschitz ∧
    (∀ z : Fin 2 → ℝ, 0 < finiteNoiseCongestionModel.transProb 0 1 0 1 z ∧
      finiteNoiseCongestionModel.transProb 0 1 0 1 z < 1) ∧
    finiteNoiseCongestionModel.cost 0 0 0 ![1, 0] ≠ finiteNoiseCongestionModel.cost 0 0 0 ![0, 1] ∧
    ((fun n : ℕ ↦ ∫ ω,
      ‖finiteNoiseCongestionModel.barF 0 finiteNoiseCongestionModel.initLaw id
          (canonicalNoise 0 ω) -
        finiteNoiseCongestionModel.hatF 0 finiteNoiseCongestionModel.initLaw id‖
        ∂(finiteNoiseCongestionModel.canonicalMeasure n))
      =O[Filter.atTop] fun n : ℕ ↦ 1 / Real.sqrt n) ∧
    (∃ K : Fin 3 → ℝ, (∀ k, 0 < K k) ∧ ∀ k, ∀ z₁ ∈ unitCube (Fin 2), ∀ z₂ ∈ unitCube (Fin 2),
      |finiteNoiseCongestionModel.hatV k z₁ - finiteNoiseCongestionModel.hatV k z₂| ≤
        K k * ‖z₁ - z₂‖) ∧
    (∃ ε : ℕ → ℝ, (ε =O[Filter.atTop] fun n : ℕ ↦ 1 / Real.sqrt n) ∧ ∀ {n : ℕ}, 0 < n →
      finiteNoiseCongestionModel.IsProblemSolution n
        finiteNoiseCongestionModel.certaintyEquivStrategy (ε n)) ∧
    (∃ ε : ℕ → ℝ, (ε =O[Filter.atTop] fun n : ℕ ↦ 1 / Real.sqrt n) ∧ ∀ {n : ℕ}, 0 < n →
      finiteNoiseCongestionModel.IsProblemSolution n
        (finiteNoiseCongestionModel.quantCertaintyEquivStrategy (nearestQuantizer (Fin 2) n))
        (ε n)) := by
  refine ⟨isBoxLipschitz_finiteNoiseCongestionModel,
    isMeanFieldLipschitz_finiteNoiseCongestionModel, ?_, ?_,
    finiteNoiseCongestionModel.isBigO_integral_norm_barF_sub_hatF
      (fun k ↦ canonicalInit) (fun k ↦ canonicalNoise)
      finiteNoiseCongestionModel.isPopulationRealization_canonical 0
      (fun _ ↦ finiteNoiseCongestionModel.initLaw)
      (fun _ ↦ finiteNoiseCongestionModel.initLaw_mem_discreteSimplex) (fun _ ↦ id),
    finiteNoiseCongestionModel.exists_lipschitz_hatV_unitCube_of_isBoxLipschitz
      isBoxLipschitz_finiteNoiseCongestionModel,
    finiteNoiseCongestionModel.certaintyEquivalence_canonical_isBigO
      isMeanFieldLipschitz_finiteNoiseCongestionModel,
    finiteNoiseCongestionModel.quantizedCertaintyEquivalence_canonical_isBigO
      isMeanFieldLipschitz_finiteNoiseCongestionModel⟩
  · intro z
    have hval : finiteNoiseCongestionModel.transProb 0 1 0 1 z = 1 / 2 := by
      rw [MeanFieldModel.transProb_def]
      have hset : {w : Fin 2 | finiteNoiseCongestionModel.step 0 0 1 w z = 1} = {(1 : Fin 2)} := by
        ext w; fin_cases w <;> simp [finiteNoiseCongestionModel]
      rw [hset]
      change (TauCeti.Probability.empiricalMeasureOfFintype (id : Fin 2 → Fin 2) :
        Measure (Fin 2)).real {(1 : Fin 2)} = 1 / 2
      rw [Measure.real, TauCeti.Probability.empiricalMeasureOfFintype_apply
        (measurableSet_singleton _), Fintype.card_fin, Fin.sum_univ_two]; simp
    rw [hval]; norm_num
  · norm_num [finiteNoiseCongestionModel]

end Papers.arxiv_2012_01020
