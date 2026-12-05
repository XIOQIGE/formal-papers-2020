module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaomin Li, "Webster Sequences,
   Apportionment Problems, and Just-In-Time Sequencing", arXiv:2006.16237v4,
   https://arxiv.org/abs/2006.16237, DOI: https://doi.org/10.1016/j.dam.2021.09.020. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2006_16237.Defs
public import Papers.arxiv_2006_16237.Auxiliary
public import Papers.arxiv_2006_16237.Quota
public import Mathlib.Topology.Order.Basic

import PaperLib.NumberTheory.Equidistribution.JordanSet
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Supplementary Asymptotic Error Densities and Type-I Mean Square Extrema

Supplementary formalization accompanying `arXiv:2006.16237v4` (`Papers.arxiv_2006_16237`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), establishing the
asymptotic value-density framework, the counting-error density distributions of
$E_{\widetilde{\beta}}(n)$ and $E_{\widetilde{\gamma}}(n)$, the Type-I mean square counting
deviations $D_\alpha, D_\beta, D_\gamma, \Omega$, and their sharp extremal bounds under
$\mathbb{Q}$-linear independence of $1, \alpha, \beta$.

## Main declarations

- `Papers.arxiv_2006_16237.HasValueDensity`: asymptotic frequency $\kappa$ of $f(n) = c$ on
  $\{1, \dots, N\}$, with `hasValueDensity_def`, `hasValueDensity_iff`, `HasValueDensity.unique`,
  `HasValueDensity.congr`, `hasValueDensity_zero_of_pm_one`, `tendsto_cesaro_sq_of_pm_one`, and
  `tendsto_cesaro_abs_of_pm_one`.
- `Papers.arxiv_2006_16237.tendsto_shiftFract_pair_triangle_lt`,
  `Papers.arxiv_2006_16237.tendsto_shiftFract_pair_add_lt_half`,
  `Papers.arxiv_2006_16237.tendsto_shiftFract_pair_three_halves_lt_add`: asymptotic triangle
  frequencies in $(0, 1)^2$ via Jordan-measurable equidistribution.
- `Papers.arxiv_2006_16237.errorDensity_errorCountB`,
  `Papers.arxiv_2006_16237.errorDensity_errorCountC`,
  `Papers.arxiv_2006_16237.errorDensity_def1`: exact value densities of $E_{\widetilde{\beta}}$
  and $E_{\widetilde{\gamma}}$ on $\{1, -1, 0\}$.
- `Papers.arxiv_2006_16237.countMSE`, `Papers.arxiv_2006_16237.densityTypeIA`,
  `Papers.arxiv_2006_16237.densityTypeIB`, `Papers.arxiv_2006_16237.densityTypeIC`,
  `Papers.arxiv_2006_16237.omegaTypeI`: Type-I mean square counting errors and total deviation
  $\Omega$, together with convergence and evaluation theorems (`tendsto_countMSE_A`,
  `densityTypeIA_eq_zero`, `tendsto_countMSE_B`, `densityTypeIB_eq`, `tendsto_countMSE_C`,
  `densityTypeIC_eq`, `tendsto_omegaTypeI_sq`, `tendsto_omegaTypeI_abs`).
- `Papers.arxiv_2006_16237.typeI_extrema`,
  `Papers.arxiv_2006_16237.exists_abcCondition_densityTypeIB_lt`,
  `Papers.arxiv_2006_16237.exists_abcCondition_densityTypeIB_gt`: sharp bounds
  $0 < D_\beta < 1/8$, $1/8 < D_\gamma < 1/4$, invariance $\Omega = 1/4$, and boundary witnesses.

## Mathematical summary

- Asymptotic value-density framework: `HasValueDensity`, `hasValueDensity_def`,
  `hasValueDensity_iff`, `hasValueDensity_zero_of_pm_one`, `tendsto_cesaro_sq_of_pm_one`,
  `tendsto_cesaro_abs_of_pm_one`.
- Equidistribution hypothesis: `(hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β]))`.
- Counting-error densities for $E_{\widetilde{\beta}}$ and $E_{\widetilde{\gamma}}$:
  `tendsto_shiftFract_pair_triangle_lt`, `tendsto_shiftFract_pair_add_lt_half`,
  `tendsto_shiftFract_pair_three_halves_lt_add`, `hasValueDensity_errorCountB_one`,
  `hasValueDensity_errorCountB_neg_one`, `hasValueDensity_errorCountB_zero`,
  `errorDensity_errorCountB`, `hasValueDensity_errorCountC_one`,
  `hasValueDensity_errorCountC_neg_one`, `hasValueDensity_errorCountC_zero`,
  `errorDensity_errorCountC`, `errorDensity_def1`.
- Type-I mean square counting deviations and total deviation: `countMSE`, `densityTypeIA`,
  `densityTypeIB`, `densityTypeIC`, `omegaTypeI`, `tendsto_countMSE_A`, `densityTypeIA_eq_zero`,
  `tendsto_countMSE_B`, `densityTypeIB_eq`, `tendsto_countMSE_C`, `densityTypeIC_eq`,
  `tendsto_omegaTypeI_sq`, `tendsto_omegaTypeI_abs`.
- Extremal bounds and boundary witnesses: `AbcCondition.two_alpha_add_beta_lt_one`,
  `abcCondition_of_two_alpha_add_beta_lt_one`, `densityTypeIB_pos`,
  `densityTypeIB_lt_one_eighth`, `one_eighth_lt_densityTypeIC`, `densityTypeIC_lt_one_fourth`,
  `omegaTypeI_eq_one_fourth`, `typeI_extrema`, `exists_abcCondition_densityTypeIB_lt`,
  `exists_abcCondition_densityTypeIB_gt`.
-/

public section

namespace Papers.arxiv_2006_16237

open scoped BigOperators

/-! ### Asymptotic value density and `{-1, 0, 1}` Cesàro toolkit -/

/-- Asymptotic density (or probability) $\kappa$ with which $f(n) = c$ holds over
$n \in \{1, \dots, N\}$ as $N \to \infty$. -/
noncomputable def HasValueDensity {ι : Type*} (f : ℕ → ι) (c : ι) (κ : ℝ) : Prop :=
  Filter.Tendsto
    (fun N : ℕ ↦
      ((@Finset.filter ℕ (fun n ↦ f n = c) (fun _ ↦ Classical.propDecidable _)
        (Finset.Icc 1 N)).card : ℝ) / (N : ℝ))
    Filter.atTop (nhds κ)

/-- Definitional unfolding of `HasValueDensity`. -/
theorem hasValueDensity_def {ι : Type*} (f : ℕ → ι) (c : ι) (κ : ℝ) :
    HasValueDensity f c κ ↔
      Filter.Tendsto
        (fun N : ℕ ↦
          ((@Finset.filter ℕ (fun n ↦ f n = c) (fun _ ↦ Classical.propDecidable _)
            (Finset.Icc 1 N)).card : ℝ) / (N : ℝ))
        Filter.atTop (nhds κ) :=
  Iff.rfl

/-- Expresses `HasValueDensity f c κ` using any `DecidablePred` instance on `fun n ↦ f n = c`. -/
theorem hasValueDensity_iff {ι : Type*} (f : ℕ → ι) (c : ι) (κ : ℝ)
    [inst : DecidablePred fun n ↦ f n = c] :
    HasValueDensity f c κ ↔
      Filter.Tendsto
        (fun N : ℕ ↦ (((Finset.Icc 1 N).filter fun n ↦ f n = c).card : ℝ) / (N : ℝ))
        Filter.atTop (nhds κ) := by
  rw [hasValueDensity_def]
  exact Subsingleton.elim (fun _ ↦ Classical.propDecidable _) inst ▸ Iff.rfl

/-- Uniqueness of asymptotic value density. -/
theorem HasValueDensity.unique {ι : Type*} {f : ℕ → ι} {c : ι} {κ₁ κ₂ : ℝ}
    (h₁ : HasValueDensity f c κ₁) (h₂ : HasValueDensity f c κ₂) : κ₁ = κ₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Congruence of `HasValueDensity` under pointwise equivalence of level sets on $n \ge 1$. -/
theorem HasValueDensity.congr {ι₁ ι₂ : Type*} {f : ℕ → ι₁} {g : ℕ → ι₂} {c : ι₁} {d : ι₂}
    {κ : ℝ} (hfg : ∀ n : ℕ, 1 ≤ n → (f n = c ↔ g n = d)) (hf : HasValueDensity f c κ) :
    HasValueDensity g d κ := by
  classical
  rw [hasValueDensity_iff] at hf ⊢
  refine hf.congr fun N ↦ ?_
  have hfilt : ((Finset.Icc 1 N).filter fun n ↦ f n = c) =
      (Finset.Icc 1 N).filter fun n ↦ g n = d :=
    Finset.filter_congr fun n hn ↦ hfg n (Finset.mem_Icc.mp hn).1
  rw [hfilt]

/-- If $f : \mathbb{N} \to \mathbb{Z}$ takes values only in $\{1, -1, 0\}$ for $n \ge 1$, with
densities $p_1$ at $1$ and $p_2$ at $-1$, then $f$ has density $1 - p_1 - p_2$ at $0$. -/
theorem hasValueDensity_zero_of_pm_one {f : ℕ → ℤ} {p₁ p₂ : ℝ}
    (hf : ∀ n : ℕ, 1 ≤ n → f n = 1 ∨ f n = -1 ∨ f n = 0)
    (h₁ : HasValueDensity f 1 p₁) (h₂ : HasValueDensity f (-1) p₂) :
    HasValueDensity f 0 (1 - p₁ - p₂) := by
  rw [hasValueDensity_iff] at h₁ h₂ ⊢
  have hlim : Filter.Tendsto
      (fun N : ℕ ↦ (1 : ℝ) -
        (((Finset.Icc 1 N).filter fun n ↦ f n = 1).card : ℝ) / (N : ℝ) -
        (((Finset.Icc 1 N).filter fun n ↦ f n = -1).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds (1 - p₁ - p₂)) :=
    (tendsto_const_nhds.sub h₁).sub h₂
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  set S₁ := (Finset.Icc 1 N).filter fun n ↦ f n = 1
  set S₂ := (Finset.Icc 1 N).filter fun n ↦ f n = -1
  set S₀ := (Finset.Icc 1 N).filter fun n ↦ f n = 0
  have hdisj₁₂ : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun n hn₁ hn₂ ↦ by
    have := (Finset.mem_filter.mp hn₁).2; have := (Finset.mem_filter.mp hn₂).2; omega
  have hdisj₁₂₀ : Disjoint (S₁ ∪ S₂) S₀ := Finset.disjoint_left.mpr fun n hn₁₂ hn₀ ↦ by
    have h0 := (Finset.mem_filter.mp hn₀).2
    rcases Finset.mem_union.mp hn₁₂ with hn₁ | hn₂
    · have := (Finset.mem_filter.mp hn₁).2; omega
    · have := (Finset.mem_filter.mp hn₂).2; omega
  have hunion : S₁ ∪ S₂ ∪ S₀ = Finset.Icc 1 N := by
    ext n
    simp only [S₁, S₂, S₀, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h ↦ by rcases h with (⟨hn, _⟩ | ⟨hn, _⟩) | ⟨hn, _⟩ <;> exact hn, fun hn ↦ ?_⟩
    rcases hf n (Finset.mem_Icc.mp hn).1 with h | h | h
    · exact Or.inl (Or.inl ⟨hn, h⟩)
    · exact Or.inl (Or.inr ⟨hn, h⟩)
    · exact Or.inr ⟨hn, h⟩
  have hcard : S₁.card + S₂.card + S₀.card = N := by
    have hc := congr_arg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj₁₂₀, Finset.card_union_of_disjoint hdisj₁₂,
      Nat.card_Icc] at hc
    omega
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcardR : (S₀.card : ℝ) = (N : ℝ) - (S₁.card : ℝ) - (S₂.card : ℝ) := by
    have : (S₁.card : ℝ) + (S₂.card : ℝ) + (S₀.card : ℝ) = (N : ℝ) := by exact_mod_cast hcard
    linarith
  rw [hcardR, sub_div, sub_div, div_self hN0]

/-- If $f : \mathbb{N} \to \mathbb{Z}$ takes values only in $\{1, -1, 0\}$ for $n \ge 1$, with
densities $p_1$ at $1$ and $p_2$ at $-1$, then the Cesàro mean of $f(n)^2$ converges to
$p_1 + p_2$. -/
theorem tendsto_cesaro_sq_of_pm_one {f : ℕ → ℤ} {p₁ p₂ : ℝ}
    (hf : ∀ n : ℕ, 1 ≤ n → f n = 1 ∨ f n = -1 ∨ f n = 0)
    (h₁ : HasValueDensity f 1 p₁) (h₂ : HasValueDensity f (-1) p₂) :
    Filter.Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, (f n : ℝ) ^ 2) / (N : ℝ))
      Filter.atTop (nhds (p₁ + p₂)) := by
  rw [hasValueDensity_iff] at h₁ h₂
  refine (h₁.add h₂).congr fun N ↦ ?_
  have hsum : ∑ n ∈ Finset.Icc 1 N, (f n : ℝ) ^ 2 =
      (((Finset.Icc 1 N).filter fun n ↦ f n = 1).card : ℝ) +
      (((Finset.Icc 1 N).filter fun n ↦ f n = -1).card : ℝ) := by
    rw [Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum,
      ← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl fun n hn ↦ ?_).symm
    rcases hf n (Finset.mem_Icc.mp hn).1 with h | h | h <;> simp [h]
  rw [hsum, add_div]

/-- If $f : \mathbb{N} \to \mathbb{Z}$ takes values only in $\{1, -1, 0\}$ for $n \ge 1$, with
densities $p_1$ at $1$ and $p_2$ at $-1$, then the Cesàro mean of $|f(n)|$ converges to
$p_1 + p_2$. -/
theorem tendsto_cesaro_abs_of_pm_one {f : ℕ → ℤ} {p₁ p₂ : ℝ}
    (hf : ∀ n : ℕ, 1 ≤ n → f n = 1 ∨ f n = -1 ∨ f n = 0)
    (h₁ : HasValueDensity f 1 p₁) (h₂ : HasValueDensity f (-1) p₂) :
    Filter.Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, |(f n : ℝ)|) / (N : ℝ))
      Filter.atTop (nhds (p₁ + p₂)) := by
  refine (tendsto_cesaro_sq_of_pm_one hf h₁ h₂).congr fun N ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rcases hf n (Finset.mem_Icc.mp hn).1 with h | h | h <;> simp [h]

/-! ### Jordan-measurable right-triangle frequencies in `(0, 1)²` -/

private lemma irrational_triple_of_linearIndependent {α β : ℝ}
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β])) :
    Irrational α ∧ Irrational β ∧ Irrational (1 - α - β) := by
  have hiff := Fintype.linearIndependent_iff.mp hli
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun ⟨r, hr⟩ ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
  · have hsum : ∑ i : Fin 3, ![-r, 1, 0] i • (Fin.cons (1 : ℝ) ![α, β] : Fin 3 → ℝ) i = 0 := by
      rw [Fin.sum_univ_three]
      change (-r : ℚ) • (1 : ℝ) + (1 : ℚ) • α + (0 : ℚ) • β = 0
      simp only [Rat.smul_def]; push_cast; linarith
    exact one_ne_zero (hiff ![-r, 1, 0] hsum 1)
  · have hsum : ∑ i : Fin 3, ![-r, 0, 1] i • (Fin.cons (1 : ℝ) ![α, β] : Fin 3 → ℝ) i = 0 := by
      rw [Fin.sum_univ_three]
      change (-r : ℚ) • (1 : ℝ) + (0 : ℚ) • α + (1 : ℚ) • β = 0
      simp only [Rat.smul_def]; push_cast; linarith
    exact one_ne_zero (hiff ![-r, 0, 1] hsum 2)
  · have hsum :
        ∑ i : Fin 3, ![1 - r, -1, -1] i • (Fin.cons (1 : ℝ) ![α, β] : Fin 3 → ℝ) i = 0 := by
      rw [Fin.sum_univ_three]
      change (1 - r : ℚ) • (1 : ℝ) + (-1 : ℚ) • α + (-1 : ℚ) • β = 0
      simp only [Rat.smul_def]; push_cast; linarith
    have h0 := hiff ![1 - r, -1, -1] hsum 1
    simp at h0

private lemma intervalIntegral_affine (p q u v : ℝ) :
    ∫ x in u..v, (p * x + q) = (p * (v ^ 2 / 2) + q * v) - (p * (u ^ 2 / 2) + q * u) := by
  have hderiv : ∀ x ∈ Set.uIcc u v,
      HasDerivAt (fun t : ℝ ↦ p * (t ^ 2 / 2) + q * t) (p * x + q) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
      simpa using (hasDerivAt_pow 2 x).div_const 2
    have h2 : HasDerivAt (fun t : ℝ ↦ q * t) q x := by
      simpa using (hasDerivAt_id x).const_mul q
    exact (h1.const_mul p).add h2
  have hint : IntervalIntegrable (fun x : ℝ ↦ p * x + q) MeasureTheory.volume u v :=
    ((continuous_const.mul continuous_id).add continuous_const).intervalIntegrable u v
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

private lemma intervalIntegral_zero_one_indicator_Ioo {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hv : v ≤ 1) (g : ℝ → ℝ) :
    ∫ x in (0 : ℝ)..1, Set.indicator (Set.Ioo u v) g x = ∫ x in u..v, g x := by
  have hsub : Set.Ioo u v ⊆ Set.Ioc 0 1 := fun x hx ↦
    ⟨lt_of_le_of_lt hu hx.1, hx.2.le.trans hv⟩
  rw [intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub,
    MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le huv]

private lemma measurableSet_unitCube_two :
    MeasurableSet (PaperLib.MeasureTheory.unitCube 2) := by
  rw [PaperLib.MeasureTheory.unitCube_def]
  exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

/-- Asymptotic frequency $c^2 / 2$ of pairs $(u_n, v_n)$ falling in the shifted open right
triangle $\{x > a,\, y > b,\, x + y < a + b + c\} \subseteq (0, 1)^2$ when $1, \alpha, \beta$ are
$\mathbb{Q}$-linearly independent. -/
theorem tendsto_shiftFract_pair_triangle_lt {α β : ℝ}
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β])) {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) (hac : a + c ≤ 1) (hbc : b + c ≤ 1) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (((Finset.Icc 1 N).filter fun n : ℕ ↦
          a < shiftFract α n ∧ b < shiftFract β n ∧
            shiftFract α n + shiftFract β n < a + b + c).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds (c ^ 2 / 2)) := by
  classical
  let H₀ : Set (Fin 2 → ℝ) := {x | a < ∑ i : Fin 2, ![(1 : ℝ), 0] i * x i}
  let H₁ : Set (Fin 2 → ℝ) := {x | b < ∑ i : Fin 2, ![(0 : ℝ), 1] i * x i}
  let H₂ : Set (Fin 2 → ℝ) := {x | ∑ i : Fin 2, ![(1 : ℝ), 1] i * x i < a + b + c}
  let S : Set (Fin 2 → ℝ) := PaperLib.MeasureTheory.unitCube 2 ∩ (H₀ ∩ (H₁ ∩ H₂))
  have hw₀ : (![(1 : ℝ), 0] : Fin 2 → ℝ) ≠ 0 := fun h ↦
    (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congr_fun h (0 : Fin 2))
  have hw₁ : (![(0 : ℝ), 1] : Fin 2 → ℝ) ≠ 0 := fun h ↦
    (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congr_fun h (1 : Fin 2))
  have hw₂ : (![(1 : ℝ), 1] : Fin 2 → ℝ) ≠ 0 := fun h ↦
    (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congr_fun h (0 : Fin 2))
  have hfr : MeasureTheory.volume (frontier S) = 0 :=
    Real.volume_frontier_inter_eq_zero (Real.volume_frontier_unitCube_eq_zero 2)
      (Real.volume_frontier_inter_eq_zero (Real.volume_frontier_halfSpace_gt_eq_zero hw₀ a)
        (Real.volume_frontier_inter_eq_zero (Real.volume_frontier_halfSpace_gt_eq_zero hw₁ b)
          (Real.volume_frontier_halfSpace_lt_eq_zero hw₂ (a + b + c))))
  have hmem_S : ∀ x y : ℝ, ![x, y] ∈ S ↔
      (0 ≤ x ∧ x < 1 ∧ 0 ≤ y ∧ y < 1) ∧ a < x ∧ b < y ∧ x + y < a + b + c := by
    intro x y
    simp only [S, H₀, H₁, H₂, Set.mem_inter_iff, PaperLib.MeasureTheory.mem_unitCube,
      Set.mem_Ico, Set.mem_ofPred_eq, Fin.forall_fin_two, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero, zero_add,
      and_assoc]
  have hSm : MeasurableSet S := by
    have hopen₀ : IsOpen H₀ := isOpen_lt continuous_const
      (continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i))
    have hopen₁ : IsOpen H₁ := isOpen_lt continuous_const
      (continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i))
    have hopen₂ : IsOpen H₂ := isOpen_lt
      (continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)) continuous_const
    exact measurableSet_unitCube_two.inter
      (hopen₀.measurableSet.inter (hopen₁.measurableSet.inter hopen₂.measurableSet))
  have hvol : MeasureTheory.volume.real S = c ^ 2 / 2 := by
    rw [Real.volume_real_fin_two_eq_integral Set.inter_subset_left hSm]
    have hinner : ∀ x : ℝ, (∫ y in (0 : ℝ)..1, Set.indicator S (fun _ ↦ (1 : ℝ)) ![x, y]) =
        Set.indicator (Set.Ioo a (a + c)) (fun t ↦ (-1) * t + (a + c)) x := by
      intro x
      by_cases hx : x ∈ Set.Ioo a (a + c)
      · rw [Set.indicator_of_mem hx]
        have hind : (fun y : ℝ ↦ Set.indicator S (fun _ ↦ (1 : ℝ)) ![x, y]) =
            Set.indicator (Set.Ioo b (a + b + c - x)) (fun _ ↦ (1 : ℝ)) := by
          ext y
          have hiff : ![x, y] ∈ S ↔ y ∈ Set.Ioo b (a + b + c - x) := by
            rw [hmem_S, Set.mem_Ioo]
            refine ⟨fun h ↦ ⟨h.2.2.1, by linarith [h.2.2.2]⟩, fun hy ↦ ?_⟩
            exact ⟨⟨by linarith [hx.1], by linarith [hx.2], by linarith [hy.1],
              by linarith [hx.1, hy.2]⟩, hx.1, hy.1, by linarith [hy.2]⟩
          by_cases hy : y ∈ Set.Ioo b (a + b + c - x)
          · rw [Set.indicator_of_mem (hiff.mpr hy), Set.indicator_of_mem hy]
          · rw [Set.indicator_of_notMem (mt hiff.mp hy), Set.indicator_of_notMem hy]
        have heq_const : (fun _ : ℝ ↦ (1 : ℝ)) = fun t : ℝ ↦ (0 : ℝ) * t + 1 := by ext; ring
        rw [hind, intervalIntegral_zero_one_indicator_Ioo hb (by linarith [hx.2])
          (by linarith [hx.1]), heq_const, intervalIntegral_affine]
        ring
      · rw [Set.indicator_of_notMem hx]
        have hzero : (fun y : ℝ ↦ Set.indicator S (fun _ ↦ (1 : ℝ)) ![x, y]) = fun _ ↦ 0 := by
          ext y
          exact Set.indicator_of_notMem (fun hm ↦ hx (by
            have hm' := (hmem_S x y).mp hm
            exact ⟨hm'.2.1, by linarith [hm'.2.2.1, hm'.2.2.2]⟩)) _
        rw [hzero, intervalIntegral.integral_zero]
    have houter :
        (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, Set.indicator S (fun _ ↦ (1 : ℝ)) ![x, y]) =
          ∫ x in (0 : ℝ)..1, Set.indicator (Set.Ioo a (a + c)) (fun t ↦ (-1) * t + (a + c)) x :=
      intervalIntegral.integral_congr fun x _ ↦ hinner x
    rw [houter, intervalIntegral_zero_one_indicator_Ioo ha (by linarith) hac,
      intervalIntegral_affine]
    ring
  have hcesaro := Real.tendsto_cesaro_mem_of_isEquidistributedModOneMulti_of_volume_frontier_eq_zero
    (isEquidistributedModOneMulti_shiftFract_pair hli) (S := S) Set.inter_subset_left hfr
  rw [hvol] at hcesaro
  refine hcesaro.congr fun N ↦ ?_
  have hfilt : ((Finset.Icc 1 N).filter fun n : ℕ ↦
      (fun i : Fin 2 ↦ Int.fract (![(n : ℝ) * α + 1 / 2, (n : ℝ) * β + 1 / 2] i)) ∈ S) =
      (Finset.Icc 1 N).filter fun n : ℕ ↦
        a < shiftFract α n ∧ b < shiftFract β n ∧
          shiftFract α n + shiftFract β n < a + b + c := by
    refine Finset.filter_congr fun n _ ↦ ?_
    have hvec : (fun i : Fin 2 ↦ Int.fract (![(n : ℝ) * α + 1 / 2, (n : ℝ) * β + 1 / 2] i)) =
        ![shiftFract α n, shiftFract β n] := by
      ext i; fin_cases i <;> simp [shiftFract_def]
    rw [hvec, hmem_S]
    exact ⟨fun ⟨_, ha', hb', hc'⟩ ↦ ⟨ha', hb', hc'⟩, fun ⟨ha', hb', hc'⟩ ↦
      ⟨⟨shiftFract_nonneg α n, shiftFract_lt_one α n, shiftFract_nonneg β n,
        shiftFract_lt_one β n⟩, ha', hb', hc'⟩⟩
  rw [hfilt]

/-- Asymptotic frequency $1 / 8$ of the lower corner triangle
$\{n \in \{1, \dots, N\} : u_n + v_n < 1 / 2\}$ when $1, \alpha, \beta$ are
$\mathbb{Q}$-linearly independent. -/
theorem tendsto_shiftFract_pair_add_lt_half {α β : ℝ}
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β])) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (((Finset.Icc 1 N).filter fun n : ℕ ↦
          shiftFract α n + shiftFract β n < 1 / 2).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds (1 / 8)) := by
  obtain ⟨hα, hβ, _⟩ := irrational_triple_of_linearIndependent hli
  have htri := tendsto_shiftFract_pair_triangle_lt hli (a := 0) (b := 0) (c := 1 / 2)
    le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num)
  rw [show (1 / 2 : ℝ) ^ 2 / 2 = 1 / 8 by norm_num] at htri
  refine htri.congr fun N ↦ ?_
  have hfilt : ((Finset.Icc 1 N).filter fun n : ℕ ↦
      0 < shiftFract α n ∧ 0 < shiftFract β n ∧
        shiftFract α n + shiftFract β n < 0 + 0 + 1 / 2) =
      (Finset.Icc 1 N).filter fun n : ℕ ↦ shiftFract α n + shiftFract β n < 1 / 2 := by
    refine Finset.filter_congr fun n _ ↦ ?_
    simp only [zero_add]
    exact ⟨fun h ↦ h.2.2, fun h ↦
      ⟨shiftFract_pos_of_irrational hα n, shiftFract_pos_of_irrational hβ n, h⟩⟩
  rw [hfilt]

/-- Asymptotic frequency $1 / 8$ of the upper corner triangle
$\{n \in \{1, \dots, N\} : 3 / 2 < u_n + v_n\}$ when $1, \alpha, \beta$ are
$\mathbb{Q}$-linearly independent. -/
theorem tendsto_shiftFract_pair_three_halves_lt_add {α β : ℝ}
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β])) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (((Finset.Icc 1 N).filter fun n : ℕ ↦
          3 / 2 < shiftFract α n + shiftFract β n).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds (1 / 8)) := by
  classical
  let H : Set (Fin 2 → ℝ) := {x | 3 / 2 < ∑ i : Fin 2, ![(1 : ℝ), 1] i * x i}
  let S : Set (Fin 2 → ℝ) := PaperLib.MeasureTheory.unitCube 2 ∩ H
  have hw : (![(1 : ℝ), 1] : Fin 2 → ℝ) ≠ 0 := fun h ↦
    (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congr_fun h (0 : Fin 2))
  have hfr : MeasureTheory.volume (frontier S) = 0 :=
    Real.volume_frontier_inter_eq_zero (Real.volume_frontier_unitCube_eq_zero 2)
      (Real.volume_frontier_halfSpace_gt_eq_zero hw (3 / 2))
  have hmem_S : ∀ x y : ℝ, ![x, y] ∈ S ↔ (0 ≤ x ∧ x < 1 ∧ 0 ≤ y ∧ y < 1) ∧ 3 / 2 < x + y := by
    intro x y
    simp only [S, H, Set.mem_inter_iff, PaperLib.MeasureTheory.mem_unitCube, Set.mem_Ico,
      Set.mem_ofPred_eq, Fin.forall_fin_two, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul, and_assoc]
  have hSm : MeasurableSet S :=
    measurableSet_unitCube_two.inter (isOpen_lt continuous_const
      (continuous_finsetSum _ fun i _ ↦
        continuous_const.mul (continuous_apply i))).measurableSet
  have hvol : MeasureTheory.volume.real S = 1 / 8 := by
    rw [Real.volume_real_fin_two_eq_integral Set.inter_subset_left hSm]
    have hinner : ∀ x : ℝ, (∫ y in (0 : ℝ)..1, Set.indicator S (fun _ ↦ (1 : ℝ)) ![x, y]) =
        Set.indicator (Set.Ioo (1 / 2) 1) (fun t ↦ (1 : ℝ) * t + (-1 / 2)) x := by
      intro x
      by_cases hx : x ∈ Set.Ioo (1 / 2 : ℝ) 1
      · rw [Set.indicator_of_mem hx]
        have hind : (fun y : ℝ ↦ Set.indicator S (fun _ ↦ (1 : ℝ)) ![x, y]) =
            Set.indicator (Set.Ioo (3 / 2 - x) 1) (fun _ ↦ (1 : ℝ)) := by
          ext y
          have hiff : ![x, y] ∈ S ↔ y ∈ Set.Ioo (3 / 2 - x) 1 := by
            rw [hmem_S, Set.mem_Ioo]
            refine ⟨fun h ↦ ⟨by linarith [h.2], h.1.2.2.2⟩, fun hy ↦ ?_⟩
            exact ⟨⟨by linarith [hx.1], hx.2, by linarith [hx.2, hy.1], hy.2⟩,
              by linarith [hy.1]⟩
          by_cases hy : y ∈ Set.Ioo (3 / 2 - x) 1
          · rw [Set.indicator_of_mem (hiff.mpr hy), Set.indicator_of_mem hy]
          · rw [Set.indicator_of_notMem (mt hiff.mp hy), Set.indicator_of_notMem hy]
        have heq_const : (fun _ : ℝ ↦ (1 : ℝ)) = fun t : ℝ ↦ (0 : ℝ) * t + 1 := by ext; ring
        rw [hind, intervalIntegral_zero_one_indicator_Ioo (by linarith [hx.2])
          (by linarith [hx.1]) le_rfl, heq_const, intervalIntegral_affine]
        ring
      · rw [Set.indicator_of_notMem hx]
        have hzero : (fun y : ℝ ↦ Set.indicator S (fun _ ↦ (1 : ℝ)) ![x, y]) = fun _ ↦ 0 := by
          ext y
          exact Set.indicator_of_notMem (fun hm ↦ hx (by
            have hm' := (hmem_S x y).mp hm
            exact ⟨by linarith [hm'.1.2.2.2, hm'.2], hm'.1.2.1⟩)) _
        rw [hzero, intervalIntegral.integral_zero]
    have houter :
        (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, Set.indicator S (fun _ ↦ (1 : ℝ)) ![x, y]) =
          ∫ x in (0 : ℝ)..1, Set.indicator (Set.Ioo (1 / 2) 1)
            (fun t ↦ (1 : ℝ) * t + (-1 / 2)) x :=
      intervalIntegral.integral_congr fun x _ ↦ hinner x
    rw [houter, intervalIntegral_zero_one_indicator_Ioo (by norm_num) (by norm_num) le_rfl,
      intervalIntegral_affine]
    norm_num
  have hcesaro := Real.tendsto_cesaro_mem_of_isEquidistributedModOneMulti_of_volume_frontier_eq_zero
    (isEquidistributedModOneMulti_shiftFract_pair hli) (S := S) Set.inter_subset_left hfr
  rw [hvol] at hcesaro
  refine hcesaro.congr fun N ↦ ?_
  have hfilt : ((Finset.Icc 1 N).filter fun n : ℕ ↦
      (fun i : Fin 2 ↦ Int.fract (![(n : ℝ) * α + 1 / 2, (n : ℝ) * β + 1 / 2] i)) ∈ S) =
      (Finset.Icc 1 N).filter fun n : ℕ ↦ 3 / 2 < shiftFract α n + shiftFract β n := by
    refine Finset.filter_congr fun n _ ↦ ?_
    have hvec : (fun i : Fin 2 ↦ Int.fract (![(n : ℝ) * α + 1 / 2, (n : ℝ) * β + 1 / 2] i)) =
        ![shiftFract α n, shiftFract β n] := by
      ext i; fin_cases i <;> simp [shiftFract_def]
    rw [hvec, hmem_S]
    exact ⟨fun ⟨_, hgt⟩ ↦ hgt, fun hgt ↦
      ⟨⟨shiftFract_nonneg α n, shiftFract_lt_one α n, shiftFract_nonneg β n,
        shiftFract_lt_one β n⟩, hgt⟩⟩
  rw [hfilt]

/-! ### Asymptotic error densities of `E_β̃` and `E_γ̃` -/

/-- Under `AbcCondition α β γ` and $\mathbb{Q}$-linear independence of $1, \alpha, \beta$,
`errorCountB α β` takes the value $1$ with asymptotic density $\alpha \beta / 2$. -/
theorem hasValueDensity_errorCountB_one {α β γ : ℝ} (h : AbcCondition α β γ)
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β])) :
    HasValueDensity (errorCountB α β) 1 (α * β / 2) := by
  rw [hasValueDensity_iff]
  have hbox := tendsto_shiftFract_pair_mem_Ioo hli
    (a₁ := 1 - α) (b₁ := 1) (a₂ := 1 - β / 2) (b₂ := 1)
    (by linarith [h.alpha_lt_one]) (by linarith [h.alpha_pos]) le_rfl
    (by linarith [h.beta_lt_half]) (by linarith [h.beta_pos]) le_rfl
  rw [show (1 - (1 - α)) * (1 - (1 - β / 2)) = α * β / 2 by ring] at hbox
  refine hbox.congr fun N ↦ ?_
  have hfilt : ((Finset.Icc 1 N).filter fun n : ℕ ↦
      1 - α < shiftFract α n ∧ shiftFract α n < 1 ∧
        1 - β / 2 < shiftFract β n ∧ shiftFract β n < 1) =
      (Finset.Icc 1 N).filter fun n : ℕ ↦ errorCountB α β n = 1 := by
    refine Finset.filter_congr fun n _ ↦ ?_
    rw [errorCountB_eq_one_iff h n]
    exact ⟨fun ⟨hu, _, hv, _⟩ ↦ ⟨hu, hv⟩,
      fun ⟨hu, hv⟩ ↦ ⟨hu, shiftFract_lt_one α n, hv, shiftFract_lt_one β n⟩⟩
  rw [hfilt]

/-- Under `AbcCondition α β γ` and $\mathbb{Q}$-linear independence of $1, \alpha, \beta$,
`errorCountB α β` takes the value $-1$ with asymptotic density $\alpha \beta / 2$. -/
theorem hasValueDensity_errorCountB_neg_one {α β γ : ℝ} (h : AbcCondition α β γ)
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β])) :
    HasValueDensity (errorCountB α β) (-1) (α * β / 2) := by
  rw [hasValueDensity_iff]
  have hbox := tendsto_shiftFract_pair_mem_Ioo hli
    (a₁ := 0) (b₁ := α) (a₂ := 0) (b₂ := β / 2)
    le_rfl h.alpha_pos h.alpha_lt_one.le le_rfl (by linarith [h.beta_pos])
    (by linarith [h.beta_lt_half])
  rw [show (α - 0) * (β / 2 - 0) = α * β / 2 by ring] at hbox
  refine hbox.congr fun N ↦ ?_
  have hfilt : ((Finset.Icc 1 N).filter fun n : ℕ ↦
      0 < shiftFract α n ∧ shiftFract α n < α ∧
        0 < shiftFract β n ∧ shiftFract β n < β / 2) =
      (Finset.Icc 1 N).filter fun n : ℕ ↦ errorCountB α β n = -1 := by
    refine Finset.filter_congr fun n _ ↦ ?_
    rw [errorCountB_eq_neg_one_iff h n]
    exact ⟨fun ⟨_, hu, _, hv⟩ ↦ ⟨hu, hv⟩, fun ⟨hu, hv⟩ ↦
      ⟨shiftFract_pos_of_irrational h.irrational_alpha n, hu,
        shiftFract_pos_of_irrational h.irrational_beta n, hv⟩⟩
  rw [hfilt]

/-- Under `AbcCondition α β γ` and $\mathbb{Q}$-linear independence of $1, \alpha, \beta$,
`errorCountB α β` takes the value $0$ with asymptotic density $1 - \alpha \beta$. -/
theorem hasValueDensity_errorCountB_zero {α β γ : ℝ} (h : AbcCondition α β γ)
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β])) :
    HasValueDensity (errorCountB α β) 0 (1 - α * β) := by
  have h0 := hasValueDensity_zero_of_pm_one (fun n _ ↦ errorCountB_mem_values h n)
    (hasValueDensity_errorCountB_one h hli) (hasValueDensity_errorCountB_neg_one h hli)
  rwa [show 1 - α * β / 2 - α * β / 2 = 1 - α * β by ring] at h0

/-- Complete value-density distribution of `errorCountB α β` on $\{1, -1, 0\}$. -/
theorem errorDensity_errorCountB {α β γ : ℝ} (h : AbcCondition α β γ)
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β])) :
    HasValueDensity (errorCountB α β) 1 (α * β / 2) ∧
      HasValueDensity (errorCountB α β) (-1) (α * β / 2) ∧
      HasValueDensity (errorCountB α β) 0 (1 - α * β) :=
  ⟨hasValueDensity_errorCountB_one h hli, hasValueDensity_errorCountB_neg_one h hli,
    hasValueDensity_errorCountB_zero h hli⟩

private lemma tendsto_filter_sdiff {P Q R : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    [DecidablePred R] {L₁ L₂ : ℝ}
    (hdisj : ∀ n : ℕ, 1 ≤ n → ¬(Q n ∧ R n))
    (hiff : ∀ n : ℕ, 1 ≤ n → (P n ↔ Q n ∨ R n))
    (hP : Filter.Tendsto (fun N : ℕ ↦ (((Finset.Icc 1 N).filter P).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds L₁))
    (hQ : Filter.Tendsto (fun N : ℕ ↦ (((Finset.Icc 1 N).filter Q).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds L₂)) :
    Filter.Tendsto (fun N : ℕ ↦ (((Finset.Icc 1 N).filter R).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds (L₁ - L₂)) := by
  refine (hP.sub hQ).congr fun N ↦ ?_
  have hunion : (Finset.Icc 1 N).filter P =
      (Finset.Icc 1 N).filter Q ∪ (Finset.Icc 1 N).filter R := by
    ext n
    simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun ⟨hn, hp⟩ ↦ ((hiff n (Finset.mem_Icc.mp hn).1).mp hp).imp
      (fun hq ↦ ⟨hn, hq⟩) (fun hr ↦ ⟨hn, hr⟩),
      fun h ↦ h.elim (fun ⟨hn, hq⟩ ↦ ⟨hn, (hiff n (Finset.mem_Icc.mp hn).1).mpr (Or.inl hq)⟩)
        (fun ⟨hn, hr⟩ ↦ ⟨hn, (hiff n (Finset.mem_Icc.mp hn).1).mpr (Or.inr hr)⟩)⟩
  have hd : Disjoint ((Finset.Icc 1 N).filter Q) ((Finset.Icc 1 N).filter R) :=
    Finset.disjoint_left.mpr fun n hq hr ↦
      hdisj n (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
        ⟨(Finset.mem_filter.mp hq).2, (Finset.mem_filter.mp hr).2⟩
  have hcard : (((Finset.Icc 1 N).filter R).card : ℝ) =
      (((Finset.Icc 1 N).filter P).card : ℝ) - (((Finset.Icc 1 N).filter Q).card : ℝ) := by
    have hc := congr_arg Finset.card hunion
    rw [Finset.card_union_of_disjoint hd] at hc
    have hcR : (((Finset.Icc 1 N).filter P).card : ℝ) =
        (((Finset.Icc 1 N).filter Q).card : ℝ) + (((Finset.Icc 1 N).filter R).card : ℝ) := by
      exact_mod_cast hc
    linarith
  rw [hcard, sub_div]

/-- Under `AbcCondition α β γ` and $\mathbb{Q}$-linear independence of $1, \alpha, \beta$,
`errorCountC α β γ` takes the value $1$ with asymptotic density $1 / 8 - \alpha \beta / 2$. -/
theorem hasValueDensity_errorCountC_one {α β γ : ℝ} (h : AbcCondition α β γ)
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β])) :
    HasValueDensity (errorCountC α β γ) 1 (1 / 8 - α * β / 2) := by
  rw [hasValueDensity_iff]
  have hB := (hasValueDensity_iff (errorCountB α β) 1 (α * β / 2)).mp
    (hasValueDensity_errorCountB_one h hli)
  refine tendsto_filter_sdiff ?_ ?_ (tendsto_shiftFract_pair_three_halves_lt_add hli) hB
  · intro n _ ⟨hb, hc⟩
    rw [errorCountB_eq_one_iff h n] at hb
    rw [errorCountC_eq_one_iff h n] at hc
    rcases hc.2 with hu | hv <;> linarith [hb.1, hb.2]
  · intro n _
    rw [errorCountB_eq_one_iff h n, errorCountC_eq_one_iff h n]
    have hab := h.alpha_add_half_beta_lt_half
    have hu1 := shiftFract_lt_one α n
    have hv1 := shiftFract_lt_one β n
    have hne_u := shiftFract_ne_one_sub_alpha h.irrational_alpha n
    have hne_v := shiftFract_ne_one_sub_half_alpha h.irrational_beta n
    constructor
    · intro hgt
      by_cases hbox : 1 - α < shiftFract α n ∧ 1 - β / 2 < shiftFract β n
      · exact Or.inl hbox
      · refine Or.inr ⟨⟨hgt, by linarith⟩, ?_⟩
        rcases not_and_or.mp hbox with hu | hv
        · exact Or.inl (lt_of_le_of_ne (not_lt.mp hu) hne_u)
        · exact Or.inr (lt_of_le_of_ne (not_lt.mp hv) hne_v)
    · rintro (⟨hu, hv⟩ | ⟨⟨hgt, _⟩, _⟩)
      · linarith
      · exact hgt

/-- Under `AbcCondition α β γ` and $\mathbb{Q}$-linear independence of $1, \alpha, \beta$,
`errorCountC α β γ` takes the value $-1$ with asymptotic density $1 / 8 - \alpha \beta / 2$. -/
theorem hasValueDensity_errorCountC_neg_one {α β γ : ℝ} (h : AbcCondition α β γ)
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β])) :
    HasValueDensity (errorCountC α β γ) (-1) (1 / 8 - α * β / 2) := by
  rw [hasValueDensity_iff]
  have hB := (hasValueDensity_iff (errorCountB α β) (-1) (α * β / 2)).mp
    (hasValueDensity_errorCountB_neg_one h hli)
  refine tendsto_filter_sdiff ?_ ?_ (tendsto_shiftFract_pair_add_lt_half hli) hB
  · intro n _ ⟨hb, hc⟩
    rw [errorCountB_eq_neg_one_iff h n] at hb
    rw [errorCountC_eq_neg_one_iff h n] at hc
    rcases hc.2 with hu | hv <;> linarith [hb.1, hb.2]
  · intro n _
    rw [errorCountB_eq_neg_one_iff h n, errorCountC_eq_neg_one_iff h n]
    have hab := h.alpha_add_half_beta_lt_half
    have hu0 := shiftFract_pos_of_irrational h.irrational_alpha n
    have hv0 := shiftFract_pos_of_irrational h.irrational_beta n
    have hne_u := shiftFract_ne_alpha h.irrational_alpha n
    have hne_v := shiftFract_ne_half_alpha h.irrational_beta n
    constructor
    · intro hlt
      by_cases hbox : shiftFract α n < α ∧ shiftFract β n < β / 2
      · exact Or.inl hbox
      · refine Or.inr ⟨⟨by linarith, hlt⟩, ?_⟩
        rcases not_and_or.mp hbox with hu | hv
        · exact Or.inl (lt_of_le_of_ne (not_lt.mp hu) hne_u.symm)
        · exact Or.inr (lt_of_le_of_ne (not_lt.mp hv) hne_v.symm)
    · rintro (⟨hu, hv⟩ | ⟨⟨_, hlt⟩, _⟩)
      · linarith
      · exact hlt

/-- Under `AbcCondition α β γ` and $\mathbb{Q}$-linear independence of $1, \alpha, \beta$,
`errorCountC α β γ` takes the value $0$ with asymptotic density $3 / 4 + \alpha \beta$. -/
theorem hasValueDensity_errorCountC_zero {α β γ : ℝ} (h : AbcCondition α β γ)
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β])) :
    HasValueDensity (errorCountC α β γ) 0 (3 / 4 + α * β) := by
  have h0 := hasValueDensity_zero_of_pm_one (fun n _ ↦ errorCountC_mem_values h n)
    (hasValueDensity_errorCountC_one h hli) (hasValueDensity_errorCountC_neg_one h hli)
  rwa [show 1 - (1 / 8 - α * β / 2) - (1 / 8 - α * β / 2) = 3 / 4 + α * β by ring] at h0

/-- Complete value-density distribution of `errorCountC α β γ` on $\{1, -1, 0\}$. -/
theorem errorDensity_errorCountC {α β γ : ℝ} (h : AbcCondition α β γ)
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β])) :
    HasValueDensity (errorCountC α β γ) 1 (1 / 8 - α * β / 2) ∧
      HasValueDensity (errorCountC α β γ) (-1) (1 / 8 - α * β / 2) ∧
      HasValueDensity (errorCountC α β γ) 0 (3 / 4 + α * β) :=
  ⟨hasValueDensity_errorCountC_one h hli, hasValueDensity_errorCountC_neg_one h hli,
    hasValueDensity_errorCountC_zero h hli⟩

/-- Combined asymptotic value-density theorem for both counting-error functions
`errorCountB α β` and `errorCountC α β γ`. -/
theorem errorDensity_def1 {α β γ : ℝ} (h : AbcCondition α β γ)
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β])) :
    (HasValueDensity (errorCountB α β) 1 (α * β / 2) ∧
        HasValueDensity (errorCountB α β) (-1) (α * β / 2) ∧
        HasValueDensity (errorCountB α β) 0 (1 - α * β)) ∧
      (HasValueDensity (errorCountC α β γ) 1 (1 / 8 - α * β / 2) ∧
        HasValueDensity (errorCountC α β γ) (-1) (1 / 8 - α * β / 2) ∧
        HasValueDensity (errorCountC α β γ) 0 (3 / 4 + α * β)) :=
  ⟨errorDensity_errorCountB h hli, errorDensity_errorCountC h hli⟩

/-! ### Type-I mean square counting errors and extremal bounds -/

/-- Asymptotic mean square counting discrepancy
$\lim_{N \to \infty} \frac{1}{N} \sum_{n=1}^N (A(n) - W(n))^2$ between two subsets
$A, W \subseteq \mathbb{N}$. -/
noncomputable def countMSE (A W : Set ℕ) : ℝ :=
  Filter.limUnder Filter.atTop
    (fun N : ℕ ↦
      (∑ n ∈ Finset.Icc 1 N, ((countingFun A n : ℝ) - (countingFun W n : ℝ)) ^ 2) / (N : ℝ))

/-- Definitional unfolding of `countMSE`. -/
theorem countMSE_def (A W : Set ℕ) :
    countMSE A W =
      Filter.limUnder Filter.atTop
        (fun N : ℕ ↦
          (∑ n ∈ Finset.Icc 1 N, ((countingFun A n : ℝ) - (countingFun W n : ℝ)) ^ 2) /
            (N : ℝ)) := by
  rfl

/-- Type-I mean square counting error $D_\alpha$ for the first component $\widetilde{W_\alpha} =
W_\alpha$. -/
noncomputable def densityTypeIA (α : ℝ) : ℝ :=
  countMSE (websterSet α) (websterSet α)

/-- Definitional unfolding of `densityTypeIA`. -/
theorem densityTypeIA_def (α : ℝ) :
    densityTypeIA α = countMSE (websterSet α) (websterSet α) := by rfl

/-- Type-I mean square counting error $D_\beta$ comparing $\widetilde{W_\beta}$ against $W_\beta$.
-/
noncomputable def densityTypeIB (α β : ℝ) : ℝ :=
  countMSE (alg1BSet α β) (websterSet β)

/-- Definitional unfolding of `densityTypeIB`. -/
theorem densityTypeIB_def (α β : ℝ) :
    densityTypeIB α β = countMSE (alg1BSet α β) (websterSet β) := by rfl

/-- Type-I mean square counting error $D_\gamma$ comparing $\widetilde{W_\gamma}$ against
$W_\gamma$. -/
noncomputable def densityTypeIC (α β γ : ℝ) : ℝ :=
  countMSE (alg1CSet α β) (websterSet γ)

/-- Definitional unfolding of `densityTypeIC`. -/
theorem densityTypeIC_def (α β γ : ℝ) :
    densityTypeIC α β γ = countMSE (alg1CSet α β) (websterSet γ) := by rfl

/-- Total Type-I mean square counting error $\Omega = D_\alpha + D_\beta + D_\gamma$. -/
noncomputable def omegaTypeI (α β γ : ℝ) : ℝ :=
  densityTypeIA α + densityTypeIB α β + densityTypeIC α β γ

/-- Definitional unfolding of `omegaTypeI`. -/
theorem omegaTypeI_def (α β γ : ℝ) :
    omegaTypeI α β γ = densityTypeIA α + densityTypeIB α β + densityTypeIC α β γ := by rfl

/-- Convergence of the Cesàro mean square counting error for the first component to $0$. -/
theorem tendsto_countMSE_A (α : ℝ) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (∑ n ∈ Finset.Icc 1 N,
          ((countingFun (websterSet α) n : ℝ) - (countingFun (websterSet α) n : ℝ)) ^ 2) /
          (N : ℝ))
      Filter.atTop (nhds 0) := by
  simp

/-- Since $\widetilde{W_\alpha} = W_\alpha$, the Type-I error $D_\alpha$ vanishes identically. -/
@[simp, grind =]
theorem densityTypeIA_eq_zero (α : ℝ) : densityTypeIA α = 0 := by
  rw [densityTypeIA_def, countMSE_def]
  exact (tendsto_countMSE_A α).limUnder_eq

/-- Under `AbcCondition α β γ` and $\mathbb{Q}$-linear independence of $1, \alpha, \beta$, the
Cesàro mean square counting error of $\widetilde{W_\beta}$ against $W_\beta$ converges to
$\alpha \beta$. -/
theorem tendsto_countMSE_B {α β γ : ℝ} (h : AbcCondition α β γ)
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β])) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (∑ n ∈ Finset.Icc 1 N,
          ((countingFun (alg1BSet α β) n : ℝ) - (countingFun (websterSet β) n : ℝ)) ^ 2) /
          (N : ℝ))
      Filter.atTop (nhds (α * β)) := by
  have hsq := tendsto_cesaro_sq_of_pm_one (fun n _ ↦ errorCountB_mem_values h n)
    (hasValueDensity_errorCountB_one h hli) (hasValueDensity_errorCountB_neg_one h hli)
  rw [show α * β / 2 + α * β / 2 = α * β by ring] at hsq
  refine hsq.congr fun N ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [errorCountB_def]; push_cast; rfl

/-- Exact evaluation $D_\beta = \alpha \beta$ under `AbcCondition` and $\mathbb{Q}$-linear
independence of $1, \alpha, \beta$. -/
theorem densityTypeIB_eq {α β γ : ℝ} (h : AbcCondition α β γ)
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β])) :
    densityTypeIB α β = α * β := by
  rw [densityTypeIB_def, countMSE_def]
  exact (tendsto_countMSE_B h hli).limUnder_eq

/-- Under `AbcCondition α β γ` and $\mathbb{Q}$-linear independence of $1, \alpha, \beta$, the
Cesàro mean square counting error of $\widetilde{W_\gamma}$ against $W_\gamma$ converges to
$1 / 4 - \alpha \beta$. -/
theorem tendsto_countMSE_C {α β γ : ℝ} (h : AbcCondition α β γ)
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β])) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (∑ n ∈ Finset.Icc 1 N,
          ((countingFun (alg1CSet α β) n : ℝ) - (countingFun (websterSet γ) n : ℝ)) ^ 2) /
          (N : ℝ))
      Filter.atTop (nhds (1 / 4 - α * β)) := by
  have hsq := tendsto_cesaro_sq_of_pm_one (fun n _ ↦ errorCountC_mem_values h n)
    (hasValueDensity_errorCountC_one h hli) (hasValueDensity_errorCountC_neg_one h hli)
  rw [show (1 / 8 - α * β / 2) + (1 / 8 - α * β / 2) = 1 / 4 - α * β by ring] at hsq
  refine hsq.congr fun N ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [errorCountC_def]; push_cast; rfl

/-- Exact evaluation $D_\gamma = 1 / 4 - \alpha \beta$ under `AbcCondition` and $\mathbb{Q}$-linear
independence of $1, \alpha, \beta$. -/
theorem densityTypeIC_eq {α β γ : ℝ} (h : AbcCondition α β γ)
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β])) :
    densityTypeIC α β γ = 1 / 4 - α * β := by
  rw [densityTypeIC_def, countMSE_def]
  exact (tendsto_countMSE_C h hli).limUnder_eq

/-- Combined squared-error Cesàro limit representation of $\Omega$. -/
theorem tendsto_omegaTypeI_sq {α β γ : ℝ} (h : AbcCondition α β γ)
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β])) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (∑ n ∈ Finset.Icc 1 N,
          (((countingFun (websterSet α) n : ℝ) - (countingFun (websterSet α) n : ℝ)) ^ 2 +
            ((countingFun (alg1BSet α β) n : ℝ) - (countingFun (websterSet β) n : ℝ)) ^ 2 +
            ((countingFun (alg1CSet α β) n : ℝ) - (countingFun (websterSet γ) n : ℝ)) ^ 2)) /
          (N : ℝ))
      Filter.atTop (nhds (omegaTypeI α β γ)) := by
  rw [omegaTypeI_def, densityTypeIA_eq_zero, densityTypeIB_eq h hli, densityTypeIC_eq h hli]
  refine (((tendsto_countMSE_A α).add (tendsto_countMSE_B h hli)).add
    (tendsto_countMSE_C h hli)).congr fun N ↦ ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, add_div, add_div]

/-- Equivalent $L^1$ absolute-error Cesàro limit representation of $\Omega$, reflecting that each
counting discrepancy lies in $\{-1, 0, 1\}$. -/
theorem tendsto_omegaTypeI_abs {α β γ : ℝ} (h : AbcCondition α β γ)
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β])) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (∑ n ∈ Finset.Icc 1 N,
          (|(countingFun (websterSet α) n : ℝ) - (countingFun (websterSet α) n : ℝ)| +
            |(countingFun (alg1BSet α β) n : ℝ) - (countingFun (websterSet β) n : ℝ)| +
            |(countingFun (alg1CSet α β) n : ℝ) - (countingFun (websterSet γ) n : ℝ)|)) /
          (N : ℝ))
      Filter.atTop (nhds (omegaTypeI α β γ)) := by
  have hA : Filter.Tendsto
      (fun N : ℕ ↦
        (∑ n ∈ Finset.Icc 1 N,
          |(countingFun (websterSet α) n : ℝ) - (countingFun (websterSet α) n : ℝ)|) / (N : ℝ))
      Filter.atTop (nhds 0) := by
    simp
  have hB : Filter.Tendsto
      (fun N : ℕ ↦
        (∑ n ∈ Finset.Icc 1 N,
          |(countingFun (alg1BSet α β) n : ℝ) - (countingFun (websterSet β) n : ℝ)|) / (N : ℝ))
      Filter.atTop (nhds (α * β)) := by
    have habs := tendsto_cesaro_abs_of_pm_one (fun n _ ↦ errorCountB_mem_values h n)
      (hasValueDensity_errorCountB_one h hli) (hasValueDensity_errorCountB_neg_one h hli)
    rw [show α * β / 2 + α * β / 2 = α * β by ring] at habs
    refine habs.congr fun N ↦ ?_
    congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [errorCountB_def]; push_cast; rfl
  have hC : Filter.Tendsto
      (fun N : ℕ ↦
        (∑ n ∈ Finset.Icc 1 N,
          |(countingFun (alg1CSet α β) n : ℝ) - (countingFun (websterSet γ) n : ℝ)|) / (N : ℝ))
      Filter.atTop (nhds (1 / 4 - α * β)) := by
    have habs := tendsto_cesaro_abs_of_pm_one (fun n _ ↦ errorCountC_mem_values h n)
      (hasValueDensity_errorCountC_one h hli) (hasValueDensity_errorCountC_neg_one h hli)
    rw [show (1 / 8 - α * β / 2) + (1 / 8 - α * β / 2) = 1 / 4 - α * β by ring] at habs
    refine habs.congr fun N ↦ ?_
    congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [errorCountC_def]; push_cast; rfl
  rw [omegaTypeI_def, densityTypeIA_eq_zero, densityTypeIB_eq h hli, densityTypeIC_eq h hli]
  refine ((hA.add hB).add hC).congr fun N ↦ ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, add_div, add_div]

/-- Under `AbcCondition α β γ`, the pair $(\alpha, \beta)$ satisfies $2\alpha + \beta < 1$. -/
theorem AbcCondition.two_alpha_add_beta_lt_one {α β γ : ℝ} (h : AbcCondition α β γ) :
    2 * α + β < 1 := by
  linarith [h.sum_eq_one, h.alpha_lt_gamma]

/-- Conversely, any positive irrationals $\alpha, \beta$ with irrational $1 - \alpha - \beta$
satisfying $\beta < 1 / 2$ and $2\alpha + \beta < 1$ satisfy `AbcCondition α β (1 - α - β)`. -/
theorem abcCondition_of_two_alpha_add_beta_lt_one {α β : ℝ} (hα : Irrational α)
    (hβ : Irrational β) (hγ : Irrational (1 - α - β)) (hα0 : 0 < α) (hβ0 : 0 < β)
    (hβhalf : β < 1 / 2) (h2αβ : 2 * α + β < 1) :
    AbcCondition α β (1 - α - β) :=
  (abcCondition_def α β (1 - α - β)).mpr
    ⟨hα, hβ, hγ, hα0, hβ0, by linarith, by ring, hβhalf, by linarith⟩

/-- Strict positivity $0 < D_\beta$. -/
theorem densityTypeIB_pos {α β γ : ℝ} (h : AbcCondition α β γ)
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β])) :
    0 < densityTypeIB α β := by
  rw [densityTypeIB_eq h hli]
  exact mul_pos h.alpha_pos h.beta_pos

/-- Sharp upper bound $D_\beta < 1 / 8$. -/
theorem densityTypeIB_lt_one_eighth {α β γ : ℝ} (h : AbcCondition α β γ)
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β])) :
    densityTypeIB α β < 1 / 8 := by
  rw [densityTypeIB_eq h hli]
  have h2αβ := h.two_alpha_add_beta_lt_one
  have hβ0 := h.beta_pos
  nlinarith [sq_nonneg (2 * β - 1)]

/-- Sharp lower bound $1 / 8 < D_\gamma$. -/
theorem one_eighth_lt_densityTypeIC {α β γ : ℝ} (h : AbcCondition α β γ)
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β])) :
    1 / 8 < densityTypeIC α β γ := by
  have hB := densityTypeIB_lt_one_eighth h hli
  rw [densityTypeIB_eq h hli] at hB
  rw [densityTypeIC_eq h hli]
  linarith

/-- Strict upper bound $D_\gamma < 1 / 4$. -/
theorem densityTypeIC_lt_one_fourth {α β γ : ℝ} (h : AbcCondition α β γ)
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β])) :
    densityTypeIC α β γ < 1 / 4 := by
  have hB := densityTypeIB_pos h hli
  rw [densityTypeIB_eq h hli] at hB
  rw [densityTypeIC_eq h hli]
  linarith

/-- Parameter-independent total Type-I mean square counting error $\Omega = 1 / 4$. -/
theorem omegaTypeI_eq_one_fourth {α β γ : ℝ} (h : AbcCondition α β γ)
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β])) :
    omegaTypeI α β γ = 1 / 4 := by
  rw [omegaTypeI_def, densityTypeIA_eq_zero, densityTypeIB_eq h hli, densityTypeIC_eq h hli]
  ring

/-- Extremal bounds and universal sum identity for the Type-I mean square counting errors:
$0 < D_\beta < 1 / 8$, $1 / 8 < D_\gamma < 1 / 4$, and $\Omega = 1 / 4$. -/
theorem typeI_extrema {α β γ : ℝ} (h : AbcCondition α β γ)
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β])) :
    0 < densityTypeIB α β ∧ densityTypeIB α β < 1 / 8 ∧
      1 / 8 < densityTypeIC α β γ ∧ densityTypeIC α β γ < 1 / 4 ∧
      omegaTypeI α β γ = 1 / 4 :=
  ⟨densityTypeIB_pos h hli, densityTypeIB_lt_one_eighth h hli,
    one_eighth_lt_densityTypeIC h hli, densityTypeIC_lt_one_fourth h hli,
    omegaTypeI_eq_one_fourth h hli⟩

/-- Optimality of the lower bound $0 < D_\beta$ (and upper bound $D_\gamma < 1 / 4$): for every
$\varepsilon > 0$, there exist $\alpha, \beta, \gamma$ satisfying `AbcCondition α β γ` with
$1, \alpha, \beta$ linearly independent over $\mathbb{Q}$ and $D_\beta < \varepsilon$. -/
theorem exists_abcCondition_densityTypeIB_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ α β γ : ℝ, AbcCondition α β γ ∧
      LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β]) ∧
      densityTypeIB α β < ε := by
  have h2pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have h3pos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  let δ : ℝ := min (1 / 4) ε
  have hδ : 0 < δ := lt_min (by norm_num) hε
  obtain ⟨p, hp0, hp1⟩ := exists_rat_btwn (div_pos hδ h2pos)
  obtain ⟨q, hq0, hq1⟩ := exists_rat_btwn (div_pos (by norm_num : (0 : ℝ) < 1 / 2) h3pos)
  have hp_ne : p ≠ 0 := by exact_mod_cast (ne_of_gt hp0)
  have hq_ne : q ≠ 0 := by exact_mod_cast (ne_of_gt hq0)
  have hli := linearIndependent_cons_one_scaled_sqrt_two_sqrt_three hp_ne hq_ne
  obtain ⟨hα_irr, hβ_irr, hγ_irr⟩ := irrational_triple_of_linearIndependent hli
  have hα0 : 0 < (p : ℝ) * √2 := mul_pos hp0 h2pos
  have hβ0 : 0 < (q : ℝ) * √3 := mul_pos hq0 h3pos
  have hα_lt : (p : ℝ) * √2 < δ := (lt_div_iff₀ h2pos).mp hp1
  have hβ_lt : (q : ℝ) * √3 < 1 / 2 := (lt_div_iff₀ h3pos).mp hq1
  have hα_qtr : (p : ℝ) * √2 < 1 / 4 := hα_lt.trans_le (min_le_left _ _)
  have habc : AbcCondition ((p : ℝ) * √2) ((q : ℝ) * √3) (1 - (p : ℝ) * √2 - (q : ℝ) * √3) :=
    abcCondition_of_two_alpha_add_beta_lt_one hα_irr hβ_irr hγ_irr hα0 hβ0 hβ_lt (by linarith)
  refine ⟨(p : ℝ) * √2, (q : ℝ) * √3, 1 - (p : ℝ) * √2 - (q : ℝ) * √3, habc, hli, ?_⟩
  rw [densityTypeIB_eq habc hli]
  have hprod : ((p : ℝ) * √2) * ((q : ℝ) * √3) < δ * (1 / 2) :=
    mul_lt_mul'' hα_lt hβ_lt hα0.le hβ0.le
  linarith [min_le_right (1 / 4) ε]

/-- Optimality of the upper bound $D_\beta < 1 / 8$ (and lower bound $1 / 8 < D_\gamma$): for every
$\varepsilon > 0$, there exist $\alpha, \beta, \gamma$ satisfying `AbcCondition α β γ` with
$1, \alpha, \beta$ linearly independent over $\mathbb{Q}$ and $1 / 8 - \varepsilon < D_\beta$. -/
theorem exists_abcCondition_densityTypeIB_gt {ε : ℝ} (hε : 0 < ε) :
    ∃ α β γ : ℝ, AbcCondition α β γ ∧
      LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β]) ∧
      1 / 8 - ε < densityTypeIB α β := by
  have h2pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have h3pos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  let δ : ℝ := min (1 / 8) (ε / 2)
  have hδ : 0 < δ := lt_min (by norm_num) (half_pos hε)
  have hδ_le : δ ≤ 1 / 8 := min_le_left _ _
  obtain ⟨p, hp0, hp1⟩ := exists_rat_btwn
    ((div_lt_div_iff_of_pos_right h2pos).mpr (by linarith : 1 / 4 - δ < 1 / 4))
  obtain ⟨q, hq0, hq1⟩ := exists_rat_btwn
    ((div_lt_div_iff_of_pos_right h3pos).mpr (by linarith : 1 / 2 - δ < 1 / 2))
  have hα_gt : 1 / 4 - δ < (p : ℝ) * √2 := (div_lt_iff₀ h2pos).mp hp0
  have hα_lt : (p : ℝ) * √2 < 1 / 4 := (lt_div_iff₀ h2pos).mp hp1
  have hβ_gt : 1 / 2 - δ < (q : ℝ) * √3 := (div_lt_iff₀ h3pos).mp hq0
  have hβ_lt : (q : ℝ) * √3 < 1 / 2 := (lt_div_iff₀ h3pos).mp hq1
  have hα0 : 0 < (p : ℝ) * √2 := by linarith
  have hβ0 : 0 < (q : ℝ) * √3 := by linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := pos_of_mul_pos_left hα0 h2pos.le
  have hq_pos : (0 : ℝ) < (q : ℝ) := pos_of_mul_pos_left hβ0 h3pos.le
  have hp_ne : p ≠ 0 := by exact_mod_cast hp_pos.ne'
  have hq_ne : q ≠ 0 := by exact_mod_cast hq_pos.ne'
  have hli := linearIndependent_cons_one_scaled_sqrt_two_sqrt_three hp_ne hq_ne
  obtain ⟨hα_irr, hβ_irr, hγ_irr⟩ := irrational_triple_of_linearIndependent hli
  have habc : AbcCondition ((p : ℝ) * √2) ((q : ℝ) * √3) (1 - (p : ℝ) * √2 - (q : ℝ) * √3) :=
    abcCondition_of_two_alpha_add_beta_lt_one hα_irr hβ_irr hγ_irr hα0 hβ0 hβ_lt (by linarith)
  refine ⟨(p : ℝ) * √2, (q : ℝ) * √3, 1 - (p : ℝ) * √2 - (q : ℝ) * √3, habc, hli, ?_⟩
  rw [densityTypeIB_eq habc hli]
  have hprod : (1 / 4 - δ) * (1 / 2 - δ) < ((p : ℝ) * √2) * ((q : ℝ) * √3) :=
    mul_lt_mul'' hα_gt hβ_gt (by linarith) (by linarith)
  have hδ_eps : δ ≤ ε / 2 := min_le_right _ _
  nlinarith

end Papers.arxiv_2006_16237
