module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amjad Hussain, Naqash Sarfraz, "Boundedness
   of weighted multilinear $p$-adic Hardy operator on Herz type spaces", arXiv:2003.02009 (v1),
   https://arxiv.org/abs/2003.02009. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.NumberTheory.Padics.LocalField
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.ProperSpace
public import PaperLib.NumberTheory.LocalField.TateIntegral
public import TauCeti.MeasureTheory.Group.LocalFieldScaling
public import TauCeti.NumberTheory.LocalField.Padic

import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# $p$-Adic Vector Spaces, Normalized Haar Measures, Balls, Spheres, and Scaling

This module establishes the foundational $p$-adic analysis infrastructure for `arXiv:2003.02009v1`
(*"Boundedness of weighted multilinear $p$-adic Hardy operator on Herz type spaces"*):

1. **Normalized Haar measures on $\mathbb{Q}_p$ and $\mathbb{Q}_p^n$**:
   `padicHaar p` (`TauCeti.localAddHaar ℚ_[p]`) with $\mu(\mathbb{Z}_p) = 1$, and
   `padicVecHaar p n` (`Measure.pi (fun _ ↦ padicHaar p)`) with $\mu_n(B_0) = 1$ and null
   singletons for $n \ge 1$.
2. **Ultrametric norm, balls, and spheres**:
   The ultrametric inequality $|\mathbf{x} + \mathbf{y}|_p \le
   \max\{|\mathbf{x}|_p, |\mathbf{y}|_p\}$, discrete valuation range
   $|\mathbf{x}|_p \in \{0\} \cup \{p^\gamma : \gamma \in \mathbb{Z}\}$, balls
   $B_\gamma(\mathbf{a}) = \{\mathbf{x} \mid |\mathbf{x} - \mathbf{a}|_p \le p^\gamma\}$,
   spheres $S_\gamma(\mathbf{a}) = \{\mathbf{x} \mid |\mathbf{x} - \mathbf{a}|_p = p^\gamma\}$,
   pairwise disjointness and covering of $\mathbb{Q}_p^n \setminus \{0\}$, and exact Haar volumes
   $|B_\gamma(\mathbf{a})|_H = p^{n\gamma}$ and
   $|S_\gamma(\mathbf{a})|_H = p^{n\gamma}(1 - p^{-n})$.
3. **Punctured unit ball $\mathbb{Z}_p^*$ and dilation scaling**:
   $\mathbb{Z}_p^* = \mathbb{Z}_p \setminus \{0\} = \{t \in \mathbb{Q}_p \mid 0 < |t|_p \le 1\}$,
   its product Haar measure on $(\mathbb{Z}_p^*)^m$, and scalar dilation change-of-variables
   formulas on $\mathbb{Q}_p^n$ and on $L^q(S_k)$.

## Source correspondence

* `main.tex` (Section 1, lines 47–62 & 75–81):
  - Eq. (1.4) & line 53: `padicVecNorm_add_le_max`, `padicVecNorm_eq_pi_sup`
  - Ball and sphere definitions & volumes: `padicBall`, `padicSphere`, `padicOriginBall`,
    `padicOriginSphere`, `padicVecHaar_padicBall`, `padicVecHaar_padicSphere`
  - Punctured unit ball $\mathbb{Z}_p^*$: `padicUnitsSet`, `padicUnitsMeasure`,
    `padicUnitsPowMeasure`

-/

@[expose] public section

open Filter MeasureTheory Measure Set Topology ValuativeRel
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2003_02009

section HaarMeasures

variable (p : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

/-- The canonical additive Haar measure on $\mathbb{Q}_p$ normalized by $\mu(\mathbb{Z}_p) = 1$. -/
noncomputable def padicHaar : Measure ℚ_[p] := TauCeti.localAddHaar ℚ_[p]

theorem padicHaar_def : padicHaar p = TauCeti.localAddHaar ℚ_[p] := rfl

instance instIsAddHaarMeasurePadicHaar : IsAddHaarMeasure (padicHaar p) :=
  TauCeti.instIsAddHaarMeasureLocalAddHaar ℚ_[p]

instance instRegularPadicHaar : Measure.Regular (padicHaar p) :=
  TauCeti.instRegularLocalAddHaar ℚ_[p]

instance instSigmaFinitePadicHaar : SigmaFinite (padicHaar p) :=
  TauCeti.instSigmaFiniteLocalAddHaar ℚ_[p]

/-- Every singleton in $\mathbb{Q}_p$ has Haar measure zero. -/
theorem padicHaar_singleton (x : ℚ_[p]) : padicHaar p ({x} : Set ℚ_[p]) = 0 :=
  TauCeti.addHaar_singleton_eq_zero_of_isNonarchimedeanLocalField (padicHaar p) x

instance instNullSingletonClassPadicHaar : NullSingletonClass (padicHaar p) :=
  ⟨padicHaar_singleton p⟩

/-- The ring of integers $\mathbb{Z}_p$ has unit Haar measure. -/
@[simp]
theorem padicHaar_integer : padicHaar p (𝒪[ℚ_[p]] : Set ℚ_[p]) = 1 :=
  TauCeti.localAddHaar_integer ℚ_[p]

/-- The normalized product Haar measure on $\mathbb{Q}_p^n = \mathrm{Fin}\;n \to \mathbb{Q}_p$. -/
noncomputable def padicVecHaar (n : ℕ) : Measure (Fin n → ℚ_[p]) :=
  Measure.pi fun _ ↦ padicHaar p

theorem padicVecHaar_def (n : ℕ) : padicVecHaar p n = Measure.pi fun _ ↦ padicHaar p := rfl

instance instIsAddHaarMeasurePadicVecHaar (n : ℕ) : IsAddHaarMeasure (padicVecHaar p n) :=
  Measure.pi.isAddHaarMeasure _

instance instSigmaFinitePadicVecHaar (n : ℕ) : SigmaFinite (padicVecHaar p n) :=
  inferInstance

/-- Every singleton in $\mathbb{Q}_p^n$ ($n \ge 1$) has Haar measure zero. -/
theorem padicVecHaar_singleton (n : ℕ) [NeZero n] (x : Fin n → ℚ_[p]) :
    padicVecHaar p n ({x} : Set (Fin n → ℚ_[p])) = 0 := by
  have hpi : ({x} : Set (Fin n → ℚ_[p])) = Set.univ.pi fun i ↦ ({x i} : Set ℚ_[p]) := by
    ext y
    simp [funext_iff]
  rw [padicVecHaar_def, hpi, Measure.pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, NeZero.pos n⟩) (padicHaar_singleton p _)

instance instNullSingletonClassPadicVecHaar (n : ℕ) [NeZero n] :
    NullSingletonClass (padicVecHaar p n) :=
  ⟨padicVecHaar_singleton p n⟩

end HaarMeasures

section UltrametricAndBalls

variable (p : ℕ) [Fact p.Prime] (n : ℕ)

/-- The ultrametric triangle inequality $|\mathbf{x} + \mathbf{y}|_p \le
\max\{|\mathbf{x}|_p, |\mathbf{y}|_p\}$ on $\mathbb{Q}_p^n$ (Eq. (1.4)). -/
theorem padicVecNorm_add_le_max (x y : Fin n → ℚ_[p]) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg x))]
  intro i
  exact (IsUltrametricDist.norm_add_le_max (x i) (y i)).trans
    (max_le_max (norm_le_pi_norm x i) (norm_le_pi_norm y i))

/-- The norm on $\mathbb{Q}_p^n$ equals $\max_{1 \le i \le n} |x_i|_p$. -/
theorem padicVecNorm_eq_pi_sup (x : Fin n → ℚ_[p]) :
    ‖x‖ = (Finset.univ.sup fun i : Fin n ↦ ‖x i‖₊ : ℝ≥0) := by
  rw [Pi.norm_def]

/-- Every vector $\mathbf{x} \in \mathbb{Q}_p^n$ either vanishes or has norm $p^\gamma$ for some
$\gamma \in \mathbb{Z}$. -/
theorem padicVecNorm_eq_zero_or_exists_zpow (x : Fin n → ℚ_[p]) :
    x = 0 ∨ ∃ γ : ℤ, ‖x‖ = (p : ℝ) ^ γ := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact Or.inl rfl
  · refine Or.inr ?_
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have h0 : ‖x‖ = 0 := by simp [Pi.norm_def, h]
      linarith
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun i : Fin n ↦ ‖x i‖₊)
    have hnorm_eq : ‖x‖ = ‖x i₀‖ := by
      rw [Pi.norm_def, hi₀, coe_nnNorm]
    have hxi₀ : x i₀ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hnorm_eq
      linarith
    refine ⟨-(x i₀).valuation, ?_⟩
    rw [hnorm_eq, Padic.norm_eq_zpow_neg_valuation hxi₀]

/-- The $p$-adic ball $B_\gamma(\mathbf{a}) = \{\mathbf{x} \in \mathbb{Q}_p^n :
|\mathbf{x} - \mathbf{a}|_p \le p^\gamma\}$ of radius $p^\gamma$ ($\gamma \in \mathbb{Z}$). -/
noncomputable def padicBall (γ : ℤ) (a : Fin n → ℚ_[p]) : Set (Fin n → ℚ_[p]) :=
  {x | ‖x - a‖ ≤ (p : ℝ) ^ γ}

/-- The $p$-adic sphere $S_\gamma(\mathbf{a}) = \{\mathbf{x} \in \mathbb{Q}_p^n :
|\mathbf{x} - \mathbf{a}|_p = p^\gamma\}$ of radius $p^\gamma$ ($\gamma \in \mathbb{Z}$). -/
noncomputable def padicSphere (γ : ℤ) (a : Fin n → ℚ_[p]) : Set (Fin n → ℚ_[p]) :=
  {x | ‖x - a‖ = (p : ℝ) ^ γ}

/-- The centered $p$-adic ball $B_\gamma = B_\gamma(\mathbf{0})$. -/
noncomputable def padicOriginBall (γ : ℤ) : Set (Fin n → ℚ_[p]) := padicBall p n γ 0

/-- The centered $p$-adic sphere $S_\gamma = S_\gamma(\mathbf{0})$. -/
noncomputable def padicOriginSphere (γ : ℤ) : Set (Fin n → ℚ_[p]) := padicSphere p n γ 0

theorem padicBall_def (γ : ℤ) (a : Fin n → ℚ_[p]) :
    padicBall p n γ a = {x | ‖x - a‖ ≤ (p : ℝ) ^ γ} := rfl

theorem padicSphere_def (γ : ℤ) (a : Fin n → ℚ_[p]) :
    padicSphere p n γ a = {x | ‖x - a‖ = (p : ℝ) ^ γ} := rfl

theorem padicOriginBall_def (γ : ℤ) : padicOriginBall p n γ = padicBall p n γ 0 := rfl

theorem padicOriginSphere_def (γ : ℤ) : padicOriginSphere p n γ = padicSphere p n γ 0 := rfl

@[simp, grind =]
theorem mem_padicBall_iff {γ : ℤ} {a x : Fin n → ℚ_[p]} :
    x ∈ padicBall p n γ a ↔ ‖x - a‖ ≤ (p : ℝ) ^ γ := Iff.rfl

@[simp, grind =]
theorem mem_padicSphere_iff {γ : ℤ} {a x : Fin n → ℚ_[p]} :
    x ∈ padicSphere p n γ a ↔ ‖x - a‖ = (p : ℝ) ^ γ := Iff.rfl

@[simp, grind =]
theorem mem_padicOriginBall_iff {γ : ℤ} {x : Fin n → ℚ_[p]} :
    x ∈ padicOriginBall p n γ ↔ ‖x‖ ≤ (p : ℝ) ^ γ := by
  simp [padicOriginBall_def, padicBall_def]

@[simp, grind =]
theorem mem_padicOriginSphere_iff {γ : ℤ} {x : Fin n → ℚ_[p]} :
    x ∈ padicOriginSphere p n γ ↔ ‖x‖ = (p : ℝ) ^ γ := by
  simp [padicOriginSphere_def, padicSphere_def]

theorem zero_mem_padicOriginBall (γ : ℤ) : (0 : Fin n → ℚ_[p]) ∈ padicOriginBall p n γ := by
  rw [mem_padicOriginBall_iff, norm_zero]
  positivity

theorem zero_notMem_padicOriginSphere (γ : ℤ) :
    (0 : Fin n → ℚ_[p]) ∉ padicOriginSphere p n γ := by
  rw [mem_padicOriginSphere_iff, norm_zero]
  exact (zpow_ne_zero γ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)).symm

theorem ne_zero_of_mem_padicOriginSphere {γ : ℤ} {x : Fin n → ℚ_[p]}
    (hx : x ∈ padicOriginSphere p n γ) : x ≠ 0 := by
  rintro rfl
  exact zero_notMem_padicOriginSphere p n γ hx

theorem padicBall_mono {γ₁ γ₂ : ℤ} (h : γ₁ ≤ γ₂) (a : Fin n → ℚ_[p]) :
    padicBall p n γ₁ a ⊆ padicBall p n γ₂ a := by
  intro x hx
  rw [mem_padicBall_iff] at hx ⊢
  exact hx.trans (zpow_le_zpow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) h)

theorem padicOriginBall_mono {γ₁ γ₂ : ℤ} (h : γ₁ ≤ γ₂) :
    padicOriginBall p n γ₁ ⊆ padicOriginBall p n γ₂ :=
  padicBall_mono p n h 0

theorem padicSphere_subset_padicBall (γ : ℤ) (a : Fin n → ℚ_[p]) :
    padicSphere p n γ a ⊆ padicBall p n γ a := fun _ hx ↦ le_of_eq hx

theorem padicOriginSphere_subset_padicOriginBall (γ : ℤ) :
    padicOriginSphere p n γ ⊆ padicOriginBall p n γ :=
  padicSphere_subset_padicBall p n γ 0

/-- $S_\gamma(\mathbf{a}) = B_\gamma(\mathbf{a}) \setminus B_{\gamma - 1}(\mathbf{a})$. -/
theorem padicSphere_eq_sdiff (γ : ℤ) (a : Fin n → ℚ_[p]) :
    padicSphere p n γ a = padicBall p n γ a \ padicBall p n (γ - 1) a := by
  ext x
  simp only [Set.mem_sdiff, mem_padicSphere_iff, mem_padicBall_iff, not_le]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  refine ⟨fun h ↦ ⟨le_of_eq h, h ▸ zpow_lt_zpow_right₀ hp1 (by omega)⟩, fun ⟨hle, hgt⟩ ↦ ?_⟩
  rcases padicVecNorm_eq_zero_or_exists_zpow p n (x - a) with h0 | ⟨k, hk⟩
  · have hxa : ‖x - a‖ = 0 := by rw [h0, norm_zero]
    linarith [zpow_pos (by positivity : (0 : ℝ) < p) (γ - 1)]
  · rw [hk] at hle hgt ⊢
    rw [zpow_le_zpow_iff_right₀ hp1] at hle
    rw [zpow_lt_zpow_iff_right₀ hp1] at hgt
    congr 1
    omega

theorem padicOriginSphere_eq_sdiff (γ : ℤ) :
    padicOriginSphere p n γ = padicOriginBall p n γ \ padicOriginBall p n (γ - 1) :=
  padicSphere_eq_sdiff p n γ 0

theorem isClosed_padicBall (γ : ℤ) (a : Fin n → ℚ_[p]) : IsClosed (padicBall p n γ a) :=
  isClosed_le (continuous_id.sub continuous_const).norm continuous_const

theorem isClosed_padicSphere (γ : ℤ) (a : Fin n → ℚ_[p]) : IsClosed (padicSphere p n γ a) :=
  isClosed_eq (continuous_id.sub continuous_const).norm continuous_const

section MeasurableSpheres

variable [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

@[measurability]
theorem measurableSet_padicBall (γ : ℤ) (a : Fin n → ℚ_[p]) :
    MeasurableSet (padicBall p n γ a) :=
  (isClosed_padicBall p n γ a).measurableSet

@[measurability]
theorem measurableSet_padicSphere (γ : ℤ) (a : Fin n → ℚ_[p]) :
    MeasurableSet (padicSphere p n γ a) :=
  (isClosed_padicSphere p n γ a).measurableSet

@[measurability]
theorem measurableSet_padicOriginBall (γ : ℤ) : MeasurableSet (padicOriginBall p n γ) :=
  measurableSet_padicBall p n γ 0

@[measurability]
theorem measurableSet_padicOriginSphere (γ : ℤ) : MeasurableSet (padicOriginSphere p n γ) :=
  measurableSet_padicSphere p n γ 0

end MeasurableSpheres

/-- The centered spheres $(S_\gamma)_{\gamma \in \mathbb{Z}}$ are pairwise disjoint. -/
theorem pairwiseDisjoint_padicOriginSphere :
    Pairwise (Function.onFun Disjoint (padicOriginSphere p n)) := by
  intro γ₁ γ₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_padicOriginSphere_iff] at hx₁ hx₂
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  exact hne ((zpow_right_inj₀ (by positivity) hp1.ne').mp (hx₁.symm.trans hx₂))

/-- The centered spheres $(S_\gamma)_{\gamma \in \mathbb{Z}}$ partition
$\mathbb{Q}_p^n \setminus \{\mathbf{0}\}$. -/
theorem iUnion_padicOriginSphere_eq_compl_zero :
    (⋃ γ : ℤ, padicOriginSphere p n γ) = ({0} : Set (Fin n → ℚ_[p]))ᶜ := by
  ext x
  simp only [mem_iUnion, mem_padicOriginSphere_iff, mem_compl_iff, mem_singleton_iff]
  refine ⟨fun ⟨γ, hγ⟩ hx0 ↦ ?_, fun hx0 ↦ ?_⟩
  · subst hx0
    rw [norm_zero] at hγ
    exact zpow_ne_zero γ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hγ.symm
  · exact (padicVecNorm_eq_zero_or_exists_zpow p n x).resolve_left hx0

omit n in
private lemma normalizedAbsoluteValue_coe_real (y : ℚ_[p]) :
    (TauCeti.normalizedAbsoluteValue ℚ_[p] y : ℝ) = ‖y‖ := by
  have h : ((TauCeti.normalizedAbsoluteValue ℚ_[p] y : ℚ≥0) : ℝ≥0) = ‖y‖₊ :=
    Padic.normalizedAbsoluteValue_eq_nnnorm p y
  exact (congrArg NNReal.toReal h).trans (coe_nnNorm y)

/-- Characterization of $B_\gamma(\mathbf{0})$ as a product of 1-dimensional valuation balls. -/
theorem padicOriginBall_eq_univ_pi (γ : ℤ) :
    padicOriginBall p n γ = Set.univ.pi fun _ : Fin n ↦ TauCeti.valuationBall ℚ_[p] (-γ) := by
  ext x
  simp only [mem_padicOriginBall_iff, mem_univ_pi,
    TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le,
    Padic.natCard_residueField, neg_neg]
  have hpos : (0 : ℝ) ≤ (p : ℝ) ^ γ := by positivity
  rw [pi_norm_le_iff_of_nonneg hpos]
  refine forall_congr' fun i ↦ ?_
  rw [← NNRat.cast_le (K := ℝ), normalizedAbsoluteValue_coe_real p (x i)]
  push_cast
  rfl

section SphereVolumes

variable [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

/-- Exact Haar volume $|B_\gamma|_H = p^{n\gamma}$ of the centered ball $B_\gamma$. -/
@[simp]
theorem padicVecHaar_padicOriginBall (γ : ℤ) :
    padicVecHaar p n (padicOriginBall p n γ) = (p : ℝ≥0∞) ^ ((n : ℤ) * γ) := by
  rw [padicVecHaar_def, padicOriginBall_eq_univ_pi, Measure.pi_pi]
  simp_rw [padicHaar_def, TauCeti.localAddHaar_valuationBall, Padic.natCard_residueField, neg_neg]
  rw [Finset.prod_const, Finset.card_fin, ← ENNReal.rpow_natCast, ← ENNReal.rpow_intCast,
    ← ENNReal.rpow_mul,
    show (γ : ℝ) * (n : ℝ) = (((n : ℤ) * γ : ℤ) : ℝ) by push_cast; ring,
    ENNReal.rpow_intCast]

/-- Normalization $|B_0|_H = 1$. -/
theorem padicVecHaar_padicOriginBall_zero :
    padicVecHaar p n (padicOriginBall p n 0) = 1 := by
  simp

/-- Exact Haar volume $|B_\gamma(\mathbf{a})|_H = p^{n\gamma}$ for any center $\mathbf{a}$. -/
@[simp]
theorem padicVecHaar_padicBall (γ : ℤ) (a : Fin n → ℚ_[p]) :
    padicVecHaar p n (padicBall p n γ a) = (p : ℝ≥0∞) ^ ((n : ℤ) * γ) := by
  have hshift : padicBall p n γ a = a +ᵥ padicOriginBall p n γ := by
    ext x
    simp [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]
  rw [hshift, measure_vadd, padicVecHaar_padicOriginBall]

/-- Exact Haar volume $|S_\gamma|_H = p^{n\gamma}(1 - p^{-n})$ of the centered sphere $S_\gamma$. -/
@[simp]
theorem padicVecHaar_padicOriginSphere (γ : ℤ) :
    padicVecHaar p n (padicOriginSphere p n γ) =
      (p : ℝ≥0∞) ^ ((n : ℤ) * γ) * (1 - (p : ℝ≥0∞) ^ (-(n : ℤ))) := by
  have hp0 : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hp_top : (p : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top p
  have hfin : padicVecHaar p n (padicOriginBall p n (γ - 1)) ≠ ∞ := by
    rw [padicVecHaar_padicOriginBall]
    exact ENNReal.zpow_ne_top hp0 hp_top _
  rw [padicOriginSphere_eq_sdiff,
    measure_sdiff (padicOriginBall_mono p n (by omega))
      (measurableSet_padicOriginBall p n (γ - 1)).nullMeasurableSet hfin,
    padicVecHaar_padicOriginBall, padicVecHaar_padicOriginBall]
  have hsplit : (p : ℝ≥0∞) ^ ((n : ℤ) * (γ - 1)) =
      (p : ℝ≥0∞) ^ ((n : ℤ) * γ) * (p : ℝ≥0∞) ^ (-(n : ℤ)) := by
    rw [show (n : ℤ) * (γ - 1) = (n : ℤ) * γ + -(n : ℤ) by ring,
      ENNReal.zpow_add hp0 hp_top]
  rw [hsplit, ENNReal.mul_sub (fun _ _ ↦ ENNReal.zpow_ne_top hp0 hp_top _), mul_one]

/-- Exact Haar volume $|S_\gamma(\mathbf{a})|_H = p^{n\gamma}(1 - p^{-n})$ for any center
$\mathbf{a}$. -/
@[simp]
theorem padicVecHaar_padicSphere (γ : ℤ) (a : Fin n → ℚ_[p]) :
    padicVecHaar p n (padicSphere p n γ a) =
      (p : ℝ≥0∞) ^ ((n : ℤ) * γ) * (1 - (p : ℝ≥0∞) ^ (-(n : ℤ))) := by
  have hshift : padicSphere p n γ a = a +ᵥ padicOriginSphere p n γ := by
    ext x
    simp [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]
  rw [hshift, measure_vadd, padicVecHaar_padicOriginSphere]

omit [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] in
private lemma ennreal_zpow_eq_ofReal_rpow (m : ℤ) :
    (p : ℝ≥0∞) ^ m = ENNReal.ofReal ((p : ℝ) ^ (m : ℝ)) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  rw [← ENNReal.ofReal_rpow_of_pos hp_pos, ENNReal.ofReal_natCast, ENNReal.rpow_intCast]

/-- Real-exponential form of $|S_\gamma|_H$ for $n \ge 1$. -/
theorem padicVecHaar_padicOriginSphere_eq_ofReal [NeZero n] (γ : ℤ) :
    padicVecHaar p n (padicOriginSphere p n γ) =
      ENNReal.ofReal ((p : ℝ) ^ ((n : ℝ) * γ) * (1 - (p : ℝ) ^ (-(n : ℝ)))) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hlt1 : (p : ℝ) ^ (-(n : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_neg_of_pos hn_pos)
  rw [padicVecHaar_padicOriginSphere, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_sub 1 (by positivity), ENNReal.ofReal_one]
  congr 1
  · rw [ennreal_zpow_eq_ofReal_rpow p ((n : ℤ) * γ)]
    push_cast
    rfl
  · congr 1
    rw [ennreal_zpow_eq_ofReal_rpow p (-(n : ℤ))]
    push_cast
    rfl

end SphereVolumes

end UltrametricAndBalls

section PadicUnitsAndScaling

variable (p : ℕ) [Fact p.Prime]

/-- The punctured $p$-adic unit ball $\mathbb{Z}_p^* = \mathbb{Z}_p \setminus \{0\} =
\{t \in \mathbb{Q}_p \mid t \ne 0 \text{ and } |t|_p \le 1\}$. -/
def padicUnitsSet : Set ℚ_[p] := {t : ℚ_[p] | t ≠ 0 ∧ ‖t‖ ≤ 1}

theorem padicUnitsSet_def : padicUnitsSet p = {t : ℚ_[p] | t ≠ 0 ∧ ‖t‖ ≤ 1} := rfl

@[simp, grind =]
theorem mem_padicUnitsSet_iff {t : ℚ_[p]} :
    t ∈ padicUnitsSet p ↔ t ≠ 0 ∧ ‖t‖ ≤ 1 := Iff.rfl

theorem ne_zero_of_mem_padicUnitsSet {t : ℚ_[p]} (ht : t ∈ padicUnitsSet p) : t ≠ 0 := ht.1

theorem norm_le_one_of_mem_padicUnitsSet {t : ℚ_[p]} (ht : t ∈ padicUnitsSet p) : ‖t‖ ≤ 1 := ht.2

theorem padicUnitsSet_subset_integer : padicUnitsSet p ⊆ (𝒪[ℚ_[p]] : Set ℚ_[p]) := by
  intro t ht
  rw [SetLike.mem_coe, TauCeti.mem_integer_iff_normalizedAbsoluteValue_le_one,
    ← NNRat.cast_le (K := ℝ), normalizedAbsoluteValue_coe_real p t, NNRat.cast_one]
  exact ht.2

@[measurability]
theorem measurableSet_padicUnitsSet [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] :
    MeasurableSet (padicUnitsSet p) :=
  (measurableSet_singleton (0 : ℚ_[p])).compl.inter
    (isClosed_le continuous_norm continuous_const).measurableSet

/-- Every $t \in \mathbb{Z}_p^*$ satisfies $|t|_p = p^{-m}$ for a unique $m \in \mathbb{N}$. -/
theorem exists_norm_eq_neg_nat_of_mem_padicUnitsSet {t : ℚ_[p]} (ht : t ∈ padicUnitsSet p) :
    ∃ m : ℕ, ‖t‖ = (p : ℝ) ^ (-(m : ℤ)) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hnorm : ‖t‖ = (p : ℝ) ^ (-t.valuation) := Padic.norm_eq_zpow_neg_valuation ht.1
  have hle : (p : ℝ) ^ (-t.valuation) ≤ (p : ℝ) ^ (0 : ℤ) := by
    simpa [hnorm] using ht.2
  have hval : 0 ≤ t.valuation := by
    have := (zpow_le_zpow_iff_right₀ hp1).mp hle
    omega
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hval
  exact ⟨m, by rw [hnorm, hm]⟩

/-- Shell decomposition $\mathbb{Z}_p^* = \bigcup_{m=0}^\infty \{t \in \mathbb{Q}_p \mid
|t|_p = p^{-m}\}$. -/
theorem padicUnitsSet_eq_iUnion_nat :
    padicUnitsSet p = ⋃ m : ℕ, {t : ℚ_[p] | ‖t‖ = (p : ℝ) ^ (-(m : ℤ))} := by
  ext t
  simp only [mem_padicUnitsSet_iff, mem_iUnion, Set.mem_ofPred_eq]
  refine ⟨fun ht ↦ exists_norm_eq_neg_nat_of_mem_padicUnitsSet p ht, fun ⟨m, hm⟩ ↦ ?_⟩
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  refine ⟨fun h0 ↦ ?_, hm ▸ zpow_le_one_of_nonpos₀ hp1 (by omega)⟩
  rw [h0, norm_zero] at hm
  exact zpow_ne_zero (-(m : ℤ)) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hm.symm

section UnitsMeasure

variable [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

/-- Normalized additive Haar measure restricted to $\mathbb{Z}_p^* = \mathbb{Z}_p \setminus \{0\}$.
-/
noncomputable def padicUnitsMeasure : Measure ℚ_[p] :=
  (padicHaar p).restrict (padicUnitsSet p)

theorem padicUnitsMeasure_def :
    padicUnitsMeasure p = (padicHaar p).restrict (padicUnitsSet p) := rfl

instance instIsFiniteMeasurePadicUnitsMeasure : IsFiniteMeasure (padicUnitsMeasure p) := by
  refine ⟨?_⟩
  rw [padicUnitsMeasure_def, Measure.restrict_apply_univ]
  exact (measure_mono (padicUnitsSet_subset_integer p)).trans_lt
    (by rw [padicHaar_integer]; exact ENNReal.one_lt_top)

/-- Product Haar measure on $(\mathbb{Z}_p^*)^m$. -/
noncomputable def padicUnitsPowMeasure (m : ℕ) : Measure (Fin m → ℚ_[p]) :=
  Measure.pi fun _ ↦ padicUnitsMeasure p

theorem padicUnitsPowMeasure_def (m : ℕ) :
    padicUnitsPowMeasure p m = Measure.pi fun _ ↦ padicUnitsMeasure p := rfl

instance instIsFiniteMeasurePadicUnitsPowMeasure (m : ℕ) :
    IsFiniteMeasure (padicUnitsPowMeasure p m) :=
  Measure.pi.instIsFiniteMeasure _

private lemma padicHaar_preimage_mul {t : ℚ_[p]} (ht : t ≠ 0) (s : Set ℚ_[p]) :
    padicHaar p ((fun y : ℚ_[p] ↦ t * y) ⁻¹' s) =
      (‖t‖₊ : ℝ≥0∞)⁻¹ * padicHaar p s := by
  have hp0 : (‖t‖₊ : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (nnNorm_ne_zero_iff.mpr ht)
  have himg : (Units.mk0 t ht : ℚ_[p]) • ((fun y : ℚ_[p] ↦ t * y) ⁻¹' s) = s := by
    ext y
    simp only [Set.mem_smul_set, Set.mem_preimage, smul_eq_mul, Units.val_mk0]
    exact ⟨by rintro ⟨x, hx, rfl⟩; exact hx,
      fun hy ↦ ⟨t⁻¹ * y, by simp [ht, hy], by simp [ht]⟩⟩
  have hnorm : ((TauCeti.normalizedAbsoluteValue ℚ_[p] t : ℚ≥0) : ℝ≥0∞) = ‖t‖₊ :=
    congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (Padic.normalizedAbsoluteValue_eq_nnnorm p t)
  have hsmul := TauCeti.addHaar_smul_units (padicHaar p) (Units.mk0 t ht)
    ((fun y : ℚ_[p] ↦ t * y) ⁻¹' s)
  rw [himg, Units.val_mk0, hnorm] at hsmul
  have hmul := congrArg ((‖t‖₊ : ℝ≥0∞)⁻¹ * ·) hsmul
  rw [← mul_assoc, ENNReal.inv_mul_cancel hp0 ENNReal.coe_ne_top, one_mul] at hmul
  exact hmul.symm

private lemma map_smul_padicVecHaar (n : ℕ) {t : ℚ_[p]} (ht : t ≠ 0) :
    (padicVecHaar p n).map (MeasurableEquiv.smul₀ t ht) =
      ((‖t‖₊ : ℝ≥0∞) ^ (-(n : ℤ))) • padicVecHaar p n := by
  let e : (Fin n → ℚ_[p]) ≃ᵐ (Fin n → ℚ_[p]) := MeasurableEquiv.smul₀ t ht
  have hrect : ∀ s : Fin n → Set ℚ_[p], (∀ i, MeasurableSet (s i)) →
      ((padicVecHaar p n).map e) (Set.univ.pi s) =
        ((‖t‖₊ : ℝ≥0∞) ^ (-(n : ℤ))) * padicVecHaar p n (Set.univ.pi s) := by
    intro s hs
    have hpre : e ⁻¹' Set.univ.pi s = Set.univ.pi fun i ↦ (fun y : ℚ_[p] ↦ t * y) ⁻¹' s i := by
      ext x
      simp [e]
    rw [e.map_apply, hpre, padicVecHaar_def, Measure.pi_pi, Measure.pi_pi]
    simp_rw [padicHaar_preimage_mul p ht]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← ENNReal.inv_pow,
      ← zpow_natCast, ← ENNReal.zpow_neg]
  cases n with
  | zero =>
    have h0 : ((‖t‖₊ : ℝ≥0∞) ^ (-(0 : ℕ) : ℤ)) • padicVecHaar p 0 = padicVecHaar p 0 := by simp
    rw [h0]
    exact ((padicVecHaar_def p 0).trans (Measure.pi_eq (μ := fun _ : Fin 0 ↦ padicHaar p)
      (μ' := (padicVecHaar p 0).map e) fun s hs ↦ by
        rw [hrect s hs]; simp [padicVecHaar_def])).symm
  | succ m =>
    have htnz : ‖t‖₊ ≠ 0 := nnNorm_ne_zero_iff.mpr ht
    let c₀ : ℝ≥0 := ‖t‖₊ ^ (-((m + 1 : ℕ) : ℤ))
    have hc : (c₀ : ℝ≥0∞) = (‖t‖₊ : ℝ≥0∞) ^ (-((m + 1 : ℕ) : ℤ)) := ENNReal.coe_zpow htnz _
    let μ₀ : Fin (m + 1) → Measure ℚ_[p] :=
      fun i ↦ if i = 0 then c₀ • padicHaar p else padicHaar p
    have hσ : ∀ i, SigmaFinite (μ₀ i) := fun i ↦ by
      dsimp only [μ₀]
      split_ifs <;> infer_instance
    have hμ₀ : ∀ s : Fin (m + 1) → Set ℚ_[p], (∀ i, MeasurableSet (s i)) →
        ∏ i, μ₀ i (s i) = (c₀ : ℝ≥0∞) * padicVecHaar p (m + 1) (Set.univ.pi s) := by
      intro s _
      rw [padicVecHaar_def, Measure.pi_pi, Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp only [μ₀, ↓reduceIte, Fin.succ_ne_zero, smul_apply, ENNReal.smul_def,
        smul_eq_mul, mul_assoc]
    have h1 : Measure.pi μ₀ = (padicVecHaar p (m + 1)).map e :=
      Measure.pi_eq fun s hs ↦ (hrect s hs).trans (hc ▸ (hμ₀ s hs).symm)
    have h2 : Measure.pi μ₀ = (c₀ : ℝ≥0∞) • padicVecHaar p (m + 1) :=
      Measure.pi_eq fun s hs ↦ by
        rw [smul_apply, smul_eq_mul, hμ₀ s hs]
    exact hc ▸ h1.symm.trans h2

/-- Dilation change of variables for `lintegral` on $\mathbb{Q}_p^n$: for $t \ne 0$,
$\int_{\mathbb{Q}_p^n} f(t \mathbf{x})\,d\mathbf{x} = |t|_p^{-n} \int_{\mathbb{Q}_p^n}
f(\mathbf{x})\,d\mathbf{x}$. -/
theorem lintegral_comp_smul_padicVecHaar (n : ℕ) {t : ℚ_[p]} (ht : t ≠ 0)
    (f : (Fin n → ℚ_[p]) → ℝ≥0∞) :
    ∫⁻ x, f (t • x) ∂(padicVecHaar p n) =
      (‖t‖₊ : ℝ≥0∞) ^ (-(n : ℤ)) * ∫⁻ x, f x ∂(padicVecHaar p n) := by
  let e : (Fin n → ℚ_[p]) ≃ᵐ (Fin n → ℚ_[p]) := MeasurableEquiv.smul₀ t ht
  have hl : ∫⁻ x, f (t • x) ∂(padicVecHaar p n) = ∫⁻ x, f (e x) ∂(padicVecHaar p n) := rfl
  rw [hl, ← lintegral_map_equiv f e, map_smul_padicVecHaar p n ht, lintegral_smul_measure]
  simp

/-- Dilation scaling of `eLpNorm` on spheres: if $t \in \mathbb{Q}_p^\times$ has
$|t|_p = p^m$ ($m \in \mathbb{Z}$) and $0 < q < \infty$, then
$\|f(t \cdot)\chi_{S_k}\|_{L^q} = p^{-m n / q} \|f \chi_{S_{k+m}}\|_{L^q}$. -/
theorem eLpNorm_comp_smul_padicOriginSphere (n : ℕ) {t : ℚ_[p]} (ht : t ≠ 0) {m : ℤ}
    (htm : ‖t‖ = (p : ℝ) ^ m) (k : ℤ) {q : ℝ} (hq : 0 < q)
    {E : Type*} [TopologicalSpace E] [ENorm E] (f : (Fin n → ℚ_[p]) → E)
    (hf : AEStronglyMeasurable f (padicVecHaar p n)) :
    eLpNorm (fun x ↦ f (t • x)) (ENNReal.ofReal q)
        ((padicVecHaar p n).restrict (padicOriginSphere p n k)) =
      ENNReal.ofReal ((p : ℝ) ^ (-(m : ℝ) * (n : ℝ) / q)) *
        eLpNorm f (ENNReal.ofReal q)
          ((padicVecHaar p n).restrict (padicOriginSphere p n (k + m))) := by
  have hq0 : ENNReal.ofReal q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hq
  have hq_top : ENNReal.ofReal q ≠ ∞ := ENNReal.ofReal_ne_top
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hnorm_smul : ∀ x : Fin n → ℚ_[p],
      x ∈ padicOriginSphere p n k ↔ t • x ∈ padicOriginSphere p n (k + m) := by
    intro x
    rw [mem_padicOriginSphere_iff, mem_padicOriginSphere_iff, norm_smul, htm,
      add_comm k m, zpow_add₀ hp_pos.ne']
    exact ⟨fun hx ↦ by rw [hx], fun hx ↦ mul_left_cancel₀ (zpow_ne_zero m hp_pos.ne') hx⟩
  let g : (Fin n → ℚ_[p]) → ℝ≥0∞ :=
    (padicOriginSphere p n (k + m)).indicator fun y ↦ ‖f y‖ₑ ^ q
  have hind : ∀ x : Fin n → ℚ_[p],
      (padicOriginSphere p n k).indicator (fun x ↦ ‖f (t • x)‖ₑ ^ q) x = g (t • x) := by
    intro x
    by_cases hx : x ∈ padicOriginSphere p n k
    · dsimp only [g]
      rw [indicator_of_mem hx, indicator_of_mem ((hnorm_smul x).mp hx)]
    · dsimp only [g]
      rw [indicator_of_notMem hx, indicator_of_notMem (mt (hnorm_smul x).mpr hx)]
  let e : (Fin n → ℚ_[p]) ≃ᵐ (Fin n → ℚ_[p]) := MeasurableEquiv.smul₀ t ht
  have hft : AEStronglyMeasurable (fun x ↦ f (t • x)) (padicVecHaar p n) := by
    change AEStronglyMeasurable (f ∘ e) (padicVecHaar p n)
    rw [← e.measurableEmbedding.aestronglyMeasurable_map_iff, map_smul_padicVecHaar p n ht]
    exact hf.smul_measure _
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hft.restrict,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hf.restrict, ENNReal.toReal_ofReal hq.le]
  rw [← lintegral_indicator (measurableSet_padicOriginSphere p n k),
    ← lintegral_indicator (measurableSet_padicOriginSphere p n (k + m))]
  simp_rw [hind]
  rw [lintegral_comp_smul_padicVecHaar p n ht g,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  congr 1
  have htnorm : (‖t‖₊ : ℝ≥0∞) = ENNReal.ofReal ((p : ℝ) ^ (m : ℝ)) := by
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, htm, Real.rpow_intCast]
  rw [htnorm, ← ENNReal.rpow_intCast, ← ENNReal.rpow_mul,
    ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hp_pos (m : ℝ)),
    ← Real.rpow_mul hp_pos.le]
  congr 2
  push_cast
  ring

end UnitsMeasure

end PadicUnitsAndScaling

end Papers.arxiv_2003_02009
