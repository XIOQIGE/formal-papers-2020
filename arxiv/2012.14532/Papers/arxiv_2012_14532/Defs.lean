module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyang Lu, Dejan Slepcev,
   "Average-distance problem with curvature penalization for data parameterization: regularity
   of minimizers", arXiv:2012.14532v1, https://arxiv.org/abs/2012.14532. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Topology.Connected.PathConnected
import TauCeti.MeasureTheory.Function.MetricDerivative.Variation
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Curve Spaces and Constant-Speed Reparameterization

Foundational curve and continuum carriers for `arXiv:2012.14532v1` (*Average-distance problem with
curvature penalization for data parameterization: regularity of minimizers*, Xin Yang Lu and
Dejan Slepčev).

## Main declarations

- `Papers.«arxiv-2012.14532».IsAdmissibleContinuum`: the family `𝒜` of compact, path-connected
  subsets `Σ ⊆ ℝ^d` with finite `1`-dimensional Hausdorff measure (Problem 1.1).
- `Papers.«arxiv-2012.14532».setAvgDistEnergy`: the continuum average-distance functional `G_μ^λ`
  from Problem 1.1 (`\label{main pen}`).
- `Papers.«arxiv-2012.14532».ConstSpeedCurve`: the space `𝒞*` of constant-speed Lipschitz curves
  `[0, 1] → ℝ^d`, equipped with total-variation length `ConstSpeedCurve.length`.
- `Papers.«arxiv-2012.14532».ArcLengthCurve`: the space `𝒞` of unit-speed Lipschitz curves
  `[0, a] → ℝ^d`, equipped with total-variation length `ArcLengthCurve.length`, constant-speed
  reparameterization `ArcLengthCurve.toConstSpeed` (`Φ`, eq. `\eqref{Phi}`), time reversal
  `ArcLengthCurve.reverse`, and subinterval restriction `ArcLengthCurve.restrictSubinterval`.

## Source correspondence

- `curve-pen-arXiv.tex`, Problem 1.1 (`\label{main pen}`, lines 175–184)
- `curve-pen-arXiv.tex`, `𝒞*`, `𝒞`, and `Φ` (`\label{Phi}`, lines 212–236)

-/

public section

namespace Papers.arxiv_2012_14532

open MeasureTheory Metric Set
open scoped ENNReal NNReal Real InnerProductSpace Topology

/-! ### Private clamping helper -/

private theorem edist_projIcc_le {a b : ℝ} (hab : a ≤ b) (s t : ℝ) :
    edist (projIcc a b hab s : ℝ) (projIcc a b hab t : ℝ) ≤ edist s t := by
  rw [edist_dist, edist_dist]
  apply ENNReal.ofReal_le_ofReal
  simp only [Real.dist_eq, coe_projIcc]
  have hmin : ∀ x y : ℝ, |min b x - min b y| ≤ |x - y| := fun x y ↦ by
    rcases le_total b x with hbx | hxb <;> rcases le_total b y with hby | hyb
    · simp [min_eq_left hbx, min_eq_left hby]
    · rw [min_eq_left hbx, min_eq_right hyb, abs_of_nonneg (sub_nonneg.2 hyb),
        abs_of_nonneg (sub_nonneg.2 (hyb.trans hbx))]
      linarith
    · rw [min_eq_right hxb, min_eq_left hby, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hxb),
        abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 (hxb.trans hby))]
      linarith
    · simp [min_eq_right hxb, min_eq_right hyb]
  have hmax : ∀ x y : ℝ, |max a x - max a y| ≤ |x - y| := fun x y ↦ by
    rcases le_total a x with hax | hxa <;> rcases le_total a y with hay | hya
    · simp [max_eq_right hax, max_eq_right hay]
    · rw [max_eq_right hax, max_eq_left hya, abs_of_nonneg (sub_nonneg.2 hax),
        abs_of_nonneg (sub_nonneg.2 (hya.trans hax))]
      linarith
    · rw [max_eq_left hxa, max_eq_right hay, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hay),
        abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 (hxa.trans hay))]
      linarith
    · simp [max_eq_left hxa, max_eq_left hya]
  exact (hmax _ _).trans (hmin _ _)

/-! ### Admissible continua `𝒜` and continuum functional `G_μ^λ` (Problem 1.1) -/

/-- The family `𝒜` of compact, path-connected subsets `Σ ⊆ ℝ^d` with `ℋ¹(Σ) < +∞`
(Problem 1.1, line 183). Note that `IsPathConnected Σ` implies `Σ.Nonempty`. -/
def IsAdmissibleContinuum {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsCompact S ∧ IsPathConnected S ∧ μH[1] S < ⊤

theorem isAdmissibleContinuum_def {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) :
    IsAdmissibleContinuum S = (IsCompact S ∧ IsPathConnected S ∧ μH[1] S < ⊤) := by
  rfl

@[simp]
theorem isAdmissibleContinuum_iff {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))} :
    IsAdmissibleContinuum S ↔ IsCompact S ∧ IsPathConnected S ∧ μH[1] S < ⊤ := by
  rfl

/-- Every `Σ ∈ 𝒜` is nonempty (`IsPathConnected.nonempty`). -/
theorem IsAdmissibleContinuum.nonempty {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : IsAdmissibleContinuum S) : S.Nonempty :=
  hS.2.1.nonempty

/-- Every `Σ ∈ 𝒜` is closed. -/
theorem IsAdmissibleContinuum.isClosed {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : IsAdmissibleContinuum S) : IsClosed S :=
  hS.1.isClosed

/-- Penalized continuum average-distance functional
`G_μ^{λ,p}(Σ) := ∫ d(x, Σ)^p dμ(x) + λ ℋ¹(Σ)` from Problem 1.1 (`\label{main pen}`). -/
noncomputable def setAvgDistEnergy {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (lam p : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (∫ x, infDist x S ^ p ∂μ) + lam * (μH[1] S).toReal

theorem setAvgDistEnergy_def {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (lam p : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    setAvgDistEnergy μ lam p S = (∫ x, infDist x S ^ p ∂μ) + lam * (μH[1] S).toReal := by
  rfl

/-! ### Constant-speed parameterized curves `𝒞*` -/

/-- The space `𝒞*` of Lipschitz curves `γ : [0, 1] → ℝ^d` whose derivative norm `|γ'|` is
almost everywhere constant on `(0, 1)` (lines 212–213), canonically extended constantly outside
`[0, 1]` via `Set.projIcc 0 1 zero_le_one` for extensionality. -/
@[ext]
structure ConstSpeedCurve (d : ℕ) where
  /-- Underlying curve map `ℝ → ℝ^d`, clamped outside `[0, 1]`. -/
  toFun : ℝ → EuclideanSpace ℝ (Fin d)
  /-- Canonical clamping outside `[0, 1]`. -/
  eq_projIcc : ∀ t : ℝ, toFun t = toFun (projIcc 0 1 zero_le_one t)
  /-- Lipschitz regularity on `[0, 1]`. -/
  lipschitzOn : ∃ K : ℝ≥0, LipschitzOnWith K toFun (Icc 0 1)
  /-- Almost-everywhere constant speed on `(0, 1)`. -/
  const_speed : ∃ c : ℝ, 0 ≤ c ∧
    ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), ‖deriv toFun t‖ = c

instance instCoeFunConstSpeedCurve {d : ℕ} :
    CoeFun (ConstSpeedCurve d) (fun _ ↦ ℝ → EuclideanSpace ℝ (Fin d)) where
  coe := ConstSpeedCurve.toFun

/-- Extensionality on `[0, 1]` for `ConstSpeedCurve`. -/
theorem ConstSpeedCurve.ext_on {d : ℕ} {γ₁ γ₂ : ConstSpeedCurve d}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, γ₁ t = γ₂ t) : γ₁ = γ₂ := by
  apply ConstSpeedCurve.ext
  funext t
  rw [γ₁.eq_projIcc t, γ₂.eq_projIcc t]
  exact h _ (projIcc 0 1 zero_le_one t).2

/-- Global Lipschitz continuity of a `ConstSpeedCurve`. -/
theorem ConstSpeedCurve.exists_lipschitzWith {d : ℕ} (γ : ConstSpeedCurve d) :
    ∃ K : ℝ≥0, LipschitzWith K γ := by
  obtain ⟨K, hK⟩ := γ.lipschitzOn
  refine ⟨K, fun s t ↦ ?_⟩
  rw [γ.eq_projIcc s, γ.eq_projIcc t]
  refine (hK (projIcc 0 1 zero_le_one s).2 (projIcc 0 1 zero_le_one t).2).trans ?_
  gcongr
  exact edist_projIcc_le zero_le_one s t

/-- Continuity of a `ConstSpeedCurve`. -/
theorem ConstSpeedCurve.continuous {d : ℕ} (γ : ConstSpeedCurve d) : Continuous γ := by
  obtain ⟨K, hK⟩ := γ.exists_lipschitzWith
  exact hK.continuous

/-- Absolute continuity of a `ConstSpeedCurve` on `[0, 1]`. -/
theorem ConstSpeedCurve.absolutelyContinuousOnInterval {d : ℕ} (γ : ConstSpeedCurve d) :
    AbsolutelyContinuousOnInterval γ 0 1 := by
  rcases γ.lipschitzOn with ⟨K, hK⟩
  rw [← uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hK
  exact hK.absolutelyContinuousOnInterval

/-- Total-variation length `L(γ) := ‖γ‖_{TV([0, 1])}` of `γ ∈ 𝒞*` (line 217). -/
noncomputable def ConstSpeedCurve.length {d : ℕ} (γ : ConstSpeedCurve d) : ℝ :=
  (eVariationOn γ (Icc 0 1)).toReal

theorem ConstSpeedCurve.length_def {d : ℕ} (γ : ConstSpeedCurve d) :
    γ.length = (eVariationOn γ (Icc 0 1)).toReal := by
  rfl

/-- Nonnegativity of `ConstSpeedCurve.length`. -/
theorem ConstSpeedCurve.length_nonneg {d : ℕ} (γ : ConstSpeedCurve d) : 0 ≤ γ.length :=
  ENNReal.toReal_nonneg

/-- Finiteness of `eVariationOn γ (Icc 0 1)`. -/
theorem ConstSpeedCurve.eVariationOn_ne_top {d : ℕ} (γ : ConstSpeedCurve d) :
    eVariationOn γ (Icc 0 1) ≠ ⊤ := by
  have hbv := γ.absolutelyContinuousOnInterval.boundedVariationOn
  rwa [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hbv

/-- If `‖deriv γ t‖ = c` a.e. on `(0, 1)`, then `eVariationOn γ (Icc 0 1) = ENNReal.ofReal c`. -/
theorem ConstSpeedCurve.eVariationOn_eq_of_ae_speed {d : ℕ} (γ : ConstSpeedCurve d) {c : ℝ}
    (hae : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), ‖deriv γ t‖ = c) :
    eVariationOn γ (Icc 0 1) = ENNReal.ofReal c := by
  have hvar := γ.absolutelyContinuousOnInterval.eVariationOn_eq_lintegral_enorm_deriv
  rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1), uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hvar
  rw [hvar, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  have hae' : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), ‖deriv γ t‖ₑ = ENNReal.ofReal c := by
    filter_upwards [hae] with t ht
    rw [← ofReal_norm, ht]
  rw [lintegral_congr_ae hae', lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
  simp

/-- If `‖deriv γ t‖ = c` a.e. on `(0, 1)` with `0 ≤ c`, then `γ.length = c`. -/
theorem ConstSpeedCurve.length_eq_of_ae_speed {d : ℕ} (γ : ConstSpeedCurve d)
    {c : ℝ} (hc : 0 ≤ c)
    (hae : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), ‖deriv γ t‖ = c) :
    γ.length = c := by
  rw [ConstSpeedCurve.length_def, γ.eVariationOn_eq_of_ae_speed hae, ENNReal.toReal_ofReal hc]

/-- Almost everywhere on `(0, 1)`, a `ConstSpeedCurve` has speed `‖deriv γ t‖ = γ.length`. -/
theorem ConstSpeedCurve.ae_norm_deriv_eq_length {d : ℕ} (γ : ConstSpeedCurve d) :
    ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), ‖deriv γ t‖ = γ.length := by
  obtain ⟨c, hc, hae⟩ := γ.const_speed
  rwa [γ.length_eq_of_ae_speed hc hae]

/-- Every `γ ∈ 𝒞*` is globally `γ.length`-Lipschitz. -/
theorem ConstSpeedCurve.lipschitzWith_length {d : ℕ} (γ : ConstSpeedCurve d) :
    LipschitzWith (Real.toNNReal γ.length) γ := by
  have hlipIcc : LipschitzOnWith (Real.toNNReal γ.length) γ (Icc 0 1) := by
    intro s hs t ht
    wlog hst : s ≤ t generalizing s t
    · rw [edist_comm, edist_comm s t]
      exact this ht hs (le_of_not_ge hst)
    have h1 : edist (γ s) (γ t) ≤ eVariationOn γ (Icc s t) :=
      eVariationOn.edist_le γ (left_mem_Icc.2 hst) (right_mem_Icc.2 hst)
    have hac : AbsolutelyContinuousOnInterval γ s t := by
      rcases γ.lipschitzOn with ⟨K, hK⟩
      have hsub : uIcc s t ⊆ Icc 0 1 := by
        rw [uIcc_of_le hst]
        exact Icc_subset_Icc hs.1 ht.2
      exact (hK.mono hsub).absolutelyContinuousOnInterval
    have hvar := hac.eVariationOn_eq_lintegral_enorm_deriv
    rw [uIcc_of_le hst, uIoc_of_le hst] at hvar
    have hIoo : volume.restrict (Ioc s t) = volume.restrict (Ioo s t) :=
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
    have hae_sub : ∀ᵐ u ∂(volume.restrict (Ioo s t)), ‖deriv γ u‖ₑ = ENNReal.ofReal γ.length := by
      have hae0 := (ae_restrict_iff' measurableSet_Ioo).1 γ.ae_norm_deriv_eq_length
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hae0] with u hu hu_mem
      rw [← ofReal_norm, hu (Ioo_subset_Ioo hs.1 ht.2 hu_mem)]
    calc
      edist (γ s) (γ t) ≤ eVariationOn γ (Icc s t) := h1
      _ = ∫⁻ u in Ioo s t, ‖deriv γ u‖ₑ := by rw [hvar, hIoo]
      _ = ENNReal.ofReal γ.length * ENNReal.ofReal (t - s) := by
        rw [lintegral_congr_ae hae_sub, lintegral_const, Measure.restrict_apply_univ,
          Real.volume_Ioo]
      _ = ↑(Real.toNNReal γ.length) * edist s t := by
        rw [edist_dist, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
        rfl
  intro s t
  rw [γ.eq_projIcc s, γ.eq_projIcc t]
  refine (hlipIcc (projIcc 0 1 zero_le_one s).2 (projIcc 0 1 zero_le_one t).2).trans ?_
  gcongr
  exact edist_projIcc_le zero_le_one s t

/-- Image `Γ_γ := γ([0, 1])` of `γ ∈ 𝒞*` (line 235). -/
def ConstSpeedCurve.curveImage {d : ℕ} (γ : ConstSpeedCurve d) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  γ '' Icc 0 1

theorem ConstSpeedCurve.curveImage_def {d : ℕ} (γ : ConstSpeedCurve d) :
    γ.curveImage = γ '' Icc 0 1 := by
  rfl

/-- View `γ ∈ 𝒞*` as an element of `C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin d))`. -/
def ConstSpeedCurve.toContinuousMap {d : ℕ} (γ : ConstSpeedCurve d) :
    C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin d)) :=
  ⟨fun t ↦ γ t.1, γ.continuous.comp continuous_subtype_val⟩

@[simp]
theorem ConstSpeedCurve.toContinuousMap_apply {d : ℕ} (γ : ConstSpeedCurve d)
    (t : Icc (0 : ℝ) 1) :
    γ.toContinuousMap t = γ t.1 := by
  rfl

/-! ### Arc-length parameterized curves `𝒞` and constant-speed map `Φ` -/

/-- The space `𝒞` of unit-speed Lipschitz curves `φ : [0, a] → ℝ^d` (`a ≥ 0`, `|φ'| = 1`
almost everywhere on `(0, a)`, lines 222–223), canonically clamped outside `[0, a]` via
`Set.projIcc 0 a` so equality is determined by `a` and values on `[0, a]`. -/
@[ext]
structure ArcLengthCurve (d : ℕ) where
  /-- Domain endpoint `a ≥ 0` (proven below to equal the total variation `L(φ)`). -/
  domainLen : ℝ
  /-- Nonnegativity of the domain endpoint `a ≥ 0`. -/
  domainLen_nonneg : 0 ≤ domainLen
  /-- Underlying curve map `ℝ → ℝ^d`, clamped outside `[0, domainLen]`. -/
  toFun : ℝ → EuclideanSpace ℝ (Fin d)
  /-- Canonical clamping outside `[0, domainLen]`. -/
  eq_projIcc : ∀ t : ℝ, toFun t = toFun (projIcc 0 domainLen domainLen_nonneg t)
  /-- Lipschitz regularity on `[0, domainLen]`. -/
  lipschitzOn : ∃ K : ℝ≥0, LipschitzOnWith K toFun (Icc 0 domainLen)
  /-- Unit speed `|φ'| = 1` almost everywhere on `(0, domainLen)`. -/
  unit_speed : ∀ᵐ t ∂(volume.restrict (Ioo 0 domainLen)), ‖deriv toFun t‖ = 1

instance instCoeFunArcLengthCurve {d : ℕ} :
    CoeFun (ArcLengthCurve d) (fun _ ↦ ℝ → EuclideanSpace ℝ (Fin d)) where
  coe := ArcLengthCurve.toFun

/-- Extensionality on `[0, domainLen]` for `ArcLengthCurve`. -/
theorem ArcLengthCurve.ext_on {d : ℕ} {φ ψ : ArcLengthCurve d}
    (hlen : φ.domainLen = ψ.domainLen)
    (hfun : ∀ t ∈ Icc 0 φ.domainLen, φ t = ψ t) : φ = ψ := by
  cases φ with | mk a ha f hf hlip hunit =>
  cases ψ with | mk b hb g hg hlip' hunit' =>
  dsimp at hlen hfun
  subst hlen
  congr
  funext t
  rw [hf t, hg t]
  exact hfun _ (projIcc 0 a ha t).2

/-- Total-variation length `L(φ) := ‖φ‖_{TV([0, a])}` of `φ ∈ 𝒞` (lines 225–226). -/
noncomputable def ArcLengthCurve.length {d : ℕ} (φ : ArcLengthCurve d) : ℝ :=
  (eVariationOn φ (Icc 0 φ.domainLen)).toReal

theorem ArcLengthCurve.length_def {d : ℕ} (φ : ArcLengthCurve d) :
    φ.length = (eVariationOn φ (Icc 0 φ.domainLen)).toReal := by
  rfl

/-- Absolute continuity of `φ ∈ 𝒞` on `[0, domainLen]`. -/
theorem ArcLengthCurve.absolutelyContinuousOnInterval {d : ℕ} (φ : ArcLengthCurve d) :
    AbsolutelyContinuousOnInterval φ 0 φ.domainLen := by
  rcases φ.lipschitzOn with ⟨K, hK⟩
  rw [← uIcc_of_le φ.domainLen_nonneg] at hK
  exact hK.absolutelyContinuousOnInterval

/-- Exact variation identity `eVariationOn φ (Icc 0 φ.domainLen) = ENNReal.ofReal φ.domainLen`. -/
theorem ArcLengthCurve.eVariationOn_Icc_domainLen {d : ℕ} (φ : ArcLengthCurve d) :
    eVariationOn φ (Icc 0 φ.domainLen) = ENNReal.ofReal φ.domainLen := by
  have hvar := φ.absolutelyContinuousOnInterval.eVariationOn_eq_lintegral_enorm_deriv
  rw [uIcc_of_le φ.domainLen_nonneg, uIoc_of_le φ.domainLen_nonneg] at hvar
  rw [hvar, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  have hae : ∀ᵐ t ∂(volume.restrict (Ioo 0 φ.domainLen)), ‖deriv φ t‖ₑ = 1 := by
    filter_upwards [φ.unit_speed] with t ht
    rw [← ofReal_norm, ht, ENNReal.ofReal_one]
  rw [lintegral_congr_ae hae, lintegral_const, one_mul, Measure.restrict_apply_univ,
    Real.volume_Ioo, sub_zero]

/-- By unit speed, the domain endpoint of `φ ∈ 𝒞` equals its total variation `L(φ)` (line 233). -/
theorem ArcLengthCurve.length_eq_domainLen {d : ℕ} (φ : ArcLengthCurve d) :
    φ.length = φ.domainLen := by
  rw [ArcLengthCurve.length_def, φ.eVariationOn_Icc_domainLen,
    ENNReal.toReal_ofReal φ.domainLen_nonneg]

/-- Nonnegativity of `L(φ)`. -/
theorem ArcLengthCurve.length_nonneg {d : ℕ} (φ : ArcLengthCurve d) : 0 ≤ φ.length := by
  rw [φ.length_eq_domainLen]
  exact φ.domainLen_nonneg

/-- Exact total variation on any subinterval `[s, t] ⊆ [0, L(φ)]`. -/
theorem ArcLengthCurve.eVariationOn_subinterval {d : ℕ} (φ : ArcLengthCurve d)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ φ.length) :
    eVariationOn φ (Icc s t) = ENNReal.ofReal (t - s) := by
  rw [φ.length_eq_domainLen] at ht
  rcases φ.lipschitzOn with ⟨K, hK⟩
  have hac : AbsolutelyContinuousOnInterval φ s t :=
    (hK.mono (by rw [uIcc_of_le hst]; exact Icc_subset_Icc hs ht)).absolutelyContinuousOnInterval
  have hvar := hac.eVariationOn_eq_lintegral_enorm_deriv
  rw [uIcc_of_le hst, uIoc_of_le hst] at hvar
  rw [hvar, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  have hae : ∀ᵐ u ∂(volume.restrict (Ioo s t)), ‖deriv φ u‖ₑ = 1 := by
    have hae0 := (ae_restrict_iff' measurableSet_Ioo).1 φ.unit_speed
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hae0] with u hu hu_mem
    rw [← ofReal_norm, hu (Ioo_subset_Ioo hs ht hu_mem), ENNReal.ofReal_one]
  rw [lintegral_congr_ae hae, lintegral_const, one_mul, Measure.restrict_apply_univ,
    Real.volume_Ioo]

/-- Every `φ ∈ 𝒞` is globally `1`-Lipschitz on `ℝ`. -/
theorem ArcLengthCurve.lipschitzWith_one {d : ℕ} (φ : ArcLengthCurve d) :
    LipschitzWith 1 φ := by
  have hlipIcc : LipschitzOnWith 1 φ (Icc 0 φ.domainLen) := by
    intro s hs t ht
    wlog hst : s ≤ t generalizing s t
    · rw [edist_comm, edist_comm s t]
      exact this ht hs (le_of_not_ge hst)
    calc
      edist (φ s) (φ t) ≤ eVariationOn φ (Icc s t) :=
        eVariationOn.edist_le φ (left_mem_Icc.2 hst) (right_mem_Icc.2 hst)
      _ = ENNReal.ofReal (t - s) :=
        φ.eVariationOn_subinterval hs.1 hst (by rw [φ.length_eq_domainLen]; exact ht.2)
      _ = 1 * edist s t := by
        rw [one_mul, edist_dist, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
  intro s t
  rw [φ.eq_projIcc s, φ.eq_projIcc t]
  refine (hlipIcc (projIcc 0 φ.domainLen φ.domainLen_nonneg s).2
    (projIcc 0 φ.domainLen φ.domainLen_nonneg t).2).trans ?_
  simpa using edist_projIcc_le φ.domainLen_nonneg s t

/-- Norm bound `‖φ t - φ s‖ ≤ |t - s|` for `φ ∈ 𝒞`. -/
theorem ArcLengthCurve.norm_apply_sub_le {d : ℕ} (φ : ArcLengthCurve d) (s t : ℝ) :
    ‖φ t - φ s‖ ≤ |t - s| := by
  simpa [dist_eq_norm, Real.dist_eq] using φ.lipschitzWith_one.dist_le_mul t s

/-- Continuity of `φ ∈ 𝒞`. -/
theorem ArcLengthCurve.continuous {d : ℕ} (φ : ArcLengthCurve d) : Continuous φ :=
  φ.lipschitzWith_one.continuous

/-- Clamping at nonpositive times: `φ t = φ 0` for `t ≤ 0`. -/
theorem ArcLengthCurve.apply_of_nonpos {d : ℕ} (φ : ArcLengthCurve d) {t : ℝ} (ht : t ≤ 0) :
    φ t = φ 0 := by
  rw [φ.eq_projIcc t, projIcc_of_le_left φ.domainLen_nonneg ht]

/-- Clamping beyond `L(φ)`: `φ t = φ (L(φ))` for `L(φ) ≤ t`. -/
theorem ArcLengthCurve.apply_of_length_le {d : ℕ} (φ : ArcLengthCurve d)
    {t : ℝ} (ht : φ.length ≤ t) :
    φ t = φ φ.length := by
  rw [φ.length_eq_domainLen] at ht ⊢
  rw [φ.eq_projIcc t, projIcc_of_right_le φ.domainLen_nonneg ht]

/-- Singleton constant curve `ψ : {0} → {z}` in `𝒞` (line 634). -/
def ArcLengthCurve.singleton {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) : ArcLengthCurve d where
  domainLen := 0
  domainLen_nonneg := le_refl 0
  toFun := fun _ ↦ z
  eq_projIcc := fun _ ↦ rfl
  lipschitzOn := ⟨0, (LipschitzWith.const z).lipschitzOnWith⟩
  unit_speed := by simp

@[simp]
theorem ArcLengthCurve.singleton_apply {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ArcLengthCurve.singleton z t = z := by
  rfl

@[simp]
theorem ArcLengthCurve.singleton_domainLen {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    (ArcLengthCurve.singleton z).domainLen = 0 := by
  rfl

@[simp]
theorem ArcLengthCurve.singleton_length {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    (ArcLengthCurve.singleton z).length = 0 := by
  rw [ArcLengthCurve.length_eq_domainLen, ArcLengthCurve.singleton_domainLen]

/-- Image `Γ_φ := φ([0, L(φ)])` of `φ ∈ 𝒞` (line 235). -/
def ArcLengthCurve.curveImage {d : ℕ} (φ : ArcLengthCurve d) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  φ '' Icc 0 φ.domainLen

theorem ArcLengthCurve.curveImage_def {d : ℕ} (φ : ArcLengthCurve d) :
    φ.curveImage = φ '' Icc 0 φ.domainLen := by
  rfl

/-- `Γ_φ` equals `range φ` due to clamping outside `[0, L(φ)]`. -/
theorem ArcLengthCurve.curveImage_eq_range {d : ℕ} (φ : ArcLengthCurve d) :
    φ.curveImage = range φ := by
  ext y
  simp only [ArcLengthCurve.curveImage_def, mem_image, mem_range]
  constructor
  · rintro ⟨t, _, rfl⟩
    exact ⟨t, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨projIcc 0 φ.domainLen φ.domainLen_nonneg t,
      (projIcc 0 φ.domainLen φ.domainLen_nonneg t).2, (φ.eq_projIcc t).symm⟩

@[simp]
theorem ArcLengthCurve.curveImage_singleton {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    (ArcLengthCurve.singleton z).curveImage = {z} := by
  simp [ArcLengthCurve.curveImage_def]

/-- `Γ_φ` is always nonempty (`φ 0 ∈ Γ_φ`). -/
theorem ArcLengthCurve.curveImage_nonempty {d : ℕ} (φ : ArcLengthCurve d) :
    φ.curveImage.Nonempty :=
  ⟨φ 0, 0, ⟨le_refl 0, φ.domainLen_nonneg⟩, rfl⟩

/-- `Γ_φ` is always compact. -/
theorem ArcLengthCurve.isCompact_curveImage {d : ℕ} (φ : ArcLengthCurve d) :
    IsCompact φ.curveImage :=
  isCompact_Icc.image φ.continuous

/-- `Γ_φ` is always closed. -/
theorem ArcLengthCurve.isClosed_curveImage {d : ℕ} (φ : ArcLengthCurve d) :
    IsClosed φ.curveImage :=
  φ.isCompact_curveImage.isClosed

/-- `ℋ¹(Γ_φ) ≤ L(φ)` via `1`-Lipschitz Hausdorff measure bound. -/
theorem ArcLengthCurve.hausdorffMeasure_curveImage_le {d : ℕ} (φ : ArcLengthCurve d) :
    μH[1] φ.curveImage ≤ ENNReal.ofReal φ.length := by
  rw [ArcLengthCurve.curveImage_def, φ.length_eq_domainLen]
  calc
    μH[1] (φ '' Icc 0 φ.domainLen) ≤
        (1 : ℝ≥0∞) ^ (1 : ℝ) * μH[1] (Icc (0 : ℝ) φ.domainLen) := by
      simpa using φ.lipschitzWith_one.hausdorffMeasure_image_le zero_le_one (Icc 0 φ.domainLen)
    _ = ENNReal.ofReal φ.domainLen := by
      rw [ENNReal.one_rpow, one_mul, MeasureTheory.hausdorffMeasure_real, Real.volume_Icc,
        sub_zero]

/-- For any curve `φ ∈ 𝒞`, its image `Γ_φ` belongs to `𝒜` (lines 2050–2051). -/
theorem ArcLengthCurve.isAdmissibleContinuum_curveImage {d : ℕ} (φ : ArcLengthCurve d) :
    IsAdmissibleContinuum φ.curveImage := by
  refine ⟨φ.isCompact_curveImage, ?_, ?_⟩
  · rw [φ.curveImage_eq_range]
    exact isPathConnected_range φ.continuous
  · exact φ.hausdorffMeasure_curveImage_le.trans_lt ENNReal.ofReal_lt_top

private theorem ae_toConstSpeed_deriv {d : ℕ} (φ : ArcLengthCurve d) :
    ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      ‖deriv (fun s : ℝ ↦ φ ((projIcc 0 1 zero_le_one s : ℝ) * φ.domainLen)) t‖ = φ.domainLen := by
  by_cases hL : φ.domainLen = 0
  · rw [hL]
    have hconst : (fun s : ℝ ↦ φ ((projIcc 0 1 zero_le_one s : ℝ) * 0)) = fun _ ↦ φ 0 := by
      funext s; simp
    rw [hconst]
    simp
  · have hLpos : 0 < φ.domainLen := lt_of_le_of_ne φ.domainLen_nonneg (Ne.symm hL)
    have hae0 : ∀ᵐ u ∂volume, u ∈ Ioo 0 φ.domainLen → ‖deriv φ u‖ = 1 :=
      (ae_restrict_iff' measurableSet_Ioo).1 φ.unit_speed
    have hmap : QuasiMeasurePreserving (fun t : ℝ ↦ t * φ.domainLen) volume volume := by
      simpa [mul_comm] using
        (Measure.quasiMeasurePreserving_add_smul (μ := volume) (0 : ℝ) hL)
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hmap.ae hae0] with t ht ht_mem
    have hmemL : t * φ.domainLen ∈ Ioo 0 φ.domainLen :=
      ⟨mul_pos ht_mem.1 hLpos, by simpa using mul_lt_mul_of_pos_right ht_mem.2 hLpos⟩
    have heq_nhds : (fun s : ℝ ↦ φ ((projIcc 0 1 zero_le_one s : ℝ) * φ.domainLen)) =ᶠ[𝓝 t]
        fun s : ℝ ↦ φ (s * φ.domainLen) := by
      filter_upwards [Ioo_mem_nhds ht_mem.1 ht_mem.2] with s hs
      rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hs)]
    rw [heq_nhds.deriv_eq]
    have hlin : HasDerivAt (fun s : ℝ ↦ s * φ.domainLen) φ.domainLen t := by
      simpa using (hasDerivAt_id t).mul_const φ.domainLen
    by_cases hdiff : DifferentiableAt ℝ φ (t * φ.domainLen)
    · have hcomp : HasDerivAt (fun s : ℝ ↦ φ (s * φ.domainLen))
          (φ.domainLen • deriv φ (t * φ.domainLen)) t :=
        HasDerivAt.scomp t hdiff.hasDerivAt hlin
      rw [hcomp.deriv, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg φ.domainLen_nonneg, ht hmemL, mul_one]
    · exfalso
      have hzero : deriv φ (t * φ.domainLen) = 0 := deriv_zero_of_not_differentiableAt hdiff
      have h1 := ht hmemL
      rw [hzero, norm_zero] at h1
      exact zero_ne_one h1

/-- Constant-speed reparameterization `Φ : 𝒞 → 𝒞*`, `(Φ φ)(t) = φ(t L(φ))` (`\eqref{Phi}`,
lines 229–230). -/
noncomputable def ArcLengthCurve.toConstSpeed {d : ℕ} (φ : ArcLengthCurve d) :
    ConstSpeedCurve d where
  toFun := fun t ↦ φ ((projIcc 0 1 zero_le_one t : ℝ) * φ.domainLen)
  eq_projIcc := fun t ↦ by
    have hidem : (projIcc 0 1 zero_le_one (projIcc 0 1 zero_le_one t : ℝ) : ℝ) =
        (projIcc 0 1 zero_le_one t : ℝ) :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one (projIcc 0 1 zero_le_one t).2)
    rw [hidem]
  lipschitzOn := by
    refine ⟨Real.toNNReal φ.domainLen, ?_⟩
    intro s hs t ht
    simp only [projIcc_of_mem zero_le_one hs, projIcc_of_mem zero_le_one ht]
    calc
      edist (φ (s * φ.domainLen)) (φ (t * φ.domainLen)) ≤
          1 * edist (s * φ.domainLen) (t * φ.domainLen) := φ.lipschitzWith_one _ _
      _ = ↑(Real.toNNReal φ.domainLen) * edist s t := by
        rw [one_mul, edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, ← sub_mul, abs_mul,
          abs_of_nonneg φ.domainLen_nonneg, mul_comm,
          ENNReal.ofReal_mul φ.domainLen_nonneg]
        rfl
  const_speed := ⟨φ.domainLen, φ.domainLen_nonneg, ae_toConstSpeed_deriv φ⟩

/-- Evaluation of `Φ(φ)` on `[0, 1]` (`\eqref{Phi}`). -/
@[simp]
theorem ArcLengthCurve.toConstSpeed_apply_of_mem {d : ℕ} (φ : ArcLengthCurve d)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    φ.toConstSpeed t = φ (t * φ.length) := by
  change φ ((projIcc 0 1 zero_le_one t : ℝ) * φ.domainLen) = φ (t * φ.length)
  rw [projIcc_of_mem zero_le_one ht, φ.length_eq_domainLen]

/-- `L(Φ(φ)) = L(φ)`. -/
@[simp]
theorem ArcLengthCurve.length_toConstSpeed {d : ℕ} (φ : ArcLengthCurve d) :
    φ.toConstSpeed.length = φ.length := by
  rw [φ.length_eq_domainLen]
  exact φ.toConstSpeed.length_eq_of_ae_speed φ.domainLen_nonneg (ae_toConstSpeed_deriv φ)

/-- `Γ_{Φ(φ)} = Γ_φ`. -/
@[simp]
theorem ArcLengthCurve.curveImage_toConstSpeed {d : ℕ} (φ : ArcLengthCurve d) :
    φ.toConstSpeed.curveImage = φ.curveImage := by
  ext y
  simp only [ConstSpeedCurve.curveImage_def, ArcLengthCurve.curveImage_def, mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [φ.toConstSpeed_apply_of_mem ht, φ.length_eq_domainLen]
    exact ⟨t * φ.domainLen, ⟨mul_nonneg ht.1 φ.domainLen_nonneg,
      mul_le_of_le_one_left φ.domainLen_nonneg ht.2⟩, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    by_cases hL : φ.domainLen = 0
    · refine ⟨0, ⟨le_refl 0, zero_le_one⟩, ?_⟩
      have hs0 : s = 0 := le_antisymm (hs.2.trans_eq hL) hs.1
      subst hs0
      simp [ArcLengthCurve.toConstSpeed_apply_of_mem]
    · have hLpos : 0 < φ.domainLen := lt_of_le_of_ne φ.domainLen_nonneg (Ne.symm hL)
      have ht : s / φ.domainLen ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hs.1 φ.domainLen_nonneg, (div_le_one hLpos).2 hs.2⟩
      refine ⟨s / φ.domainLen, ht, ?_⟩
      rw [φ.toConstSpeed_apply_of_mem ht, φ.length_eq_domainLen, div_mul_cancel₀ _ hL]

/-- Time-reversed curve `φ̃(t) := φ(L(φ) - t)` in `𝒞` (lines 560, 569–572). -/
def ArcLengthCurve.reverse {d : ℕ} (φ : ArcLengthCurve d) : ArcLengthCurve d where
  domainLen := φ.domainLen
  domainLen_nonneg := φ.domainLen_nonneg
  toFun := fun t ↦ φ (φ.domainLen - t)
  eq_projIcc := fun t ↦ by
    rw [φ.eq_projIcc (φ.domainLen - t),
      φ.eq_projIcc (φ.domainLen - (projIcc 0 φ.domainLen φ.domainLen_nonneg t : ℝ))]
    congr 1
    simp only [coe_projIcc, min_def, max_def]
    split_ifs <;> linarith [φ.domainLen_nonneg]
  lipschitzOn := by
    refine ⟨1, ?_⟩
    intro s _ t _
    calc
      edist (φ (φ.domainLen - s)) (φ (φ.domainLen - t)) ≤
          1 * edist (φ.domainLen - s) (φ.domainLen - t) := φ.lipschitzWith_one _ _
      _ = 1 * edist s t := by
        rw [one_mul, one_mul, edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
        congr 1
        rw [sub_sub_sub_cancel_left, abs_sub_comm]
  unit_speed := by
    have hae0 : ∀ᵐ u ∂volume, u ∈ Ioo 0 φ.domainLen → ‖deriv φ u‖ = 1 :=
      (ae_restrict_iff' measurableSet_Ioo).1 φ.unit_speed
    have hmap : QuasiMeasurePreserving (fun t : ℝ ↦ φ.domainLen - t) volume volume := by
      simpa [sub_eq_add_neg] using
        (Measure.quasiMeasurePreserving_add_smul (μ := volume) φ.domainLen
          (neg_ne_zero.2 one_ne_zero))
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hmap.ae hae0] with t ht ht_mem
    have hmem : φ.domainLen - t ∈ Ioo 0 φ.domainLen :=
      ⟨sub_pos.2 ht_mem.2, sub_lt_self _ ht_mem.1⟩
    have hlin : HasDerivAt (fun s : ℝ ↦ φ.domainLen - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub φ.domainLen
    by_cases hdiff : DifferentiableAt ℝ φ (φ.domainLen - t)
    · have hcomp : HasDerivAt (fun s : ℝ ↦ φ (φ.domainLen - s))
          ((-1 : ℝ) • deriv φ (φ.domainLen - t)) t :=
        HasDerivAt.scomp t hdiff.hasDerivAt hlin
      rw [hcomp.deriv, norm_smul, Real.norm_eq_abs, abs_neg, abs_one, one_mul, ht hmem]
    · exfalso
      have hzero : deriv φ (φ.domainLen - t) = 0 := deriv_zero_of_not_differentiableAt hdiff
      have h1 := ht hmem
      rw [hzero, norm_zero] at h1
      exact zero_ne_one h1

@[simp]
theorem ArcLengthCurve.reverse_domainLen {d : ℕ} (φ : ArcLengthCurve d) :
    φ.reverse.domainLen = φ.domainLen := by
  rfl

@[simp]
theorem ArcLengthCurve.reverse_apply {d : ℕ} (φ : ArcLengthCurve d) (t : ℝ) :
    φ.reverse t = φ (φ.length - t) := by
  rw [φ.length_eq_domainLen]
  rfl

@[simp]
theorem ArcLengthCurve.reverse_length {d : ℕ} (φ : ArcLengthCurve d) :
    φ.reverse.length = φ.length := by
  rw [ArcLengthCurve.length_eq_domainLen, ArcLengthCurve.reverse_domainLen,
    ArcLengthCurve.length_eq_domainLen]

@[simp]
theorem ArcLengthCurve.reverse_reverse {d : ℕ} (φ : ArcLengthCurve d) :
    φ.reverse.reverse = φ := by
  refine ArcLengthCurve.ext_on (by simp) fun t _ ↦ ?_
  simp

@[simp]
theorem ArcLengthCurve.curveImage_reverse {d : ℕ} (φ : ArcLengthCurve d) :
    φ.reverse.curveImage = φ.curveImage := by
  rw [ArcLengthCurve.curveImage_eq_range, ArcLengthCurve.curveImage_eq_range]
  ext y
  simp only [mem_range]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨φ.length - t, by simp⟩
  · rintro ⟨t, rfl⟩
    exact ⟨φ.length - t, by simp⟩

/-- Restriction `φ|_{[t₁, t₂]}` shifted to `[0, t₂ - t₁]` as an element of `𝒞` (line 614). -/
noncomputable def ArcLengthCurve.restrictSubinterval {d : ℕ} (φ : ArcLengthCurve d)
    (t₁ t₂ : ℝ) (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ φ.length) :
    ArcLengthCurve d where
  domainLen := t₂ - t₁
  domainLen_nonneg := sub_nonneg.2 ht₁₂
  toFun := fun s ↦ φ (t₁ + (projIcc 0 (t₂ - t₁) (sub_nonneg.2 ht₁₂) s : ℝ))
  eq_projIcc := fun s ↦ by
    have hidem : (projIcc 0 (t₂ - t₁) (sub_nonneg.2 ht₁₂)
        (projIcc 0 (t₂ - t₁) (sub_nonneg.2 ht₁₂) s : ℝ) : ℝ) =
        (projIcc 0 (t₂ - t₁) (sub_nonneg.2 ht₁₂) s : ℝ) :=
      congrArg Subtype.val
        (projIcc_of_mem (sub_nonneg.2 ht₁₂) (projIcc 0 (t₂ - t₁) (sub_nonneg.2 ht₁₂) s).2)
    rw [hidem]
  lipschitzOn := by
    refine ⟨1, ?_⟩
    intro s hs u hu
    simp only [projIcc_of_mem (sub_nonneg.2 ht₁₂) hs, projIcc_of_mem (sub_nonneg.2 ht₁₂) hu]
    calc
      edist (φ (t₁ + s)) (φ (t₁ + u)) ≤ 1 * edist (t₁ + s) (t₁ + u) := φ.lipschitzWith_one _ _
      _ = 1 * edist s u := by simp [edist_add_left]
  unit_speed := by
    have ht₂' : t₂ ≤ φ.domainLen := by rwa [← φ.length_eq_domainLen]
    have hae0 : ∀ᵐ u ∂volume, u ∈ Ioo 0 φ.domainLen → ‖deriv φ u‖ = 1 :=
      (ae_restrict_iff' measurableSet_Ioo).1 φ.unit_speed
    have hmap : QuasiMeasurePreserving (fun s : ℝ ↦ t₁ + s) volume volume := by
      simpa using (Measure.quasiMeasurePreserving_add_smul (μ := volume) t₁ one_ne_zero)
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hmap.ae hae0] with s hs hs_mem
    have hmem : t₁ + s ∈ Ioo 0 φ.domainLen :=
      ⟨by linarith [hs_mem.1], by linarith [hs_mem.2]⟩
    have heq : (fun r : ℝ ↦ φ (t₁ + (projIcc 0 (t₂ - t₁) (sub_nonneg.2 ht₁₂) r : ℝ))) =ᶠ[𝓝 s]
        fun r : ℝ ↦ φ (t₁ + r) := by
      filter_upwards [Ioo_mem_nhds hs_mem.1 hs_mem.2] with r hr
      rw [projIcc_of_mem (sub_nonneg.2 ht₁₂) (Ioo_subset_Icc_self hr)]
    rw [heq.deriv_eq]
    have hlin : HasDerivAt (fun r : ℝ ↦ t₁ + r) 1 s := by
      simpa using (hasDerivAt_id s).const_add t₁
    by_cases hdiff : DifferentiableAt ℝ φ (t₁ + s)
    · have hcomp : HasDerivAt (fun r : ℝ ↦ φ (t₁ + r))
          ((1 : ℝ) • deriv φ (t₁ + s)) s :=
        HasDerivAt.scomp s hdiff.hasDerivAt hlin
      rw [hcomp.deriv, one_smul, hs hmem]
    · exfalso
      have hzero : deriv φ (t₁ + s) = 0 := deriv_zero_of_not_differentiableAt hdiff
      have h1 := hs hmem
      rw [hzero, norm_zero] at h1
      exact zero_ne_one h1

@[simp]
theorem ArcLengthCurve.restrictSubinterval_domainLen {d : ℕ} (φ : ArcLengthCurve d)
    (t₁ t₂ : ℝ) (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ φ.length) :
    (φ.restrictSubinterval t₁ t₂ ht₁ ht₁₂ ht₂).domainLen = t₂ - t₁ := by
  rfl

@[simp]
theorem ArcLengthCurve.restrictSubinterval_length {d : ℕ} (φ : ArcLengthCurve d)
    (t₁ t₂ : ℝ) (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ φ.length) :
    (φ.restrictSubinterval t₁ t₂ ht₁ ht₁₂ ht₂).length = t₂ - t₁ := by
  rw [ArcLengthCurve.length_eq_domainLen, ArcLengthCurve.restrictSubinterval_domainLen]

@[simp]
theorem ArcLengthCurve.restrictSubinterval_apply_of_mem {d : ℕ} (φ : ArcLengthCurve d)
    (t₁ t₂ : ℝ) (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ φ.length)
    {s : ℝ} (hs : s ∈ Icc 0 (t₂ - t₁)) :
    φ.restrictSubinterval t₁ t₂ ht₁ ht₁₂ ht₂ s = φ (t₁ + s) := by
  have hdef : φ.restrictSubinterval t₁ t₂ ht₁ ht₁₂ ht₂ s =
      φ (t₁ + (projIcc 0 (t₂ - t₁) (sub_nonneg.2 ht₁₂) s : ℝ)) := by rfl
  rw [hdef, projIcc_of_mem (sub_nonneg.2 ht₁₂) hs]

end Papers.arxiv_2012_14532
