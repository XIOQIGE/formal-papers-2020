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

public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2012_14532.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# `H²` Curve Regularity, Squared Curvature Integral, and Curvature-Penalized Energy

Problem 1.3 (`\label{main}`, `\eqref{curv}`) functional `ℰ_μ^{λ,ε,p}` on `𝒞`, `H²` membership
via `TauCeti.Wkp`, `C¹` Sobolev embedding on `[0, L(φ)]`, Cauchy–Schwarz tangent variation
inequality, and the reparameterization curvature identity `\eqref{note}`.

## Main declarations

- `Papers.«arxiv-2012.14532».ConstSpeedCurve.MemH2`: coordinatewise `W^{2,2}(0, 1)` membership.
- `Papers.«arxiv-2012.14532».ConstSpeedCurve.curvatureVec` / `curvatureSqIntegral`: geometric
  curvature vector `|γ'|⁻¹ d/ds (γ' / |γ'|)` and `∫_0^1 |κ_γ|² ds` (lines 872, 1195–1201).
- `Papers.«arxiv-2012.14532».ArcLengthCurve.MemH2`: coordinatewise `W^{2,2}(0, L(φ))` membership
  for `φ ∈ 𝒞` (`H²([0, L(φ)]; ℝ^d) ∩ 𝒞` in `\eqref{curv}`).
- `Papers.«arxiv-2012.14532».ArcLengthCurve.curvatureVec` / `curvatureSqIntegral`: curvature
  `d/dt (φ' / ‖φ'‖)` and `∫_0^{L(φ)} |κ_φ|² dℒ¹` (Problem 1.3, lines 333–343).
- `Papers.«arxiv-2012.14532».curvPenalizedEnergy`: extended-real functional `ℰ_μ^{λ,ε,p}` from
  Problem 1.3 (`\eqref{curv}`).
- `Papers.«arxiv-2012.14532».curvPenalizedEnergy_lt_top_imp_contDiffOn`: finite `ℰ_μ^{λ,ε,p}`
  implies `C¹` regularity on `[0, L(φ)]` via 1D Sobolev embedding (lines 373–374).
- `Papers.«arxiv-2012.14532».ArcLengthCurve.norm_derivWithin_sub_sq_le_mul_setIntegral`:
  Cauchy–Schwarz velocity-difference inequality `‖φ'(t₁) - φ'(t₀)‖² ≤ |t₁ - t₀| ∫_{t₀}^{t₁} |κ_φ|²`
  (used in Lemma 3.1 and Theorem 1.4).
- `Papers.«arxiv-2012.14532».ArcLengthCurve.curvatureSqIntegral_toConstSpeed`: identity
  `∫_0^1 |κ_{Φ(φ)}|² ds = L(φ)⁻¹ ∫_0^{L(φ)} |κ_φ|² dℒ¹` (`\eqref{note}`, line 1201).

## Source correspondence

- `curve-pen-arXiv.tex`, Problem 1.3 (`\label{main}`, `\eqref{curv}`, lines 327–377)
- `curve-pen-arXiv.tex`, constant-speed curvature formula (line 872) and `\eqref{note}`
  (lines 1192–1203)
- `curve-pen-arXiv.tex`, Cauchy–Schwarz curvature estimate (lines 1540–1542, 1847–1849)

## Formalization notes

- For general finite measures `μ`, the singleton upper bound on `⨅_𝒞 ℰ_μ^{λ,ε,p}` carries the
  total mass factor `μ.real Set.univ` (`curvPenalizedEnergy_singleton_le`).
  See `Papers/arxiv-2012.14532/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2012_14532

open MeasureTheory Metric Set Filter TauCeti
open scoped ENNReal NNReal Real InnerProductSpace Topology

/-! ### Private continuity, calculus, and finite-sum integration helpers -/

private theorem eqOn_Icc_of_ae_eq_Ioo {E : Type*} [TopologicalSpace E] [T2Space E]
    {a b : ℝ} (hab : a < b) {f g : ℝ → E}
    (hf : Continuous f) (hg : Continuous g)
    (hae : f =ᵐ[volume.restrict (Ioo a b)] g) : EqOn f g (Icc a b) := by
  have hIoo : EqOn f g (Ioo a b) :=
    Measure.eqOn_open_of_ae_eq hae isOpen_Ioo hf.continuousOn hg.continuousOn
  rw [← closure_Ioo hab.ne]
  exact hIoo.closure hf hg

private theorem coe_projIcc_congr {b₁ b₂ : ℝ} (h₁ : 0 ≤ b₁) (h₂ : 0 ≤ b₂)
    (hb : b₁ = b₂) (t : ℝ) :
    (projIcc 0 b₁ h₁ t : ℝ) = (projIcc 0 b₂ h₂ t : ℝ) := by
  subst hb
  rfl

private theorem hasDerivAt_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → ℝ → E} {f' : ι → E} {t : ℝ}
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun r ↦ ∑ i ∈ s, f i r) (∑ i ∈ s, f' i) t := by
  induction s using Finset.cons_induction with
  | empty => simpa using hasDerivAt_const t (0 : E)
  | cons a s ha ih =>
    have heq : (fun r ↦ ∑ i ∈ Finset.cons a s ha, f i r) =
        fun r ↦ f a r + ∑ i ∈ s, f i r := funext fun _ ↦ Finset.sum_cons _
    rw [heq, Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private theorem hasDerivAt_euclideanSpace {d : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin d)} {v : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (h : ∀ i : Fin d, HasDerivAt (fun s ↦ f s i) (v i) t) :
    HasDerivAt f v t := by
  have hsum := hasDerivAt_finset_sum Finset.univ fun i _ ↦
    (h i).smul_const (EuclideanSpace.single i (1 : ℝ))
  have hf : (fun r ↦ ∑ i : Fin d, (f r i) • EuclideanSpace.single i (1 : ℝ)) = f := by
    funext r; ext j; simp [Pi.single_apply]
  have hv : (∑ i : Fin d, (v i) • EuclideanSpace.single i (1 : ℝ)) = v := by
    ext j; simp [Pi.single_apply]
  rwa [hf, hv] at hsum

private theorem integrable_finset_sum_fun {α ι F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] (s : Finset ι) {μ : Measure α} {f : ι → α → F}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ Finset.cons a s ha, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := funext fun _ ↦ Finset.sum_cons _
    rw [heq]
    exact (hf a (Finset.mem_cons_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private theorem integral_finset_sum_fun {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) {μ : Measure α} {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hrest : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    have heq : (fun x ↦ ∑ i ∈ Finset.cons a s ha, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := funext fun _ ↦ Finset.sum_cons _
    rw [heq, Finset.sum_cons, integral_add (hf a (Finset.mem_cons_self a s)) hrest,
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

/-! ### `H²` regularity and curvature on `ConstSpeedCurve` (`𝒞*`) -/

/-- Coordinatewise `W^{2,2}((0, 1); ℝ^d)` regularity of `γ ∈ 𝒞*`. -/
def ConstSpeedCurve.MemH2 {d : ℕ} (γ : ConstSpeedCurve d) : Prop :=
  ∀ i : Fin d, ∃ u : Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2,
    Wkp.value 2 u =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun t ↦ γ t i

theorem ConstSpeedCurve.memH2_def {d : ℕ} (γ : ConstSpeedCurve d) :
    γ.MemH2 = ∀ i : Fin d, ∃ u : Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 u =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun t ↦ γ t i := by
  rfl

/-- Geometric curvature vector `κ_γ(t) := ‖γ'(t)‖⁻¹ d/ds (‖γ'(s)‖⁻¹ γ'(s))|_{s=t}` for `γ ∈ 𝒞*`
(line 872). -/
noncomputable def ConstSpeedCurve.curvatureVec {d : ℕ} (γ : ConstSpeedCurve d) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  ‖deriv γ t‖⁻¹ • deriv (fun s ↦ ‖deriv γ s‖⁻¹ • deriv γ s) t

theorem ConstSpeedCurve.curvatureVec_def {d : ℕ} (γ : ConstSpeedCurve d) (t : ℝ) :
    γ.curvatureVec t = ‖deriv γ t‖⁻¹ • deriv (fun s ↦ ‖deriv γ s‖⁻¹ • deriv γ s) t := by
  rfl

/-- Integrated squared curvature `∫_0^1 ‖κ_γ(t)‖² dt` of `γ ∈ 𝒞*` (lines 780, 1195). -/
noncomputable def ConstSpeedCurve.curvatureSqIntegral {d : ℕ} (γ : ConstSpeedCurve d) : ℝ :=
  ∫ t in Ioo (0 : ℝ) 1, ‖γ.curvatureVec t‖ ^ 2

theorem ConstSpeedCurve.curvatureSqIntegral_def {d : ℕ} (γ : ConstSpeedCurve d) :
    γ.curvatureSqIntegral = ∫ t in Ioo (0 : ℝ) 1, ‖γ.curvatureVec t‖ ^ 2 := by
  rfl

/-- Nonnegativity of `ConstSpeedCurve.curvatureSqIntegral`. -/
theorem ConstSpeedCurve.curvatureSqIntegral_nonneg {d : ℕ} (γ : ConstSpeedCurve d) :
    0 ≤ γ.curvatureSqIntegral :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-! ### `H²` regularity, `C¹` embedding, and curvature on `ArcLengthCurve` (`𝒞`) -/

/-- Coordinatewise `W^{2,2}((0, L(φ)); ℝ^d)` regularity of `φ ∈ 𝒞` (`H²([0, L(φ)]; ℝ^d) ∩ 𝒞`
in Problem 1.3 `\eqref{curv}`, line 334). When `L(φ) = 0`, `[0, 0] = {0}` and `MemH2` holds
vacuously. -/
def ArcLengthCurve.MemH2 {d : ℕ} (φ : ArcLengthCurve d) : Prop :=
  0 < φ.length → ∀ i : Fin d,
    ∃ u : Wkp volume ⟨Ioo 0 φ.length, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 u =ᵐ[volume.restrict (Ioo 0 φ.length)] fun t ↦ φ t i

theorem ArcLengthCurve.memH2_def {d : ℕ} (φ : ArcLengthCurve d) :
    φ.MemH2 = (0 < φ.length → ∀ i : Fin d,
      ∃ u : Wkp volume ⟨Ioo 0 φ.length, isOpen_Ioo⟩ 2 2,
        Wkp.value 2 u =ᵐ[volume.restrict (Ioo 0 φ.length)] fun t ↦ φ t i) := by
  rfl

/-- Every singleton curve belongs to `H²([0, 0]; ℝ^d) ∩ 𝒞`. -/
@[simp]
theorem ArcLengthCurve.memH2_singleton {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    (ArcLengthCurve.singleton z).MemH2 := by
  intro hL
  simp at hL

/-- Unique `W^{2,2}(0, L(φ))` coordinate witness of `φ ∈ H² ∩ 𝒞` when `0 < L(φ)`. -/
noncomputable def ArcLengthCurve.wkpCoord {d : ℕ} (φ : ArcLengthCurve d)
    (hL : 0 < φ.length) (hH2 : φ.MemH2) (i : Fin d) :
    Wkp volume ⟨Ioo 0 φ.length, isOpen_Ioo⟩ 2 2 :=
  (hH2 hL i).choose

/-- `Wkp.value 2 (φ.wkpCoord hL hH2 i)` agrees a.e. on `(0, L(φ))` with `t ↦ φ t i`. -/
theorem ArcLengthCurve.value_wkpCoord_ae {d : ℕ} (φ : ArcLengthCurve d)
    (hL : 0 < φ.length) (hH2 : φ.MemH2) (i : Fin d) :
    Wkp.value 2 (φ.wkpCoord hL hH2 i) =ᵐ[volume.restrict (Ioo 0 φ.length)] fun t ↦ φ t i :=
  (hH2 hL i).choose_spec

/-- Pointwise identity on `ℝ` between `t ↦ φ t i` and the clamped continuous representative of
`φ.wkpCoord`. -/
theorem ArcLengthCurve.apply_eq_intervalRepresentativeL {d : ℕ} (φ : ArcLengthCurve d)
    (hL : 0 < φ.length) (hH2 : φ.MemH2) (i : Fin d) (t : ℝ) :
    φ t i = W1p.intervalRepresentativeL hL
      (Wkp.lowerOrder 1 (φ.wkpCoord hL hH2 i)) (projIcc 0 φ.length hL.le t) := by
  set u := φ.wkpCoord hL hH2 i
  set g : ℝ → ℝ := fun s ↦
    W1p.intervalRepresentativeL hL (Wkp.lowerOrder 1 u) (projIcc 0 φ.length hL.le s)
  have hcont_f : Continuous (fun s ↦ φ s i) :=
    (EuclideanSpace.proj i).continuous.comp φ.continuous
  have hcont_g : Continuous g :=
    (W1p.intervalRepresentativeL hL (Wkp.lowerOrder 1 u)).continuous.comp continuous_projIcc
  have hae : (fun s ↦ φ s i) =ᵐ[volume.restrict (Ioo 0 φ.length)] g := by
    have h1 := φ.value_wkpCoord_ae hL hH2 i
    rw [Wkp.value_succ, Wkp.value_one] at h1
    exact h1.symm.trans (W1p.value_ae_eq_intervalRepresentativeL hL (Wkp.lowerOrder 1 u))
  have hIcc := eqOn_Icc_of_ae_eq_Ioo hL hcont_f hcont_g hae
  have ht_clamped : φ t i = φ (projIcc 0 φ.length hL.le t) i := by
    conv_lhs => rw [φ.eq_projIcc t]
    rw [coe_projIcc_congr φ.domainLen_nonneg hL.le φ.length_eq_domainLen.symm t]
  have h1 : φ (projIcc 0 φ.length hL.le t) i = g (projIcc 0 φ.length hL.le t) :=
    hIcc (projIcc 0 φ.length hL.le t).2
  have h2 : g (projIcc 0 φ.length hL.le t) =
      W1p.intervalRepresentativeL hL (Wkp.lowerOrder 1 u) (projIcc 0 φ.length hL.le t) := by
    dsimp only [g]
    rw [projIcc_of_mem hL.le (projIcc 0 φ.length hL.le t).2]
  exact (ht_clamped.trans h1).trans h2

/-- Continuous tangent vector map `Icc 0 L(φ) → ℝ^d` for `φ ∈ H² ∩ 𝒞` with `0 < L(φ)`. -/
noncomputable def ArcLengthCurve.tangentMap {d : ℕ} (φ : ArcLengthCurve d)
    (hL : 0 < φ.length) (hH2 : φ.MemH2) :
    C(Icc 0 φ.length, EuclideanSpace ℝ (Fin d)) where
  toFun t := WithLp.toLp 2 fun i ↦ Wkp.derivIntervalRepresentativeL hL (φ.wkpCoord hL hH2 i) t
  continuous_toFun :=
    (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i ↦ (Wkp.derivIntervalRepresentativeL hL (φ.wkpCoord hL hH2 i)).continuous)

@[simp]
theorem ArcLengthCurve.tangentMap_apply_coord {d : ℕ} (φ : ArcLengthCurve d)
    (hL : 0 < φ.length) (hH2 : φ.MemH2) (t : Icc 0 φ.length) (i : Fin d) :
    φ.tangentMap hL hH2 t i = Wkp.derivIntervalRepresentativeL hL (φ.wkpCoord hL hH2 i) t := by
  rfl

/-- At every interior time `t ∈ (0, L(φ))`, `φ` has classical derivative `φ.tangentMap`. -/
theorem ArcLengthCurve.hasDerivAt_of_memH2 {d : ℕ} (φ : ArcLengthCurve d)
    (hL : 0 < φ.length) (hH2 : φ.MemH2) {t : ℝ} (ht : t ∈ Ioo 0 φ.length) :
    HasDerivAt φ (φ.tangentMap hL hH2 ⟨t, Ioo_subset_Icc_self ht⟩) t := by
  refine hasDerivAt_euclideanSpace fun i ↦ ?_
  have hfun : (fun s ↦ φ s i) = fun s ↦ W1p.intervalRepresentativeL hL
      (Wkp.lowerOrder 1 (φ.wkpCoord hL hH2 i)) (projIcc 0 φ.length hL.le s) :=
    funext (φ.apply_eq_intervalRepresentativeL hL hH2 i)
  rw [hfun]
  exact Wkp.hasDerivAt_intervalRepresentativeL hL (φ.wkpCoord hL hH2 i) ht

/-- Interior derivative evaluation for `φ ∈ H² ∩ 𝒞`. -/
theorem ArcLengthCurve.deriv_of_memH2 {d : ℕ} (φ : ArcLengthCurve d)
    (hL : 0 < φ.length) (hH2 : φ.MemH2) {t : ℝ} (ht : t ∈ Ioo 0 φ.length) :
    deriv φ t = φ.tangentMap hL hH2 ⟨t, Ioo_subset_Icc_self ht⟩ :=
  (φ.hasDerivAt_of_memH2 hL hH2 ht).deriv

/-- Fundamental theorem of calculus on `[0, L(φ)]`: `φ t - φ s = ∫ r in s..t, tangentMap r`. -/
theorem ArcLengthCurve.sub_eq_intervalIntegral_tangentMap {d : ℕ} (φ : ArcLengthCurve d)
    (hL : 0 < φ.length) (hH2 : φ.MemH2) {s t : ℝ}
    (hs : s ∈ Icc 0 φ.length) (ht : t ∈ Icc 0 φ.length) :
    φ t - φ s = ∫ r in s..t, φ.tangentMap hL hH2 (projIcc 0 φ.length hL.le r) := by
  have hGcont : Continuous (fun r ↦ φ.tangentMap hL hH2 (projIcc 0 φ.length hL.le r)) :=
    (φ.tangentMap hL hH2).continuous.comp continuous_projIcc
  symm
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right φ.continuous.continuousOn
    (fun r hr ↦ ?_) (hGcont.intervalIntegrable s t)
  have hrIoo : r ∈ Ioo 0 φ.length :=
    ⟨lt_of_le_of_lt (le_min hs.1 ht.1) hr.1, lt_of_lt_of_le hr.2 (max_le hs.2 ht.2)⟩
  have hd := (φ.hasDerivAt_of_memH2 hL hH2 hrIoo).hasDerivWithinAt (s := Ioi r)
  simpa only [projIcc_of_mem hL.le (Ioo_subset_Icc_self hrIoo)] using hd

/-- At every `t ∈ [0, L(φ)]` (including endpoints), `φ` has within-interval derivative
`φ.tangentMap`. -/
theorem ArcLengthCurve.hasDerivWithinAt_Icc_of_memH2 {d : ℕ} (φ : ArcLengthCurve d)
    (hL : 0 < φ.length) (hH2 : φ.MemH2) {t : ℝ} (ht : t ∈ Icc 0 φ.length) :
    HasDerivWithinAt φ (φ.tangentMap hL hH2 ⟨t, ht⟩) (Icc 0 φ.length) t := by
  let G : ℝ → EuclideanSpace ℝ (Fin d) :=
    fun r ↦ φ.tangentMap hL hH2 (projIcc 0 φ.length hL.le r)
  have hGcont : Continuous G := (φ.tangentMap hL hH2).continuous.comp continuous_projIcc
  let P : ℝ → EuclideanSpace ℝ (Fin d) := fun r ↦ φ 0 + ∫ s in (0 : ℝ)..r, G s
  have hPderiv : HasDerivAt P (G t) t := by
    have h1 := intervalIntegral.integral_hasDerivAt_right
      (hGcont.intervalIntegrable 0 t)
      (hGcont.stronglyMeasurableAtFilter volume (𝓝 t)) hGcont.continuousAt
    simpa [P] using h1.const_add (φ 0)
  have hEq : EqOn φ P (Icc 0 φ.length) := fun r hr ↦ by
    have hsub := φ.sub_eq_intervalIntegral_tangentMap hL hH2 (left_mem_Icc.2 hL.le) hr
    simp only [P, G, ← hsub, add_sub_cancel]
  have hGt : G t = φ.tangentMap hL hH2 ⟨t, ht⟩ := by
    simp only [G, projIcc_of_mem hL.le ht]
  rw [← hGt]
  exact hPderiv.hasDerivWithinAt.congr hEq (hEq ht)

/-- Evaluation of `derivWithin φ (Icc 0 φ.length)` on `[0, L(φ)]` for `φ ∈ H² ∩ 𝒞`. -/
theorem ArcLengthCurve.derivWithin_Icc_of_memH2 {d : ℕ} (φ : ArcLengthCurve d)
    (hL : 0 < φ.length) (hH2 : φ.MemH2) {t : ℝ} (ht : t ∈ Icc 0 φ.length) :
    derivWithin φ (Icc 0 φ.length) t = φ.tangentMap hL hH2 ⟨t, ht⟩ :=
  (φ.hasDerivWithinAt_Icc_of_memH2 hL hH2 ht).derivWithin (uniqueDiffOn_Icc hL t ht)

/-- Every `φ ∈ H² ∩ 𝒞` is `C¹` regular on `[0, L(φ)]` (1D Sobolev embedding, lines 373–374). -/
theorem ArcLengthCurve.contDiffOn_Icc_of_memH2 {d : ℕ} (φ : ArcLengthCurve d)
    (hH2 : φ.MemH2) : ContDiffOn ℝ 1 φ (Icc 0 φ.length) := by
  rcases eq_or_lt_of_le φ.length_nonneg with h0 | hL
  · rw [← h0, Icc_self]
    exact (contDiff_const (c := φ 0)).contDiffOn.congr fun s hs ↦ by rw [mem_singleton_iff.1 hs]
  · let G : ℝ → EuclideanSpace ℝ (Fin d) :=
      fun r ↦ φ.tangentMap hL hH2 (projIcc 0 φ.length hL.le r)
    have hGcont : Continuous G := (φ.tangentMap hL hH2).continuous.comp continuous_projIcc
    let P : ℝ → EuclideanSpace ℝ (Fin d) := fun r ↦ φ 0 + ∫ s in (0 : ℝ)..r, G s
    have hP_deriv : ∀ r, HasDerivAt P (G r) r := fun r ↦ by
      have h1 := intervalIntegral.integral_hasDerivAt_right
        (hGcont.intervalIntegrable 0 r)
        (hGcont.stronglyMeasurableAtFilter volume (𝓝 r)) hGcont.continuousAt
      simpa [P] using h1.const_add (φ 0)
    have hP_c1 : ContDiff ℝ 1 P := by
      rw [contDiff_one_iff_deriv]
      refine ⟨fun r ↦ (hP_deriv r).differentiableAt, ?_⟩
      have hd : deriv P = G := funext fun r ↦ (hP_deriv r).deriv
      rwa [hd]
    have hEq : EqOn φ P (Icc 0 φ.length) := fun r hr ↦ by
      have hsub := φ.sub_eq_intervalIntegral_tangentMap hL hH2 (left_mem_Icc.2 hL.le) hr
      simp only [P, G, ← hsub, add_sub_cancel]
    exact hP_c1.contDiffOn.congr hEq

/-- Every tangent vector `φ.tangentMap hL hH2 t` has unit Euclidean norm on `[0, L(φ)]`. -/
@[simp]
theorem ArcLengthCurve.norm_tangentMap {d : ℕ} (φ : ArcLengthCurve d)
    (hL : 0 < φ.length) (hH2 : φ.MemH2) (t : Icc 0 φ.length) :
    ‖φ.tangentMap hL hH2 t‖ = 1 := by
  let f : ℝ → ℝ := fun s ↦ ‖φ.tangentMap hL hH2 (projIcc 0 φ.length hL.le s)‖
  have hf_cont : Continuous f :=
    continuous_norm.comp ((φ.tangentMap hL hH2).continuous.comp continuous_projIcc)
  have hae : f =ᵐ[volume.restrict (Ioo 0 φ.length)] fun _ ↦ (1 : ℝ) := by
    have hu0 : ∀ᵐ s ∂volume, s ∈ Ioo 0 φ.length → ‖deriv φ s‖ = 1 := by
      have hu := (ae_restrict_iff' measurableSet_Ioo).1 φ.unit_speed
      rwa [← φ.length_eq_domainLen] at hu
    refine (ae_restrict_iff' measurableSet_Ioo).2 ?_
    filter_upwards [hu0] with s hs hs_mem
    simp only [f, projIcc_of_mem hL.le (Ioo_subset_Icc_self hs_mem),
      ← φ.deriv_of_memH2 hL hH2 hs_mem, hs hs_mem]
  have hIcc := eqOn_Icc_of_ae_eq_Ioo hL hf_cont continuous_const hae
  simpa only [f, projIcc_of_mem hL.le t.2] using hIcc t.2

/-- Unit norm `‖deriv φ t‖ = 1` at every interior point `t ∈ (0, L(φ))` when `φ.MemH2`. -/
theorem ArcLengthCurve.norm_deriv_of_memH2 {d : ℕ} (φ : ArcLengthCurve d)
    (hL : 0 < φ.length) (hH2 : φ.MemH2) {t : ℝ} (ht : t ∈ Ioo 0 φ.length) :
    ‖deriv φ t‖ = 1 := by
  rw [φ.deriv_of_memH2 hL hH2 ht, φ.norm_tangentMap hL hH2]

/-- Unit norm `‖derivWithin φ (Icc 0 φ.length) t‖ = 1` for all `t ∈ [0, L(φ)]` when `φ.MemH2`
and `0 < L(φ)`. -/
theorem ArcLengthCurve.norm_derivWithin_Icc_of_memH2 {d : ℕ} (φ : ArcLengthCurve d)
    (hL : 0 < φ.length) (hH2 : φ.MemH2) {t : ℝ} (ht : t ∈ Icc 0 φ.length) :
    ‖derivWithin φ (Icc 0 φ.length) t‖ = 1 := by
  rw [φ.derivWithin_Icc_of_memH2 hL hH2 ht, φ.norm_tangentMap hL hH2]

/-- Curvature vector `κ_φ(t) := d/ds (‖φ'(s)‖⁻¹ φ'(s))|_{s=t}` for `φ ∈ 𝒞`
(Problem 1.3 `\label{main}`, lines 341–342). -/
noncomputable def ArcLengthCurve.curvatureVec {d : ℕ} (φ : ArcLengthCurve d) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  deriv (fun s ↦ ‖deriv φ s‖⁻¹ • deriv φ s) t

theorem ArcLengthCurve.curvatureVec_def {d : ℕ} (φ : ArcLengthCurve d) (t : ℝ) :
    φ.curvatureVec t = deriv (fun s ↦ ‖deriv φ s‖⁻¹ • deriv φ s) t := by
  rfl

/-- For `φ ∈ H² ∩ 𝒞` and `t ∈ (0, L(φ))`, `φ.curvatureVec t = deriv (deriv φ) t`. -/
theorem ArcLengthCurve.curvatureVec_eq_deriv_deriv {d : ℕ} (φ : ArcLengthCurve d)
    (hL : 0 < φ.length) (hH2 : φ.MemH2) {t : ℝ} (ht : t ∈ Ioo 0 φ.length) :
    φ.curvatureVec t = deriv (deriv φ) t := by
  rw [ArcLengthCurve.curvatureVec_def]
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  rw [φ.norm_deriv_of_memH2 hL hH2 hs, inv_one, one_smul]

/-- Integrated squared curvature `∫_0^{L(φ)} |κ_φ|² dℒ¹` of `φ ∈ 𝒞`
(Problem 1.3 `\eqref{curv}`, line 334). -/
noncomputable def ArcLengthCurve.curvatureSqIntegral {d : ℕ} (φ : ArcLengthCurve d) : ℝ :=
  ∫ t in Ioo 0 φ.length, ‖φ.curvatureVec t‖ ^ 2

theorem ArcLengthCurve.curvatureSqIntegral_def {d : ℕ} (φ : ArcLengthCurve d) :
    φ.curvatureSqIntegral = ∫ t in Ioo 0 φ.length, ‖φ.curvatureVec t‖ ^ 2 := by
  rfl

@[simp]
theorem ArcLengthCurve.curvatureSqIntegral_singleton {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    (ArcLengthCurve.singleton z).curvatureSqIntegral = 0 := by
  simp [ArcLengthCurve.curvatureSqIntegral_def]

/-- Nonnegativity of `ArcLengthCurve.curvatureSqIntegral`. -/
theorem ArcLengthCurve.curvatureSqIntegral_nonneg {d : ℕ} (φ : ArcLengthCurve d) :
    0 ≤ φ.curvatureSqIntegral :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Almost everywhere on `(0, L(φ))`, `deriv (deriv φ)` agrees coordinatewise with the weak
second derivative `W1p.gradient (Wkp.derivW1pL 0 φ.length 2 (φ.wkpCoord hL hH2 i))`. -/
theorem ArcLengthCurve.ae_hasDerivAt_tangentMap {d : ℕ} (φ : ArcLengthCurve d)
    (hL : 0 < φ.length) (hH2 : φ.MemH2) :
    ∀ᵐ t, t ∈ Ioo 0 φ.length →
      HasDerivAt (fun s ↦ φ.tangentMap hL hH2 (projIcc 0 φ.length hL.le s))
        (WithLp.toLp 2 fun i ↦
          (W1p.gradient (Wkp.derivW1pL 0 φ.length 2 (φ.wkpCoord hL hH2 i)) : ℝ → ℝ) t) t := by
  have hall : ∀ i : Fin d, ∀ᵐ t, t ∈ uIoc 0 φ.length →
      HasDerivAt (fun s ↦ W1p.intervalRepresentativeL hL
        (Wkp.derivW1pL 0 φ.length 2 (φ.wkpCoord hL hH2 i)) (projIcc 0 φ.length hL.le s))
        ((W1p.gradient (Wkp.derivW1pL 0 φ.length 2 (φ.wkpCoord hL hH2 i)) : ℝ → ℝ) t) t :=
    fun i ↦ W1p.ae_hasDerivAt_intervalRepresentativeL hL
      (Wkp.derivW1pL 0 φ.length 2 (φ.wkpCoord hL hH2 i))
  rw [← ae_all_iff] at hall
  filter_upwards [hall] with t ht htIoo
  refine hasDerivAt_euclideanSpace fun i ↦ ?_
  have htIoc : t ∈ uIoc 0 φ.length := by
    rw [uIoc_of_le hL.le]
    exact Ioo_subset_Ioc_self htIoo
  simp only [ArcLengthCurve.tangentMap_apply_coord]
  rw [Wkp.derivIntervalRepresentativeL_def hL (φ.wkpCoord hL hH2 i)]
  exact ht i htIoc

/-- Almost everywhere on `(0, L(φ))`, `φ.curvatureVec` equals the `L²` weak second derivative. -/
theorem ArcLengthCurve.curvatureVec_ae_eq_weakSecondDeriv {d : ℕ} (φ : ArcLengthCurve d)
    (hL : 0 < φ.length) (hH2 : φ.MemH2) :
    φ.curvatureVec =ᵐ[volume.restrict (Ioo 0 φ.length)]
      fun t ↦ WithLp.toLp 2 fun i ↦
        (W1p.gradient (Wkp.derivW1pL 0 φ.length 2 (φ.wkpCoord hL hH2 i)) : ℝ → ℝ) t := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [φ.ae_hasDerivAt_tangentMap hL hH2] with t ht htIoo
  rw [φ.curvatureVec_eq_deriv_deriv hL hH2 htIoo]
  have heq : deriv φ =ᶠ[𝓝 t] fun s ↦ φ.tangentMap hL hH2 (projIcc 0 φ.length hL.le s) := by
    filter_upwards [Ioo_mem_nhds htIoo.1 htIoo.2] with s hs
    simp only [φ.deriv_of_memH2 hL hH2 hs, projIcc_of_mem hL.le (Ioo_subset_Icc_self hs)]
  rw [heq.deriv_eq, (ht htIoo).deriv]

/-- Integrability of `s ↦ ‖φ.curvatureVec s‖ ^ 2` on `(0, L(φ))` when `φ.MemH2`. -/
theorem ArcLengthCurve.integrableOn_curvatureVec_sq {d : ℕ} (φ : ArcLengthCurve d)
    (hH2 : φ.MemH2) : IntegrableOn (fun s ↦ ‖φ.curvatureVec s‖ ^ 2) (Ioo 0 φ.length) volume := by
  rcases eq_or_lt_of_le φ.length_nonneg with h0 | hL
  · rw [← h0, Ioo_self]
    exact integrableOn_empty
  · have hae : (fun s ↦ ∑ i : Fin d,
        ‖(W1p.gradient (Wkp.derivW1pL 0 φ.length 2 (φ.wkpCoord hL hH2 i)) : ℝ → ℝ) s‖ ^ 2)
        =ᵐ[volume.restrict (Ioo 0 φ.length)] fun s ↦ ‖φ.curvatureVec s‖ ^ 2 := by
      filter_upwards [φ.curvatureVec_ae_eq_weakSecondDeriv hL hH2] with s hs
      rw [hs, PiLp.norm_sq_eq_of_L2]
    have hint : Integrable (fun s ↦ ∑ i : Fin d,
        ‖(W1p.gradient (Wkp.derivW1pL 0 φ.length 2 (φ.wkpCoord hL hH2 i)) : ℝ → ℝ) s‖ ^ 2)
        (volume.restrict (Ioo 0 φ.length)) :=
      integrable_finset_sum_fun Finset.univ fun i _ ↦
        (Lp.memLp (W1p.gradient
          (Wkp.derivW1pL 0 φ.length 2 (φ.wkpCoord hL hH2 i)))).integrable_norm_pow two_ne_zero
    exact hint.congr hae

/-- Identity `∫_0^{L(φ)} ‖κ_φ‖² = ∑_{i=1}^d ‖(φ_i')'‖_{L²(0, L(φ))}²` for `φ ∈ H² ∩ 𝒞`. -/
theorem ArcLengthCurve.curvatureSqIntegral_eq_sum_norm_gradient_sq {d : ℕ} (φ : ArcLengthCurve d)
    (hL : 0 < φ.length) (hH2 : φ.MemH2) :
    φ.curvatureSqIntegral = ∑ i : Fin d,
      ‖W1p.gradient (Wkp.derivW1pL 0 φ.length 2 (φ.wkpCoord hL hH2 i))‖ ^ 2 := by
  rw [ArcLengthCurve.curvatureSqIntegral_def]
  have hae : (fun s ↦ ‖φ.curvatureVec s‖ ^ 2) =ᵐ[volume.restrict (Ioo 0 φ.length)]
      fun s ↦ ∑ i : Fin d,
        ‖(W1p.gradient (Wkp.derivW1pL 0 φ.length 2 (φ.wkpCoord hL hH2 i)) : ℝ → ℝ) s‖ ^ 2 := by
    filter_upwards [φ.curvatureVec_ae_eq_weakSecondDeriv hL hH2] with s hs
    rw [hs, PiLp.norm_sq_eq_of_L2]
  rw [integral_congr_ae hae,
    integral_finset_sum_fun Finset.univ (μ := volume.restrict (Ioo 0 φ.length)) fun i _ ↦
      (Lp.memLp (W1p.gradient
        (Wkp.derivW1pL 0 φ.length 2 (φ.wkpCoord hL hH2 i)))).integrable_norm_pow two_ne_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact Lp.integral_norm_sq_eq_norm_sq
    (W1p.gradient (Wkp.derivW1pL 0 φ.length 2 (φ.wkpCoord hL hH2 i)))

/-- Integrability of `φ.curvatureVec` on `[0, L(φ)]` when `φ.MemH2`. -/
theorem ArcLengthCurve.integrableOn_curvatureVec_Icc {d : ℕ} (φ : ArcLengthCurve d)
    (hH2 : φ.MemH2) : IntegrableOn φ.curvatureVec (Icc 0 φ.length) volume := by
  rcases eq_or_lt_of_le φ.length_nonneg with h0 | hL
  · rw [← h0, Icc_self]
    simp [IntegrableOn]
  · have : IsFiniteMeasure (volume.restrict (Ioo 0 φ.length)) :=
      isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
    have hae : (fun t ↦ ∑ i : Fin d,
        ((W1p.gradient (Wkp.derivW1pL 0 φ.length 2 (φ.wkpCoord hL hH2 i)) : ℝ → ℝ) t) •
          EuclideanSpace.single i (1 : ℝ))
        =ᵐ[volume.restrict (Ioo 0 φ.length)] φ.curvatureVec := by
      filter_upwards [φ.curvatureVec_ae_eq_weakSecondDeriv hL hH2] with t ht
      rw [ht]
      ext j
      simp [Pi.single_apply]
    have hint_sum : Integrable (fun t ↦ ∑ i : Fin d,
        ((W1p.gradient (Wkp.derivW1pL 0 φ.length 2 (φ.wkpCoord hL hH2 i)) : ℝ → ℝ) t) •
          EuclideanSpace.single i (1 : ℝ))
        (volume.restrict (Ioo 0 φ.length)) :=
      integrable_finset_sum_fun Finset.univ fun i _ ↦
        ((Lp.memLp (W1p.gradient (Wkp.derivW1pL 0 φ.length 2 (φ.wkpCoord hL hH2 i)))).integrable
          one_le_two).smul_const _
    have hint_Ioo : IntegrableOn φ.curvatureVec (Ioo 0 φ.length) volume := hint_sum.congr hae
    rwa [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]

/-- Fundamental theorem of calculus for `φ'` on `[0, L(φ)]`:
`derivWithin φ (Icc 0 φ.length) t₁ - derivWithin φ (Icc 0 φ.length) t₀ = ∫ s in t₀..t₁, κ_φ(s)`. -/
theorem ArcLengthCurve.derivWithin_sub_eq_intervalIntegral_curvatureVec {d : ℕ}
    (φ : ArcLengthCurve d) (hL : 0 < φ.length) (hH2 : φ.MemH2)
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ Icc 0 φ.length) (ht₁ : t₁ ∈ Icc 0 φ.length) :
    derivWithin φ (Icc 0 φ.length) t₁ - derivWithin φ (Icc 0 φ.length) t₀ =
      ∫ s in t₀..t₁, φ.curvatureVec s := by
  rw [φ.derivWithin_Icc_of_memH2 hL hH2 ht₁, φ.derivWithin_Icc_of_memH2 hL hH2 ht₀]
  have hint : IntervalIntegrable φ.curvatureVec volume t₀ t₁ :=
    ((φ.integrableOn_curvatureVec_Icc hH2).mono_set (uIcc_subset_Icc ht₀ ht₁)).intervalIntegrable
  ext i
  have hproj : (∫ s in t₀..t₁, φ.curvatureVec s) i = ∫ s in t₀..t₁, (φ.curvatureVec s) i :=
    ((EuclideanSpace.proj i).intervalIntegral_comp_comm hint).symm
  rw [hproj]
  let v := Wkp.derivW1pL 0 φ.length 2 (φ.wkpCoord hL hH2 i)
  have hftc := W1p.integral_gradient_eq_intervalRepresentativeL_sub hL v ⟨t₀, ht₀⟩ ⟨t₁, ht₁⟩
  change Wkp.derivIntervalRepresentativeL hL (φ.wkpCoord hL hH2 i) ⟨t₁, ht₁⟩ -
      Wkp.derivIntervalRepresentativeL hL (φ.wkpCoord hL hH2 i) ⟨t₀, ht₀⟩ = _
  rw [Wkp.derivIntervalRepresentativeL_def, ← hftc]
  refine intervalIntegral.integral_congr_ae ?_
  have hae0 := (ae_restrict_iff' measurableSet_Ioo).1 (φ.curvatureVec_ae_eq_weakSecondDeriv hL hH2)
  have hend : ∀ᵐ s ∂volume, s ≠ 0 ∧ s ≠ φ.length :=
    (ae_iff.2 (by simp)).and (ae_iff.2 (by simp))
  filter_upwards [hae0, hend] with s hs hne hs_mem
  have hs_Icc : s ∈ Icc 0 φ.length :=
    (uIoc_subset_uIcc.trans (uIcc_subset_Icc ht₀ ht₁)) hs_mem
  have hs_Ioo : s ∈ Ioo 0 φ.length :=
    ⟨lt_of_le_of_ne hs_Icc.1 hne.1.symm, lt_of_le_of_ne hs_Icc.2 hne.2⟩
  exact congrArg (fun w : EuclideanSpace ℝ (Fin d) ↦ w i) (hs hs_Ioo).symm

/-- **Cauchy–Schwarz velocity-difference inequality** (lines 1540–1542, 1847–1849):
For `φ ∈ H² ∩ 𝒞` and `0 ≤ t₀ ≤ t₁ ≤ L(φ)`,
`‖derivWithin φ (Icc 0 L(φ)) t₁ - derivWithin φ (Icc 0 L(φ)) t₀‖² ≤
(t₁ - t₀) ∫_{t₀}^{t₁} ‖κ_φ‖²`. -/
theorem ArcLengthCurve.norm_derivWithin_sub_sq_le_mul_setIntegral {d : ℕ}
    (φ : ArcLengthCurve d) (hH2 : φ.MemH2)
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ ≤ t₁) (ht₁ : t₁ ≤ φ.length) :
    ‖derivWithin φ (Icc 0 φ.length) t₁ - derivWithin φ (Icc 0 φ.length) t₀‖ ^ 2 ≤
      (t₁ - t₀) * ∫ s in Ioo t₀ t₁, ‖φ.curvatureVec s‖ ^ 2 := by
  rcases eq_or_lt_of_le ht₀₁ with rfl | hlt
  · simp
  · have hL : 0 < φ.length := lt_of_le_of_lt ht₀ (hlt.trans_le ht₁)
    have hsub := φ.derivWithin_sub_eq_intervalIntegral_curvatureVec hL hH2
      ⟨ht₀, ht₀₁.trans ht₁⟩ ⟨ht₀.trans ht₀₁, ht₁⟩
    rw [hsub, intervalIntegral.integral_of_le ht₀₁,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    have hnorm_le : ‖∫ s in Ioo t₀ t₁, φ.curvatureVec s‖ ≤
        ∫ s in Ioo t₀ t₁, ‖φ.curvatureVec s‖ := norm_integral_le_integral_norm _
    have hsq1 : ‖∫ s in Ioo t₀ t₁, φ.curvatureVec s‖ ^ 2 ≤
        (∫ s in Ioo t₀ t₁, ‖φ.curvatureVec s‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    refine hsq1.trans ?_
    set Δ := t₁ - t₀
    have hΔ : 0 < Δ := sub_pos.2 hlt
    set I := ∫ s in Ioo t₀ t₁, ‖φ.curvatureVec s‖
    have hint1 : Integrable (fun s ↦ ‖φ.curvatureVec s‖) (volume.restrict (Ioo t₀ t₁)) :=
      ((φ.integrableOn_curvatureVec_Icc hH2).mono_set
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc ht₀ ht₁))).norm
    have hint2 : Integrable (fun s ↦ ‖φ.curvatureVec s‖ ^ 2) (volume.restrict (Ioo t₀ t₁)) :=
      (φ.integrableOn_curvatureVec_sq hH2).mono_set (Ioo_subset_Ioo ht₀ ht₁)
    have hnn : 0 ≤ ∫ s in Ioo t₀ t₁, (Δ * ‖φ.curvatureVec s‖ - I) ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : ∫ s in Ioo t₀ t₁, (Δ * ‖φ.curvatureVec s‖ - I) ^ 2 =
        Δ ^ 2 * (∫ s in Ioo t₀ t₁, ‖φ.curvatureVec s‖ ^ 2) - Δ * I ^ 2 := by
      have heq : (fun s ↦ (Δ * ‖φ.curvatureVec s‖ - I) ^ 2) =
          fun s ↦ (Δ ^ 2 * ‖φ.curvatureVec s‖ ^ 2 - (2 * Δ * I) * ‖φ.curvatureVec s‖) + I ^ 2 := by
        funext s; ring
      have h_add : ∫ s in Ioo t₀ t₁,
          (Δ ^ 2 * ‖φ.curvatureVec s‖ ^ 2 - (2 * Δ * I) * ‖φ.curvatureVec s‖) + I ^ 2 =
          (∫ s in Ioo t₀ t₁, (Δ ^ 2 * ‖φ.curvatureVec s‖ ^ 2 - (2 * Δ * I) * ‖φ.curvatureVec s‖)) +
            ∫ _s in Ioo t₀ t₁, I ^ 2 :=
        integral_add ((hint2.const_mul (Δ ^ 2)).sub (hint1.const_mul (2 * Δ * I)))
          (integrable_const (I ^ 2))
      have h_sub : ∫ s in Ioo t₀ t₁,
          (Δ ^ 2 * ‖φ.curvatureVec s‖ ^ 2 - (2 * Δ * I) * ‖φ.curvatureVec s‖) =
          (∫ s in Ioo t₀ t₁, Δ ^ 2 * ‖φ.curvatureVec s‖ ^ 2) -
            ∫ s in Ioo t₀ t₁, (2 * Δ * I) * ‖φ.curvatureVec s‖ :=
        integral_sub (hint2.const_mul (Δ ^ 2)) (hint1.const_mul (2 * Δ * I))
      rw [heq, h_add, h_sub, integral_const_mul, integral_const_mul, integral_const,
        measureReal_restrict_apply_univ, measureReal_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal hΔ.le, smul_eq_mul]
      ring
    rw [hexp] at hnn
    nlinarith

/-- Symmetric form of `norm_derivWithin_sub_sq_le_mul_setIntegral` for arbitrary
`t₀, t₁ ∈ [0, L(φ)]`: `‖φ'(t₁) - φ'(t₀)‖² ≤ |t₁ - t₀| ∫_0^{L(φ)} ‖κ_φ‖²`. -/
theorem ArcLengthCurve.norm_derivWithin_sub_sq_le_mul_curvatureSqIntegral {d : ℕ}
    (φ : ArcLengthCurve d) (hH2 : φ.MemH2)
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ Icc 0 φ.length) (ht₁ : t₁ ∈ Icc 0 φ.length) :
    ‖derivWithin φ (Icc 0 φ.length) t₁ - derivWithin φ (Icc 0 φ.length) t₀‖ ^ 2 ≤
      |t₁ - t₀| * φ.curvatureSqIntegral := by
  wlog hle : t₀ ≤ t₁ generalizing t₀ t₁
  · rw [norm_sub_rev, abs_sub_comm]
    exact this ht₁ ht₀ (le_of_not_ge hle)
  rw [abs_of_nonneg (sub_nonneg.2 hle), ArcLengthCurve.curvatureSqIntegral_def]
  refine (φ.norm_derivWithin_sub_sq_le_mul_setIntegral hH2 ht₀.1 hle ht₁.2).trans ?_
  exact mul_le_mul_of_nonneg_left
    (setIntegral_mono_set (φ.integrableOn_curvatureVec_sq hH2)
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall (Ioo_subset_Ioo ht₀.1 ht₁.2)))
    (sub_nonneg.2 hle)

/-- **Reparameterization curvature identity `\eqref{note}`** (lines 1192–1203):
For `φ ∈ H² ∩ 𝒞` with `0 < L(φ)`, `(Φ φ).curvatureSqIntegral = φ.curvatureSqIntegral / L(φ)`. -/
theorem ArcLengthCurve.curvatureSqIntegral_toConstSpeed {d : ℕ}
    (φ : ArcLengthCurve d) (hL : 0 < φ.length) (hH2 : φ.MemH2) :
    φ.toConstSpeed.curvatureSqIntegral = φ.curvatureSqIntegral / φ.length := by
  have hderiv_toCS : ∀ s ∈ Ioo (0 : ℝ) 1,
      deriv φ.toConstSpeed s = φ.length • deriv φ (s * φ.length) ∧
      ‖deriv φ.toConstSpeed s‖ = φ.length := by
    intro s hs
    have hsL : s * φ.length ∈ Ioo 0 φ.length :=
      ⟨mul_pos hs.1 hL, by simpa using mul_lt_mul_of_pos_right hs.2 hL⟩
    have heq : (φ.toConstSpeed : ℝ → EuclideanSpace ℝ (Fin d)) =ᶠ[𝓝 s]
        fun r ↦ φ (r * φ.length) := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
      exact φ.toConstSpeed_apply_of_mem (Ioo_subset_Icc_self hr)
    have hcomp : HasDerivAt (fun r ↦ φ (r * φ.length))
        (φ.length • deriv φ (s * φ.length)) s := by
      have hd := φ.hasDerivAt_of_memH2 hL hH2 hsL
      rw [← φ.deriv_of_memH2 hL hH2 hsL] at hd
      exact HasDerivAt.scomp s hd ((hasDerivAt_id s).mul_const φ.length |>.congr_deriv (by ring))
    have hd_eq : deriv φ.toConstSpeed s = φ.length • deriv φ (s * φ.length) := by
      rw [heq.deriv_eq, hcomp.deriv]
    refine ⟨hd_eq, ?_⟩
    rw [hd_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hL,
      φ.norm_deriv_of_memH2 hL hH2 hsL, mul_one]
  have hae_curv : ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      φ.toConstSpeed.curvatureVec s = φ.curvatureVec (s * φ.length) := by
    have hmap : QuasiMeasurePreserving (fun s : ℝ ↦ s * φ.length) volume volume := by
      simpa [mul_comm] using
        (Measure.quasiMeasurePreserving_add_smul (μ := volume) (0 : ℝ) hL.ne')
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hmap.ae (φ.ae_hasDerivAt_tangentMap hL hH2)] with s hs hs_mem
    have hsL : s * φ.length ∈ Ioo 0 φ.length :=
      ⟨mul_pos hs_mem.1 hL, by simpa using mul_lt_mul_of_pos_right hs_mem.2 hL⟩
    rw [ConstSpeedCurve.curvatureVec_def, (hderiv_toCS s hs_mem).2]
    have heq_unit : (fun r ↦ ‖deriv φ.toConstSpeed r‖⁻¹ • deriv φ.toConstSpeed r) =ᶠ[𝓝 s]
        fun r ↦ φ.tangentMap hL hH2 (projIcc 0 φ.length hL.le (r * φ.length)) := by
      filter_upwards [Ioo_mem_nhds hs_mem.1 hs_mem.2] with r hr
      have hrL : r * φ.length ∈ Ioo 0 φ.length :=
        ⟨mul_pos hr.1 hL, by simpa using mul_lt_mul_of_pos_right hr.2 hL⟩
      rw [(hderiv_toCS r hr).2, (hderiv_toCS r hr).1, inv_smul_smul₀ hL.ne',
        φ.deriv_of_memH2 hL hH2 hrL, projIcc_of_mem hL.le (Ioo_subset_Icc_self hrL)]
    rw [heq_unit.deriv_eq]
    have hcomp : HasDerivAt
        (fun r ↦ φ.tangentMap hL hH2 (projIcc 0 φ.length hL.le (r * φ.length)))
        (φ.length • WithLp.toLp 2 fun i ↦
          (W1p.gradient (Wkp.derivW1pL 0 φ.length 2 (φ.wkpCoord hL hH2 i)) : ℝ → ℝ)
            (s * φ.length)) s := by
      simpa [Function.comp_def] using
        HasDerivAt.scomp s (hs hsL)
          ((hasDerivAt_id s).mul_const φ.length |>.congr_deriv (by ring))
    rw [hcomp.deriv, inv_smul_smul₀ hL.ne', φ.curvatureVec_eq_deriv_deriv hL hH2 hsL]
    have heq_d : deriv φ =ᶠ[𝓝 (s * φ.length)]
        fun u ↦ φ.tangentMap hL hH2 (projIcc 0 φ.length hL.le u) := by
      filter_upwards [Ioo_mem_nhds hsL.1 hsL.2] with u hu
      rw [φ.deriv_of_memH2 hL hH2 hu, projIcc_of_mem hL.le (Ioo_subset_Icc_self hu)]
    rw [heq_d.deriv_eq, (hs hsL).deriv]
  rw [ConstSpeedCurve.curvatureSqIntegral_def]
  have hae_sq : (fun s ↦ ‖φ.toConstSpeed.curvatureVec s‖ ^ 2) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun s ↦ ‖φ.curvatureVec (s * φ.length)‖ ^ 2 := by
    filter_upwards [hae_curv] with s hs
    rw [hs]
  rw [integral_congr_ae hae_sq, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_right (fun u ↦ ‖φ.curvatureVec u‖ ^ 2) hL.ne',
    zero_mul, one_mul, intervalIntegral.integral_of_le hL.le,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc, smul_eq_mul,
    ← ArcLengthCurve.curvatureSqIntegral_def, div_eq_inv_mul]

/-! ### Curvature-penalized functional `ℰ_μ^{λ,ε,p}` (Problem 1.3, `\eqref{curv}`) -/

/-- Curvature-penalized average-distance functional `ℰ_μ^{λ,ε,p} : 𝒞 → EReal` from Problem 1.3
(`\label{main}`, `\eqref{curv}`, lines 331–336):
`∫ d(x, Γ_φ)^p dμ + λ L(φ) + ε ∫_0^{L(φ)} |κ_φ|² dℒ¹` if `φ ∈ H²([0, L(φ)]; ℝ^d) ∩ 𝒞`,
and `+∞` (`⊤`) otherwise. -/
noncomputable def curvPenalizedEnergy {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (lam eps p : ℝ) (φ : ArcLengthCurve d) : EReal :=
  @ite EReal φ.MemH2 (Classical.propDecidable φ.MemH2)
    ((avgDistCurveEnergy μ lam p φ + eps * φ.curvatureSqIntegral : ℝ) : EReal) ⊤

theorem curvPenalizedEnergy_def {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (lam eps p : ℝ) (φ : ArcLengthCurve d) :
    curvPenalizedEnergy μ lam eps p φ =
      @ite EReal φ.MemH2 (Classical.propDecidable φ.MemH2)
        ((avgDistCurveEnergy μ lam p φ + eps * φ.curvatureSqIntegral : ℝ) : EReal) ⊤ := by
  rfl

/-- Evaluation of `ℰ_μ^{λ,ε,p}(φ)` when `φ.MemH2`. -/
theorem curvPenalizedEnergy_of_memH2 {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (lam eps p : ℝ)
    {φ : ArcLengthCurve d} (h : φ.MemH2) :
    curvPenalizedEnergy μ lam eps p φ =
      ((avgDistCurveEnergy μ lam p φ + eps * φ.curvatureSqIntegral : ℝ) : EReal) := by
  rw [curvPenalizedEnergy_def]
  split_ifs
  rfl

/-- Evaluation of `ℰ_μ^{λ,ε,p}(φ)` when `¬ φ.MemH2`. -/
theorem curvPenalizedEnergy_of_not_memH2 {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (lam eps p : ℝ)
    {φ : ArcLengthCurve d} (h : ¬ φ.MemH2) :
    curvPenalizedEnergy μ lam eps p φ = ⊤ := by
  rw [curvPenalizedEnergy_def]
  split_ifs
  rfl

/-- `ℰ_μ^{λ,ε,p}(φ) < +∞` if and only if `φ ∈ H²([0, L(φ)]; ℝ^d) ∩ 𝒞`. -/
@[simp]
theorem curvPenalizedEnergy_lt_top_iff {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {lam eps p : ℝ} {φ : ArcLengthCurve d} :
    curvPenalizedEnergy μ lam eps p φ < ⊤ ↔ φ.MemH2 := by
  by_cases h : φ.MemH2
  · rw [curvPenalizedEnergy_of_memH2 _ _ _ _ h]
    exact ⟨fun _ ↦ h, fun _ ↦ EReal.coe_lt_top _⟩
  · rw [curvPenalizedEnergy_of_not_memH2 _ _ _ _ h]
    exact ⟨fun hlt ↦ (lt_irrefl ⊤ hlt).elim, fun hm ↦ (h hm).elim⟩

/-- Finite penalized energy implies `C¹` regularity on `[0, L(φ)]` via 1D Sobolev embedding
(lines 373–374). -/
theorem curvPenalizedEnergy_lt_top_imp_contDiffOn {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {lam eps p : ℝ} {φ : ArcLengthCurve d}
    (hfin : curvPenalizedEnergy μ lam eps p φ < ⊤) :
    ContDiffOn ℝ 1 φ (Icc 0 φ.length) :=
  φ.contDiffOn_Icc_of_memH2 (curvPenalizedEnergy_lt_top_iff.1 hfin)

/-- On any singleton curve, `ℰ_μ^{λ,ε,p}(singleton z) = ∫ dist(x, z)^p dμ(x)`. -/
@[simp]
theorem curvPenalizedEnergy_singleton {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (lam eps p : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    curvPenalizedEnergy μ lam eps p (ArcLengthCurve.singleton z) =
      ((∫ x, dist x z ^ p ∂μ : ℝ) : EReal) := by
  rw [curvPenalizedEnergy_of_memH2 _ _ _ _ (ArcLengthCurve.memH2_singleton z)]
  simp

/-- Singleton upper bound on `ℰ_μ^{λ,ε,p}` for `z ∈ supp μ` and general finite measures `μ`. -/
theorem curvPenalizedEnergy_singleton_le {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hsupp : IsCompact μ.support) (lam eps : ℝ) {p : ℝ} (hp : 0 ≤ p)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ μ.support) :
    curvPenalizedEnergy μ lam eps p (ArcLengthCurve.singleton z) ≤
      ((diam μ.support ^ p * μ.real univ : ℝ) : EReal) := by
  rw [curvPenalizedEnergy_singleton, EReal.coe_le_coe_iff]
  simpa using avgDistCurveEnergy_singleton_le hsupp lam hp hz

/-- Specialization of `curvPenalizedEnergy_singleton_le` to probability measures. -/
theorem curvPenalizedEnergy_singleton_le_of_isProbabilityMeasure {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hsupp : IsCompact μ.support) (lam eps : ℝ) {p : ℝ} (hp : 0 ≤ p)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ μ.support) :
    curvPenalizedEnergy μ lam eps p (ArcLengthCurve.singleton z) ≤
      ((diam μ.support ^ p : ℝ) : EReal) := by
  simpa using curvPenalizedEnergy_singleton_le hsupp lam eps hp hz

/-- Lower bound `((avgDistCurveEnergy μ lam p φ : ℝ) : EReal) ≤ curvPenalizedEnergy μ lam eps p φ`
whenever `0 ≤ eps`. -/
theorem coe_avgDistCurveEnergy_le_curvPenalizedEnergy {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (lam : ℝ) {eps : ℝ} (heps : 0 ≤ eps)
    (p : ℝ) (φ : ArcLengthCurve d) :
    ((avgDistCurveEnergy μ lam p φ : ℝ) : EReal) ≤ curvPenalizedEnergy μ lam eps p φ := by
  by_cases h : φ.MemH2
  · rw [curvPenalizedEnergy_of_memH2 _ _ _ _ h, EReal.coe_le_coe_iff]
    linarith [mul_nonneg heps φ.curvatureSqIntegral_nonneg]
  · rw [curvPenalizedEnergy_of_not_memH2 _ _ _ _ h]
    exact le_top

end Papers.arxiv_2012_14532

