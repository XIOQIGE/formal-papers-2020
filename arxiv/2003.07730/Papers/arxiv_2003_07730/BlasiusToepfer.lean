module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Fazio, "The Non-Iterative
   Transformation Method", arXiv:2003.07730v1, https://arxiv.org/abs/2003.07730. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2003_07730.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Blasius Similarity Reduction and Töpfer Scaling (`arXiv:2003.07730v1`, Sections 2–3)

Formalization of Sections 2 and 3 of Riccardo Fazio, *The Non-Iterative Transformation Method*
(`arXiv:2003.07730v1`), proving under standard Lean axioms:

- **Stream-function equivalence (Eqs. (1)–(3))**: any `C²` stream function `ψ(y, z)` on `{y > 0}`
  induces a divergence-free velocity field `(v, w) = (∂ψ/∂z, -∂ψ/∂y)`
  (`stream_function_satisfies_continuity`), and any `C³` solution of the stream-function PDE
  yields a solution of the boundary-layer PDE (`stream_function_to_pde`).
- **Blasius similarity reduction (Eqs. (4)–(5))**: any solution `f` of the Blasius
  boundary-value problem induces a stream-function solution `ψ(y, z) = (ν y V∞)^{1/2} f(η)`
  with `η = z (V∞ / (ν y))^{1/2}` (`blasius_similarity_reduction`).
- **Power-series expansion and Töpfer scaling group (Section 3, Eqs. (6)–(17))**: explicit
  coefficients `C₃, …, C₁₁`, vanishing outside `n ≡ 2 (mod 3)`
  (`blasiusSeriesCoeff_eq_zero_of_mod_three_ne_two`), scaling law
  `C_{3k+2}(λ) = λ^{k+1} C_{3k+2}(1)` (`blasiusSeriesCoeff_scaling`), mutual inverse and
  derivative scaling laws for `toepferForwardScale` and `toepferInverseScale`, and equivalence
  between the Blasius BVP and Töpfer's auxiliary IVP (`toepfer_forward_ivp_of_bvp`,
  `toepfer_bvp_of_auxiliary_ivp`).
-/

public section

namespace Papers.arxiv_2003_07730

open Filter Topology

section FluidFlowAndBlasius

private lemma isOpen_rightHalfPlane : IsOpen {p : ℝ × ℝ | 0 < p.1} :=
  isOpen_lt continuous_const continuous_fst

private lemma hasDerivAt_sliceY {u : ℝ × ℝ → ℝ} {y z : ℝ}
    (hu : DifferentiableAt ℝ u (y, z)) :
    HasDerivAt (fun y' ↦ u (y', z)) (fderiv ℝ u (y, z) (1, 0)) y := by
  have h1 : HasFDerivAt (fun y' : ℝ ↦ (y', z)) ((1 : ℝ →L[ℝ] ℝ).prod 0) y :=
    (hasFDerivAt_id y).prodMk (hasFDerivAt_const z y)
  have hc : HasDerivAt (u ∘ fun y' : ℝ ↦ (y', z)) (fderiv ℝ u (y, z) (1, 0)) y := by
    simpa using (hu.hasFDerivAt.comp y h1).hasDerivAt
  exact hc

private lemma hasDerivAt_sliceZ {u : ℝ × ℝ → ℝ} {y z : ℝ}
    (hu : DifferentiableAt ℝ u (y, z)) :
    HasDerivAt (fun z' ↦ u (y, z')) (fderiv ℝ u (y, z) (0, 1)) z := by
  have h1 : HasFDerivAt (fun z' : ℝ ↦ (y, z')) ((0 : ℝ →L[ℝ] ℝ).prod 1) z :=
    (hasFDerivAt_const y z).prodMk (hasFDerivAt_id z)
  have hc : HasDerivAt (u ∘ fun z' : ℝ ↦ (y, z')) (fderiv ℝ u (y, z) (0, 1)) z := by
    simpa using (hu.hasFDerivAt.comp z h1).hasDerivAt
  exact hc

private lemma partialY_eq_fderiv {u : ℝ × ℝ → ℝ} {y z : ℝ}
    (hu : DifferentiableAt ℝ u (y, z)) :
    partialY u y z = fderiv ℝ u (y, z) (1, 0) := by
  rw [partialY_def]
  exact (hasDerivAt_sliceY hu).deriv

private lemma partialZ_eq_fderiv {u : ℝ × ℝ → ℝ} {y z : ℝ}
    (hu : DifferentiableAt ℝ u (y, z)) :
    partialZ u y z = fderiv ℝ u (y, z) (0, 1) := by
  rw [partialZ_def]
  exact (hasDerivAt_sliceZ hu).deriv

private lemma partialYZ_eq_sndFDeriv {ψ : ℝ × ℝ → ℝ} {y z : ℝ}
    (hψ : ContDiffAt ℝ 2 ψ (y, z)) :
    partialYZ ψ y z = fderiv ℝ (fderiv ℝ ψ) (y, z) (1, 0) (0, 1) := by
  rw [partialYZ_def]
  have hdiff_ev : ∀ᶠ q in 𝓝 (y, z), DifferentiableAt ℝ ψ q :=
    (hψ.eventually (by norm_num)).mono fun q hq ↦ hq.differentiableAt (by norm_num)
  have heq : (fun y' ↦ partialZ ψ y' z) =ᶠ[𝓝 y] fun y' ↦ fderiv ℝ ψ (y', z) (0, 1) :=
    ((continuous_id.prodMk continuous_const).continuousAt.eventually hdiff_ev).mono
      fun _ hy' ↦ partialZ_eq_fderiv hy'
  rw [heq.deriv_eq]
  have hf' : DifferentiableAt ℝ (fderiv ℝ ψ) (y, z) :=
    (hψ.fderiv_right (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)).differentiableAt (by norm_num)
  have happ := hf'.hasFDerivAt.clm_apply (hasFDerivAt_const (0, 1) (y, z))
  have h1 : HasFDerivAt (fun y' : ℝ ↦ (y', z)) ((1 : ℝ →L[ℝ] ℝ).prod 0) y :=
    (hasFDerivAt_id y).prodMk (hasFDerivAt_const z y)
  have hc : HasDerivAt ((fun q : ℝ × ℝ ↦ fderiv ℝ ψ q (0, 1)) ∘ fun y' : ℝ ↦ (y', z))
      (fderiv ℝ (fderiv ℝ ψ) (y, z) (1, 0) (0, 1)) y := by
    simpa using (happ.comp y h1).hasDerivAt
  exact hc.deriv

private lemma partialZY_eq_sndFDeriv {ψ : ℝ × ℝ → ℝ} {y z : ℝ}
    (hψ : ContDiffAt ℝ 2 ψ (y, z)) :
    partialZY ψ y z = fderiv ℝ (fderiv ℝ ψ) (y, z) (0, 1) (1, 0) := by
  rw [partialZY_def]
  have hdiff_ev : ∀ᶠ q in 𝓝 (y, z), DifferentiableAt ℝ ψ q :=
    (hψ.eventually (by norm_num)).mono fun q hq ↦ hq.differentiableAt (by norm_num)
  have heq : (fun z' ↦ partialY ψ y z') =ᶠ[𝓝 z] fun z' ↦ fderiv ℝ ψ (y, z') (1, 0) :=
    ((continuous_const.prodMk continuous_id).continuousAt.eventually hdiff_ev).mono
      fun _ hz' ↦ partialY_eq_fderiv hz'
  rw [heq.deriv_eq]
  have hf' : DifferentiableAt ℝ (fderiv ℝ ψ) (y, z) :=
    (hψ.fderiv_right (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)).differentiableAt (by norm_num)
  have happ := hf'.hasFDerivAt.clm_apply (hasFDerivAt_const (1, 0) (y, z))
  have h1 : HasFDerivAt (fun z' : ℝ ↦ (y, z')) ((0 : ℝ →L[ℝ] ℝ).prod 1) z :=
    (hasFDerivAt_const y z).prodMk (hasFDerivAt_id z)
  have hc : HasDerivAt ((fun q : ℝ × ℝ ↦ fderiv ℝ ψ q (1, 0)) ∘ fun z' : ℝ ↦ (y, z'))
      (fderiv ℝ (fderiv ℝ ψ) (y, z) (0, 1) (1, 0)) z := by
    simpa using (happ.comp z h1).hasDerivAt
  exact hc.deriv

/-- Any `C²` stream function `ψ(y, z)` on `{y > 0}` defines a velocity field
`(v, w) = (∂ψ/∂z, -∂ψ/∂y)` satisfying the continuity equation `∂v/∂y + ∂w/∂z = 0` identically
(Section 2). -/
theorem stream_function_satisfies_continuity {ψ : ℝ × ℝ → ℝ}
    (hψ : ContDiffOn ℝ 2 ψ {p : ℝ × ℝ | 0 < p.1}) {y : ℝ} (hy : 0 < y) (z : ℝ) :
    partialY (fun p ↦ partialZ ψ p.1 p.2) y z +
      partialZ (fun p ↦ -partialY ψ p.1 p.2) y z = 0 := by
  have hψ_at : ContDiffAt ℝ 2 ψ (y, z) :=
    hψ.contDiffAt (isOpen_rightHalfPlane.mem_nhds hy)
  have hsymm : IsSymmSndFDerivAt ℝ ψ (y, z) :=
    hψ_at.isSymmSndFDerivAt (by simp)
  have h1 : partialY (fun p ↦ partialZ ψ p.1 p.2) y z = partialYZ ψ y z := by
    rw [partialY_def, partialYZ_def]
  have h2 : partialZ (fun p ↦ -partialY ψ p.1 p.2) y z = -partialZY ψ y z := by
    rw [partialZ_def, partialZY_def]
    exact deriv.neg
  rw [h1, h2, partialYZ_eq_sndFDeriv hψ_at, partialZY_eq_sndFDeriv hψ_at, hsymm.eq (1, 0) (0, 1)]
  ring

/-- Any `C³` solution `ψ` of the stream-function boundary-layer problem (Eq. (3)) yields a
solution `(v, w) = (∂ψ/∂z, -∂ψ/∂y)` of the boundary-layer PDE model (Eq. (1), Section 2). -/
theorem stream_function_to_pde {ν Vinf : ℝ} {ψ : ℝ × ℝ → ℝ}
    (hψ : IsStreamFunctionSolution ν Vinf ψ) :
    IsBoundaryLayerPDESolution ν Vinf
      (fun p ↦ partialZ ψ p.1 p.2) (fun p ↦ -partialY ψ p.1 p.2) := by
  rw [isStreamFunctionSolution_def] at hψ
  rw [isBoundaryLayerPDESolution_def]
  obtain ⟨hψ_c3, hψ_eq⟩ := hψ
  have hf'_c2 : ContDiffOn ℝ 2 (fderiv ℝ ψ) {p : ℝ × ℝ | 0 < p.1} :=
    hψ_c3.fderiv_of_isOpen isOpen_rightHalfPlane (by norm_num)
  have hv_c2 : ContDiffOn ℝ 2 (fun p ↦ partialZ ψ p.1 p.2) {p : ℝ × ℝ | 0 < p.1} := by
    have h0 : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ fderiv ℝ ψ p (0, 1)) {p : ℝ × ℝ | 0 < p.1} :=
      hf'_c2.clm_apply contDiffOn_const
    refine h0.congr fun p hp ↦ ?_
    exact partialZ_eq_fderiv
      ((hψ_c3.contDiffAt (isOpen_rightHalfPlane.mem_nhds hp)).differentiableAt (by norm_num))
  have hw_c1 : ContDiffOn ℝ 1 (fun p ↦ -partialY ψ p.1 p.2) {p : ℝ × ℝ | 0 < p.1} := by
    have h0 : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ fderiv ℝ ψ p (1, 0)) {p : ℝ × ℝ | 0 < p.1} :=
      hf'_c2.clm_apply contDiffOn_const
    have h1 : ContDiffOn ℝ 1 (fun p ↦ partialY ψ p.1 p.2) {p : ℝ × ℝ | 0 < p.1} := by
      refine (h0.of_le (by norm_num)).congr fun p hp ↦ ?_
      exact partialY_eq_fderiv
        ((hψ_c3.contDiffAt (isOpen_rightHalfPlane.mem_nhds hp)).differentiableAt (by norm_num))
    exact h1.neg
  refine ⟨hv_c2, hw_c1, fun y hy ↦ ?_⟩
  obtain ⟨hpde, hy0, hz0, htop⟩ := hψ_eq y hy
  refine ⟨?_, ?_, ?_, ?_, htop⟩
  · intro z _
    exact stream_function_satisfies_continuity (hψ_c3.of_le (by norm_num)) hy z
  · intro z hz
    have hslice : (fun z' ↦ partialZ ψ y z') = deriv (fun z' ↦ ψ (y, z')) :=
      funext fun z' ↦ partialZ_def ψ y z'
    have hvy : partialY (fun p ↦ partialZ ψ p.1 p.2) y z = partialYZ ψ y z := by
      rw [partialY_def, partialYZ_def]
    have hvz : partialZ (fun p ↦ partialZ ψ p.1 p.2) y z = partialZZ ψ y z := by
      rw [partialZ_def, partialZZ_def, iteratedDeriv_succ, iteratedDeriv_one, hslice]
    have hvzz : partialZZ (fun p ↦ partialZ ψ p.1 p.2) y z = partialZZZ ψ y z := by
      rw [partialZZ_def, partialZZZ_def, hslice, iteratedDeriv_succ, iteratedDeriv_succ,
        iteratedDeriv_zero, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    rw [hvy, hvz, hvzz]
    have hstep := hpde z hz
    linarith
  · simp [hz0]
  · simp [hy0]

/-- Non-negativity of the Blasius similarity variable `η = z (V∞ / (ν y))^{1/2}` on
`y > 0, z ≥ 0`. -/
theorem blasiusSimilarityEta_nonneg {ν Vinf y z : ℝ}
    (hν : 0 < ν) (hV : 0 < Vinf) (hy : 0 < y) (hz : 0 ≤ z) :
    0 ≤ blasiusSimilarityEta ν Vinf y z := by
  rw [blasiusSimilarityEta_def]
  exact mul_nonneg hz (Real.rpow_nonneg (div_nonneg hV.le (mul_pos hν hy).le) _)

/-- Vanishing of the Blasius stream function at the wall `z = 0` when `f(0) = 0`. -/
theorem blasiusStreamFromProfile_zero {ν Vinf y : ℝ} {f : ℝ → ℝ} (hf0 : f 0 = 0) :
    blasiusStreamFromProfile ν Vinf f (y, 0) = 0 := by
  rw [blasiusStreamFromProfile_def, blasiusSimilarityEta_def, zero_mul, hf0, mul_zero]

private lemma scaleMul_deriv (a b : ℝ) {g : ℝ → ℝ} {x : ℝ}
    (hg : DifferentiableAt ℝ g (b * x)) :
    deriv (fun t ↦ a * g (b * t)) x = a * b * deriv g (b * x) := by
  have hinner : HasDerivAt (fun t ↦ b * t) b x := by
    simpa using (hasDerivAt_id x).const_mul b
  have hd : HasDerivAt (fun t ↦ a * g (b * t)) (a * (deriv g (b * x) * b)) x :=
    (hg.hasDerivAt.comp x hinner).const_mul a
  rw [hd.deriv]
  ring

private lemma blasius_scale_prod {ν Vinf y : ℝ} (hν : 0 < ν) (hV : 0 < Vinf) (hy : 0 < y) :
    (ν * y * Vinf) ^ (1 / 2 : ℝ) * (Vinf / (ν * y)) ^ (1 / 2 : ℝ) = Vinf := by
  rw [← Real.mul_rpow (mul_pos (mul_pos hν hy) hV).le (div_pos hV (mul_pos hν hy)).le]
  have hne : ν * y ≠ 0 := (mul_pos hν hy).ne'
  have hprod : ν * y * Vinf * (Vinf / (ν * y)) = Vinf ^ (2 : ℝ) := by
    field_simp [hne]
    norm_num
  rw [hprod, ← Real.rpow_mul hV.le]
  norm_num

private lemma blasius_scale_sq {ν Vinf y : ℝ} (hν : 0 < ν) (hV : 0 < Vinf) (hy : 0 < y) :
    ((Vinf / (ν * y)) ^ (1 / 2 : ℝ)) ^ 2 = Vinf / (ν * y) := by
  rw [← Real.rpow_natCast ((Vinf / (ν * y)) ^ (1 / 2 : ℝ)) 2,
    ← Real.rpow_mul (div_pos hV (mul_pos hν hy)).le]
  norm_num

private lemma blasiusStreamFromProfile_partialZ {ν Vinf : ℝ} {f : ℝ → ℝ}
    (hν : 0 < ν) (hV : 0 < Vinf) (hf : ContDiff ℝ 3 f) {y : ℝ} (hy : 0 < y) (z : ℝ) :
    partialZ (blasiusStreamFromProfile ν Vinf f) y z =
      Vinf * deriv f (blasiusSimilarityEta ν Vinf y z) := by
  rw [partialZ_def]
  have hfun : (fun z' ↦ blasiusStreamFromProfile ν Vinf f (y, z')) =
      fun z' ↦ (ν * y * Vinf) ^ (1 / 2 : ℝ) *
        f ((Vinf / (ν * y)) ^ (1 / 2 : ℝ) * z') := by
    ext z'
    rw [blasiusStreamFromProfile_def, blasiusSimilarityEta_def, mul_comm z']
  have hf1 := (hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).differentiable (by norm_num)
  rw [hfun, scaleMul_deriv _ _ (hf1 _), blasius_scale_prod hν hV hy, blasiusSimilarityEta_def,
    mul_comm z]

private lemma blasiusStreamFromProfile_partialZZ {ν Vinf : ℝ} {f : ℝ → ℝ}
    (hν : 0 < ν) (hV : 0 < Vinf) (hf : ContDiff ℝ 3 f) {y : ℝ} (hy : 0 < y) (z : ℝ) :
    partialZZ (blasiusStreamFromProfile ν Vinf f) y z =
      Vinf * (Vinf / (ν * y)) ^ (1 / 2 : ℝ) *
        iteratedDeriv 2 f (blasiusSimilarityEta ν Vinf y z) := by
  rw [partialZZ_def, iteratedDeriv_succ, iteratedDeriv_one]
  have hfun : deriv (fun z' ↦ blasiusStreamFromProfile ν Vinf f (y, z')) =
      fun z' ↦ Vinf * deriv f ((Vinf / (ν * y)) ^ (1 / 2 : ℝ) * z') := by
    ext z'
    rw [← partialZ_def, blasiusStreamFromProfile_partialZ hν hV hf hy z',
      blasiusSimilarityEta_def, mul_comm z']
  have hf' : ContDiff ℝ 2 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  have hf'1 := (hf'.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable (by norm_num)
  have h2 : iteratedDeriv 2 f (blasiusSimilarityEta ν Vinf y z) =
      deriv (deriv f) (blasiusSimilarityEta ν Vinf y z) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [hfun, scaleMul_deriv _ _ (hf'1 _), h2, blasiusSimilarityEta_def, mul_comm z]

private lemma blasiusStreamFromProfile_partialZZZ {ν Vinf : ℝ} {f : ℝ → ℝ}
    (hν : 0 < ν) (hV : 0 < Vinf) (hf : ContDiff ℝ 3 f) {y : ℝ} (hy : 0 < y) (z : ℝ) :
    ν * partialZZZ (blasiusStreamFromProfile ν Vinf f) y z =
      (Vinf ^ 2 / y) * iteratedDeriv 3 f (blasiusSimilarityEta ν Vinf y z) := by
  rw [partialZZZ_def, iteratedDeriv_succ]
  have hfun : iteratedDeriv 2 (fun z' ↦ blasiusStreamFromProfile ν Vinf f (y, z')) =
      fun z' ↦ Vinf * (Vinf / (ν * y)) ^ (1 / 2 : ℝ) *
        iteratedDeriv 2 f ((Vinf / (ν * y)) ^ (1 / 2 : ℝ) * z') := by
    ext z'
    rw [← partialZZ_def, blasiusStreamFromProfile_partialZZ hν hV hf hy z',
      blasiusSimilarityEta_def, mul_comm z']
  have hf'' : ContDiff ℝ 1 (iteratedDeriv 2 f) := by
    have h1 : ContDiff ℝ 2 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
    have h2 : ContDiff ℝ 1 (deriv (deriv f)) := (contDiff_succ_iff_deriv.mp h1).2.2
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using h2
  have hf''1 := hf''.differentiable (by norm_num)
  rw [hfun, scaleMul_deriv _ _ (hf''1 _), ← iteratedDeriv_succ, blasiusSimilarityEta_def]
  set B := (Vinf / (ν * y)) ^ (1 / 2 : ℝ)
  rw [mul_comm z B]
  have hB2 : B ^ 2 = Vinf / (ν * y) := blasius_scale_sq hν hV hy
  have hνne : ν ≠ 0 := hν.ne'
  have hyne : y ≠ 0 := hy.ne'
  calc ν * (Vinf * B * B * iteratedDeriv (2 + 1) f (B * z))
      = ν * Vinf * B ^ 2 * iteratedDeriv 3 f (B * z) := by ring
    _ = ν * Vinf * (Vinf / (ν * y)) * iteratedDeriv 3 f (B * z) := by rw [hB2]
    _ = (Vinf ^ 2 / y) * iteratedDeriv 3 f (B * z) := by field_simp [hνne, hyne]

private lemma hasDerivAt_rpow_half {u : ℝ → ℝ} {u' y : ℝ}
    (hu : HasDerivAt u u' y) (hpos : 0 < u y) :
    HasDerivAt (fun t ↦ (u t) ^ (1 / 2 : ℝ)) (u' * (u y) ^ (1 / 2 : ℝ) / (2 * u y)) y := by
  convert hu.rpow_const (p := (1 / 2 : ℝ)) (Or.inl hpos.ne') using 1
  have hrpow : (u y) ^ (1 / 2 : ℝ) = (u y) ^ ((1 / 2 : ℝ) - 1) * u y := by
    rw [← Real.rpow_add_one hpos.ne']
    norm_num
  have hne : u y ≠ 0 := hpos.ne'
  rw [hrpow]
  field_simp [hne]

private lemma hasDerivAt_blasiusA {ν Vinf y : ℝ} (hν : 0 < ν) (hV : 0 < Vinf) (hy : 0 < y) :
    HasDerivAt (fun y' ↦ (ν * y' * Vinf) ^ (1 / 2 : ℝ))
      ((ν * y * Vinf) ^ (1 / 2 : ℝ) / (2 * y)) y := by
  have hpos : 0 < ν * y * Vinf := mul_pos (mul_pos hν hy) hV
  have hlin : HasDerivAt (fun y' ↦ ν * y' * Vinf) (ν * Vinf) y := by
    simpa using ((hasDerivAt_id y).const_mul ν).mul_const Vinf
  convert hasDerivAt_rpow_half hlin hpos using 1
  have hνne : ν ≠ 0 := hν.ne'
  have hVne : Vinf ≠ 0 := hV.ne'
  have hyne : y ≠ 0 := hy.ne'
  field_simp [hνne, hVne, hyne]

private lemma hasDerivAt_blasiusB {ν Vinf y : ℝ} (hν : 0 < ν) (hV : 0 < Vinf) (hy : 0 < y) :
    HasDerivAt (fun y' ↦ (Vinf / (ν * y')) ^ (1 / 2 : ℝ))
      (-(Vinf / (ν * y)) ^ (1 / 2 : ℝ) / (2 * y)) y := by
  have hpos : 0 < Vinf / (ν * y) := div_pos hV (mul_pos hν hy)
  have hden : HasDerivAt (fun y' ↦ ν * y') ν y := by
    simpa using (hasDerivAt_id y).const_mul ν
  have hinv : HasDerivAt (fun y' ↦ Vinf / (ν * y')) (Vinf * (-ν / (ν * y) ^ 2)) y :=
    (hden.inv (mul_pos hν hy).ne').const_mul Vinf
  convert hasDerivAt_rpow_half hinv hpos using 1
  have hνne : ν ≠ 0 := hν.ne'
  have hVne : Vinf ≠ 0 := hV.ne'
  have hyne : y ≠ 0 := hy.ne'
  field_simp [hνne, hVne, hyne]

private lemma blasiusStreamFromProfile_partialY {ν Vinf : ℝ} {f : ℝ → ℝ}
    (hν : 0 < ν) (hV : 0 < Vinf) (hf : ContDiff ℝ 3 f) {y : ℝ} (hy : 0 < y) (z : ℝ) :
    partialY (blasiusStreamFromProfile ν Vinf f) y z =
      ((ν * y * Vinf) ^ (1 / 2 : ℝ) / (2 * y)) *
        (f (blasiusSimilarityEta ν Vinf y z) -
          blasiusSimilarityEta ν Vinf y z * deriv f (blasiusSimilarityEta ν Vinf y z)) := by
  rw [partialY_def]
  have hη : HasDerivAt (fun y' ↦ blasiusSimilarityEta ν Vinf y' z)
      (z * (-(Vinf / (ν * y)) ^ (1 / 2 : ℝ) / (2 * y))) y := by
    simpa only [blasiusSimilarityEta_def] using (hasDerivAt_blasiusB hν hV hy).const_mul z
  have hf1 := (hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).differentiable (by norm_num)
  have hfcomp : HasDerivAt (fun y' ↦ f (blasiusSimilarityEta ν Vinf y' z)) _ y :=
    (hf1 _).hasDerivAt.comp y hη
  have hfun : (fun y' ↦ blasiusStreamFromProfile ν Vinf f (y', z)) =
      fun y' ↦ (ν * y' * Vinf) ^ (1 / 2 : ℝ) * f (blasiusSimilarityEta ν Vinf y' z) :=
    funext fun y' ↦ blasiusStreamFromProfile_def ν Vinf f (y', z)
  have hprod : HasDerivAt
      (fun y' ↦ (ν * y' * Vinf) ^ (1 / 2 : ℝ) * f (blasiusSimilarityEta ν Vinf y' z)) _ y :=
    (hasDerivAt_blasiusA hν hV hy).mul hfcomp
  rw [hfun, hprod.deriv, blasiusSimilarityEta_def]
  ring

private lemma blasiusStreamFromProfile_partialYZ {ν Vinf : ℝ} {f : ℝ → ℝ}
    (hν : 0 < ν) (hV : 0 < Vinf) (hf : ContDiff ℝ 3 f) {y : ℝ} (hy : 0 < y) (z : ℝ) :
    partialYZ (blasiusStreamFromProfile ν Vinf f) y z =
      -(Vinf / (2 * y)) * blasiusSimilarityEta ν Vinf y z *
        iteratedDeriv 2 f (blasiusSimilarityEta ν Vinf y z) := by
  rw [partialYZ_def]
  have heq : (fun y' ↦ partialZ (blasiusStreamFromProfile ν Vinf f) y' z) =ᶠ[𝓝 y]
      fun y' ↦ Vinf * deriv f (blasiusSimilarityEta ν Vinf y' z) :=
    Filter.Eventually.mono (Ioi_mem_nhds hy) fun y' hy' ↦
      blasiusStreamFromProfile_partialZ hν hV hf hy' z
  rw [heq.deriv_eq]
  have hη : HasDerivAt (fun y' ↦ blasiusSimilarityEta ν Vinf y' z)
      (z * (-(Vinf / (ν * y)) ^ (1 / 2 : ℝ) / (2 * y))) y := by
    simpa only [blasiusSimilarityEta_def] using (hasDerivAt_blasiusB hν hV hy).const_mul z
  have hf' : ContDiff ℝ 2 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  have hf'1 := (hf'.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable (by norm_num)
  have hd : HasDerivAt (fun y' ↦ Vinf * deriv f (blasiusSimilarityEta ν Vinf y' z)) _ y :=
    ((hf'1 _).hasDerivAt.comp y hη).const_mul Vinf
  have h2 : iteratedDeriv 2 f (blasiusSimilarityEta ν Vinf y z) =
      deriv (deriv f) (blasiusSimilarityEta ν Vinf y z) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [hd.deriv, h2, blasiusSimilarityEta_def]
  ring

/-- Blasius similarity reduction (Section 2.1): if `0 < ν`, `0 < Vinf`, and `f` solves the Blasius
BVP (Eq. (5)), then `ψ(y, z) = (ν y V∞)^{1/2} f(z (V∞ / (ν y))^{1/2})` solves the
stream-function boundary-layer problem (Eq. (3)). -/
theorem blasius_similarity_reduction {ν Vinf : ℝ} {f : ℝ → ℝ}
    (hν : 0 < ν) (hV : 0 < Vinf) (hf : IsBlasiusBVPSolution f) :
    IsStreamFunctionSolution ν Vinf (blasiusStreamFromProfile ν Vinf f) := by
  rw [isBlasiusBVPSolution_def, isBlasiusODE_def] at hf
  rw [isStreamFunctionSolution_def]
  obtain ⟨hf_c3, hf_ode, hf0, hdf0, hdftop⟩ := hf
  have hU_c3 : ContDiffOn ℝ 3 (blasiusStreamFromProfile ν Vinf f) {p : ℝ × ℝ | 0 < p.1} := by
    have hA_c3 : ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ (ν * p.1 * Vinf) ^ (1 / 2 : ℝ))
        {p : ℝ × ℝ | 0 < p.1} :=
      ((contDiff_const.mul contDiff_fst).mul contDiff_const).contDiffOn.rpow_const_of_ne
        fun _ hp ↦ (mul_pos (mul_pos hν hp) hV).ne'
    have hB_c3 : ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ (Vinf / (ν * p.1)) ^ (1 / 2 : ℝ))
        {p : ℝ × ℝ | 0 < p.1} := by
      have hden : ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ ν * p.1) {p : ℝ × ℝ | 0 < p.1} :=
        (contDiff_const.mul contDiff_fst).contDiffOn
      exact (contDiff_const.contDiffOn.mul
        (hden.inv fun _ hp ↦ (mul_pos hν hp).ne')).rpow_const_of_ne
          fun _ hp ↦ (div_pos hV (mul_pos hν hp)).ne'
    have hη_c3 : ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ blasiusSimilarityEta ν Vinf p.1 p.2)
        {p : ℝ × ℝ | 0 < p.1} := by
      simpa only [blasiusSimilarityEta_def] using contDiff_snd.contDiffOn.mul hB_c3
    have hfun : blasiusStreamFromProfile ν Vinf f =
        fun p : ℝ × ℝ ↦ (ν * p.1 * Vinf) ^ (1 / 2 : ℝ) * f (blasiusSimilarityEta ν Vinf p.1 p.2) :=
      funext fun p ↦ blasiusStreamFromProfile_def ν Vinf f p
    rw [hfun]
    exact hA_c3.mul (hf_c3.comp_contDiffOn hη_c3)
  refine ⟨hU_c3, fun y hy ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · intro z hz
    have hη_nonneg : 0 ≤ blasiusSimilarityEta ν Vinf y z :=
      blasiusSimilarityEta_nonneg hν hV hy hz.le
    rw [blasiusStreamFromProfile_partialZZZ hν hV hf_c3 hy z,
      blasiusStreamFromProfile_partialY hν hV hf_c3 hy z,
      blasiusStreamFromProfile_partialZZ hν hV hf_c3 hy z,
      blasiusStreamFromProfile_partialZ hν hV hf_c3 hy z,
      blasiusStreamFromProfile_partialYZ hν hV hf_c3 hy z]
    set η := blasiusSimilarityEta ν Vinf y z
    have hAB : (ν * y * Vinf) ^ (1 / 2 : ℝ) * (Vinf / (ν * y)) ^ (1 / 2 : ℝ) = Vinf :=
      blasius_scale_prod hν hV hy
    calc (Vinf ^ 2 / y) * iteratedDeriv 3 f η +
          ((ν * y * Vinf) ^ (1 / 2 : ℝ) / (2 * y)) * (f η - η * deriv f η) *
            (Vinf * (Vinf / (ν * y)) ^ (1 / 2 : ℝ) * iteratedDeriv 2 f η) -
          Vinf * deriv f η * (-(Vinf / (2 * y)) * η * iteratedDeriv 2 f η)
        = (Vinf ^ 2 / y) * iteratedDeriv 3 f η +
            (((ν * y * Vinf) ^ (1 / 2 : ℝ) * (Vinf / (ν * y)) ^ (1 / 2 : ℝ)) * Vinf / (2 * y)) *
              (f η - η * deriv f η) * iteratedDeriv 2 f η +
            (Vinf ^ 2 / (2 * y)) * η * deriv f η * iteratedDeriv 2 f η := by ring
      _ = (Vinf ^ 2 / y) * (iteratedDeriv 3 f η + (1 / 2) * f η * iteratedDeriv 2 f η) := by
          rw [hAB]; ring
      _ = 0 := by rw [hf_ode η hη_nonneg, mul_zero]
  · rw [blasiusStreamFromProfile_partialY hν hV hf_c3 hy 0, blasiusSimilarityEta_def, zero_mul,
      hf0, hdf0]
    ring
  · rw [blasiusStreamFromProfile_partialZ hν hV hf_c3 hy 0, blasiusSimilarityEta_def, zero_mul,
      hdf0, mul_zero]
  · have hBpos : 0 < (Vinf / (ν * y)) ^ (1 / 2 : ℝ) :=
      Real.rpow_pos_of_pos (div_pos hV (mul_pos hν hy)) _
    have hη_fun : (fun z ↦ blasiusSimilarityEta ν Vinf y z) =
        fun z ↦ z * (Vinf / (ν * y)) ^ (1 / 2 : ℝ) :=
      funext fun z ↦ blasiusSimilarityEta_def ν Vinf y z
    have hlim_df : Tendsto (fun z ↦ deriv f (blasiusSimilarityEta ν Vinf y z)) atTop (nhds 1) := by
      change Tendsto (deriv f ∘ fun z ↦ blasiusSimilarityEta ν Vinf y z) atTop (nhds 1)
      rw [hη_fun]
      exact hdftop.comp (tendsto_id.atTop_mul_const hBpos)
    have heq : (fun z ↦ partialZ (blasiusStreamFromProfile ν Vinf f) y z) =
        fun z ↦ Vinf * deriv f (blasiusSimilarityEta ν Vinf y z) :=
      funext fun z ↦ blasiusStreamFromProfile_partialZ hν hV hf_c3 hy z
    rw [heq]
    simpa using hlim_df.const_mul Vinf

end FluidFlowAndBlasius

section ToepferSeriesAndScaling

/-- `C₃ = 0` in the Blasius power series (Section 3). -/
@[simp]
theorem blasiusSeriesCoeff_three (lam : ℝ) : blasiusSeriesCoeff lam 3 = 0 := by
  rw [blasiusSeriesCoeff_succ_succ_succ lam 0]; simp

/-- `C₄ = 0` in the Blasius power series (Section 3). -/
@[simp]
theorem blasiusSeriesCoeff_four (lam : ℝ) : blasiusSeriesCoeff lam 4 = 0 := by
  rw [blasiusSeriesCoeff_succ_succ_succ lam 1]; simp [Fin.sum_univ_two]

/-- `C₅ = -λ² / (2 · 5!)` in the Blasius power series (Section 3). -/
theorem blasiusSeriesCoeff_five (lam : ℝ) :
    blasiusSeriesCoeff lam 5 = -lam ^ 2 / (2 * (Nat.factorial 5 : ℝ)) := by
  rw [blasiusSeriesCoeff_succ_succ_succ lam 2]; simp [Fin.sum_univ_three, Nat.factorial]; ring

/-- `C₆ = 0` in the Blasius power series (Section 3). -/
@[simp]
theorem blasiusSeriesCoeff_six (lam : ℝ) : blasiusSeriesCoeff lam 6 = 0 := by
  rw [blasiusSeriesCoeff_succ_succ_succ lam 3]; simp [Fin.sum_univ_four, blasiusSeriesCoeff_five]

/-- `C₇ = 0` in the Blasius power series (Section 3). -/
@[simp]
theorem blasiusSeriesCoeff_seven (lam : ℝ) : blasiusSeriesCoeff lam 7 = 0 := by
  rw [blasiusSeriesCoeff_succ_succ_succ lam 4]; simp [Fin.sum_univ_five, blasiusSeriesCoeff_five]

/-- `C₈ = 11 λ³ / (2² · 8!)` in the Blasius power series (Section 3). -/
theorem blasiusSeriesCoeff_eight (lam : ℝ) :
    blasiusSeriesCoeff lam 8 = 11 * lam ^ 3 / (2 ^ 2 * (Nat.factorial 8 : ℝ)) := by
  rw [blasiusSeriesCoeff_succ_succ_succ lam 5]
  simp [Fin.sum_univ_six, blasiusSeriesCoeff_five, Nat.factorial]; ring

/-- `C₉ = 0` in the Blasius power series (Section 3). -/
@[simp]
theorem blasiusSeriesCoeff_nine (lam : ℝ) : blasiusSeriesCoeff lam 9 = 0 := by
  rw [blasiusSeriesCoeff_succ_succ_succ lam 6]
  simp [Fin.sum_univ_seven, blasiusSeriesCoeff_five, blasiusSeriesCoeff_eight]

/-- `C₁₀ = 0` in the Blasius power series (Section 3). -/
@[simp]
theorem blasiusSeriesCoeff_ten (lam : ℝ) : blasiusSeriesCoeff lam 10 = 0 := by
  rw [blasiusSeriesCoeff_succ_succ_succ lam 7]
  simp [Fin.sum_univ_eight, blasiusSeriesCoeff_five, blasiusSeriesCoeff_eight]

/-- `C₁₁ = -375 λ⁴ / (2³ · 11!)` in the Blasius power series (Section 3). -/
theorem blasiusSeriesCoeff_eleven (lam : ℝ) :
    blasiusSeriesCoeff lam 11 = -375 * lam ^ 4 / (2 ^ 3 * (Nat.factorial 11 : ℝ)) := by
  rw [blasiusSeriesCoeff_succ_succ_succ lam 8]
  simp [Fin.sum_univ_succ, blasiusSeriesCoeff_five, blasiusSeriesCoeff_eight, Nat.factorial]; ring

/-- All Blasius power-series coefficients `C_n` with `n ≢ 2 (mod 3)` vanish identically
(Section 3). -/
theorem blasiusSeriesCoeff_eq_zero_of_mod_three_ne_two (lam : ℝ) {n : ℕ} (hn : n % 3 ≠ 2) :
    blasiusSeriesCoeff lam n = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => exact blasiusSeriesCoeff_zero lam
    | 1 => exact blasiusSeriesCoeff_one lam
    | 2 => exact absurd rfl hn
    | m + 3 =>
      rw [blasiusSeriesCoeff_succ_succ_succ]
      suffices hsum : ∑ j : Fin (m + 1),
          (((j.1 + 2 : ℕ) : ℝ) * ((j.1 + 1 : ℕ) : ℝ) * blasiusSeriesCoeff lam (j.1 + 2) *
            blasiusSeriesCoeff lam (m - j.1)) = 0 by
        rw [hsum, mul_zero]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : (j.1 + 2) % 3 = 2
      · rw [ih (m - j.1) (by omega) (by omega), mul_zero]
      · rw [ih (j.1 + 2) (by omega) hj, mul_zero, zero_mul]

/-- Homogeneous scaling law `C_{3k+2}(λ) = λ^{k+1} C_{3k+2}(1)` justifying the Töpfer
transformation `f*(η*) = λ^{-1/3} f(λ^{-1/3} η*)` (Section 3). -/
theorem blasiusSeriesCoeff_scaling (lam : ℝ) (k : ℕ) :
    blasiusSeriesCoeff lam (3 * k + 2) = lam ^ (k + 1) * blasiusSeriesCoeff 1 (3 * k + 2) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      simp only [mul_zero, zero_add, blasiusSeriesCoeff_two, pow_one]; ring
    | succ k' =>
      have hidx : 3 * (k' + 1) + 2 = (3 * k' + 2) + 3 := by omega
      rw [hidx, blasiusSeriesCoeff_succ_succ_succ lam (3 * k' + 2),
        blasiusSeriesCoeff_succ_succ_succ 1 (3 * k' + 2)]
      set m := 3 * k' + 2
      have hsum : ∑ j : Fin (m + 1),
          (((j.1 + 2 : ℕ) : ℝ) * ((j.1 + 1 : ℕ) : ℝ) * blasiusSeriesCoeff lam (j.1 + 2) *
            blasiusSeriesCoeff lam (m - j.1)) =
          lam ^ (k' + 1 + 1) * ∑ j : Fin (m + 1),
            (((j.1 + 2 : ℕ) : ℝ) * ((j.1 + 1 : ℕ) : ℝ) * blasiusSeriesCoeff 1 (j.1 + 2) *
              blasiusSeriesCoeff 1 (m - j.1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : (j.1 + 2) % 3 = 2
        · obtain ⟨a, hak, hja⟩ : ∃ a ≤ k', j.1 + 2 = 3 * a + 2 :=
            ⟨(j.1 + 2) / 3, by omega, by omega⟩
          have hja1 : j.1 + 1 = 3 * a + 1 := by omega
          have hmj : m - j.1 = 3 * (k' - a) + 2 := by omega
          rw [hja, hja1, hmj, ih a (by omega), ih (k' - a) (by omega)]
          have hpow : lam ^ (a + 1) * lam ^ (k' - a + 1) = lam ^ (k' + 1 + 1) := by
            rw [← pow_add]; congr 1; omega
          calc (((3 * a + 2 : ℕ) : ℝ) * ((3 * a + 1 : ℕ) : ℝ) *
                (lam ^ (a + 1) * blasiusSeriesCoeff 1 (3 * a + 2)) *
                (lam ^ (k' - a + 1) * blasiusSeriesCoeff 1 (3 * (k' - a) + 2)))
              = (lam ^ (a + 1) * lam ^ (k' - a + 1)) *
                  (((3 * a + 2 : ℕ) : ℝ) * ((3 * a + 1 : ℕ) : ℝ) *
                    blasiusSeriesCoeff 1 (3 * a + 2) *
                    blasiusSeriesCoeff 1 (3 * (k' - a) + 2)) := by ring
            _ = lam ^ (k' + 1 + 1) *
                  (((3 * a + 2 : ℕ) : ℝ) * ((3 * a + 1 : ℕ) : ℝ) *
                    blasiusSeriesCoeff 1 (3 * a + 2) *
                    blasiusSeriesCoeff 1 (3 * (k' - a) + 2)) := by rw [hpow]
        · rw [blasiusSeriesCoeff_eq_zero_of_mod_three_ne_two lam hj,
            blasiusSeriesCoeff_eq_zero_of_mod_three_ne_two 1 hj]
          ring
      rw [hsum]; ring

/-- Left inverse property `toepferInverseScale lam (toepferForwardScale lam f) η = f η` for
`0 < lam` (Eq. (12)). -/
theorem toepferInverseScale_toepferForwardScale {lam : ℝ} (hlam : 0 < lam)
    (f : ℝ → ℝ) (η : ℝ) :
    toepferInverseScale lam (toepferForwardScale lam f) η = f η := by
  rw [toepferInverseScale_def, toepferForwardScale_def]
  have h1 : lam ^ (-(1 / 3 : ℝ)) * (lam ^ (1 / 3 : ℝ) * η) = η := by
    rw [← mul_assoc, ← Real.rpow_add hlam]; norm_num
  have h2 : lam ^ (1 / 3 : ℝ) * lam ^ (-(1 / 3 : ℝ)) = 1 := by
    rw [← Real.rpow_add hlam]; norm_num
  rw [h1, ← mul_assoc, h2, one_mul]

/-- Right inverse property `toepferForwardScale lam (toepferInverseScale lam fStar) ηStar =
fStar ηStar` for `0 < lam` (Eq. (12)). -/
theorem toepferForwardScale_toepferInverseScale {lam : ℝ} (hlam : 0 < lam)
    (fStar : ℝ → ℝ) (ηStar : ℝ) :
    toepferForwardScale lam (toepferInverseScale lam fStar) ηStar = fStar ηStar := by
  rw [toepferForwardScale_def, toepferInverseScale_def]
  have h1 : lam ^ (1 / 3 : ℝ) * (lam ^ (-(1 / 3 : ℝ)) * ηStar) = ηStar := by
    rw [← mul_assoc, ← Real.rpow_add hlam]; norm_num
  have h2 : lam ^ (-(1 / 3 : ℝ)) * lam ^ (1 / 3 : ℝ) = 1 := by
    rw [← Real.rpow_add hlam]; norm_num
  rw [h1, ← mul_assoc, h2, one_mul]

private lemma linearRescale_deriv (c : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (x : ℝ) :
    deriv (fun t ↦ c * g (c * t)) x = c ^ 2 * deriv g (c * x) := by
  rw [scaleMul_deriv c c (hg.differentiable (by norm_num) _)]; ring

private lemma linearRescale_iteratedDeriv_two (c : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (x : ℝ) :
    iteratedDeriv 2 (fun t ↦ c * g (c * t)) x = c ^ 3 * iteratedDeriv 2 g (c * x) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hfun : deriv (fun t ↦ c * g (c * t)) = fun t ↦ c ^ 2 * deriv g (c * t) :=
    funext fun t ↦ linearRescale_deriv c (hg.of_le (by norm_num)) t
  have hg' : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv.mp hg).2.2
  rw [hfun, scaleMul_deriv _ _ (hg'.differentiable (by norm_num) _), ← iteratedDeriv_one,
    ← iteratedDeriv_succ']
  ring

private lemma linearRescale_iteratedDeriv_three (c : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ 3 g) (x : ℝ) :
    iteratedDeriv 3 (fun t ↦ c * g (c * t)) x = c ^ 4 * iteratedDeriv 3 g (c * x) := by
  rw [iteratedDeriv_succ]
  have hfun : iteratedDeriv 2 (fun t ↦ c * g (c * t)) =
      fun t ↦ c ^ 3 * iteratedDeriv 2 g (c * t) :=
    funext fun t ↦ linearRescale_iteratedDeriv_two c (hg.of_le (by norm_num)) t
  have hg'' : ContDiff ℝ 1 (iteratedDeriv 2 g) := by
    have h1 : ContDiff ℝ 2 (deriv g) := (contDiff_succ_iff_deriv.mp hg).2.2
    have h2 : ContDiff ℝ 1 (deriv (deriv g)) := (contDiff_succ_iff_deriv.mp h1).2.2
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using h2
  rw [hfun, scaleMul_deriv _ _ (hg''.differentiable (by norm_num) _), ← iteratedDeriv_succ]
  ring

private lemma rpow_natCast_mul {x a : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (x ^ a) ^ n = x ^ (a * (n : ℝ)) := by
  rw [← Real.rpow_natCast (x ^ a) n, ← Real.rpow_mul hx]

/-- First-derivative scaling law `(f*)'(η*) = λ^{-2/3} f'(λ^{-1/3} η*)` (Section 3). -/
theorem toepferForwardScale_deriv {lam : ℝ} (hlam : 0 < lam) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 3 f) (ηStar : ℝ) :
    deriv (toepferForwardScale lam f) ηStar =
      lam ^ (-(2 / 3 : ℝ)) * deriv f (lam ^ (-(1 / 3 : ℝ)) * ηStar) := by
  have hfun : toepferForwardScale lam f =
      fun t ↦ lam ^ (-(1 / 3 : ℝ)) * f (lam ^ (-(1 / 3 : ℝ)) * t) :=
    funext fun t ↦ toepferForwardScale_def lam f t
  rw [hfun, linearRescale_deriv _ (hf.of_le (by norm_num)) ηStar, rpow_natCast_mul hlam.le]
  norm_num

/-- Second-derivative scaling law `(f*)''(η*) = λ^{-1} f''(λ^{-1/3} η*)` (Section 3). -/
theorem toepferForwardScale_iteratedDeriv_two {lam : ℝ} (hlam : 0 < lam) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 3 f) (ηStar : ℝ) :
    iteratedDeriv 2 (toepferForwardScale lam f) ηStar =
      lam⁻¹ * iteratedDeriv 2 f (lam ^ (-(1 / 3 : ℝ)) * ηStar) := by
  have hfun : toepferForwardScale lam f =
      fun t ↦ lam ^ (-(1 / 3 : ℝ)) * f (lam ^ (-(1 / 3 : ℝ)) * t) :=
    funext fun t ↦ toepferForwardScale_def lam f t
  rw [hfun, linearRescale_iteratedDeriv_two _ (hf.of_le (by norm_num)) ηStar]
  congr 1
  rw [rpow_natCast_mul hlam.le]
  norm_num
  exact Real.rpow_neg_one lam

/-- Third-derivative scaling law `(f*)'''(η*) = λ^{-4/3} f'''(λ^{-1/3} η*)` (Section 3). -/
theorem toepferForwardScale_iteratedDeriv_three {lam : ℝ} (hlam : 0 < lam) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 3 f) (ηStar : ℝ) :
    iteratedDeriv 3 (toepferForwardScale lam f) ηStar =
      lam ^ (-(4 / 3 : ℝ)) * iteratedDeriv 3 f (lam ^ (-(1 / 3 : ℝ)) * ηStar) := by
  have hfun : toepferForwardScale lam f =
      fun t ↦ lam ^ (-(1 / 3 : ℝ)) * f (lam ^ (-(1 / 3 : ℝ)) * t) :=
    funext fun t ↦ toepferForwardScale_def lam f t
  rw [hfun, linearRescale_iteratedDeriv_three _ hf ηStar, rpow_natCast_mul hlam.le]
  norm_num

/-- Inverse first-derivative scaling law `f'(η) = λ^{2/3} (f*)'(λ^{1/3} η)` (Section 3.1). -/
theorem toepferInverseScale_deriv {lam : ℝ} (hlam : 0 < lam) {fStar : ℝ → ℝ}
    (hfStar : ContDiff ℝ 3 fStar) (η : ℝ) :
    deriv (toepferInverseScale lam fStar) η =
      lam ^ (2 / 3 : ℝ) * deriv fStar (lam ^ (1 / 3 : ℝ) * η) := by
  have hfun : toepferInverseScale lam fStar =
      fun t ↦ lam ^ (1 / 3 : ℝ) * fStar (lam ^ (1 / 3 : ℝ) * t) :=
    funext fun t ↦ toepferInverseScale_def lam fStar t
  rw [hfun, linearRescale_deriv _ (hfStar.of_le (by norm_num)) η, rpow_natCast_mul hlam.le]
  norm_num

/-- Inverse second-derivative scaling law `f''(η) = λ (f*)''(λ^{1/3} η)` (Section 3.1). -/
theorem toepferInverseScale_iteratedDeriv_two {lam : ℝ} (hlam : 0 < lam) {fStar : ℝ → ℝ}
    (hfStar : ContDiff ℝ 3 fStar) (η : ℝ) :
    iteratedDeriv 2 (toepferInverseScale lam fStar) η =
      lam * iteratedDeriv 2 fStar (lam ^ (1 / 3 : ℝ) * η) := by
  have hfun : toepferInverseScale lam fStar =
      fun t ↦ lam ^ (1 / 3 : ℝ) * fStar (lam ^ (1 / 3 : ℝ) * t) :=
    funext fun t ↦ toepferInverseScale_def lam fStar t
  rw [hfun, linearRescale_iteratedDeriv_two _ (hfStar.of_le (by norm_num)) η,
    rpow_natCast_mul hlam.le]
  norm_num

/-- Inverse third-derivative scaling law `f'''(η) = λ^{4/3} (f*)'''(λ^{1/3} η)` (Section 3.1). -/
theorem toepferInverseScale_iteratedDeriv_three {lam : ℝ} (hlam : 0 < lam) {fStar : ℝ → ℝ}
    (hfStar : ContDiff ℝ 3 fStar) (η : ℝ) :
    iteratedDeriv 3 (toepferInverseScale lam fStar) η =
      lam ^ (4 / 3 : ℝ) * iteratedDeriv 3 fStar (lam ^ (1 / 3 : ℝ) * η) := by
  have hfun : toepferInverseScale lam fStar =
      fun t ↦ lam ^ (1 / 3 : ℝ) * fStar (lam ^ (1 / 3 : ℝ) * t) :=
    funext fun t ↦ toepferInverseScale_def lam fStar t
  rw [hfun, linearRescale_iteratedDeriv_three _ hfStar η, rpow_natCast_mul hlam.le]
  norm_num

/-- Forward Töpfer reduction (Section 3): if `f` solves the Blasius BVP (Eq. (5)) with
`f''(0) = λ > 0`, then `f*(η*) = λ^{-1/3} f(λ^{-1/3} η*)` solves the auxiliary IVP
(Eq. (17)) with `(f*)''(0) = 1`, `(f*)'(η*) → λ^{-2/3}` as `η* → ∞`, and
`λ = [(f*)'(∞)]^{-3/2}` (Eq. (16)). -/
theorem toepfer_forward_ivp_of_bvp {f : ℝ → ℝ} {lam : ℝ}
    (hf : IsBlasiusBVPSolution f) (hlam : 0 < lam) (hlam_eq : iteratedDeriv 2 f 0 = lam) :
    IsBlasiusAuxiliaryIVPSolution 1 (toepferForwardScale lam f) ∧
      Tendsto (deriv (toepferForwardScale lam f)) atTop
        (nhds (lam ^ (-(2 / 3 : ℝ)))) ∧
      toepferLambdaFromSlope (lam ^ (-(2 / 3 : ℝ))) = lam := by
  rw [isBlasiusBVPSolution_def, isBlasiusODE_def] at hf
  rw [isBlasiusAuxiliaryIVPSolution_def, isBlasiusODE_def]
  obtain ⟨hf_c3, hf_ode, hf0, hdf0, hdftop⟩ := hf
  have hc_pos : 0 < lam ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hlam _
  have hfStar_c3 : ContDiff ℝ 3 (toepferForwardScale lam f) := by
    have hfun : toepferForwardScale lam f =
        fun t ↦ lam ^ (-(1 / 3 : ℝ)) * f (lam ^ (-(1 / 3 : ℝ)) * t) :=
      funext fun t ↦ toepferForwardScale_def lam f t
    rw [hfun]
    exact contDiff_const.mul (hf_c3.comp (contDiff_const.mul contDiff_id))
  refine ⟨⟨hfStar_c3, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro ηStar hηStar
    rw [toepferForwardScale_iteratedDeriv_three hlam hf_c3 ηStar,
      toepferForwardScale_def,
      toepferForwardScale_iteratedDeriv_two hlam hf_c3 ηStar]
    set η := lam ^ (-(1 / 3 : ℝ)) * ηStar
    have hcoeff : lam ^ (-(1 / 3 : ℝ)) * lam⁻¹ = lam ^ (-(4 / 3 : ℝ)) := by
      rw [← Real.rpow_neg_one lam, ← Real.rpow_add hlam]; norm_num
    calc lam ^ (-(4 / 3 : ℝ)) * iteratedDeriv 3 f η +
          (1 / 2) * (lam ^ (-(1 / 3 : ℝ)) * f η) * (lam⁻¹ * iteratedDeriv 2 f η)
        = lam ^ (-(4 / 3 : ℝ)) *
            (iteratedDeriv 3 f η + (1 / 2) * f η * iteratedDeriv 2 f η) := by
          rw [← hcoeff]; ring
      _ = 0 := by rw [hf_ode η (mul_nonneg hc_pos.le hηStar), mul_zero]
  · rw [toepferForwardScale_def, mul_zero, hf0, mul_zero]
  · rw [toepferForwardScale_deriv hlam hf_c3 0, mul_zero, hdf0, mul_zero]
  · rw [toepferForwardScale_iteratedDeriv_two hlam hf_c3 0, mul_zero, hlam_eq,
      inv_mul_cancel₀ hlam.ne']
  · have heq : deriv (toepferForwardScale lam f) =
        fun ηStar ↦ lam ^ (-(2 / 3 : ℝ)) * deriv f (lam ^ (-(1 / 3 : ℝ)) * ηStar) :=
      funext fun ηStar ↦ toepferForwardScale_deriv hlam hf_c3 ηStar
    rw [heq]
    simpa using (hdftop.comp (tendsto_id.const_mul_atTop hc_pos)).const_mul (lam ^ (-(2 / 3 : ℝ)))
  · rw [toepferLambdaFromSlope_def, ← Real.rpow_mul hlam.le]; norm_num

/-- Inverse Töpfer reconstruction (Section 3.1): if `f*` solves the auxiliary IVP
(Eq. (17)) with `(f*)'(η*) → L > 0` as `η* → ∞`, then for `λ = L^{-3/2}` (Eq. (16)),
`f(η) = λ^{1/3} f*(λ^{1/3} η)` solves the Blasius BVP (Eq. (5)) with `f''(0) = λ`. -/
theorem toepfer_bvp_of_auxiliary_ivp {fStar : ℝ → ℝ} {L : ℝ}
    (hfStar : IsBlasiusAuxiliaryIVPSolution 1 fStar) (hL : 0 < L)
    (hL_tendsto : Tendsto (deriv fStar) atTop (nhds L)) :
    let lam := toepferLambdaFromSlope L
    IsBlasiusBVPSolution (toepferInverseScale lam fStar) ∧
      iteratedDeriv 2 (toepferInverseScale lam fStar) 0 = lam := by
  dsimp only
  set lam := toepferLambdaFromSlope L
  have hlam : 0 < lam := by
    dsimp only [lam]; rw [toepferLambdaFromSlope_def]; exact Real.rpow_pos_of_pos hL _
  rw [isBlasiusAuxiliaryIVPSolution_def, isBlasiusODE_def] at hfStar
  rw [isBlasiusBVPSolution_def, isBlasiusODE_def]
  obtain ⟨hfStar_c3, hfStar_ode, hfStar0, hdfStar0, hddfStar0⟩ := hfStar
  have hc_pos : 0 < lam ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hlam _
  have hf_c3 : ContDiff ℝ 3 (toepferInverseScale lam fStar) := by
    have hfun : toepferInverseScale lam fStar =
        fun t ↦ lam ^ (1 / 3 : ℝ) * fStar (lam ^ (1 / 3 : ℝ) * t) :=
      funext fun t ↦ toepferInverseScale_def lam fStar t
    rw [hfun]
    exact contDiff_const.mul (hfStar_c3.comp (contDiff_const.mul contDiff_id))
  refine ⟨⟨hf_c3, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro η hη
    rw [toepferInverseScale_iteratedDeriv_three hlam hfStar_c3 η,
      toepferInverseScale_def,
      toepferInverseScale_iteratedDeriv_two hlam hfStar_c3 η]
    set ηStar := lam ^ (1 / 3 : ℝ) * η
    have hcoeff : lam ^ (1 / 3 : ℝ) * lam = lam ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_add_one hlam.ne']; norm_num
    calc lam ^ (4 / 3 : ℝ) * iteratedDeriv 3 fStar ηStar +
          (1 / 2) * (lam ^ (1 / 3 : ℝ) * fStar ηStar) * (lam * iteratedDeriv 2 fStar ηStar)
        = lam ^ (4 / 3 : ℝ) *
            (iteratedDeriv 3 fStar ηStar +
              (1 / 2) * fStar ηStar * iteratedDeriv 2 fStar ηStar) := by
          rw [← hcoeff]; ring
      _ = 0 := by rw [hfStar_ode ηStar (mul_nonneg hc_pos.le hη), mul_zero]
  · rw [toepferInverseScale_def, mul_zero, hfStar0, mul_zero]
  · rw [toepferInverseScale_deriv hlam hfStar_c3 0, mul_zero, hdfStar0, mul_zero]
  · have heq : deriv (toepferInverseScale lam fStar) =
        fun η ↦ lam ^ (2 / 3 : ℝ) * deriv fStar (lam ^ (1 / 3 : ℝ) * η) :=
      funext fun η ↦ toepferInverseScale_deriv hlam hfStar_c3 η
    rw [heq]
    have hlim_prod : Tendsto (fun η ↦ lam ^ (2 / 3 : ℝ) * deriv fStar (lam ^ (1 / 3 : ℝ) * η))
        atTop (nhds (lam ^ (2 / 3 : ℝ) * L)) :=
      (hL_tendsto.comp (tendsto_id.const_mul_atTop hc_pos)).const_mul (lam ^ (2 / 3 : ℝ))
    have hlamL : lam ^ (2 / 3 : ℝ) * L = 1 := by
      have hlam_def : lam = L ^ (-(3 / 2 : ℝ)) := toepferLambdaFromSlope_def L
      rw [hlam_def, ← Real.rpow_mul hL.le]; norm_num; rw [Real.rpow_neg_one]
      exact inv_mul_cancel₀ hL.ne'
    rwa [hlamL] at hlim_prod
  · rw [toepferInverseScale_iteratedDeriv_two hlam hfStar_c3 0, mul_zero, hddfStar0, mul_one]

end ToepferSeriesAndScaling

end Papers.arxiv_2003_07730
