module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Timsit, "Moduli of Legendrian
   foliations and quadratic differentials in the Heisenberg group", arXiv:2012.02694,
   https://arxiv.org/abs/2012.02694, DOI: https://doi.org/10.2140/pjm.2021.314.233. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Papers.arxiv_2012_02694.CROperatorCovariance
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Local CR Flattening and Half-Translation Uniqueness on the Heisenberg Group

Heisenberg coframe integrability, local CR square-root and CR-partner characterizations, local
CR flattening in `ker D'_{2,H} ∩ ker D''_{2,H} ∩ ker B_{2,H}`, and sharp left-translation
uniqueness from Section 1.1 of Robin Timsit (`arXiv:2012.02694`, `main.tex` lines 187–195
and  lines 225–229). Under `(z, t)(z', t') = (z + z', t + t' + 2 Im(z z̄'))`
(line 117), right sign-translations `(±z, t) * (z₀, t₀)` (line 228) are not CR for `z₀ ≠ 0`;
the CR transitions preserving `[dz²]_ω` are the left sign-translations `(z₀, t₀) * (±z, t)`.
-/

@[expose] public noncomputable section
namespace Papers.arxiv_2012_02694

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ContDiff Manifold NNReal Real

local notation:max "Euclid3" => EuclideanSpace ℝ (Fin 3)
local notation "MDiffC" => MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ)
local notation "CMDOnC" => ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ)
local notation "CMDOnE" => ContMDiffOn (𝓡 3) (𝓡 3)

private lemma ofReal_re_eq (z : ℂ) : (z.re : ℂ) = 2⁻¹ * (z + star z) := by
  apply Complex.ext <;> simp; ring
private lemma norm_sq_re_im (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sq_sqrt (by positivity)]
private lemma mdiff_zCoord (p : CRHeisenberg 1) : MDiffC CRHeisenberg.zCoord p :=
  (CRHeisenberg.contMDiff_zCoord (k := 1)).mdifferentiable one_ne_zero p
private lemma mdiff_cp (p : CRHeisenberg 1) : MDiffC CRHeisenberg.complexPotential p :=
  (CRHeisenberg.contMDiff_complexPotential (k := 1)).mdifferentiable one_ne_zero p
private lemma mdiff_star {f : CRHeisenberg 1 → ℂ} {p : CRHeisenberg 1} (hf : MDiffC f p) :
    MDiffC (fun x ↦ star (f x)) p :=
  (Complex.conjCLE.contDiff.contMDiff.mdifferentiable one_ne_zero _).comp p hf
private lemma mdiff_add {f g : CRHeisenberg 1 → ℂ} {p : CRHeisenberg 1} (hf : MDiffC f p)
    (hg : MDiffC g p) : MDiffC (fun x ↦ f x + g x) p :=
  (contDiff_add.contMDiff.mdifferentiable one_ne_zero _).comp p (hf.prodMk_space hg)
private lemma mdiff_mul {f g : CRHeisenberg 1 → ℂ} {p : CRHeisenberg 1} (hf : MDiffC f p)
    (hg : MDiffC g p) : MDiffC (fun x ↦ f x * g x) p :=
  (contDiff_mul.contMDiff.mdifferentiable one_ne_zero _).comp p (hf.prodMk_space hg)
private lemma mdiff_const_mul (c : ℂ) {f : CRHeisenberg 1 → ℂ} {p : CRHeisenberg 1}
    (hf : MDiffC f p) : MDiffC (fun x ↦ c * f x) p :=
  mdiff_mul mdifferentiableAt_const hf
private lemma cmd_mul {U : Set (CRHeisenberg 1)} {k : ℕ∞ω} {f g : CRHeisenberg 1 → ℂ}
    (hf : CMDOnC k f U) (hg : CMDOnC k g U) : CMDOnC k (fun x ↦ f x * g x) U :=
  (contDiff_mul.of_le le_top).contMDiff.comp_contMDiffOn (hf.prodMk_space hg)
private lemma cmd_const_mul (c : ℂ) {U : Set (CRHeisenberg 1)} {k : ℕ∞ω}
    {f : CRHeisenberg 1 → ℂ} (hf : CMDOnC k f U) : CMDOnC k (fun x ↦ c * f x) U :=
  cmd_mul contMDiffOn_const hf
private lemma cmd_star {U : Set (CRHeisenberg 1)} {k : ℕ∞ω} {f : CRHeisenberg 1 → ℂ}
    (hf : CMDOnC k f U) : CMDOnC k (fun x ↦ star (f x)) U :=
  (Complex.conjCLE.contDiff.of_le le_top).contMDiff.comp_contMDiffOn hf

/-! ### Smooth Poincaré Lemma on Open Balls in `ℝ³` and Heisenberg Coframe Exactness -/

/-- Smooth Poincaré lemma on `Metric.ball x₀ r` in `ℝ³` for `C^∞` symmetric 1-forms. -/
theorem exists_contDiffOn_ball_hasFDerivAt_of_symmetric
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (x₀ : Euclid3) (r : ℝ)
    {F : Euclid3 → Euclid3 →L[ℝ] E} (hF : ContDiffOn ℝ ∞ F (Metric.ball x₀ r))
    (hsym : ∀ y ∈ Metric.ball x₀ r, ∀ u v, fderiv ℝ F y u v = fderiv ℝ F y v u) :
    ∃ u : Euclid3 → E, ContDiffOn ℝ ∞ u (Metric.ball x₀ r) ∧ u x₀ = 0 ∧
      ∀ y ∈ Metric.ball x₀ r, HasFDerivAt u (F y) y := by
  obtain ⟨u₀, hu₀⟩ := (convex_ball x₀ r).exists_forall_hasFDerivAt_of_fderiv_symmetric isOpen_ball
    ((hF.of_le (by simp)).differentiableOn one_ne_zero) hsym
  let u : Euclid3 → E := fun y ↦ u₀ y - u₀ x₀
  have hu (y) (hy : y ∈ Metric.ball x₀ r) : HasFDerivAt u (F y) y := (hu₀ y hy).sub_const _
  refine ⟨u, fun y hy ↦ ContDiffAt.contDiffWithinAt (contDiffAt_infty.mpr fun n ↦ ?_),
    sub_self (u₀ x₀), hu⟩
  cases n with
  | zero => exact contDiffAt_zero.mpr ⟨Metric.ball x₀ r, isOpen_ball.mem_nhds hy,
      fun z hz ↦ (hu z hz).continuousAt.continuousWithinAt⟩
  | succ n => exact contDiffAt_succ_iff_hasFDerivAt.mpr ⟨F, ⟨Metric.ball x₀ r,
      isOpen_ball.mem_nhds hy, hu⟩, contDiffAt_infty.mp (hF.contDiffAt (isOpen_ball.mem_nhds hy)) n⟩

private def mkEuclid1Form (F₀ F₁ F₂ : Euclid3 → ℂ) (w : Euclid3) : Euclid3 →L[ℝ] ℂ :=
  (EuclideanSpace.proj 0 : Euclid3 →L[ℝ] ℝ).smulRight (F₀ w) +
    (EuclideanSpace.proj 1 : Euclid3 →L[ℝ] ℝ).smulRight (F₁ w) +
    (EuclideanSpace.proj 2 : Euclid3 →L[ℝ] ℝ).smulRight (F₂ w)
private lemma mkEuclid1Form_apply (F₀ F₁ F₂ : Euclid3 → ℂ) (w v : Euclid3) :
    mkEuclid1Form F₀ F₁ F₂ w v = (v 0 : ℂ) * F₀ w + (v 1 : ℂ) * F₁ w + (v 2 : ℂ) * F₂ w := by
  simp [mkEuclid1Form, Complex.real_smul]
private lemma contDiffOn_mkEuclid1Form {s : Set Euclid3} {F₀ F₁ F₂ : Euclid3 → ℂ}
    (h₀ : ContDiffOn ℝ ∞ F₀ s) (h₁ : ContDiffOn ℝ ∞ F₁ s) (h₂ : ContDiffOn ℝ ∞ F₂ s) :
    ContDiffOn ℝ ∞ (mkEuclid1Form F₀ F₁ F₂) s := by
  let L (i : Fin 3) := ContinuousLinearMap.smulRightL ℝ Euclid3 ℂ (EuclideanSpace.proj i)
  exact (((L 0).contDiff.comp_contDiffOn h₀).add ((L 1).contDiff.comp_contDiffOn h₁)).add
    ((L 2).contDiff.comp_contDiffOn h₂)
private lemma fderiv_mkEuclid1Form_apply {F₀ F₁ F₂ : Euclid3 → ℂ} {d₀ d₁ d₂ : Euclid3 →L[ℝ] ℂ}
    {w : Euclid3} (h₀ : HasFDerivAt F₀ d₀ w) (h₁ : HasFDerivAt F₁ d₁ w)
    (h₂ : HasFDerivAt F₂ d₂ w) (u v : Euclid3) : fderiv ℝ (mkEuclid1Form F₀ F₁ F₂) w u v =
      (v 0 : ℂ) * d₀ u + (v 1 : ℂ) * d₁ u + (v 2 : ℂ) * d₂ u := by
  let L (i : Fin 3) := ContinuousLinearMap.smulRightL ℝ Euclid3 ℂ (EuclideanSpace.proj i)
  have hfn : mkEuclid1Form F₀ F₁ F₂ = ⇑(L 0) ∘ F₀ + ⇑(L 1) ∘ F₁ + ⇑(L 2) ∘ F₂ := rfl
  rw [hfn, ((((L 0).hasFDerivAt.comp w h₀).add ((L 1).hasFDerivAt.comp w h₁)).add
    ((L 2).hasFDerivAt.comp w h₂)).fderiv]; simp [L, Complex.real_smul]

/-- **Heisenberg coframe Poincaré lemma**: closed `C^∞` coframe triples integrate locally. -/
theorem exists_contMDiffOn_coframe_of_closed {U : Set (CRHeisenberg 1)} (hU : IsOpen U)
    {p₀ : CRHeisenberg 1} (hp₀ : p₀ ∈ U) {α_Z α_ZBar α_T : CRHeisenberg 1 → ℂ}
    (hαZ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ α_Z U) (hαZB : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ α_ZBar U)
    (hαT : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ α_T U)
    (hZZB : ∀ x ∈ U, CRHeisenberg.crZ1 α_ZBar x - CRHeisenberg.crZBar1 α_Z x =
      -2 * Complex.I * α_T x)
    (hZT : ∀ x ∈ U, CRHeisenberg.crZ1 α_T x = CRHeisenberg.vertTC α_Z x)
    (hZBT : ∀ x ∈ U, CRHeisenberg.crZBar1 α_T x = CRHeisenberg.vertTC α_ZBar x) :
    ∃ U₀, IsOpen U₀ ∧ p₀ ∈ U₀ ∧ U₀ ⊆ U ∧
      ∃ f : CRHeisenberg 1 → ℂ, ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ f U₀ ∧ f p₀ = 0 ∧
        ∀ x ∈ U₀, CRHeisenberg.crZ1 f x = α_Z x ∧ CRHeisenberg.crZBar1 f x = α_ZBar x ∧
          CRHeisenberg.vertTC f x = α_T x := by
  let κ := CRHeisenberg.euclidCoords 1; let v₀ : Euclid3 := κ p₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (κ.isOpenMap U hU) v₀ ⟨p₀, hp₀, rfl⟩
  let B : Set Euclid3 := Metric.ball v₀ r
  let aZ := α_Z ∘ κ.symm; let aZB := α_ZBar ∘ κ.symm; let aT := α_T ∘ κ.symm
  have hB_U (w) (hw : w ∈ B) : κ.symm w ∈ U := by
    obtain ⟨q, hqU, hqw⟩ := hball hw; simpa [← hqw] using hqU
  have hcd {g : CRHeisenberg 1 → ℂ} (hg : CMDOnC ∞ g U) : ContDiffOn ℝ ∞ (g ∘ κ.symm) B :=
    fun w hw ↦ by
      have h1 := ((CRHeisenberg.contMDiffAt_iff_contDiffAt_euclidCoords (n := 1)).mp
        (hg.contMDiffAt (hU.mem_nhds (hB_U w hw)))).contDiffWithinAt (s := B)
      rwa [κ.apply_symm_apply w] at h1
  have hc (j : Fin 3) : ContDiff ℝ ∞ (fun w : Euclid3 ↦ (w j : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ).contDiff
  let F₀ : Euclid3 → ℂ := fun w ↦ aZ w + aZB w - 2 * (w 1 : ℂ) * aT w
  let F₁ : Euclid3 → ℂ := fun w ↦ Complex.I * (aZ w - aZB w) + 2 * (w 0 : ℂ) * aT w
  have hF₀ : ContDiffOn ℝ ∞ F₀ B := ((hcd hαZ).add (hcd hαZB)).sub
    ((contDiffOn_const.mul (hc 1).contDiffOn).mul (hcd hαT))
  have hF₁ : ContDiffOn ℝ ∞ F₁ B := (contDiffOn_const.mul ((hcd hαZ).sub (hcd hαZB))).add
    ((contDiffOn_const.mul (hc 0).contDiffOn).mul (hcd hαT))
  have hsym : ∀ w ∈ B, ∀ u v, fderiv ℝ (mkEuclid1Form F₀ F₁ aT) w u v =
      fderiv ℝ (mkEuclid1Form F₀ F₁ aT) w v u := by
    intro w hw u v; set q := κ.symm w; have hqU := hB_U w hw; have hwq := κ.apply_symm_apply w
    have hmd {g : CRHeisenberg 1 → ℂ} (hg : CMDOnC ∞ g U) : MDiffC g q :=
      ((hg.contMDiffAt (hU.mem_nhds hqU)).of_le (by simp)).mdifferentiableAt one_ne_zero
    have hdiff {G : Euclid3 → ℂ} (hG : ContDiffOn ℝ ∞ G B) : DifferentiableAt ℝ G w :=
      ((hG.contDiffAt (isOpen_ball.mem_nhds hw)).of_le (by simp)).differentiableAt one_ne_zero
    have hcf (j : Fin 3) : HasFDerivAt (fun z : Euclid3 ↦ (z j : ℂ))
        (Complex.ofRealCLM.comp (EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ)) w :=
      Complex.ofRealCLM.hasFDerivAt.comp w (EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ).hasFDerivAt
    have daZ := (hdiff (hcd hαZ)).hasFDerivAt; have daZB := (hdiff (hcd hαZB)).hasFDerivAt
    have daT := (hdiff (hcd hαT)).hasFDerivAt
    have hdF₀ : HasFDerivAt F₀ _ w := (daZ.add daZB).sub (((hcf 1).const_mul (2 : ℂ)).mul daT)
    have hdF₁ : HasFDerivAt F₁ _ w :=
      ((daZ.sub daZB).const_mul Complex.I).add (((hcf 0).const_mul (2 : ℂ)).mul daT)
    have hcof {g : CRHeisenberg 1 → ℂ} (hg : CMDOnC ∞ g U) (z : Euclid3) :
        fderiv ℝ (g ∘ κ.symm) w z = CRHeisenberg.crZ1 g q * ((z 0 : ℂ) + Complex.I * (z 1 : ℂ)) +
          CRHeisenberg.crZBar1 g q * ((z 0 : ℂ) - Complex.I * (z 1 : ℂ)) +
          CRHeisenberg.vertTC g q * ((z 2 : ℂ) -
            Complex.I * star q.zCoord * ((z 0 : ℂ) + Complex.I * (z 1 : ℂ)) +
            Complex.I * q.zCoord * ((z 0 : ℂ) - Complex.I * (z 1 : ℂ))) := by
      rw [← hwq]; exact CRHeisenberg.fderiv_euclidCoords_coframe (hmd hg) z
    have hz : q.zCoord = (w 0 : ℂ) + Complex.I * (w 1 : ℂ) := by
      have hq' : κ q = w := hwq
      have h0 : w 0 = q.zCoord.re := by rw [← hq', ← CRHeisenberg.coords_one_zero q]; rfl
      have h1 : w 1 = q.zCoord.im := by rw [← hq', ← CRHeisenberg.coords_one_one q]; rfl
      rw [h0, h1, mul_comm Complex.I]; exact (Complex.re_add_im q.zCoord).symm
    have e1 : CRHeisenberg.crZ1 α_ZBar q = CRHeisenberg.crZBar1 α_Z q - 2 * Complex.I * α_T q := by
      linear_combination hZZB q hqU
    rw [fderiv_mkEuclid1Form_apply hdF₀ hdF₁ daT u v, fderiv_mkEuclid1Form_apply hdF₀ hdF₁ daT v u]
    refine Complex.ext ?_ ?_ <;> (simp [aT, show κ.symm w = q from rfl, hcof hαZ u, hcof hαZ v,
      hcof hαZB u, hcof hαZB v, hcof hαT u, hcof hαT v, e1, hZT q hqU, hZBT q hqU, hz]; ring)
  obtain ⟨u, hu_smooth, hu0, hu_deriv⟩ := exists_contDiffOn_ball_hasFDerivAt_of_symmetric v₀ r
    (contDiffOn_mkEuclid1Form hF₀ hF₁ (hcd hαT)) hsym
  let U₀ : Set (CRHeisenberg 1) := κ ⁻¹' B; let f : CRHeisenberg 1 → ℂ := u ∘ κ
  have hU₀_open : IsOpen U₀ := isOpen_ball.preimage κ.continuous
  have hcomp_u : f ∘ κ.symm = u := funext fun w ↦ congrArg u (κ.apply_symm_apply w)
  have hf_smooth : CMDOnC ∞ f U₀ := fun x hx ↦ ContMDiffAt.contMDiffWithinAt
    ((CRHeisenberg.contMDiffAt_iff_contDiffAt_euclidCoords (n := 1)).mpr
      (hcomp_u.symm ▸ hu_smooth.contDiffAt (isOpen_ball.mem_nhds hx)))
  refine ⟨U₀, hU₀_open, Metric.mem_ball_self hr, fun x hx ↦ by simpa using hB_U (κ x) hx, f,
    hf_smooth, hu0, fun x hx ↦ ?_⟩
  have hmdf : MDiffC f x :=
    ((hf_smooth.contMDiffAt (hU₀_open.mem_nhds hx)).of_le (by simp)).mdifferentiableAt one_ne_zero
  have heval (i : Fin 3) : fderiv ℝ (f ∘ κ.symm) (κ x) (EuclideanSpace.single i 1) =
      mkEuclid1Form F₀ F₁ aT (κ x) (EuclideanSpace.single i 1) := by
    rw [hcomp_u, (hu_deriv (κ x) hx).fderiv]
  have hkx : κ.symm (κ x) = x := κ.symm_apply_apply x
  have hkx0 : (κ x) 0 = x.zCoord.re := by
    simp [κ, CRHeisenberg.euclidCoords_apply, CRHeisenberg.coords_one_zero]
  have hkx1 : (κ x) 1 = x.zCoord.im := by
    simp [κ, CRHeisenberg.euclidCoords_apply, CRHeisenberg.coords_one_one]
  have hX : CRHeisenberg.leftXC 0 f x = α_Z x + α_ZBar x := by
    rw [CRHeisenberg.leftXC_zero_eq_fderiv_euclidCoords hmdf, heval 0, heval 2,
      mkEuclid1Form_apply, mkEuclid1Form_apply]; simp [F₀, aZ, aZB, aT, hkx, hkx1]
  have hY : CRHeisenberg.leftYC 0 f x = Complex.I * (α_Z x - α_ZBar x) := by
    rw [CRHeisenberg.leftYC_zero_eq_fderiv_euclidCoords hmdf, heval 1, heval 2,
      mkEuclid1Form_apply, mkEuclid1Form_apply]; simp [F₁, aZ, aZB, aT, hkx, hkx0]
  refine ⟨by rw [CRHeisenberg.crZ1_def, CRHeisenberg.crZ_def, hX, hY]
             linear_combination -(2 : ℂ)⁻¹ * (α_Z x - α_ZBar x) * Complex.I_sq,
    by rw [CRHeisenberg.crZBar1_def, CRHeisenberg.crZBar_def, hX, hY]
       linear_combination (2 : ℂ)⁻¹ * (α_Z x - α_ZBar x) * Complex.I_sq,
    by rw [CRHeisenberg.vertTC_eq_fderiv_euclidCoords hmdf, heval 2, mkEuclid1Form_apply]
       simp [aT, hkx]⟩

/-- **Exactness characterization in the Heisenberg coframe** near `p₀`. -/
theorem exists_smooth_coframe_potential_iff {U : Set (CRHeisenberg 1)} {p₀ : CRHeisenberg 1}
    {α_Z α_ZBar α_T : CRHeisenberg 1 → ℂ} (hαZ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ α_Z U)
    (hαZB : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ α_ZBar U) (hαT : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ α_T U) :
    (∃ U₀, IsOpen U₀ ∧ p₀ ∈ U₀ ∧ U₀ ⊆ U ∧
      ∃ f : CRHeisenberg 1 → ℂ, ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ f U₀ ∧
        ∀ x ∈ U₀, CRHeisenberg.crZ1 f x = α_Z x ∧ CRHeisenberg.crZBar1 f x = α_ZBar x ∧
          CRHeisenberg.vertTC f x = α_T x) ↔
      (∃ U₁, IsOpen U₁ ∧ p₀ ∈ U₁ ∧ U₁ ⊆ U ∧
        ∀ x ∈ U₁, CRHeisenberg.crZ1 α_ZBar x - CRHeisenberg.crZBar1 α_Z x =
            -2 * Complex.I * α_T x ∧ CRHeisenberg.crZ1 α_T x = CRHeisenberg.vertTC α_Z x ∧
          CRHeisenberg.crZBar1 α_T x = CRHeisenberg.vertTC α_ZBar x) := by
  refine ⟨fun ⟨U₀, hU₀, hp₀U₀, hsub, f, hf, hfg⟩ ↦ ⟨U₀, hU₀, hp₀U₀, hsub, fun x hx ↦ ?_⟩,
    fun ⟨U₁, hU₁, hp₀U₁, hsub, hcl⟩ ↦ ?_⟩
  · have hf2 := (hf.contMDiffAt (hU₀.mem_nhds hx)).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
    have heZ : α_Z =ᶠ[𝓝 x] _ :=
      eventually_of_mem (hU₀.mem_nhds hx) fun y hy ↦ (hfg y hy).1.symm
    have heZB : α_ZBar =ᶠ[𝓝 x] _ :=
      eventually_of_mem (hU₀.mem_nhds hx) fun y hy ↦ (hfg y hy).2.1.symm
    have heT : α_T =ᶠ[𝓝 x] _ :=
      eventually_of_mem (hU₀.mem_nhds hx) fun y hy ↦ (hfg y hy).2.2.symm
    exact ⟨by rw [CRHeisenberg.crZ1_def, heZB.crZ_eq 0, CRHeisenberg.crZ_eq_crZ1,
        CRHeisenberg.crZBar1_def, heZ.crZBar_eq 0, CRHeisenberg.crZBar_eq_crZBar1,
        CRHeisenberg.crZ1_crZBar1_sub_crZBar1_crZ1 hf2, (hfg x hx).2.2],
      by rw [CRHeisenberg.crZ1_def, heT.crZ_eq 0, CRHeisenberg.crZ_eq_crZ1, heZ.vertTC_eq,
        CRHeisenberg.vertTC_crZ1 hf2],
      by rw [CRHeisenberg.crZBar1_def, heT.crZBar_eq 0, CRHeisenberg.crZBar_eq_crZBar1,
        heZB.vertTC_eq, CRHeisenberg.vertTC_crZBar1 hf2]⟩
  · obtain ⟨U₀, hU₀, hp₀U₀, hsub₀, f, hf, _, hfg⟩ := exists_contMDiffOn_coframe_of_closed hU₁ hp₀U₁
      (hαZ.mono hsub) (hαZB.mono hsub) (hαT.mono hsub) (fun x hx ↦ (hcl x hx).1)
      (fun x hx ↦ (hcl x hx).2.1) (fun x hx ↦ (hcl x hx).2.2)
    exact ⟨U₀, hU₀, hp₀U₀, hsub₀.trans hsub, f, hf, hfg⟩

/-! ### Section 1.1 Remarks: Local CR Square Roots and Real CR Partners -/

private lemma exists_local_smooth_sqrt {U : Set (CRHeisenberg 1)} (hU : IsOpen U)
    {p₀ : CRHeisenberg 1} (hp₀ : p₀ ∈ U) {q : CRHeisenberg 1 → ℂ} (hq : CMDOnC ∞ q U)
    (hqp₀ : q p₀ ≠ 0) : ∃ U_s, IsOpen U_s ∧ p₀ ∈ U_s ∧ U_s ⊆ U ∧
      ∃ ψ : CRHeisenberg 1 → ℂ, CMDOnC ∞ ψ U_s ∧ ∀ x ∈ U_s, ψ x ^ 2 = q x ∧ ψ x ≠ 0 := by
  let g : CRHeisenberg 1 → ℂ := fun x ↦ q x * (q p₀)⁻¹
  have hg_smooth : CMDOnC ∞ g U := cmd_mul hq contMDiffOn_const
  let U_s : Set (CRHeisenberg 1) := U ∩ g ⁻¹' Complex.slitPlane
  let c₀ : ℂ := Complex.exp (Complex.log (q p₀) * 2⁻¹)
  have hp₀_Us : p₀ ∈ U_s := ⟨hp₀, by change q p₀ * (q p₀)⁻¹ ∈ Complex.slitPlane; rw [mul_inv_cancel₀
    hqp₀, Complex.slitPlane_eq_union]; exact Or.inl (by simp)⟩
  have hc₀_sq : c₀ ^ 2 = q p₀ := by
    rw [← Complex.exp_nat_mul, show (2 : ℕ) * (Complex.log (q p₀) * 2⁻¹) = Complex.log (q p₀) by
      push_cast; ring, Complex.exp_log hqp₀]
  let ψ : CRHeisenberg 1 → ℂ := (fun w ↦ c₀ * Complex.exp (Complex.log w * 2⁻¹)) ∘ g
  have hψ_smooth : CMDOnC ∞ ψ U_s := fun x hx ↦
    (((analyticAt_const.mul (((analyticAt_clog hx.2).mul
      analyticAt_const).cexp)).restrictScalars.contDiffAt.of_le le_top).contMDiffAt.comp x
        (hg_smooth.contMDiffAt (hU.mem_nhds hx.1))).contMDiffWithinAt
  refine ⟨U_s, hg_smooth.continuousOn.isOpen_inter_preimage hU Complex.isOpen_slitPlane, hp₀_Us,
    inter_subset_left, ψ, hψ_smooth, fun x hx ↦ ?_⟩
  have hgx_ne : g x ≠ 0 := Complex.slitPlane_ne_zero hx.2
  have hsq : ψ x ^ 2 = q x := by
    dsimp only [ψ, Function.comp_apply]; rw [mul_pow, hc₀_sq, ← Complex.exp_nat_mul,
      show (2 : ℕ) * (Complex.log (g x) * 2⁻¹) = Complex.log (g x) by push_cast; ring,
      Complex.exp_log hgx_ne]; dsimp only [g]; rw [mul_comm (q p₀), mul_assoc, inv_mul_cancel₀ hqp₀,
      mul_one]
  exact ⟨hsq, fun h0 ↦ hgx_ne (by simp [g, ← hsq, h0])⟩

/-- **Section 1.1 Remark 1**: nonvanishing `q ∈ ker D'_{2,H} ∩ ker D''_{2,H}` is locally
`(Z f)²`. -/
theorem exists_local_crFunction_sq_eq {U : Set (CRHeisenberg 1)} (hU : IsOpen U)
    {p₀ : CRHeisenberg 1} (hp₀ : p₀ ∈ U) {q : CRHeisenberg 1 → ℂ}
    (hq : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ q U) (hqp₀ : q p₀ ≠ 0)
    (hd1 : ∀ x ∈ U, heisenbergD2Prime q x = 0) (hd2 : ∀ x ∈ U, heisenbergD2DoublePrime q x = 0) :
    ∃ U₀, IsOpen U₀ ∧ p₀ ∈ U₀ ∧ U₀ ⊆ U ∧
      ∃ f : CRHeisenberg 1 → ℂ, ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ f U₀ ∧
        CRHeisenberg.IsAnalyticCRFunctionOn U₀ f ∧
        ∀ x ∈ U₀, CRHeisenberg.crZ1 f x ≠ 0 ∧ q x = (CRHeisenberg.crZ1 f x) ^ 2 := by
  obtain ⟨U_s, hUs, hp₀Us, hUs_sub, ψ, hψ, hψ_spec⟩ := exists_local_smooth_sqrt hU hp₀ hq hqp₀
  have hψ2 : CMDOnC 2 ψ U_s := hψ.of_le (by simp)
  let α_T : CRHeisenberg 1 → ℂ := fun x ↦ -(Complex.I * 2⁻¹) * CRHeisenberg.crZBar1 ψ x
  have hαT_inf : CMDOnC ∞ α_T U_s :=
    cmd_const_mul (-(Complex.I * 2⁻¹)) (contMDiffOn_crZBar1 hUs (le_rfl : (∞ : ℕ∞ω) + 1 ≤ ∞) hψ)
  have hψ_d1 (x) (hx : x ∈ U_s) : CRHeisenberg.crZ1 (CRHeisenberg.crZBar1 ψ) x =
      2 * Complex.I * CRHeisenberg.vertTC ψ x :=
    sub_eq_zero.mp ((mul_eq_zero.mp ((heisenbergD2Prime_sq hUs hψ2 hx).symm.trans
      ((heisenbergD2Prime_congr_nhds (eventually_of_mem (hUs.mem_nhds hx) fun y hy ↦
        (hψ_spec y hy).1)).trans (hd1 x (hUs_sub hx))))).resolve_left
      (mul_ne_zero (by norm_num) (pow_ne_zero 3 (hψ_spec x hx).2)))
  have hψ_d2 (x) (hx : x ∈ U_s) : CRHeisenberg.crZBar1 (CRHeisenberg.crZBar1 ψ) x = 0 :=
    (mul_eq_zero.mp ((heisenbergD2DoublePrime_sq hUs hψ2 hx).symm.trans
      ((heisenbergD2DoublePrime_congr_nhds (eventually_of_mem (hUs.mem_nhds hx) fun y hy ↦
        (hψ_spec y hy).1)).trans (hd2 x (hUs_sub hx))))).resolve_left
      (mul_ne_zero (by norm_num) (pow_ne_zero 3 (hψ_spec x hx).2))
  obtain ⟨U₀, hU₀, hp₀U₀, hU₀_sub, f, hf, _, hfg⟩ :=
    exists_contMDiffOn_coframe_of_closed hUs hp₀Us (α_ZBar := fun _ ↦ 0) hψ contMDiffOn_const
      hαT_inf (fun x _ ↦ by rw [CRHeisenberg.crZ1_const]; dsimp only [α_T]
                            linear_combination -CRHeisenberg.crZBar1 ψ x * Complex.I_sq)
      (fun x hx ↦ by dsimp only [α_T]; rw [CRHeisenberg.crZ1_const_mul, hψ_d1 x hx]
                     linear_combination -CRHeisenberg.vertTC ψ x * Complex.I_sq)
      (fun x hx ↦ by dsimp only [α_T]; rw [CRHeisenberg.crZBar1_const_mul, hψ_d2 x hx, mul_zero,
        CRHeisenberg.vertTC_const])
  refine ⟨U₀, hU₀, hp₀U₀, hU₀_sub.trans hUs_sub, f, hf,
    ⟨hf.of_le (by simp), fun x hx ↦ (hfg x hx).2.1⟩, fun x hx ↦ ?_⟩
  rw [(hfg x hx).1]; exact ⟨(hψ_spec x (hU₀_sub hx)).2, (hψ_spec x (hU₀_sub hx)).1.symm⟩

/-- **Remark 2 (forward)**: real CR partner `h` yields `(f, h)` CR and `B_{2,H}((Z f)²) = 0`. -/
theorem heisenbergB2_sq_crZ1_eq_zero_of_real_potential {U₀ : Set (CRHeisenberg 1)}
    (hU₀ : IsOpen U₀) {f : CRHeisenberg 1 → ℂ} (hf3 : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) 3 f U₀)
    (hf_cr : CRHeisenberg.IsAnalyticCRFunctionOn U₀ f) {h : CRHeisenberg 1 → ℝ}
    (hh2 : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) 2 h U₀)
    (hh_cr : ∀ x ∈ U₀,
      CRHeisenberg.crZBar1 (fun y ↦ (h y : ℂ) + Complex.I * (‖f y‖ ^ 2 : ℝ)) x = 0) :
    CRHeisenberg.IsAnalyticCRMapOn U₀ (fun x ↦ CRHeisenberg.mk1 (f x) (h x)) ∧
      ∀ x ∈ U₀, heisenbergB2 (fun y ↦ (CRHeisenberg.crZ1 f y) ^ 2) x = 0 := by
  let g : CRHeisenberg 1 → CRHeisenberg 1 := fun x ↦ CRHeisenberg.mk1 (f x) (h x)
  have hg2 : CMDOnE 2 g U₀ :=
    (CRHeisenberg.complexProdDiffeomorph 2).symm.contMDiff.comp_contMDiffOn
      ((hf3.of_le (by norm_num)).prodMk_space hh2)
  have hzg : CRHeisenberg.zCoord ∘ g = f := funext fun x ↦ CRHeisenberg.zCoord_mk1 (f x) (h x)
  have hcp : CRHeisenberg.complexPotential ∘ g =
      fun y ↦ (h y : ℂ) + Complex.I * (‖f y‖ ^ 2 : ℝ) :=
    funext fun x ↦ CRHeisenberg.complexPotential_mk1 (f x) (h x)
  have hg_cr : CRHeisenberg.IsAnalyticCRMapOn U₀ g :=
    ⟨hg2.of_le one_le_two, hzg ▸ hf_cr.2, hcp ▸ hh_cr⟩
  refine ⟨hg_cr, fun x hx ↦ ?_⟩
  have hψ_md : MDiffC (CRHeisenberg.crZ1 f) x :=
    ((contMDiffOn_crZ1 hU₀ (m := 2) (k := 3) (by norm_num) hf3).contMDiffAt
      (hU₀.mem_nhds hx) |>.of_le one_le_two).mdifferentiableAt one_ne_zero
  have hcompat := two_mul_star_mul_crZBar1_add_eq_zero_of_zCoord_contMDiffOn_three hU₀ hg_cr hg2
    (hzg ▸ hf3) hx
  dsimp only at hcompat; rw [hzg] at hcompat; rw [heisenbergB2_sq hψ_md, hcompat, mul_zero]

/-- **Remark 2 (converse)**: `B_{2,H}((Z f)²) = 0` (`Z f ≠ 0`) gives a local real CR partner `h`. -/
theorem exists_local_real_potential_of_heisenbergB2_sq_crZ1_eq_zero {U₀ : Set (CRHeisenberg 1)}
    (hU₀ : IsOpen U₀) {p₀ : CRHeisenberg 1} (hp₀ : p₀ ∈ U₀) {f : CRHeisenberg 1 → ℂ}
    (hf : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ f U₀) (hf_cr : CRHeisenberg.IsAnalyticCRFunctionOn U₀ f)
    (hψ_ne : ∀ x ∈ U₀, CRHeisenberg.crZ1 f x ≠ 0)
    (hb2 : ∀ x ∈ U₀, heisenbergB2 (fun y ↦ (CRHeisenberg.crZ1 f y) ^ 2) x = 0) :
    ∃ U₁, IsOpen U₁ ∧ p₀ ∈ U₁ ∧ U₁ ⊆ U₀ ∧
      ∃ h : CRHeisenberg 1 → ℝ, ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ h U₁ ∧
        ∀ x ∈ U₁, CRHeisenberg.crZBar1 (fun y ↦ (h y : ℂ) + Complex.I * (‖f y‖ ^ 2 : ℝ)) x = 0 := by
  let ψ : CRHeisenberg 1 → ℂ := CRHeisenberg.crZ1 f; have htop : (∞ : ℕ∞ω) + 1 ≤ ∞ := le_rfl
  have hψ_inf := contMDiffOn_crZ1 hU₀ htop hf
  have hsψ_inf := cmd_star hψ_inf; have hsf_inf := cmd_star hf
  have hmd {g : CRHeisenberg 1 → ℂ} (hg : CMDOnC ∞ g U₀) (x) (hx : x ∈ U₀) : MDiffC g x :=
    ((hg.contMDiffAt (hU₀.mem_nhds hx)).of_le (by simp)).mdifferentiableAt one_ne_zero
  have hcompat (x) (hx : x ∈ U₀) : 2 * star (ψ x) * CRHeisenberg.crZBar1 ψ x +
      ψ x * CRHeisenberg.crZBar1 (fun y ↦ star (ψ y)) x = 0 :=
    (mul_eq_zero.mp ((heisenbergB2_sq (hmd hψ_inf x hx)).symm.trans (hb2 x hx))).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) (hψ_ne x hx)) (star_ne_zero.mpr (hψ_ne x hx)))
  let β_Z : CRHeisenberg 1 → ℂ := fun x ↦ Complex.I * (star (f x) * ψ x)
  let β_ZBar : CRHeisenberg 1 → ℂ := fun x ↦ (-Complex.I) * (f x * star (ψ x))
  let β_T : CRHeisenberg 1 → ℂ := fun x ↦ ψ x * star (ψ x) +
    2⁻¹ * (f x * CRHeisenberg.crZ1 (fun y ↦ star (ψ y)) x + star (f x) * CRHeisenberg.crZBar1 ψ x)
  have hβZ_inf : CMDOnC ∞ β_Z U₀ := cmd_const_mul Complex.I (cmd_mul hsf_inf hψ_inf)
  have hβZB_inf : CMDOnC ∞ β_ZBar U₀ := cmd_const_mul (-Complex.I) (cmd_mul hf hsψ_inf)
  have hβT_inf : CMDOnC ∞ β_T U₀ := (cmd_mul hψ_inf hsψ_inf).add (cmd_const_mul 2⁻¹
    ((cmd_mul hf (contMDiffOn_crZ1 hU₀ htop hsψ_inf)).add
      (cmd_mul hsf_inf (contMDiffOn_crZBar1 hU₀ htop hψ_inf))))
  have hcl3 (x) (hx : x ∈ U₀) : CRHeisenberg.crZBar1 β_T x = CRHeisenberg.vertTC β_ZBar x :=
    sub_eq_zero.mp ((crZBar1_sub_vertTC_crPartner_of_isAnalyticCRFunctionOn hU₀ hf_cr
      (hf.of_le (by simp)) hx).trans (hcompat x hx))
  obtain ⟨U₁, hU₁, hp₀U₁, hU₁_sub, H, hH_inf, _, hH_spec⟩ :=
    exists_contMDiffOn_coframe_of_closed hU₀ hp₀ hβZ_inf hβZB_inf hβT_inf
      (fun x hx ↦ by
        dsimp only [β_Z, β_ZBar, β_T]; rw [CRHeisenberg.crZ1_const_mul,
          CRHeisenberg.crZBar1_const_mul, CRHeisenberg.crZ1_mul (hmd hf x hx) (hmd hsψ_inf x hx),
          CRHeisenberg.crZBar1_mul (hmd hsf_inf x hx) (hmd hψ_inf x hx),
          show CRHeisenberg.crZBar1 (fun y ↦ star (f y)) x = star (ψ x) from
            (CRHeisenberg.star_crZ1 f x).symm]; dsimp only [ψ]; ring)
      (fun x hx ↦ by
        have hs := congrArg star (hcl3 x hx)
        have hsT : (fun y ↦ star (β_T y)) = β_T := by
          ext y; dsimp only [β_T]; simp only [star_add, star_mul', star_inv₀, star_ofNat, star_star,
            CRHeisenberg.star_crZ1, CRHeisenberg.star_crZBar1]; ring
        have hsZB : (fun y ↦ star (β_ZBar y)) = β_Z := by
          ext y; dsimp only [β_ZBar, β_Z]
          simp only [star_mul', star_neg, Complex.star_def, Complex.conj_I, Complex.conj_conj]; ring
        rwa [CRHeisenberg.star_crZBar1, hsT, CRHeisenberg.star_vertTC, hsZB] at hs) hcl3
  let h : CRHeisenberg 1 → ℝ := fun x ↦ (H x).re
  refine ⟨U₁, hU₁, hp₀U₁, hU₁_sub, h,
    (Complex.reCLM.contDiff.of_le le_top).contMDiff.comp_contMDiffOn hH_inf, fun x hx ↦ ?_⟩
  have hx0 : x ∈ U₀ := hU₁_sub hx; have hdf := hmd hf x hx0; have hdsf := hmd hsf_inf x hx0
  have hdH : MDiffC H x :=
    ((hH_inf.contMDiffAt (hU₁.mem_nhds hx)).of_le (by simp)).mdifferentiableAt one_ne_zero
  have hh_eq : (fun y : CRHeisenberg 1 ↦ (h y : ℂ)) = fun y ↦ 2⁻¹ * (H y + star (H y)) :=
    funext fun y ↦ ofReal_re_eq (H y)
  have hdh : MDiffC (fun y ↦ (h y : ℂ)) x :=
    hh_eq ▸ mdiff_const_mul 2⁻¹ (mdiff_add hdH (mdiff_star hdH))
  rw [show (fun y ↦ (h y : ℂ) + Complex.I * (‖f y‖ ^ 2 : ℝ)) =
      fun y ↦ (h y : ℂ) + Complex.I * (f y * star (f y)) from funext fun y ↦ by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.star_def],
    CRHeisenberg.crZBar1_add hdh (mdiff_const_mul Complex.I (mdiff_mul hdf hdsf)), hh_eq,
    CRHeisenberg.crZBar1_const_mul, CRHeisenberg.crZBar1_add hdH (mdiff_star hdH),
    ← CRHeisenberg.star_crZ1 H x, (hH_spec x hx).1, (hH_spec x hx).2.1,
    CRHeisenberg.crZBar1_const_mul, CRHeisenberg.crZBar1_mul hdf hdsf, hf_cr.2 x hx0,
    show CRHeisenberg.crZBar1 (fun y ↦ star (f y)) x = star (ψ x) from
      (CRHeisenberg.star_crZ1 f x).symm]; dsimp only [β_Z, β_ZBar]
  simp only [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_conj]; ring

/-- **Remark 2 (`iff`)**: local `C^∞` real CR partner `h` near `p₀` iff `B_{2,H}((Z f)²) = 0`. -/
theorem exists_local_real_cr_partner_iff {U₀ : Set (CRHeisenberg 1)} {p₀ : CRHeisenberg 1}
    {f : CRHeisenberg 1 → ℂ} (hf : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ f U₀)
    (hf_cr : CRHeisenberg.IsAnalyticCRFunctionOn U₀ f)
    (hψ_ne : ∀ x ∈ U₀, CRHeisenberg.crZ1 f x ≠ 0) :
    (∃ U₁, IsOpen U₁ ∧ p₀ ∈ U₁ ∧ U₁ ⊆ U₀ ∧
      ∃ h : CRHeisenberg 1 → ℝ, ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ h U₁ ∧
        ∀ x ∈ U₁, CRHeisenberg.crZBar1 (fun y ↦ (h y : ℂ) + Complex.I * (‖f y‖ ^ 2 : ℝ)) x = 0) ↔
      (∃ U₁, IsOpen U₁ ∧ p₀ ∈ U₁ ∧ U₁ ⊆ U₀ ∧
        ∀ x ∈ U₁, heisenbergB2 (fun y ↦ (CRHeisenberg.crZ1 f y) ^ 2) x = 0) :=
  ⟨fun ⟨U₁, hU₁, hp₀U₁, hsub, h, hh, hh_cr⟩ ↦ ⟨U₁, hU₁, hp₀U₁, hsub,
      (heisenbergB2_sq_crZ1_eq_zero_of_real_potential hU₁ ((hf.mono hsub).of_le (by simp))
        ⟨hf_cr.1.mono hsub, fun x hx ↦ hf_cr.2 x (hsub hx)⟩ (hh.of_le (by simp)) hh_cr).2⟩,
    fun ⟨U₁, hU₁, hp₀U₁, hsub, hb2⟩ ↦ by
      obtain ⟨U₂, hU₂, hp₀U₂, hsub₂, h, hh, hh_cr⟩ :=
        exists_local_real_potential_of_heisenbergB2_sq_crZ1_eq_zero hU₁ hp₀U₁ (hf.mono hsub)
          ⟨hf_cr.1.mono hsub, fun x hx ↦ hf_cr.2 x (hsub hx)⟩ (fun x hx ↦ hψ_ne x (hsub hx)) hb2
      exact ⟨U₂, hU₂, hp₀U₂, hsub₂.trans hsub, h, hh, hh_cr⟩⟩

/-! ### Local Heisenberg Flattening ( Existence) -/

private lemma exists_partialDiffeomorph_of_euclidJacobianDet_ne_zero {U₁ : Set (CRHeisenberg 1)}
    (hU₁ : IsOpen U₁) {p₀ : CRHeisenberg 1} (hp₀ : p₀ ∈ U₁) {g : CRHeisenberg 1 → CRHeisenberg 1}
    (hg : CMDOnE ∞ g U₁) (hdet : ∀ x ∈ U₁, CRHeisenberg.euclidJacobianDet g x ≠ 0) :
    ∃ φ : PartialDiffeomorph (𝓡 3) (𝓡 3) (CRHeisenberg 1) (CRHeisenberg 1) ∞,
      (φ : CRHeisenberg 1 → CRHeisenberg 1) = g ∧ p₀ ∈ φ.source ∧ φ.source ⊆ U₁ := by
  let κ := CRHeisenberg.euclidCoords 1; let V₁ : Set Euclid3 := κ '' U₁
  have hV₁ : IsOpen V₁ := κ.isOpenMap U₁ hU₁; let v₀ : Euclid3 := κ p₀
  have hv₀ : v₀ ∈ V₁ := ⟨p₀, hp₀, rfl⟩; let gE : Euclid3 → Euclid3 := κ ∘ g ∘ κ.symm
  have hgE : ContDiffOn ℝ ∞ gE V₁ := by
    rintro _ ⟨x, hx, rfl⟩; exact ((CRHeisenberg.contMDiffAt_iff_contDiffAt_euclidCoords (n := 1)).mp
      ((CRHeisenberg.contMDiff_euclidCoords 1 ∞).contMDiffAt.comp x
        (hg.contMDiffAt (hU₁.mem_nhds hx)))).contDiffWithinAt
  have hgE_v₀ : ContDiffAt ℝ ∞ gE v₀ := hgE.contDiffAt (hV₁.mem_nhds hv₀)
  have hdet0 : (fderiv ℝ gE v₀).det ≠ 0 := by
    simpa [ContinuousLinearMap.det, CRHeisenberg.euclidJacobianDet_def] using hdet p₀ hp₀
  let f₀' := (fderiv ℝ gE v₀).toContinuousLinearEquivOfDetNeZero hdet0
  have hdf₀' : HasFDerivAt gE (f₀' : Euclid3 →L[ℝ] Euclid3) v₀ := by
    dsimp only [f₀']; rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact (hgE_v₀.differentiableAt (by simp)).hasFDerivAt
  let e₀ := hgE_v₀.toOpenPartialHomeomorph gE hdf₀' (by simp); let e := e₀.restrOpen V₁ hV₁
  have he_coe : (e : Euclid3 → Euclid3) = gE := rfl; have he_src : e.source = e₀.source ∩ V₁ := rfl
  have he_symm_cd : ContDiffOn ℝ ∞ e.symm e.target := fun a ha ↦ by
    obtain ⟨x, hxU₁, hxk⟩ : e.symm a ∈ V₁ := (he_src ▸ e.map_target ha).2
    have hdetw : (fderiv ℝ gE (e.symm a)).det ≠ 0 := by
      have hx_det := hdet x hxU₁; rw [CRHeisenberg.euclidJacobianDet_def] at hx_det
      change LinearMap.det (fderiv ℝ gE (e.symm a)).toLinearMap ≠ 0
      rw [← hxk]; exact hx_det
    let ew := (fderiv ℝ gE (e.symm a)).toContinuousLinearEquivOfDetNeZero hdetw
    have hcd_w : ContDiffAt ℝ ∞ gE (e.symm a) := hgE.contDiffAt (hV₁.mem_nhds ⟨x, hxU₁, hxk⟩)
    have hder_w : HasFDerivAt e (ew : Euclid3 →L[ℝ] Euclid3) (e.symm a) := by
      dsimp only [ew]; rw [he_coe, ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
      exact (hcd_w.differentiableAt (by simp)).hasFDerivAt
    exact (e.contDiffAt_symm ha hder_w (he_coe ▸ hcd_w)).contDiffWithinAt
  have hsrc_sub : κ ⁻¹' e.source ⊆ U₁ := fun x hx ↦ by
    obtain ⟨y, hyU₁, hyx⟩ := (he_src ▸ hx).2; exact κ.injective hyx ▸ hyU₁
  refine ⟨{
      toFun := g
      invFun := fun y ↦ κ.symm (e.symm (κ y))
      source := κ ⁻¹' e.source
      target := κ ⁻¹' e.target
      map_source' := fun x hx ↦ by simpa [he_coe, gE] using e.map_source hx
      map_target' := fun y hy ↦ by simpa using e.map_target hy
      left_inv' := fun x hx ↦ by simpa [he_coe, gE] using congrArg κ.symm (e.left_inv hx)
      right_inv' := fun y hy ↦ κ.injective (by simpa [he_coe, gE] using e.right_inv hy)
      open_source := e.open_source.preimage κ.continuous
      open_target := e.open_target.preimage κ.continuous
      contMDiffOn_toFun := hg.mono hsrc_sub
      contMDiffOn_invFun := fun y hy ↦ ContMDiffAt.contMDiffWithinAt <|
        (CRHeisenberg.contMDiff_euclidCoords_symm 1 ∞).contMDiffAt.comp y <|
          ((he_symm_cd.contDiffAt (e.open_target.mem_nhds hy)).contMDiffAt.comp y
            (CRHeisenberg.contMDiff_euclidCoords 1 ∞).contMDiffAt) },
    rfl, ⟨hgE_v₀.mem_toOpenPartialHomeomorph_source hdf₀' (by simp), hv₀⟩, hsrc_sub⟩

/-- **Local Heisenberg flattening**: `q ∈ ker D' ∩ ker D'' ∩ ker B` flattens. -/
theorem exists_local_heisenberg_flattening {U : Set (CRHeisenberg 1)} (hU : IsOpen U)
    {p₀ : CRHeisenberg 1} (hp₀ : p₀ ∈ U) {q : CRHeisenberg 1 → ℂ}
    (hq : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ q U) (hqp₀ : q p₀ ≠ 0)
    (hd1 : ∀ x ∈ U, heisenbergD2Prime q x = 0) (hd2 : ∀ x ∈ U, heisenbergD2DoublePrime q x = 0)
    (hb2 : ∀ x ∈ U, heisenbergB2 q x = 0) :
    ∃ φ : PartialDiffeomorph (𝓡 3) (𝓡 3) (CRHeisenberg 1) (CRHeisenberg 1) ∞,
      p₀ ∈ φ.source ∧ φ.source ⊆ U ∧ CRHeisenberg.IsAnalyticCRMapOn φ.source φ ∧
        ∀ x ∈ φ.source, q x = heisenbergQDPullback φ (fun _ ↦ 1) x := by
  obtain ⟨U₀, hU₀, hp₀U₀, hU₀_sub, f, hf, hf_cr, hf_spec⟩ :=
    exists_local_crFunction_sq_eq hU hp₀ hq hqp₀ hd1 hd2
  have hb2_f (x) (hx : x ∈ U₀) : heisenbergB2 (fun y ↦ (CRHeisenberg.crZ1 f y) ^ 2) x = 0 :=
    (heisenbergB2_congr_nhds (eventually_of_mem (hU₀.mem_nhds hx) fun y hy ↦
      (hf_spec y hy).2.symm)).trans (hb2 x (hU₀_sub hx))
  obtain ⟨U₁, hU₁, hp₀U₁, hU₁_sub, h, hh, hh_cr⟩ :=
    exists_local_real_potential_of_heisenbergB2_sq_crZ1_eq_zero hU₀ hp₀U₀ hf hf_cr
      (fun x hx ↦ (hf_spec x hx).1) hb2_f
  let g : CRHeisenberg 1 → CRHeisenberg 1 := fun x ↦ CRHeisenberg.mk1 (f x) (h x)
  have hg_inf : CMDOnE ∞ g U₁ :=
    (CRHeisenberg.complexProdDiffeomorph ∞).symm.contMDiff.comp_contMDiffOn
      ((hf.mono hU₁_sub).prodMk_space hh)
  have hg_cr : CRHeisenberg.IsAnalyticCRMapOn U₁ g :=
    (heisenbergB2_sq_crZ1_eq_zero_of_real_potential hU₁ ((hf.mono hU₁_sub).of_le (by simp))
      ⟨hf_cr.1.mono hU₁_sub, fun x hx ↦ hf_cr.2 x (hU₁_sub hx)⟩ (hh.of_le (by simp)) hh_cr).1
  have hzg : CRHeisenberg.zCoord ∘ g = f := funext fun x ↦ CRHeisenberg.zCoord_mk1 (f x) (h x)
  have hdet (x) (hx : x ∈ U₁) : CRHeisenberg.euclidJacobianDet g x ≠ 0 := by
    rw [hg_cr.euclidJacobianDet_eq hU₁ hx ((hg_inf.contMDiffAt (hU₁.mem_nhds hx)).of_le (by simp)),
      hzg]; exact pow_ne_zero 4 (norm_ne_zero_iff.mpr (hf_spec x (hU₁_sub hx)).1)
  obtain ⟨φ, hφ_eq, hp₀_φ, hφ_sub⟩ :=
    exists_partialDiffeomorph_of_euclidJacobianDet_ne_zero hU₁ hp₀U₁ hg_inf hdet
  refine ⟨φ, hp₀_φ, hφ_sub.trans (hU₁_sub.trans hU₀_sub), ?_, fun x hx ↦ ?_⟩
  · rw [hφ_eq]; exact ⟨hg_cr.1.mono hφ_sub, fun x hx ↦ hg_cr.2.1 x (hφ_sub hx),
      fun x hx ↦ hg_cr.2.2 x (hφ_sub hx)⟩
  · rw [hφ_eq, heisenbergQDPullback_apply, hzg, one_mul, (hf_spec x (hU₁_sub (hφ_sub hx))).2]

/-! ### Right-Translation Non-CR Counterexample and Sharp Left-Translation Uniqueness -/

private lemma complexPotential_mul_eq (a b : CRHeisenberg 1) : (a * b).complexPotential =
    a.complexPotential + b.complexPotential + 2 * Complex.I * b.zCoord * star a.zCoord := by
  rw [CRHeisenberg.complexPotential_def, CRHeisenberg.complexPotential_def,
    CRHeisenberg.complexPotential_def, CRHeisenberg.vert_mul_eq_zCoord, CRHeisenberg.zCoord_mul,
    norm_sq_re_im, norm_sq_re_im, norm_sq_re_im]; apply Complex.ext <;> simp [sq] <;> ring
private lemma complexPotential_dilation_eq (ε : ℝ) (p : CRHeisenberg 1) :
    (CRHeisenberg.dilation ε p).complexPotential = (ε ^ 2 : ℂ) * p.complexPotential := by
  rw [CRHeisenberg.complexPotential_def, CRHeisenberg.complexPotential_def,
    CRHeisenberg.dilation_vert, CRHeisenberg.zCoord_dilation, norm_sq_re_im, norm_sq_re_im]
  apply Complex.ext <;> simp [Complex.real_smul, sq]; ring

/-- **Right sign-translation** `p ↦ dilation ε p * q₀` on `CRHeisenberg 1`. -/
def heisenbergRightSignTrans (q₀ : CRHeisenberg 1) (ε : ℝ) (p : CRHeisenberg 1) :
    CRHeisenberg 1 := CRHeisenberg.dilation ε p * q₀
/-- Definitional unfolding of `heisenbergRightSignTrans`. -/
theorem heisenbergRightSignTrans_def (q₀ : CRHeisenberg 1) (ε : ℝ) (p : CRHeisenberg 1) :
    heisenbergRightSignTrans q₀ ε p = CRHeisenberg.dilation ε p * q₀ := rfl
@[simp] theorem heisenbergRightSignTrans_apply (q₀ : CRHeisenberg 1) (ε : ℝ) (p : CRHeisenberg 1) :
    heisenbergRightSignTrans q₀ ε p = CRHeisenberg.dilation ε p * q₀ := rfl
/-- Coordinate formula `(z, t) ↦ (±z + z₀, t + t₀ + 2 Im(±z z̄₀))` for right sign-translation. -/
theorem heisenbergRightSignTrans_mk1 (z₀ : ℂ) (t₀ : ℝ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (z : ℂ) (t : ℝ) : heisenbergRightSignTrans (CRHeisenberg.mk1 z₀ t₀) ε (CRHeisenberg.mk1 z t) =
      CRHeisenberg.mk1 ((ε : ℂ) * z + z₀) (t + t₀ + 2 * (((ε : ℂ) * z) * star z₀).im) := by
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  apply CRHeisenberg.ext1; · simp [Complex.real_smul]
  · rw [heisenbergRightSignTrans_apply, CRHeisenberg.vert_mul_eq_zCoord]; simp [hε2, real_smul]
/-- Exact evaluation `Z̄(u ∘ heisenbergRightSignTrans q₀ ε)(p) = 2 i ε z₀` for `ε = ±1`. -/
theorem crZBar1_complexPotential_heisenbergRightSignTrans (q₀ : CRHeisenberg 1) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) (p : CRHeisenberg 1) :
    CRHeisenberg.crZBar1 (CRHeisenberg.complexPotential ∘ heisenbergRightSignTrans q₀ ε) p =
      2 * Complex.I * (ε : ℂ) * q₀.zCoord := by
  have hε2 : (ε : ℂ) ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hEq : CRHeisenberg.complexPotential ∘ heisenbergRightSignTrans q₀ ε = fun x ↦
      (x.complexPotential + q₀.complexPotential) + (2 * Complex.I * (ε : ℂ) * q₀.zCoord) *
        star x.zCoord := by
    ext x; dsimp only [Function.comp_apply, heisenbergRightSignTrans_apply]
    rw [complexPotential_mul_eq, complexPotential_dilation_eq, CRHeisenberg.zCoord_dilation]
    simp only [Complex.real_smul, hε2, one_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
    ring
  rw [hEq, CRHeisenberg.crZBar1_add (mdiff_add (mdiff_cp p) mdifferentiableAt_const)
      (mdiff_const_mul _ (mdiff_star (mdiff_zCoord p))),
    CRHeisenberg.crZBar1_add (mdiff_cp p) mdifferentiableAt_const,
    CRHeisenberg.crZBar1_complexPotential, CRHeisenberg.crZBar1_const,
    CRHeisenberg.crZBar1_const_mul, CRHeisenberg.crZBar1_star_zCoord]; ring
/-- **Right-translation counterexample**: not an analytic CR map on nonempty `U` when `z₀ ≠ 0`. -/
theorem not_isAnalyticCRMapOn_heisenbergRightSignTrans {q₀ : CRHeisenberg 1}
    (hz₀ : q₀.zCoord ≠ 0) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {U : Set (CRHeisenberg 1)}
    (hU : U.Nonempty) : ¬ CRHeisenberg.IsAnalyticCRMapOn U (heisenbergRightSignTrans q₀ ε) := by
  intro hg; obtain ⟨p, hp⟩ := hU
  have h0 := (crZBar1_complexPotential_heisenbergRightSignTrans q₀ hε p).symm.trans (hg.2.2 p hp)
  have hε_ne : (ε : ℂ) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hε_ne) hz₀ h0
/-- Concrete counterexample at `q₀ = CRHeisenberg.mk1 1 0`. -/
theorem not_isAnalyticCRMapOn_heisenbergRightSignTrans_mk1_one_zero {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) {U : Set (CRHeisenberg 1)} (hU : U.Nonempty) :
    ¬ CRHeisenberg.IsAnalyticCRMapOn U (heisenbergRightSignTrans (CRHeisenberg.mk1 1 0) ε) :=
  not_isAnalyticCRMapOn_heisenbergRightSignTrans (by simp) hε hU

/-- **Left sign-translation** `p ↦ q₀ * dilation ε p` on `CRHeisenberg 1`. -/
def heisenbergLeftSignTrans (q₀ : CRHeisenberg 1) (ε : ℝ) (p : CRHeisenberg 1) :
    CRHeisenberg 1 := q₀ * CRHeisenberg.dilation ε p
/-- Definitional unfolding of `heisenbergLeftSignTrans`. -/
theorem heisenbergLeftSignTrans_def (q₀ : CRHeisenberg 1) (ε : ℝ) (p : CRHeisenberg 1) :
    heisenbergLeftSignTrans q₀ ε p = q₀ * CRHeisenberg.dilation ε p := rfl
@[simp] theorem heisenbergLeftSignTrans_apply (q₀ : CRHeisenberg 1) (ε : ℝ) (p : CRHeisenberg 1) :
    heisenbergLeftSignTrans q₀ ε p = q₀ * CRHeisenberg.dilation ε p := rfl
/-- Coordinate formula `(z, t) ↦ (±z + z₀, t + t₀ - 2 Im(±z z̄₀))` for `heisenbergLeftSignTrans`. -/
theorem heisenbergLeftSignTrans_mk1 (z₀ : ℂ) (t₀ : ℝ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (z : ℂ) (t : ℝ) : heisenbergLeftSignTrans (CRHeisenberg.mk1 z₀ t₀) ε (CRHeisenberg.mk1 z t) =
      CRHeisenberg.mk1 ((ε : ℂ) * z + z₀) (t + t₀ - 2 * (((ε : ℂ) * z) * star z₀).im) := by
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  apply CRHeisenberg.ext1; · simp [Complex.real_smul, add_comm]
  · rw [heisenbergLeftSignTrans_apply, CRHeisenberg.vert_mul_eq_zCoord]
    simp only [CRHeisenberg.vert_mk1, CRHeisenberg.dilation_vert, hε2, one_mul,
      CRHeisenberg.zCoord_mk1, CRHeisenberg.zCoord_dilation, Complex.real_smul, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
/-- Left-inverse identity for `heisenbergLeftSignTrans` when `ε = 1 ∨ ε = -1`. -/
theorem heisenbergLeftSignTrans_inv_left (q₀ : CRHeisenberg 1) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (p : CRHeisenberg 1) : heisenbergLeftSignTrans (CRHeisenberg.dilation ε q₀⁻¹) ε
      (heisenbergLeftSignTrans q₀ ε p) = p := by
  have hε_mul : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  simp only [heisenbergLeftSignTrans_apply, ← (CRHeisenberg.dilation ε).map_mul,
    inv_mul_cancel_left, CRHeisenberg.dilation_dilation, hε_mul, CRHeisenberg.dilation_one,
    MonoidHom.id_apply]
/-- Right-inverse identity for `heisenbergLeftSignTrans` when `ε = 1 ∨ ε = -1`. -/
theorem heisenbergLeftSignTrans_inv_right (q₀ : CRHeisenberg 1) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) (p : CRHeisenberg 1) : heisenbergLeftSignTrans q₀ ε
      (heisenbergLeftSignTrans (CRHeisenberg.dilation ε q₀⁻¹) ε p) = p := by
  have hε_mul : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  simp only [heisenbergLeftSignTrans_apply, (CRHeisenberg.dilation ε).map_mul,
    CRHeisenberg.dilation_dilation, hε_mul, CRHeisenberg.dilation_one, MonoidHom.id_apply,
    mul_inv_cancel_left]
/-- `heisenbergLeftSignTrans q₀ ε` is `C^k` for every `k : ℕ∞ω`. -/
theorem contMDiff_heisenbergLeftSignTrans (q₀ : CRHeisenberg 1) (ε : ℝ) (k : ℕ∞ω) :
    ContMDiff (𝓡 3) (𝓡 3) k (heisenbergLeftSignTrans q₀ ε) := by
  refine contMDiff_const.mul fun p ↦ ?_
  rw [show (CRHeisenberg.dilation ε : CRHeisenberg 1 → CRHeisenberg 1) =
    (CRHeisenberg.complexProdDiffeomorph k).symm ∘ fun q ↦ (ε • q.zCoord, ε ^ 2 * q.vert) by
    funext q; apply CRHeisenberg.ext1 <;> simp]
  refine (CRHeisenberg.complexProdDiffeomorph k).symm.contMDiffAt.comp p ?_
  rw [CRHeisenberg.contMDiffAt_iff_contDiffAt_complexProd,
    show (fun zt : ℂ × ℝ ↦ (ε • (CRHeisenberg.mk1 zt.1 zt.2).zCoord,
        ε ^ 2 * (CRHeisenberg.mk1 zt.1 zt.2).vert)) =
      fun zt : ℂ × ℝ ↦ ((ε : ℂ) * zt.1, ε ^ 2 * zt.2) by funext zt; simp [Complex.real_smul]]
  exact ((contDiff_const.mul contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)).contDiffAt
/-- `heisenbergLeftSignTrans q₀ ε` (`ε = ±1`) bundled as a global `C^k` diffeomorphism. -/
def heisenbergLeftSignTransDiffeomorph (q₀ : CRHeisenberg 1) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (k : ℕ∞ω) : Diffeomorph (𝓡 3) (𝓡 3) (CRHeisenberg 1) (CRHeisenberg 1) k where
  toFun := heisenbergLeftSignTrans q₀ ε
  invFun := heisenbergLeftSignTrans (CRHeisenberg.dilation ε q₀⁻¹) ε
  left_inv := heisenbergLeftSignTrans_inv_left q₀ hε
  right_inv := heisenbergLeftSignTrans_inv_right q₀ hε
  contMDiff_toFun := contMDiff_heisenbergLeftSignTrans q₀ ε k
  contMDiff_invFun := contMDiff_heisenbergLeftSignTrans (CRHeisenberg.dilation ε q₀⁻¹) ε k
@[simp] theorem heisenbergLeftSignTransDiffeomorph_apply (q₀ : CRHeisenberg 1) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) (k : ℕ∞ω) (p : CRHeisenberg 1) :
    heisenbergLeftSignTransDiffeomorph q₀ hε k p = heisenbergLeftSignTrans q₀ ε p := rfl
private lemma zCoord_comp_leftSignTrans (q₀ : CRHeisenberg 1) (ε : ℝ) :
    CRHeisenberg.zCoord ∘ heisenbergLeftSignTrans q₀ ε =
      fun x : CRHeisenberg 1 ↦ q₀.zCoord + (ε : ℂ) * x.zCoord := by ext x; simp [Complex.real_smul]
/-- Horizontal `(1, 0)` CR derivative `Z(zCoord ∘ heisenbergLeftSignTrans q₀ ε) = ε`. -/
@[simp] theorem crZ1_zCoord_heisenbergLeftSignTrans (q₀ : CRHeisenberg 1) (ε : ℝ)
    (p : CRHeisenberg 1) :
    CRHeisenberg.crZ1 (CRHeisenberg.zCoord ∘ heisenbergLeftSignTrans q₀ ε) p = (ε : ℂ) := by
  rw [zCoord_comp_leftSignTrans,
    CRHeisenberg.crZ1_add mdifferentiableAt_const (mdiff_const_mul _ (mdiff_zCoord p)),
    CRHeisenberg.crZ1_const, CRHeisenberg.crZ1_const_mul, CRHeisenberg.crZ1_zCoord, zero_add,
    mul_one]
/-- Every `heisenbergLeftSignTrans q₀ ε` is a global analytic CR map on every subset `U`. -/
theorem isAnalyticCRMapOn_heisenbergLeftSignTrans (q₀ : CRHeisenberg 1) (ε : ℝ)
    (U : Set (CRHeisenberg 1)) : CRHeisenberg.IsAnalyticCRMapOn U (heisenbergLeftSignTrans q₀ ε) :=
  ⟨(contMDiff_heisenbergLeftSignTrans q₀ ε 1).contMDiffOn,
    fun p _ ↦ by rw [zCoord_comp_leftSignTrans,
      CRHeisenberg.crZBar1_add mdifferentiableAt_const (mdiff_const_mul _ (mdiff_zCoord p)),
      CRHeisenberg.crZBar1_const, CRHeisenberg.crZBar1_const_mul, CRHeisenberg.crZBar1_zCoord,
      mul_zero, add_zero],
    fun p _ ↦ by
      have hEq : CRHeisenberg.complexPotential ∘ heisenbergLeftSignTrans q₀ ε = fun x ↦
          (q₀.complexPotential + (ε ^ 2 : ℂ) * x.complexPotential) +
            (2 * Complex.I * (ε : ℂ) * star q₀.zCoord) * x.zCoord := by
        ext x; dsimp only [Function.comp_apply, heisenbergLeftSignTrans_apply]
        rw [complexPotential_mul_eq, complexPotential_dilation_eq, CRHeisenberg.zCoord_dilation]
        simp [Complex.real_smul]; ring
      rw [hEq, CRHeisenberg.crZBar1_add
          (mdiff_add mdifferentiableAt_const (mdiff_const_mul _ (mdiff_cp p)))
          (mdiff_const_mul _ (mdiff_zCoord p)),
        CRHeisenberg.crZBar1_add mdifferentiableAt_const (mdiff_const_mul _ (mdiff_cp p)),
        CRHeisenberg.crZBar1_const, CRHeisenberg.crZBar1_const_mul,
        CRHeisenberg.crZBar1_complexPotential, CRHeisenberg.crZBar1_const_mul,
        CRHeisenberg.crZBar1_zCoord]; ring⟩
/-- When `ε = 1 ∨ ε = -1`, `heisenbergLeftSignTrans q₀ ε` preserves `fun _ ↦ 1` under pullback. -/
@[simp] theorem heisenbergQDPullback_heisenbergLeftSignTrans_one (q₀ : CRHeisenberg 1) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) :
    heisenbergQDPullback (heisenbergLeftSignTrans q₀ ε) (fun _ ↦ 1) = fun _ ↦ 1 := by
  ext p; rw [heisenbergQDPullback_apply, crZ1_zCoord_heisenbergLeftSignTrans]
  rcases hε with rfl | rfl <;> norm_num

/-- **Sharp CR half-translation uniqueness**: `[dz²]_ω`-preserving CR maps. -/
theorem isAnalyticCRMapOn_and_pullback_one_iff_exists_leftSignTrans {V : Set (CRHeisenberg 1)}
    (hV_open : IsOpen V) (hV_conn : IsConnected V) {g : CRHeisenberg 1 → CRHeisenberg 1}
    (hg2 : ContMDiffOn (𝓡 3) (𝓡 3) 2 g V) :
    (CRHeisenberg.IsAnalyticCRMapOn V g ∧ ∀ p ∈ V, heisenbergQDPullback g (fun _ ↦ 1) p = 1) ↔
      ∃ q₀ : CRHeisenberg 1, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
        ∀ p ∈ V, g p = heisenbergLeftSignTrans q₀ ε p := by
  refine ⟨?_, fun ⟨q₀, ε, hε, hg_eq⟩ ↦ ?_⟩
  · rintro ⟨hg_cr, hpull⟩; let ψ := CRHeisenberg.crZ1 (CRHeisenberg.zCoord ∘ g)
    have hψ_cont : ContinuousOn ψ V := (contMDiffOn_crZ1 hV_open (m := 1) (k := 2) (by norm_num)
      (CRHeisenberg.contMDiff_zCoord.comp_contMDiffOn hg2)).continuousOn
    have hψ_pm (p) (hp : p ∈ V) : ψ p = 1 ∨ ψ p = -1 :=
      sq_eq_one_iff.mp (by simpa [heisenbergQDPullback_apply, ψ] using hpull p hp)
    obtain ⟨p₀, hp₀⟩ := hV_conn.nonempty
    have h1m1 : (1 : ℂ) ≠ -1 := fun h ↦ by have hr := congrArg Complex.re h; norm_num at hr
    obtain ⟨ε, hε, hψ_eq⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ p ∈ V, ψ p = (ε : ℂ) := by
      let A := V ∩ ψ ⁻¹' ({(-1 : ℂ)}ᶜ); let B := V ∩ ψ ⁻¹' ({(1 : ℂ)}ᶜ)
      have hA := hψ_cont.isOpen_inter_preimage hV_open (isOpen_compl_singleton (x := (-1 : ℂ)))
      have hB := hψ_cont.isOpen_inter_preimage hV_open (isOpen_compl_singleton (x := (1 : ℂ)))
      have hcov : V ⊆ A ∪ B := fun q hq ↦ (hψ_pm q hq).imp
        (fun h ↦ ⟨hq, fun hm ↦ h1m1 (h.symm.trans hm)⟩)
        (fun h ↦ ⟨hq, fun h1 ↦ h1m1 (h1.symm.trans h)⟩)
      have hdisj : ¬ (V ∩ (A ∩ B)).Nonempty := fun ⟨q, hq, ⟨_, hm1⟩, ⟨_, h1⟩⟩ ↦
        (hψ_pm q hq).elim h1 hm1
      rcases hψ_pm p₀ hp₀ with h0 | h0
      · exact ⟨1, Or.inl rfl, fun p hp ↦ (hψ_pm p hp).elim (by simp) fun h1 ↦ False.elim (hdisj
          (hV_conn.isPreconnected A B hA hB hcov ⟨p₀, hp₀, hp₀, fun hm ↦ h1m1 (h0.symm.trans hm)⟩
            ⟨p, hp, hp, fun hp1 ↦ h1m1 (hp1.symm.trans h1)⟩))⟩
      · exact ⟨-1, Or.inr rfl, fun p hp ↦ (hψ_pm p hp).elim (fun h1 ↦ False.elim (hdisj
          (hV_conn.isPreconnected A B hA hB hcov ⟨p, hp, hp, fun hm ↦ h1m1 (h1.symm.trans hm)⟩
            ⟨p₀, hp₀, hp₀, fun hp1 ↦ h1m1 (hp1.symm.trans h0)⟩))) (by simp)⟩
    let q₀ := g p₀ * (CRHeisenberg.dilation ε p₀)⁻¹
    let Linv := heisenbergLeftSignTrans (CRHeisenberg.dilation ε q₀⁻¹) ε; let G := Linv ∘ g
    have hG2 : CMDOnE 2 G V := (contMDiff_heisenbergLeftSignTrans _ ε 2).comp_contMDiffOn hg2
    have hG_cr : CRHeisenberg.IsAnalyticCRMapOn V G :=
      (isAnalyticCRMapOn_heisenbergLeftSignTrans _ ε univ).comp hg_cr hV_open isOpen_univ
        (mapsTo_univ _ _)
    have hGp₀ : G p₀ = p₀ := by
      dsimp only [G, Linv, Function.comp_apply]
      rw [show g p₀ = heisenbergLeftSignTrans q₀ ε p₀ by simp [q₀],
        heisenbergLeftSignTrans_inv_left q₀ hε]
    have hG_z1 (p) (hp : p ∈ V) : CRHeisenberg.crZ1 (CRHeisenberg.zCoord ∘ G) p = 1 := by
      have hmd : MDiffC (CRHeisenberg.zCoord ∘ Linv) (g p) := (mdiff_zCoord _).comp (g p)
        ((contMDiff_heisenbergLeftSignTrans _ ε 1).mdifferentiable one_ne_zero _)
      change CRHeisenberg.crZ1 ((CRHeisenberg.zCoord ∘ Linv) ∘ g) p = 1
      rw [hg_cr.crZ1_comp hV_open hp hmd,
        show CRHeisenberg.crZ1 (CRHeisenberg.zCoord ∘ g) p = ψ p from rfl, hψ_eq p hp,
        crZ1_zCoord_heisenbergLeftSignTrans]; rcases hε with rfl | rfl <;> norm_num
    let F : CRHeisenberg 1 → ℂ := fun p ↦ (G p).zCoord - p.zCoord
    have hF2 : CMDOnC 2 F V := (CRHeisenberg.contMDiff_zCoord.comp_contMDiffOn hG2).sub
      CRHeisenberg.contMDiff_zCoord.contMDiffOn
    have hF_zbz (p) (hp : p ∈ V) : CRHeisenberg.crZBar1 F p = 0 ∧ CRHeisenberg.crZ1 F p = 0 := by
      have hdG := (mdiff_zCoord _).comp p
        ((hG_cr.1.contMDiffAt (hV_open.mem_nhds hp)).mdifferentiableAt one_ne_zero)
      exact ⟨by change CRHeisenberg.crZBar1 (fun q ↦ (CRHeisenberg.zCoord ∘ G) q - q.zCoord) p = 0
                rw [CRHeisenberg.crZBar1_sub hdG (mdiff_zCoord p), hG_cr.2.1 p hp,
                  CRHeisenberg.crZBar1_zCoord, sub_zero],
        by change CRHeisenberg.crZ1 (fun q ↦ (CRHeisenberg.zCoord ∘ G) q - q.zCoord) p = 0
           rw [CRHeisenberg.crZ1_sub hdG (mdiff_zCoord p), hG_z1 p hp, CRHeisenberg.crZ1_zCoord,
             sub_self]⟩
    have hGz (p) (hp : p ∈ V) : (G p).zCoord = p.zCoord := by
      have hconst (c : ℂ) : (c * F p).re = (c * F p₀).re :=
        CRHeisenberg.is_const_of_contMDiffOn_two_crZBar1_eq_zero hV_open hV_conn.isPreconnected
          (f := fun x ↦ (c * F x).re)
          ((Complex.reCLM.contDiff.of_le le_top).contMDiff.comp_contMDiffOn (cmd_const_mul c hF2))
          (fun x hx ↦ by
            have hd := ((hF2.contMDiffAt (hV_open.mem_nhds hx)).of_le one_le_two).mdifferentiableAt
              one_ne_zero
            rw [show (fun y ↦ ((c * F y).re : ℂ)) = fun y ↦ 2⁻¹ * (c * F y + star c * star (F y))
                from funext fun y ↦ by rw [ofReal_re_eq, star_mul'],
              CRHeisenberg.crZBar1_const_mul, CRHeisenberg.crZBar1_add (mdiff_const_mul c hd)
                (mdiff_const_mul (star c) (mdiff_star hd)), CRHeisenberg.crZBar1_const_mul,
              CRHeisenberg.crZBar1_const_mul, (hF_zbz x hx).1, ← CRHeisenberg.star_crZ1 F x,
              (hF_zbz x hx).2]; simp) p hp p₀ hp₀
      exact sub_eq_zero.mp (Complex.ext (by simpa [F, hGp₀] using hconst 1)
        (by simpa [F, hGp₀] using hconst (-Complex.I)))
    have hGv (p) (hp : p ∈ V) : (G p).vert = p.vert := by
      have hv_const := CRHeisenberg.is_const_of_contMDiffOn_two_crZBar1_eq_zero hV_open
        hV_conn.isPreconnected (f := fun x ↦ (G x).vert - x.vert)
        ((CRHeisenberg.contMDiff_vert_one.comp_contMDiffOn hG2).sub
          CRHeisenberg.contMDiff_vert_one.contMDiffOn)
        (fun x hx ↦ by
          have hev : (fun y : CRHeisenberg 1 ↦ (((G y).vert - y.vert : ℝ) : ℂ)) =ᶠ[𝓝 x]
              fun y ↦ (CRHeisenberg.complexPotential ∘ G) y - y.complexPotential :=
            eventually_of_mem (hV_open.mem_nhds hx) fun y hy ↦ by
              dsimp only [Function.comp_apply]
              rw [CRHeisenberg.complexPotential_def, CRHeisenberg.complexPotential_def, hGz y hy]
              push_cast; ring
          have hdG : MDiffC (CRHeisenberg.complexPotential ∘ G) x := (mdiff_cp _).comp x
            ((hG_cr.1.contMDiffAt (hV_open.mem_nhds hx)).mdifferentiableAt one_ne_zero)
          rw [CRHeisenberg.crZBar1_def, hev.crZBar_eq 0, CRHeisenberg.crZBar_eq_crZBar1,
            CRHeisenberg.crZBar1_sub hdG (mdiff_cp x), hG_cr.2.2 x hx,
            CRHeisenberg.crZBar1_complexPotential, sub_zero]) p hp p₀ hp₀
      exact sub_eq_zero.mp (hv_const.trans (by simp [hGp₀]))
    refine ⟨q₀, ε, hε, fun p hp ↦ ?_⟩
    have hinv : heisenbergLeftSignTrans q₀ ε (G p) = g p :=
      heisenbergLeftSignTrans_inv_right q₀ hε (g p)
    rw [CRHeisenberg.ext1 (hGz p hp) (hGv p hp)] at hinv; exact hinv.symm
  · have hL_cr := isAnalyticCRMapOn_heisenbergLeftSignTrans q₀ ε V
    have hev (p) (hp : p ∈ V) : g =ᶠ[𝓝 p] heisenbergLeftSignTrans q₀ ε :=
      eventually_of_mem (hV_open.mem_nhds hp) hg_eq
    refine ⟨⟨hg2.of_le one_le_two, fun p hp ↦ ?_, fun p hp ↦ ?_⟩, fun p hp ↦ ?_⟩
    · rw [CRHeisenberg.crZBar1_def, ((hev p hp).fun_comp CRHeisenberg.zCoord).crZBar_eq 0,
        ← CRHeisenberg.crZBar1_def]; exact hL_cr.2.1 p hp
    · rw [CRHeisenberg.crZBar1_def, ((hev p hp).fun_comp CRHeisenberg.complexPotential).crZBar_eq 0,
        ← CRHeisenberg.crZBar1_def]; exact hL_cr.2.2 p hp
    · rw [heisenbergQDPullback_congr_nhds (q₂ := fun _ ↦ 1) (hev p hp) rfl,
        heisenbergQDPullback_heisenbergLeftSignTrans_one q₀ hε]

end Papers.arxiv_2012_02694
