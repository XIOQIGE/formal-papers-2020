module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Leiva, Walid Zouhair, Mozhgan
   entekhabi Entekhabi, Euro Lucena Delgado, "Approximate controllability of semi-linear heat
   equation with Non-instantaneous impulses, memory and delay", arXiv:2008.02094,
   https://arxiv.org/abs/2008.02094. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.PDE.Spectrum.Interval
public import TauCeti.Analysis.Semigroups.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Fourier.SineSeries
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.Parabolic.Semigroup
import TauCeti.Analysis.Semigroups.Similarity
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

/-!
# Heat Semigroup, Dirichlet Sine Basis, and Control Operator on $L^2(0, \pi)$

This module sets up the state Hilbert space $\mathcal{X} = L^2(0, \pi)$, the orthonormal Dirichlet
sine basis $\phi_n(\xi) = \sqrt{2/\pi} \sin((n+1)\xi)$ ($n \in \mathbb{N}$), the isometric
identification with $L^2$ on the one-dimensional open box $(0, \pi) \subset \mathbb{R}^1$, the
Dirichlet heat $C_0$-contraction semigroup $S(t) = e^{-tA}$ with its spectral series expansion,
self-adjointness, and exponential decay $\|S(t)\| \le e^{-t}$, and the distributed interior
control operator $B_\theta u = \mathbf{1}_\theta u$ on $L^2(0, \pi)$.

## Main declarations

* `Papers.arxiv_2008_02094.HeatState`: the state space $L^2(0, \pi)$ over $\mathbb{R}$.
* `Papers.arxiv_2008_02094.boxOpen0Pi`: the open box $(0, \pi)$ in `EuclideanSpace ℝ (Fin 1)`.
* `Papers.arxiv_2008_02094.lpIooEquivBox`: isometric equivalence
  $L^2(0, \pi) \simeq_{\mathrm{li}} L^2((0, \pi) \subset \mathbb{R}^1)$.
* `Papers.arxiv_2008_02094.sineBasis`, `Papers.arxiv_2008_02094.sineBasis_ae_eq`:
  orthonormal Hilbert basis of Dirichlet sine eigenfunctions on $L^2(0, \pi)$.
* `Papers.arxiv_2008_02094.heatSemigroup`,
  `Papers.arxiv_2008_02094.hasSum_heatSemigroup`,
  `Papers.arxiv_2008_02094.heatSemigroup_apply_eq_tsum`,
  `Papers.arxiv_2008_02094.heatSemigroup_adjoint`,
  `Papers.arxiv_2008_02094.norm_heatSemigroup_le`: the Dirichlet heat contraction semigroup
  on $L^2(0, \pi)$, its spectral representation, self-adjointness, and decay bound
  $\|S(t)\| \le e^{-t}$.
* `Papers.arxiv_2008_02094.IsControlRegion`, `Papers.arxiv_2008_02094.controlOp`,
  `Papers.arxiv_2008_02094.controlOp_adjoint`,
  `Papers.arxiv_2008_02094.controlOp_sineBasis_ne_zero`: control region predicate, bounded
  multiplication operator $B_\theta = \mathbf{1}_\theta \cdot$, its self-adjointness, and
  nonvanishing on every Dirichlet sine eigenmode.

## Source correspondence

* `Semilinear_heat_equation_with_NII.tex` (`arXiv:2008.02094v3`):
  * Section 1–2: $\mathcal{X} = L^2[0, \pi]$, Dirichlet Laplacian $A\psi = -\psi_{xx}$ on
    $(0, \pi)$, control region $\theta \subseteq [0, \pi]$, and control operator
    $B_\theta u = \mathbf{1}_\theta u$.
  * Section 2: spectral representation
    $S(t) x = \sum_{n=1}^\infty e^{-n^2 t} \langle x, \phi_n \rangle \phi_n$ and estimate
    $\|S(t)\| \le e^{-t}$ ($t \ge 0$).
  * Section 3 (proof of Lemma 3.2): $S^*(t) = S(t)$, $B_\theta^* = B_\theta$, and
    nonvanishing of $\mathbf{1}_\theta \phi_n$ in $L^2(0, \pi)$ for nonempty open
    $\theta \subseteq [0, \pi]$.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2008_02094

open MeasureTheory Set TopologicalSpace TauCeti TauCeti.PDE TauCeti.Semigroups
open scoped ENNReal InnerProductSpace NNReal Real Topology

/-! ### State space and identification with the 1D open box -/

/-- The state Hilbert space $\mathcal{X} = L^2(0, \pi)$ of the 1D Dirichlet heat equation. -/
abbrev HeatState : Type :=
  Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi))

/-- The one-dimensional open coordinate box $(0, \pi)$ in `EuclideanSpace ℝ (Fin 1)`. -/
abbrev boxOpen0Pi : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1)) :=
  TauCeti.PDE.intervalDomain 0 Real.pi

/-- Definitional expansion of `boxOpen0Pi`. -/
theorem boxOpen0Pi_def :
    boxOpen0Pi = TauCeti.PDE.intervalDomain 0 Real.pi := (rfl)

private def coordEquiv0Pi : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma coordEquiv0Pi_apply (x : EuclideanSpace ℝ (Fin 1)) :
    coordEquiv0Pi x = x 0 := rfl

private lemma coordEquiv0Pi_symm_apply (t : ℝ) :
    coordEquiv0Pi.symm t = WithLp.toLp 2 (fun _ : Fin 1 ↦ t) := rfl

private lemma coordEquiv0Pi_preimage_Ioo :
    coordEquiv0Pi ⁻¹' Set.Ioo (0 : ℝ) Real.pi = (boxOpen0Pi : Set (EuclideanSpace ℝ (Fin 1))) := by
  ext x
  simp only [Set.mem_preimage, coordEquiv0Pi_apply, boxOpen0Pi_def, SetLike.mem_coe,
    TauCeti.PDE.mem_intervalDomain]

private lemma measurePreserving_coordEquiv0Pi :
    MeasurePreserving coordEquiv0Pi
      (MeasureTheory.volume.restrict (boxOpen0Pi : Set (EuclideanSpace ℝ (Fin 1))))
      (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) := by
  have hvol : MeasurePreserving coordEquiv0Pi
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin 1))) MeasureTheory.volume :=
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))
  rw [← coordEquiv0Pi_preimage_Ioo]
  exact hvol.restrict_preimage measurableSet_Ioo

/-- Linear isometric equivalence between `HeatState = L²(0, π)` and `L²(boxOpen0Pi)`. -/
def lpIooEquivBox :
    HeatState ≃ₗᵢ[ℝ]
      Lp ℝ 2 (MeasureTheory.volume.restrict (boxOpen0Pi : Set (EuclideanSpace ℝ (Fin 1)))) :=
  Lp.compMeasurePreservingₗᵢEquiv ℝ measurePreserving_coordEquiv0Pi
    measurePreserving_coordEquiv0Pi.symm
    (Filter.Eventually.of_forall coordEquiv0Pi.apply_symm_apply)

private lemma coeFn_lpIooEquivBox (f : HeatState) :
    ⇑(lpIooEquivBox f) =ᵐ[
        MeasureTheory.volume.restrict (boxOpen0Pi : Set (EuclideanSpace ℝ (Fin 1)))]
      fun x ↦ f (x 0) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ measurePreserving_coordEquiv0Pi
    measurePreserving_coordEquiv0Pi.symm
    (Filter.Eventually.of_forall coordEquiv0Pi.apply_symm_apply) f

/-- Almost-everywhere evaluation of `lpIooEquivBox.symm` by precomposition with the coordinate
embedding `t ↦ (fun _ : Fin 1 ↦ t)`. -/
theorem coeFn_lpIooEquivBox_symm
    (f : Lp ℝ 2 (MeasureTheory.volume.restrict (boxOpen0Pi : Set (EuclideanSpace ℝ (Fin 1))))) :
    ⇑(lpIooEquivBox.symm f) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi)]
      fun x ↦ f (WithLp.toLp 2 (fun _ : Fin 1 ↦ x)) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm ℝ measurePreserving_coordEquiv0Pi
    measurePreserving_coordEquiv0Pi.symm
    (Filter.Eventually.of_forall coordEquiv0Pi.apply_symm_apply) f

/-! ### Orthonormal Dirichlet sine basis on $L^2(0, \pi)$ -/

private def sineModeFn (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (2 / Real.pi) * Real.sin (((n + 1 : ℕ) : ℝ) * x)

private lemma memLp_sineModeFn (n : ℕ) :
    MemLp (sineModeFn n) 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) := by
  have hc : Continuous (sineModeFn n) := by
    unfold sineModeFn
    fun_prop
  exact hc.continuousOn.memLp_restrict_of_subset_isCompact
    isCompact_Icc measurableSet_Ioo Set.Ioo_subset_Icc_self 2

private def sineModeLp (n : ℕ) : HeatState :=
  (memLp_sineModeFn n).toLp (sineModeFn n)

private lemma orthonormal_sineModeLp : Orthonormal ℝ sineModeLp := by
  refine orthonormal_iff_ite.2 fun m n ↦ ?_
  rw [L2.inner_def]
  have hae :
      (fun x ↦ ⟪sineModeLp m x, sineModeLp n x⟫_ℝ) =ᵐ[
        MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi)]
      fun x ↦ (2 / Real.pi) *
        (Real.sin (((m : ℝ) + 1) * x) * Real.sin (((n : ℝ) + 1) * x)) := by
    filter_upwards [(memLp_sineModeFn m).coeFn_toLp, (memLp_sineModeFn n).coeFn_toLp]
      with x hm hn
    change ⟪(memLp_sineModeFn m).toLp (sineModeFn m) x,
      (memLp_sineModeFn n).toLp (sineModeFn n) x⟫_ℝ = _
    rw [hm, hn, RCLike.inner_apply, conj_trivial]
    calc sineModeFn n x * sineModeFn m x
        = (Real.sqrt (2 / Real.pi) * Real.sqrt (2 / Real.pi)) *
            (Real.sin (((m : ℝ) + 1) * x) * Real.sin (((n : ℝ) + 1) * x)) := by
          simp only [sineModeFn, Nat.cast_add, Nat.cast_one]
          ring
      _ = (2 / Real.pi) *
            (Real.sin (((m : ℝ) + 1) * x) * Real.sin (((n : ℝ) + 1) * x)) := by
          rw [Real.mul_self_sqrt (by positivity)]
  rw [integral_congr_ae hae, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le Real.pi_pos.le, intervalIntegral.integral_const_mul]
  exact TauCeti.two_div_pi_mul_integral_sin_succ_mul_sin_succ m n

private lemma orthogonal_span_sineModeLp_eq_bot :
    (Submodule.span ℝ (Set.range sineModeLp))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  apply Lp.ext
  have hf_int : IntegrableOn f (Set.Ioc 0 Real.pi) MeasureTheory.volume :=
    ((Lp.memLp f).integrable one_le_two).mono_measure
      MeasureTheory.restrict_Ioo_eq_restrict_Ioc.symm.le
  have hzero : ∀ k : ℕ, 0 < k →
      ∫ x in (0 : ℝ)..Real.pi, f x * Real.sin (k * Real.pi * (x - 0) / (Real.pi - 0)) = 0 := by
    intro k hk
    have hinner : ⟪sineModeLp (k - 1), f⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal _ _).1 hf _ (Submodule.subset_span ⟨k - 1, rfl⟩)
    have hae :
        (fun x ↦ ⟪sineModeLp (k - 1) x, f x⟫_ℝ) =ᵐ[
          MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi)]
        fun x ↦ Real.sqrt (2 / Real.pi) *
          (f x * Real.sin (k * Real.pi * (x - 0) / (Real.pi - 0))) := by
      filter_upwards [(memLp_sineModeFn (k - 1)).coeFn_toLp] with x hx
      change ⟪(memLp_sineModeFn (k - 1)).toLp (sineModeFn (k - 1)) x, f x⟫_ℝ = _
      rw [hx, RCLike.inner_apply, conj_trivial, sineModeFn]
      have hk_nat : k - 1 + 1 = k := Nat.sub_add_cancel hk
      have harg : (k : ℝ) * Real.pi * (x - 0) / (Real.pi - 0) = (k : ℝ) * x := by
        rw [sub_zero, sub_zero, mul_right_comm, mul_div_cancel_right₀ _ Real.pi_ne_zero]
      rw [hk_nat, harg]
      ring
    rw [L2.inner_def, integral_congr_ae hae, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le Real.pi_pos.le, intervalIntegral.integral_const_mul,
      mul_eq_zero] at hinner
    exact hinner.resolve_left (Real.sqrt_pos.2 (by positivity)).ne'
  have hf_ae := TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero hf_int hzero
  have hf_ae' :
      (⇑f : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi)] 0 :=
    hf_ae.filter_mono
      (le_of_eq (congrArg MeasureTheory.ae MeasureTheory.restrict_Ioo_eq_restrict_Ioc))
  exact hf_ae'.trans (Lp.coeFn_zero ℝ 2 _).symm

/-- The $L^2(0, \pi)$-normalized Dirichlet sine Hilbert basis
$\phi_n(\xi) = \sqrt{2/\pi} \sin((n+1)\xi)$ for $n \in \mathbb{N}$. -/
def sineBasis : HilbertBasis ℕ ℝ HeatState :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_sineModeLp orthogonal_span_sineModeLp_eq_bot

/-- Almost-everywhere formula for the $n$-th Dirichlet sine basis vector:
$\phi_n(x) = \sqrt{2/\pi} \sin((n+1)x)$ on $(0, \pi)$. -/
theorem sineBasis_ae_eq (n : ℕ) :
    ⇑(sineBasis n) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi)]
      fun x ↦ Real.sqrt (2 / Real.pi) * Real.sin (((n + 1 : ℕ) : ℝ) * x) := by
  have hcoe : sineBasis n = sineModeLp n :=
    congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot
      orthonormal_sineModeLp orthogonal_span_sineModeLp_eq_bot) n
  rw [hcoe]
  exact (memLp_sineModeFn n).coeFn_toLp

/-! ### Dirichlet heat semigroup on $L^2(0, \pi)$ -/

private def boxSineBasis0Pi :
    HilbertBasis ℕ ℝ
      (Lp ℝ 2 (MeasureTheory.volume.restrict (boxOpen0Pi : Set (EuclideanSpace ℝ (Fin 1))))) :=
  sineBasis.mapₗᵢ lpIooEquivBox

private noncomputable def contractionSemigroupSimilar
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : ContractionSemigroup X) (e : X ≃ₗᵢ[ℝ] Y) : ContractionSemigroup Y where
  toStronglyContinuousSemigroup := S.toStronglyContinuousSemigroup.similar e.toContinuousLinearEquiv
  contracting t := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
    change ‖(S.toStronglyContinuousSemigroup.similar e.toContinuousLinearEquiv) t y‖ ≤ 1 * ‖y‖
    rw [StronglyContinuousSemigroup.similar_apply_apply]
    change ‖e (S t (e.symm y))‖ ≤ 1 * ‖y‖
    rw [e.norm_map, one_mul]
    calc ‖S t (e.symm y)‖
        ≤ ‖S t‖ * ‖e.symm y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖e.symm y‖ := mul_le_mul_of_nonneg_right (S.contracting t) (norm_nonneg _)
      _ = ‖y‖ := by rw [one_mul, e.symm.norm_map]

private lemma laplacianCoeff0Pi :
    MemLp (fun x ↦ TauCeti.PDE.energyIntegrand
        ((fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) x)
        ((0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) x)
        ((0 : EuclideanSpace ℝ (Fin 1) → ℝ) x))
      ⊤ (MeasureTheory.volume.restrict (boxOpen0Pi : Set (EuclideanSpace ℝ (Fin 1)))) :=
  (TauCeti.PDE.exists_isCoercive_laplacian_of_isBounded (n := 0) (Omega := boxOpen0Pi)
    (TauCeti.PDE.isBounded_intervalDomain (a := 0) (b := Real.pi))).choose

private lemma laplacianCoercive0Pi :
    _root_.IsCoercive (TauCeti.PDE.energyFormH1L0 laplacianCoeff0Pi) :=
  (TauCeti.PDE.exists_isCoercive_laplacian_of_isBounded (n := 0) (Omega := boxOpen0Pi)
    (TauCeti.PDE.isBounded_intervalDomain (a := 0) (b := Real.pi))).choose_spec

/-- The Dirichlet heat $C_0$-contraction semigroup $(S(t))_{t \ge 0}$ on `HeatState = L²(0, π)`,
obtained by transporting `TauCeti.PDE.dirichletSemigroup` on
`boxOpen0Pi = TauCeti.PDE.intervalDomain 0 Real.pi` across `lpIooEquivBox`. -/
def heatSemigroup : ContractionSemigroup HeatState :=
  contractionSemigroupSimilar
    (TauCeti.PDE.dirichletSemigroup laplacianCoeff0Pi laplacianCoercive0Pi)
    lpIooEquivBox.symm

private lemma heatSemigroup_toStronglyContinuousSemigroup_def :
    heatSemigroup.toStronglyContinuousSemigroup =
      (TauCeti.PDE.dirichletSemigroup laplacianCoeff0Pi
        laplacianCoercive0Pi).toStronglyContinuousSemigroup.similar
        lpIooEquivBox.symm.toContinuousLinearEquiv := (rfl)

private lemma exists_sineEigenfunction_0Pi (n : ℕ) :
    ∃ v : W1p0 volume boxOpen0Pi 2,
      W1p.value (v : W1p volume boxOpen0Pi 2) =ᵐ[
          MeasureTheory.volume.restrict (boxOpen0Pi : Set (EuclideanSpace ℝ (Fin 1)))]
        (fun x ↦ Real.sin (((n + 1 : ℕ) : ℝ) * x 0)) ∧
      ∀ w : W1p0 volume boxOpen0Pi 2,
        energyFormH1 (fun _ ↦ 1) 0 0 (v : W1p volume boxOpen0Pi 2)
            (w : W1p volume boxOpen0Pi 2) =
          ((n + 1 : ℕ) : ℝ) ^ 2 *
            ⟪W1p.value (v : W1p volume boxOpen0Pi 2),
              W1p.value (w : W1p volume boxOpen0Pi 2)⟫_ℝ := by
  dsimp only [boxOpen0Pi]
  obtain ⟨v, hv_val, hv_eig⟩ :=
    TauCeti.PDE.exists_value_ae_eq_sin_and_energyFormH1_eq (a := 0) (b := Real.pi)
      Real.pi_pos (n + 1)
  refine ⟨v, ?_, fun w ↦ ?_⟩
  · refine hv_val.mono fun x hx ↦ ?_
    dsimp only at hx ⊢
    rw [hx, sub_zero, sub_zero, mul_right_comm, mul_div_cancel_right₀ _ Real.pi_ne_zero]
  · refine (hv_eig w).trans ?_
    rw [sub_zero, mul_div_cancel_right₀ _ Real.pi_ne_zero]

private lemma value_normSineEigenfunction_0Pi (n : ℕ)
    (v : W1p0 volume boxOpen0Pi 2)
    (hv_val : W1p.value (v : W1p volume boxOpen0Pi 2) =ᵐ[MeasureTheory.volume.restrict
        (boxOpen0Pi : Set (EuclideanSpace ℝ (Fin 1)))]
      (fun x ↦ Real.sin (((n + 1 : ℕ) : ℝ) * x 0))) :
    W1p.value ((Real.sqrt (2 / Real.pi) • v : W1p0 volume boxOpen0Pi 2) :
        W1p volume boxOpen0Pi 2) =
      boxSineBasis0Pi n := by
  have hu_val : W1p.value ((Real.sqrt (2 / Real.pi) • v : W1p0 volume boxOpen0Pi 2) :
        W1p volume boxOpen0Pi 2) =
      Real.sqrt (2 / Real.pi) • W1p.value (v : W1p volume boxOpen0Pi 2) := by
    simpa only [TauCeti.W1p0.valueL_apply] using
      map_smul (W1p0.valueL (mu := volume) (Omega := boxOpen0Pi) (p := 2))
        (Real.sqrt (2 / Real.pi)) v
  refine Lp.ext ?_
  have hbox_n : boxSineBasis0Pi n = lpIooEquivBox (sineBasis n) := by
    rw [boxSineBasis0Pi, HilbertBasis.mapₗᵢ_apply]
  have hae_sin :=
    measurePreserving_coordEquiv0Pi.quasiMeasurePreserving.ae_eq_comp (sineBasis_ae_eq n)
  have hae_comp := coeFn_lpIooEquivBox (sineBasis n)
  rw [hu_val, hbox_n]
  filter_upwards [Lp.coeFn_smul (Real.sqrt (2 / Real.pi))
      (W1p.value (v : W1p volume boxOpen0Pi 2)),
    hv_val, hae_sin, hae_comp] with x hx1 hx2 hx3 hx4
  rw [hx1, Pi.smul_apply, smul_eq_mul, hx2, hx4]
  have hx3' : sineBasis n (x 0) =
      Real.sqrt (2 / Real.pi) * Real.sin (((n + 1 : ℕ) : ℝ) * x 0) := hx3
  rw [hx3']

private lemma energyFormH1_normSineEigenfunction_0Pi (n : ℕ)
    (v w : W1p0 volume boxOpen0Pi 2)
    (hv_eig : energyFormH1 (fun _ ↦ 1) 0 0 (v : W1p volume boxOpen0Pi 2)
        (w : W1p volume boxOpen0Pi 2) =
      ((n + 1 : ℕ) : ℝ) ^ 2 *
        ⟪W1p.value (v : W1p volume boxOpen0Pi 2),
          W1p.value (w : W1p volume boxOpen0Pi 2)⟫_ℝ) :
    energyFormH1 (fun _ ↦ 1) 0 0 ((Real.sqrt (2 / Real.pi) • v : W1p0 volume boxOpen0Pi 2) :
        W1p volume boxOpen0Pi 2) (w : W1p volume boxOpen0Pi 2) =
      ((n + 1 : ℕ) : ℝ) ^ 2 *
        ⟪W1p.value ((Real.sqrt (2 / Real.pi) • v : W1p0 volume boxOpen0Pi 2) :
            W1p volume boxOpen0Pi 2),
          W1p.value (w : W1p volume boxOpen0Pi 2)⟫_ℝ := by
  have hu_val : W1p.value ((Real.sqrt (2 / Real.pi) • v : W1p0 volume boxOpen0Pi 2) :
        W1p volume boxOpen0Pi 2) =
      Real.sqrt (2 / Real.pi) • W1p.value (v : W1p volume boxOpen0Pi 2) := by
    simpa only [TauCeti.W1p0.valueL_apply] using
      map_smul (W1p0.valueL (mu := volume) (Omega := boxOpen0Pi) (p := 2))
        (Real.sqrt (2 / Real.pi)) v
  have hsmul : ((Real.sqrt (2 / Real.pi) • v : W1p0 volume boxOpen0Pi 2) :
        W1p volume boxOpen0Pi 2) =
      Real.sqrt (2 / Real.pi) • (v : W1p volume boxOpen0Pi 2) := rfl
  rw [hsmul, TauCeti.PDE.energyFormH1_smul_left, hv_eig, ← hsmul, hu_val, real_inner_smul_left]
  ring

private lemma exists_normSineEigenfunction_0Pi (n : ℕ) :
    ∃ u : W1p0 volume boxOpen0Pi 2,
      W1p.value (u : W1p volume boxOpen0Pi 2) = boxSineBasis0Pi n ∧
      ∀ w : W1p0 volume boxOpen0Pi 2,
        energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p volume boxOpen0Pi 2)
            (w : W1p volume boxOpen0Pi 2) =
          ((n + 1 : ℕ) : ℝ) ^ 2 *
            ⟪W1p.value (u : W1p volume boxOpen0Pi 2),
              W1p.value (w : W1p volume boxOpen0Pi 2)⟫_ℝ := by
  obtain ⟨v, hv_val, hv_eig⟩ := exists_sineEigenfunction_0Pi n
  exact ⟨Real.sqrt (2 / Real.pi) • v,
    value_normSineEigenfunction_0Pi n v hv_val,
    fun w ↦ energyFormH1_normSineEigenfunction_0Pi n v w (hv_eig w)⟩

/-- Unconditional orthogonal series convergence for `heatSemigroup` at `0 ≤ t`. -/
theorem hasSum_heatSemigroup {t : ℝ} (ht : 0 ≤ t) (x : HeatState) :
    HasSum (fun n : ℕ ↦ Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2) * t) • ⟪sineBasis n, x⟫_ℝ • sineBasis n)
      (heatSemigroup.toStronglyContinuousSemigroup.realOperator t x) := by
  choose u hu_val hu_eig using exists_normSineEigenfunction_0Pi
  have hsum_dir := TauCeti.PDE.hasSum_dirichletSemigroup_apply laplacianCoeff0Pi
    laplacianCoercive0Pi boxSineBasis0Pi hu_val hu_eig t.toNNReal (lpIooEquivBox x)
  have hsum_map := hsum_dir.mapL (lpIooEquivBox.symm : _ →L[ℝ] HeatState)
  have hs :
      lpIooEquivBox.symm (TauCeti.PDE.dirichletSemigroup laplacianCoeff0Pi laplacianCoercive0Pi
        t.toNNReal (lpIooEquivBox x)) =
        heatSemigroup.toStronglyContinuousSemigroup.realOperator t x := by
    rw [StronglyContinuousSemigroup.realOperator_def,
      heatSemigroup_toStronglyContinuousSemigroup_def,
      StronglyContinuousSemigroup.similar_apply_apply]
    rfl
  rw [← hs]
  refine hsum_map.congr_fun fun n ↦ ?_
  rw [LinearIsometryEquiv.coe_coe'', LinearIsometryEquiv.map_smul,
    LinearIsometryEquiv.map_smul]
  have hsn : lpIooEquivBox.symm (boxSineBasis0Pi n) = sineBasis n := by
    rw [boxSineBasis0Pi, HilbertBasis.mapₗᵢ_apply, lpIooEquivBox.symm_apply_apply]
  have hrepr : boxSineBasis0Pi.repr (lpIooEquivBox x) n = ⟪sineBasis n, x⟫_ℝ := by
    rw [boxSineBasis0Pi, HilbertBasis.repr_mapₗᵢ, LinearIsometryEquiv.trans_apply,
      lpIooEquivBox.symm_apply_apply, sineBasis.repr_apply_apply]
  have hexp : -(((n + 1 : ℕ) : ℝ) ^ 2 * (t.toNNReal : ℝ)) =
      -(((n + 1 : ℕ) : ℝ) ^ 2) * t := by
    rw [Real.coe_toNNReal t ht]
    ring
  rw [hsn, hrepr, hexp]

/-- Spectral series expansion
$S(t)x = \sum_{n=0}^\infty e^{-(n+1)^2 t} \langle \phi_n, x \rangle \phi_n$ for `0 ≤ t`. -/
theorem heatSemigroup_apply_eq_tsum {t : ℝ} (ht : 0 ≤ t) (x : HeatState) :
    heatSemigroup.toStronglyContinuousSemigroup.realOperator t x =
      ∑' n : ℕ, Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2) * t) • ⟪sineBasis n, x⟫_ℝ • sineBasis n :=
  (hasSum_heatSemigroup ht x).tsum_eq.symm

private lemma inner_sineBasis_heatSemigroup {t : ℝ} (ht : 0 ≤ t) (x : HeatState) (k : ℕ) :
    ⟪sineBasis k, heatSemigroup.toStronglyContinuousSemigroup.realOperator t x⟫_ℝ =
      Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2) * t) * ⟪sineBasis k, x⟫_ℝ := by
  have hsum := (hasSum_heatSemigroup ht x).mapL (innerSL ℝ (sineBasis k))
  have hite :
      HasSum (fun n : ℕ ↦
          if k = n then Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2) * t) * ⟪sineBasis k, x⟫_ℝ else 0)
        (Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2) * t) * ⟪sineBasis k, x⟫_ℝ) :=
    hasSum_ite_eq' k _
  have hcongr :
      (fun n : ℕ ↦
        (innerSL ℝ (sineBasis k))
          (Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2) * t) • ⟪sineBasis n, x⟫_ℝ • sineBasis n)) =
      fun n : ℕ ↦
        if k = n then Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2) * t) * ⟪sineBasis k, x⟫_ℝ else 0 := by
    ext n
    simp only [innerSL_apply_apply, inner_smul_right,
      orthonormal_iff_ite.1 sineBasis.orthonormal k n]
    split_ifs with hkn
    · subst hkn; ring
    · simp
  rw [hcongr] at hsum
  simpa [innerSL_apply_apply] using hsum.unique hite

/-- Symmetry $\langle S(t) x, y \rangle = \langle x, S(t) y \rangle$ of `heatSemigroup` for all
real `t`. -/
theorem inner_heatSemigroup_left (t : ℝ) (x y : HeatState) :
    ⟪heatSemigroup.toStronglyContinuousSemigroup.realOperator t x, y⟫_ℝ =
      ⟪x, heatSemigroup.toStronglyContinuousSemigroup.realOperator t y⟫_ℝ := by
  rcases le_total t 0 with ht | ht
  · simp [StronglyContinuousSemigroup.realOperator_of_nonpos_apply _ ht]
  · have h1 := (hasSum_heatSemigroup ht x).mapL (innerSL ℝ y)
    have h2 := (hasSum_heatSemigroup ht y).mapL (innerSL ℝ x)
    have hcongr :
        (fun n : ℕ ↦ (innerSL ℝ y)
          (Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2) * t) • ⟪sineBasis n, x⟫_ℝ • sineBasis n)) =
        fun n : ℕ ↦ (innerSL ℝ x)
          (Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2) * t) • ⟪sineBasis n, y⟫_ℝ • sineBasis n) := by
      ext n
      simp only [innerSL_apply_apply, inner_smul_right]
      rw [real_inner_comm y (sineBasis n), real_inner_comm x (sineBasis n)]
      ring
    rw [hcongr] at h1
    simpa [innerSL_apply_apply, real_inner_comm y] using h1.unique h2

/-- Self-adjointness $S(t)^* = S(t)$ of `heatSemigroup` for all real `t`. -/
theorem heatSemigroup_adjoint (t : ℝ) :
    (heatSemigroup.toStronglyContinuousSemigroup.realOperator t).adjoint =
      heatSemigroup.toStronglyContinuousSemigroup.realOperator t :=
  ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y ↦ inner_heatSemigroup_left t x y).symm

/-- Pointwise exponential decay estimate $\|S(t)x\|_{L^2} \le e^{-t} \|x\|_{L^2}$ for `0 ≤ t`. -/
theorem norm_heatSemigroup_apply_le {t : ℝ} (ht : 0 ≤ t) (x : HeatState) :
    ‖heatSemigroup.toStronglyContinuousSemigroup.realOperator t x‖ ≤ Real.exp (-t) * ‖x‖ := by
  calc ‖heatSemigroup.toStronglyContinuousSemigroup.realOperator t x‖
      = ‖sineBasis.repr (heatSemigroup.toStronglyContinuousSemigroup.realOperator t x)‖ :=
        (sineBasis.repr.norm_map _).symm
    _ ≤ ‖Real.exp (-t) • sineBasis.repr x‖ := lp.norm_mono two_ne_zero fun k ↦ by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, sineBasis.repr_apply_apply,
          inner_sineBasis_heatSemigroup ht x k, Real.norm_eq_abs, abs_mul,
          abs_of_pos (Real.exp_pos _)]
        have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
          have hk : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
          nlinarith
        have hexp : Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2) * t) ≤ Real.exp (-t) :=
          Real.exp_le_exp.mpr (by nlinarith)
        exact mul_le_mul_of_nonneg_right hexp (abs_nonneg _)
    _ = Real.exp (-t) * ‖x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), sineBasis.repr.norm_map]

/-- Operator-norm exponential decay estimate $\|S(t)\| \le e^{-t}$ for `0 ≤ t`. -/
theorem norm_heatSemigroup_le {t : ℝ} (ht : 0 ≤ t) :
    ‖heatSemigroup.toStronglyContinuousSemigroup.realOperator t‖ ≤ Real.exp (-t) :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos (-t)).le fun x ↦
    norm_heatSemigroup_apply_le ht x

/-! ### Control region and bounded control operator $B_\theta u = \mathbf{1}_\theta u$ -/

/-- A valid interior control region $\theta \subseteq [0, \pi]$: nonempty and open in the
subspace topology of $[0, \pi]$. -/
@[expose] def IsControlRegion (θ : Set ℝ) : Prop :=
  θ ⊆ Set.Icc 0 Real.pi ∧ θ.Nonempty ∧
    IsOpen ((Subtype.val : Set.Icc (0 : ℝ) Real.pi → ℝ) ⁻¹' θ)

/-- Definitional characterization of `IsControlRegion`. -/
theorem isControlRegion_def (θ : Set ℝ) :
    IsControlRegion θ ↔
      θ ⊆ Set.Icc 0 Real.pi ∧ θ.Nonempty ∧
        IsOpen ((Subtype.val : Set.Icc (0 : ℝ) Real.pi → ℝ) ⁻¹' θ) := Iff.rfl

/-- Every control region $\theta \subseteq [0, \pi]$ is a measurable subset of $\mathbb{R}$. -/
theorem IsControlRegion.measurableSet {θ : Set ℝ} (hθ : IsControlRegion θ) : MeasurableSet θ := by
  rcases isOpen_induced_iff.mp hθ.2.2 with ⟨U, hU, hpre⟩
  have hU_eq : θ = U ∩ Set.Icc 0 Real.pi := by
    ext x
    constructor
    · intro hx
      have hxIcc : x ∈ Set.Icc 0 Real.pi := hθ.1 hx
      have hx' : (⟨x, hxIcc⟩ : Set.Icc (0 : ℝ) Real.pi) ∈ Subtype.val ⁻¹' U := by
        rw [hpre]; exact hx
      exact ⟨hx', hxIcc⟩
    · rintro ⟨hxU, hxIcc⟩
      have hx' : (⟨x, hxIcc⟩ : Set.Icc (0 : ℝ) Real.pi) ∈ Subtype.val ⁻¹' θ := by
        rw [← hpre]; exact hxU
      exact hx'
  rw [hU_eq]
  exact hU.measurableSet.inter measurableSet_Icc

/-- The distributed interior control operator $B_\theta : L^2(0, \pi) \to_L L^2(0, \pi)$ acting
by pointwise multiplication with $\mathbf{1}_\theta$. -/
def controlOp (θ : Set ℝ) (hθ : MeasurableSet θ) : HeatState →L[ℝ] HeatState :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ((Lp.memLp f).indicator hθ.nullMeasurableSet).toLp (θ.indicator f)
      map_add' := fun f g ↦ by
        refine Lp.ext ?_
        filter_upwards
          [((Lp.memLp (f + g)).indicator hθ.nullMeasurableSet).coeFn_toLp,
            Lp.coeFn_add ((Lp.memLp f).indicator hθ.nullMeasurableSet |>.toLp (θ.indicator f))
              ((Lp.memLp g).indicator hθ.nullMeasurableSet |>.toLp (θ.indicator g)),
            ((Lp.memLp f).indicator hθ.nullMeasurableSet).coeFn_toLp,
            ((Lp.memLp g).indicator hθ.nullMeasurableSet).coeFn_toLp,
            Lp.coeFn_add f g] with x hfg hsum hf hg hadd
        rw [hfg, hsum, Pi.add_apply, hf, hg]
        by_cases hx : x ∈ θ
        · simp only [Set.indicator_of_mem hx, hadd, Pi.add_apply]
        · simp only [Set.indicator_of_notMem hx, add_zero]
      map_smul' := fun c f ↦ by
        refine Lp.ext ?_
        filter_upwards
          [((Lp.memLp (c • f)).indicator hθ.nullMeasurableSet).coeFn_toLp,
            Lp.coeFn_smul c ((Lp.memLp f).indicator hθ.nullMeasurableSet |>.toLp (θ.indicator f)),
            ((Lp.memLp f).indicator hθ.nullMeasurableSet).coeFn_toLp,
            Lp.coeFn_smul c f] with x hcf hsmul hf hsf
        rw [RingHom.id_apply, hcf, hsmul, Pi.smul_apply, hf]
        by_cases hx : x ∈ θ
        · simp only [Set.indicator_of_mem hx, hsf, Pi.smul_apply]
        · simp only [Set.indicator_of_notMem hx, smul_zero] }
    1
    (fun f ↦ by
      rw [one_mul]
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [((Lp.memLp f).indicator hθ.nullMeasurableSet).coeFn_toLp] with x hx
      change ‖((Lp.memLp f).indicator hθ.nullMeasurableSet).toLp (θ.indicator f) x‖ ≤ ‖f x‖
      rw [hx]
      by_cases hxθ : x ∈ θ <;> simp [hxθ])

/-- Almost-everywhere action of `controlOp θ hθ` as multiplication by $\mathbf{1}_\theta$. -/
theorem controlOp_ae_eq (θ : Set ℝ) (hθ : MeasurableSet θ) (f : HeatState) :
    ⇑(controlOp θ hθ f) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi)]
      θ.indicator f :=
  ((Lp.memLp f).indicator hθ.nullMeasurableSet).coeFn_toLp

/-- Operator norm bound $\|B_\theta\| \le 1$. -/
theorem norm_controlOp_le (θ : Set ℝ) (hθ : MeasurableSet θ) : ‖controlOp θ hθ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Self-adjointness $B_\theta^* = B_\theta$ of the interior control operator on $L^2(0, \pi)$. -/
theorem controlOp_adjoint (θ : Set ℝ) (hθ : MeasurableSet θ) :
    (controlOp θ hθ).adjoint = controlOp θ hθ := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun f g ↦ ?_).symm
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [controlOp_ae_eq θ hθ f, controlOp_ae_eq θ hθ g] with x hf hg
  rw [hf, hg, RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial]
  by_cases hx : x ∈ θ <;> simp [hx]

/-- Every Dirichlet sine basis vector has nonzero image under $B_\theta$ whenever $\theta$ is a
valid control region. -/
theorem controlOp_sineBasis_ne_zero {θ : Set ℝ} (hθ : IsControlRegion θ) (n : ℕ) :
    controlOp θ hθ.measurableSet (sineBasis n) ≠ 0 := by
  rcases isOpen_induced_iff.mp hθ.2.2 with ⟨U, hU, hpre⟩
  have hU_eq : θ = U ∩ Set.Icc 0 Real.pi := by
    ext x
    constructor
    · intro hx
      have hxIcc : x ∈ Set.Icc 0 Real.pi := hθ.1 hx
      have hx' : (⟨x, hxIcc⟩ : Set.Icc (0 : ℝ) Real.pi) ∈ Subtype.val ⁻¹' U := by
        rw [hpre]; exact hx
      exact ⟨hx', hxIcc⟩
    · rintro ⟨hxU, hxIcc⟩
      have hx' : (⟨x, hxIcc⟩ : Set.Icc (0 : ℝ) Real.pi) ∈ Subtype.val ⁻¹' θ := by
        rw [← hpre]; exact hxU
      exact hx'
  obtain ⟨x₀, hx₀⟩ := hθ.2.1
  have hx₀U : x₀ ∈ U := (hU_eq ▸ hx₀).1
  have hx₀Icc : x₀ ∈ Set.Icc 0 Real.pi := hθ.1 hx₀
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU x₀ hx₀U
  have hnonempty_Ioo : (U ∩ Set.Ioo 0 Real.pi).Nonempty := by
    by_cases hx₀0 : x₀ = 0
    · refine ⟨min (r / 2) (Real.pi / 2), hr_sub ?_, ?_⟩
      · rw [Metric.mem_ball, hx₀0, Real.dist_eq, sub_zero,
          abs_of_pos (lt_min (half_pos hr_pos) (half_pos Real.pi_pos))]
        exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
      · exact ⟨lt_min (half_pos hr_pos) (half_pos Real.pi_pos),
          (min_le_right _ _).trans_lt (half_lt_self Real.pi_pos)⟩
    · by_cases hx₀pi : x₀ = Real.pi
      · refine ⟨Real.pi - min (r / 2) (Real.pi / 2), hr_sub ?_, ?_⟩
        · rw [Metric.mem_ball, hx₀pi, Real.dist_eq, sub_sub_cancel_left, abs_neg,
            abs_of_pos (lt_min (half_pos hr_pos) (half_pos Real.pi_pos))]
          exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
        · exact ⟨sub_pos.mpr ((min_le_right _ _).trans_lt (half_lt_self Real.pi_pos)),
            sub_lt_self _ (lt_min (half_pos hr_pos) (half_pos Real.pi_pos))⟩
      · exact ⟨x₀, hx₀U, lt_of_le_of_ne hx₀Icc.1 (Ne.symm hx₀0), lt_of_le_of_ne hx₀Icc.2 hx₀pi⟩
  obtain ⟨y₀, hy₀U, hy₀Ioo⟩ := hnonempty_Ioo
  have hopen : IsOpen (U ∩ Set.Ioo 0 Real.pi) := hU.inter isOpen_Ioo
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen y₀ ⟨hy₀U, hy₀Ioo⟩
  let a : ℝ := y₀ - δ / 2
  let b : ℝ := y₀ + δ / 2
  have hab : a < b := by dsimp [a, b]; linarith
  have hIoo_sub : Set.Ioo a b ⊆ U ∩ Set.Ioo 0 Real.pi := fun y hy ↦ hδ_sub <| by
    dsimp only [a, b] at hy
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]
  have hIoo_sub_θ : Set.Ioo a b ⊆ θ := fun y hy ↦ by
    have := hIoo_sub hy
    rw [hU_eq]
    exact ⟨this.1, Set.Ioo_subset_Icc_self this.2⟩
  have hIoo_sub_0pi : Set.Ioo a b ⊆ Set.Ioo 0 Real.pi := fun y hy ↦ (hIoo_sub hy).2
  let g : ℝ → ℝ := fun x ↦ (Real.sqrt (2 / Real.pi) * Real.sin (((n + 1 : ℕ) : ℝ) * x)) ^ 2
  have hg_cont : Continuous g := by fun_prop
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x ↦ sq_nonneg _
  have hpos_pt : ∃ z ∈ Set.Ioo a b, 0 < g z := by
    by_contra hnone
    push Not at hnone
    have hsin0 : ∀ z ∈ Set.Ioo a b, Real.sin (((n + 1 : ℕ) : ℝ) * z) = 0 := fun z hz ↦ by
      have hgz0 : g z = 0 := le_antisymm (hnone z hz) (hg_nonneg z)
      have hmul0 : Real.sqrt (2 / Real.pi) * Real.sin (((n + 1 : ℕ) : ℝ) * z) = 0 :=
        sq_eq_zero_iff.mp hgz0
      exact (mul_eq_zero.mp hmul0).resolve_left
        (Real.sqrt_pos.mpr (div_pos two_pos Real.pi_pos)).ne'
    have hderiv0 : ∀ z ∈ Set.Ioo a b,
        deriv (fun t : ℝ ↦ Real.sin (((n + 1 : ℕ) : ℝ) * t)) z = 0 := fun z hz ↦ by
      have h_eq : (fun t : ℝ ↦ Real.sin (((n + 1 : ℕ) : ℝ) * t)) =ᶠ[𝓝 z] fun _ ↦ 0 :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hz) hsin0
      rw [h_eq.deriv_eq, deriv_const]
    have hcos0 := hderiv0 y₀ ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
    have hder : HasDerivAt (fun t : ℝ ↦ Real.sin (((n + 1 : ℕ) : ℝ) * t))
        (Real.cos (((n + 1 : ℕ) : ℝ) * y₀) * ((n + 1 : ℕ) : ℝ)) y₀ := by
      simpa using ((hasDerivAt_id y₀).const_mul ((n + 1 : ℕ) : ℝ)).sin
    rw [hder.deriv, mul_eq_zero] at hcos0
    have hcos_eq0 : Real.cos (((n + 1 : ℕ) : ℝ) * y₀) = 0 :=
      hcos0.resolve_right (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
    have hsin_eq0 : Real.sin (((n + 1 : ℕ) : ℝ) * y₀) = 0 :=
      hsin0 y₀ ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
    have h1 := Real.sin_sq_add_cos_sq (((n + 1 : ℕ) : ℝ) * y₀)
    rw [hsin_eq0, hcos_eq0] at h1
    norm_num at h1
  obtain ⟨z, hz, hgz_pos⟩ := hpos_pt
  have hint_pos : 0 < ∫ x in Set.Ioo a b, g x := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
    exact intervalIntegral.integral_pos hab hg_cont.continuousOn
      (fun x _ ↦ hg_nonneg x) ⟨z, Set.Ioo_subset_Icc_self hz, hgz_pos⟩
  intro hzero
  have hint_zero : ∫ x in Set.Ioo a b, g x = 0 := by
    have h_ae : (fun x ↦ g x) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a b)] fun _ ↦ 0 := by
      have hcoe0 : ⇑(0 : HeatState) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi)]
          fun _ ↦ 0 := Lp.coeFn_zero ℝ 2 _
      have hae_ctrl :=
        ae_restrict_of_ae_restrict_of_subset hIoo_sub_0pi
          (controlOp_ae_eq θ hθ.measurableSet (sineBasis n))
      have hae_sin := ae_restrict_of_ae_restrict_of_subset hIoo_sub_0pi (sineBasis_ae_eq n)
      have hae_z := ae_restrict_of_ae_restrict_of_subset hIoo_sub_0pi hcoe0
      filter_upwards [hae_ctrl, hae_sin, hae_z, ae_restrict_mem measurableSet_Ioo]
        with x hc hs hz' hxab
      rw [hzero, hz', Set.indicator_of_mem (hIoo_sub_θ hxab), hs] at hc
      dsimp only [g]
      rw [← hc]
      norm_num
    rw [integral_congr_ae h_ae, integral_zero]
  exact hint_pos.ne' hint_zero

end Papers.arxiv_2008_02094

end
