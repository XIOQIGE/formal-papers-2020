module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sanket S. Kalamkar, François Baccelli, Fuad M. Abinader Jr., Andrea S. Marcano Fani, and
Luis G. Uzeda Garcia, "Beam Management in 5G: A Stochastic Geometry Analysis",
arXiv:2012.03181 (v1), https://arxiv.org/abs/2012.03181. Original paper copyright (c) 2020 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2012_03181.BeamReselection

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Theorem 2: Planar Poisson Point Process Derivation of Beam Reselection Intensity

This module formalizes the stochastic-geometry proof of **Theorem 2**
(Section IV-B and Appendix B) of Kalamkar, Baccelli, Abinader, Marcano Fani,
and Uzeda Garcia, *Beam Management in 5G: A Stochastic Geometry Analysis* (`arXiv:2012.03181v1`),
directly from a homogeneous planar Poisson point process
`N : Ω → Measure (EuclideanSpace ℝ (Fin 2))` of intensity `rate • volume` via the Campbell–Mecke
theorem (`lintegral_mecke_of_isPoissonRandomMeasure`), using standard Lean axioms.

1. **Crossing geometry & Palm Voronoi void probability**: for $z = (x, y) \in \mathbb{R}^2$ and
   $\sin\theta \ne 0$, $\omega(z) = (x + y / \tan\theta, 0)$ satisfies
   $\|\omega(z) - z\| = |y| / |\sin\theta|$ and
   $\mathbb{P}_z(\omega(z) \in V_\Phi(z)) = \exp(-\lambda\pi y^2 / \sin^2\theta)$.
2. **Single-boundary count & Campbell–Mecke**: joint measurability of crossing Voronoi membership,
   Equation (29), strip integration $\mathbb{E}[\Psi_\theta([0, \ell])] =
   \ell\sqrt{\lambda}\,|\sin\theta|$, and uniform angle average $\frac{2\sqrt{\lambda}}{\pi}\ell$.
3. **Multi-beam superposition & Theorem 2**: superimposing $2^{n-1}$ boundaries ($n \ge 1$) yields
   $\mu_{\mathrm{s,b}}(n) = \frac{2^n\sqrt{\lambda}}{\pi}$,
   $\mu_{\mathrm{t,b}}(n) = \frac{2^n\sqrt{\lambda}}{\pi} v$, and a planar PPP witness.
-/

public section

noncomputable section

namespace Papers.arxiv_2012_03181

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology BigOperators

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

/-! ### Section 1: Crossing Point Geometry and Generalized Palm Voronoi Probability -/

/-- Beam boundary crossing point $\omega(z) = (x + y / \tan\theta, 0) \in \mathbb{R}^2$ on the
$x$-axis corresponding to a BS at $z = (x, y) \in \mathbb{R}^2$ and beam boundary angle `theta`. -/
def beamCrossingPoint (z : EuclideanSpace ℝ (Fin 2)) (theta : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![beamBoundaryCrossingX (z 0) (z 1) theta, 0]

/-- Defining equation for `beamCrossingPoint`. -/
theorem beamCrossingPoint_def (z : EuclideanSpace ℝ (Fin 2)) (theta : ℝ) :
    beamCrossingPoint z theta = WithLp.toLp 2 ![beamBoundaryCrossingX (z 0) (z 1) theta, 0] :=
  (rfl)

/-- The first coordinate of `beamCrossingPoint z theta` equals
`beamBoundaryCrossingX (z 0) (z 1) theta`. -/
@[simp, grind =]
theorem beamCrossingPoint_zero (z : EuclideanSpace ℝ (Fin 2)) (theta : ℝ) :
    beamCrossingPoint z theta 0 = beamBoundaryCrossingX (z 0) (z 1) theta := by
  rw [beamCrossingPoint_def]
  rfl

/-- The second coordinate of `beamCrossingPoint z theta` is `0` (it lies on the $x$-axis). -/
@[simp, grind =]
theorem beamCrossingPoint_one (z : EuclideanSpace ℝ (Fin 2)) (theta : ℝ) :
    beamCrossingPoint z theta 1 = 0 := by
  rw [beamCrossingPoint_def]
  rfl

/-- For any fixed beam boundary angle `theta`, the crossing map $z \mapsto \omega(z)$ is continuous
on $\mathbb{R}^2$. -/
theorem continuous_beamCrossingPoint (theta : ℝ) :
    Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ beamCrossingPoint z theta) := by
  have hcoord : Continuous (fun z : R2 ↦ ![beamBoundaryCrossingX (z 0) (z 1) theta, 0]) := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, beamBoundaryCrossingX_def]
      exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).add
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).div_const (Real.tan theta))
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact continuous_const
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp hcoord

/-- Euclidean distance from the beam boundary crossing point $\omega(z)$ on the $x$-axis to the BS
at $z = (x, y)$: for any angle `theta` with $\sin\theta \ne 0$,
$$\|\omega(z) - z\| = \frac{|z_1|}{|\sin\theta|}.$$ -/
theorem dist_beamCrossingPoint_eq (z : EuclideanSpace ℝ (Fin 2)) {theta : ℝ}
    (hsin : Real.sin theta ≠ 0) :
    dist (beamCrossingPoint z theta) z = |z 1| / |Real.sin theta| := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, PiLp.sub_apply, beamCrossingPoint_zero, beamCrossingPoint_one,
    Real.norm_eq_abs, sq_abs, zero_sub, neg_sq]
  rw [beamBoundaryCrossingDistSq_eq_sub_sq_add_sq,
    beamBoundaryCrossingDistSq_eq_div_sin_sq (z 1) hsin,
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs]

/-- The Palm Voronoi crossing probability equals the nearest-BS distance survival probability at
the nonnegative radius $|y| / |\sin\theta|$. -/
theorem palmVoronoiCrossingProb_eq_nearestBSDistSurvival_abs (lam y theta : ℝ) :
    palmVoronoiCrossingProb lam y theta =
      nearestBSDistSurvival lam (|y| / |Real.sin theta|) := by
  rw [palmVoronoiCrossingProb_def, nearestBSDistSurvival_def, div_pow, sq_abs, sq_abs]
  congr 1
  ring

/-- **Generalized Palm Voronoi crossing probability in `ℝ≥0∞`.** For a homogeneous planar Poisson
random measure `N` of intensity `rate • volume`, a BS location `z`, and any angle `theta` with
$\sin\theta \ne 0$, the Palm probability that `beamCrossingPoint z theta` lies in the Voronoi cell
of `z` equals `ENNReal.ofReal (palmVoronoiCrossingProb (rate : ℝ) (z 1) theta)`. -/
theorem palmVoronoiCell_beamCrossingPoint_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N
      ((rate : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin 2)))))
    (z : EuclideanSpace ℝ (Fin 2)) {theta : ℝ} (hsin : Real.sin theta ≠ 0) :
    P {ω | beamCrossingPoint z theta ∈
        Metric.voronoiCell (N ω + Measure.dirac z).support z} =
      ENNReal.ofReal (palmVoronoiCrossingProb (rate : ℝ) (z 1) theta) := by
  let w : R2 := beamCrossingPoint z theta
  have hset : {ω | w ∈ Metric.voronoiCell (N ω + Measure.dirac z).support z} =
      {ω | N ω (Metric.ball w (dist w z)) = 0} := by
    ext ω
    exact mem_voronoiCell_support_add_dirac_self_iff (N ω) z w
  have hball : volume (Metric.ball w (dist w z)) = ENNReal.ofReal (Real.pi * dist w z ^ 2) := by
    rw [EuclideanSpace.volume_ball, Fintype.card_fin, show ((2 : ℕ) : ℝ) = 2 by norm_num,
      show (Real.sqrt Real.pi) ^ 2 / Real.Gamma ((2 : ℝ) / 2 + 1) = Real.pi by
        rw [Real.sq_sqrt Real.pi_pos.le, show (2 : ℝ) / 2 + 1 = (1 : ℕ) + 1 by norm_num,
          Real.Gamma_nat_eq_factorial]
        simp,
      ← ENNReal.ofReal_pow dist_nonneg, ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
  rw [hset, voidProb_eq_expNeg hN Metric.isOpen_ball.measurableSet, smul_apply, smul_eq_mul,
    hball, show (rate : ℝ≥0∞) = ENNReal.ofReal (rate : ℝ) from ENNReal.ofReal_coe_nnreal.symm,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg rate),
    ENNReal.ofReal_eq_coe_nnreal (by positivity : 0 ≤ (rate : ℝ) * (Real.pi * dist w z ^ 2)),
    ENNReal.expNeg_coe]
  change ENNReal.ofReal (Real.exp (-((rate : ℝ) * (Real.pi * dist w z ^ 2)))) =
    ENNReal.ofReal (palmVoronoiCrossingProb (rate : ℝ) (z 1) theta)
  rw [dist_beamCrossingPoint_eq z hsin, div_pow, sq_abs, sq_abs, palmVoronoiCrossingProb_def]
  congr 2
  ring

/-- **Generalized Palm Voronoi crossing probability in `ℝ`.** For any angle `theta` with
$\sin\theta \ne 0$, the real-valued Palm probability that `beamCrossingPoint z theta` belongs to
the Voronoi cell of `z` equals `palmVoronoiCrossingProb (rate : ℝ) (z 1) theta`. -/
theorem toReal_palmVoronoiCell_beamCrossingPoint_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N
      ((rate : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin 2)))))
    (z : EuclideanSpace ℝ (Fin 2)) {theta : ℝ} (hsin : Real.sin theta ≠ 0) :
    (P {ω | beamCrossingPoint z theta ∈
        Metric.voronoiCell (N ω + Measure.dirac z).support z}).toReal =
      palmVoronoiCrossingProb (rate : ℝ) (z 1) theta := by
  rw [palmVoronoiCell_beamCrossingPoint_eq hN z hsin,
    ENNReal.toReal_ofReal (palmVoronoiCrossingProb_pos _ _ _).le]

/-! ### Section 2: Joint Measurability of Crossing Voronoi Membership -/

/-- Joint measurability of the crossing Voronoi membership event
$\{(z, \mu) \in \mathbb{R}^2 \times \mathcal{M}(\mathbb{R}^2) :
  \omega(z) \in V_{\mathrm{supp}(\mu)}(z)\}$. -/
theorem measurableSet_beamCrossing_mem_voronoiCell_prod (theta : ℝ) :
    MeasurableSet {p : EuclideanSpace ℝ (Fin 2) × Measure (EuclideanSpace ℝ (Fin 2)) |
      beamCrossingPoint p.1 theta ∈ Metric.voronoiCell p.2.support p.1} := by
  let d := TopologicalSpace.denseSeq R2
  let q : ℕ → ℝ := fun m ↦ ((m + 1 : ℕ) : ℝ)⁻¹
  let w : R2 → R2 := fun z ↦ beamCrossingPoint z theta
  have hw : Continuous w := continuous_beamCrossingPoint theta
  rw [show {p : R2 × Measure R2 | w p.1 ∈ Metric.voronoiCell p.2.support p.1} =
      ⋂ (n : ℕ) (m : ℕ), ({p : R2 × Measure R2 | dist (w p.1) (d n) + q m < dist (w p.1) p.1}ᶜ ∪
        {p : R2 × Measure R2 | p.2 (Metric.ball (d n) (q m)) = 0}) from by
    ext ⟨z, μ⟩
    simp only [mem_iInter, mem_union, mem_compl_iff, mem_ofPred_eq, ← imp_iff_not_or,
      mem_voronoiCell_support_iff]
    refine ⟨fun h0 n m hlt ↦ measure_mono_null (fun u hu ↦ by
      rw [Metric.mem_ball] at hu ⊢
      linarith [dist_triangle u (d n) (w z), dist_comm (d n) (w z)]) h0,
      fun hall ↦ measure_mono_null
        (t := ⋃ (n : ℕ) (m : ℕ) (_ : dist (w z) (d n) + q m < dist (w z) z),
          Metric.ball (d n) (q m))
        (fun u hu ↦ by
          rw [Metric.mem_ball] at hu
          obtain ⟨m, hm⟩ :=
            exists_nat_one_div_lt (show 0 < (dist (w z) z - dist u (w z)) / 3 by linarith)
          have hqm : q m < (dist (w z) z - dist u (w z)) / 3 := by simpa [q, one_div] using hm
          obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq R2).exists_dist_lt u
            (by positivity : 0 < q m)
          exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨m, mem_iUnion.mpr
            ⟨by linarith [dist_triangle (w z) u (d n), dist_comm (w z) u, dist_comm u (d n)],
             by simpa [Metric.mem_ball, dist_comm] using hn⟩⟩⟩)
        (measure_iUnion_null_iff.mpr fun n ↦ measure_iUnion_null_iff.mpr fun m ↦
          measure_iUnion_null_iff.mpr fun hlt ↦ hall n m hlt)⟩]
  exact MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun m ↦
    (MeasurableSet.compl <| measurableSet_lt
      (((hw.dist continuous_const).measurable.comp measurable_fst).add measurable_const)
      ((hw.dist continuous_id).measurable.comp measurable_fst)).union
    (((Measure.measurable_coe Metric.isOpen_ball.measurableSet).comp measurable_snd)
      (measurableSet_singleton 0))

/-! ### Section 3: Single-Boundary Beam-Reselection Point Process and Campbell–Mecke Formula -/

private abbrev finInd {X : Type*} [MeasurableSpace X] (B : Set X) (f : Measure X → ℝ≥0∞) :
    Measure X → ℝ≥0∞ :=
  ({μ : Measure X | μ B < ∞}).indicator f

private theorem measurable_finInd_lintegral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {B : Set X} (hB : MeasurableSet B) {h : X × Y → ℝ≥0∞} (hh : Measurable h) :
    Measurable fun p : Measure X × Y ↦ finInd B (fun ν ↦ ∫⁻ x in B, h (x, p.2) ∂ν) p.1 := by
  let S : ℕ → Set (Measure X × Y) := fun k ↦ {p | (k : ℝ≥0∞) ≤ p.1 B ∧ p.1 B < (k : ℝ≥0∞) + 1}
  let κk : ℕ → Kernel (Measure X × Y) X := fun k ↦
    { toFun := fun p ↦ if p ∈ S k then p.1.restrict B else 0
      measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦ by
        rw [show (fun p : Measure X × Y ↦ (if p ∈ S k then p.1.restrict B else 0) s) =
            (S k).indicator (fun p ↦ p.1 (s ∩ B)) from funext fun p ↦ by
          split_ifs with hp
          · rw [indicator_of_mem hp, Measure.restrict_apply hs]
          · rw [indicator_of_notMem hp]; rfl]
        exact ((Measure.measurable_coe (hs.inter hB)).comp measurable_fst).indicator <|
          (((Measure.measurable_coe hB).comp measurable_fst) measurableSet_Ici).inter
            (((Measure.measurable_coe hB).comp measurable_fst) measurableSet_Iio) }
  have : ∀ k, IsFiniteKernel (κk k) := fun k ↦
    ⟨(k : ℝ≥0∞) + 1, ENNReal.add_lt_top.mpr ⟨ENNReal.natCast_lt_top k, ENNReal.one_lt_top⟩,
      fun p ↦ by
        change (if p ∈ S k then p.1.restrict B else 0) univ ≤ _
        split_ifs with hp
        · simpa [Measure.restrict_apply_univ] using hp.2.le
        · simp⟩
  have hκ : ∀ p : Measure X × Y, Kernel.sum κk p = if p.1 B < ∞ then p.1.restrict B else 0 := by
    intro p; ext s hs; rw [Kernel.sum_apply, Measure.sum_apply _ hs]
    by_cases hlt : p.1 B < ∞
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
      let k₀ : ℕ := ⌊(p.1 B).toReal⌋₊
      have hk₀ : p ∈ S k₀ := by
        change (k₀ : ℝ≥0∞) ≤ p.1 B ∧ p.1 B < (k₀ : ℝ≥0∞) + 1
        rw [← ENNReal.ofReal_toReal hlt.ne, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add (Nat.cast_nonneg k₀) zero_le_one]
        exact ⟨ENNReal.ofReal_le_ofReal (Nat.floor_le ENNReal.toReal_nonneg),
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (Nat.lt_floor_add_one _)⟩
      rw [tsum_eq_single k₀]
      · dsimp [κk]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hk₀ h]
      · intro k hne; dsimp [κk]; rw [ite_eq_right_iff.mpr ?_]; · rfl
        rintro ⟨h1, h2⟩
        have : k < k₀ + 1 := by exact_mod_cast lt_of_le_of_lt h1 hk₀.2
        have : k₀ < k + 1 := by exact_mod_cast lt_of_le_of_lt hk₀.1 h2
        omega
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt]
      simp [κk, S, top_unique (not_lt.mp hlt)]
  convert Measurable.lintegral_kernel_prod_left' (κ := Kernel.sum κk)
    (hh.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))) using 1
  ext ⟨μ, y⟩; by_cases hμ : μ B < ∞ <;> simp [finInd, hκ (μ, y), hμ]

private theorem aemeasurable_lintegral_self {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X} [SigmaFinite Λ]
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N Λ)
    {g : X × Measure X → ℝ≥0∞} (hg : Measurable g) :
    AEMeasurable (fun ω ↦ ∫⁻ x, g (x, N ω) ∂N ω) P := by
  let B := disjointed (spanningSets Λ)
  have hBm : ∀ k, MeasurableSet (B k) := MeasurableSet.disjointed (measurableSet_spanningSets Λ)
  let F : Measure X → ℝ≥0∞ :=
    fun μ ↦ ∑' k, finInd (B k) (fun ν ↦ ∫⁻ x in B k, g (x, μ) ∂ν) μ
  have hFm : Measurable F := by
    rw [show F = fun μ ↦ ⨆ n : ℕ, ∑ k ∈ Finset.range n,
        finInd (B k) (fun ν ↦ ∫⁻ x in B k, g (x, μ) ∂ν) μ from
      funext fun _ ↦ ENNReal.tsum_eq_iSup_nat]
    exact Measurable.iSup fun _ ↦ Finset.measurable_sum _ fun k _ ↦
      (measurable_finInd_lintegral (hBm k) hg).comp (measurable_id.prodMk measurable_id)
  have hae : ∀ᵐ ω ∂P, ∀ k, N ω (B k) < ∞ :=
    ae_all_iff.mpr fun k ↦ hN.ae_lt_top (hBm k)
      (lt_of_le_of_lt (measure_mono (disjointed_subset _ _)) (measure_spanningSets_lt_top Λ k))
  refine (hFm.comp hN.measurable).aemeasurable.congr (hae.mono fun ω hω ↦ ?_)
  dsimp only [Function.comp_def, F]
  simp_rw [show ∀ k, finInd (B k) (fun ν ↦ ∫⁻ x in B k, g (x, N ω) ∂ν) (N ω) =
      ∫⁻ x in B k, g (x, N ω) ∂N ω from fun k ↦ indicator_of_mem (hω k) _]
  rw [← lintegral_iUnion hBm (disjoint_disjointed _), iUnion_disjointed, iUnion_spanningSets,
    Measure.restrict_univ]

private theorem measurable_crossing_indicator (ell theta : ℝ) :
    Measurable fun p : R2 × Measure R2 ↦
      ({p : R2 × Measure R2 | beamCrossingPoint p.1 theta ∈ Metric.voronoiCell p.2.support p.1 ∧
          beamBoundaryCrossingX (p.1 0) (p.1 1) theta ∈ Icc 0 ell}).indicator
        (1 : R2 × Measure R2 → ℝ≥0∞) p := by
  have hstrip : MeasurableSet {p : R2 × Measure R2 |
      beamBoundaryCrossingX (p.1 0) (p.1 1) theta ∈ Icc 0 ell} := by
    have hcont : Continuous fun z : R2 ↦ beamBoundaryCrossingX (z 0) (z 1) theta := by
      simpa only [Function.comp_def, beamCrossingPoint_zero] using
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp (continuous_beamCrossingPoint theta)
    exact (hcont.measurable.comp measurable_fst) measurableSet_Icc
  exact measurable_const.indicator
    ((measurableSet_beamCrossing_mem_voronoiCell_prod theta).inter hstrip)

/-- Extended-nonnegative-real count $\Psi_\theta([0, \ell])$ of beam boundary crossings in
$[0, \ell]$ for a single diametral beam boundary at angle `theta` in the planar BS point process
`N`. -/
def singleBoundaryReselectionCount {Ω : Type*} (N : Ω → Measure (EuclideanSpace ℝ (Fin 2)))
    (ell theta : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ z, {z : EuclideanSpace ℝ (Fin 2) |
    beamCrossingPoint z theta ∈ Metric.voronoiCell (N ω).support z ∧
      beamBoundaryCrossingX (z 0) (z 1) theta ∈ Icc 0 ell}.indicator 1 z ∂(N ω)

/-- Defining equation for `singleBoundaryReselectionCount`. -/
theorem singleBoundaryReselectionCount_def {Ω : Type*} (N : Ω → Measure (EuclideanSpace ℝ (Fin 2)))
    (ell theta : ℝ) (ω : Ω) :
    singleBoundaryReselectionCount N ell theta ω =
      ∫⁻ z, {z : EuclideanSpace ℝ (Fin 2) |
        beamCrossingPoint z theta ∈ Metric.voronoiCell (N ω).support z ∧
          beamBoundaryCrossingX (z 0) (z 1) theta ∈ Icc 0 ell}.indicator 1 z ∂(N ω) :=
  (rfl)

/-- Real-valued count of beam boundary crossings in $[0, \ell]$ for a single diametral beam
boundary at angle `theta` in the planar BS point process `N`. -/
def singleBoundaryReselectionCountReal {Ω : Type*} (N : Ω → Measure (EuclideanSpace ℝ (Fin 2)))
    (ell theta : ℝ) (ω : Ω) : ℝ :=
  (singleBoundaryReselectionCount N ell theta ω).toReal

/-- Defining equation for `singleBoundaryReselectionCountReal`. -/
theorem singleBoundaryReselectionCountReal_def {Ω : Type*}
    (N : Ω → Measure (EuclideanSpace ℝ (Fin 2))) (ell theta : ℝ) (ω : Ω) :
    singleBoundaryReselectionCountReal N ell theta ω =
      (singleBoundaryReselectionCount N ell theta ω).toReal :=
  (rfl)

private theorem aemeasurable_singleBoundaryReselectionCount {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure R2} {rate : ℝ≥0}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N ((rate : ℝ≥0∞) • (volume : Measure R2)))
    (ell theta : ℝ) :
    AEMeasurable (singleBoundaryReselectionCount N ell theta) P := by
  refine (aemeasurable_lintegral_self hN (measurable_crossing_indicator ell theta)).congr
    (Eventually.of_forall fun ω ↦ ?_)
  rw [singleBoundaryReselectionCount_def]
  refine lintegral_congr fun z ↦ ?_
  simp only [indicator, mem_ofPred_eq, Pi.one_apply]

/-- **Campbell–Mecke formula (Equation (29), Appendix B).** For a homogeneous planar
Poisson point process `N` of intensity `rate • volume`, the expected number of single-boundary beam
reselections in $[0, \ell]$ at angle `theta` equals the intensity `rate` times the planar integral
over the strip $\{\omega(z) \in [0, \ell]\}$ of the Palm Voronoi crossing probability. -/
theorem lintegral_singleBoundaryReselectionCount_eq_campbell {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N
      ((rate : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin 2)))))
    (ell theta : ℝ) :
    ∫⁻ ω, singleBoundaryReselectionCount N ell theta ω ∂P =
      (rate : ℝ≥0∞) * ∫⁻ z : EuclideanSpace ℝ (Fin 2),
        {z | beamBoundaryCrossingX (z 0) (z 1) theta ∈ Icc 0 ell}.indicator
          (fun z ↦ P {ω | beamCrossingPoint z theta ∈
            Metric.voronoiCell (N ω + Measure.dirac z).support z}) z := by
  let g : R2 × Measure R2 → ℝ≥0∞ :=
    ({p : R2 × Measure R2 | beamCrossingPoint p.1 theta ∈ Metric.voronoiCell p.2.support p.1 ∧
        beamBoundaryCrossingX (p.1 0) (p.1 1) theta ∈ Icc 0 ell}).indicator 1
  have hsingle : ∀ ω, singleBoundaryReselectionCount N ell theta ω = ∫⁻ z, g (z, N ω) ∂N ω := by
    intro ω
    rw [singleBoundaryReselectionCount_def]
    refine lintegral_congr fun z ↦ ?_
    simp only [g, indicator, mem_ofPred_eq, Pi.one_apply]
  simp_rw [hsingle]
  rw [lintegral_mecke_of_isPoissonRandomMeasure hN (measurable_crossing_indicator ell theta),
    lintegral_smul_measure, smul_eq_mul]
  congr 1
  refine lintegral_congr fun z ↦ ?_
  by_cases hz : z ∈ {z : R2 | beamBoundaryCrossingX (z 0) (z 1) theta ∈ Icc 0 ell}
  · rw [indicator_of_mem hz]
    have hz' : beamBoundaryCrossingX (z 0) (z 1) theta ∈ Icc 0 ell := hz
    have hm : MeasurableSet {ω | beamCrossingPoint z theta ∈
        Metric.voronoiCell (N ω + Measure.dirac z).support z} := by
      have heq : {ω | beamCrossingPoint z theta ∈
            Metric.voronoiCell (N ω + Measure.dirac z).support z} =
          {ω | N ω (Metric.ball (beamCrossingPoint z theta)
            (dist (beamCrossingPoint z theta) z)) = 0} := by
        ext ω
        exact mem_voronoiCell_support_add_dirac_self_iff (N ω) z (beamCrossingPoint z theta)
      rw [heq]
      exact ((Measure.measurable_coe Metric.isOpen_ball.measurableSet).comp hN.measurable)
        (measurableSet_singleton 0)
    rw [show (fun ω ↦ g (z, N ω + Measure.dirac z)) =
        {ω | beamCrossingPoint z theta ∈
          Metric.voronoiCell (N ω + Measure.dirac z).support z}.indicator 1 from
      funext fun ω ↦ by
        by_cases hmem : beamCrossingPoint z theta ∈
            Metric.voronoiCell (N ω + Measure.dirac z).support z
        · simp only [g, indicator, mem_ofPred_eq, Pi.one_apply, hmem, hz', and_self, ↓reduceIte]
        · simp only [g, indicator, mem_ofPred_eq, hmem, false_and, ↓reduceIte],
      lintegral_indicator_one hm]
  · rw [indicator_of_notMem hz]
    have hz' : beamBoundaryCrossingX (z 0) (z 1) theta ∉ Icc 0 ell := hz
    have hzero : (fun ω ↦ g (z, N ω + Measure.dirac z)) = fun _ ↦ 0 :=
      funext fun ω ↦ by simp only [g, indicator, mem_ofPred_eq, hz', and_false, ↓reduceIte]
    rw [hzero, lintegral_zero]

/-- **Exact conditional expectation given $\theta$ in `ℝ≥0∞` (Appendix B).** For `0 < rate`,
`0 ≤ ell`, and any angle `theta` with $\sin\theta \ne 0$,
$$\mathbb{E}[\Psi_\theta([0, \ell])] = \ell\sqrt{\lambda}\,|\sin\theta|.$$ -/
theorem lintegral_singleBoundaryReselectionCount_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N
      ((rate : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin 2)))))
    (hrate : 0 < rate) {ell : ℝ} (hell : 0 ≤ ell) {theta : ℝ} (hsin : Real.sin theta ≠ 0) :
    ∫⁻ ω, singleBoundaryReselectionCount N ell theta ω ∂P =
      ENNReal.ofReal (ell * (Real.sqrt (rate : ℝ) * |Real.sin theta|)) := by
  have hr : (0 : ℝ) < (rate : ℝ) := NNReal.coe_pos.mpr hrate
  rw [lintegral_singleBoundaryReselectionCount_eq_campbell hN]
  have hpalm : ∫⁻ z : R2,
      {z | beamBoundaryCrossingX (z 0) (z 1) theta ∈ Icc 0 ell}.indicator
        (fun z ↦ P {ω | beamCrossingPoint z theta ∈
          Metric.voronoiCell (N ω + Measure.dirac z).support z}) z =
      ∫⁻ z : R2, {z | beamBoundaryCrossingX (z 0) (z 1) theta ∈ Icc 0 ell}.indicator
        (fun z ↦ ENNReal.ofReal (palmVoronoiCrossingProb (rate : ℝ) (z 1) theta)) z :=
    lintegral_congr fun z ↦ by
      by_cases hz : z ∈ {z : R2 | beamBoundaryCrossingX (z 0) (z 1) theta ∈ Icc 0 ell}
      · rw [indicator_of_mem hz, indicator_of_mem hz,
          palmVoronoiCell_beamCrossingPoint_eq hN z hsin]
      · rw [indicator_of_notMem hz, indicator_of_notMem hz]
  rw [hpalm]
  let e : R2 ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α := ℝ))
  have he : MeasurePreserving e volume volume :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  let F : ℝ × ℝ → ℝ≥0∞ :=
    {p : ℝ × ℝ | beamBoundaryCrossingX p.1 p.2 theta ∈ Icc 0 ell}.indicator
      (fun p ↦ ENNReal.ofReal (palmVoronoiCrossingProb (rate : ℝ) p.2 theta))
  have hFm : Measurable F := by
    have hset : MeasurableSet {p : ℝ × ℝ | beamBoundaryCrossingX p.1 p.2 theta ∈ Icc 0 ell} := by
      have hcont : Continuous fun p : ℝ × ℝ ↦ beamBoundaryCrossingX p.1 p.2 theta := by
        simp_rw [beamBoundaryCrossingX_def]
        fun_prop
      exact hcont.measurable measurableSet_Icc
    have hval : Measurable fun p : ℝ × ℝ ↦
        ENNReal.ofReal (palmVoronoiCrossingProb (rate : ℝ) p.2 theta) := by
      refine ENNReal.measurable_ofReal.comp ?_
      have hcont : Continuous fun p : ℝ × ℝ ↦ palmVoronoiCrossingProb (rate : ℝ) p.2 theta := by
        simp_rw [palmVoronoiCrossingProb_def]
        fun_prop
      exact hcont.measurable
    exact hval.indicator hset
  have htrans : (∫⁻ z : R2, {z | beamBoundaryCrossingX (z 0) (z 1) theta ∈ Icc 0 ell}.indicator
      (fun z ↦ ENNReal.ofReal (palmVoronoiCrossingProb (rate : ℝ) (z 1) theta)) z) =
      ∫⁻ p : ℝ × ℝ, F p := by
    rw [← he.map_eq, lintegral_map hFm e.measurable]
    exact lintegral_congr fun z ↦ rfl
  rw [htrans, Measure.volume_eq_prod ℝ ℝ, lintegral_prod_symm F hFm.aemeasurable]
  have hinner : ∀ y : ℝ, ∫⁻ x : ℝ, F (x, y) =
      ENNReal.ofReal ell * ENNReal.ofReal (palmVoronoiCrossingProb (rate : ℝ) y theta) := by
    intro y
    have hslice : (fun x : ℝ ↦ F (x, y)) =
        (Icc (-y / Real.tan theta) (ell - y / Real.tan theta)).indicator
          (fun _ ↦ ENNReal.ofReal (palmVoronoiCrossingProb (rate : ℝ) y theta)) := by
      funext x
      have hiff : beamBoundaryCrossingX x y theta ∈ Icc 0 ell ↔
          x ∈ Icc (-y / Real.tan theta) (ell - y / Real.tan theta) := by
        rw [← inBeamCrossingStrip_iff_crossing_mem_Icc, inBeamCrossingStrip_def, mem_Icc]
      by_cases hx : (x, y) ∈ {p : ℝ × ℝ | beamBoundaryCrossingX p.1 p.2 theta ∈ Icc 0 ell}
      · rw [indicator_of_mem (hiff.mp hx)]
        exact indicator_of_mem hx _
      · rw [indicator_of_notMem (mt hiff.mpr hx)]
        exact indicator_of_notMem hx _
    rw [hslice, lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, mul_comm]
    congr 2
    ring
  simp_rw [hinner]
  have hm_palm : Measurable fun y : ℝ ↦
      ENNReal.ofReal (palmVoronoiCrossingProb (rate : ℝ) y theta) := by
    refine ENNReal.measurable_ofReal.comp ?_
    have hcont : Continuous fun y : ℝ ↦ palmVoronoiCrossingProb (rate : ℝ) y theta := by
      simp_rw [palmVoronoiCrossingProb_def]
      fun_prop
    exact hcont.measurable
  rw [lintegral_const_mul (ENNReal.ofReal ell) hm_palm]
  have hint : Integrable (fun y : ℝ ↦ palmVoronoiCrossingProb (rate : ℝ) y theta) volume := by
    have hb : 0 < (rate : ℝ) * Real.pi / Real.sin theta ^ 2 := by positivity
    simpa only [palmVoronoiCrossingProb_def,
      show ∀ y : ℝ, -((rate : ℝ) * Real.pi / Real.sin theta ^ 2) * y ^ 2 =
        -((rate : ℝ) * Real.pi * y ^ 2 / Real.sin theta ^ 2) from fun y ↦ by ring] using
      integrable_exp_neg_mul_sq hb
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun y ↦ (palmVoronoiCrossingProb_pos _ _ _).le),
    integral_palmVoronoiCrossingProb_univ hr hsin,
    show (rate : ℝ≥0∞) = ENNReal.ofReal (rate : ℝ) from ENNReal.ofReal_coe_nnreal.symm,
    ← ENNReal.ofReal_mul hell, ← ENNReal.ofReal_mul hr.le]
  congr 1
  have hsqrt : Real.sqrt (rate : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  have hsq : Real.sqrt (rate : ℝ) * Real.sqrt (rate : ℝ) = (rate : ℝ) :=
    Real.mul_self_sqrt hr.le
  calc
    (rate : ℝ) * (ell * (|Real.sin theta| / Real.sqrt (rate : ℝ))) =
        (Real.sqrt (rate : ℝ) * Real.sqrt (rate : ℝ)) *
          (ell * (|Real.sin theta| / Real.sqrt (rate : ℝ))) := by rw [hsq]
    _ = ell * (Real.sqrt (rate : ℝ) * |Real.sin theta|) := by field_simp [hsqrt]

/-- For `0 < rate`, `0 ≤ ell`, and $\sin\theta \ne 0$, the real-valued single-boundary beam
reselection count `singleBoundaryReselectionCountReal N ell theta` is `P`-integrable. -/
theorem integrable_singleBoundaryReselectionCountReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N
      ((rate : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin 2)))))
    (hrate : 0 < rate) {ell : ℝ} (hell : 0 ≤ ell) {theta : ℝ} (hsin : Real.sin theta ≠ 0) :
    Integrable (singleBoundaryReselectionCountReal N ell theta) P := by
  refine integrable_toReal_of_lintegral_ne_top
    (aemeasurable_singleBoundaryReselectionCount hN ell theta) ?_
  rw [lintegral_singleBoundaryReselectionCount_eq hN hrate hell hsin]
  exact ENNReal.ofReal_ne_top

/-- **Exact conditional expectation given $\theta$ in `ℝ` (Appendix B).** For `0 < rate`,
`0 ≤ ell`, and any angle `theta` with $\sin\theta \ne 0$,
$$\mathbb{E}[\Psi_\theta([0, \ell])] = \ell\sqrt{\lambda}\,|\sin\theta|.$$ -/
theorem integral_singleBoundaryReselectionCountReal_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N
      ((rate : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin 2)))))
    (hrate : 0 < rate) {ell : ℝ} (hell : 0 ≤ ell) {theta : ℝ} (hsin : Real.sin theta ≠ 0) :
    ∫ ω, singleBoundaryReselectionCountReal N ell theta ω ∂P =
      ell * (Real.sqrt (rate : ℝ) * |Real.sin theta|) := by
  have hm := aemeasurable_singleBoundaryReselectionCount hN ell theta
  have hlt : ∫⁻ ω, singleBoundaryReselectionCount N ell theta ω ∂P ≠ ⊤ := by
    rw [lintegral_singleBoundaryReselectionCount_eq hN hrate hell hsin]
    exact ENNReal.ofReal_ne_top
  simp_rw [singleBoundaryReselectionCountReal_def]
  rw [integral_toReal hm (ae_lt_top' hm hlt),
    lintegral_singleBoundaryReselectionCount_eq hN hrate hell hsin,
    ENNReal.toReal_ofReal (by positivity)]

/-- **Uniform angle average for 2 beams (`n = 1`, Appendix B).** Averaging the expected
single-boundary beam reselection count over $\theta \sim \mathrm{Unif}[0, \pi]$ yields
`linearBeamReselectionIntensity (rate : ℝ) 1 * ell`. -/
theorem avg_singleBoundaryReselectionCountReal_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N
      ((rate : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin 2)))))
    (hrate : 0 < rate) {ell : ℝ} (hell : 0 ≤ ell) :
    (1 / Real.pi) * (∫ theta in (0 : ℝ)..Real.pi,
        ∫ ω, singleBoundaryReselectionCountReal N ell theta ω ∂P) =
      linearBeamReselectionIntensity (rate : ℝ) 1 * ell := by
  have hpi : ∀ᵐ theta ∂volume, theta ≠ Real.pi := by
    rw [ae_iff]
    simp
  have hae : ∀ᵐ theta ∂volume, theta ∈ uIoc (0 : ℝ) Real.pi →
      (∫ ω, singleBoundaryReselectionCountReal N ell theta ω ∂P) =
        ell * (Real.sqrt (rate : ℝ) * |Real.sin theta|) := by
    filter_upwards [hpi] with theta hne hmem
    rw [uIoc_of_le Real.pi_pos.le] at hmem
    have hioo : theta ∈ Ioo 0 Real.pi := ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩
    exact integral_singleBoundaryReselectionCountReal_eq hN hrate hell
      (Real.sin_pos_of_mem_Ioo hioo).ne'
  rw [intervalIntegral.integral_congr_ae hae, avgCampbellStripCrossingExpectation_eq,
    ← twoBeamLinearReselectionIntensity_eq]

/-! ### Section 4: Multi-Beam Superposition and Theorem 2 -/

/-- Angle $\theta_j = \theta_0 + j\pi / 2^{n-1}$ of the `j`-th diametral beam boundary line for a
$2^n$-beam BS with reference orientation `theta₀`. -/
def beamBoundaryAngle (n : ℕ) (theta₀ : ℝ) (j : Fin (numBeamBoundaries n)) : ℝ :=
  theta₀ + (j : ℝ) * (Real.pi / (numBeamBoundaries n : ℝ))

/-- Defining equation for `beamBoundaryAngle`. -/
theorem beamBoundaryAngle_def (n : ℕ) (theta₀ : ℝ) (j : Fin (numBeamBoundaries n)) :
    beamBoundaryAngle n theta₀ j =
      theta₀ + (j : ℝ) * (Real.pi / (numBeamBoundaries n : ℝ)) :=
  (rfl)

/-- Extended-nonnegative-real count of beam reselections in $[0, \ell]$ superimposed over all
`numBeamBoundaries n = 2 ^ (n - 1)` diametral beam boundaries of a $2^n$-beam BS at reference
orientation `theta₀`. -/
def multiBeamReselectionCount {Ω : Type*} (N : Ω → Measure (EuclideanSpace ℝ (Fin 2)))
    (n : ℕ) (ell theta₀ : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∑ j : Fin (numBeamBoundaries n),
    singleBoundaryReselectionCount N ell (beamBoundaryAngle n theta₀ j) ω

/-- Defining equation for `multiBeamReselectionCount`. -/
theorem multiBeamReselectionCount_def {Ω : Type*} (N : Ω → Measure (EuclideanSpace ℝ (Fin 2)))
    (n : ℕ) (ell theta₀ : ℝ) (ω : Ω) :
    multiBeamReselectionCount N n ell theta₀ ω =
      ∑ j : Fin (numBeamBoundaries n),
        singleBoundaryReselectionCount N ell (beamBoundaryAngle n theta₀ j) ω :=
  (rfl)

/-- Real-valued count of beam reselections in $[0, \ell]$ superimposed over all $2^{n-1}$ diametral
beam boundaries of a $2^n$-beam BS at reference orientation `theta₀`. -/
def multiBeamReselectionCountReal {Ω : Type*} (N : Ω → Measure (EuclideanSpace ℝ (Fin 2)))
    (n : ℕ) (ell theta₀ : ℝ) (ω : Ω) : ℝ :=
  (multiBeamReselectionCount N n ell theta₀ ω).toReal

/-- Defining equation for `multiBeamReselectionCountReal`. -/
theorem multiBeamReselectionCountReal_def {Ω : Type*} (N : Ω → Measure (EuclideanSpace ℝ (Fin 2)))
    (n : ℕ) (ell theta₀ : ℝ) (ω : Ω) :
    multiBeamReselectionCountReal N n ell theta₀ ω =
      (multiBeamReselectionCount N n ell theta₀ ω).toReal :=
  (rfl)

private theorem periodic_abs_sin : Function.Periodic (fun theta : ℝ ↦ |Real.sin theta|) Real.pi :=
  fun x ↦ by dsimp only; rw [Real.sin_add_pi, abs_neg]

/-- Shifting the integration variable by any beam boundary offset preserves the $[0, \pi]$ integral
of $|\sin(\theta_j)|$, which equals `2`. -/
theorem integral_abs_sin_beamBoundaryAngle (n : ℕ) (j : Fin (numBeamBoundaries n)) :
    (∫ theta₀ in (0 : ℝ)..Real.pi, |Real.sin (beamBoundaryAngle n theta₀ j)|) = 2 := by
  let c : ℝ := (j : ℝ) * (Real.pi / (numBeamBoundaries n : ℝ))
  simp_rw [beamBoundaryAngle_def]
  rw [intervalIntegral.integral_comp_add_right (fun x ↦ |Real.sin x|) c, zero_add,
    add_comm Real.pi c]
  have hper := periodic_abs_sin.intervalIntegral_add_eq c 0
  rw [zero_add] at hper
  exact hper.trans integral_abs_sin_zero_pi

private theorem ae_sin_beamBoundaryAngle_ne_zero (n : ℕ) :
    ∀ᵐ theta₀ ∂volume, ∀ j : Fin (numBeamBoundaries n),
      Real.sin (beamBoundaryAngle n theta₀ j) ≠ 0 := by
  refine ae_all_iff.mpr fun j ↦ ?_
  let c : ℝ := (j : ℝ) * (Real.pi / (numBeamBoundaries n : ℝ))
  have hsub : {theta₀ : ℝ | ¬ Real.sin (beamBoundaryAngle n theta₀ j) ≠ 0} ⊆
      range (fun k : ℤ ↦ (k : ℝ) * Real.pi - c) := by
    intro theta₀ h
    rw [mem_ofPred_eq, not_not, beamBoundaryAngle_def, Real.sin_eq_zero_iff] at h
    obtain ⟨k, hk⟩ := h
    exact ⟨k, by dsimp [c]; linarith⟩
  rw [ae_iff]
  exact measure_mono_null hsub ((countable_range _).measure_zero volume)

private theorem lintegral_finset_sum_aemeasurable {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ≥0∞} (hf : ∀ i ∈ s, AEMeasurable (f i) P) :
    ∫⁻ ω, ∑ i ∈ s, f i ω ∂P = ∑ i ∈ s, ∫⁻ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hfa : AEMeasurable (f a) P := hf a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, AEMeasurable (f i) P := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left' hfa, ih hft]

private theorem intervalIntegral_finset_sum_continuous {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) (a b : ℝ) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  have hmain : ∀ t : Finset ι, (∀ i ∈ t, Continuous (f i)) →
      Continuous (fun x ↦ ∑ i ∈ t, f i x) ∧
        (∫ x in a..b, ∑ i ∈ t, f i x) = ∑ i ∈ t, ∫ x in a..b, f i x := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; exact ⟨continuous_const, by simp⟩
    | @insert k u hk ih =>
      intro htu
      have hfk : Continuous (f k) := htu k (Finset.mem_insert_self k u)
      obtain ⟨hcu, hint⟩ := ih fun i hi ↦ htu i (Finset.mem_insert_of_mem hi)
      refine ⟨by simp_rw [Finset.sum_insert hk]; fun_prop, ?_⟩
      simp_rw [Finset.sum_insert hk]
      rw [intervalIntegral.integral_add (hfk.intervalIntegrable a b) (hcu.intervalIntegrable a b),
        hint]
  exact (hmain s hf).2

private theorem aemeasurable_multiBeamReselectionCount {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure R2} {rate : ℝ≥0}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N ((rate : ℝ≥0∞) • (volume : Measure R2)))
    (n : ℕ) (ell theta₀ : ℝ) :
    AEMeasurable (multiBeamReselectionCount N n ell theta₀) P := by
  rw [show multiBeamReselectionCount N n ell theta₀ =
      fun ω ↦ ∑ j : Fin (numBeamBoundaries n),
        singleBoundaryReselectionCount N ell (beamBoundaryAngle n theta₀ j) ω from
    funext fun ω ↦ multiBeamReselectionCount_def N n ell theta₀ ω]
  exact Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
    aemeasurable_singleBoundaryReselectionCount hN ell (beamBoundaryAngle n theta₀ j)

/-- For any reference orientation `theta₀` whose beam boundaries are all non-horizontal
($\sin\theta_j \ne 0$ for all `j`), the expected multi-beam reselection count in `ℝ≥0∞` equals the
sum of the individual conditional expectations. -/
theorem lintegral_multiBeamReselectionCount_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N
      ((rate : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin 2)))))
    (hrate : 0 < rate) {ell : ℝ} (hell : 0 ≤ ell) {n : ℕ} {theta₀ : ℝ}
    (hsin : ∀ j : Fin (numBeamBoundaries n), Real.sin (beamBoundaryAngle n theta₀ j) ≠ 0) :
    ∫⁻ ω, multiBeamReselectionCount N n ell theta₀ ω ∂P =
      ENNReal.ofReal (∑ j : Fin (numBeamBoundaries n),
        ell * (Real.sqrt (rate : ℝ) * |Real.sin (beamBoundaryAngle n theta₀ j)|)) := by
  simp_rw [multiBeamReselectionCount_def]
  rw [lintegral_finset_sum_aemeasurable _ fun j _ ↦
    aemeasurable_singleBoundaryReselectionCount hN ell (beamBoundaryAngle n theta₀ j)]
  simp_rw [lintegral_singleBoundaryReselectionCount_eq hN hrate hell (hsin _)]
  rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by positivity]

/-- For any non-horizontal reference orientation `theta₀`, the real-valued multi-beam reselection
count `multiBeamReselectionCountReal N n ell theta₀` is `P`-integrable. -/
theorem integrable_multiBeamReselectionCountReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N
      ((rate : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin 2)))))
    (hrate : 0 < rate) {ell : ℝ} (hell : 0 ≤ ell) {n : ℕ} {theta₀ : ℝ}
    (hsin : ∀ j : Fin (numBeamBoundaries n), Real.sin (beamBoundaryAngle n theta₀ j) ≠ 0) :
    Integrable (multiBeamReselectionCountReal N n ell theta₀) P := by
  refine integrable_toReal_of_lintegral_ne_top
    (aemeasurable_multiBeamReselectionCount hN n ell theta₀) ?_
  rw [lintegral_multiBeamReselectionCount_eq hN hrate hell hsin]
  exact ENNReal.ofReal_ne_top

/-- For any non-horizontal reference orientation `theta₀`, the expected real-valued multi-beam
reselection count in $[0, \ell]$ equals the sum of the per-boundary conditional expectations. -/
theorem integral_multiBeamReselectionCountReal_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N
      ((rate : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin 2)))))
    (hrate : 0 < rate) {ell : ℝ} (hell : 0 ≤ ell) {n : ℕ} {theta₀ : ℝ}
    (hsin : ∀ j : Fin (numBeamBoundaries n), Real.sin (beamBoundaryAngle n theta₀ j) ≠ 0) :
    ∫ ω, multiBeamReselectionCountReal N n ell theta₀ ω ∂P =
      ∑ j : Fin (numBeamBoundaries n),
        ell * (Real.sqrt (rate : ℝ) * |Real.sin (beamBoundaryAngle n theta₀ j)|) := by
  have hm := aemeasurable_multiBeamReselectionCount hN n ell theta₀
  have hlt : ∫⁻ ω, multiBeamReselectionCount N n ell theta₀ ω ∂P ≠ ⊤ := by
    rw [lintegral_multiBeamReselectionCount_eq hN hrate hell hsin]
    exact ENNReal.ofReal_ne_top
  simp_rw [multiBeamReselectionCountReal_def]
  rw [integral_toReal hm (ae_lt_top' hm hlt),
    lintegral_multiBeamReselectionCount_eq hN hrate hell hsin,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun j _ ↦ by positivity)]

/-- **Theorem 2 — Linear Intensity of Geometry-Based Beam Reselections (Section IV-B and
Appendix B).** For a homogeneous planar BS Poisson point process `N` of intensity `rate > 0` with
$2^n$ directional beams (`1 ≤ n`), averaging the expected multi-beam reselection count over a
uniformly distributed reference beam orientation $\theta_0 \in [0, \pi]$ and dividing by the
trajectory length `ell > 0` yields the linear beam reselection intensity
$$\mu_{\mathrm{s,b}}(n) = \frac{2^n\sqrt{\lambda}}{\pi}.$$ -/
theorem theorem_two_linearBeamReselectionIntensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N
      ((rate : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin 2)))))
    (hrate : 0 < rate) {ell : ℝ} (hell : 0 < ell) {n : ℕ} (hn : 1 ≤ n) :
    (1 / ell) * ((1 / Real.pi) * ∫ theta₀ in (0 : ℝ)..Real.pi,
      ∫ ω, multiBeamReselectionCountReal N n ell theta₀ ω ∂P) =
    linearBeamReselectionIntensity (rate : ℝ) n := by
  have hae : ∀ᵐ theta₀ ∂volume, theta₀ ∈ uIoc (0 : ℝ) Real.pi →
      (∫ ω, multiBeamReselectionCountReal N n ell theta₀ ω ∂P) =
        ∑ j : Fin (numBeamBoundaries n),
          ell * (Real.sqrt (rate : ℝ) * |Real.sin (beamBoundaryAngle n theta₀ j)|) := by
    filter_upwards [ae_sin_beamBoundaryAngle_ne_zero n] with theta₀ hsin _
    exact integral_multiBeamReselectionCountReal_eq hN hrate hell.le hsin
  rw [intervalIntegral.integral_congr_ae hae,
    intervalIntegral_finset_sum_continuous Finset.univ
      (fun j _ ↦ by simp_rw [beamBoundaryAngle_def]; fun_prop)]
  have hterm : ∀ j : Fin (numBeamBoundaries n),
      (∫ theta₀ in (0 : ℝ)..Real.pi,
        ell * (Real.sqrt (rate : ℝ) * |Real.sin (beamBoundaryAngle n theta₀ j)|)) =
        ell * Real.sqrt (rate : ℝ) * 2 := by
    intro j
    simp_rw [← mul_assoc]
    rw [intervalIntegral.integral_const_mul, integral_abs_sin_beamBoundaryAngle]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← superposition_linearBeamReselectionIntensity (rate : ℝ) hn]
  have hell_ne : ell ≠ 0 := hell.ne'
  field_simp [hell_ne, Real.pi_ne_zero]

/-- **Theorem 2 — Time Intensity of Geometry-Based Beam Reselections (Section IV-B and
Appendix B).** For an MT moving at speed `v > 0` over a time interval `t > 0`
through a homogeneous planar BS Poisson point process `N` of intensity `rate > 0` with $2^n$
directional beams (`1 ≤ n`), the average number of beam reselections per unit time equals
$$\mu_{\mathrm{t,b}}(n) = \frac{2^n\sqrt{\lambda}}{\pi} v.$$ -/
theorem theorem_two_geomBeamReselectionIntensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N
      ((rate : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin 2)))))
    (hrate : 0 < rate) {v t : ℝ} (hv : 0 < v) (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n) :
    (1 / t) * ((1 / Real.pi) * ∫ theta₀ in (0 : ℝ)..Real.pi,
      ∫ ω, multiBeamReselectionCountReal N n (v * t) theta₀ ω ∂P) =
    geomBeamReselectionIntensity (rate : ℝ) v n := by
  have hlin := theorem_two_linearBeamReselectionIntensity hN hrate (mul_pos hv ht) hn
  rw [geomBeamReselectionIntensity_eq_linear_mul_speed, ← hlin]
  have hv_ne : v ≠ 0 := hv.ne'
  have ht_ne : t ≠ 0 := ht.ne'
  field_simp [hv_ne, ht_ne]

/-- **Non-vacuity witness for Theorem 2.** The canonical unit-intensity planar Poisson law
`(((1 : ℝ≥0) : ℝ≥0∞) • volume).poissonLaw` on `Measure (EuclideanSpace ℝ (Fin 2))` satisfies all
hypotheses of Theorem 2 with `rate = 1`, `n = 2` ($4$ beams), `v = 1`, `t = 1`, achieving strictly
positive time intensity `4 / Real.pi`. -/
theorem exists_planarPPP_theorem_two_witness :
    ∃ (P : Measure (Measure (EuclideanSpace ℝ (Fin 2))))
      (N : Measure (EuclideanSpace ℝ (Fin 2)) → Measure (EuclideanSpace ℝ (Fin 2))),
      TauCeti.Probability.IsPoissonRandomMeasure P N
        (((1 : ℝ≥0) : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin 2)))) ∧
      (1 / (1 : ℝ)) * ((1 / Real.pi) * ∫ theta₀ in (0 : ℝ)..Real.pi,
        ∫ ω, multiBeamReselectionCountReal N 2 ((1 : ℝ) * 1) theta₀ ω ∂P) =
        4 / Real.pi ∧
      0 < (4 : ℝ) / Real.pi := by
  let Λ : Measure R2 := ((1 : ℝ≥0) : ℝ≥0∞) • (volume : Measure R2)
  refine ⟨Λ.poissonLaw, id, Measure.isPoissonRandomMeasure_poissonLaw Λ, ?_, by positivity⟩
  have h := theorem_two_geomBeamReselectionIntensity
    (Measure.isPoissonRandomMeasure_poissonLaw Λ) (rate := 1) zero_lt_one
    (v := 1) (t := 1) zero_lt_one zero_lt_one (n := 2) (by norm_num)
  rw [h, geomBeamReselectionIntensity_def]
  norm_num

end Papers.arxiv_2012_03181
end
end
