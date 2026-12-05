module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Longfei Gao, Omar Ghattas, and David Keyes, "Nonuniform 3D finite difference elastic wave
simulation on staggered grids", arXiv:2012.13863 (v1), https://arxiv.org/abs/2012.13863v1.
Original paper copyright (c) 2020 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2012_13863.ContinuousWave

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases

/-!
# Continuous 3D Elastic Wave Energy and Boundary Flux Conservation

Three-dimensional cuboid physical energy, equivalence with Lebesgue box integrals, pointwise
energy-rate divergence identity, differentiation under the triple integral sign and divergence
reduction to the six-face boundary flux, free-surface energy conservation, and a smooth 3D
standing P-wave non-vacuity witness.

## Main declarations

* `Papers.arxiv_2012_13863.continuousEnergy3D`,
  `Papers.arxiv_2012_13863.continuousEnergy3D_def`,
  `Papers.arxiv_2012_13863.continuousEnergy3D_eq_setIntegral`
* `Papers.arxiv_2012_13863.cuboidBoundaryFlux`,
  `Papers.arxiv_2012_13863.cuboidBoundaryFlux_def`,
  `Papers.arxiv_2012_13863.cuboidBoundaryFlux_yz_face_xL`
* `Papers.arxiv_2012_13863.pointwise_energy_rate_eq_divergence`,
  `Papers.arxiv_2012_13863.hasDerivAt_continuousEnergy3D`,
  `Papers.arxiv_2012_13863.hasDerivAt_continuousEnergy3D_freeSurface`,
  `Papers.arxiv_2012_13863.isotropicWavePDE_3D_witness`

## Source correspondence

`main.tex`: `\eqref{3D_continuous_energy}`,
`\eqref{3D_continuous_energy_time_derivative}`, and `\eqref{yz_face_xL}`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set

open scoped BigOperators Interval Topology

namespace Papers.arxiv_2012_13863

section ContinuousEnergy3D

/-- Continuous 3D physical energy over the cuboid `[xL, xR] × [yL, yR] × [zL, zR]`:
`ℰ(t) = (1 / 2) * ∫ x in xL..xR, ∫ y in yL..yR, ∫ z in zL..zR, (ρ x_vec * ∑ i, (v_i)^2 +
σ_{ij} S_{ijkl} σ_{kl})`. -/
noncomputable def continuousEnergy3D (xL xR yL yR zL zR : ℝ)
    (ρ : (Fin 3 → ℝ) → ℝ) (S : (Fin 3 → ℝ) → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (v : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (σ : ℝ → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in xL..xR, ∫ y in yL..yR, ∫ z in zL..zR,
    (ρ ![x, y, z] * ∑ i : Fin 3, (v t ![x, y, z] i) ^ 2 +
      complianceQuadForm (S ![x, y, z]) (σ t ![x, y, z]))

/-- Definitional formula for `continuousEnergy3D`. -/
theorem continuousEnergy3D_def (xL xR yL yR zL zR : ℝ)
    (ρ : (Fin 3 → ℝ) → ℝ) (S : (Fin 3 → ℝ) → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (v : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (σ : ℝ → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (t : ℝ) :
    continuousEnergy3D xL xR yL yR zL zR ρ S v σ t =
      (1 / 2 : ℝ) * ∫ x in xL..xR, ∫ y in yL..yR, ∫ z in zL..zR,
        (ρ ![x, y, z] * ∑ i : Fin 3, (v t ![x, y, z] i) ^ 2 +
          complianceQuadForm (S ![x, y, z]) (σ t ![x, y, z])) := rfl

private noncomputable def cuboidBoxMeasurableEquiv : ℝ × ℝ × ℝ ≃ᵐ (Fin 3 → ℝ) :=
  { toFun := fun p ↦ ![p.1, p.2.1, p.2.2]
    invFun := fun x ↦ (x 0, x 1, x 2)
    left_inv := by rintro ⟨x, y, z⟩; rfl
    right_inv := by intro x; ext i; fin_cases i <;> rfl
    measurable_toFun := by
      refine measurable_pi_iff.mpr fun i ↦ ?_
      fin_cases i
      · exact measurable_fst
      · exact measurable_fst.comp measurable_snd
      · exact measurable_snd.comp measurable_snd
    measurable_invFun :=
      (measurable_pi_apply 0).prodMk ((measurable_pi_apply 1).prodMk (measurable_pi_apply 2)) }

private lemma volume_preserving_cuboidBoxMeasurableEquiv :
    MeasurePreserving cuboidBoxMeasurableEquiv volume volume := by
  let e₁ : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0
  let e₂ : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)
  have mp₁ : MeasurePreserving e₁ volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0
  have mp₂ : MeasurePreserving e₂ volume volume :=
    volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)
  have hcomp :
      ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) e₂.symm).trans e₁.symm) =
      cuboidBoxMeasurableEquiv := by
    ext ⟨x, y, z⟩ i; fin_cases i <;> rfl
  rw [← hcomp]
  exact (mp₁.symm.comp ((MeasurePreserving.id volume).prod mp₂.symm) : _)

/-- Equivalence between the iterated `intervalIntegral` definition of `continuousEnergy3D` and the
Lebesgue volume integral over the closed cuboid `Icc xL xR ×ˢ Icc yL yR ×ˢ Icc zL zR` when
`xL ≤ xR`, `yL ≤ yR`, `zL ≤ zR` and the energy integrand is continuous on the cuboid. -/
theorem continuousEnergy3D_eq_setIntegral {xL xR yL yR zL zR : ℝ}
    (hx : xL ≤ xR) (hy : yL ≤ yR) (hz : zL ≤ zR)
    {ρ : (Fin 3 → ℝ) → ℝ} {S : (Fin 3 → ℝ) → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ}
    {v : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {σ : ℝ → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {t : ℝ}
    (hcont : ContinuousOn (fun pt : Fin 3 → ℝ ↦
        ρ pt * ∑ i : Fin 3, (v t pt i) ^ 2 + complianceQuadForm (S pt) (σ t pt))
      {pt | pt 0 ∈ Icc xL xR ∧ pt 1 ∈ Icc yL yR ∧ pt 2 ∈ Icc zL zR}) :
    continuousEnergy3D xL xR yL yR zL zR ρ S v σ t =
      (1 / 2 : ℝ) * ∫ pt in {pt : Fin 3 → ℝ | pt 0 ∈ Icc xL xR ∧ pt 1 ∈ Icc yL yR ∧
        pt 2 ∈ Icc zL zR},
        (ρ pt * ∑ i : Fin 3, (v t pt i) ^ 2 + complianceQuadForm (S pt) (σ t pt)) := by
  let f : (Fin 3 → ℝ) → ℝ := fun pt ↦
    ρ pt * ∑ i : Fin 3, (v t pt i) ^ 2 + complianceQuadForm (S pt) (σ t pt)
  let B : Set (Fin 3 → ℝ) := {pt | pt 0 ∈ Icc xL xR ∧ pt 1 ∈ Icc yL yR ∧ pt 2 ∈ Icc zL zR}
  have hpre : cuboidBoxMeasurableEquiv ⁻¹' B = Icc xL xR ×ˢ (Icc yL yR ×ˢ Icc zL zR) := by
    ext ⟨x, y, z⟩; simp [B, cuboidBoxMeasurableEquiv]; tauto
  have hB_comp : IsCompact B := by
    have hBeq : B = Set.pi Set.univ fun i : Fin 3 ↦
        Fin.cases (Icc xL xR) (fun j ↦ Fin.cases (Icc yL yR) (fun _ ↦ Icc zL zR) j) i := by
      ext pt; simp [B, Fin.forall_fin_succ]
    rw [hBeq]
    exact isCompact_univ_pi fun i ↦ by fin_cases i <;> exact isCompact_Icc
  have hf_int_prod : IntegrableOn (f ∘ cuboidBoxMeasurableEquiv)
      (Icc xL xR ×ˢ (Icc yL yR ×ˢ Icc zL zR)) (volume.prod (volume.prod volume)) := by
    rw [← hpre]
    simpa [Measure.volume_eq_prod] using
      (volume_preserving_cuboidBoxMeasurableEquiv.integrableOn_comp_preimage
        cuboidBoxMeasurableEquiv.measurableEmbedding).mpr (hcont.integrableOn_compact hB_comp)
  have hset : ∫ pt in B, f pt = ∫ p in Icc xL xR ×ˢ (Icc yL yR ×ˢ Icc zL zR),
      f (cuboidBoxMeasurableEquiv p) := by
    rw [← hpre]
    exact (volume_preserving_cuboidBoxMeasurableEquiv.setIntegral_preimage_emb
      cuboidBoxMeasurableEquiv.measurableEmbedding f B).symm
  have hfub₁ :
      ∫ p in Icc xL xR ×ˢ (Icc yL yR ×ˢ Icc zL zR), f (cuboidBoxMeasurableEquiv p) =
        ∫ x in Icc xL xR, ∫ q in Icc yL yR ×ˢ Icc zL zR, f ![x, q.1, q.2] := by
    change ∫ p in Icc xL xR ×ˢ (Icc yL yR ×ˢ Icc zL zR), (f ∘ cuboidBoxMeasurableEquiv) p = _
    rw [Measure.volume_eq_prod]
    exact MeasureTheory.setIntegral_prod (f ∘ cuboidBoxMeasurableEquiv) hf_int_prod
  have hfub₂ :
      ∫ x in Icc xL xR, ∫ q in Icc yL yR ×ˢ Icc zL zR, f ![x, q.1, q.2] =
        ∫ x in Icc xL xR, ∫ y in Icc yL yR, ∫ z in Icc zL zR, f ![x, y, z] := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
    have hmap : Continuous (fun q : ℝ × ℝ ↦ (![x, q.1, q.2] : Fin 3 → ℝ)) := by
      refine continuous_pi fun i ↦ ?_
      fin_cases i
      · exact continuous_const
      · exact continuous_fst
      · exact continuous_snd
    have hqx : IntegrableOn (fun q : ℝ × ℝ ↦ f ![x, q.1, q.2]) (Icc yL yR ×ˢ Icc zL zR)
        volume :=
      (hcont.comp hmap.continuousOn fun ⟨y, z⟩ ⟨hy, hz⟩ ↦ ⟨hx, hy, hz⟩).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    rw [Measure.volume_eq_prod] at hqx ⊢
    exact MeasureTheory.setIntegral_prod _ hqx
  have hint_eq :
      (∫ x in xL..xR, ∫ y in yL..yR, ∫ z in zL..zR, f ![x, y, z]) =
        ∫ x in Icc xL xR, ∫ y in Icc yL yR, ∫ z in Icc zL zR, f ![x, y, z] := by
    rw [intervalIntegral.integral_of_le hx, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
    rw [intervalIntegral.integral_of_le hy, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
    rw [intervalIntegral.integral_of_le hz, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [continuousEnergy3D_def, hset, hfub₁, hfub₂, ← hint_eq]

/-- Outward boundary flux of velocity-stress traction `v_i σ_{ij} n_j` over the six faces of the
cuboid `[xL, xR] × [yL, yR] × [zL, zR]`. -/
noncomputable def cuboidBoundaryFlux (xL xR yL yR zL zR : ℝ)
    (v : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (σ : ℝ → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (t : ℝ) : ℝ :=
  (∫ y in yL..yR, ∫ z in zL..zR,
      ∑ i : Fin 3, (v t ![xR, y, z] i * σ t ![xR, y, z] i 0 -
        v t ![xL, y, z] i * σ t ![xL, y, z] i 0)) +
    (∫ x in xL..xR, ∫ z in zL..zR,
      ∑ i : Fin 3, (v t ![x, yR, z] i * σ t ![x, yR, z] i 1 -
        v t ![x, yL, z] i * σ t ![x, yL, z] i 1)) +
    (∫ x in xL..xR, ∫ y in yL..yR,
      ∑ i : Fin 3, (v t ![x, y, zR] i * σ t ![x, y, zR] i 2 -
        v t ![x, y, zL] i * σ t ![x, y, zL] i 2))

/-- Definitional formula for `cuboidBoundaryFlux`. -/
theorem cuboidBoundaryFlux_def (xL xR yL yR zL zR : ℝ)
    (v : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (σ : ℝ → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (t : ℝ) :
    cuboidBoundaryFlux xL xR yL yR zL zR v σ t =
      (∫ y in yL..yR, ∫ z in zL..zR,
          ∑ i : Fin 3, (v t ![xR, y, z] i * σ t ![xR, y, z] i 0 -
            v t ![xL, y, z] i * σ t ![xL, y, z] i 0)) +
        (∫ x in xL..xR, ∫ z in zL..zR,
          ∑ i : Fin 3, (v t ![x, yR, z] i * σ t ![x, yR, z] i 1 -
            v t ![x, yL, z] i * σ t ![x, yL, z] i 1)) +
        (∫ x in xL..xR, ∫ y in yL..yR,
          ∑ i : Fin 3, (v t ![x, y, zR] i * σ t ![x, y, zR] i 2 -
            v t ![x, y, zL] i * σ t ![x, y, zL] i 2)) := rfl

/-- Explicit `x = xL` (`i = 0`) boundary flux term `- ∫ y in yL..yR, ∫ z in zL..zR, σ_{xx} v_x`,
matching the `yz`-face flux term at `x = x_L`. -/
theorem cuboidBoundaryFlux_yz_face_xL (xL yL yR zL zR : ℝ)
    (v : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (σ : ℝ → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (t : ℝ) :
    (∫ y in yL..yR, ∫ z in zL..zR,
        (∑ j : Fin 3, v t ![xL, y, z] 0 * σ t ![xL, y, z] 0 j * (![-1, 0, 0] : Fin 3 → ℝ) j)) =
      - ∫ y in yL..yR, ∫ z in zL..zR, σ t ![xL, y, z] 0 0 * v t ![xL, y, z] 0 := by
  have hvec : ∀ y z,
      (∑ j : Fin 3, v t ![xL, y, z] 0 * σ t ![xL, y, z] 0 j * (![-1, 0, 0] : Fin 3 → ℝ) j) =
        - (σ t ![xL, y, z] 0 0 * v t ![xL, y, z] 0) := fun y z ↦ by
    simp [Fin.sum_univ_three]; ring
  rw [show (fun y ↦ ∫ z in zL..zR,
      ∑ j : Fin 3, v t ![xL, y, z] 0 * σ t ![xL, y, z] 0 j * (![-1, 0, 0] : Fin 3 → ℝ) j) =
      fun y ↦ - ∫ z in zL..zR, σ t ![xL, y, z] 0 0 * v t ![xL, y, z] 0 by
    ext y; rw [← intervalIntegral.integral_neg]; congr 1; ext z; exact hvec y z]
  exact intervalIntegral.integral_neg

/-- Pointwise 3D energy-rate divergence identity: if `σ` is symmetric, `S pt` has major symmetry
and inverts `C pt` on symmetric matrices (meaning `∑_{i,j} M_{ij} ∑_{k,l} S_{ijkl} C_{klpq} =
M_{pq}` or equivalently `∑_{k,l} S_{ijkl} (∑_{p,q} C_{klpq} M_{pq}) = M_{ij}` for symmetric
`M`), and `(v, σ)` satisfies `AnisotropicWavePDE ρ C v σ t₀ pt`, then differentiating
`(1/2) * (ρ * ∑ i, v_i^2 + complianceQuadForm (S pt) (σ s pt))` at `t₀` gives the divergence
`∑ j, ∂_j (∑ i, v_i σ_{ij})`. -/
theorem pointwise_energy_rate_eq_divergence
    {ρ : (Fin 3 → ℝ) → ℝ}
    {C S : (Fin 3 → ℝ) → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ}
    {v : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {σ : ℝ → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {t₀ : ℝ} {pt : Fin 3 → ℝ}
    (hsym_σ : ∀ s, (σ s pt).IsSymm)
    (hsym_S_major : ∀ i j k l, S pt i j k l = S pt k l i j)
    (hinv : ∀ (M : Matrix (Fin 3) (Fin 3) ℝ), M.IsSymm → ∀ k l,
      ∑ i : Fin 3, ∑ j : Fin 3, S pt k l i j *
        (∑ p : Fin 3, ∑ q : Fin 3, C pt i j p q * M p q) = M k l)
    (hv_t : ∀ i, DifferentiableAt ℝ (fun s ↦ v s pt i) t₀)
    (hσ_t : ∀ i j, DifferentiableAt ℝ (fun s ↦ σ s pt i j) t₀)
    (hv_x : ∀ i j, DifferentiableAt ℝ (fun s ↦ v t₀ (Function.update pt j s) i) (pt j))
    (hσ_x : ∀ i j, DifferentiableAt ℝ (fun s ↦ σ t₀ (Function.update pt j s) i j) (pt j))
    (hpde : AnisotropicWavePDE ρ C v σ t₀ pt) :
    HasDerivAt
      (fun s ↦ (1 / 2 : ℝ) *
        (ρ pt * ∑ i : Fin 3, (v s pt i) ^ 2 + complianceQuadForm (S pt) (σ s pt)))
      (∑ j : Fin 3, spacePartial j (fun y ↦ ∑ i : Fin 3, v t₀ y i * σ t₀ y i j) pt) t₀ := by
  have hkin : HasDerivAt (fun s ↦ ρ pt * ∑ i : Fin 3, (v s pt i) ^ 2)
      (ρ pt * ∑ i : Fin 3, 2 * v t₀ pt i * timeDerivField (fun s y ↦ v s y i) t₀ pt) t₀ := by
    refine HasDerivAt.const_mul (ρ pt) (HasDerivAt.fun_sum fun i _ ↦ ?_)
    convert (hv_t i).hasDerivAt.pow 2 using 1; rw [timeDerivField_def]; norm_num
  have hpot : HasDerivAt (fun s ↦ complianceQuadForm (S pt) (σ s pt))
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        S pt i j k l * (timeDerivField (fun s y ↦ σ s y i j) t₀ pt * σ t₀ pt k l +
          σ t₀ pt i j * timeDerivField (fun s y ↦ σ s y k l) t₀ pt)) t₀ := by
    simp only [complianceQuadForm_def]
    refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      HasDerivAt.fun_sum fun k _ ↦ HasDerivAt.fun_sum fun l _ ↦ ?_
    convert (hσ_t i j).hasDerivAt.fun_mul ((hσ_t k l).hasDerivAt.const_mul (S pt i j k l)) using 1
    · ext s; ring
    · simp only [timeDerivField_def]; ring
  have hsum_pot :
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        S pt i j k l * (timeDerivField (fun s y ↦ σ s y i j) t₀ pt * σ t₀ pt k l +
          σ t₀ pt i j * timeDerivField (fun s y ↦ σ s y k l) t₀ pt)) =
        2 * ∑ i : Fin 3, ∑ j : Fin 3, σ t₀ pt i j *
          ∑ k : Fin 3, ∑ l : Fin 3, S pt i j k l *
            timeDerivField (fun s y ↦ σ s y k l) t₀ pt := by
    have hswap :
        (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
          S pt i j k l * (timeDerivField (fun s y ↦ σ s y i j) t₀ pt * σ t₀ pt k l)) =
          ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
            S pt i j k l * (σ t₀ pt i j * timeDerivField (fun s y ↦ σ s y k l) t₀ pt) := by
      rw [show ∀ g : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ,
          (∑ i, ∑ j, ∑ k, ∑ l, g i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, g i j k l by
        intro g; simp only [Fin.sum_univ_three]; ring]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hsym_S_major i j k l]; ring
    simp only [mul_add, Finset.sum_add_distrib]
    rw [hswap, ← two_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  let Emat : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (fun k l ↦ strainRate (v t₀) pt k l)
  have hS_dt : ∀ i j,
      ∑ k : Fin 3, ∑ l : Fin 3, S pt i j k l * timeDerivField (fun s y ↦ σ s y k l) t₀ pt =
        strainRate (v t₀) pt i j := fun i j ↦ by
    rw [show (∑ k : Fin 3, ∑ l : Fin 3, S pt i j k l *
          timeDerivField (fun s y ↦ σ s y k l) t₀ pt) =
        ∑ k : Fin 3, ∑ l : Fin 3, S pt i j k l *
          (∑ p : Fin 3, ∑ q : Fin 3, C pt k l p q * Emat p q) from
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by rw [hpde.2 k l]; rfl,
      hinv Emat (by ext k l; simp [Emat, strainRate_symm]) i j]
    rfl
  have hpot_val :
      (∑ i : Fin 3, ∑ j : Fin 3, σ t₀ pt i j *
        ∑ k : Fin 3, ∑ l : Fin 3, S pt i j k l * timeDerivField (fun s y ↦ σ s y k l) t₀ pt) =
        ∑ i : Fin 3, ∑ j : Fin 3, σ t₀ pt i j * spacePartial j (fun y ↦ v t₀ y i) pt := by
    have hst :
        (∑ i : Fin 3, ∑ j : Fin 3, σ t₀ pt i j *
          ∑ k : Fin 3, ∑ l : Fin 3, S pt i j k l * timeDerivField (fun s y ↦ σ s y k l) t₀ pt) =
          ∑ i : Fin 3, ∑ j : Fin 3, σ t₀ pt i j * strainRate (v t₀) pt i j := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hS_dt i j]
    rw [hst]
    have hsym_σ0 : ∀ i j, σ t₀ pt j i = σ t₀ pt i j := fun i j ↦ by
      simpa using congr_fun (congr_fun (hsym_σ t₀) i) j
    have hswap_j :
        (∑ i : Fin 3, ∑ j : Fin 3, σ t₀ pt i j * spacePartial i (fun y ↦ v t₀ y j) pt) =
          ∑ i : Fin 3, ∑ j : Fin 3, σ t₀ pt i j * spacePartial j (fun y ↦ v t₀ y i) pt := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hsym_σ0 j i]
    have hsplit : (∑ i : Fin 3, ∑ j : Fin 3, σ t₀ pt i j * strainRate (v t₀) pt i j) =
        (1 / 2 : ℝ) * ((∑ i : Fin 3, ∑ j : Fin 3, σ t₀ pt i j *
            spacePartial j (fun y ↦ v t₀ y i) pt) +
          ∑ i : Fin 3, ∑ j : Fin 3, σ t₀ pt i j * spacePartial i (fun y ↦ v t₀ y j) pt) := by
      rw [show (∑ i : Fin 3, ∑ j : Fin 3, σ t₀ pt i j * strainRate (v t₀) pt i j) =
          ∑ i : Fin 3, ∑ j : Fin 3, (1 / 2 : ℝ) *
            (σ t₀ pt i j * spacePartial j (fun y ↦ v t₀ y i) pt +
              σ t₀ pt i j * spacePartial i (fun y ↦ v t₀ y j) pt) from
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [strainRate_def]; ring]
      simp only [← Finset.mul_sum, Finset.sum_add_distrib]
    rw [hsplit, hswap_j]; ring
  have hkin_val :
      (ρ pt * ∑ i : Fin 3, 2 * v t₀ pt i * timeDerivField (fun s y ↦ v s y i) t₀ pt) =
        2 * ∑ i : Fin 3, ∑ j : Fin 3, v t₀ pt i * spacePartial j (fun y ↦ σ t₀ y i j) pt := by
    calc
      _ = 2 * ∑ i : Fin 3, v t₀ pt i * (ρ pt * timeDerivField (fun s y ↦ v s y i) t₀ pt) := by
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 2 * ∑ i : Fin 3, ∑ j : Fin 3, v t₀ pt i * spacePartial j (fun y ↦ σ t₀ y i j) pt := by
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hpde.1 i, Finset.mul_sum]
  have hdiv_rhs :
      (∑ j : Fin 3, spacePartial j (fun y ↦ ∑ i : Fin 3, v t₀ y i * σ t₀ y i j) pt) =
        ∑ i : Fin 3, ∑ j : Fin 3, (v t₀ pt i * spacePartial j (fun y ↦ σ t₀ y i j) pt +
          σ t₀ pt i j * spacePartial j (fun y ↦ v t₀ y i) pt) := by
    have hsp : ∀ j, spacePartial j (fun y ↦ ∑ i : Fin 3, v t₀ y i * σ t₀ y i j) pt =
        ∑ i : Fin 3, (v t₀ pt i * spacePartial j (fun y ↦ σ t₀ y i j) pt +
          σ t₀ pt i j * spacePartial j (fun y ↦ v t₀ y i) pt) := fun j ↦ by
      rw [spacePartial_def]
      rw [(HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ by
        simpa [Function.update_eq_self] using
          (hv_x i j).hasDerivAt.fun_mul (hσ_x i j).hasDerivAt).deriv]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change spacePartial j (fun y ↦ v t₀ y i) pt * σ t₀ pt i j +
          v t₀ pt i * spacePartial j (fun y ↦ σ t₀ y i j) pt =
        v t₀ pt i * spacePartial j (fun y ↦ σ t₀ y i j) pt +
          σ t₀ pt i j * spacePartial j (fun y ↦ v t₀ y i) pt
      ring
    simp_rw [hsp]; rw [Finset.sum_comm]
  convert (hkin.add hpot).const_mul (1 / 2 : ℝ) using 1
  rw [hsum_pot, hpot_val, hkin_val, hdiv_rhs]
  simp only [Finset.sum_add_distrib]
  ring

private lemma continuousOn_intervalIntegral_of_continuousOn {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {s : Set X} {a b : ℝ} {f : X → ℝ → ℝ} (hs : IsCompact s)
    (hf : ContinuousOn (Function.uncurry f) (s ×ˢ [[a, b]])) :
    ContinuousOn (fun x ↦ ∫ t in a..b, f x t) s := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  · obtain ⟨⟨x₀, t₀⟩, -, hmax⟩ := (hs.prod isCompact_uIcc).exists_isMaxOn
      (hne.prod ⟨a, left_mem_uIcc⟩) (continuous_norm.comp_continuousOn hf)
    have hcongr : (fun x ↦ ∫ t in a..b, f x t) =
        fun x ↦ (∫ t in uIoc a b, f x t) * (if a ≤ b then (1 : ℝ) else -1) := by
      ext x; rcases le_or_gt a b with hab | hab
      · simp [intervalIntegral.integral_of_le hab, hab]
      · simp [intervalIntegral.integral_of_ge hab.le, uIoc_of_ge hab.le, not_le_of_gt hab]
    rw [hcongr]
    refine ContinuousOn.mul (MeasureTheory.continuousOn_of_dominated (bound := fun _ ↦ ‖f x₀ t₀‖)
      (fun x hx ↦ ((hf.uncurry_left x hx).mono uIoc_subset_uIcc).aestronglyMeasurable
        measurableSet_uIoc)
      (fun x hx ↦ by
        rw [ae_restrict_iff' measurableSet_uIoc]
        exact ae_of_all _ fun t ht ↦ hmax (show (x, t) ∈ s ×ˢ [[a, b]]
          from ⟨hx, uIoc_subset_uIcc ht⟩))
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (by
        rw [ae_restrict_iff' measurableSet_uIoc]
        exact ae_of_all _ fun t ht ↦ hf.uncurry_right t (uIoc_subset_uIcc ht)))
      continuousOn_const

private lemma intervalIntegral_swap_of_continuousOn {a₀ b₀ a₁ b₁ : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) ([[a₀, b₀]] ×ˢ [[a₁, b₁]])) :
    (∫ x in a₀..b₀, ∫ y in a₁..b₁, f x y) = ∫ y in a₁..b₁, ∫ x in a₀..b₀, f x y :=
  intervalIntegral_intervalIntegral_swap <|
    (hf.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

private lemma box_deriv_axis_0 {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ} {f : (Fin 3 → ℝ) → ℝ}
    (hf_deriv : ∀ x ∈ [[a₀, b₀]], ∀ y ∈ [[a₁, b₁]], ∀ z ∈ [[a₂, b₂]],
      HasDerivAt (fun s ↦ f ![s, y, z]) (spacePartial 0 f ![x, y, z]) x)
    (hsp_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ spacePartial 0 f ![p.1, p.2.1, p.2.2])
      ([[a₀, b₀]] ×ˢ ([[a₁, b₁]] ×ˢ [[a₂, b₂]]))) :
    (∫ x in a₀..b₀, ∫ y in a₁..b₁, ∫ z in a₂..b₂, spacePartial 0 f ![x, y, z]) =
      ∫ y in a₁..b₁, ∫ z in a₂..b₂, (f ![b₀, y, z] - f ![a₀, y, z]) := by
  have hswap₁ : (∫ x in a₀..b₀, ∫ y in a₁..b₁, ∫ z in a₂..b₂, spacePartial 0 f ![x, y, z]) =
      ∫ y in a₁..b₁, ∫ x in a₀..b₀, ∫ z in a₂..b₂, spacePartial 0 f ![x, y, z] :=
    intervalIntegral_swap_of_continuousOn <| continuousOn_intervalIntegral_of_continuousOn
      (isCompact_uIcc.prod isCompact_uIcc)
      (hsp_cont.comp (continuousOn_fst.fst.prodMk (continuousOn_fst.snd.prodMk continuousOn_snd))
        fun _ hq ↦ ⟨hq.1.1, hq.1.2, hq.2⟩)
  have hswap₂ : (∫ y in a₁..b₁, ∫ x in a₀..b₀, ∫ z in a₂..b₂, spacePartial 0 f ![x, y, z]) =
      ∫ y in a₁..b₁, ∫ z in a₂..b₂, ∫ x in a₀..b₀, spacePartial 0 f ![x, y, z] :=
    intervalIntegral.integral_congr fun y hy ↦ intervalIntegral_swap_of_continuousOn
      (hsp_cont.comp (continuousOn_fst.prodMk (continuousOn_const.prodMk continuousOn_snd))
        fun _ hp ↦ ⟨hp.1, hy, hp.2⟩)
  rw [hswap₁, hswap₂]
  exact intervalIntegral.integral_congr fun y hy ↦ intervalIntegral.integral_congr fun z hz ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ hf_deriv x hx y hy z hz)
      ((hsp_cont.comp (continuousOn_id.prodMk (continuousOn_const.prodMk continuousOn_const))
        fun _ hx ↦ ⟨hx, hy, hz⟩).intervalIntegrable)

private lemma box_deriv_axis_1 {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ} {f : (Fin 3 → ℝ) → ℝ}
    (hf_deriv : ∀ x ∈ [[a₀, b₀]], ∀ y ∈ [[a₁, b₁]], ∀ z ∈ [[a₂, b₂]],
      HasDerivAt (fun s ↦ f ![x, s, z]) (spacePartial 1 f ![x, y, z]) y)
    (hsp_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ spacePartial 1 f ![p.1, p.2.1, p.2.2])
      ([[a₀, b₀]] ×ˢ ([[a₁, b₁]] ×ˢ [[a₂, b₂]]))) :
    (∫ x in a₀..b₀, ∫ y in a₁..b₁, ∫ z in a₂..b₂, spacePartial 1 f ![x, y, z]) =
      ∫ x in a₀..b₀, ∫ z in a₂..b₂, (f ![x, b₁, z] - f ![x, a₁, z]) :=
  intervalIntegral.integral_congr fun x hx ↦ by
    have hcomp_yz : ContinuousOn (Function.uncurry fun y z ↦ spacePartial 1 f ![x, y, z])
        ([[a₁, b₁]] ×ˢ [[a₂, b₂]]) :=
      hsp_cont.comp (continuousOn_const.prodMk (continuousOn_fst.prodMk continuousOn_snd))
        fun (p : ℝ × ℝ) hp ↦ ⟨hx, hp.1, hp.2⟩
    rw [intervalIntegral_swap_of_continuousOn hcomp_yz]
    exact intervalIntegral.integral_congr fun z hz ↦
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy ↦ hf_deriv x hx y hy z hz)
        ((hsp_cont.comp (continuousOn_const.prodMk (continuousOn_id.prodMk continuousOn_const))
          fun _ hy ↦ ⟨hx, hy, hz⟩).intervalIntegrable)

private lemma box_deriv_axis_2 {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ} {f : (Fin 3 → ℝ) → ℝ}
    (hf_deriv : ∀ x ∈ [[a₀, b₀]], ∀ y ∈ [[a₁, b₁]], ∀ z ∈ [[a₂, b₂]],
      HasDerivAt (fun s ↦ f ![x, y, s]) (spacePartial 2 f ![x, y, z]) z)
    (hsp_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ spacePartial 2 f ![p.1, p.2.1, p.2.2])
      ([[a₀, b₀]] ×ˢ ([[a₁, b₁]] ×ˢ [[a₂, b₂]]))) :
    (∫ x in a₀..b₀, ∫ y in a₁..b₁, ∫ z in a₂..b₂, spacePartial 2 f ![x, y, z]) =
      ∫ x in a₀..b₀, ∫ y in a₁..b₁, (f ![x, y, b₂] - f ![x, y, a₂]) :=
  intervalIntegral.integral_congr fun x hx ↦ intervalIntegral.integral_congr fun y hy ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z hz ↦ hf_deriv x hx y hy z hz)
      ((hsp_cont.comp (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
        fun _ hz ↦ ⟨hx, hy, hz⟩).intervalIntegrable)

private lemma continuousOn_intervalIntegral_parametric {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {u : Set ℝ} (hu : IsOpen u) {K : Set X} (hK : IsCompact K)
    (a b : ℝ) (f : ℝ → X → ℝ → ℝ)
    (hf : ContinuousOn (fun p : (ℝ × X) × ℝ ↦ f p.1.1 p.1.2 p.2) ((u ×ˢ K) ×ˢ [[a, b]])) :
    ContinuousOn (fun q : ℝ × X ↦ ∫ z in a..b, f q.1 q.2 z) (u ×ˢ K) := by
  intro ⟨s₀, x₀⟩ ⟨hs₀, hx₀⟩
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds hs₀)
  let K₀ : Set (ℝ × X) := Metric.closedBall s₀ (δ / 2) ×ˢ K
  have hK₀_sub : K₀ ⊆ u ×ˢ K := fun ⟨_, x⟩ ⟨hs, hx⟩ ↦
    ⟨hδ_sub ((Metric.mem_closedBall.mp hs).trans_lt (half_lt_self hδ_pos)), hx⟩
  have hcont_K₀ : ContinuousOn (fun q : ℝ × X ↦ ∫ z in a..b, f q.1 q.2 z) K₀ :=
    continuousOn_intervalIntegral_of_continuousOn ((isCompact_closedBall s₀ (δ / 2)).prod hK)
      (hf.mono (prod_mono_left hK₀_sub) :
        ContinuousOn (Function.uncurry fun q : ℝ × X ↦ f q.1 q.2) (K₀ ×ˢ [[a, b]]))
  have hmem : K₀ ∈ 𝓝[u ×ˢ K] (s₀, x₀) := by
    rw [nhdsWithin_prod_eq]
    exact Filter.prod_mem_prod
      (mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds s₀ (half_pos hδ_pos)))
      self_mem_nhdsWithin
  exact (hcont_K₀ (s₀, x₀) ⟨Metric.mem_closedBall_self (half_pos hδ_pos).le, hx₀⟩).mono_left
    (nhdsWithin_le_of_mem hmem)

private lemma continuousOn_finset_sum_helper {X ι : Type*} [TopologicalSpace X]
    {s : Set X} (I : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ I, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i ∈ I, f i x) s := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a I ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a I)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma parametric_integral_step {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {u s_open : Set ℝ} (hu : IsOpen u) (hs_open : IsOpen s_open) (hs_sub : s_open ⊆ u)
    {K : Set X} (hK : IsCompact K) (a b B : ℝ) {F F' : ℝ → X → ℝ → ℝ}
    (hF : ContinuousOn (fun p : (ℝ × X) × ℝ ↦ F p.1.1 p.1.2 p.2) ((u ×ˢ K) ×ˢ [[a, b]]))
    (hF' : ContinuousOn (fun p : (ℝ × X) × ℝ ↦ F' p.1.1 p.1.2 p.2) ((u ×ˢ K) ×ˢ [[a, b]]))
    (hbd : ∀ r ∈ s_open, ∀ x ∈ K, ∀ z ∈ [[a, b]], ‖F' r x z‖ ≤ B)
    (hd : ∀ r ∈ s_open, ∀ x ∈ K, ∀ z ∈ [[a, b]], HasDerivAt (fun s ↦ F s x z) (F' r x z) r) :
    ContinuousOn (fun q : ℝ × X ↦ ∫ z in a..b, F q.1 q.2 z) (u ×ˢ K) ∧
      ContinuousOn (fun q : ℝ × X ↦ ∫ z in a..b, F' q.1 q.2 z) (u ×ˢ K) ∧
      (∀ s ∈ s_open, ∀ x ∈ K, ‖∫ z in a..b, F' s x z‖ ≤ |b - a| * B) ∧
      (∀ s ∈ s_open, ∀ x ∈ K,
        HasDerivAt (fun r ↦ ∫ z in a..b, F r x z) (∫ z in a..b, F' s x z) s) := by
  have hcF : ∀ r ∈ u, ∀ x ∈ K, ContinuousOn (fun z ↦ F r x z) [[a, b]] := fun r hr x hx ↦
    hF.comp (ContinuousOn.prodMk (f := fun _ : ℝ ↦ (r, x)) continuousOn_const
      (g := id) continuousOn_id) (fun _ hz ↦ ⟨⟨hr, hx⟩, hz⟩)
  have hcF' : ∀ r ∈ u, ∀ x ∈ K, ContinuousOn (fun z ↦ F' r x z) [[a, b]] := fun r hr x hx ↦
    hF'.comp (ContinuousOn.prodMk (f := fun _ : ℝ ↦ (r, x)) continuousOn_const
      (g := id) continuousOn_id) (fun _ hz ↦ ⟨⟨hr, hx⟩, hz⟩)
  refine ⟨continuousOn_intervalIntegral_parametric hu hK a b F hF,
    continuousOn_intervalIntegral_parametric hu hK a b F' hF',
    fun s hs x hx ↦ by
      simpa [mul_comm] using intervalIntegral.norm_integral_le_of_norm_le_const
        (fun z hz ↦ hbd s hs x hx z (uIoc_subset_uIcc hz)),
    fun s hs x hx ↦ (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun r z ↦ F r x z) (F' := fun r z ↦ F' r x z) (bound := fun _ ↦ B)
      (hs_open.mem_nhds hs)
      (by filter_upwards [hs_open.mem_nhds hs] with r hr
          exact (hcF r (hs_sub hr) x hx).intervalIntegrable.aestronglyMeasurable_restrict_uIoc)
      (hcF s (hs_sub hs) x hx).intervalIntegrable
      (hcF' s (hs_sub hs) x hx).intervalIntegrable.aestronglyMeasurable_restrict_uIoc
      (ae_of_all _ fun z hz r hr ↦ hbd r hr x hx z (uIoc_subset_uIcc hz))
      intervalIntegrable_const
      (ae_of_all _ fun z hz r hr ↦ hd r hr x hx z (uIoc_subset_uIcc hz))).2⟩

private lemma contDiffOn_timeDerivField_continuousOn {u : Set ℝ} {Ω : Set (Fin 3 → ℝ)}
    (hu : IsOpen u) {f : ℝ → (Fin 3 → ℝ) → ℝ}
    (hf : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 3 → ℝ) ↦ f p.1 p.2) (u ×ˢ Ω)) :
    ContinuousOn (fun q : ℝ × (Fin 3 → ℝ) ↦ timeDerivField f q.1 q.2) (u ×ˢ Ω) := by
  refine ((ContinuousLinearMap.apply ℝ ℝ 1).continuous.comp_continuousOn
    (hf.fderiv_left hu (n := 0)).continuousOn).congr fun q _ ↦ ?_
  change fderiv ℝ (fun r ↦ f r q.2) q.1 1 = deriv (fun r ↦ f r q.2) q.1
  rw [← fderiv_apply_one_eq_deriv]

private lemma contDiffOn_timeDerivField_hasDerivAt {u : Set ℝ} {Ω : Set (Fin 3 → ℝ)}
    (hu : IsOpen u) {f : ℝ → (Fin 3 → ℝ) → ℝ}
    (hf : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 3 → ℝ) ↦ f p.1 p.2) (u ×ˢ Ω))
    {s : ℝ} (hs : s ∈ u) {pt : Fin 3 → ℝ} (hpt : pt ∈ Ω) :
    HasDerivAt (fun r ↦ f r pt) (timeDerivField f s pt) s :=
  (((hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hr ↦ ⟨hr, hpt⟩).differentiableOn
    one_ne_zero s hs).differentiableAt (hu.mem_nhds hs)).hasDerivAt

private lemma hasDerivAt_iterated_cuboid_integral
    {xL xR yL yR zL zR t₀ : ℝ} {u : Set ℝ} {Ω : Set (Fin 3 → ℝ)}
    (hu : IsOpen u) (ht₀ : t₀ ∈ u)
    (hBΩ : {pt : Fin 3 → ℝ | pt 0 ∈ [[xL, xR]] ∧ pt 1 ∈ [[yL, yR]] ∧ pt 2 ∈ [[zL, zR]]} ⊆ Ω)
    {F F' : ℝ → (Fin 3 → ℝ) → ℝ}
    (hF_cont : ContinuousOn (Function.uncurry F) (u ×ˢ Ω))
    (hF'_cont : ContinuousOn (Function.uncurry F') (u ×ˢ Ω))
    (hF_deriv : ∀ s ∈ u, ∀ pt ∈ Ω, HasDerivAt (fun r ↦ F r pt) (F' s pt) s) :
    HasDerivAt
      (fun s ↦ ∫ x in xL..xR, ∫ y in yL..yR, ∫ z in zL..zR, F s ![x, y, z])
      (∫ x in xL..xR, ∫ y in yL..yR, ∫ z in zL..zR, F' t₀ ![x, y, z]) t₀ := by
  let boxMap : ℝ × ℝ × ℝ → Fin 3 → ℝ := fun p ↦ ![p.1, p.2.1, p.2.2]
  have hbox_cont : Continuous boxMap := continuous_pi fun i ↦ by
    fin_cases i
    · exact continuous_fst
    · exact continuous_fst.comp continuous_snd
    · exact continuous_snd.comp continuous_snd
  have hB_maps : ∀ p ∈ [[xL, xR]] ×ˢ ([[yL, yR]] ×ˢ [[zL, zR]]), boxMap p ∈ Ω :=
    fun ⟨_, _, _⟩ ⟨hx, hy, hz⟩ ↦ hBΩ ⟨hx, hy, hz⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds ht₀)
  let s_open : Set ℝ := Metric.ball t₀ (r / 2)
  let s_ball : Set ℝ := Metric.closedBall t₀ (r / 2)
  have hs_open_sub : s_open ⊆ u :=
    fun _ hs ↦ hr_sub ((Metric.mem_ball.mp hs).trans (half_lt_self hr_pos))
  have hs_ball_sub : s_ball ⊆ u :=
    fun _ hs ↦ hr_sub ((Metric.mem_closedBall.mp hs).trans_lt (half_lt_self hr_pos))
  obtain ⟨q₀, -, hq₀_max⟩ := ((isCompact_closedBall t₀ (r / 2)).prod
      (isCompact_uIcc.prod (isCompact_uIcc.prod isCompact_uIcc))).exists_isMaxOn
    ⟨(t₀, (xL, yL, zL)), Metric.mem_closedBall_self (half_pos hr_pos).le,
      left_mem_uIcc, left_mem_uIcc, left_mem_uIcc⟩
    (continuous_norm.comp_continuousOn (hF'_cont.comp (continuousOn_fst.prodMk
      (hbox_cont.continuousOn.comp continuousOn_snd fun _ _ ↦ Set.mem_univ _))
      fun ⟨_, _⟩ ⟨hs, hp⟩ ↦ ⟨hs_ball_sub hs, hB_maps _ hp⟩))
  obtain ⟨hΦ_c, hΦ'_c, hΦ'_bd, hΦ_d⟩ := parametric_integral_step hu Metric.isOpen_ball hs_open_sub
    (isCompact_uIcc.prod isCompact_uIcc) zL zR ‖F' q₀.1 (boxMap q₀.2)‖
    (F := fun s (q : ℝ × ℝ) z ↦ F s ![q.1, q.2, z])
    (F' := fun s (q : ℝ × ℝ) z ↦ F' s ![q.1, q.2, z])
    (hF_cont.comp (continuousOn_fst.fst.prodMk (hbox_cont.continuousOn.comp
      (continuousOn_fst.snd.fst.prodMk (continuousOn_fst.snd.snd.prodMk continuousOn_snd))
      fun _ _ ↦ Set.mem_univ _)) fun ⟨⟨_, ⟨_, _⟩⟩, _⟩ ⟨⟨hs, hx, hy⟩, hz⟩ ↦
        ⟨hs, hB_maps _ ⟨hx, hy, hz⟩⟩)
    (hF'_cont.comp (continuousOn_fst.fst.prodMk (hbox_cont.continuousOn.comp
      (continuousOn_fst.snd.fst.prodMk (continuousOn_fst.snd.snd.prodMk continuousOn_snd))
      fun _ _ ↦ Set.mem_univ _)) fun ⟨⟨_, ⟨_, _⟩⟩, _⟩ ⟨⟨hs, hx, hy⟩, hz⟩ ↦
        ⟨hs, hB_maps _ ⟨hx, hy, hz⟩⟩)
    (fun s hs ⟨x, y⟩ ⟨hx, hy⟩ z hz ↦ hq₀_max (show (s, (x, y, z)) ∈ s_ball ×ˢ _
      from ⟨Metric.ball_subset_closedBall hs, hx, hy, hz⟩))
    (fun s hs ⟨x, y⟩ ⟨hx, hy⟩ z hz ↦
      hF_deriv s (hs_open_sub hs) ![x, y, z] (hB_maps (x, y, z) ⟨hx, hy, hz⟩))
  obtain ⟨hΨ_c, hΨ'_c, hΨ'_bd, hΨ_d⟩ := parametric_integral_step hu Metric.isOpen_ball hs_open_sub
    isCompact_uIcc yL yR (|zR - zL| * ‖F' q₀.1 (boxMap q₀.2)‖)
    (F := fun s x y ↦ ∫ z in zL..zR, F s ![x, y, z])
    (F' := fun s x y ↦ ∫ z in zL..zR, F' s ![x, y, z])
    (hΦ_c.comp (continuousOn_fst.fst.prodMk (continuousOn_fst.snd.prodMk continuousOn_snd))
      fun ⟨⟨_, _⟩, _⟩ ⟨⟨hs, hx⟩, hy⟩ ↦ ⟨hs, hx, hy⟩)
    (hΦ'_c.comp (continuousOn_fst.fst.prodMk (continuousOn_fst.snd.prodMk continuousOn_snd))
      fun ⟨⟨_, _⟩, _⟩ ⟨⟨hs, hx⟩, hy⟩ ↦ ⟨hs, hx, hy⟩)
    (fun s hs x hx y hy ↦ hΦ'_bd s hs (x, y) ⟨hx, hy⟩)
    (fun s hs x hx y hy ↦ hΦ_d s hs (x, y) ⟨hx, hy⟩)
  obtain ⟨-, -, -, h_fin⟩ := parametric_integral_step hu Metric.isOpen_ball hs_open_sub
    isCompact_singleton xL xR (|yR - yL| * (|zR - zL| * ‖F' q₀.1 (boxMap q₀.2)‖))
    (F := fun s (_ : Unit) x ↦ ∫ y in yL..yR, ∫ z in zL..zR, F s ![x, y, z])
    (F' := fun s (_ : Unit) x ↦ ∫ y in yL..yR, ∫ z in zL..zR, F' s ![x, y, z])
    (hΨ_c.comp (continuousOn_fst.fst.prodMk continuousOn_snd)
      fun (q : (ℝ × Unit) × ℝ) (hq : q ∈ (u ×ˢ ({()} : Set Unit)) ×ˢ [[xL, xR]]) ↦
        ⟨hq.1.1, hq.2⟩)
    (hΨ'_c.comp (continuousOn_fst.fst.prodMk continuousOn_snd)
      fun (q : (ℝ × Unit) × ℝ) (hq : q ∈ (u ×ˢ ({()} : Set Unit)) ×ˢ [[xL, xR]]) ↦
        ⟨hq.1.1, hq.2⟩)
    (fun s hs _ _ x hx ↦ hΨ'_bd s hs x hx)
    (fun s hs _ _ x hx ↦ hΨ_d s hs x hx)
  exact h_fin t₀ (Metric.mem_ball_self (half_pos hr_pos)) () (Set.mem_singleton ())

private lemma cuboid_divergence_eq_boundaryFlux
    {xL xR yL yR zL zR : ℝ} {Ω : Set (Fin 3 → ℝ)} (hΩ : IsOpen Ω)
    (hBΩ : {pt : Fin 3 → ℝ | pt 0 ∈ [[xL, xR]] ∧ pt 1 ∈ [[yL, yR]] ∧ pt 2 ∈ [[zL, zR]]} ⊆ Ω)
    {flux : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hflux_c1 : ∀ j : Fin 3, ContDiffOn ℝ 1 (fun pt ↦ flux pt j) Ω) :
    (∫ x in xL..xR, ∫ y in yL..yR, ∫ z in zL..zR,
        ∑ j : Fin 3, spacePartial j (fun pt ↦ flux pt j) ![x, y, z]) =
      (∫ y in yL..yR, ∫ z in zL..zR, (flux ![xR, y, z] 0 - flux ![xL, y, z] 0)) +
        (∫ x in xL..xR, ∫ z in zL..zR, (flux ![x, yR, z] 1 - flux ![x, yL, z] 1)) +
        (∫ x in xL..xR, ∫ y in yL..yR, (flux ![x, y, zR] 2 - flux ![x, y, zL] 2)) := by
  let boxMap : ℝ × ℝ × ℝ → Fin 3 → ℝ := fun p ↦ ![p.1, p.2.1, p.2.2]
  have hbox_cont : Continuous boxMap := continuous_pi fun i ↦ by
    fin_cases i
    · exact continuous_fst
    · exact continuous_fst.comp continuous_snd
    · exact continuous_snd.comp continuous_snd
  have hB_maps : ∀ p ∈ [[xL, xR]] ×ˢ ([[yL, yR]] ×ˢ [[zL, zR]]), boxMap p ∈ Ω :=
    fun ⟨_, _, _⟩ ⟨hx, hy, hz⟩ ↦ hBΩ ⟨hx, hy, hz⟩
  have hsp_cont : ∀ j : Fin 3, ContinuousOn
      (fun p : ℝ × ℝ × ℝ ↦ spacePartial j (fun pt ↦ flux pt j) (boxMap p))
      ([[xL, xR]] ×ˢ ([[yL, yR]] ×ˢ [[zL, zR]])) := fun j ↦ by
    have hfd := ((hflux_c1 j).continuousOn_fderiv_of_isOpen hΩ (le_refl 1)).clm_apply
      (g := fun _ ↦ Pi.single j (1 : ℝ)) continuousOn_const
    exact (hfd.congr fun pt hpt ↦ (fderiv_single_eq_deriv_update j
      (((hflux_c1 j).differentiableOn one_ne_zero pt hpt).differentiableAt
        (hΩ.mem_nhds hpt))).symm).comp hbox_cont.continuousOn hB_maps
  have hhd : ∀ j : Fin 3, ∀ pt ∈ Ω,
      HasDerivAt (fun s ↦ flux (Function.update pt j s) j)
        (spacePartial j (fun y ↦ flux y j) pt) (pt j) := fun j pt hpt ↦ by
    have hd := ((hflux_c1 j).differentiableOn one_ne_zero pt hpt).differentiableAt
      (hΩ.mem_nhds hpt)
    have hcomp := hasDerivAt_comp_update j hd
    rwa [fderiv_single_eq_deriv_update j hd] at hcomp
  have hint_j : ∀ j : Fin 3, ∀ x ∈ [[xL, xR]], ∀ y ∈ [[yL, yR]],
      IntervalIntegrable (fun z ↦ spacePartial j (fun pt ↦ flux pt j) ![x, y, z]) volume zL zR :=
    fun j x hx y hy ↦ ((hsp_cont j).comp
      (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
      fun z hz ↦ ⟨hx, hy, hz⟩).intervalIntegrable
  have hint_yz : ∀ j : Fin 3, ∀ x ∈ [[xL, xR]],
      IntervalIntegrable (fun y ↦ ∫ z in zL..zR, spacePartial j (fun pt ↦ flux pt j) ![x, y, z])
        volume yL yR := fun j x hx ↦ by
    have hyz : ContinuousOn (Function.uncurry fun y z ↦
        spacePartial j (fun pt ↦ flux pt j) ![x, y, z]) ([[yL, yR]] ×ˢ [[zL, zR]]) :=
      (hsp_cont j).comp (continuousOn_const.prodMk (continuousOn_fst.prodMk continuousOn_snd))
        fun (p : ℝ × ℝ) hp ↦ ⟨hx, hp.1, hp.2⟩
    exact (continuousOn_intervalIntegral_of_continuousOn isCompact_uIcc hyz).intervalIntegrable
  have hint_xyz : ∀ j : Fin 3,
      IntervalIntegrable (fun x ↦ ∫ y in yL..yR, ∫ z in zL..zR,
        spacePartial j (fun pt ↦ flux pt j) ![x, y, z]) volume xL xR := fun j ↦ by
    have hxyz : ContinuousOn (Function.uncurry fun q : ℝ × ℝ ↦
        fun z ↦ spacePartial j (fun pt ↦ flux pt j) ![q.1, q.2, z])
        (([[xL, xR]] ×ˢ [[yL, yR]]) ×ˢ [[zL, zR]]) :=
      (hsp_cont j).comp (continuousOn_fst.fst.prodMk (continuousOn_fst.snd.prodMk
        continuousOn_snd)) fun (q : (ℝ × ℝ) × ℝ) hq ↦ ⟨hq.1.1, hq.1.2, hq.2⟩
    exact (continuousOn_intervalIntegral_of_continuousOn isCompact_uIcc
      (continuousOn_intervalIntegral_of_continuousOn (isCompact_uIcc.prod isCompact_uIcc)
        hxyz)).intervalIntegrable
  rw [intervalIntegral.integral_congr fun x hx ↦ by
      rw [intervalIntegral.integral_congr fun y hy ↦ by
          simp only [Fin.sum_univ_three]
          rw [intervalIntegral.integral_add ((hint_j 0 x hx y hy).add (hint_j 1 x hx y hy))
            (hint_j 2 x hx y hy), intervalIntegral.integral_add (hint_j 0 x hx y hy)
            (hint_j 1 x hx y hy)],
        intervalIntegral.integral_add ((hint_yz 0 x hx).add (hint_yz 1 x hx)) (hint_yz 2 x hx),
        intervalIntegral.integral_add (hint_yz 0 x hx) (hint_yz 1 x hx)],
    intervalIntegral.integral_add ((hint_xyz 0).add (hint_xyz 1)) (hint_xyz 2),
    intervalIntegral.integral_add (hint_xyz 0) (hint_xyz 1),
    box_deriv_axis_0 (fun x hx y hy z hz ↦ by
      simpa [fun s ↦ show Function.update (![x, y, z] : Fin 3 → ℝ) 0 s = ![s, y, z] by
          ext i; fin_cases i <;> rfl] using hhd 0 ![x, y, z] (hBΩ ⟨hx, hy, hz⟩)) (hsp_cont 0),
    box_deriv_axis_1 (fun x hx y hy z hz ↦ by
      simpa [fun s ↦ show Function.update (![x, y, z] : Fin 3 → ℝ) 1 s = ![x, s, z] by
          ext i; fin_cases i <;> rfl] using hhd 1 ![x, y, z] (hBΩ ⟨hx, hy, hz⟩)) (hsp_cont 1),
    box_deriv_axis_2 (fun x hx y hy z hz ↦ by
      simpa [fun s ↦ show Function.update (![x, y, z] : Fin 3 → ℝ) 2 s = ![x, y, s] by
          ext i; fin_cases i <;> rfl] using hhd 2 ![x, y, z] (hBΩ ⟨hx, hy, hz⟩)) (hsp_cont 2)]

/-- Continuous 3D cuboid physical energy rate theorem: under `C¹` spatiotemporal regularity on
an open spatial neighborhood `Ω` containing the closed cuboid
`B = [[xL, xR]] × [[yL, yR]] × [[zL, zR]]`, symmetric stress `σ`, a symmetric compliance tensor
`S` inverting `C` on symmetric matrices, and the anisotropic elastic wave PDE on `B`,
`HasDerivAt (continuousEnergy3D xL xR yL yR zL zR ρ S v σ)
(cuboidBoundaryFlux xL xR yL yR zL zR v σ t₀) t₀`. -/
theorem hasDerivAt_continuousEnergy3D {xL xR yL yR zL zR t₀ : ℝ} {u : Set ℝ} {Ω : Set (Fin 3 → ℝ)}
    (hu : IsOpen u) (ht₀ : t₀ ∈ u) (hΩ : IsOpen Ω)
    (hBΩ : {pt : Fin 3 → ℝ | pt 0 ∈ [[xL, xR]] ∧ pt 1 ∈ [[yL, yR]] ∧ pt 2 ∈ [[zL, zR]]} ⊆ Ω)
    {ρ : (Fin 3 → ℝ) → ℝ} {C S : (Fin 3 → ℝ) → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ}
    {v : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {σ : ℝ → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    (hρ : ContinuousOn ρ Ω) (hS_cont : ∀ i j k l, ContinuousOn (fun pt ↦ S pt i j k l) Ω)
    (hv_t : ∀ i, ContDiffOn ℝ 1 (fun p : ℝ × (Fin 3 → ℝ) ↦ v p.1 p.2 i) (u ×ˢ Ω))
    (hσ_t : ∀ i j, ContDiffOn ℝ 1 (fun p : ℝ × (Fin 3 → ℝ) ↦ σ p.1 p.2 i j) (u ×ˢ Ω))
    (hv_x : ∀ i, ContDiffOn ℝ 1 (fun pt ↦ v t₀ pt i) Ω)
    (hσ_x : ∀ i j, ContDiffOn ℝ 1 (fun pt ↦ σ t₀ pt i j) Ω)
    (hsym_σ : ∀ s pt, (σ s pt).IsSymm)
    (hsym_S_major : ∀ pt i j k l, S pt i j k l = S pt k l i j)
    (hinv : ∀ pt ∈ {pt : Fin 3 → ℝ | pt 0 ∈ [[xL, xR]] ∧ pt 1 ∈ [[yL, yR]] ∧
        pt 2 ∈ [[zL, zR]]},
      ∀ (M : Matrix (Fin 3) (Fin 3) ℝ), M.IsSymm → ∀ k l,
        ∑ i : Fin 3, ∑ j : Fin 3, S pt k l i j *
          (∑ p : Fin 3, ∑ q : Fin 3, C pt i j p q * M p q) = M k l)
    (hpde : ∀ pt ∈ {pt : Fin 3 → ℝ | pt 0 ∈ [[xL, xR]] ∧ pt 1 ∈ [[yL, yR]] ∧
        pt 2 ∈ [[zL, zR]]},
      AnisotropicWavePDE ρ C v σ t₀ pt) :
    HasDerivAt (continuousEnergy3D xL xR yL yR zL zR ρ S v σ)
      (cuboidBoundaryFlux xL xR yL yR zL zR v σ t₀) t₀ := by
  let Ept : ℝ → (Fin 3 → ℝ) → ℝ := fun s pt ↦
    (1 / 2 : ℝ) * (ρ pt * ∑ i : Fin 3, (v s pt i) ^ 2 + complianceQuadForm (S pt) (σ s pt))
  let dEpt : ℝ → (Fin 3 → ℝ) → ℝ := fun s pt ↦
    (1 / 2 : ℝ) * (ρ pt * ∑ i : Fin 3, 2 * v s pt i * timeDerivField (fun r w ↦ v r w i) s pt +
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        S pt i j k l * (timeDerivField (fun r w ↦ σ r w i j) s pt * σ s pt k l +
          σ s pt i j * timeDerivField (fun r w ↦ σ r w k l) s pt))
  have hρ_q : ContinuousOn (fun q : ℝ × (Fin 3 → ℝ) ↦ ρ q.2) (u ×ˢ Ω) :=
    hρ.comp continuousOn_snd fun _ h ↦ h.2
  have hS_q : ∀ i j k l, ContinuousOn (fun q : ℝ × (Fin 3 → ℝ) ↦ S q.2 i j k l) (u ×ˢ Ω) :=
    fun i j k l ↦ (hS_cont i j k l).comp continuousOn_snd fun _ h ↦ h.2
  have hEpt_cont : ContinuousOn (Function.uncurry Ept) (u ×ˢ Ω) :=
    continuousOn_const.mul ((hρ_q.mul
      (continuousOn_finset_sum_helper _ fun i _ ↦ (hv_t i).continuousOn.pow 2)).add
      (continuousOn_finset_sum_helper _ fun i _ ↦ continuousOn_finset_sum_helper _ fun j _ ↦
        continuousOn_finset_sum_helper _ fun k _ ↦ continuousOn_finset_sum_helper _ fun l _ ↦
          (((hσ_t i j).continuousOn.mul (hS_q i j k l)).mul (hσ_t k l).continuousOn)))
  have hdEpt_cont : ContinuousOn (Function.uncurry dEpt) (u ×ˢ Ω) := by
    have hvt := fun i ↦ contDiffOn_timeDerivField_continuousOn hu (f := fun r w ↦ v r w i) (hv_t i)
    have hσt := fun i j ↦
      contDiffOn_timeDerivField_continuousOn hu (f := fun r w ↦ σ r w i j) (hσ_t i j)
    refine continuousOn_const.mul ((hρ_q.mul (continuousOn_finset_sum_helper _ fun i _ ↦
      (continuousOn_const.mul (hv_t i).continuousOn).mul (hvt i))).add
      (continuousOn_finset_sum_helper _ fun i _ ↦ continuousOn_finset_sum_helper _ fun j _ ↦
        continuousOn_finset_sum_helper _ fun k _ ↦ continuousOn_finset_sum_helper _ fun l _ ↦
          (hS_q i j k l).mul (((hσt i j).mul (hσ_t k l).continuousOn).add
            ((hσ_t i j).continuousOn.mul (hσt k l)))))
  have hEpt_deriv : ∀ s ∈ u, ∀ pt ∈ Ω, HasDerivAt (fun r ↦ Ept r pt) (dEpt s pt) s :=
    fun s hs pt hpt ↦ by
      have hvt_d := fun i ↦
        contDiffOn_timeDerivField_hasDerivAt hu (f := fun r w ↦ v r w i) (hv_t i) hs hpt
      have hσt_d := fun i j ↦
        contDiffOn_timeDerivField_hasDerivAt hu (f := fun r w ↦ σ r w i j) (hσ_t i j) hs hpt
      have hkin : HasDerivAt (fun r ↦ ρ pt * ∑ i : Fin 3, (v r pt i) ^ 2)
          (ρ pt * ∑ i : Fin 3, 2 * v s pt i * timeDerivField (fun r w ↦ v r w i) s pt) s :=
        HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun i _ ↦ by
          convert (hvt_d i).pow 2 using 1; ring)
      have hpot : HasDerivAt (fun r ↦ complianceQuadForm (S pt) (σ r pt))
          (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, S pt i j k l *
            (timeDerivField (fun r w ↦ σ r w i j) s pt * σ s pt k l +
              σ s pt i j * timeDerivField (fun r w ↦ σ r w k l) s pt)) s := by
        simp only [complianceQuadForm_def]
        refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
          HasDerivAt.fun_sum fun k _ ↦ HasDerivAt.fun_sum fun l _ ↦ ?_
        convert (hσt_d i j).fun_mul ((hσt_d k l).const_mul (S pt i j k l)) using 1
        · ext r; ring
        · ring
      exact (hkin.add hpot).const_mul (1 / 2 : ℝ)
  have hbox_deriv := hasDerivAt_iterated_cuboid_integral hu ht₀ hBΩ hEpt_cont hdEpt_cont hEpt_deriv
  let fluxPt : (Fin 3 → ℝ) → Fin 3 → ℝ := fun pt j ↦ ∑ i : Fin 3, v t₀ pt i * σ t₀ pt i j
  have hpt_div : ∀ pt ∈ {pt : Fin 3 → ℝ | pt 0 ∈ [[xL, xR]] ∧ pt 1 ∈ [[yL, yR]] ∧
      pt 2 ∈ [[zL, zR]]},
      dEpt t₀ pt = ∑ j : Fin 3, spacePartial j (fun y ↦ fluxPt y j) pt := fun pt hpt ↦ by
    have hptΩ : pt ∈ Ω := hBΩ hpt
    exact (hEpt_deriv t₀ ht₀ pt hptΩ).unique <| pointwise_energy_rate_eq_divergence
      (hsym_σ := fun s ↦ hsym_σ s pt) (hsym_S_major := hsym_S_major pt)
      (hinv := hinv pt hpt)
      (fun i ↦ (contDiffOn_timeDerivField_hasDerivAt hu (f := fun r w ↦ v r w i)
        (hv_t i) ht₀ hptΩ).differentiableAt)
      (fun i j ↦ (contDiffOn_timeDerivField_hasDerivAt hu (f := fun r w ↦ σ r w i j)
        (hσ_t i j) ht₀ hptΩ).differentiableAt)
      (fun i j ↦ (hasDerivAt_comp_update j (((hv_x i).differentiableOn one_ne_zero pt hptΩ)
        |>.differentiableAt (hΩ.mem_nhds hptΩ))).differentiableAt)
      (fun i j ↦ (hasDerivAt_comp_update j (((hσ_x i j).differentiableOn one_ne_zero pt hptΩ)
        |>.differentiableAt (hΩ.mem_nhds hptΩ))).differentiableAt)
      (hpde pt hpt)
  have hflux_eq :
      (∫ x in xL..xR, ∫ y in yL..yR, ∫ z in zL..zR, dEpt t₀ ![x, y, z]) =
        cuboidBoundaryFlux xL xR yL yR zL zR v σ t₀ := by
    rw [intervalIntegral.integral_congr fun x hx ↦ intervalIntegral.integral_congr fun y hy ↦
        intervalIntegral.integral_congr fun z hz ↦ hpt_div ![x, y, z] ⟨hx, hy, hz⟩,
      cuboid_divergence_eq_boundaryFlux hΩ hBΩ
        fun j ↦ ContDiffOn.sum fun i _ ↦ (hv_x i).mul (hσ_x i j)]
    simp only [cuboidBoundaryFlux]; simp_rw [← Finset.sum_sub_distrib]
  have hE_eq : (fun s ↦ ∫ x in xL..xR, ∫ y in yL..yR, ∫ z in zL..zR, Ept s ![x, y, z]) =
      continuousEnergy3D xL xR yL yR zL zR ρ S v σ := by
    ext s
    change (∫ x in xL..xR, ∫ y in yL..yR, ∫ z in zL..zR,
        (1 / 2 : ℝ) * (ρ ![x, y, z] * ∑ i : Fin 3, (v s ![x, y, z] i) ^ 2 +
          complianceQuadForm (S ![x, y, z]) (σ s ![x, y, z]))) =
      (1 / 2 : ℝ) * ∫ x in xL..xR, ∫ y in yL..yR, ∫ z in zL..zR,
        (ρ ![x, y, z] * ∑ i : Fin 3, (v s ![x, y, z] i) ^ 2 +
          complianceQuadForm (S ![x, y, z]) (σ s ![x, y, z]))
    simp only [intervalIntegral.integral_const_mul]
  rwa [hE_eq, hflux_eq] at hbox_deriv

/-- Free-surface 3D cuboid energy conservation: when all boundary tractions vanish on the six
faces of `[xL, xR] × [yL, yR] × [zL, zR]`, the time derivative of `continuousEnergy3D` is zero. -/
theorem hasDerivAt_continuousEnergy3D_freeSurface {xL xR yL yR zL zR t₀ : ℝ} {u : Set ℝ}
    {Ω : Set (Fin 3 → ℝ)} (hu : IsOpen u) (ht₀ : t₀ ∈ u) (hΩ : IsOpen Ω)
    (hBΩ : {pt : Fin 3 → ℝ | pt 0 ∈ [[xL, xR]] ∧ pt 1 ∈ [[yL, yR]] ∧ pt 2 ∈ [[zL, zR]]} ⊆ Ω)
    {ρ : (Fin 3 → ℝ) → ℝ}
    {C S : (Fin 3 → ℝ) → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ}
    {v : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {σ : ℝ → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    (hρ : ContinuousOn ρ Ω)
    (hS_cont : ∀ i j k l, ContinuousOn (fun pt ↦ S pt i j k l) Ω)
    (hv_t : ∀ i, ContDiffOn ℝ 1 (fun p : ℝ × (Fin 3 → ℝ) ↦ v p.1 p.2 i) (u ×ˢ Ω))
    (hσ_t : ∀ i j, ContDiffOn ℝ 1 (fun p : ℝ × (Fin 3 → ℝ) ↦ σ p.1 p.2 i j) (u ×ˢ Ω))
    (hv_x : ∀ i, ContDiffOn ℝ 1 (fun pt ↦ v t₀ pt i) Ω)
    (hσ_x : ∀ i j, ContDiffOn ℝ 1 (fun pt ↦ σ t₀ pt i j) Ω)
    (hsym_σ : ∀ s pt, (σ s pt).IsSymm)
    (hsym_S_major : ∀ pt i j k l, S pt i j k l = S pt k l i j)
    (hinv : ∀ pt ∈ {pt : Fin 3 → ℝ | pt 0 ∈ [[xL, xR]] ∧ pt 1 ∈ [[yL, yR]] ∧
        pt 2 ∈ [[zL, zR]]},
      ∀ (M : Matrix (Fin 3) (Fin 3) ℝ), M.IsSymm → ∀ k l,
        ∑ i : Fin 3, ∑ j : Fin 3, S pt k l i j *
          (∑ p : Fin 3, ∑ q : Fin 3, C pt i j p q * M p q) = M k l)
    (hpde : ∀ pt ∈ {pt : Fin 3 → ℝ | pt 0 ∈ [[xL, xR]] ∧ pt 1 ∈ [[yL, yR]] ∧
        pt 2 ∈ [[zL, zR]]},
      AnisotropicWavePDE ρ C v σ t₀ pt)
    (hflux_zero : cuboidBoundaryFlux xL xR yL yR zL zR v σ t₀ = 0) :
    HasDerivAt (continuousEnergy3D xL xR yL yR zL zR ρ S v σ) 0 t₀ := by
  simpa [hflux_zero] using hasDerivAt_continuousEnergy3D hu ht₀ hΩ hBΩ hρ hS_cont hv_t hσ_t
    hv_x hσ_x hsym_σ hsym_S_major hinv hpde

/-- Non-vacuity witness for the 3D isotropic elastic wave PDE on `[0, 1]³` with `ρ = 1`, `λ = 0`,
`μ = 1`: a longitudinal standing P-wave `v(t, x) = ![cos(π x₀) cos(√2 π t), 0, 0]`,
`σ_{00}(t, x) = - √2 sin(π x₀) sin(√2 π t)` (and `0` elsewhere) satisfies
`AnisotropicWavePDE`, zero outward boundary flux, and constant 3D energy across time. -/
theorem isotropicWavePDE_3D_witness (t₁ t₂ : ℝ) (ht : t₁ ≤ t₂) :
    let lam : ℝ := 0
    let mu : ℝ := 1
    let c : ℝ := Real.sqrt 2
    let v : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
      fun t pt ↦ ![Real.cos (Real.pi * pt 0) * Real.cos (c * Real.pi * t), 0, 0]
    let σ : ℝ → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ :=
      fun t pt ↦ Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then - c * Real.sin (Real.pi * pt 0) * Real.sin (c * Real.pi * t)
        else 0
    (∀ s pt, (σ s pt).IsSymm) ∧
      (∀ t pt, AnisotropicWavePDE (fun _ ↦ 1) (fun _ ↦ isotropicStiffness lam mu) v σ t pt) ∧
      (∀ t, cuboidBoundaryFlux 0 1 0 1 0 1 v σ t = 0) ∧
      continuousEnergy3D 0 1 0 1 0 1 (fun _ ↦ 1)
          (fun _ ↦ isotropicCompliance lam mu) v σ t₂ =
        continuousEnergy3D 0 1 0 1 0 1 (fun _ ↦ 1)
          (fun _ ↦ isotropicCompliance lam mu) v σ t₁ := by
  intro lam mu c v σ
  have hsym : ∀ s pt, (σ s pt).IsSymm := fun s pt ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [σ]
  have hpde : ∀ t pt, AnisotropicWavePDE (fun _ ↦ 1) (fun _ ↦ isotropicStiffness lam mu)
      v σ t pt := fun t pt ↦ by
    have hsp_v00 : spacePartial 0 (fun y ↦ v t y 0) pt =
        - Real.pi * Real.sin (Real.pi * pt 0) * Real.cos (c * Real.pi * t) := by
      have hd : HasDerivAt (fun s ↦ v t (Function.update pt 0 s) 0)
          (- Real.pi * Real.sin (Real.pi * pt 0) * Real.cos (c * Real.pi * t)) (pt 0) := by
        convert ((Real.hasDerivAt_cos (Real.pi * pt 0)).comp (pt 0)
          (hasDerivAt_const_mul Real.pi)).mul_const (Real.cos (c * Real.pi * t)) using 1
        · ext s; simp [v]
        · ring
      exact hd.deriv
    have hsp_v_zero : ∀ i j : Fin 3, (i ≠ 0 ∨ j ≠ 0) → spacePartial j (fun y ↦ v t y i) pt = 0 := by
      rintro i j (hi | hj)
      · have : (fun s ↦ v t (Function.update pt j s) i) = fun _ ↦ 0 := by
          ext s; fin_cases i <;> simp_all [v]
        rw [spacePartial_def, this, deriv_const']
      · have : (fun s ↦ v t (Function.update pt j s) i) = fun _ ↦ v t pt i := by
          ext s; fin_cases j <;> simp_all [v]
        rw [spacePartial_def, this, deriv_const']
    have hsp_σ00 : spacePartial 0 (fun y ↦ σ t y 0 0) pt =
        - c * Real.pi * Real.cos (Real.pi * pt 0) * Real.sin (c * Real.pi * t) := by
      have hd : HasDerivAt (fun s ↦ σ t (Function.update pt 0 s) 0 0)
          (- c * Real.pi * Real.cos (Real.pi * pt 0) * Real.sin (c * Real.pi * t)) (pt 0) := by
        convert (((Real.hasDerivAt_sin (Real.pi * pt 0)).comp (pt 0)
          (hasDerivAt_const_mul Real.pi)).const_mul (- c)).mul_const
          (Real.sin (c * Real.pi * t)) using 1
        · ext s; simp [σ, mul_assoc]
        · ring
      exact hd.deriv
    have hsp_σ_zero : ∀ i j k : Fin 3, (i ≠ 0 ∨ j ≠ 0 ∨ k ≠ 0) →
        spacePartial k (fun y ↦ σ t y i j) pt = 0 := by
      rintro i j k (hi | hj | hk)
      · have : (fun s ↦ σ t (Function.update pt k s) i j) = fun _ ↦ 0 := by ext s; simp [σ, hi]
        rw [spacePartial_def, this, deriv_const']
      · have : (fun s ↦ σ t (Function.update pt k s) i j) = fun _ ↦ 0 := by ext s; simp [σ, hj]
        rw [spacePartial_def, this, deriv_const']
      · have : (fun s ↦ σ t (Function.update pt k s) i j) = fun _ ↦ σ t pt i j := by
          ext s; simp [σ, Function.update_of_ne hk.symm]
        rw [spacePartial_def, this, deriv_const']
    refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
    · have hdt0 : timeDerivField (fun s y ↦ v s y 0) t pt =
          - c * Real.pi * Real.cos (Real.pi * pt 0) * Real.sin (c * Real.pi * t) := by
        have hd : HasDerivAt (fun s ↦ v s pt 0)
            (- c * Real.pi * Real.cos (Real.pi * pt 0) * Real.sin (c * Real.pi * t)) t := by
          convert ((Real.hasDerivAt_cos (c * Real.pi * t)).comp t
            (hasDerivAt_const_mul (c * Real.pi))).const_mul (Real.cos (Real.pi * pt 0)) using 1
          · ext s; simp [v, mul_comm]
          · ring
        exact hd.deriv
      have hdt1 : timeDerivField (fun s y ↦ v s y 1) t pt = 0 := by
        rw [timeDerivField_def]; simp [v]
      have hdt2 : timeDerivField (fun s y ↦ v s y 2) t pt = 0 := by
        rw [timeDerivField_def]; simp [v]
      fin_cases i <;> simp only [Fin.sum_univ_three]
      · have h01 : spacePartial 1 (fun y ↦ σ t y 0 1) pt = 0 :=
          hsp_σ_zero 0 1 1 (Or.inr (Or.inl one_ne_zero))
        have h02 : spacePartial 2 (fun y ↦ σ t y 0 2) pt = 0 :=
          hsp_σ_zero 0 2 2 (Or.inr (Or.inl (by decide)))
        have h0 : 1 * timeDerivField (fun s y ↦ v s y 0) t pt =
            spacePartial 0 (fun y ↦ σ t y 0 0) pt + spacePartial 1 (fun y ↦ σ t y 0 1) pt +
              spacePartial 2 (fun y ↦ σ t y 0 2) pt := by
          rw [hdt0, hsp_σ00, h01, h02]; ring
        exact h0
      · have h1 : 1 * timeDerivField (fun s y ↦ v s y 1) t pt =
            spacePartial 0 (fun y ↦ σ t y 1 0) pt + spacePartial 1 (fun y ↦ σ t y 1 1) pt +
              spacePartial 2 (fun y ↦ σ t y 1 2) pt := by
          rw [hdt1, hsp_σ_zero 1 0 0 (Or.inl one_ne_zero),
            hsp_σ_zero 1 1 1 (Or.inl one_ne_zero), hsp_σ_zero 1 2 2 (Or.inl one_ne_zero)]
          ring
        exact h1
      · have h2 : 1 * timeDerivField (fun s y ↦ v s y 2) t pt =
            spacePartial 0 (fun y ↦ σ t y 2 0) pt + spacePartial 1 (fun y ↦ σ t y 2 1) pt +
              spacePartial 2 (fun y ↦ σ t y 2 2) pt := by
          rw [hdt2, hsp_σ_zero 2 0 0 (Or.inl (by decide)),
            hsp_σ_zero 2 1 1 (Or.inl (by decide)), hsp_σ_zero 2 2 2 (Or.inl (by decide))]
          ring
        exact h2
    · rw [isotropicStiffness_contract_strainRate]
      have hdt00 : timeDerivField (fun s y ↦ σ s y 0 0) t pt =
          - c ^ 2 * Real.pi * Real.sin (Real.pi * pt 0) * Real.cos (c * Real.pi * t) := by
        have hd : HasDerivAt (fun s ↦ σ s pt 0 0)
            (- c ^ 2 * Real.pi * Real.sin (Real.pi * pt 0) * Real.cos (c * Real.pi * t)) t := by
          convert ((Real.hasDerivAt_sin (c * Real.pi * t)).comp t
            (hasDerivAt_const_mul (c * Real.pi))).const_mul (- c * Real.sin (Real.pi * pt 0))
            using 1
          · ext s; simp [σ, mul_assoc]
          · ring
        exact hd.deriv
      have hc2 : c ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      fin_cases i <;> fin_cases j
      · have h00 : timeDerivField (fun s y ↦ σ s y 0 0) t pt =
            (if (0 : Fin 3) = 0 then lam * ∑ k : Fin 3, spacePartial k (fun y ↦ v t y k) pt
              else 0) + mu * (spacePartial 0 (fun y ↦ v t y 0) pt +
              spacePartial 0 (fun y ↦ v t y 0) pt) := by
          simp only [Fin.sum_univ_three, ↓reduceIte]
          rw [hdt00, hc2, hsp_v00, hsp_v_zero 1 1 (Or.inl one_ne_zero),
            hsp_v_zero 2 2 (Or.inl (by decide))]
          simp only [lam, mu]; ring
        exact h00
      all_goals
        rw [timeDerivField_def]
        simp [σ, Fin.sum_univ_three, hsp_v00, hsp_v_zero, lam, mu]
  have hflux : ∀ t, cuboidBoundaryFlux 0 1 0 1 0 1 v σ t = 0 := fun t ↦ by
    simp [cuboidBoundaryFlux, v, σ, Real.sin_zero, Real.sin_pi]
  refine ⟨hsym, hpde, hflux, is_const_on_Icc_of_hasDerivAt_zero ht fun t _ ↦ ?_⟩
  have hproj : ContDiff ℝ 1 (fun pt : Fin 3 → ℝ ↦ pt 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).contDiff
  have hv_t : ∀ i, ContDiffOn ℝ 1 (fun p : ℝ × (Fin 3 → ℝ) ↦ v p.1 p.2 i) (univ ×ˢ univ) :=
    fun i ↦ by
      fin_cases i
      · exact ((ContDiff.cos (contDiff_const.mul (hproj.comp contDiff_snd))).mul
          (ContDiff.cos (contDiff_const.mul contDiff_fst))).contDiffOn
      all_goals exact contDiffOn_const
  have hσ_t : ∀ i j, ContDiffOn ℝ 1 (fun p : ℝ × (Fin 3 → ℝ) ↦ σ p.1 p.2 i j)
      (univ ×ˢ univ) := fun i j ↦ by
    fin_cases i <;> fin_cases j
    · exact ((contDiff_const.mul (ContDiff.sin (contDiff_const.mul
        (hproj.comp contDiff_snd)))).mul
        (ContDiff.sin (contDiff_const.mul contDiff_fst))).contDiffOn
    all_goals exact contDiffOn_const
  have hv_x : ∀ i, ContDiffOn ℝ 1 (fun pt ↦ v t pt i) univ := fun i ↦ by
    fin_cases i
    · exact ((ContDiff.cos (contDiff_const.mul hproj)).mul contDiff_const).contDiffOn
    all_goals exact contDiffOn_const
  have hσ_x : ∀ i j, ContDiffOn ℝ 1 (fun pt ↦ σ t pt i j) univ := fun i j ↦ by
    fin_cases i <;> fin_cases j
    · exact ((contDiff_const.mul (ContDiff.sin (contDiff_const.mul hproj))).mul
        contDiff_const).contDiffOn
    all_goals exact contDiffOn_const
  exact hasDerivAt_continuousEnergy3D_freeSurface isOpen_univ (mem_univ t) isOpen_univ
    (subset_univ _) continuousOn_const (fun _ _ _ _ ↦ continuousOn_const)
    hv_t hσ_t hv_x hσ_x hsym (fun _ ↦ isotropicCompliance_major_symm lam mu)
    (fun _ _ M hM k l ↦
      compliance_stiffness_cancel_left lam mu one_ne_zero (by norm_num [lam, mu]) M hM k l)
    (fun pt _ ↦ hpde t pt) (hflux t)

end ContinuousEnergy3D

end Papers.arxiv_2012_13863
