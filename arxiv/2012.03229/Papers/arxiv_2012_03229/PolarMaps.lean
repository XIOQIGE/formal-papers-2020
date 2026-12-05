module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hendrik Speleers, Deepesh Toshniwal, "A
   general class of $C^1$ smooth rational splines: Application to construction of exact ellipses
   and ellipsoids", arXiv:2012.03229, https://arxiv.org/abs/2012.03229. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_03229.TensorProductBasis
public import PaperLib.Geometry.Euclidean.Barycentric
public import Mathlib.Analysis.Convex.Hull

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Polar Maps, Pole $C^1$ Constraints, and Equilateral Source Barycentric Coordinates

Formalizes Section 3.1 (`sec:polar_map`) and the equilateral source triangle `△` (`sec:polar_map` /
`sec:polar-spline-single`) of `arXiv:2012.03229`:

1. **Single polar map (`eq:rho`, `eq:theta`, `eq:degenMap`, `eq:C1-constraints`)**:
   `polarRadius`, `polarAngle`, `polarCtrlPt`, `polarMap`, `polarMap_bottom` (`eq:degenEdge`),
   `polarMap_bottom_derivS` (`eq:degenEdgeDeriv`), `polarMap_bottom_derivT`, `IsPolarC1Bottom`,
   `isPolarC1Bottom_iff_ring`, and `isPolarC1Bottom_iff_hermite`.
2. **Double-pole top polar map (`sec:pole-double`, `eq:C1-constraints-top`)**:
   `topPolarRadius`, `topPolarAngle`, `topPolarCtrlPt`, `topPolarMap`, `topPolarMap_top`,
   `topPolarMap_top_derivS`, `topPolarMap_top_derivT`, `IsPolarC1Top`, `isPolarC1Top_iff_ring`,
   and `isPolarC1Top_iff_hermite`.
3. **Equilateral source triangle `△` (`conics_3d.tex:196-259`)**: `eqTriVert`,
   `affineIndependent_eqTriVert`, `triAffineBasis`, `triBaryCoord` via
   `EuclideanGeometry.triangleAffineBasis`, exact closed-form coefficients, linear independence,
   affine spanning, and disk-enclosure nonnegativity on radius `ρ₂`.

## Source correspondence (`arXiv:2012.03229v1`)

* Section 3.1 (`conics_3d.tex:45-164`): `polarMap`,
  `polarMap_bottom`, `polarMap_bottom_derivS`, `polarMap_bottom_derivT`, `IsPolarC1Bottom`,
  `topPolarMap`, `IsPolarC1Top`.
* Section 3.2 (`conics_3d.tex:196-259`): `eqTriVert`, `triBaryCoord`,
  `triBaryCoord_circle_nonneg`, `circle_mem_convexHull_eqTriVert`.

## Formalization Notes

None (see `PolarSplines.lean` for orientation/regularity discussion on `rmk:polar-local`).
-/

public section

namespace Papers.arxiv_2012_03229

open Matrix

/-! ### 1. Single Polar Map & $C^1$ Smoothness Constraints (`sec:pole-single`) -/

/-- Radial coordinate `ρ_j = j / (n^t - 1) ∈ [0, 1]` for 0-based `j : Fin nT` (`eq:rho`). -/
noncomputable def polarRadius (nT : ℕ) (j : Fin nT) : ℝ :=
  (j.1 : ℝ) / ((nT : ℝ) - 1)

theorem polarRadius_def (nT : ℕ) (j : Fin nT) :
    polarRadius nT j = (j.1 : ℝ) / ((nT : ℝ) - 1) := by rfl

@[simp]
theorem polarRadius_zero {nT : ℕ} (h : 0 < nT) : polarRadius nT ⟨0, h⟩ = 0 := by
  simp [polarRadius_def]

theorem polarRadius_one_pos {nT : ℕ} (h2 : 2 ≤ nT) :
    0 < polarRadius nT ⟨1, by omega⟩ := by
  rw [polarRadius_def]
  have hden : 0 < (nT : ℝ) - 1 := by
    have : (2 : ℝ) ≤ nT := by exact_mod_cast h2
    linarith
  positivity

/-- Angular coordinate `θ_i = 2π + (1 - 2(i+1))π / n^s` for 0-based `i : Fin nS` (`eq:theta`). -/
noncomputable def polarAngle (nS : ℕ) (i : Fin nS) : ℝ :=
  2 * Real.pi + (1 - 2 * ((i.1 : ℝ) + 1)) * Real.pi / (nS : ℝ)

theorem polarAngle_def (nS : ℕ) (i : Fin nS) :
    polarAngle nS i = 2 * Real.pi + (1 - 2 * ((i.1 : ℝ) + 1)) * Real.pi / (nS : ℝ) := by rfl

/-- Planar control points `F_{ij} = (ρ_j cos θ_i, ρ_j sin θ_i)` of the single polar map
(`conics_3d.tex:54`). -/
noncomputable def polarCtrlPt (nS nT : ℕ) (i : Fin nS) (j : Fin nT) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[polarRadius nT j * Real.cos (polarAngle nS i), polarRadius nT j * Real.sin (polarAngle nS i)]

theorem polarCtrlPt_def (nS nT : ℕ) (i : Fin nS) (j : Fin nT) :
    polarCtrlPt nS nT i j =
      !₂[polarRadius nT j * Real.cos (polarAngle nS i),
        polarRadius nT j * Real.sin (polarAngle nS i)] := by rfl

@[simp]
theorem polarCtrlPt_zero (nS : ℕ) {nT : ℕ} (h : 0 < nT) (i : Fin nS) :
    polarCtrlPt nS nT i ⟨0, h⟩ = 0 := by
  ext r; fin_cases r <;> simp [polarCtrlPt_def]

/-- Single polar map `F(s, t) = ∑_{i, j} F_{ij} b_{ij}(s, t)` (`eq:degenMap`). -/
noncomputable def polarMap {ms mt : ℕ} (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment)
    (hms : 0 < ms) (st : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ∑ p : Fin (etaTotal segS) × Fin (mdbDim segT),
    tpBasis segS segT hms p st • polarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2

theorem polarMap_def {ms mt : ℕ} (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment)
    (hms : 0 < ms) (st : ℝ × ℝ) :
    polarMap segS segT hms st =
      ∑ p : Fin (etaTotal segS) × Fin (mdbDim segT),
        tpBasis segS segT hms p st • polarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2 := by rfl

theorem contDiffOn_polarMap {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1) :
    ContDiffOn ℝ 1 (polarMap segS segT hms) (tpDomain segS segT) := by
  refine ContDiffOn.sum fun p _ ↦ ?_
  exact (contDiffOn_tpBasis segS segT hms hmt hsegS hsegT p).smul contDiffOn_const

/-- Collapsed edge identity `F(s, 0) = (0, 0)` (`eq:degenEdge`). -/
theorem polarMap_bottom {ms mt : ℕ} (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment)
    (hms : 0 < ms) (hmt : 0 < mt) (hsegT : ∀ j, (segT j).IsC1) (s : ℝ) :
    polarMap segS segT hms (s, 0) = 0 := by
  rw [polarMap_def, tpComb_bottom_eval segS segT hms hmt hsegT s]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [polarCtrlPt_zero, smul_zero]

/-- Tangential derivative along the collapsed edge vanishes (`eq:degenEdgeDeriv`). -/
theorem polarMap_bottom_derivS {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegT : ∀ j, (segT j).IsC1) (s : ℝ) :
    derivWithin (fun s' ↦ polarMap segS segT hms (s', 0)) (composedDomain segS 0) s = 0 := by
  have hconst : (fun s' ↦ polarMap segS segT hms (s', 0)) =
      Function.const ℝ (0 : EuclideanSpace ℝ (Fin 2)) :=
    funext fun s' ↦ polarMap_bottom segS segT hms hmt hsegT s'
  rw [hconst, derivWithin_const, Pi.zero_apply]

/-- Radial derivative `∂_t F(s, 0)` along the collapsed edge (`conics_3d.tex:128`). -/
theorem polarMap_bottom_hasDerivWithinAt {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegT : ∀ j, (segT j).IsC1) (s : ℝ) :
    HasDerivWithinAt (fun t ↦ polarMap segS segT hms (s, t))
      ((segT ⟨0, hmt⟩).leftDerivCoeff •
        ∑ i : Fin (etaTotal segS),
          mdbPeriodicBasis segS 0 hms i s •
            polarCtrlPt (etaTotal segS) (mdbDim segT) i
              ⟨1, by have := mdbDim_def segT; have := etaTotal_pos segT hmt hsegT; omega⟩)
      (composedDomain segT 0) 0 := by
  have hd := tpComb_bottom_hasDerivWithinAt segS segT hms hmt hsegT s
    (fun p ↦ polarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2)
  have hzero : ∀ i : Fin (etaTotal segS),
      polarCtrlPt (etaTotal segS) (mdbDim segT) i
        ⟨0, by have := mdbDim_def segT; have := etaTotal_pos segT hmt hsegT; omega⟩ = 0 :=
    fun i ↦ polarCtrlPt_zero _ _ i
  simpa only [polarMap_def, hzero, sub_zero] using hd

theorem polarMap_bottom_derivT {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegT : ∀ j, (segT j).IsC1) (s : ℝ) :
    derivWithin (fun t ↦ polarMap segS segT hms (s, t)) (composedDomain segT 0) 0 =
      (segT ⟨0, hmt⟩).leftDerivCoeff •
        ∑ i : Fin (etaTotal segS),
          mdbPeriodicBasis segS 0 hms i s •
            polarCtrlPt (etaTotal segS) (mdbDim segT) i
              ⟨1, by have := mdbDim_def segT; have := etaTotal_pos segT hmt hsegT; omega⟩ :=
  (polarMap_bottom_hasDerivWithinAt segS segT hms hmt hsegT s).derivWithin
    (uniqueDiffWithinAt_composedDomain_zero segT hmt hsegT)

private lemma mdbPeriodicBasis_coeff_eq_const {ms : ℕ} (segS : Fin ms → NurbsSegment)
    (hms : 0 < ms) (hsegS : ∀ i, (segS i).IsC1) (a : Fin (etaTotal segS) → ℝ) (α : ℝ)
    (h : ∀ s ∈ composedDomain segS 0,
      ∑ i : Fin (etaTotal segS), a i * mdbPeriodicBasis segS 0 hms i s = α)
    (i : Fin (etaTotal segS)) :
    a i = α := by
  have hS_sum := (thm_univariate_dta_compatibility_periodic segS 0 hms hsegS).2.2.2.1
  have hliS := (thm_univariate_dta_compatibility_periodic segS 0 hms hsegS).2.2.2.2.2.1
  rw [Fintype.linearIndependent_iff] at hliS
  have hdiff : a i - α = 0 := by
    refine hliS (fun k ↦ a k - α) ?_ i
    ext ⟨s, hs⟩
    simp only [Finset.sum_apply, Pi.smul_apply, Set.domRestrict_apply, smul_eq_mul, Pi.zero_apply]
    calc
      ∑ k : Fin (etaTotal segS), (a k - α) * mdbPeriodicBasis segS 0 hms k s
          = (∑ k, a k * mdbPeriodicBasis segS 0 hms k s) -
              α * ∑ k, mdbPeriodicBasis segS 0 hms k s := by
            simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      _ = α - α * 1 := by rw [h s hs, hS_sum s hs]
      _ = 0 := by ring
  linarith

/-- Bottom-pole $C^1$ smoothness constraints (`eq:C1-constraints`, `conics_3d.tex:131-136`). -/
def IsPolarC1Bottom {ms mt : ℕ} (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment)
    (hms : 0 < ms) (hmt : 0 < mt) (hsegT : ∀ j, (segT j).IsC1)
    (f : Fin (etaTotal segS) × Fin (mdbDim segT) → ℝ) : Prop :=
  have hetaT := etaTotal_pos segT hmt hsegT
  have hmT : 2 ≤ mdbDim segT := by rw [mdbDim_def]; omega
  ∃ α β γ : ℝ, ∀ s ∈ composedDomain segS 0,
    (∑ i : Fin (etaTotal segS),
        f (i, ⟨0, by omega⟩) * tpBasis segS segT hms (i, ⟨0, by omega⟩) (s, 0) = α) ∧
      (∑ i : Fin (etaTotal segS), ∑ j : Fin 2,
        (f (i, ⟨j.1, lt_of_lt_of_le j.2 hmT⟩) -
          inner ℝ (polarCtrlPt (etaTotal segS) (mdbDim segT) i
            ⟨j.1, lt_of_lt_of_le j.2 hmT⟩) !₂[β, γ]) *
          (mdbPeriodicBasis segS 0 hms i s *
            derivWithin (mdbSplineBasis segT 0 ⟨j.1, lt_of_lt_of_le j.2 hmT⟩)
              (composedDomain segT 0) 0) = 0)

theorem isPolarC1Bottom_iff_ring {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1)
    (f : Fin (etaTotal segS) × Fin (mdbDim segT) → ℝ) :
    IsPolarC1Bottom segS segT hms hmt hsegT f ↔
      ∃ α β γ : ℝ, ∀ i : Fin (etaTotal segS),
        f (i, ⟨0, by have := mdbDim_def segT; have := etaTotal_pos segT hmt hsegT; omega⟩) = α ∧
        f (i, ⟨1, by have := mdbDim_def segT; have := etaTotal_pos segT hmt hsegT; omega⟩) =
          α + inner ℝ (polarCtrlPt (etaTotal segS) (mdbDim segT) i
            ⟨1, by have := mdbDim_def segT; have := etaTotal_pos segT hmt hsegT; omega⟩)
            !₂[β, γ] := by
  have hetaT := etaTotal_pos segT hmt hsegT
  have hmT : 2 ≤ mdbDim segT := by rw [mdbDim_def]; omega
  have hc0_ne : (segT ⟨0, hmt⟩).leftDerivCoeff ≠ 0 :=
    ne_of_gt (hsegT ⟨0, hmt⟩).leftDerivCoeff_pos
  have hS_sum := (thm_univariate_dta_compatibility_periodic segS 0 hms hsegS).2.2.2.1
  have hT0 : mdbSplineBasis segT 0 ⟨0, by omega⟩ 0 = 1 := by
    simpa using (mdbSplineBasis_endpoint_derivWithin segT hmt hsegT ⟨0, by omega⟩).1
  have hd0 := (mdbSplineBasis_endpoint_derivWithin segT hmt hsegT ⟨0, by omega⟩).2.2.1
  have hd1 := (mdbSplineBasis_endpoint_derivWithin segT hmt hsegT ⟨1, hmT⟩).2.2.1
  simp only [Nat.zero_ne_one, ↓reduceIte, Nat.one_ne_zero, zero_sub, sub_zero,
    mul_neg, mul_one] at hd0 hd1
  constructor
  · rintro ⟨α, β, γ, h⟩
    have ha : ∀ k : Fin (etaTotal segS), f (k, ⟨0, by omega⟩) = α :=
      mdbPeriodicBasis_coeff_eq_const segS hms hsegS _ α fun s hs ↦ by
        have h1 := (h s hs).1
        simp only [tpBasis_apply, hT0, mul_one] at h1
        exact h1
    have hb : ∀ k : Fin (etaTotal segS), f (k, ⟨1, hmT⟩) - α -
        inner ℝ (polarCtrlPt (etaTotal segS) (mdbDim segT) k ⟨1, hmT⟩) !₂[β, γ] = 0 :=
      mdbPeriodicBasis_coeff_eq_const segS hms hsegS _ 0 fun s hs ↦ by
        have hmatch : (segT ⟨0, hmt⟩).leftDerivCoeff * ∑ k : Fin (etaTotal segS),
            (f (k, ⟨1, hmT⟩) - α -
              inner ℝ (polarCtrlPt (etaTotal segS) (mdbDim segT) k ⟨1, hmT⟩) !₂[β, γ]) *
              mdbPeriodicBasis segS 0 hms k s =
            ∑ k : Fin (etaTotal segS), ∑ j : Fin 2,
              (f (k, ⟨j.1, lt_of_lt_of_le j.2 hmT⟩) -
                inner ℝ (polarCtrlPt (etaTotal segS) (mdbDim segT) k
                  ⟨j.1, lt_of_lt_of_le j.2 hmT⟩) !₂[β, γ]) *
                (mdbPeriodicBasis segS 0 hms k s *
                  derivWithin (mdbSplineBasis segT 0 ⟨j.1, lt_of_lt_of_le j.2 hmT⟩)
                    (composedDomain segT 0) 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Fin.sum_univ_two]
          dsimp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.mod_succ]
          rw [hd0, hd1, polarCtrlPt_zero, inner_zero_left, sub_zero, ha k]
          ring
        have hmul : (segT ⟨0, hmt⟩).leftDerivCoeff * ∑ k : Fin (etaTotal segS),
            (f (k, ⟨1, hmT⟩) - α -
              inner ℝ (polarCtrlPt (etaTotal segS) (mdbDim segT) k ⟨1, hmT⟩) !₂[β, γ]) *
              mdbPeriodicBasis segS 0 hms k s = 0 :=
          hmatch.trans (h s hs).2
        exact (mul_eq_zero.mp hmul).resolve_left hc0_ne
    exact ⟨α, β, γ, fun i ↦ ⟨ha i, by linarith [hb i]⟩⟩
  · rintro ⟨α, β, γ, h⟩
    refine ⟨α, β, γ, fun s hs ↦ ⟨?_, ?_⟩⟩
    · simp only [tpBasis_apply, hT0, mul_one]
      calc
        ∑ i : Fin (etaTotal segS), f (i, ⟨0, by omega⟩) * mdbPeriodicBasis segS 0 hms i s
            = ∑ i, α * mdbPeriodicBasis segS 0 hms i s :=
          Finset.sum_congr rfl fun i _ ↦ by rw [(h i).1]
        _ = α * ∑ i, mdbPeriodicBasis segS 0 hms i s := (Finset.mul_sum _ _ _).symm
        _ = α := by rw [hS_sum s hs, mul_one]
    · refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Fin.sum_univ_two]
      dsimp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.mod_succ]
      rw [hd0, hd1, polarCtrlPt_zero, inner_zero_left, sub_zero, (h i).1, (h i).2]
      ring

theorem isPolarC1Bottom_iff_hermite {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegT : ∀ j, (segT j).IsC1) (f : Fin (etaTotal segS) × Fin (mdbDim segT) → ℝ) :
    IsPolarC1Bottom segS segT hms hmt hsegT f ↔
      ∃ α β γ : ℝ, ∀ s ∈ composedDomain segS 0,
        (∑ p : Fin (etaTotal segS) × Fin (mdbDim segT),
            tpBasis segS segT hms p (s, 0) * f p = α) ∧
          derivWithin (fun t ↦ ∑ p : Fin (etaTotal segS) × Fin (mdbDim segT),
              tpBasis segS segT hms p (s, t) * f p) (composedDomain segT 0) 0 =
            inner ℝ (derivWithin (fun t ↦ polarMap segS segT hms (s, t))
              (composedDomain segT 0) 0) !₂[β, γ] := by
  have hetaT := etaTotal_pos segT hmt hsegT
  have hmT : 2 ≤ mdbDim segT := by rw [mdbDim_def]; omega
  have hu := uniqueDiffWithinAt_composedDomain_zero segT hmt hsegT
  have heval : ∀ s : ℝ,
      (∑ p : Fin (etaTotal segS) × Fin (mdbDim segT),
          tpBasis segS segT hms p (s, 0) * f p) =
        ∑ i : Fin (etaTotal segS), f (i, ⟨0, by omega⟩) * mdbPeriodicBasis segS 0 hms i s :=
    fun s ↦ by
      have ht := tpComb_bottom_eval segS segT hms hmt hsegT s f
      simp only [smul_eq_mul] at ht
      rw [ht]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hderiv : ∀ s : ℝ,
      derivWithin (fun t ↦ ∑ p : Fin (etaTotal segS) × Fin (mdbDim segT),
          tpBasis segS segT hms p (s, t) * f p) (composedDomain segT 0) 0 =
        (segT ⟨0, hmt⟩).leftDerivCoeff * ∑ i : Fin (etaTotal segS),
          mdbPeriodicBasis segS 0 hms i s * (f (i, ⟨1, hmT⟩) - f (i, ⟨0, by omega⟩)) :=
    fun s ↦ by
      simpa only [smul_eq_mul] using
        (tpComb_bottom_hasDerivWithinAt segS segT hms hmt hsegT s f).derivWithin hu
  have hT0 : mdbSplineBasis segT 0 ⟨0, by omega⟩ 0 = 1 := by
    simpa using (mdbSplineBasis_endpoint_derivWithin segT hmt hsegT ⟨0, by omega⟩).1
  have hd0 := (mdbSplineBasis_endpoint_derivWithin segT hmt hsegT ⟨0, by omega⟩).2.2.1
  have hd1 := (mdbSplineBasis_endpoint_derivWithin segT hmt hsegT ⟨1, hmT⟩).2.2.1
  simp only [Nat.zero_ne_one, ↓reduceIte, Nat.one_ne_zero, zero_sub, sub_zero,
    mul_neg, mul_one] at hd0 hd1
  constructor
  · rintro ⟨α, β, γ, h⟩
    refine ⟨α, β, γ, fun s hs ↦ ⟨?_, ?_⟩⟩
    · rw [heval s]
      simpa only [tpBasis_apply, hT0, mul_one] using (h s hs).1
    · rw [hderiv s, polarMap_bottom_derivT segS segT hms hmt hsegT s, real_inner_smul_left,
        sum_inner]
      congr 1
      have hmatch : (segT ⟨0, hmt⟩).leftDerivCoeff * ∑ i : Fin (etaTotal segS),
          ((f (i, ⟨1, hmT⟩) - f (i, ⟨0, by omega⟩)) -
            inner ℝ (polarCtrlPt (etaTotal segS) (mdbDim segT) i ⟨1, hmT⟩) !₂[β, γ]) *
            mdbPeriodicBasis segS 0 hms i s =
          ∑ i : Fin (etaTotal segS), ∑ j : Fin 2,
            (f (i, ⟨j.1, lt_of_lt_of_le j.2 hmT⟩) -
              inner ℝ (polarCtrlPt (etaTotal segS) (mdbDim segT) i
                ⟨j.1, lt_of_lt_of_le j.2 hmT⟩) !₂[β, γ]) *
              (mdbPeriodicBasis segS 0 hms i s *
                derivWithin (mdbSplineBasis segT 0 ⟨j.1, lt_of_lt_of_le j.2 hmT⟩)
                  (composedDomain segT 0) 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Fin.sum_univ_two]
        dsimp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.mod_succ]
        rw [hd0, hd1, polarCtrlPt_zero, inner_zero_left, sub_zero]
        ring
      have hdiff : ∑ i : Fin (etaTotal segS),
          ((f (i, ⟨1, hmT⟩) - f (i, ⟨0, by omega⟩)) -
            inner ℝ (polarCtrlPt (etaTotal segS) (mdbDim segT) i ⟨1, hmT⟩) !₂[β, γ]) *
            mdbPeriodicBasis segS 0 hms i s = 0 :=
        (mul_eq_zero.mp (hmatch.trans (h s hs).2)).resolve_left
          (ne_of_gt (hsegT ⟨0, hmt⟩).leftDerivCoeff_pos)
      apply sub_eq_zero.mp
      calc
        (∑ i : Fin (etaTotal segS), mdbPeriodicBasis segS 0 hms i s *
            (f (i, ⟨1, hmT⟩) - f (i, ⟨0, by omega⟩))) -
          (∑ i : Fin (etaTotal segS), inner ℝ (mdbPeriodicBasis segS 0 hms i s •
            polarCtrlPt (etaTotal segS) (mdbDim segT) i ⟨1, hmT⟩) !₂[β, γ])
            = ∑ i : Fin (etaTotal segS),
                ((f (i, ⟨1, hmT⟩) - f (i, ⟨0, by omega⟩)) -
                  inner ℝ (polarCtrlPt (etaTotal segS) (mdbDim segT) i ⟨1, hmT⟩) !₂[β, γ]) *
                  mdbPeriodicBasis segS 0 hms i s := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [real_inner_smul_left]; ring
        _ = 0 := hdiff
  · rintro ⟨α, β, γ, h⟩
    refine ⟨α, β, γ, fun s hs ↦ ⟨?_, ?_⟩⟩
    · have h1 := (h s hs).1
      rw [heval s] at h1
      simpa only [tpBasis_apply, hT0, mul_one] using h1
    · have h2 := (h s hs).2
      rw [hderiv s, polarMap_bottom_derivT segS segT hms hmt hsegT s, real_inner_smul_left,
        sum_inner] at h2
      have hmatch :
          ∑ i : Fin (etaTotal segS), ∑ j : Fin 2,
            (f (i, ⟨j.1, lt_of_lt_of_le j.2 hmT⟩) -
              inner ℝ (polarCtrlPt (etaTotal segS) (mdbDim segT) i
                ⟨j.1, lt_of_lt_of_le j.2 hmT⟩) !₂[β, γ]) *
              (mdbPeriodicBasis segS 0 hms i s *
                derivWithin (mdbSplineBasis segT 0 ⟨j.1, lt_of_lt_of_le j.2 hmT⟩)
                  (composedDomain segT 0) 0) =
          (segT ⟨0, hmt⟩).leftDerivCoeff * ∑ i : Fin (etaTotal segS),
            mdbPeriodicBasis segS 0 hms i s * (f (i, ⟨1, hmT⟩) - f (i, ⟨0, by omega⟩)) -
          (segT ⟨0, hmt⟩).leftDerivCoeff * ∑ i : Fin (etaTotal segS),
            inner ℝ (mdbPeriodicBasis segS 0 hms i s •
              polarCtrlPt (etaTotal segS) (mdbDim segT) i ⟨1, hmT⟩) !₂[β, γ] := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Fin.sum_univ_two]
        dsimp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.mod_succ]
        rw [hd0, hd1, polarCtrlPt_zero, inner_zero_left, sub_zero, real_inner_smul_left]
        ring
      linarith

/-! ### 2. Top Polar Map & $C^1$ Constraints (`sec:pole-double`, `eq:C1-constraints-top`) -/

/-- Top radial coordinate `ρ̂_j = 1 - ρ_j` (`sec:pole-double`, `conics_3d.tex:144`). -/
noncomputable def topPolarRadius (nT : ℕ) (j : Fin nT) : ℝ :=
  1 - polarRadius nT j

theorem topPolarRadius_def (nT : ℕ) (j : Fin nT) :
    topPolarRadius nT j = 1 - polarRadius nT j := by rfl

theorem topPolarRadius_last {nT : ℕ} (h2 : 2 ≤ nT) :
    topPolarRadius nT ⟨nT - 1, by omega⟩ = 0 := by
  have hne : (nT : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ nT := by exact_mod_cast h2
    linarith
  rw [topPolarRadius_def, polarRadius_def]
  have hcast : ((nT - 1 : ℕ) : ℝ) = (nT : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ nT), Nat.cast_one]
  rw [hcast, div_self hne, sub_self]

theorem polarRadius_rev {nT : ℕ} (h2 : 2 ≤ nT) (j : Fin nT) :
    polarRadius nT ⟨nT - 1 - j.1, by omega⟩ = topPolarRadius nT j := by
  have hne : (nT : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ nT := by exact_mod_cast h2
    linarith
  rw [topPolarRadius_def, polarRadius_def, polarRadius_def]
  have h1 : j.1 ≤ nT - 1 := Nat.le_pred_of_lt j.2
  have hcast : ((nT - 1 - j.1 : ℕ) : ℝ) = (nT : ℝ) - 1 - (j.1 : ℝ) := by
    rw [Nat.cast_sub h1, Nat.cast_sub (by omega : 1 ≤ nT), Nat.cast_one]
  rw [hcast, sub_div, div_self hne]

/-- Top angular coordinate `θ̂_i = 2π - θ_i` (`sec:pole-double`, `conics_3d.tex:146`). -/
noncomputable def topPolarAngle (nS : ℕ) (i : Fin nS) : ℝ :=
  2 * Real.pi - polarAngle nS i

theorem topPolarAngle_def (nS : ℕ) (i : Fin nS) :
    topPolarAngle nS i = 2 * Real.pi - polarAngle nS i := by rfl

theorem polarAngle_rev {nS : ℕ} (h0 : 0 < nS) (i : Fin nS) :
    polarAngle nS ⟨nS - 1 - i.1, by omega⟩ = topPolarAngle nS i := by
  have hne : (nS : ℝ) ≠ 0 := by positivity
  rw [topPolarAngle_def, polarAngle_def, polarAngle_def]
  have h1 : i.1 ≤ nS - 1 := Nat.le_pred_of_lt i.2
  have hcast : ((nS - 1 - i.1 : ℕ) : ℝ) + 1 = (nS : ℝ) - (i.1 : ℝ) := by
    rw [Nat.cast_sub h1, Nat.cast_sub (by omega : 1 ≤ nS), Nat.cast_one]; ring
  rw [hcast]
  field_simp [hne]
  ring

/-- Top planar control points `F̂_{ij} = (ρ̂_j cos θ̂_i, ρ̂_j sin θ̂_i)` (`conics_3d.tex:142`). -/
noncomputable def topPolarCtrlPt (nS nT : ℕ) (i : Fin nS) (j : Fin nT) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[topPolarRadius nT j * Real.cos (topPolarAngle nS i),
     topPolarRadius nT j * Real.sin (topPolarAngle nS i)]

theorem topPolarCtrlPt_def (nS nT : ℕ) (i : Fin nS) (j : Fin nT) :
    topPolarCtrlPt nS nT i j =
      !₂[topPolarRadius nT j * Real.cos (topPolarAngle nS i),
         topPolarRadius nT j * Real.sin (topPolarAngle nS i)] := by rfl

@[simp]
theorem topPolarCtrlPt_last {nS nT : ℕ} (h2 : 2 ≤ nT) (i : Fin nS) :
    topPolarCtrlPt nS nT i ⟨nT - 1, by omega⟩ = 0 := by
  ext r; fin_cases r <;> simp [topPolarCtrlPt_def, topPolarRadius_last h2]

theorem topPolarCtrlPt_eq_polarCtrlPt_rev {nS nT : ℕ} (hnS : 0 < nS) (hnT : 2 ≤ nT)
    (i : Fin nS) (j : Fin nT) :
    topPolarCtrlPt nS nT i j =
      polarCtrlPt nS nT ⟨nS - 1 - i.1, by omega⟩ ⟨nT - 1 - j.1, by omega⟩ := by
  rw [topPolarCtrlPt_def, polarCtrlPt_def, polarRadius_rev hnT j, polarAngle_rev hnS i]

/-- Top polar map `F̂(s, t) = ∑_{i, j} F̂_{ij} b_{ij}(s, t)` (`sec:pole-double`). -/
noncomputable def topPolarMap {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (st : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  ∑ p : Fin (etaTotal segS) × Fin (mdbDim segT),
    tpBasis segS segT hms p st • topPolarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2

theorem topPolarMap_def {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (st : ℝ × ℝ) :
    topPolarMap segS segT hms st =
      ∑ p : Fin (etaTotal segS) × Fin (mdbDim segT),
        tpBasis segS segT hms p st • topPolarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2 := by rfl

theorem contDiffOn_topPolarMap {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1) :
    ContDiffOn ℝ 1 (topPolarMap segS segT hms) (tpDomain segS segT) := by
  refine ContDiffOn.sum fun p _ ↦ ?_
  exact (contDiffOn_tpBasis segS segT hms hmt hsegS hsegT p).smul contDiffOn_const

theorem topPolarMap_top {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegT : ∀ j, (segT j).IsC1) (s : ℝ) :
    topPolarMap segS segT hms (s, composedEnd segT 0) = 0 := by
  have hetaT := etaTotal_pos segT hmt hsegT
  have hmT : 2 ≤ mdbDim segT := by rw [mdbDim_def]; omega
  rw [topPolarMap_def, tpComb_top_eval segS segT hms hmt hsegT s]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [topPolarCtrlPt_last hmT i, smul_zero]

theorem topPolarMap_top_derivS {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegT : ∀ j, (segT j).IsC1) (s : ℝ) :
    derivWithin (fun s' ↦ topPolarMap segS segT hms (s', composedEnd segT 0))
      (composedDomain segS 0) s = 0 := by
  have hconst : (fun s' ↦ topPolarMap segS segT hms (s', composedEnd segT 0)) =
      Function.const ℝ (0 : EuclideanSpace ℝ (Fin 2)) :=
    funext fun s' ↦ topPolarMap_top segS segT hms hmt hsegT s'
  rw [hconst, derivWithin_const, Pi.zero_apply]

theorem topPolarMap_top_hasDerivWithinAt {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegT : ∀ j, (segT j).IsC1) (s : ℝ) :
    HasDerivWithinAt (fun t ↦ topPolarMap segS segT hms (s, t))
      ((-(segT ⟨mt - 1, Nat.sub_lt hmt Nat.zero_lt_one⟩).rightDerivCoeff) •
        ∑ i : Fin (etaTotal segS),
          mdbPeriodicBasis segS 0 hms i s •
            topPolarCtrlPt (etaTotal segS) (mdbDim segT) i
              ⟨mdbDim segT - 2, by
                have := mdbDim_def segT; have := etaTotal_pos segT hmt hsegT; omega⟩)
      (composedDomain segT 0) (composedEnd segT 0) := by
  have hetaT := etaTotal_pos segT hmt hsegT
  have hmT : 2 ≤ mdbDim segT := by rw [mdbDim_def]; omega
  have hd := tpComb_top_hasDerivWithinAt segS segT hms hmt hsegT s
    (fun p ↦ topPolarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2)
  have hlast : ∀ i : Fin (etaTotal segS),
      topPolarCtrlPt (etaTotal segS) (mdbDim segT) i ⟨mdbDim segT - 1, by omega⟩ = 0 :=
    fun i ↦ topPolarCtrlPt_last hmT i
  have hrw :
      (segT ⟨mt - 1, Nat.sub_lt hmt Nat.zero_lt_one⟩).rightDerivCoeff •
          ∑ i : Fin (etaTotal segS), mdbPeriodicBasis segS 0 hms i s •
            (topPolarCtrlPt (etaTotal segS) (mdbDim segT) i ⟨mdbDim segT - 1, by omega⟩ -
             topPolarCtrlPt (etaTotal segS) (mdbDim segT) i ⟨mdbDim segT - 2, by omega⟩) =
        (-(segT ⟨mt - 1, Nat.sub_lt hmt Nat.zero_lt_one⟩).rightDerivCoeff) •
          ∑ i : Fin (etaTotal segS), mdbPeriodicBasis segS 0 hms i s •
            topPolarCtrlPt (etaTotal segS) (mdbDim segT) i ⟨mdbDim segT - 2, by omega⟩ := by
    simp_rw [hlast, zero_sub, smul_neg, Finset.sum_neg_distrib, smul_neg, neg_smul]
  simpa only [topPolarMap_def, hrw] using hd

theorem topPolarMap_top_derivT {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegT : ∀ j, (segT j).IsC1) (s : ℝ) :
    derivWithin (fun t ↦ topPolarMap segS segT hms (s, t))
        (composedDomain segT 0) (composedEnd segT 0) =
      (-(segT ⟨mt - 1, Nat.sub_lt hmt Nat.zero_lt_one⟩).rightDerivCoeff) •
        ∑ i : Fin (etaTotal segS),
          mdbPeriodicBasis segS 0 hms i s •
            topPolarCtrlPt (etaTotal segS) (mdbDim segT) i
              ⟨mdbDim segT - 2, by
                have := mdbDim_def segT; have := etaTotal_pos segT hmt hsegT; omega⟩ :=
  (topPolarMap_top_hasDerivWithinAt segS segT hms hmt hsegT s).derivWithin
    (uniqueDiffWithinAt_composedDomain_end segT hmt hsegT)

/-- Top-pole $C^1$ smoothness constraints (`eq:C1-constraints-top`, `conics_3d.tex:149-154`). -/
def IsPolarC1Top {ms mt : ℕ} (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment)
    (hms : 0 < ms) (hmt : 0 < mt) (hsegT : ∀ j, (segT j).IsC1)
    (f : Fin (etaTotal segS) × Fin (mdbDim segT) → ℝ) : Prop :=
  have hetaT := etaTotal_pos segT hmt hsegT
  have hmT : 2 ≤ mdbDim segT := by rw [mdbDim_def]; omega
  ∃ α β γ : ℝ, ∀ s ∈ composedDomain segS 0,
    (∑ i : Fin (etaTotal segS),
        f (i, ⟨mdbDim segT - 1, by omega⟩) *
          tpBasis segS segT hms (i, ⟨mdbDim segT - 1, by omega⟩) (s, composedEnd segT 0) = α) ∧
      (∑ i : Fin (etaTotal segS), ∑ j : Fin 2,
        (f (i, ⟨mdbDim segT - 2 + j.1, by omega⟩) -
          inner ℝ (topPolarCtrlPt (etaTotal segS) (mdbDim segT) i
            ⟨mdbDim segT - 2 + j.1, by omega⟩) !₂[β, γ]) *
          (mdbPeriodicBasis segS 0 hms i s *
            derivWithin (mdbSplineBasis segT 0 ⟨mdbDim segT - 2 + j.1, by omega⟩)
              (composedDomain segT 0) (composedEnd segT 0)) = 0)

theorem isPolarC1Top_iff_ring {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1)
    (f : Fin (etaTotal segS) × Fin (mdbDim segT) → ℝ) :
    IsPolarC1Top segS segT hms hmt hsegT f ↔
      ∃ α β γ : ℝ, ∀ i : Fin (etaTotal segS),
        f (i, ⟨mdbDim segT - 1, by
            have := mdbDim_def segT; have := etaTotal_pos segT hmt hsegT; omega⟩) = α ∧
        f (i, ⟨mdbDim segT - 2, by
            have := mdbDim_def segT; have := etaTotal_pos segT hmt hsegT; omega⟩) =
          α + inner ℝ (topPolarCtrlPt (etaTotal segS) (mdbDim segT) i
            ⟨mdbDim segT - 2, by
              have := mdbDim_def segT; have := etaTotal_pos segT hmt hsegT; omega⟩) !₂[β, γ] := by
  have hetaT := etaTotal_pos segT hmt hsegT
  have hmT : 2 ≤ mdbDim segT := by rw [mdbDim_def]; omega
  let iLast : Fin mt := ⟨mt - 1, Nat.sub_lt hmt Nat.zero_lt_one⟩
  have hcr_ne : (segT iLast).rightDerivCoeff ≠ 0 := ne_of_gt (hsegT iLast).rightDerivCoeff_pos
  have hS_sum := (thm_univariate_dta_compatibility_periodic segS 0 hms hsegS).2.2.2.1
  have hTL : mdbSplineBasis segT 0 ⟨mdbDim segT - 1, by omega⟩ (composedEnd segT 0) = 1 := by
    have h1 := (mdbSplineBasis_endpoint_derivWithin segT hmt hsegT ⟨mdbDim segT - 1, by omega⟩).2.1
    rwa [ite_eq_left (by dsimp; omega)] at h1
  have hdL1 :=
    (mdbSplineBasis_endpoint_derivWithin segT hmt hsegT ⟨mdbDim segT - 1, by omega⟩).2.2.2
  have hdL2 :=
    (mdbSplineBasis_endpoint_derivWithin segT hmt hsegT ⟨mdbDim segT - 2, by omega⟩).2.2.2
  rw [ite_eq_left (by dsimp; omega), ite_eq_right (by dsimp; omega), sub_zero, mul_one] at hdL1
  rw [ite_eq_right (by dsimp; omega), ite_eq_left (by dsimp; omega), zero_sub, mul_neg,
    mul_one] at hdL2
  have hidx0 : (⟨mdbDim segT - 2 + 0, by omega⟩ : Fin (mdbDim segT)) =
      ⟨mdbDim segT - 2, by omega⟩ := rfl
  have hidx1 : (⟨mdbDim segT - 2 + 1 % 2, by omega⟩ : Fin (mdbDim segT)) =
      ⟨mdbDim segT - 1, by omega⟩ := Fin.ext (by dsimp; omega)
  constructor
  · rintro ⟨α, β, γ, h⟩
    have ha : ∀ k : Fin (etaTotal segS), f (k, ⟨mdbDim segT - 1, by omega⟩) = α :=
      mdbPeriodicBasis_coeff_eq_const segS hms hsegS _ α fun s hs ↦ by
        have h1 := (h s hs).1
        simp only [tpBasis_apply, hTL, mul_one] at h1
        exact h1
    have hb : ∀ k : Fin (etaTotal segS), f (k, ⟨mdbDim segT - 2, by omega⟩) - α -
        inner ℝ (topPolarCtrlPt (etaTotal segS) (mdbDim segT) k
          ⟨mdbDim segT - 2, by omega⟩) !₂[β, γ] = 0 :=
      mdbPeriodicBasis_coeff_eq_const segS hms hsegS _ 0 fun s hs ↦ by
        have hmatch : (-(segT iLast).rightDerivCoeff) * ∑ k : Fin (etaTotal segS),
            (f (k, ⟨mdbDim segT - 2, by omega⟩) - α -
              inner ℝ (topPolarCtrlPt (etaTotal segS) (mdbDim segT) k
                ⟨mdbDim segT - 2, by omega⟩) !₂[β, γ]) *
              mdbPeriodicBasis segS 0 hms k s =
            ∑ k : Fin (etaTotal segS), ∑ j : Fin 2,
              (f (k, ⟨mdbDim segT - 2 + j.1, by omega⟩) -
                inner ℝ (topPolarCtrlPt (etaTotal segS) (mdbDim segT) k
                  ⟨mdbDim segT - 2 + j.1, by omega⟩) !₂[β, γ]) *
                (mdbPeriodicBasis segS 0 hms k s *
                  derivWithin (mdbSplineBasis segT 0 ⟨mdbDim segT - 2 + j.1, by omega⟩)
                    (composedDomain segT 0) (composedEnd segT 0)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Fin.sum_univ_two]
          dsimp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.mod_succ]
          rw [hidx0, hidx1, hdL2, hdL1, topPolarCtrlPt_last hmT k, inner_zero_left, sub_zero, ha k]
          change -(segT iLast).rightDerivCoeff * _ = _
          ring
        have hmul : (-(segT iLast).rightDerivCoeff) * ∑ k : Fin (etaTotal segS),
            (f (k, ⟨mdbDim segT - 2, by omega⟩) - α -
              inner ℝ (topPolarCtrlPt (etaTotal segS) (mdbDim segT) k
                ⟨mdbDim segT - 2, by omega⟩) !₂[β, γ]) *
              mdbPeriodicBasis segS 0 hms k s = 0 :=
          hmatch.trans (h s hs).2
        exact (mul_eq_zero.mp hmul).resolve_left (neg_ne_zero.mpr hcr_ne)
    exact ⟨α, β, γ, fun i ↦ ⟨ha i, by linarith [hb i]⟩⟩
  · rintro ⟨α, β, γ, h⟩
    refine ⟨α, β, γ, fun s hs ↦ ⟨?_, ?_⟩⟩
    · simp only [tpBasis_apply, hTL, mul_one]
      calc
        ∑ i : Fin (etaTotal segS), f (i, ⟨mdbDim segT - 1, by omega⟩) *
            mdbPeriodicBasis segS 0 hms i s
            = ∑ i, α * mdbPeriodicBasis segS 0 hms i s :=
          Finset.sum_congr rfl fun i _ ↦ by rw [(h i).1]
        _ = α * ∑ i, mdbPeriodicBasis segS 0 hms i s := (Finset.mul_sum _ _ _).symm
        _ = α := by rw [hS_sum s hs, mul_one]
    · refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Fin.sum_univ_two]
      dsimp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.mod_succ]
      rw [hidx0, hidx1, hdL2, hdL1, topPolarCtrlPt_last hmT i, inner_zero_left, sub_zero,
        (h i).1, (h i).2]
      ring

theorem isPolarC1Top_iff_hermite {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegT : ∀ j, (segT j).IsC1) (f : Fin (etaTotal segS) × Fin (mdbDim segT) → ℝ) :
    IsPolarC1Top segS segT hms hmt hsegT f ↔
      ∃ α β γ : ℝ, ∀ s ∈ composedDomain segS 0,
        (∑ p : Fin (etaTotal segS) × Fin (mdbDim segT),
            tpBasis segS segT hms p (s, composedEnd segT 0) * f p = α) ∧
          derivWithin (fun t ↦ ∑ p : Fin (etaTotal segS) × Fin (mdbDim segT),
              tpBasis segS segT hms p (s, t) * f p) (composedDomain segT 0) (composedEnd segT 0) =
            inner ℝ (derivWithin (fun t ↦ topPolarMap segS segT hms (s, t))
              (composedDomain segT 0) (composedEnd segT 0)) !₂[β, γ] := by
  have hetaT := etaTotal_pos segT hmt hsegT
  have hmT : 2 ≤ mdbDim segT := by rw [mdbDim_def]; omega
  let iLast : Fin mt := ⟨mt - 1, Nat.sub_lt hmt Nat.zero_lt_one⟩
  have hu := uniqueDiffWithinAt_composedDomain_end segT hmt hsegT
  have heval : ∀ s : ℝ,
      (∑ p : Fin (etaTotal segS) × Fin (mdbDim segT),
          tpBasis segS segT hms p (s, composedEnd segT 0) * f p) =
        ∑ i : Fin (etaTotal segS),
          f (i, ⟨mdbDim segT - 1, by omega⟩) * mdbPeriodicBasis segS 0 hms i s :=
    fun s ↦ by
      have ht := tpComb_top_eval segS segT hms hmt hsegT s f
      simp only [smul_eq_mul] at ht
      rw [ht]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hderiv : ∀ s : ℝ,
      derivWithin (fun t ↦ ∑ p : Fin (etaTotal segS) × Fin (mdbDim segT),
          tpBasis segS segT hms p (s, t) * f p) (composedDomain segT 0) (composedEnd segT 0) =
        (-(segT iLast).rightDerivCoeff) * ∑ i : Fin (etaTotal segS),
          mdbPeriodicBasis segS 0 hms i s *
            (f (i, ⟨mdbDim segT - 2, by omega⟩) - f (i, ⟨mdbDim segT - 1, by omega⟩)) :=
    fun s ↦ by
      have h := (tpComb_top_hasDerivWithinAt segS segT hms hmt hsegT s f).derivWithin hu
      simp only [smul_eq_mul] at h
      rw [h, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (segT iLast).rightDerivCoeff * _ = -(segT iLast).rightDerivCoeff * _
      ring
  have hTL : mdbSplineBasis segT 0 ⟨mdbDim segT - 1, by omega⟩ (composedEnd segT 0) = 1 := by
    have h1 := (mdbSplineBasis_endpoint_derivWithin segT hmt hsegT ⟨mdbDim segT - 1, by omega⟩).2.1
    rwa [ite_eq_left (by dsimp; omega)] at h1
  have hdL1 :=
    (mdbSplineBasis_endpoint_derivWithin segT hmt hsegT ⟨mdbDim segT - 1, by omega⟩).2.2.2
  have hdL2 :=
    (mdbSplineBasis_endpoint_derivWithin segT hmt hsegT ⟨mdbDim segT - 2, by omega⟩).2.2.2
  rw [ite_eq_left (by dsimp; omega), ite_eq_right (by dsimp; omega), sub_zero, mul_one] at hdL1
  rw [ite_eq_right (by dsimp; omega), ite_eq_left (by dsimp; omega), zero_sub, mul_neg,
    mul_one] at hdL2
  have hidx0 : (⟨mdbDim segT - 2 + 0, by omega⟩ : Fin (mdbDim segT)) =
      ⟨mdbDim segT - 2, by omega⟩ := rfl
  have hidx1 : (⟨mdbDim segT - 2 + 1 % 2, by omega⟩ : Fin (mdbDim segT)) =
      ⟨mdbDim segT - 1, by omega⟩ := Fin.ext (by dsimp; omega)
  have hcr_ne : -(segT iLast).rightDerivCoeff ≠ 0 :=
    neg_ne_zero.mpr (ne_of_gt (hsegT iLast).rightDerivCoeff_pos)
  constructor
  · rintro ⟨α, β, γ, h⟩
    refine ⟨α, β, γ, fun s hs ↦ ⟨?_, ?_⟩⟩
    · rw [heval s]
      simpa only [tpBasis_apply, hTL, mul_one] using (h s hs).1
    · rw [hderiv s, topPolarMap_top_derivT segS segT hms hmt hsegT s, real_inner_smul_left,
        sum_inner]
      congr 1
      have hmatch : (-(segT iLast).rightDerivCoeff) * ∑ i : Fin (etaTotal segS),
          ((f (i, ⟨mdbDim segT - 2, by omega⟩) - f (i, ⟨mdbDim segT - 1, by omega⟩)) -
            inner ℝ (topPolarCtrlPt (etaTotal segS) (mdbDim segT) i
              ⟨mdbDim segT - 2, by omega⟩) !₂[β, γ]) *
            mdbPeriodicBasis segS 0 hms i s =
          ∑ i : Fin (etaTotal segS), ∑ j : Fin 2,
            (f (i, ⟨mdbDim segT - 2 + j.1, by omega⟩) -
              inner ℝ (topPolarCtrlPt (etaTotal segS) (mdbDim segT) i
                ⟨mdbDim segT - 2 + j.1, by omega⟩) !₂[β, γ]) *
              (mdbPeriodicBasis segS 0 hms i s *
                derivWithin (mdbSplineBasis segT 0 ⟨mdbDim segT - 2 + j.1, by omega⟩)
                  (composedDomain segT 0) (composedEnd segT 0)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Fin.sum_univ_two]
        dsimp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.mod_succ]
        rw [hidx0, hidx1, hdL2, hdL1, topPolarCtrlPt_last hmT i, inner_zero_left, sub_zero]
        change -(segT iLast).rightDerivCoeff * _ = _
        ring
      have hdiff : ∑ i : Fin (etaTotal segS),
          ((f (i, ⟨mdbDim segT - 2, by omega⟩) - f (i, ⟨mdbDim segT - 1, by omega⟩)) -
            inner ℝ (topPolarCtrlPt (etaTotal segS) (mdbDim segT) i
              ⟨mdbDim segT - 2, by omega⟩) !₂[β, γ]) *
            mdbPeriodicBasis segS 0 hms i s = 0 :=
        (mul_eq_zero.mp (hmatch.trans (h s hs).2)).resolve_left hcr_ne
      apply sub_eq_zero.mp
      calc
        (∑ i : Fin (etaTotal segS), mdbPeriodicBasis segS 0 hms i s *
            (f (i, ⟨mdbDim segT - 2, by omega⟩) - f (i, ⟨mdbDim segT - 1, by omega⟩))) -
          (∑ i : Fin (etaTotal segS), inner ℝ (mdbPeriodicBasis segS 0 hms i s •
            topPolarCtrlPt (etaTotal segS) (mdbDim segT) i ⟨mdbDim segT - 2, by omega⟩)
            !₂[β, γ])
            = ∑ i : Fin (etaTotal segS),
                ((f (i, ⟨mdbDim segT - 2, by omega⟩) - f (i, ⟨mdbDim segT - 1, by omega⟩)) -
                  inner ℝ (topPolarCtrlPt (etaTotal segS) (mdbDim segT) i
                    ⟨mdbDim segT - 2, by omega⟩) !₂[β, γ]) *
                  mdbPeriodicBasis segS 0 hms i s := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [real_inner_smul_left]; ring
        _ = 0 := hdiff
  · rintro ⟨α, β, γ, h⟩
    refine ⟨α, β, γ, fun s hs ↦ ⟨?_, ?_⟩⟩
    · have h1 := (h s hs).1
      rw [heval s] at h1
      simpa only [tpBasis_apply, hTL, mul_one] using h1
    · have h2 := (h s hs).2
      rw [hderiv s, topPolarMap_top_derivT segS segT hms hmt hsegT s, real_inner_smul_left,
        sum_inner] at h2
      have hmatch :
          ∑ i : Fin (etaTotal segS), ∑ j : Fin 2,
            (f (i, ⟨mdbDim segT - 2 + j.1, by omega⟩) -
              inner ℝ (topPolarCtrlPt (etaTotal segS) (mdbDim segT) i
                ⟨mdbDim segT - 2 + j.1, by omega⟩) !₂[β, γ]) *
              (mdbPeriodicBasis segS 0 hms i s *
                derivWithin (mdbSplineBasis segT 0 ⟨mdbDim segT - 2 + j.1, by omega⟩)
                  (composedDomain segT 0) (composedEnd segT 0)) =
          (-(segT iLast).rightDerivCoeff) * ∑ i : Fin (etaTotal segS),
            mdbPeriodicBasis segS 0 hms i s *
              (f (i, ⟨mdbDim segT - 2, by omega⟩) - f (i, ⟨mdbDim segT - 1, by omega⟩)) -
          (-(segT iLast).rightDerivCoeff) * ∑ i : Fin (etaTotal segS),
            inner ℝ (mdbPeriodicBasis segS 0 hms i s •
              topPolarCtrlPt (etaTotal segS) (mdbDim segT) i
                ⟨mdbDim segT - 2, by omega⟩) !₂[β, γ] := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Fin.sum_univ_two]
        dsimp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.mod_succ]
        rw [hidx0, hidx1, hdL2, hdL1, topPolarCtrlPt_last hmT i, inner_zero_left, sub_zero,
          real_inner_smul_left]
        change _ = -(segT iLast).rightDerivCoeff * _ - -(segT iLast).rightDerivCoeff * _
        ring
      linarith

/-! ### 3. Equilateral Source Triangle `△` and Barycentric Basis `T_l` (`conics_3d.tex:196-259`) -/

private lemma sum_euclidean_apply {ι : Type*} {d : ℕ} (s : Finset ι) (c : ι → ℝ)
    (v : ι → EuclideanSpace ℝ (Fin d)) (r : Fin d) :
    (∑ i ∈ s, c i • v i) r = ∑ i ∈ s, c i * v i r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (c a • v a + ∑ i ∈ s, c i • v i).ofLp r = _
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact congrArg (c a * v a r + ·) ih

/-- Equilateral reference triangle `△` with vertices `(2ρ₂, 0)`, `(-ρ₂, √3 ρ₂)`, `(-ρ₂, -√3 ρ₂)`
(`conics_3d.tex:218-220`). -/
noncomputable def eqTriVert (ρ₂ : ℝ) : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[2 * ρ₂, 0]
  | 1 => !₂[-ρ₂, Real.sqrt 3 * ρ₂]
  | 2 => !₂[-ρ₂, -Real.sqrt 3 * ρ₂]

theorem eqTriVert_zero (ρ₂ : ℝ) : eqTriVert ρ₂ 0 = !₂[2 * ρ₂, 0] := by rfl
theorem eqTriVert_one (ρ₂ : ℝ) : eqTriVert ρ₂ 1 = !₂[-ρ₂, Real.sqrt 3 * ρ₂] := by rfl
theorem eqTriVert_two (ρ₂ : ℝ) : eqTriVert ρ₂ 2 = !₂[-ρ₂, -Real.sqrt 3 * ρ₂] := by rfl

theorem affineIndependent_eqTriVert {ρ₂ : ℝ} (hρ₂ : 0 < ρ₂) :
    AffineIndependent ℝ ![eqTriVert ρ₂ 0, eqTriVert ρ₂ 1, eqTriVert ρ₂ 2] := by
  rw [EuclideanGeometry.affineIndependent_fin_three_iff_linearIndependent_vsub,
    linearIndependent_fin2]
  have hne0 : ρ₂ ≠ 0 := ne_of_gt hρ₂
  have hsq3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  constructor
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    change (-ρ₂ - 2 * ρ₂) = 0 at h0
    have : ρ₂ = 0 := by linarith
    exact hne0 this
  · intro a h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    change a * (-ρ₂ - 2 * ρ₂) = -ρ₂ - 2 * ρ₂ at h0
    change a * (-Real.sqrt 3 * ρ₂ - 0) = Real.sqrt 3 * ρ₂ - 0 at h1
    have ha1 : a = 1 := by
      have : (a - 1) * (-3 * ρ₂) = 0 := by linarith
      rcases mul_eq_zero.mp this with h' | h'
      · linarith
      · exact absurd (by linarith : ρ₂ = 0) hne0
    rw [ha1] at h1
    have : Real.sqrt 3 * ρ₂ = 0 := by linarith
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' hsq3
    · exact absurd h' hne0

theorem affineIndependent_eqTriVert' {ρ₂ : ℝ} (hρ₂ : 0 < ρ₂) :
    AffineIndependent ℝ (eqTriVert ρ₂) := by
  have hvec : ![eqTriVert ρ₂ 0, eqTriVert ρ₂ 1, eqTriVert ρ₂ 2] = eqTriVert ρ₂ := by
    ext i r; fin_cases i <;> fin_cases r <;> rfl
  rw [← hvec]
  exact affineIndependent_eqTriVert hρ₂

/-- Ambient `AffineBasis` on `EuclideanSpace ℝ (Fin 2)` attached to `eqTriVert ρ₂`. -/
noncomputable def triAffineBasis {ρ₂ : ℝ} (hρ₂ : 0 < ρ₂) :
    AffineBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  EuclideanGeometry.triangleAffineBasis (affineIndependent_eqTriVert hρ₂)

/-- Barycentric source basis functions `T_l(u, v) = λ_l` (`conics_3d.tex:203`). -/
noncomputable def triBaryCoord {ρ₂ : ℝ} (hρ₂ : 0 < ρ₂) (l : Fin 3)
    (uv : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (triAffineBasis hρ₂).coord l uv

theorem triBaryCoord_def {ρ₂ : ℝ} (hρ₂ : 0 < ρ₂) (l : Fin 3)
    (uv : EuclideanSpace ℝ (Fin 2)) :
    triBaryCoord hρ₂ l uv = (triAffineBasis hρ₂).coord l uv := by rfl

/-- Constant `u`-partial derivative `∂_u T_l` (`conics_3d.tex:238-242`). -/
noncomputable def triGradU (ρ₂ : ℝ) : Fin 3 → ℝ
  | 0 => 1 / (3 * ρ₂)
  | 1 => -1 / (6 * ρ₂)
  | 2 => -1 / (6 * ρ₂)

/-- Constant `v`-partial derivative `∂_v T_l` (`conics_3d.tex:238-242`). -/
noncomputable def triGradV (ρ₂ : ℝ) : Fin 3 → ℝ
  | 0 => 0
  | 1 => Real.sqrt 3 / (6 * ρ₂)
  | 2 => -Real.sqrt 3 / (6 * ρ₂)

theorem triGradU_zero (ρ₂ : ℝ) : triGradU ρ₂ 0 = 1 / (3 * ρ₂) := by rfl
theorem triGradU_one (ρ₂ : ℝ) : triGradU ρ₂ 1 = -1 / (6 * ρ₂) := by rfl
theorem triGradU_two (ρ₂ : ℝ) : triGradU ρ₂ 2 = -1 / (6 * ρ₂) := by rfl
theorem triGradV_zero (ρ₂ : ℝ) : triGradV ρ₂ 0 = 0 := by rfl
theorem triGradV_one (ρ₂ : ℝ) : triGradV ρ₂ 1 = Real.sqrt 3 / (6 * ρ₂) := by rfl
theorem triGradV_two (ρ₂ : ℝ) : triGradV ρ₂ 2 = -Real.sqrt 3 / (6 * ρ₂) := by rfl

private lemma triAffineBasis_apply {ρ₂ : ℝ} (hρ₂ : 0 < ρ₂) (k : Fin 3) :
    (triAffineBasis hρ₂ k : EuclideanSpace ℝ (Fin 2)) = eqTriVert ρ₂ k := by
  have h : ⇑(triAffineBasis hρ₂) = ![eqTriVert ρ₂ 0, eqTriVert ρ₂ 1, eqTriVert ρ₂ 2] :=
    EuclideanGeometry.coe_triangleAffineBasis _
  rw [h]; fin_cases k <;> rfl

/-- Explicit closed form matching the `3 × 3` matrix in `conics_3d.tex:238-242`:
`T_l(u, v) = 1/3 + ∂_u T_l * u + ∂_v T_l * v`. -/
theorem triBaryCoord_eq {ρ₂ : ℝ} (hρ₂ : 0 < ρ₂) (l : Fin 3) (uv : EuclideanSpace ℝ (Fin 2)) :
    triBaryCoord hρ₂ l uv = 1 / 3 + triGradU ρ₂ l * uv 0 + triGradV ρ₂ l * uv 1 := by
  have hne : ρ₂ ≠ 0 := ne_of_gt hρ₂
  let w : Fin 3 → ℝ := fun k ↦ 1 / 3 + triGradU ρ₂ k * uv 0 + triGradV ρ₂ k * uv 1
  have hsum : ∑ k : Fin 3, w k = 1 := by
    rw [Fin.sum_univ_three]
    simp only [w, triGradU_zero, triGradU_one, triGradU_two, triGradV_zero, triGradV_one,
      triGradV_two]
    ring
  have hcomb : Finset.univ.affineCombination ℝ (triAffineBasis hρ₂) w = uv := by
    rw [Finset.affineCombination_eq_linear_combination Finset.univ _ w hsum]
    ext r
    change (∑ k : Fin 3, w k • (triAffineBasis hρ₂ k : EuclideanSpace ℝ (Fin 2))) r = uv r
    rw [sum_euclidean_apply]
    simp_rw [triAffineBasis_apply hρ₂]
    rw [Fin.sum_univ_three]
    have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hr : r = 0 ∨ r = 1 := by fin_cases r <;> simp
    rcases hr with rfl | rfl
    · simp only [w, eqTriVert_zero, eqTriVert_one, eqTriVert_two, triGradU_zero, triGradU_one,
        triGradU_two, triGradV_zero, triGradV_one, triGradV_two, Matrix.cons_val_zero]
      field_simp [hne]; ring
    · simp only [w, eqTriVert_zero, eqTriVert_one, eqTriVert_two, triGradU_zero, triGradU_one,
        triGradU_two, triGradV_zero, triGradV_one, triGradV_two, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      have hid :
          (1 / 3 + 1 / (3 * ρ₂) * uv 0 + 0 * uv 1) * 0 +
            (1 / 3 + -1 / (6 * ρ₂) * uv 0 + Real.sqrt 3 / (6 * ρ₂) * uv 1) *
              (Real.sqrt 3 * ρ₂) +
            (1 / 3 + -1 / (6 * ρ₂) * uv 0 + -Real.sqrt 3 / (6 * ρ₂) * uv 1) *
              (-Real.sqrt 3 * ρ₂) =
          (Real.sqrt 3 * Real.sqrt 3) * (uv 1 / 3) := by
        field_simp [hne]; ring
      change _ = uv 1
      rw [hid, hsq3]
      ring
  rw [triBaryCoord_def]
  conv_lhs => rw [← hcomb]
  exact (triAffineBasis hρ₂).coord_apply_combination_of_mem (Finset.mem_univ l) hsum

theorem sum_triBaryCoord {ρ₂ : ℝ} (hρ₂ : 0 < ρ₂) (uv : EuclideanSpace ℝ (Fin 2)) :
    ∑ l : Fin 3, triBaryCoord hρ₂ l uv = 1 :=
  (triAffineBasis hρ₂).sum_coord_apply_eq_one uv

@[simp]
theorem triBaryCoord_zero {ρ₂ : ℝ} (hρ₂ : 0 < ρ₂) (l : Fin 3) :
    triBaryCoord hρ₂ l 0 = 1 / 3 := by
  rw [triBaryCoord_eq hρ₂ l 0]; simp

theorem triBaryCoord_derivU {ρ₂ : ℝ} (hρ₂ : 0 < ρ₂) (l : Fin 3) (u v : ℝ) :
    HasDerivAt (fun x ↦ triBaryCoord hρ₂ l !₂[x, v]) (triGradU ρ₂ l) u := by
  have hfun : (fun x ↦ triBaryCoord hρ₂ l !₂[x, v]) =
      fun x ↦ triGradU ρ₂ l * x + (1 / 3 + triGradV ρ₂ l * v) := by
    ext x; rw [triBaryCoord_eq hρ₂ l]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  rw [hfun]
  simpa using ((hasDerivAt_id u).const_mul (triGradU ρ₂ l)).add_const (1 / 3 + triGradV ρ₂ l * v)

theorem triBaryCoord_derivV {ρ₂ : ℝ} (hρ₂ : 0 < ρ₂) (l : Fin 3) (u v : ℝ) :
    HasDerivAt (fun y ↦ triBaryCoord hρ₂ l !₂[u, y]) (triGradV ρ₂ l) v := by
  have hfun : (fun y ↦ triBaryCoord hρ₂ l !₂[u, y]) =
      fun y ↦ triGradV ρ₂ l * y + (1 / 3 + triGradU ρ₂ l * u) := by
    ext y; rw [triBaryCoord_eq hρ₂ l]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  rw [hfun]
  simpa using ((hasDerivAt_id v).const_mul (triGradV ρ₂ l)).add_const (1 / 3 + triGradU ρ₂ l * u)

theorem triBaryCoord_inner_repr {ρ₂ : ℝ} (hρ₂ : 0 < ρ₂) (l : Fin 3)
    (uv : EuclideanSpace ℝ (Fin 2)) :
    triBaryCoord hρ₂ l uv = 1 / 3 + inner ℝ uv !₂[triGradU ρ₂ l, triGradV ρ₂ l] := by
  rw [triBaryCoord_eq hρ₂ l uv, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two]
  simp only [star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem triBaryCoord_linearIndependent {ρ₂ : ℝ} (hρ₂ : 0 < ρ₂) :
    LinearIndependent ℝ (fun l : Fin 3 ↦ triBaryCoord hρ₂ l) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc l
  have hv (k : Fin 3) := congr_fun hc (eqTriVert ρ₂ k)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hv
  have hk : ∀ k : Fin 3, triBaryCoord hρ₂ k (eqTriVert ρ₂ k) = 1 ∧
      ∀ k' ≠ k, triBaryCoord hρ₂ k' (eqTriVert ρ₂ k) = 0 := by
    intro k
    refine ⟨?_, fun k' hk' ↦ ?_⟩
    · rw [triBaryCoord_def, ← triAffineBasis_apply hρ₂ k, (triAffineBasis hρ₂).coord_apply]; simp
    · rw [triBaryCoord_def, ← triAffineBasis_apply hρ₂ k, (triAffineBasis hρ₂).coord_apply]
      simp [hk']
  have hvl := hv l
  rw [Finset.sum_eq_single l] at hvl
  · rw [(hk l).1, mul_one] at hvl; exact hvl
  · intro k' _ hk'
    rw [(hk l).2 k' hk', mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem triBaryCoord_spans_affine {ρ₂ : ℝ} (hρ₂ : 0 < ρ₂) (a b c : ℝ) :
    ∃ w : Fin 3 → ℝ, ∀ uv : EuclideanSpace ℝ (Fin 2),
      a + b * uv 0 + c * uv 1 = ∑ l : Fin 3, w l * triBaryCoord hρ₂ l uv := by
  refine ⟨fun l ↦ a + b * (eqTriVert ρ₂ l) 0 + c * (eqTriVert ρ₂ l) 1, fun uv ↦ ?_⟩
  have hsum := sum_triBaryCoord hρ₂ uv
  have hcomb : Finset.univ.affineCombination ℝ (triAffineBasis hρ₂)
      (fun l ↦ triBaryCoord hρ₂ l uv) = uv :=
    (triAffineBasis hρ₂).affineCombination_coord_eq_self uv
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum] at hcomb
  have hu0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hcomb
  have hu1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hcomb
  change (∑ l : Fin 3, triBaryCoord hρ₂ l uv •
      (triAffineBasis hρ₂ l : EuclideanSpace ℝ (Fin 2))) 0 = uv 0 at hu0
  change (∑ l : Fin 3, triBaryCoord hρ₂ l uv •
      (triAffineBasis hρ₂ l : EuclideanSpace ℝ (Fin 2))) 1 = uv 1 at hu1
  rw [sum_euclidean_apply] at hu0 hu1
  simp_rw [triAffineBasis_apply hρ₂] at hu0 hu1
  conv_lhs =>
    rw [← hu0, ← hu1, ← mul_one a, ← hsum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ by dsimp; ring

theorem triBaryCoord_nonneg_of_mem_convexHull {ρ₂ : ℝ} (hρ₂ : 0 < ρ₂) (l : Fin 3)
    {uv : EuclideanSpace ℝ (Fin 2)} (huv : uv ∈ convexHull ℝ (Set.range (eqTriVert ρ₂))) :
    0 ≤ triBaryCoord hρ₂ l uv := by
  refine mem_convexHull_iff.mp huv {p | 0 ≤ triBaryCoord hρ₂ l p} ?_ ?_
  · rintro _ ⟨k, rfl⟩
    change 0 ≤ triBaryCoord hρ₂ l (eqTriVert ρ₂ k)
    rw [triBaryCoord_def, ← triAffineBasis_apply hρ₂ k, (triAffineBasis hρ₂).coord_apply]
    split_ifs <;> norm_num
  · intro x hx y hy a b ha hb hab
    change 0 ≤ triBaryCoord hρ₂ l (a • x + b • y)
    have hx' : 0 ≤ triBaryCoord hρ₂ l x := hx
    have hy' : 0 ≤ triBaryCoord hρ₂ l y := hy
    rw [triBaryCoord_eq hρ₂ l] at hx' hy' ⊢
    change 0 ≤ 1 / 3 + triGradU ρ₂ l * (a * x 0 + b * y 0) +
      triGradV ρ₂ l * (a * x 1 + b * y 1)
    have hsplit : 1 / 3 + triGradU ρ₂ l * (a * x 0 + b * y 0) +
          triGradV ρ₂ l * (a * x 1 + b * y 1) =
        a * (1 / 3 + triGradU ρ₂ l * x 0 + triGradV ρ₂ l * x 1) +
          b * (1 / 3 + triGradU ρ₂ l * y 0 + triGradV ρ₂ l * y 1) := by
      calc
        1 / 3 + triGradU ρ₂ l * (a * x 0 + b * y 0) + triGradV ρ₂ l * (a * x 1 + b * y 1)
            = (a + b) * (1 / 3) + triGradU ρ₂ l * (a * x 0 + b * y 0) +
                triGradV ρ₂ l * (a * x 1 + b * y 1) := by rw [hab, one_mul]
        _ = _ := by ring
    rw [hsplit]
    exact add_nonneg (mul_nonneg ha hx') (mul_nonneg hb hy')

theorem triBaryCoord_nonneg_of_norm_le {ρ₂ : ℝ} (hρ₂ : 0 < ρ₂) (l : Fin 3)
    {uv : EuclideanSpace ℝ (Fin 2)} (huv : ‖uv‖ ≤ ρ₂) :
    0 ≤ triBaryCoord hρ₂ l uv := by
  have hsq : uv 0 ^ 2 + uv 1 ^ 2 ≤ ρ₂ ^ 2 := by
    have hn := (sq_le_sq₀ (norm_nonneg uv) hρ₂.le).mpr huv
    rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs] at hn
  have hρpos : 0 < 6 * ρ₂ := by linarith
  have h3ρpos : 0 < 3 * ρ₂ := by linarith
  rw [triBaryCoord_eq hρ₂ l uv]
  fin_cases l <;> dsimp
  · rw [triGradU_zero, triGradV_zero, zero_mul, add_zero]
    have h0sq : uv 0 ^ 2 ≤ ρ₂ ^ 2 := by nlinarith [sq_nonneg (uv 1)]
    have habs : -ρ₂ ≤ uv 0 := by nlinarith [sq_nonneg (uv 0 + ρ₂), sq_nonneg (uv 0 - ρ₂)]
    rw [show 1 / 3 + 1 / (3 * ρ₂) * uv 0 = (ρ₂ + uv 0) / (3 * ρ₂) by
      field_simp [ne_of_gt hρ₂]]
    exact div_nonneg (by linarith) h3ρpos.le
  · rw [triGradU_one, triGradV_one]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hcomb : (-uv 0 + Real.sqrt 3 * uv 1) ^ 2 ≤ (2 * ρ₂) ^ 2 := by
      have hid : (-uv 0 + Real.sqrt 3 * uv 1) ^ 2 + (Real.sqrt 3 * uv 0 + uv 1) ^ 2 =
          4 * (uv 0 ^ 2 + uv 1 ^ 2) := by
        calc
          (-uv 0 + Real.sqrt 3 * uv 1) ^ 2 + (Real.sqrt 3 * uv 0 + uv 1) ^ 2
              = (1 + Real.sqrt 3 ^ 2) * uv 0 ^ 2 + (Real.sqrt 3 ^ 2 + 1) * uv 1 ^ 2 := by ring
          _ = 4 * (uv 0 ^ 2 + uv 1 ^ 2) := by rw [hsq3]; ring
      nlinarith [sq_nonneg (Real.sqrt 3 * uv 0 + uv 1)]
    have hlow : -(2 * ρ₂) ≤ -uv 0 + Real.sqrt 3 * uv 1 := by
      nlinarith [sq_nonneg (-uv 0 + Real.sqrt 3 * uv 1 + 2 * ρ₂)]
    rw [show 1 / 3 + -1 / (6 * ρ₂) * uv 0 + Real.sqrt 3 / (6 * ρ₂) * uv 1 =
        (2 * ρ₂ + (-uv 0 + Real.sqrt 3 * uv 1)) / (6 * ρ₂) by
      field_simp [ne_of_gt hρ₂]; ring]
    exact div_nonneg (by linarith) hρpos.le
  · rw [triGradU_two, triGradV_two]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hcomb : (-uv 0 - Real.sqrt 3 * uv 1) ^ 2 ≤ (2 * ρ₂) ^ 2 := by
      have hid : (-uv 0 - Real.sqrt 3 * uv 1) ^ 2 + (Real.sqrt 3 * uv 0 - uv 1) ^ 2 =
          4 * (uv 0 ^ 2 + uv 1 ^ 2) := by
        calc
          (-uv 0 - Real.sqrt 3 * uv 1) ^ 2 + (Real.sqrt 3 * uv 0 - uv 1) ^ 2
              = (1 + Real.sqrt 3 ^ 2) * uv 0 ^ 2 + (Real.sqrt 3 ^ 2 + 1) * uv 1 ^ 2 := by ring
          _ = 4 * (uv 0 ^ 2 + uv 1 ^ 2) := by rw [hsq3]; ring
      nlinarith [sq_nonneg (Real.sqrt 3 * uv 0 - uv 1)]
    have hlow : -(2 * ρ₂) ≤ -uv 0 - Real.sqrt 3 * uv 1 := by
      nlinarith [sq_nonneg (-uv 0 - Real.sqrt 3 * uv 1 + 2 * ρ₂)]
    rw [show 1 / 3 + -1 / (6 * ρ₂) * uv 0 + -Real.sqrt 3 / (6 * ρ₂) * uv 1 =
        (2 * ρ₂ + (-uv 0 - Real.sqrt 3 * uv 1)) / (6 * ρ₂) by
      field_simp [ne_of_gt hρ₂]; ring]
    exact div_nonneg (by linarith) hρpos.le

/-- Any point `(ρ₂ cos θ, ρ₂ sin θ)` on the circle of radius `ρ₂` lies in `△` with
nonnegative barycentric coordinates (`conics_3d.tex:252`). -/
theorem triBaryCoord_circle_nonneg {ρ₂ : ℝ} (hρ₂ : 0 < ρ₂) (l : Fin 3) (θ : ℝ) :
    0 ≤ triBaryCoord hρ₂ l !₂[ρ₂ * Real.cos θ, ρ₂ * Real.sin θ] := by
  refine triBaryCoord_nonneg_of_norm_le hρ₂ l ?_
  rw [← sq_le_sq₀ (norm_nonneg _) hρ₂.le, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  exact le_of_eq (by
    calc
      (ρ₂ * Real.cos θ) ^ 2 + (ρ₂ * Real.sin θ) ^ 2
          = ρ₂ ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = ρ₂ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one])

theorem circle_mem_convexHull_eqTriVert {ρ₂ : ℝ} (hρ₂ : 0 < ρ₂) (θ : ℝ) :
    !₂[ρ₂ * Real.cos θ, ρ₂ * Real.sin θ] ∈ convexHull ℝ (Set.range (eqTriVert ρ₂)) := by
  let uv : EuclideanSpace ℝ (Fin 2) := !₂[ρ₂ * Real.cos θ, ρ₂ * Real.sin θ]
  have hsum := sum_triBaryCoord hρ₂ uv
  have hcomb : Finset.univ.affineCombination ℝ (eqTriVert ρ₂) (fun l ↦ triBaryCoord hρ₂ l uv) =
      uv := by
    have h0 := (triAffineBasis hρ₂).affineCombination_coord_eq_self uv
    have hfun : ⇑(triAffineBasis hρ₂) = eqTriVert ρ₂ := funext (triAffineBasis_apply hρ₂)
    rwa [hfun] at h0
  change uv ∈ convexHull ℝ (Set.range (eqTriVert ρ₂))
  rw [← hcomb]
  exact affineCombination_mem_convexHull (fun l _ ↦ triBaryCoord_circle_nonneg hρ₂ l θ) hsum

end Papers.arxiv_2012_03229
