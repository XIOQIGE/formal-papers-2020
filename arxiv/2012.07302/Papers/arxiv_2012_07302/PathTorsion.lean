module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Grigor'yan, Yong Lin, Shing-Tung
   Yau, "Torsion of digraphs and path complexes", arXiv:2012.07302 (v1),
   https://arxiv.org/abs/2012.07302. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_07302.AnalyticTorsion
public import PaperLib.Combinatorics.Digraph.PathInnerProduct
public import PaperLib.Combinatorics.Digraph.PathBoxComplex
public import PaperLib.Combinatorics.Digraph.PathJoin

import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Path-Complex Torsion, Normalized Rescaling, Isometry Invariance, and Iterated Powers

This module specializes metric Reidemeister torsion and analytic torsion to GLMY path complexes
`P : PathComplex V`, proves the standard-vs-normalized factorial rescaling identities of
Section 3.2, establishes isometric chain-isomorphism and digraph-isomorphism invariance of torsion
and Euler characteristic, and defines the iterated Cartesian box powers `boxPow` and join powers
`joinPow`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2012_07302.hasBoundedSupport_chainComplex`,
  `Papers.arxiv_2012_07302.hasBoundedSupport_augmentedChainComplex`,
  `Papers.arxiv_2012_07302.finrank_chainComplex_X_ofNat`,
  `Papers.arxiv_2012_07302.finrank_chainComplex_homology_ofNat`
* `Papers.arxiv_2012_07302.pathStdReidemeisterTorsion`,
  `Papers.arxiv_2012_07302.pathNormReidemeisterTorsion`,
  `Papers.arxiv_2012_07302.logPathStdAnalyticTorsion`,
  `Papers.arxiv_2012_07302.pathStdAnalyticTorsion`,
  `Papers.arxiv_2012_07302.logPathNormAnalyticTorsion`,
  `Papers.arxiv_2012_07302.pathNormAnalyticTorsion`,
  `Papers.arxiv_2012_07302.logPathReducedAnalyticTorsion`,
  `Papers.arxiv_2012_07302.pathReducedAnalyticTorsion`
* `Papers.arxiv_2012_07302.pathStdReidemeisterTorsion_eq_analytic`,
  `Papers.arxiv_2012_07302.pathNormReidemeisterTorsion_eq_analytic`
* `Papers.arxiv_2012_07302.pathNormReidemeisterTorsion_eq_std_mul_prod`,
  `Papers.arxiv_2012_07302.pathNormAnalyticTorsion_eq_std_mul_prod`,
  `Papers.arxiv_2012_07302.pathStdAnalyticTorsion_eq_norm_mul_prod`,
  `Papers.arxiv_2012_07302.logPathNormAnalyticTorsion_eq_std_add_sum`,
  `Papers.arxiv_2012_07302.pathNormReidemeisterTorsion_eq_std_mul_partial_sums`,
  `Papers.arxiv_2012_07302.pathNormAnalyticTorsion_eq_std_mul_partial_sums`
* `Papers.arxiv_2012_07302.analyticTorsion_eq_of_isometricIso`,
  `Papers.arxiv_2012_07302.metricReidemeisterTorsion_eq_of_isometricIso`,
  `Papers.arxiv_2012_07302.pathStdAnalyticTorsion_mapEquiv`,
  `Papers.arxiv_2012_07302.pathNormAnalyticTorsion_mapEquiv`,
  `Papers.arxiv_2012_07302.pathStdReidemeisterTorsion_mapEquiv`,
  `Papers.arxiv_2012_07302.pathNormReidemeisterTorsion_mapEquiv`
* `Papers.arxiv_2012_07302.pointPathComplex`, `Papers.arxiv_2012_07302.iterProdVertex`,
  `Papers.arxiv_2012_07302.boxPow`, `Papers.arxiv_2012_07302.digraphBoxPow`,
  `Papers.arxiv_2012_07302.digraphBoxPow_pathComplex`,
  `Papers.arxiv_2012_07302.iterJoinVertex`, `Papers.arxiv_2012_07302.joinPow`,
  `Papers.arxiv_2012_07302.digraphJoinPow`,
  `Papers.arxiv_2012_07302.digraphJoinPow_pathComplex`

## Source correspondence

* `arXiv:2012.07302v1` (`Torsione.tex`), Section 3.2: eqs. `\label{logp!}` and `\label{rk}`.
* `arXiv:2012.07302v1` (`Torsione.tex`), Section 3.4: `T(P) = τ(P)` and `T'(P) = τ'(P)`.
* `arXiv:2012.07302v1` (`Torsione.tex`), Section 4.4 (`P^{\Box n}`) & Section 5.4 (`P^{\ast n}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_07302

open CategoryTheory Module PathHomology
open scoped InnerProductSpace

universe u v w

noncomputable section

section BoundedSupportBridges

/-- A path complex `P` with bounded `∂`-invariant chains over `ℝ` yields a bounded-support
unreduced chain complex `P.chainComplex ℝ`. -/
theorem hasBoundedSupport_chainComplex {V : Type u} {P : PathComplex V}
    (hP : P.HasBoundedInvariant ℝ) : HasBoundedSupport (P.chainComplex ℝ) :=
  hasBoundedSupport_iff.mpr (P.finite_finrank_chainComplex_X_ne_zero (R := ℝ) hP)

/-- A path complex `P` with bounded `∂`-invariant chains over `ℝ` yields a bounded-support
augmented chain complex `P.augmentedChainComplex ℝ`. -/
theorem hasBoundedSupport_augmentedChainComplex {V : Type u} {P : PathComplex V}
    (hP : P.HasBoundedInvariant ℝ) : HasBoundedSupport (P.augmentedChainComplex ℝ) := by
  obtain ⟨N, hN⟩ := (P.hasBoundedInvariant_iff ℝ).mp hP
  refine HasBoundedSupport.of_finrank_eq_zero_outside (-1 : ℤ) (N : ℤ) fun i hi ↦ ?_
  cases i with
  | negSucc k =>
    cases k with
    | zero => exact absurd (show (-1 : ℤ) < (-1 : ℤ) ∨ (N : ℤ) < (-1 : ℤ) from hi) (by omega)
    | succ k =>
      have : Subsingleton ((P.augmentedChainComplex ℝ).X (Int.negSucc (k + 1))) :=
        P.subsingleton_augmentedChainComplex_X_of_lt_negOne ℝ (by omega)
      exact Module.finrank_zero_of_subsingleton
  | ofNat p =>
    have hpN : p > N := by
      rw [Int.ofNat_eq_natCast] at hi
      omega
    have hsub : Subsingleton (P.invariantSubmodule ℝ p) := hN p hpN
    have : Subsingleton ((P.augmentedChainComplex ℝ).X (Int.ofNat p)) :=
      (P.augChainComplexXEquiv ℝ (Int.ofNat p)).toEquiv.subsingleton_congr.mpr hsub
    exact Module.finrank_zero_of_subsingleton

/-- Identification of the `ℝ`-finrank of `(P.chainComplex ℝ).X (p : ℤ)` with
`Module.finrank ℝ (P.invariantSubmodule ℝ p)`. -/
theorem finrank_chainComplex_X_ofNat {V : Type u} (P : PathComplex V) (p : ℕ) :
    Module.finrank ℝ ((P.chainComplex ℝ).X (p : ℤ)) =
      Module.finrank ℝ (P.invariantSubmodule ℝ p) :=
  (P.chainComplexXEquiv ℝ p).finrank_eq

/-- Identification of the `ℝ`-finrank of `(P.chainComplex ℝ).homology (p : ℤ)` with
`Module.finrank ℝ (P.pathHomology ℝ p)`. -/
theorem finrank_chainComplex_homology_ofNat {V : Type u} (P : PathComplex V) (p : ℕ) :
    Module.finrank ℝ ((P.chainComplex ℝ).homology (p : ℤ)) =
      Module.finrank ℝ (P.pathHomology ℝ p) := by
  rw [← P.pathHomology_def ℝ p]

/-- Identification of the `ℝ`-finrank of `(P.augmentedChainComplex ℝ).X (p : ℤ)` with
`Module.finrank ℝ (P.invariantSubmodule ℝ p)`. -/
theorem finrank_augmentedChainComplex_X_ofNat {V : Type u} (P : PathComplex V) (p : ℕ) :
    Module.finrank ℝ ((P.augmentedChainComplex ℝ).X (p : ℤ)) =
      Module.finrank ℝ (P.invariantSubmodule ℝ p) :=
  (P.augChainComplexXEquiv ℝ (p : ℤ)).finrank_eq

/-- The degree-`-1` chain space of `P.augmentedChainComplex ℝ` has `ℝ`-finrank `1`. -/
theorem finrank_augmentedChainComplex_X_negOne {V : Type u} (P : PathComplex V) :
    Module.finrank ℝ ((P.augmentedChainComplex ℝ).X (-1)) = 1 := by
  rw [(P.augChainComplexXEquiv ℝ (-1)).finrank_eq, PathComplex.augInvariantSubmodule_negOne,
    finrank_top]
  let eNeg : AugPath V (-1) ≃ Unit :=
    ⟨fun _ ↦ (), fun _ ↦ augEmpty V, fun x ↦ eq_augEmpty x, fun _ ↦ rfl⟩
  let e : AugmentedRegularSpace ℝ V (-1) ≃ₗ[ℝ] ℝ := (Finsupp.domLCongr eNeg).trans
    ((Finsupp.linearEquivFunOnFinite ℝ ℝ Unit).trans (LinearEquiv.funUnique Unit ℝ ℝ))
  rw [e.finrank_eq, Module.finrank_self]

end BoundedSupportBridges

section PathComplexTorsions

/-- Standard metric Reidemeister torsion `τ(P)` of a finite path complex `P`. -/
def pathStdReidemeisterTorsion {V : Type u} [Finite V] (P : PathComplex V) : ℝ :=
  metricReidemeisterTorsion (P.chainComplex ℝ) P.stdInnerStructure

theorem pathStdReidemeisterTorsion_def {V : Type u} [Finite V] (P : PathComplex V) :
    pathStdReidemeisterTorsion P =
      metricReidemeisterTorsion (P.chainComplex ℝ) P.stdInnerStructure := by rfl

/-- Normalized metric Reidemeister torsion `τ'(P)` of a finite path complex `P`. -/
def pathNormReidemeisterTorsion {V : Type u} [Finite V] (P : PathComplex V) : ℝ :=
  metricReidemeisterTorsion (P.chainComplex ℝ) P.normInnerStructure

theorem pathNormReidemeisterTorsion_def {V : Type u} [Finite V] (P : PathComplex V) :
    pathNormReidemeisterTorsion P =
      metricReidemeisterTorsion (P.chainComplex ℝ) P.normInnerStructure := by rfl

/-- Logarithmic standard analytic torsion `log T(P)` of a finite path complex `P`. -/
def logPathStdAnalyticTorsion {V : Type u} [Finite V] (P : PathComplex V) : ℝ :=
  logAnalyticTorsion (P.chainComplex ℝ) P.stdInnerStructure

theorem logPathStdAnalyticTorsion_def {V : Type u} [Finite V] (P : PathComplex V) :
    logPathStdAnalyticTorsion P =
      logAnalyticTorsion (P.chainComplex ℝ) P.stdInnerStructure := by rfl

/-- Standard analytic torsion `T(P)` of a finite path complex `P`. -/
def pathStdAnalyticTorsion {V : Type u} [Finite V] (P : PathComplex V) : ℝ :=
  analyticTorsion (P.chainComplex ℝ) P.stdInnerStructure

theorem pathStdAnalyticTorsion_def {V : Type u} [Finite V] (P : PathComplex V) :
    pathStdAnalyticTorsion P = analyticTorsion (P.chainComplex ℝ) P.stdInnerStructure := by rfl

/-- Logarithmic normalized analytic torsion `log T'(P)` of a finite path complex `P`. -/
def logPathNormAnalyticTorsion {V : Type u} [Finite V] (P : PathComplex V) : ℝ :=
  logAnalyticTorsion (P.chainComplex ℝ) P.normInnerStructure

theorem logPathNormAnalyticTorsion_def {V : Type u} [Finite V] (P : PathComplex V) :
    logPathNormAnalyticTorsion P =
      logAnalyticTorsion (P.chainComplex ℝ) P.normInnerStructure := by rfl

/-- Normalized analytic torsion `T'(P)` of a finite path complex `P`. -/
def pathNormAnalyticTorsion {V : Type u} [Finite V] (P : PathComplex V) : ℝ :=
  analyticTorsion (P.chainComplex ℝ) P.normInnerStructure

theorem pathNormAnalyticTorsion_def {V : Type u} [Finite V] (P : PathComplex V) :
    pathNormAnalyticTorsion P =
      analyticTorsion (P.chainComplex ℝ) P.normInnerStructure := by rfl

/-- Logarithmic reduced analytic torsion `log \widetilde{T}(P)` of a finite path complex `P`. -/
def logPathReducedAnalyticTorsion {V : Type u} [Finite V] (P : PathComplex V) : ℝ :=
  logAnalyticTorsion (P.augmentedChainComplex ℝ) P.augStdInnerStructure

theorem logPathReducedAnalyticTorsion_def {V : Type u} [Finite V] (P : PathComplex V) :
    logPathReducedAnalyticTorsion P =
      logAnalyticTorsion (P.augmentedChainComplex ℝ) P.augStdInnerStructure := by rfl

/-- Reduced analytic torsion `\widetilde{T}(P)` of a finite path complex `P`. -/
def pathReducedAnalyticTorsion {V : Type u} [Finite V] (P : PathComplex V) : ℝ :=
  analyticTorsion (P.augmentedChainComplex ℝ) P.augStdInnerStructure

theorem pathReducedAnalyticTorsion_def {V : Type u} [Finite V] (P : PathComplex V) :
    pathReducedAnalyticTorsion P =
      analyticTorsion (P.augmentedChainComplex ℝ) P.augStdInnerStructure := by rfl

/-- Strict positivity `0 < τ(P)` when `P` has bounded `∂`-invariant chains over `ℝ`. -/
theorem pathStdReidemeisterTorsion_pos {V : Type u} [Finite V] {P : PathComplex V}
    (hP : P.HasBoundedInvariant ℝ) : 0 < pathStdReidemeisterTorsion P := by
  rw [pathStdReidemeisterTorsion_def]
  exact metricReidemeisterTorsion_pos (P.chainComplex ℝ) P.stdInnerStructure
    (hasBoundedSupport_chainComplex hP)

/-- Strict positivity `0 < τ'(P)` when `P` has bounded `∂`-invariant chains over `ℝ`. -/
theorem pathNormReidemeisterTorsion_pos {V : Type u} [Finite V] {P : PathComplex V}
    (hP : P.HasBoundedInvariant ℝ) : 0 < pathNormReidemeisterTorsion P := by
  rw [pathNormReidemeisterTorsion_def]
  exact metricReidemeisterTorsion_pos (P.chainComplex ℝ) P.normInnerStructure
    (hasBoundedSupport_chainComplex hP)

/-- Strict positivity `0 < T(P)` of standard path-complex analytic torsion. -/
theorem pathStdAnalyticTorsion_pos {V : Type u} [Finite V] (P : PathComplex V) :
    0 < pathStdAnalyticTorsion P := by
  rw [pathStdAnalyticTorsion_def]
  exact analyticTorsion_pos (P.chainComplex ℝ) P.stdInnerStructure

/-- Strict positivity `0 < T'(P)` of normalized path-complex analytic torsion. -/
theorem pathNormAnalyticTorsion_pos {V : Type u} [Finite V] (P : PathComplex V) :
    0 < pathNormAnalyticTorsion P := by
  rw [pathNormAnalyticTorsion_def]
  exact analyticTorsion_pos (P.chainComplex ℝ) P.normInnerStructure

/-- Strict positivity `0 < \widetilde{T}(P)` of reduced path-complex analytic torsion. -/
theorem pathReducedAnalyticTorsion_pos {V : Type u} [Finite V] (P : PathComplex V) :
    0 < pathReducedAnalyticTorsion P := by
  rw [pathReducedAnalyticTorsion_def]
  exact analyticTorsion_pos (P.augmentedChainComplex ℝ) P.augStdInnerStructure

@[simp]
theorem log_pathStdAnalyticTorsion {V : Type u} [Finite V] (P : PathComplex V) :
    Real.log (pathStdAnalyticTorsion P) = logPathStdAnalyticTorsion P := by
  rw [pathStdAnalyticTorsion_def, logPathStdAnalyticTorsion_def, log_analyticTorsion]

@[simp]
theorem log_pathNormAnalyticTorsion {V : Type u} [Finite V] (P : PathComplex V) :
    Real.log (pathNormAnalyticTorsion P) = logPathNormAnalyticTorsion P := by
  rw [pathNormAnalyticTorsion_def, logPathNormAnalyticTorsion_def, log_analyticTorsion]

@[simp]
theorem log_pathReducedAnalyticTorsion {V : Type u} [Finite V] (P : PathComplex V) :
    Real.log (pathReducedAnalyticTorsion P) = logPathReducedAnalyticTorsion P := by
  rw [pathReducedAnalyticTorsion_def, logPathReducedAnalyticTorsion_def, log_analyticTorsion]

/-- Standard Ray–Singer equivalence for path complexes (`log τ(P) = log T(P)`). -/
theorem log_pathStdReidemeisterTorsion_eq_analytic {V : Type u} [Finite V] {P : PathComplex V}
    (hP : P.HasBoundedInvariant ℝ) :
    Real.log (pathStdReidemeisterTorsion P) = logPathStdAnalyticTorsion P := by
  rw [pathStdReidemeisterTorsion_def, logPathStdAnalyticTorsion_def]
  exact log_metricReidemeisterTorsion_eq_logAnalyticTorsion (P.chainComplex ℝ)
    (hasBoundedSupport_chainComplex hP) P.stdInnerStructure

/-- Standard Ray–Singer equivalence for path complexes (`τ(P) = T(P)`). -/
theorem pathStdReidemeisterTorsion_eq_analytic {V : Type u} [Finite V] {P : PathComplex V}
    (hP : P.HasBoundedInvariant ℝ) :
    pathStdReidemeisterTorsion P = pathStdAnalyticTorsion P := by
  rw [pathStdReidemeisterTorsion_def, pathStdAnalyticTorsion_def]
  exact metricReidemeisterTorsion_eq_analyticTorsion (P.chainComplex ℝ)
    (hasBoundedSupport_chainComplex hP) P.stdInnerStructure

/-- Normalized Ray–Singer equivalence for path complexes (`log τ'(P) = log T'(P)`). -/
theorem log_pathNormReidemeisterTorsion_eq_analytic {V : Type u} [Finite V] {P : PathComplex V}
    (hP : P.HasBoundedInvariant ℝ) :
    Real.log (pathNormReidemeisterTorsion P) = logPathNormAnalyticTorsion P := by
  rw [pathNormReidemeisterTorsion_def, logPathNormAnalyticTorsion_def]
  exact log_metricReidemeisterTorsion_eq_logAnalyticTorsion (P.chainComplex ℝ)
    (hasBoundedSupport_chainComplex hP) P.normInnerStructure

/-- Normalized Ray–Singer equivalence for path complexes (`τ'(P) = T'(P)`). -/
theorem pathNormReidemeisterTorsion_eq_analytic {V : Type u} [Finite V] {P : PathComplex V}
    (hP : P.HasBoundedInvariant ℝ) :
    pathNormReidemeisterTorsion P = pathNormAnalyticTorsion P := by
  rw [pathNormReidemeisterTorsion_def, pathNormAnalyticTorsion_def]
  exact metricReidemeisterTorsion_eq_analyticTorsion (P.chainComplex ℝ)
    (hasBoundedSupport_chainComplex hP) P.normInnerStructure

end PathComplexTorsions

section NormalizedVsStandard

private theorem finrankSupport_chainComplex_subset_range {V : Type u} (P : PathComplex V)
    (N : ℕ) (hN : ∀ p > N, Subsingleton (P.invariantSubmodule ℝ p)) :
    GradedObject.finrankSupport (P.chainComplex ℝ).X ⊆
      ((Finset.range (N + 1)).map ⟨(Nat.cast : ℕ → ℤ), Nat.cast_injective⟩ : Finset ℤ) := by
  intro i hi
  rw [Finset.mem_coe, Finset.mem_map]
  cases i with
  | negSucc k =>
    have : Subsingleton ((P.chainComplex ℝ).X (Int.negSucc k)) :=
      P.subsingleton_chainComplex_X_of_lt_zero ℝ (Int.negSucc_lt_zero k)
    exact absurd Module.finrank_zero_of_subsingleton hi
  | ofNat p =>
    refine ⟨p, Finset.mem_range.mpr ?_, rfl⟩
    by_contra hgt
    have hp : p > N := by omega
    have : Subsingleton (P.invariantSubmodule ℝ p) := hN p hp
    have : Subsingleton ((P.chainComplex ℝ).X (Int.ofNat p)) :=
      (P.chainComplexXEquiv ℝ p).toEquiv.subsingleton_congr.mpr this
    exact hi Module.finrank_zero_of_subsingleton

/-- Standard-vs-normalized Reidemeister torsion formula (`Torsione.tex`, eq. `\label{logp!}`):
`τ'(P) = τ(P) * ∏_{p=0}^N (p!)^{\frac{1}{2}(-1)^{p+1}(\dim Ω_p - \dim H_p)}`. -/
theorem pathNormReidemeisterTorsion_eq_std_mul_prod {V : Type u} [Finite V] (P : PathComplex V)
    (N : ℕ) (hN : ∀ p > N, Subsingleton (P.invariantSubmodule ℝ p)) :
    pathNormReidemeisterTorsion P =
      pathStdReidemeisterTorsion P *
        ∏ p ∈ Finset.range (N + 1), (Nat.factorial p : ℝ) ^
          ((1 / 2 : ℝ) * (-1 : ℝ) ^ (p + 1) *
            ((Module.finrank ℝ (P.invariantSubmodule ℝ p) : ℝ) -
              (Module.finrank ℝ (P.pathHomology ℝ p) : ℝ))) := by
  let S : Finset ℤ := (Finset.range (N + 1)).map ⟨Nat.cast, Nat.cast_injective⟩
  have hS : GradedObject.finrankSupport (P.chainComplex ℝ).X ⊆ S :=
    finrankSupport_chainComplex_subset_range P N hN
  let c : ℤ → ℝ := fun i ↦ match i with
    | Int.ofNat p => (Nat.factorial p : ℝ)⁻¹
    | Int.negSucc _ => 1
  have hc : ∀ i ∈ S, 0 < c i := by
    rintro _ hi
    obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hi
    exact inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos p))
  have hscale : ∀ i ∈ S, ∀ u v : (P.chainComplex ℝ).X i,
      (P.normInnerStructure i).inner u v = c i * (P.stdInnerStructure i).inner u v := by
    rintro _ hi u v
    obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hi
    exact P.normInnerStructure_inner_eq_std p u v
  rw [pathNormReidemeisterTorsion_def, pathStdReidemeisterTorsion_def,
    metricReidemeisterTorsion_rescale P.stdInnerStructure P.normInnerStructure S hS hc hscale]
  congr 1
  rw [Finset.prod_map]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  have hpos : (0 : ℝ) ≤ (Nat.factorial p : ℝ) := Nat.cast_nonneg _
  change ((Nat.factorial p : ℝ)⁻¹) ^ ((1 / 2 : ℝ) * (-1 : ℝ) ^ (p : ℤ) *
      ((Module.finrank ℝ ((P.chainComplex ℝ).X (p : ℤ)) : ℝ) -
        (Module.finrank ℝ ((P.chainComplex ℝ).homology (p : ℤ)) : ℝ))) = _
  rw [Real.inv_rpow hpos, ← Real.rpow_neg hpos, finrank_chainComplex_X_ofNat,
    finrank_chainComplex_homology_ofNat]
  congr 1
  rw [zpow_natCast, pow_succ]
  ring

/-- Standard-vs-normalized analytic torsion formula (`Torsione.tex`, eq. `\label{logp!}`):
`T'(P) = T(P) * ∏_{p=0}^N (p!)^{\frac{1}{2}(-1)^{p+1}(\dim Ω_p - \dim H_p)}`. -/
theorem pathNormAnalyticTorsion_eq_std_mul_prod {V : Type u} [Finite V] (P : PathComplex V)
    (N : ℕ) (hN : ∀ p > N, Subsingleton (P.invariantSubmodule ℝ p)) :
    pathNormAnalyticTorsion P =
      pathStdAnalyticTorsion P *
        ∏ p ∈ Finset.range (N + 1), (Nat.factorial p : ℝ) ^
          ((1 / 2 : ℝ) * (-1 : ℝ) ^ (p + 1) *
            ((Module.finrank ℝ (P.invariantSubmodule ℝ p) : ℝ) -
              (Module.finrank ℝ (P.pathHomology ℝ p) : ℝ))) := by
  have hP : P.HasBoundedInvariant ℝ := (P.hasBoundedInvariant_iff ℝ).mpr ⟨N, hN⟩
  rw [← pathNormReidemeisterTorsion_eq_analytic hP, ← pathStdReidemeisterTorsion_eq_analytic hP]
  exact pathNormReidemeisterTorsion_eq_std_mul_prod P N hN

/-- Normalized-to-standard analytic torsion inversion formula:
`T(P) = T'(P) * ∏_{p=0}^N (p!)^{\frac{1}{2}(-1)^p(\dim Ω_p - \dim H_p)}`. -/
theorem pathStdAnalyticTorsion_eq_norm_mul_prod {V : Type u} [Finite V] (P : PathComplex V)
    (N : ℕ) (hN : ∀ p > N, Subsingleton (P.invariantSubmodule ℝ p)) :
    pathStdAnalyticTorsion P =
      pathNormAnalyticTorsion P *
        ∏ p ∈ Finset.range (N + 1), (Nat.factorial p : ℝ) ^
          ((1 / 2 : ℝ) * (-1 : ℝ) ^ p *
            ((Module.finrank ℝ (P.invariantSubmodule ℝ p) : ℝ) -
              (Module.finrank ℝ (P.pathHomology ℝ p) : ℝ))) := by
  rw [pathNormAnalyticTorsion_eq_std_mul_prod P N hN, mul_assoc, ← Finset.prod_mul_distrib]
  suffices ∏ p ∈ Finset.range (N + 1),
      (Nat.factorial p : ℝ) ^ ((1 / 2 : ℝ) * (-1 : ℝ) ^ (p + 1) *
        ((Module.finrank ℝ (P.invariantSubmodule ℝ p) : ℝ) -
          (Module.finrank ℝ (P.pathHomology ℝ p) : ℝ))) *
      (Nat.factorial p : ℝ) ^ ((1 / 2 : ℝ) * (-1 : ℝ) ^ p *
        ((Module.finrank ℝ (P.invariantSubmodule ℝ p) : ℝ) -
          (Module.finrank ℝ (P.pathHomology ℝ p) : ℝ))) = 1 by
    rw [this, mul_one]
  refine Finset.prod_eq_one fun p _ ↦ ?_
  have hpos : (0 : ℝ) < (Nat.factorial p : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
  rw [← Real.rpow_add hpos]
  have hexp : (1 / 2 : ℝ) * (-1 : ℝ) ^ (p + 1) *
      ((Module.finrank ℝ (P.invariantSubmodule ℝ p) : ℝ) -
        (Module.finrank ℝ (P.pathHomology ℝ p) : ℝ)) +
      (1 / 2 : ℝ) * (-1 : ℝ) ^ p *
      ((Module.finrank ℝ (P.invariantSubmodule ℝ p) : ℝ) -
        (Module.finrank ℝ (P.pathHomology ℝ p) : ℝ)) = 0 := by
    rw [pow_succ]; ring
  rw [hexp, Real.rpow_zero]

/-- Logarithmic standard-vs-normalized analytic torsion formula:
`log T'(P) = log T(P) + (1/2) ∑_{p=0}^N (-1)^{p+1} (\dim Ω_p - \dim H_p) \log(p!)`. -/
theorem logPathNormAnalyticTorsion_eq_std_add_sum {V : Type u} [Finite V] (P : PathComplex V)
    (N : ℕ) (hN : ∀ p > N, Subsingleton (P.invariantSubmodule ℝ p)) :
    logPathNormAnalyticTorsion P =
      logPathStdAnalyticTorsion P +
        (1 / 2 : ℝ) * ∑ p ∈ Finset.range (N + 1), (-1 : ℝ) ^ (p + 1) *
          ((Module.finrank ℝ (P.invariantSubmodule ℝ p) : ℝ) -
            (Module.finrank ℝ (P.pathHomology ℝ p) : ℝ)) *
          Real.log (Nat.factorial p) := by
  have hprod_ne : (∏ p ∈ Finset.range (N + 1), (Nat.factorial p : ℝ) ^
      ((1 / 2 : ℝ) * (-1 : ℝ) ^ (p + 1) *
        ((Module.finrank ℝ (P.invariantSubmodule ℝ p) : ℝ) -
          (Module.finrank ℝ (P.pathHomology ℝ p) : ℝ)))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ ↦
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos p)) _).ne'
  have hlog := congrArg Real.log (pathNormAnalyticTorsion_eq_std_mul_prod P N hN)
  rw [log_pathNormAnalyticTorsion,
    Real.log_mul (pathStdAnalyticTorsion_pos P).ne' hprod_ne,
    log_pathStdAnalyticTorsion,
    Real.log_prod (fun p _ ↦
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos p)) _).ne')] at hlog
  rw [hlog, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Real.log_rpow (Nat.cast_pos.mpr (Nat.factorial_pos p))]
  ring

private theorem sum_negOnePow_finrank_diff_eq_zero {V : Type u} [Finite V] (P : PathComplex V)
    (N : ℕ) (hN : ∀ p > N, Subsingleton (P.invariantSubmodule ℝ p)) :
    (∑ p ∈ Finset.range (N + 1), (-1 : ℝ) ^ p *
      ((Module.finrank ℝ (P.invariantSubmodule ℝ p) : ℝ) -
        (Module.finrank ℝ (P.pathHomology ℝ p) : ℝ))) = 0 := by
  have hP : P.HasBoundedInvariant ℝ := (P.hasBoundedInvariant_iff ℝ).mpr ⟨N, hN⟩
  have hC : HasBoundedSupport (P.chainComplex ℝ) := hasBoundedSupport_chainComplex hP
  let S : Finset ℤ := (Finset.range (N + 1)).map ⟨Nat.cast, Nat.cast_injective⟩
  have hS : GradedObject.finrankSupport (P.chainComplex ℝ).X ⊆ S :=
    finrankSupport_chainComplex_subset_range P N hN
  have hSH : GradedObject.finrankSupport (fun i ↦ (P.chainComplex ℝ).homology i) ⊆ S := by
    intro i hi
    by_contra hni
    exact hi (Nat.eq_zero_of_le_zero ((GradedObject.finrankSupport_subset_iff
      (P.chainComplex ℝ).X S).mp hS i hni ▸
      (P.chainComplex ℝ).finrank_homology_le_finrank_X i))
  have hchi := congrArg (Int.cast : ℤ → ℝ) (eulerChar_eq_homologyEulerChar (P.chainComplex ℝ) hC)
  rw [(P.chainComplex ℝ).eulerChar_eq_sum_finSet_of_finrankSupport_subset S hS,
    (P.chainComplex ℝ).homologyEulerChar_eq_sum_finSet_of_finrankSupport_subset S hSH] at hchi
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast,
    ComplexShape.eulerCharSignsDownInt_χ, negOnePow_coe_real, S, Finset.sum_map,
    Function.Embedding.coeFn_mk, zpow_natCast, finrank_chainComplex_X_ofNat,
    finrank_chainComplex_homology_ofNat] at hchi
  simp_rw [mul_sub, Finset.sum_sub_distrib, hchi, sub_self]

private theorem sum_negOnePow_succ_mul_log_factorial {V : Type u} [Finite V] (P : PathComplex V)
    (N : ℕ) (hN : ∀ p > N, Subsingleton (P.invariantSubmodule ℝ p)) :
    (∑ p ∈ Finset.range (N + 1), (-1 : ℝ) ^ (p + 1) *
      ((Module.finrank ℝ (P.invariantSubmodule ℝ p) : ℝ) -
        (Module.finrank ℝ (P.pathHomology ℝ p) : ℝ)) *
      Real.log (Nat.factorial p)) =
      ∑ k ∈ Finset.Icc 2 N,
        (∑ p ∈ Finset.range k, (-1 : ℝ) ^ p *
          ((Module.finrank ℝ (P.invariantSubmodule ℝ p) : ℝ) -
            (Module.finrank ℝ (P.pathHomology ℝ p) : ℝ))) *
          Real.log k := by
  let r : ℕ → ℝ := fun p ↦ (Module.finrank ℝ (P.invariantSubmodule ℝ p) : ℝ) -
    (Module.finrank ℝ (P.pathHomology ℝ p) : ℝ)
  change (∑ p ∈ Finset.range (N + 1), (-1 : ℝ) ^ (p + 1) * r p * Real.log (Nat.factorial p)) =
    ∑ k ∈ Finset.Icc 2 N, (∑ p ∈ Finset.range k, (-1 : ℝ) ^ p * r p) * Real.log k
  have hlog_fac : ∀ p : ℕ, Real.log (Nat.factorial p) =
      ∑ k ∈ Finset.Icc 2 p, Real.log k := fun p ↦ by
    have hfac : (Nat.factorial p : ℝ) = ∏ k ∈ Finset.Icc 2 p, (k : ℝ) := by
      rw [← Nat.cast_prod]
      congr 1
      clear r
      induction p with
      | zero => simp
      | succ m ih =>
        cases m with
        | zero => simp
        | succ k =>
          rw [Nat.factorial_succ, Finset.prod_Icc_succ_top (by omega : 2 ≤ k + 2) (fun i ↦ i),
            ih, mul_comm]
    rw [hfac, Real.log_prod fun k hk ↦ by
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      exact Nat.cast_ne_zero.mpr (by omega)]
  simp_rw [hlog_fac, Finset.mul_sum]
  have hsplit : (∑ p ∈ Finset.range (N + 1), ∑ k ∈ Finset.Icc 2 p,
      (-1 : ℝ) ^ (p + 1) * r p * Real.log k) =
      ∑ p ∈ Finset.Icc 2 N, ∑ k ∈ Finset.Icc 2 p, (-1 : ℝ) ^ (p + 1) * r p * Real.log k := by
    symm
    refine Finset.sum_subset (fun p hp ↦ ?_) (fun p hp hpnot ↦ ?_)
    · rw [Finset.mem_Icc] at hp
      exact Finset.mem_range.mpr (by omega)
    · rw [Finset.mem_range] at hp
      rw [Finset.mem_Icc, not_and_or, not_le] at hpnot
      rcases hpnot with hp2 | hpN
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      · omega
  rw [hsplit]
  have hswap : (∑ p ∈ Finset.Icc 2 N, ∑ k ∈ Finset.Icc 2 p,
      (-1 : ℝ) ^ (p + 1) * r p * Real.log k) =
      ∑ k ∈ Finset.Icc 2 N, ∑ p ∈ Finset.Icc k N,
        (-1 : ℝ) ^ (p + 1) * r p * Real.log k := by
    rw [Finset.sum_sigma' (Finset.Icc 2 N) (fun p ↦ Finset.Icc 2 p)
          (fun p k ↦ (-1 : ℝ) ^ (p + 1) * r p * Real.log k),
        Finset.sum_sigma' (Finset.Icc 2 N) (fun k ↦ Finset.Icc k N)
          (fun k p ↦ (-1 : ℝ) ^ (p + 1) * r p * Real.log k)]
    refine Finset.sum_bij (fun x _ ↦ ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨p, k⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hx ⊢
      exact ⟨⟨hx.2.1, hx.2.2.trans hx.1.2⟩, ⟨hx.2.2, hx.1.2⟩⟩
    · rintro ⟨p₁, k₁⟩ _ ⟨p₂, k₂⟩ _ heq
      cases heq; rfl
    · rintro ⟨k, p⟩ hy
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hy
      exact ⟨⟨p, k⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hy.1.1.trans hy.2.1, hy.2.2⟩,
        Finset.mem_Icc.mpr ⟨hy.1.1, hy.2.1⟩⟩, rfl⟩
    · rintro ⟨p, k⟩ _; rfl
  rw [hswap]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [← Finset.sum_mul]
  congr 1
  have hkN : k ≤ N + 1 := Nat.le_succ_of_le (Finset.mem_Icc.mp hk).2
  have hpart : (∑ p ∈ Finset.range k, (-1 : ℝ) ^ p * r p) +
      ∑ p ∈ Finset.Icc k N, (-1 : ℝ) ^ p * r p = 0 := by
    rw [show Finset.Icc k N = Finset.Ico k (N + 1) from rfl, Finset.sum_range_add_sum_Ico _ hkN]
    exact sum_negOnePow_finrank_diff_eq_zero P N hN
  have hneg : (∑ p ∈ Finset.Icc k N, (-1 : ℝ) ^ (p + 1) * r p) =
      - ∑ p ∈ Finset.Icc k N, (-1 : ℝ) ^ p * r p := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [pow_succ]; ring
  linarith

/-- Partial-sum exponent form of the standard-vs-normalized Reidemeister torsion formula
(`Torsione.tex`, eq. `\label{rk}`). -/
theorem pathNormReidemeisterTorsion_eq_std_mul_partial_sums {V : Type u} [Finite V]
    (P : PathComplex V) (N : ℕ) (hN : ∀ p > N, Subsingleton (P.invariantSubmodule ℝ p)) :
    pathNormReidemeisterTorsion P =
      pathStdReidemeisterTorsion P *
        (∏ k ∈ Finset.Icc 2 N, (k : ℝ) ^
          (∑ p ∈ Finset.range k, (-1 : ℝ) ^ p *
            ((Module.finrank ℝ (P.invariantSubmodule ℝ p) : ℝ) -
              (Module.finrank ℝ (P.pathHomology ℝ p) : ℝ)))) ^ (1 / 2 : ℝ) := by
  have hP : P.HasBoundedInvariant ℝ := (P.hasBoundedInvariant_iff ℝ).mpr ⟨N, hN⟩
  rw [pathNormReidemeisterTorsion_eq_analytic hP, pathStdReidemeisterTorsion_eq_analytic hP]
  have hrhs_pos : 0 < pathStdAnalyticTorsion P *
      (∏ k ∈ Finset.Icc 2 N, (k : ℝ) ^
        (∑ p ∈ Finset.range k, (-1 : ℝ) ^ p *
          ((Module.finrank ℝ (P.invariantSubmodule ℝ p) : ℝ) -
            (Module.finrank ℝ (P.pathHomology ℝ p) : ℝ)))) ^ (1 / 2 : ℝ) := by
    refine mul_pos (pathStdAnalyticTorsion_pos P) (Real.rpow_pos_of_pos ?_ _)
    refine Finset.prod_pos fun k hk ↦ Real.rpow_pos_of_pos ?_ _
    exact Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
  rw [← Real.exp_log (pathNormAnalyticTorsion_pos P), ← Real.exp_log hrhs_pos]
  congr 1
  have hprod_pos : 0 < ∏ k ∈ Finset.Icc 2 N, (k : ℝ) ^
      (∑ p ∈ Finset.range k, (-1 : ℝ) ^ p *
        ((Module.finrank ℝ (P.invariantSubmodule ℝ p) : ℝ) -
          (Module.finrank ℝ (P.pathHomology ℝ p) : ℝ))) :=
    Finset.prod_pos fun k hk ↦ Real.rpow_pos_of_pos
      (Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)) _
  rw [log_pathNormAnalyticTorsion, logPathNormAnalyticTorsion_eq_std_add_sum P N hN,
    sum_negOnePow_succ_mul_log_factorial P N hN,
    Real.log_mul (pathStdAnalyticTorsion_pos P).ne' (Real.rpow_pos_of_pos hprod_pos _).ne',
    log_pathStdAnalyticTorsion, Real.log_rpow hprod_pos,
    Real.log_prod fun k hk ↦ (Real.rpow_pos_of_pos
      (Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)) _).ne']
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Real.log_rpow (Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hk).1; omega))]

/-- Partial-sum exponent form of the standard-vs-normalized analytic torsion formula
(`Torsione.tex`, eq. `\label{rk}`). -/
theorem pathNormAnalyticTorsion_eq_std_mul_partial_sums {V : Type u} [Finite V]
    (P : PathComplex V) (N : ℕ) (hN : ∀ p > N, Subsingleton (P.invariantSubmodule ℝ p)) :
    pathNormAnalyticTorsion P =
      pathStdAnalyticTorsion P *
        (∏ k ∈ Finset.Icc 2 N, (k : ℝ) ^
          (∑ p ∈ Finset.range k, (-1 : ℝ) ^ p *
            ((Module.finrank ℝ (P.invariantSubmodule ℝ p) : ℝ) -
              (Module.finrank ℝ (P.pathHomology ℝ p) : ℝ)))) ^ (1 / 2 : ℝ) := by
  have hP : P.HasBoundedInvariant ℝ := (P.hasBoundedInvariant_iff ℝ).mpr ⟨N, hN⟩
  rw [← pathNormReidemeisterTorsion_eq_analytic hP, ← pathStdReidemeisterTorsion_eq_analytic hP]
  exact pathNormReidemeisterTorsion_eq_std_mul_partial_sums P N hN

end NormalizedVsStandard

section IsometricInvariance

private theorem d_eq_of_chainEquiv {C₁ : ChainComplex (ModuleCat.{u} ℝ) ℤ}
    {C₂ : ChainComplex (ModuleCat.{v} ℝ) ℤ} (e : ∀ i : ℤ, C₁.X i ≃ₗ[ℝ] C₂.X i)
    (hd : ∀ (i : ℤ) (u : C₁.X i), (C₂.d i (i - 1)).hom (e i u) = e (i - 1) ((C₁.d i (i - 1)).hom u))
    (i j : ℤ) (u : C₁.X i) :
    (C₂.d i j).hom (e i u) = e j ((C₁.d i j).hom u) := by
  by_cases hij : j = i - 1
  · subst hij; exact hd i u
  · have hrel : ¬ (ComplexShape.down ℤ).Rel i j := by
      rw [ComplexShape.down_Rel]; exact fun h ↦ hij (by omega)
    rw [C₁.shape i j hrel, C₂.shape i j hrel]; simp

private theorem dAdjoint_eq_of_isometricEquiv {C₁ : ChainComplex (ModuleCat.{u} ℝ) ℤ}
    [∀ i : ℤ, FiniteDimensional ℝ (C₁.X i)] {ι₁ : InnerStructure C₁}
    {C₂ : ChainComplex (ModuleCat.{v} ℝ) ℤ} [∀ i : ℤ, FiniteDimensional ℝ (C₂.X i)]
    {ι₂ : InnerStructure C₂} (e : ∀ i : ℤ, C₁.X i ≃ₗ[ℝ] C₂.X i)
    (hd : ∀ (i : ℤ) (u : C₁.X i), (C₂.d i (i - 1)).hom (e i u) = e (i - 1) ((C₁.d i (i - 1)).hom u))
    (hinner : ∀ (i : ℤ) (u v : C₁.X i), (ι₂ i).inner (e i u) (e i v) = (ι₁ i).inner u v)
    (i j : ℤ) (v : C₁.X j) :
    dAdjoint C₂ ι₂ i j (e j v) = e i (dAdjoint C₁ ι₁ i j v) := by
  rw [← sub_eq_zero]
  apply (inner_self_eq_zero_core ι₂ i _).mp
  let diff : C₂.X i := dAdjoint C₂ ι₂ i j (e j v) - e i (dAdjoint C₁ ι₁ i j v)
  let u : C₁.X i := (e i).symm diff
  have hdiff : e i u = diff := (e i).apply_symm_apply diff
  have hdiff' : (ι₂ i).inner diff diff = (ι₂ i).inner (e i u) diff := by rw [hdiff]
  change (ι₂ i).inner diff diff = 0
  rw [hdiff', ← inner_ofChain ι₂ i, ofChain_sub, inner_sub_right, inner_ofChain, inner_ofChain]
  have h1 : (ι₂ i).inner (e i u) (dAdjoint C₂ ι₂ i j (e j v)) =
      (ι₂ i).inner (e i u) (e i (dAdjoint C₁ ι₁ i j v)) := by
    rw [← inner_d_left C₂ ι₂ i j, d_eq_of_chainEquiv e hd i j u, hinner j,
      inner_d_left C₁ ι₁ i j, ← hinner i]
  rw [h1, sub_self]

private theorem hodgeLaplacian_eq_of_isometricEquiv {C₁ : ChainComplex (ModuleCat.{u} ℝ) ℤ}
    [∀ i : ℤ, FiniteDimensional ℝ (C₁.X i)] {ι₁ : InnerStructure C₁}
    {C₂ : ChainComplex (ModuleCat.{v} ℝ) ℤ} [∀ i : ℤ, FiniteDimensional ℝ (C₂.X i)]
    {ι₂ : InnerStructure C₂} (e : ∀ i : ℤ, C₁.X i ≃ₗ[ℝ] C₂.X i)
    (hd : ∀ (i : ℤ) (u : C₁.X i), (C₂.d i (i - 1)).hom (e i u) = e (i - 1) ((C₁.d i (i - 1)).hom u))
    (hinner : ∀ (i : ℤ) (u v : C₁.X i), (ι₂ i).inner (e i u) (e i v) = (ι₁ i).inner u v)
    (i : ℤ) (u : C₁.X i) :
    hodgeLaplacian C₂ ι₂ i (e i u) = e i (hodgeLaplacian C₁ ι₁ i u) := by
  rw [hodgeLaplacian_apply, hodgeLaplacian_apply, map_add, boundaryAdjoint_def,
    boundaryAdjoint_def, coboundaryMap_def, coboundaryMap_def, boundaryMap_apply,
    boundaryMap_apply, hd i u, dAdjoint_eq_of_isometricEquiv e hd hinner i (i - 1),
    dAdjoint_eq_of_isometricEquiv e hd hinner (i + 1) i,
    d_eq_of_chainEquiv e hd (i + 1) i]

/-- Spectral zeta invariance under cross-universe isometric chain equivalences. -/
theorem spectralZeta_eq_of_isometricEquiv {C₁ : ChainComplex (ModuleCat.{u} ℝ) ℤ}
    [∀ i : ℤ, FiniteDimensional ℝ (C₁.X i)] {ι₁ : InnerStructure C₁}
    {C₂ : ChainComplex (ModuleCat.{v} ℝ) ℤ} [∀ i : ℤ, FiniteDimensional ℝ (C₂.X i)]
    {ι₂ : InnerStructure C₂} (e : ∀ i : ℤ, C₁.X i ≃ₗ[ℝ] C₂.X i)
    (hd : ∀ (i : ℤ) (u : C₁.X i), (C₂.d i (i - 1)).hom (e i u) = e (i - 1) ((C₁.d i (i - 1)).hom u))
    (hinner : ∀ (i : ℤ) (u v : C₁.X i), (ι₂ i).inner (e i u) (e i v) = (ι₁ i).inner u v)
    (i : ℤ) (s : ℝ) :
    spectralZeta C₁ ι₁ i s = spectralZeta C₂ ι₂ i s := by
  rw [spectralZeta_eq_finsum_eigenspace, spectralZeta_eq_finsum_eigenspace]
  refine finsum_congr fun μ ↦ ?_
  split_ifs with hμ
  · have hmap : (laplacianEigenspace C₁ ι₁ i μ).map (e i).toLinearMap =
        laplacianEigenspace C₂ ι₂ i μ := by
      ext w
      simp only [Submodule.mem_map, LinearEquiv.coe_coe, mem_laplacianEigenspace_iff]
      refine ⟨?_, fun hw ↦ ⟨(e i).symm w, (e i).injective ?_, (e i).apply_symm_apply w⟩⟩
      · rintro ⟨u, hu, rfl⟩
        rw [hodgeLaplacian_eq_of_isometricEquiv e hd hinner i u, hu, map_smul]
      · rw [← hodgeLaplacian_eq_of_isometricEquiv e hd hinner i ((e i).symm w),
          (e i).apply_symm_apply w, hw, map_smul, (e i).apply_symm_apply w]
    have hfin : Module.finrank ℝ (laplacianEigenspace C₁ ι₁ i μ) =
        Module.finrank ℝ (laplacianEigenspace C₂ ι₂ i μ) := by
      rw [← hmap]
      exact ((e i).submoduleMap (laplacianEigenspace C₁ ι₁ i μ)).finrank_eq
    rw [hfin]
  · rfl

/-- Logarithmic analytic torsion invariance under cross-universe isometric chain equivalences. -/
theorem logAnalyticTorsion_eq_of_isometricEquiv {C₁ : ChainComplex (ModuleCat.{u} ℝ) ℤ}
    [∀ i : ℤ, FiniteDimensional ℝ (C₁.X i)] {ι₁ : InnerStructure C₁}
    {C₂ : ChainComplex (ModuleCat.{v} ℝ) ℤ} [∀ i : ℤ, FiniteDimensional ℝ (C₂.X i)]
    {ι₂ : InnerStructure C₂} (e : ∀ i : ℤ, C₁.X i ≃ₗ[ℝ] C₂.X i)
    (hd : ∀ (i : ℤ) (u : C₁.X i), (C₂.d i (i - 1)).hom (e i u) = e (i - 1) ((C₁.d i (i - 1)).hom u))
    (hinner : ∀ (i : ℤ) (u v : C₁.X i), (ι₂ i).inner (e i u) (e i v) = (ι₁ i).inner u v) :
    logAnalyticTorsion C₁ ι₁ = logAnalyticTorsion C₂ ι₂ := by
  rw [logAnalyticTorsion_def, logAnalyticTorsion_def]
  congr 1
  refine finsum_congr fun i ↦ ?_
  have hzeta : spectralZeta C₁ ι₁ i = spectralZeta C₂ ι₂ i :=
    funext (spectralZeta_eq_of_isometricEquiv e hd hinner i)
  rw [hzeta]

/-- Analytic torsion invariance under cross-universe isometric chain equivalences. -/
theorem analyticTorsion_eq_of_isometricEquiv {C₁ : ChainComplex (ModuleCat.{u} ℝ) ℤ}
    [∀ i : ℤ, FiniteDimensional ℝ (C₁.X i)] {ι₁ : InnerStructure C₁}
    {C₂ : ChainComplex (ModuleCat.{v} ℝ) ℤ} [∀ i : ℤ, FiniteDimensional ℝ (C₂.X i)]
    {ι₂ : InnerStructure C₂} (e : ∀ i : ℤ, C₁.X i ≃ₗ[ℝ] C₂.X i)
    (hd : ∀ (i : ℤ) (u : C₁.X i), (C₂.d i (i - 1)).hom (e i u) = e (i - 1) ((C₁.d i (i - 1)).hom u))
    (hinner : ∀ (i : ℤ) (u v : C₁.X i), (ι₂ i).inner (e i u) (e i v) = (ι₁ i).inner u v) :
    analyticTorsion C₁ ι₁ = analyticTorsion C₂ ι₂ := by
  rw [analyticTorsion_def, analyticTorsion_def,
    logAnalyticTorsion_eq_of_isometricEquiv e hd hinner]

/-- Metric Reidemeister torsion invariance under cross-universe isometric chain equivalences. -/
theorem metricReidemeisterTorsion_eq_of_isometricEquiv {C₁ : ChainComplex (ModuleCat.{u} ℝ) ℤ}
    [∀ i : ℤ, FiniteDimensional ℝ (C₁.X i)] {ι₁ : InnerStructure C₁}
    {C₂ : ChainComplex (ModuleCat.{v} ℝ) ℤ} [∀ i : ℤ, FiniteDimensional ℝ (C₂.X i)]
    {ι₂ : InnerStructure C₂} (e : ∀ i : ℤ, C₁.X i ≃ₗ[ℝ] C₂.X i)
    (hd : ∀ (i : ℤ) (u : C₁.X i), (C₂.d i (i - 1)).hom (e i u) = e (i - 1) ((C₁.d i (i - 1)).hom u))
    (hinner : ∀ (i : ℤ) (u v : C₁.X i), (ι₂ i).inner (e i u) (e i v) = (ι₁ i).inner u v) :
    metricReidemeisterTorsion C₁ ι₁ = metricReidemeisterTorsion C₂ ι₂ := by
  have hfin : ∀ i : ℤ, Module.finrank ℝ (C₁.X i) = Module.finrank ℝ (C₂.X i) :=
    fun i ↦ (e i).finrank_eq
  have hbdd : HasBoundedSupport C₁ ↔ HasBoundedSupport C₂ := by
    simp only [hasBoundedSupport_iff, hfin]
  by_cases hC₁ : HasBoundedSupport C₁
  · have hC₂ : HasBoundedSupport C₂ := hbdd.mp hC₁
    rw [metricReidemeisterTorsion_eq_analyticTorsion C₁ hC₁ ι₁,
      metricReidemeisterTorsion_eq_analyticTorsion C₂ hC₂ ι₂]
    exact analyticTorsion_eq_of_isometricEquiv e hd hinner
  · have hC₂ : ¬ HasBoundedSupport C₂ := mt hbdd.mpr hC₁
    rw [hasBoundedSupport_iff] at hC₁ hC₂
    rw [metricReidemeisterTorsion_def, metricReidemeisterTorsion_def,
      reidemeisterTorsion_def, reidemeisterTorsion_def]
    have h1 : ¬ {i : ℤ | Module.finrank ℝ (C₁.X i) ≠ 0}.Finite := by simpa using hC₁
    have h2 : ¬ {i : ℤ | Module.finrank ℝ (C₂.X i) ≠ 0}.Finite := by simpa using hC₂
    rw [C₁.reidemeisterTorsionWithHomology_of_not_finite _ _ h1,
      C₂.reidemeisterTorsionWithHomology_of_not_finite _ _ h2]

/-- Euler characteristic invariance under cross-universe degreewise linear equivalences. -/
theorem eulerChar_eq_of_chainEquiv {C₁ : ChainComplex (ModuleCat.{u} ℝ) ℤ}
    {C₂ : ChainComplex (ModuleCat.{v} ℝ) ℤ} (e : ∀ i : ℤ, C₁.X i ≃ₗ[ℝ] C₂.X i) :
    C₁.eulerChar = C₂.eulerChar := by
  change (∑ᶠ i : ℤ, ((ComplexShape.down ℤ).χ i : ℤ) * Module.finrank ℝ (C₁.X i)) =
    ∑ᶠ i : ℤ, ((ComplexShape.down ℤ).χ i : ℤ) * Module.finrank ℝ (C₂.X i)
  refine finsum_congr fun i ↦ ?_
  rw [(e i).finrank_eq]

private def linearEquivOfChainIso {C₁ C₂ : ChainComplex (ModuleCat.{u} ℝ) ℤ} (e : C₁ ≅ C₂)
    (i : ℤ) : C₁.X i ≃ₗ[ℝ] C₂.X i :=
  (HomologicalComplex.Hom.isoApp e i).toLinearEquiv

private theorem d_eq_of_chainIso {C₁ C₂ : ChainComplex (ModuleCat.{u} ℝ) ℤ} (e : C₁ ≅ C₂)
    (i : ℤ) (u : C₁.X i) :
    (C₂.d i (i - 1)).hom (linearEquivOfChainIso e i u) =
      linearEquivOfChainIso e (i - 1) ((C₁.d i (i - 1)).hom u) := by
  simp only [linearEquivOfChainIso, Iso.toLinearEquiv_apply]
  exact ConcreteCategory.congr_hom (e.hom.comm i (i - 1)) u

/-- Spectral zeta invariance under an isometric chain complex isomorphism `e : C₁ ≅ C₂`. -/
theorem spectralZeta_eq_of_isometricIso {C₁ C₂ : ChainComplex (ModuleCat.{u} ℝ) ℤ}
    [∀ i : ℤ, FiniteDimensional ℝ (C₁.X i)] [∀ i : ℤ, FiniteDimensional ℝ (C₂.X i)]
    {ι₁ : InnerStructure C₁} {ι₂ : InnerStructure C₂} (e : C₁ ≅ C₂)
    (he : ∀ (i : ℤ) (u v : C₁.X i),
      (ι₂ i).inner ((e.hom.f i).hom u) ((e.hom.f i).hom v) = (ι₁ i).inner u v)
    (i : ℤ) (s : ℝ) :
    spectralZeta C₁ ι₁ i s = spectralZeta C₂ ι₂ i s :=
  spectralZeta_eq_of_isometricEquiv (linearEquivOfChainIso e) (d_eq_of_chainIso e) he i s

/-- Logarithmic analytic torsion invariance under an isometric chain complex isomorphism
`e : C₁ ≅ C₂`. -/
theorem logAnalyticTorsion_eq_of_isometricIso {C₁ C₂ : ChainComplex (ModuleCat.{u} ℝ) ℤ}
    [∀ i : ℤ, FiniteDimensional ℝ (C₁.X i)] [∀ i : ℤ, FiniteDimensional ℝ (C₂.X i)]
    {ι₁ : InnerStructure C₁} {ι₂ : InnerStructure C₂} (e : C₁ ≅ C₂)
    (he : ∀ (i : ℤ) (u v : C₁.X i),
      (ι₂ i).inner ((e.hom.f i).hom u) ((e.hom.f i).hom v) = (ι₁ i).inner u v) :
    logAnalyticTorsion C₁ ι₁ = logAnalyticTorsion C₂ ι₂ :=
  logAnalyticTorsion_eq_of_isometricEquiv (linearEquivOfChainIso e) (d_eq_of_chainIso e) he

/-- Analytic torsion invariance under an isometric chain complex isomorphism `e : C₁ ≅ C₂`. -/
theorem analyticTorsion_eq_of_isometricIso {C₁ C₂ : ChainComplex (ModuleCat.{u} ℝ) ℤ}
    [∀ i : ℤ, FiniteDimensional ℝ (C₁.X i)] [∀ i : ℤ, FiniteDimensional ℝ (C₂.X i)]
    {ι₁ : InnerStructure C₁} {ι₂ : InnerStructure C₂} (e : C₁ ≅ C₂)
    (he : ∀ (i : ℤ) (u v : C₁.X i),
      (ι₂ i).inner ((e.hom.f i).hom u) ((e.hom.f i).hom v) = (ι₁ i).inner u v) :
    analyticTorsion C₁ ι₁ = analyticTorsion C₂ ι₂ :=
  analyticTorsion_eq_of_isometricEquiv (linearEquivOfChainIso e) (d_eq_of_chainIso e) he

/-- Metric Reidemeister torsion invariance under an isometric chain complex isomorphism
`e : C₁ ≅ C₂`. -/
theorem metricReidemeisterTorsion_eq_of_isometricIso {C₁ C₂ : ChainComplex (ModuleCat.{u} ℝ) ℤ}
    [∀ i : ℤ, FiniteDimensional ℝ (C₁.X i)] [∀ i : ℤ, FiniteDimensional ℝ (C₂.X i)]
    {ι₁ : InnerStructure C₁} {ι₂ : InnerStructure C₂} (e : C₁ ≅ C₂)
    (he : ∀ (i : ℤ) (u v : C₁.X i),
      (ι₂ i).inner ((e.hom.f i).hom u) ((e.hom.f i).hom v) = (ι₁ i).inner u v) :
    metricReidemeisterTorsion C₁ ι₁ = metricReidemeisterTorsion C₂ ι₂ :=
  metricReidemeisterTorsion_eq_of_isometricEquiv (linearEquivOfChainIso e) (d_eq_of_chainIso e) he

/-- Euler characteristic invariance under a chain complex isomorphism `e : C₁ ≅ C₂`. -/
theorem eulerChar_eq_of_chainIso {C₁ C₂ : ChainComplex (ModuleCat.{u} ℝ) ℤ} (e : C₁ ≅ C₂) :
    C₁.eulerChar = C₂.eulerChar :=
  eulerChar_eq_of_chainEquiv (linearEquivOfChainIso e)

private theorem regStdPairing_mapEquiv {V : Type u} {W : Type v} (e : V ≃ W) (p : ℕ)
    (u₁ u₂ : RegularPathSpace ℝ V p) :
    regStdPairing ℝ W p (RegularPathSpace.mapEquiv ℝ e p u₁)
      (RegularPathSpace.mapEquiv ℝ e p u₂) = regStdPairing ℝ V p u₁ u₂ := by
  classical
  induction u₁ using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | single γ c =>
    induction u₂ using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single δ d =>
      have hs1 : Finsupp.single γ c = c • regBasisElem ℝ γ := by ext; simp [regBasisElem_def]
      have hs2 : Finsupp.single δ d = d • regBasisElem ℝ δ := by ext; simp [regBasisElem_def]
      rw [hs1, hs2]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul,
        RegularPathSpace.mapEquiv_regBasisElem]
      by_cases h : γ = δ
      · subst h; simp
      · have he : RegularPath.mapEquiv e γ ≠ RegularPath.mapEquiv e δ := fun heq ↦
          h ((RegularPath.mapEquiv e).injective heq)
        simp [regStdPairing_regBasisElem_of_ne h, regStdPairing_regBasisElem_of_ne he]

private noncomputable def chainComplexMapEquiv {V : Type u} {W : Type v} (P : PathComplex V)
    (e : V ≃ W) (i : ℤ) :
    ((P.chainComplex ℝ).X i) ≃ₗ[ℝ] (((P.mapEquiv e).chainComplex ℝ).X i) :=
  match i with
  | Int.ofNat p => P.invariantSubmoduleMapEquiv ℝ e p
  | Int.negSucc _ =>
    ((RegularPathSpace.mapEquiv ℝ e 0).submoduleMap ⊥).trans
      (LinearEquiv.ofEq _ _ (Submodule.map_bot _))

private theorem chainComplexMapEquiv_d {V : Type u} {W : Type v} (P : PathComplex V) (e : V ≃ W)
    (i : ℤ) (u : (P.chainComplex ℝ).X i) :
    (((P.mapEquiv e).chainComplex ℝ).d i (i - 1)).hom (chainComplexMapEquiv P e i u) =
      chainComplexMapEquiv P e (i - 1) (((P.chainComplex ℝ).d i (i - 1)).hom u) := by
  cases i with
  | negSucc k =>
    have := (P.mapEquiv e).subsingleton_chainComplex_X_of_lt_zero ℝ
      (by omega : Int.negSucc k - 1 < 0)
    exact Subsingleton.elim _ _
  | ofNat p =>
    cases p with
    | zero =>
      have := (P.mapEquiv e).subsingleton_chainComplex_X_of_lt_zero ℝ
        (by decide : (Int.ofNat 0 - 1 : ℤ) < 0)
      exact Subsingleton.elim _ _
    | succ m =>
      have hsucc : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
      change (((P.mapEquiv e).chainComplex ℝ).d ((m : ℤ) + 1) (((m + 1 : ℕ) : ℤ) - 1)).hom _ =
        chainComplexMapEquiv P e (((m + 1 : ℕ) : ℤ) - 1)
          (((P.chainComplex ℝ).d ((m : ℤ) + 1) (((m + 1 : ℕ) : ℤ) - 1)).hom u)
      rw [hsucc, P.chainComplex_d_succ ℝ m, (P.mapEquiv e).chainComplex_d_succ ℝ m]
      exact P.invariantBoundary_invariantSubmoduleMapEquiv ℝ e m u

private theorem chainComplexMapEquiv_stdInner {V : Type u} {W : Type v} (P : PathComplex V)
    (e : V ≃ W) (i : ℤ) (u₁ u₂ : (P.chainComplex ℝ).X i) :
    ((P.mapEquiv e).stdInnerStructure i).inner (chainComplexMapEquiv P e i u₁)
        (chainComplexMapEquiv P e i u₂) =
      (P.stdInnerStructure i).inner u₁ u₂ := by
  cases i with
  | negSucc k =>
    simp [PathComplex.stdInnerStructure_neg_inner _ (Int.negSucc_lt_zero k)]
  | ofNat p =>
    let u₁' : P.invariantSubmodule ℝ p := u₁
    let u₂' : P.invariantSubmodule ℝ p := u₂
    have h1 : (P.stdInnerStructure (Int.ofNat p)).inner u₁ u₂ =
        regStdPairing ℝ V p u₁'.1 u₂'.1 :=
      P.stdInnerStructure_ofNat_inner p u₁' u₂'
    have h2 : ((P.mapEquiv e).stdInnerStructure (Int.ofNat p)).inner
          (chainComplexMapEquiv P e (Int.ofNat p) u₁)
          (chainComplexMapEquiv P e (Int.ofNat p) u₂) =
        regStdPairing ℝ W p (P.invariantSubmoduleMapEquiv ℝ e p u₁').1
          (P.invariantSubmoduleMapEquiv ℝ e p u₂').1 :=
      (P.mapEquiv e).stdInnerStructure_ofNat_inner p _ _
    rw [h1, h2, P.invariantSubmoduleMapEquiv_coe, P.invariantSubmoduleMapEquiv_coe,
      regStdPairing_mapEquiv]

private theorem chainComplexMapEquiv_normInner {V : Type u} {W : Type v} (P : PathComplex V)
    (e : V ≃ W) (i : ℤ) (u₁ u₂ : (P.chainComplex ℝ).X i) :
    ((P.mapEquiv e).normInnerStructure i).inner (chainComplexMapEquiv P e i u₁)
        (chainComplexMapEquiv P e i u₂) =
      (P.normInnerStructure i).inner u₁ u₂ := by
  cases i with
  | negSucc k =>
    simp [PathComplex.normInnerStructure_neg_inner _ (Int.negSucc_lt_zero k)]
  | ofNat p =>
    have h1 := P.normInnerStructure_inner_eq_std p u₁ u₂
    have h2 := (P.mapEquiv e).normInnerStructure_inner_eq_std p
      (chainComplexMapEquiv P e (Int.ofNat p) u₁)
      (chainComplexMapEquiv P e (Int.ofNat p) u₂)
    have h3 := chainComplexMapEquiv_stdInner P e (Int.ofNat p) u₁ u₂
    change ((P.mapEquiv e).normInnerStructure (p : ℤ)).inner
        (chainComplexMapEquiv P e (Int.ofNat p) u₁)
        (chainComplexMapEquiv P e (Int.ofNat p) u₂) =
      (P.normInnerStructure (p : ℤ)).inner u₁ u₂
    rw [h2, h1, h3]

private def augPathMapEquiv {V : Type u} {W : Type v} (e : V ≃ W) :
    (i : ℤ) → AugPath V i ≃ AugPath W i
  | Int.ofNat _ => RegularPath.mapEquiv e
  | Int.negSucc 0 => ⟨fun _ ↦ PUnit.unit, fun _ ↦ PUnit.unit, fun _ ↦ rfl, fun _ ↦ rfl⟩
  | Int.negSucc (_ + 1) => ⟨PEmpty.elim, PEmpty.elim, fun x ↦ PEmpty.elim x, fun x ↦ PEmpty.elim x⟩

private noncomputable def augSpaceMapEquiv {V : Type u} {W : Type v} (e : V ≃ W) :
    (i : ℤ) → AugmentedRegularSpace ℝ V i ≃ₗ[ℝ] AugmentedRegularSpace ℝ W i
  | Int.ofNat p => RegularPathSpace.mapEquiv ℝ e p
  | Int.negSucc 0 => Finsupp.domLCongr (augPathMapEquiv e (Int.negSucc 0))
  | Int.negSucc (k + 1) => Finsupp.domLCongr (augPathMapEquiv e (Int.negSucc (k + 1)))

private theorem augSpaceMapEquiv_augBasisElem {V : Type u} {W : Type v} (e : V ≃ W)
    (i : ℤ) (γ : AugPath V i) :
    augSpaceMapEquiv e i (augBasisElem ℝ γ) = augBasisElem ℝ (augPathMapEquiv e i γ) := by
  cases i with
  | ofNat p =>
    let γ' : RegularPath V p := γ
    have hL : augBasisElem ℝ (i := Int.ofNat p) γ = regBasisElem ℝ γ' := augBasisElem_ofNat γ'
    have hR : augBasisElem ℝ (i := Int.ofNat p) (augPathMapEquiv e (Int.ofNat p) γ) =
        regBasisElem ℝ (RegularPath.mapEquiv e γ') :=
      augBasisElem_ofNat (RegularPath.mapEquiv e γ')
    change RegularPathSpace.mapEquiv ℝ e p (augBasisElem ℝ (i := Int.ofNat p) γ) =
      augBasisElem ℝ (i := Int.ofNat p) (augPathMapEquiv e (Int.ofNat p) γ)
    rw [hL, hR, RegularPathSpace.mapEquiv_regBasisElem]
  | negSucc k =>
    cases k with
    | zero => exact Finsupp.domLCongr_single (augPathMapEquiv e (Int.negSucc 0)) γ 1
    | succ _ => exact PEmpty.elim γ

private theorem augStdPairing_mapEquiv {V : Type u} {W : Type v} (e : V ≃ W) (i : ℤ)
    (u₁ u₂ : AugmentedRegularSpace ℝ V i) :
    augStdPairing ℝ W i (augSpaceMapEquiv e i u₁) (augSpaceMapEquiv e i u₂) =
      augStdPairing ℝ V i u₁ u₂ := by
  classical
  induction u₁ using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | single γ c =>
    induction u₂ using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single δ d =>
      have hs1 : Finsupp.single γ c = c • augBasisElem ℝ γ := by ext; simp [augBasisElem_def]
      have hs2 : Finsupp.single δ d = d • augBasisElem ℝ δ := by ext; simp [augBasisElem_def]
      rw [hs1, hs2]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, augSpaceMapEquiv_augBasisElem]
      by_cases h : γ = δ
      · subst h; simp
      · have he : augPathMapEquiv e i γ ≠ augPathMapEquiv e i δ := fun heq ↦
          h ((augPathMapEquiv e i).injective heq)
        simp [augStdPairing_augBasisElem_of_ne h, augStdPairing_augBasisElem_of_ne he]

private noncomputable def augInvariantMapEquiv {V : Type u} {W : Type v} (P : PathComplex V)
    (e : V ≃ W) (i : ℤ) :
    P.augInvariantSubmodule ℝ i ≃ₗ[ℝ] (P.mapEquiv e).augInvariantSubmodule ℝ i :=
  match i with
  | Int.ofNat p => P.invariantSubmoduleMapEquiv ℝ e p
  | Int.negSucc 0 =>
    ((augSpaceMapEquiv e (Int.negSucc 0)).submoduleMap ⊤).trans
      (LinearEquiv.ofEq _ _ (by
        rw [Submodule.map_top]
        exact LinearMap.range_eq_top.mpr (augSpaceMapEquiv e (Int.negSucc 0)).surjective))
  | Int.negSucc (k + 1) =>
    ((augSpaceMapEquiv e (Int.negSucc (k + 1))).submoduleMap ⊥).trans
      (LinearEquiv.ofEq _ _ (Submodule.map_bot _))

private noncomputable def augChainComplexMapEquiv {V : Type u} {W : Type v} (P : PathComplex V)
    (e : V ≃ W) (i : ℤ) :
    ((P.augmentedChainComplex ℝ).X i) ≃ₗ[ℝ] (((P.mapEquiv e).augmentedChainComplex ℝ).X i) :=
  (P.augChainComplexXEquiv ℝ i).trans
    ((augInvariantMapEquiv P e i).trans ((P.mapEquiv e).augChainComplexXEquiv ℝ i).symm)

private theorem augChainComplexMapEquiv_coe {V : Type u} {W : Type v} (P : PathComplex V)
    (e : V ≃ W) (i : ℤ) (u : (P.augmentedChainComplex ℝ).X i) :
    ((P.mapEquiv e).augChainComplexXEquiv ℝ i (augChainComplexMapEquiv P e i u)).1 =
      augSpaceMapEquiv e i (P.augChainComplexXEquiv ℝ i u).1 := by
  cases i with
  | ofNat p =>
    exact P.invariantSubmoduleMapEquiv_coe ℝ e (P.augChainComplexXEquiv ℝ (Int.ofNat p) u)
  | negSucc k =>
    cases k with
    | zero => rfl
    | succ _ => rfl

private theorem augBoundary_mapEquiv_zero {V : Type u} {W : Type v} (e : V ≃ W)
    (u : RegularPathSpace ℝ V 0) :
    augmentation ℝ W (RegularPathSpace.mapEquiv ℝ e 0 u) =
      augSpaceMapEquiv e (-1) (augmentation ℝ V u) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single γ c =>
    have hs : Finsupp.single γ c = c • regBasisElem ℝ γ := by ext; simp [regBasisElem_def]
    rw [hs, map_smul, map_smul, map_smul, map_smul]
    congr 1
    rw [RegularPathSpace.mapEquiv_regBasisElem, augmentation_regBasisElem,
      augmentation_regBasisElem, augEmptyElem_def, augEmptyElem_def,
      augSpaceMapEquiv_augBasisElem, eq_augEmpty (augPathMapEquiv e (-1) (augEmpty V))]

private theorem augBoundary_augSpaceMapEquiv {V : Type u} {W : Type v} (e : V ≃ W)
    (i : ℤ) (v : AugmentedRegularSpace ℝ V i) :
    augBoundary ℝ W i (augSpaceMapEquiv e i v) =
      augSpaceMapEquiv e (i - 1) (augBoundary ℝ V i v) := by
  cases i with
  | negSucc _ => simp
  | ofNat p =>
    cases p with
    | zero =>
      let v' : RegularPathSpace ℝ V 0 := v
      have h1 : augBoundary ℝ V (Int.ofNat 0) v = augmentation ℝ V v' :=
        augBoundary_zero_apply v'
      have h2 : augBoundary ℝ W (Int.ofNat 0) (augSpaceMapEquiv e (Int.ofNat 0) v) =
          augmentation ℝ W (RegularPathSpace.mapEquiv ℝ e 0 v') :=
        augBoundary_zero_apply (RegularPathSpace.mapEquiv ℝ e 0 v')
      change augBoundary ℝ W (Int.ofNat 0) (augSpaceMapEquiv e (Int.ofNat 0) v) =
        augSpaceMapEquiv e (-1) (augBoundary ℝ V (Int.ofNat 0) v)
      rw [h1, h2, augBoundary_mapEquiv_zero]
    | succ m =>
      let v' : RegularPathSpace ℝ V (m + 1) := v
      have h1 : augBoundary ℝ V (Int.ofNat (m + 1)) v =
          augCast ℝ V (by simp [Int.ofNat_eq_natCast] :
            Int.ofNat m = Int.ofNat (m + 1) - 1) (regularBoundary ℝ V m v') :=
        augBoundary_succ_apply m v'
      have h2 : augBoundary ℝ W (Int.ofNat (m + 1))
            (augSpaceMapEquiv e (Int.ofNat (m + 1)) v) =
          augCast ℝ W (by simp [Int.ofNat_eq_natCast] :
            Int.ofNat m = Int.ofNat (m + 1) - 1)
            (regularBoundary ℝ W m (RegularPathSpace.mapEquiv ℝ e (m + 1) v')) :=
        augBoundary_succ_apply m (RegularPathSpace.mapEquiv ℝ e (m + 1) v')
      have hcast : ∀ (j : ℤ) (hj : Int.ofNat m = j) (w : RegularPathSpace ℝ V m),
          augSpaceMapEquiv e j (augCast ℝ V hj w) =
            augCast ℝ W hj (RegularPathSpace.mapEquiv ℝ e m w) := by
        rintro _ rfl w; rfl
      rw [h1, h2, hcast, regularBoundary_mapEquiv]

private theorem augChainComplexMapEquiv_d {V : Type u} {W : Type v} (P : PathComplex V)
    (e : V ≃ W) (i : ℤ) (u : (P.augmentedChainComplex ℝ).X i) :
    (((P.mapEquiv e).augmentedChainComplex ℝ).d i (i - 1)).hom
        (augChainComplexMapEquiv P e i u) =
      augChainComplexMapEquiv P e (i - 1) (((P.augmentedChainComplex ℝ).d i (i - 1)).hom u) := by
  rw [P.augmentedChainComplex_d ℝ i, (P.mapEquiv e).augmentedChainComplex_d ℝ i]
  apply ((P.mapEquiv e).augChainComplexXEquiv ℝ (i - 1)).injective
  apply Subtype.ext
  let u' : (P.mapEquiv e).augInvariantSubmodule ℝ i :=
    (P.mapEquiv e).augChainComplexXEquiv ℝ i (augChainComplexMapEquiv P e i u)
  let v' : P.augInvariantSubmodule ℝ i := P.augChainComplexXEquiv ℝ i u
  let w : (P.augmentedChainComplex ℝ).X (i - 1) :=
    (P.augChainComplexXEquiv ℝ (i - 1)).symm (P.augInvariantBoundary ℝ i v')
  have hL : (((P.mapEquiv e).augInvariantBoundary ℝ i) u').1 = augBoundary ℝ W i u'.1 :=
    PathComplex.augInvariantBoundary_coe (P.mapEquiv e) ℝ u'
  have hR : (P.augChainComplexXEquiv ℝ (i - 1) w).1 = augBoundary ℝ V i v'.1 := by
    have hR' : P.augChainComplexXEquiv ℝ (i - 1) w = P.augInvariantBoundary ℝ i v' := rfl
    rw [hR', PathComplex.augInvariantBoundary_coe]
  change (((P.mapEquiv e).augInvariantBoundary ℝ i) u').1 =
    ((P.mapEquiv e).augChainComplexXEquiv ℝ (i - 1) (augChainComplexMapEquiv P e (i - 1) w)).1
  rw [hL, augChainComplexMapEquiv_coe P e i u, augChainComplexMapEquiv_coe P e (i - 1) w,
    hR, augBoundary_augSpaceMapEquiv]

private theorem augChainComplexMapEquiv_inner {V : Type u} {W : Type v} (P : PathComplex V)
    (e : V ≃ W) (i : ℤ) (u₁ u₂ : (P.augmentedChainComplex ℝ).X i) :
    ((P.mapEquiv e).augStdInnerStructure i).inner (augChainComplexMapEquiv P e i u₁)
        (augChainComplexMapEquiv P e i u₂) =
      (P.augStdInnerStructure i).inner u₁ u₂ := by
  simp only [PathComplex.augStdInnerStructure_inner]
  rw [augChainComplexMapEquiv_coe, augChainComplexMapEquiv_coe, augStdPairing_mapEquiv]

/-- Equivalence-invariance of bounded `∂`-invariant chains under `P.mapEquiv e`. -/
theorem hasBoundedInvariant_mapEquiv_iff {V : Type u} {W : Type v} (P : PathComplex V)
    (e : V ≃ W) :
    (P.mapEquiv e).HasBoundedInvariant ℝ ↔ P.HasBoundedInvariant ℝ := by
  rw [PathComplex.hasBoundedInvariant_iff, PathComplex.hasBoundedInvariant_iff]
  refine exists_congr fun N ↦ forall₂_congr fun p _ ↦ ?_
  exact (P.invariantSubmoduleMapEquiv ℝ e p).toEquiv.subsingleton_congr.symm

/-- Standard logarithmic analytic torsion invariance under vertex bijection `e : V ≃ W`. -/
theorem logPathStdAnalyticTorsion_mapEquiv {V : Type u} {W : Type v} [Finite V] [Finite W]
    (P : PathComplex V) (e : V ≃ W) :
    logPathStdAnalyticTorsion (P.mapEquiv e) = logPathStdAnalyticTorsion P := by
  rw [logPathStdAnalyticTorsion_def, logPathStdAnalyticTorsion_def]
  exact (logAnalyticTorsion_eq_of_isometricEquiv (chainComplexMapEquiv P e)
    (chainComplexMapEquiv_d P e) (chainComplexMapEquiv_stdInner P e)).symm

/-- Standard analytic torsion invariance under vertex bijection `e : V ≃ W`. -/
theorem pathStdAnalyticTorsion_mapEquiv {V : Type u} {W : Type v} [Finite V] [Finite W]
    (P : PathComplex V) (e : V ≃ W) :
    pathStdAnalyticTorsion (P.mapEquiv e) = pathStdAnalyticTorsion P := by
  rw [pathStdAnalyticTorsion_def, pathStdAnalyticTorsion_def, analyticTorsion_def,
    analyticTorsion_def, ← logPathStdAnalyticTorsion_def, ← logPathStdAnalyticTorsion_def,
    logPathStdAnalyticTorsion_mapEquiv]

/-- Normalized logarithmic analytic torsion invariance under vertex bijection `e : V ≃ W`. -/
theorem logPathNormAnalyticTorsion_mapEquiv {V : Type u} {W : Type v} [Finite V] [Finite W]
    (P : PathComplex V) (e : V ≃ W) :
    logPathNormAnalyticTorsion (P.mapEquiv e) = logPathNormAnalyticTorsion P := by
  rw [logPathNormAnalyticTorsion_def, logPathNormAnalyticTorsion_def]
  exact (logAnalyticTorsion_eq_of_isometricEquiv (chainComplexMapEquiv P e)
    (chainComplexMapEquiv_d P e) (chainComplexMapEquiv_normInner P e)).symm

/-- Normalized analytic torsion invariance under vertex bijection `e : V ≃ W`. -/
theorem pathNormAnalyticTorsion_mapEquiv {V : Type u} {W : Type v} [Finite V] [Finite W]
    (P : PathComplex V) (e : V ≃ W) :
    pathNormAnalyticTorsion (P.mapEquiv e) = pathNormAnalyticTorsion P := by
  rw [pathNormAnalyticTorsion_def, pathNormAnalyticTorsion_def, analyticTorsion_def,
    analyticTorsion_def, ← logPathNormAnalyticTorsion_def, ← logPathNormAnalyticTorsion_def,
    logPathNormAnalyticTorsion_mapEquiv]

/-- Reduced logarithmic analytic torsion invariance under vertex bijection `e : V ≃ W`. -/
theorem logPathReducedAnalyticTorsion_mapEquiv {V : Type u} {W : Type v} [Finite V] [Finite W]
    (P : PathComplex V) (e : V ≃ W) :
    logPathReducedAnalyticTorsion (P.mapEquiv e) = logPathReducedAnalyticTorsion P := by
  rw [logPathReducedAnalyticTorsion_def, logPathReducedAnalyticTorsion_def]
  exact (logAnalyticTorsion_eq_of_isometricEquiv (augChainComplexMapEquiv P e)
    (augChainComplexMapEquiv_d P e) (augChainComplexMapEquiv_inner P e)).symm

/-- Reduced analytic torsion invariance under vertex bijection `e : V ≃ W`. -/
theorem pathReducedAnalyticTorsion_mapEquiv {V : Type u} {W : Type v} [Finite V] [Finite W]
    (P : PathComplex V) (e : V ≃ W) :
    pathReducedAnalyticTorsion (P.mapEquiv e) = pathReducedAnalyticTorsion P := by
  rw [pathReducedAnalyticTorsion_def, pathReducedAnalyticTorsion_def, analyticTorsion_def,
    analyticTorsion_def, ← logPathReducedAnalyticTorsion_def,
    ← logPathReducedAnalyticTorsion_def, logPathReducedAnalyticTorsion_mapEquiv]

/-- Standard Reidemeister torsion invariance under vertex bijection `e : V ≃ W`. -/
theorem pathStdReidemeisterTorsion_mapEquiv {V : Type u} {W : Type v} [Finite V] [Finite W]
    (P : PathComplex V) (e : V ≃ W) :
    pathStdReidemeisterTorsion (P.mapEquiv e) = pathStdReidemeisterTorsion P := by
  rw [pathStdReidemeisterTorsion_def, pathStdReidemeisterTorsion_def]
  exact (metricReidemeisterTorsion_eq_of_isometricEquiv (chainComplexMapEquiv P e)
    (chainComplexMapEquiv_d P e) (chainComplexMapEquiv_stdInner P e)).symm

/-- Normalized Reidemeister torsion invariance under vertex bijection `e : V ≃ W`. -/
theorem pathNormReidemeisterTorsion_mapEquiv {V : Type u} {W : Type v} [Finite V] [Finite W]
    (P : PathComplex V) (e : V ≃ W) :
    pathNormReidemeisterTorsion (P.mapEquiv e) = pathNormReidemeisterTorsion P := by
  rw [pathNormReidemeisterTorsion_def, pathNormReidemeisterTorsion_def]
  exact (metricReidemeisterTorsion_eq_of_isometricEquiv (chainComplexMapEquiv P e)
    (chainComplexMapEquiv_d P e) (chainComplexMapEquiv_normInner P e)).symm

/-- Euler characteristic invariance under vertex bijection `e : V ≃ W`. -/
theorem eulerChar_chainComplex_mapEquiv {V : Type u} {W : Type v} (P : PathComplex V) (e : V ≃ W) :
    ((P.mapEquiv e).chainComplex ℝ).eulerChar = (P.chainComplex ℝ).eulerChar :=
  (eulerChar_eq_of_chainEquiv (chainComplexMapEquiv P e)).symm

/-- Reduced Euler characteristic invariance under vertex bijection `e : V ≃ W`. -/
theorem reducedEulerChar_mapEquiv {V : Type u} {W : Type v} (P : PathComplex V) (e : V ≃ W) :
    (P.mapEquiv e).reducedEulerChar ℝ = P.reducedEulerChar ℝ := by
  rw [PathComplex.reducedEulerChar_def, PathComplex.reducedEulerChar_def]
  exact (eulerChar_eq_of_chainEquiv (augChainComplexMapEquiv P e)).symm

/-- Standard analytic torsion invariance under digraph isomorphism `φ : G₁.Iso G₂`. -/
theorem pathStdAnalyticTorsion_digraphIso {V : Type u} {W : Type v} [Finite V] [Finite W]
    [Nonempty V] [Nonempty W] {G₁ : Digraph V} {G₂ : Digraph W} (φ : G₁.Iso G₂)
    (hG₁ : G₁.IsLoopless) (hG₂ : G₂.IsLoopless) :
    pathStdAnalyticTorsion (G₁.pathComplex hG₁) = pathStdAnalyticTorsion (G₂.pathComplex hG₂) := by
  rw [← pathStdAnalyticTorsion_mapEquiv (G₁.pathComplex hG₁) φ.toEquiv,
    φ.mapEquiv_pathComplex hG₁]

/-- Normalized analytic torsion invariance under digraph isomorphism `φ : G₁.Iso G₂`. -/
theorem pathNormAnalyticTorsion_digraphIso {V : Type u} {W : Type v} [Finite V] [Finite W]
    [Nonempty V] [Nonempty W] {G₁ : Digraph V} {G₂ : Digraph W} (φ : G₁.Iso G₂)
    (hG₁ : G₁.IsLoopless) (hG₂ : G₂.IsLoopless) :
    pathNormAnalyticTorsion (G₁.pathComplex hG₁) =
      pathNormAnalyticTorsion (G₂.pathComplex hG₂) := by
  rw [← pathNormAnalyticTorsion_mapEquiv (G₁.pathComplex hG₁) φ.toEquiv,
    φ.mapEquiv_pathComplex hG₁]

/-- Reduced analytic torsion invariance under digraph isomorphism `φ : G₁.Iso G₂`. -/
theorem pathReducedAnalyticTorsion_digraphIso {V : Type u} {W : Type v} [Finite V] [Finite W]
    [Nonempty V] [Nonempty W] {G₁ : Digraph V} {G₂ : Digraph W} (φ : G₁.Iso G₂)
    (hG₁ : G₁.IsLoopless) (hG₂ : G₂.IsLoopless) :
    pathReducedAnalyticTorsion (G₁.pathComplex hG₁) =
      pathReducedAnalyticTorsion (G₂.pathComplex hG₂) := by
  rw [← pathReducedAnalyticTorsion_mapEquiv (G₁.pathComplex hG₁) φ.toEquiv,
    φ.mapEquiv_pathComplex hG₁]

/-- Standard Reidemeister torsion invariance under digraph isomorphism `φ : G₁.Iso G₂`. -/
theorem pathStdReidemeisterTorsion_digraphIso {V : Type u} {W : Type v} [Finite V] [Finite W]
    [Nonempty V] [Nonempty W] {G₁ : Digraph V} {G₂ : Digraph W} (φ : G₁.Iso G₂)
    (hG₁ : G₁.IsLoopless) (hG₂ : G₂.IsLoopless) :
    pathStdReidemeisterTorsion (G₁.pathComplex hG₁) =
      pathStdReidemeisterTorsion (G₂.pathComplex hG₂) := by
  rw [← pathStdReidemeisterTorsion_mapEquiv (G₁.pathComplex hG₁) φ.toEquiv,
    φ.mapEquiv_pathComplex hG₁]

/-- Normalized Reidemeister torsion invariance under digraph isomorphism `φ : G₁.Iso G₂`. -/
theorem pathNormReidemeisterTorsion_digraphIso {V : Type u} {W : Type v} [Finite V] [Finite W]
    [Nonempty V] [Nonempty W] {G₁ : Digraph V} {G₂ : Digraph W} (φ : G₁.Iso G₂)
    (hG₁ : G₁.IsLoopless) (hG₂ : G₂.IsLoopless) :
    pathNormReidemeisterTorsion (G₁.pathComplex hG₁) =
      pathNormReidemeisterTorsion (G₂.pathComplex hG₂) := by
  rw [← pathNormReidemeisterTorsion_mapEquiv (G₁.pathComplex hG₁) φ.toEquiv,
    φ.mapEquiv_pathComplex hG₁]

/-- Euler characteristic invariance under digraph isomorphism `φ : G₁.Iso G₂`. -/
theorem eulerChar_digraphIso {V : Type u} {W : Type v} [Nonempty V] [Nonempty W]
    {G₁ : Digraph V} {G₂ : Digraph W} (φ : G₁.Iso G₂)
    (hG₁ : G₁.IsLoopless) (hG₂ : G₂.IsLoopless) :
    ((G₁.pathComplex hG₁).chainComplex ℝ).eulerChar =
      ((G₂.pathComplex hG₂).chainComplex ℝ).eulerChar := by
  rw [← eulerChar_chainComplex_mapEquiv (G₁.pathComplex hG₁) φ.toEquiv,
    φ.mapEquiv_pathComplex hG₁]

/-- Reduced Euler characteristic invariance under digraph isomorphism `φ : G₁.Iso G₂`. -/
theorem reducedEulerChar_digraphIso {V : Type u} {W : Type v} [Nonempty V] [Nonempty W]
    {G₁ : Digraph V} {G₂ : Digraph W} (φ : G₁.Iso G₂)
    (hG₁ : G₁.IsLoopless) (hG₂ : G₂.IsLoopless) :
    (G₁.pathComplex hG₁).reducedEulerChar ℝ = (G₂.pathComplex hG₂).reducedEulerChar ℝ := by
  rw [← reducedEulerChar_mapEquiv (G₁.pathComplex hG₁) φ.toEquiv, φ.mapEquiv_pathComplex hG₁]

end IsometricInvariance

end -- end noncomputable section

section IteratedPowers

/-- The unique path complex on the singleton vertex type `PUnit.{u + 1}`, with
`allowed 0 = Set.univ` and `allowed (p + 1) = ∅`. -/
def pointPathComplex : PathComplex PUnit.{u + 1} where
  allowed p := if p = 0 then Set.univ else ∅
  exists_nonempty := ⟨0, RegularPath.singleton PUnit.unit, by simp⟩
  dropLast_mem {p _} h := by simp at h
  dropFirst_mem {p _} h := by simp at h

@[simp]
theorem pointPathComplex_allowed_zero :
    (pointPathComplex.{u}).allowed 0 = Set.univ := by rfl

@[simp]
theorem pointPathComplex_allowed_succ (p : ℕ) :
    (pointPathComplex.{u}).allowed (p + 1) = ∅ := by rfl

/-- `pointPathComplex` has bounded `∂`-invariant chains over any commutative ring `R`. -/
theorem hasBoundedInvariant_pointPathComplex (R : Type*) [CommRing R] :
    (pointPathComplex.{u}).HasBoundedInvariant R :=
  PathComplex.hasBoundedInvariant_of_allowed_empty_above R 0 fun p hp ↦ by
    cases p with
    | zero => exact absurd hp (by decide)
    | succ k => exact pointPathComplex_allowed_succ k

/-- `pointPathComplex` coincides with `(⊥ : Digraph PUnit.{u + 1}).pathComplex`. -/
theorem pointPathComplex_eq_bot_pathComplex :
    pointPathComplex.{u} = (⊥ : Digraph PUnit.{u + 1}).pathComplex Digraph.isLoopless_bot := by
  ext p γ
  cases p with
  | zero => simp
  | succ k =>
    have hfalse : ¬ γ ∈ ((⊥ : Digraph PUnit.{u + 1}).pathComplex Digraph.isLoopless_bot).allowed
        (k + 1) := by
      rw [Digraph.mem_pathComplex_allowed_iff]
      intro h
      exact h 0
    simp [hfalse]

/-- Vertex type of the `n`-fold Cartesian box power of `X`: `PUnit` for `n = 0`, `X` for `n = 1`,
and `iterProdVertex X (n + 1) × X` for `n + 2`. -/
@[expose] def iterProdVertex (X : Type u) : ℕ → Type u
  | 0 => PUnit.{u + 1}
  | 1 => X
  | n + 2 => iterProdVertex X (n + 1) × X

instance instFiniteIterProdVertex {X : Type u} [Finite X] : ∀ n : ℕ, Finite (iterProdVertex X n)
  | 0 => inferInstanceAs (Finite PUnit.{u + 1})
  | 1 => ‹Finite X›
  | n + 2 =>
    have : Finite (iterProdVertex X (n + 1)) := instFiniteIterProdVertex (n + 1)
    inferInstanceAs (Finite (iterProdVertex X (n + 1) × X))

instance instFintypeIterProdVertex {X : Type u} [Fintype X] :
    ∀ n : ℕ, Fintype (iterProdVertex X n)
  | 0 => inferInstanceAs (Fintype PUnit.{u + 1})
  | 1 => ‹Fintype X›
  | n + 2 =>
    have : Fintype (iterProdVertex X (n + 1)) := instFintypeIterProdVertex (n + 1)
    inferInstanceAs (Fintype (iterProdVertex X (n + 1) × X))

instance instNonemptyIterProdVertex {X : Type u} [Nonempty X] :
    ∀ n : ℕ, Nonempty (iterProdVertex X n)
  | 0 => inferInstanceAs (Nonempty PUnit.{u + 1})
  | 1 => ‹Nonempty X›
  | n + 2 =>
    have : Nonempty (iterProdVertex X (n + 1)) := instNonemptyIterProdVertex (n + 1)
    inferInstanceAs (Nonempty (iterProdVertex X (n + 1) × X))

/-- Cardinality of `iterProdVertex X n` for any finite type `X`. -/
@[simp]
theorem card_iterProdVertex {X : Type u} [Fintype X] (n : ℕ) :
    Fintype.card (iterProdVertex X n) = Fintype.card X ^ n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    change Fintype.card PUnit.{u + 1} = 1
    exact Fintype.card_unique
  | one => simp [iterProdVertex]
  | more k _ ih =>
    change Fintype.card (iterProdVertex X (k + 1) × X) = Fintype.card X ^ (k + 2)
    rw [Fintype.card_prod, ih, ← pow_succ]

/-- Iterated Cartesian box power `P^{□ n}` of a path complex `P`. -/
def boxPow {X : Type u} (P : PathComplex X) : (n : ℕ) → PathComplex (iterProdVertex X n)
  | 0 => pointPathComplex.{u}
  | 1 => P
  | n + 2 => (boxPow P (n + 1)).boxProd P

@[simp] theorem boxPow_zero {X : Type u} (P : PathComplex X) :
    boxPow P 0 = pointPathComplex.{u} := by rfl

@[simp] theorem boxPow_one {X : Type u} (P : PathComplex X) : boxPow P 1 = P := by rfl

@[simp] theorem boxPow_succ_succ {X : Type u} (P : PathComplex X) (n : ℕ) :
    boxPow P (n + 2) = (boxPow P (n + 1)).boxProd P := by rfl

/-- Iterated Cartesian box power `G^{□ n}` of a digraph `G`. -/
def digraphBoxPow {X : Type u} (G : Digraph X) : (n : ℕ) → Digraph (iterProdVertex X n)
  | 0 => ⊥
  | 1 => G
  | n + 2 => (digraphBoxPow G (n + 1)).boxProd G

@[simp] theorem digraphBoxPow_zero {X : Type u} (G : Digraph X) :
    digraphBoxPow G 0 = ⊥ := by rfl

@[simp] theorem digraphBoxPow_one {X : Type u} (G : Digraph X) :
    digraphBoxPow G 1 = G := by rfl

@[simp] theorem digraphBoxPow_succ_succ {X : Type u} (G : Digraph X) (n : ℕ) :
    digraphBoxPow G (n + 2) = (digraphBoxPow G (n + 1)).boxProd G := by rfl

/-- Every iterated box power of a loopless digraph is loopless. -/
theorem digraphBoxPow_isLoopless {X : Type u} {G : Digraph X} (hG : G.IsLoopless) :
    ∀ n : ℕ, (digraphBoxPow G n).IsLoopless
  | 0 => Digraph.isLoopless_bot
  | 1 => hG
  | n + 2 => (digraphBoxPow_isLoopless hG (n + 1)).boxProd hG

/-- For `n ≥ 1` and `[Nonempty X]`, the path complex of `G^{□ n}` equals `(G.pathComplex)^{□ n}`.
-/
theorem digraphBoxPow_pathComplex {X : Type u} [Nonempty X] {G : Digraph X} (hG : G.IsLoopless) :
    ∀ {n : ℕ}, 1 ≤ n →
      (digraphBoxPow G n).pathComplex (digraphBoxPow_isLoopless hG n) =
        boxPow (G.pathComplex hG) n
  | 0, hn => absurd hn (by decide)
  | 1, _ => by rfl
  | n + 2, _ => by
    refine (Digraph.pathComplex_boxProd (digraphBoxPow G (n + 1)) G
      (digraphBoxPow_isLoopless hG (n + 1)) hG).trans ?_
    rw [boxPow_succ_succ]
    congr 1
    exact digraphBoxPow_pathComplex hG (by omega)

/-- Vertex type of the `n`-fold join power of `X`: `PUnit` for `n = 0`, `X` for `n = 1`, and
`iterJoinVertex X (n + 1) ⊕ X` for `n + 2`. -/
@[expose] def iterJoinVertex (X : Type u) : ℕ → Type u
  | 0 => PUnit.{u + 1}
  | 1 => X
  | n + 2 => iterJoinVertex X (n + 1) ⊕ X

instance instFiniteIterJoinVertex {X : Type u} [Finite X] : ∀ n : ℕ, Finite (iterJoinVertex X n)
  | 0 => inferInstanceAs (Finite PUnit.{u + 1})
  | 1 => ‹Finite X›
  | n + 2 =>
    have : Finite (iterJoinVertex X (n + 1)) := instFiniteIterJoinVertex (n + 1)
    inferInstanceAs (Finite (iterJoinVertex X (n + 1) ⊕ X))

instance instFintypeIterJoinVertex {X : Type u} [Fintype X] :
    ∀ n : ℕ, Fintype (iterJoinVertex X n)
  | 0 => inferInstanceAs (Fintype PUnit.{u + 1})
  | 1 => ‹Fintype X›
  | n + 2 =>
    have : Fintype (iterJoinVertex X (n + 1)) := instFintypeIterJoinVertex (n + 1)
    inferInstanceAs (Fintype (iterJoinVertex X (n + 1) ⊕ X))

instance instNonemptyIterJoinVertex {X : Type u} [Nonempty X] :
    ∀ n : ℕ, Nonempty (iterJoinVertex X n)
  | 0 => inferInstanceAs (Nonempty PUnit.{u + 1})
  | 1 => ‹Nonempty X›
  | n + 2 =>
    have : Nonempty (iterJoinVertex X (n + 1)) := instNonemptyIterJoinVertex (n + 1)
    inferInstanceAs (Nonempty (iterJoinVertex X (n + 1) ⊕ X))

/-- Cardinality of `iterJoinVertex X n` equals `n * Fintype.card X` for all `n ≥ 1`. -/
theorem card_iterJoinVertex {X : Type u} [Fintype X] (n : ℕ) (hn : 1 ≤ n) :
    Fintype.card (iterJoinVertex X n) = n * Fintype.card X := by
  induction n using Nat.twoStepInduction with
  | zero => exact absurd hn (by decide)
  | one => simp [iterJoinVertex]
  | more k _ ih =>
    change Fintype.card (iterJoinVertex X (k + 1) ⊕ X) = (k + 2) * Fintype.card X
    rw [Fintype.card_sum, ih (by omega)]
    ring

/-- Iterated join power `P^{* n}` of a path complex `P`. -/
def joinPow {X : Type u} (P : PathComplex X) : (n : ℕ) → PathComplex (iterJoinVertex X n)
  | 0 => pointPathComplex.{u}
  | 1 => P
  | n + 2 => (joinPow P (n + 1)).join P

@[simp] theorem joinPow_zero {X : Type u} (P : PathComplex X) :
    joinPow P 0 = pointPathComplex.{u} := by rfl

@[simp] theorem joinPow_one {X : Type u} (P : PathComplex X) : joinPow P 1 = P := by rfl

@[simp] theorem joinPow_succ_succ {X : Type u} (P : PathComplex X) (n : ℕ) :
    joinPow P (n + 2) = (joinPow P (n + 1)).join P := by rfl

private theorem join_allowed_zero_univ {X : Type u} {Y : Type v} {PX : PathComplex X}
    {PY : PathComplex Y} (hX : PX.allowed 0 = Set.univ) (hY : PY.allowed 0 = Set.univ) :
    (PX.join PY).allowed 0 = Set.univ := by
  refine Set.eq_univ_of_forall fun γ ↦ ?_
  rw [PathComplex.mem_join_allowed_iff, RegularPath.eq_singleton γ]
  cases γ.1 0 with
  | inl x =>
    refine Or.inl ⟨RegularPath.singleton x, hX ▸ Set.mem_univ _, RegularPath.ext fun _ ↦ ?_⟩
    simp
  | inr y =>
    refine Or.inr (Or.inl ⟨RegularPath.singleton y, hY ▸ Set.mem_univ _,
      RegularPath.ext fun _ ↦ ?_⟩)
    simp

/-- If `P.allowed 0 = Set.univ`, then `(joinPow P n).allowed 0 = Set.univ` for every `n ≥ 1`. -/
theorem joinPow_allowed_zero_univ {X : Type u} {P : PathComplex X}
    (hP : P.allowed 0 = Set.univ) : ∀ {n : ℕ}, 1 ≤ n → (joinPow P n).allowed 0 = Set.univ
  | 0, hn => absurd hn (by decide)
  | 1, _ => hP
  | n + 2, _ => by
    rw [joinPow_succ_succ]
    exact join_allowed_zero_univ (joinPow_allowed_zero_univ hP (by omega)) hP

/-- Iterated join power `G^{* n}` of a digraph `G`. -/
def digraphJoinPow {X : Type u} (G : Digraph X) : (n : ℕ) → Digraph (iterJoinVertex X n)
  | 0 => ⊥
  | 1 => G
  | n + 2 => (digraphJoinPow G (n + 1)).join G

@[simp] theorem digraphJoinPow_zero {X : Type u} (G : Digraph X) :
    digraphJoinPow G 0 = ⊥ := by rfl

@[simp] theorem digraphJoinPow_one {X : Type u} (G : Digraph X) :
    digraphJoinPow G 1 = G := by rfl

@[simp] theorem digraphJoinPow_succ_succ {X : Type u} (G : Digraph X) (n : ℕ) :
    digraphJoinPow G (n + 2) = (digraphJoinPow G (n + 1)).join G := by rfl

/-- Every iterated join power of a loopless digraph is loopless. -/
theorem digraphJoinPow_isLoopless {X : Type u} {G : Digraph X} (hG : G.IsLoopless) :
    ∀ n : ℕ, (digraphJoinPow G n).IsLoopless
  | 0 => Digraph.isLoopless_bot
  | 1 => hG
  | n + 2 => (digraphJoinPow_isLoopless hG (n + 1)).join hG

/-- For `n ≥ 1` and `[Nonempty X]`, the path complex of `G^{* n}` equals `(G.pathComplex)^{* n}`.
-/
theorem digraphJoinPow_pathComplex {X : Type u} [Nonempty X] {G : Digraph X} (hG : G.IsLoopless) :
    ∀ {n : ℕ}, 1 ≤ n →
      (digraphJoinPow G n).pathComplex (digraphJoinPow_isLoopless hG n) =
        joinPow (G.pathComplex hG) n
  | 0, hn => absurd hn (by decide)
  | 1, _ => by rfl
  | n + 2, _ => by
    refine (Digraph.pathComplex_join (digraphJoinPow G (n + 1)) G
      (digraphJoinPow_isLoopless hG (n + 1)) hG).trans ?_
    rw [joinPow_succ_succ]
    congr 1
    exact digraphJoinPow_pathComplex hG (by omega)

end IteratedPowers

end Papers.arxiv_2012_07302

end
