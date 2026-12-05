module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trevor Hyde, "Euler characteristic of the
   space of real multivariate irreducible polynomials", Proc. Amer. Math. Soc. (2022-03-07),
   arXiv:2011.05572v1, https://arxiv.org/abs/2011.05572, https://doi.org/10.1090/proc/15849.
   Original paper copyright (c) 2020 Trevor Hyde, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.Topology.Instances.Rat
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Basic

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Topology.Maps.Proper.Basic
import TauCeti.AlgebraicTopology.Cohomology.Additivity.Basic
import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Extension
import TauCeti.AlgebraicTopology.Cohomology.Point
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.AlgebraicTopology.Singular.DiscretePair

/-!
# Counterexamples for Statement Discrepancies in arXiv:2011.05572v1

Self-contained counterexamples on canonical Mathlib and TauCeti spaces and formal power series
for three verified discrepancies in Trevor Hyde's *Euler characteristic of the space of real
multivariate irreducible polynomials* (`arXiv:2011.05572v1`, `main.tex`):

1. **Omitted finite-dimensionality in Definition 3.1 (lines 320–326)**: discrete `ℕ` satisfies
   `H^{k+1}_c(ℕ; ℚ) = 0` for all `k`, yet `dim_ℚ H^0_c(ℕ; ℚ) = ∞` (and `ℕ ≃ₜ PUnit ⊕ ℕ`).
2. **Failure of closed-open additivity for singular `H^*_c` on arbitrary compact Hausdorff spaces
   (Lemma 3.3, lines 344–364)**: on the compact Hausdorff closed topologist's sine curve
   `S = Z ∪ U`, all three of `S`, `Z = {0} × [-1, 1]`, and `U = S ∖ Z` are cohomologically tame
   with finite-dimensional cohomology in every degree, yet `χ_c(S) = 2 ≠ 1 + 0 = χ_c(Z) + χ_c(U)`.
3. **Proof index discrepancy (Theorem 4.4 proof, lines 604 and 612)**: for `p = 2`, the product
   over `k ≥ 1` has `t¹`-coefficient `0 ≠ 1`, unlike the `k ≥ 0` product for `(1 - t)⁻¹`.

## Main declarations

* `Papers.arxiv_2011_05572.LiteralTame`, `Papers.arxiv_2011_05572.FiniteTame`,
  `Papers.arxiv_2011_05572.chiC`
* `Papers.arxiv_2011_05572.isZero_compactSupportCohomology_nat_succ`,
  `Papers.arxiv_2011_05572.not_finite_compactSupportCohomology_nat_zero`,
  `Papers.arxiv_2011_05572.nonempty_homeomorph_unit_sum_nat`
* `Papers.arxiv_2011_05572.topologistsSineCurve`, `Papers.arxiv_2011_05572.sineSegment`,
  `Papers.arxiv_2011_05572.sineGraph`,
  `Papers.arxiv_2011_05572.isCompact_topologistsSineCurve`,
  `Papers.arxiv_2011_05572.chiC_topologistsSineCurve`,
  `Papers.arxiv_2011_05572.chiC_sineSegment`, `Papers.arxiv_2011_05572.chiC_sineGraph`,
  `Papers.arxiv_2011_05572.chiC_topologistsSineCurve_ne_add`
* `Papers.arxiv_2011_05572.prod_k_ge_1_ne_one_div_one_sub_t`,
  `Papers.arxiv_2011_05572.prod_k_ge_0_eq_one_div_one_sub_t`

## Source correspondence

* Definition 3.1 (`main.tex`, lines 320–326)
* Lemma 3.3 (`main.tex`, lines 344–364)
* Theorem 4.4 proof (`main.tex`, lines 604, 612)

## Formalization notes

All three items are witnessed by compiling counterexamples in this module.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Convexity
open scoped unitInterval Topology

namespace Papers.arxiv_2011_05572

/-! ### Tameness predicates and compactly supported Euler characteristic -/

/-- Literal vanishing condition from the source paper's definition of tameness:
`H^k_c(X; ℚ) = 0` for all sufficiently large `k`. -/
def LiteralTame (X : TopCat.{0}) : Prop :=
  ∀ᶠ k in Filter.atTop,
    Limits.IsZero (X.compactSupportCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k)

lemma literalTame_def (X : TopCat.{0}) :
    LiteralTame X ↔ ∀ᶠ k in Filter.atTop,
      Limits.IsZero (X.compactSupportCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k) :=
  Iff.rfl

/-- Repaired cohomological tameness: `H^k_c(X; ℚ)` is finite-dimensional over `ℚ` in every degree
and vanishes for all sufficiently large `k`. -/
def FiniteTame (X : TopCat.{0}) : Prop :=
  (∀ k, Module.Finite ℚ
    (X.compactSupportCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k)) ∧ LiteralTame X

lemma finiteTame_def (X : TopCat.{0}) :
    FiniteTame X ↔
      (∀ k, Module.Finite ℚ
        (X.compactSupportCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k)) ∧
        LiteralTame X :=
  Iff.rfl

/-- Alternating sum of rational dimensions of singular cohomology with compact supports. -/
def chiC (X : TopCat.{0}) : ℤ :=
  ∑' k : ℕ, (-1 : ℤ) ^ k *
    (Module.finrank ℚ
      (X.compactSupportCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k) : ℤ)

lemma chiC_def (X : TopCat.{0}) :
    chiC X = ∑' k : ℕ, (-1 : ℤ) ^ k *
      (Module.finrank ℚ
        (X.compactSupportCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k) : ℤ) :=
  rfl

private lemma isZero_singularCohomology_of_isIso_map (P : TopPair.{0}) (hP : IsIso P.map)
    (n : ℕ) :
    Limits.IsZero (P.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n) := by
  have hg : IsIso (P.singularCochainComplexShortComplex (ModuleCat.of ℚ ℚ) ℚ
      (ModuleCat.of ℚ ℚ)).g := by
    rw [TopPair.singularCochainComplexShortComplex_g_eq]
    have : IsIso (TopCat.toSSet.map P.map) := Functor.map_isIso _ _
    have : IsIso (SSet.chainComplexMap (TopCat.toSSet.map P.map) (ModuleCat.of ℚ ℚ)) :=
      ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)).map_isIso _
    exact (TauCeti.ChainComplex.linearYonedaFunctor ℚ (ModuleCat.of ℚ ℚ)).map_isIso _
  have hf_zero : (P.singularCochainComplexShortComplex (ModuleCat.of ℚ ℚ) ℚ
      (ModuleCat.of ℚ ℚ)).f = 0 :=
    (cancel_mono (P.singularCochainComplexShortComplex (ModuleCat.of ℚ ℚ) ℚ
      (ModuleCat.of ℚ ℚ)).g).1
      (by rw [(P.singularCochainComplexShortComplex _ _ _).zero, Limits.zero_comp])
  have hf_mono : Mono (P.singularCochainComplexShortComplex (ModuleCat.of ℚ ℚ) ℚ
      (ModuleCat.of ℚ ℚ)).f :=
    (P.shortExact_singularCochainComplexShortComplex _ _ _).mono_f
  rw [hf_zero] at hf_mono
  exact (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) n).map_isZero
    (@IsZero.of_mono_zero _ _ _ _ _ hf_mono)

private lemma chiC_eq_finrank_zero {X : TopCat.{0}}
    (hsucc : ∀ k : ℕ, Limits.IsZero
      (X.compactSupportCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (k + 1))) :
    chiC X = (Module.finrank ℚ
      (X.compactSupportCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 0) : ℤ) := by
  rw [chiC_def, tsum_eq_single 0]
  · simp
  · intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    have : Subsingleton (X.compactSupportCohomology (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) (m + 1)) := ModuleCat.isZero_iff_subsingleton.mp (hsucc m)
    simp [Module.finrank_zero_of_subsingleton]

private lemma finiteTame_of_finrank_zero {X : TopCat.{0}} {d : ℕ} (hd : 0 < d)
    (h0 : Module.finrank ℚ
      (X.compactSupportCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 0) = d)
    (hsucc : ∀ k : ℕ, Limits.IsZero
      (X.compactSupportCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (k + 1))) :
    FiniteTame X :=
  ⟨fun k ↦ by
    cases k with
    | zero => exact Module.finite_of_finrank_pos (h0 ▸ hd)
    | succ m =>
      have : Subsingleton (X.compactSupportCohomology (ModuleCat.of ℚ ℚ) ℚ
          (ModuleCat.of ℚ ℚ) (m + 1)) := ModuleCat.isZero_iff_subsingleton.mp (hsucc m)
      infer_instance,
   Filter.eventually_atTop.2 ⟨1, fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; exact hsucc m⟩⟩

/-! ### 1. Counterexample to literal tameness without finite-dimensionality (`ℕ`) -/

/-- For every `k : ℕ`, `H^{k+1}_c(ℕ; ℚ) = 0`, since `ℕ` is discrete (hence totally
disconnected) so `H_{k+1}(ℕ, ℕ ∖ K; ℚ) = 0` for every compact `K ⊆ ℕ`. -/
theorem isZero_compactSupportCohomology_nat_succ (k : ℕ) :
    Limits.IsZero
      ((TopCat.of ℕ).compactSupportCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (k + 1)) := by
  rw [Limits.IsZero.iff_id_eq_zero]
  refine TopCat.compactSupportCohomology_hom_ext fun K ↦ ?_
  rw [Category.comp_id, Limits.comp_zero]
  let P := TopPair.ofSubset (K : Set (TopCat.of ℕ))ᶜ
  have : TotallyDisconnectedSpace P.fst := inferInstanceAs (TotallyDisconnectedSpace ℕ)
  have hsub : Subsingleton
      (P.singularHomology (C := ModuleCat.{0} ℚ) (ModuleCat.of ℚ ℚ) (k + 1)) :=
    ModuleCat.isZero_iff_subsingleton.mp
      (TopPair.isZero_singularHomology_of_totallyDisconnectedSpace
        (C := ModuleCat.{0} ℚ) P (ModuleCat.of ℚ ℚ) (Nat.succ_ne_zero k))
  have hdual : Subsingleton
      (Module.Dual ℚ (P.singularHomology (C := ModuleCat.{0} ℚ) (ModuleCat.of ℚ ℚ) (k + 1))) :=
    ⟨fun x y ↦ LinearMap.ext fun v ↦ by
      have hv : v = 0 := Subsingleton.elim v 0
      simp [hv]⟩
  have : Subsingleton (P.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (k + 1)) :=
    (P.singularCohomologyDualEquiv (k + 1)).toEquiv.subsingleton
  exact (ModuleCat.isZero_of_subsingleton _).eq_of_src _ _

/-- Discrete `ℕ` satisfies the paper's literal vanishing condition for tameness. -/
theorem literalTame_nat : LiteralTame (TopCat.of ℕ) :=
  Filter.eventually_atTop.2 ⟨1, fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact isZero_compactSupportCohomology_nat_succ m⟩

private abbrev natPt : TopCat.{0} := TopCat.of PUnit

private def natIncl (n : ℕ) : natPt ⟶ TopCat.of ℕ := TopCat.ofHom ⟨fun _ ↦ n, continuous_const⟩

private lemma isOpenEmbedding_natIncl (n : ℕ) : Topology.IsOpenEmbedding (natIncl n) :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap (natIncl n).hom.continuous
    (fun _ _ _ ↦ Subsingleton.elim _ _) fun _ _ ↦ isOpen_discrete _

private lemma isProperMap_natIncl (n : ℕ) : IsProperMap (natIncl n) :=
  (natIncl n).hom.continuous.isProperMap

private instance : IsEmpty ((TopPair.ofSubset ((⊤ : Compacts natPt) : Set natPt)ᶜ).snd) :=
  ⟨fun x ↦ x.2 trivial⟩

private def natUnitPre :
    (TopPair.ofSubset ((⊤ : Compacts natPt) : Set natPt)ᶜ).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 0 :=
  (@asIso _ _ _ _ ((TopPair.ofSubset ((⊤ : Compacts natPt) : Set natPt)ᶜ).singularCohomologyπ
    (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 0)
    (TopPair.isIso_singularCohomologyπ_of_isEmpty _ (ModuleCat.of ℚ ℚ) ℚ
      (ModuleCat.of ℚ ℚ) 0)).inv
    ((TauCeti.singularCohomologyPointZeroIso (ModuleCat.of ℚ ℚ) ℚ
      (ModuleCat.of ℚ ℚ) natPt).inv (𝟙 _))

private def natUnit : natPt.compactSupportCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 0 :=
  TopCat.compactSupportCohomologyι 0 (⊤ : Compacts natPt) natUnitPre

private lemma natUnit_ne_zero : natUnit ≠ 0 := by
  intro h
  have h1 : (𝟙 (ModuleCat.of ℚ ℚ) : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ) = 0 := by
    have := congrArg (fun x ↦ (TauCeti.singularCohomologyPointZeroIso (ModuleCat.of ℚ ℚ) ℚ
      (ModuleCat.of ℚ ℚ) natPt).hom ((TopCat.compactSupportCohomologyIsoOfCompactSpace 0).hom x)) h
    dsimp only [natUnit, natUnitPre] at this
    conv_lhs at this =>
      arg 2
      rw [← ConcreteCategory.comp_apply,
        TopCat.compactSupportCohomologyι_compactSupportCohomologyIsoOfCompactSpace_hom
          (X := natPt) 0]
    have hπ :
        ((TopPair.ofSubset ((⊤ : Compacts natPt) : Set natPt)ᶜ).singularCohomologyπ
          (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 0)
          ((@asIso _ _ _ _
            ((TopPair.ofSubset ((⊤ : Compacts natPt) : Set natPt)ᶜ).singularCohomologyπ
              (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 0)
            (TopPair.isIso_singularCohomologyπ_of_isEmpty _ (ModuleCat.of ℚ ℚ) ℚ
              (ModuleCat.of ℚ ℚ) 0)).inv
            ((TauCeti.singularCohomologyPointZeroIso (ModuleCat.of ℚ ℚ) ℚ
              (ModuleCat.of ℚ ℚ) natPt).inv (𝟙 _))) =
          ((TauCeti.singularCohomologyPointZeroIso (ModuleCat.of ℚ ℚ) ℚ
            (ModuleCat.of ℚ ℚ) natPt).inv (𝟙 _)) :=
      (@asIso _ _ _ _ ((TopPair.ofSubset ((⊤ : Compacts natPt) : Set natPt)ᶜ).singularCohomologyπ
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 0)
        (TopPair.isIso_singularCohomologyπ_of_isEmpty _ (ModuleCat.of ℚ ℚ) ℚ
          (ModuleCat.of ℚ ℚ) 0)).inv_hom_id_apply _
    have hthis : (TauCeti.singularCohomologyPointZeroIso (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) natPt).hom
        ((TauCeti.singularCohomologyPointZeroIso (ModuleCat.of ℚ ℚ) ℚ
          (ModuleCat.of ℚ ℚ) natPt).inv (𝟙 _)) = 0 :=
      (congrArg (TauCeti.singularCohomologyPointZeroIso (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) natPt).hom hπ).symm.trans (this.trans (by simp))
    rwa [Iso.inv_hom_id_apply] at hthis
  have h2 := ConcreteCategory.congr_hom h1 (1 : ℚ)
  simp at h2

private lemma natBasis_pullback (n m : ℕ) :
    TopCat.compactSupportCohomologyMap (natIncl n) (isProperMap_natIncl n) 0
      (TopCat.compactSupportCohomologyExtend (isOpenEmbedding_natIncl m) 0 natUnit) =
      if n = m then natUnit else 0 := by
  dsimp only [natUnit]
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    TopCat.compactSupportCohomologyι_comp_extend_assoc,
    TopCat.compactSupportCohomologyι_compactSupportCohomologyMap]
  let K : Compacts (TopCat.of ℕ) := (⊤ : Compacts natPt).map (natIncl m) (natIncl m).hom.continuous
  by_cases hnm : n = m
  · subst hnm
    simp only [↓reduceIte]
    have hle : (⊤ : Compacts natPt) ≤ Compacts.comap (natIncl n) (isProperMap_natIncl n) K := by
      intro x _
      rw [Compacts.mem_comap]
      exact ⟨x, Set.mem_univ x, rfl⟩
    have hpair : TopPair.ofSubsetMap (natIncl n)
          (TopCat.mapsTo_compl_compacts_comap (natIncl n) (isProperMap_natIncl n) K) =
        TopPair.ofSubsetMap (𝟙 natPt) (TopCat.mapsTo_id_compl_compacts (h := hle)) ≫
          TopPair.ofSubsetMap (natIncl n)
            (TopCat.mapsTo_compl_compacts_map (isOpenEmbedding_natIncl n).injective ⊤) :=
      (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (Category.id_comp _)).symm
    rw [hpair, TopPair.singularCohomologyMap_comp,
      ← TopCat.singularCohomologyComplCompactsMapIso_hom (isOpenEmbedding_natIncl n) ⊤ 0,
      Category.assoc, Iso.inv_hom_id_assoc,
      TopCat.singularCohomologyMap_comp_compactSupportCohomologyι]
    exact hle
  · simp only [hnm, ↓reduceIte]
    have hcomap : Compacts.comap (natIncl n) (isProperMap_natIncl n) K = ⊥ := by
      ext x; simp [K, natIncl, hnm]
    let Q := TopPair.ofSubset ((Compacts.comap (natIncl n) (isProperMap_natIncl n) K : Set natPt)ᶜ)
    have hiso : IsIso Q.map := ⟨TopCat.ofHom ⟨fun x ↦ ⟨x, by simp [hcomap]⟩, by fun_prop⟩,
      TopCat.ext fun _ ↦ rfl, TopCat.ext fun _ ↦ rfl⟩
    have hsub : Subsingleton (Q.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 0) :=
      ModuleCat.isZero_iff_subsingleton.mp (isZero_singularCohomology_of_isIso_map Q hiso 0)
    simp only [ConcreteCategory.comp_apply]
    have hz : TopPair.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
        (M := ModuleCat.of ℚ ℚ) (TopPair.ofSubsetMap (natIncl n)
          (TopCat.mapsTo_compl_compacts_comap (natIncl n) (isProperMap_natIncl n) K)) 0
        ((TopCat.singularCohomologyComplCompactsMapIso (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)
          (isOpenEmbedding_natIncl m) ⊤ 0).inv natUnitPre) = 0 := Subsingleton.elim _ _
    rw [hz, map_zero]

/-- `H^0_c(ℕ; ℚ)` is infinite-dimensional over `ℚ`: the classes extended from singleton opens
`{m} ⊆ ℕ` form an infinite `ℚ`-linearly independent family. -/
theorem not_finite_compactSupportCohomology_nat_zero :
    ¬ Module.Finite ℚ
      ((TopCat.of ℕ).compactSupportCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 0) := by
  let b : ℕ → (TopCat.of ℕ).compactSupportCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 0 :=
    fun m ↦ TopCat.compactSupportCohomologyExtend (isOpenEmbedding_natIncl m) 0 natUnit
  have hli : LinearIndependent ℚ b := by
    refine linearIndependent_iff'.mpr fun s g hsum n hn ↦ ?_
    have hmap := congrArg (TopCat.compactSupportCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
      (M := ModuleCat.of ℚ ℚ) (natIncl n) (isProperMap_natIncl n) 0) hsum
    have hsmul : ∀ m,
        (TopCat.compactSupportCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
          (M := ModuleCat.of ℚ ℚ) (natIncl n) (isProperMap_natIncl n) 0) (g m • b m) =
        g m • (TopCat.compactSupportCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
          (M := ModuleCat.of ℚ ℚ) (natIncl n) (isProperMap_natIncl n) 0) (b m) :=
      fun m ↦ map_smul _ (g m) (b m)
    have hmap_sum :
        (∑ m ∈ s, (TopCat.compactSupportCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
          (M := ModuleCat.of ℚ ℚ) (natIncl n) (isProperMap_natIncl n) 0) (g m • b m)) =
        ∑ m ∈ s, g m • (TopCat.compactSupportCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
          (M := ModuleCat.of ℚ ℚ) (natIncl n) (isProperMap_natIncl n) 0) (b m) :=
      Finset.sum_congr rfl fun m _ ↦ hsmul m
    rw [map_sum (ConcreteCategory.hom (TopCat.compactSupportCohomologyMap (R := ModuleCat.of ℚ ℚ)
      (k := ℚ) (M := ModuleCat.of ℚ ℚ) (natIncl n) (isProperMap_natIncl n) 0)),
      map_zero, hmap_sum] at hmap
    have hterm :
        (∑ m ∈ s, g m • (if n = m then natUnit else
          (0 : natPt.compactSupportCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 0))) =
        g n • natUnit := by
      have hsingle :
          (∑ m ∈ s, g m • (if n = m then natUnit else
            (0 : natPt.compactSupportCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 0))) =
          g n • (if n = n then natUnit else
            (0 : natPt.compactSupportCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 0)) :=
        Finset.sum_eq_single n
          (fun m _ hmn ↦ by simp only [hmn.symm, ↓reduceIte, smul_zero])
          (fun hnot ↦ (hnot hn).elim)
      simp only [↓reduceIte] at hsingle
      exact hsingle
    have hterm_eq : ∀ m,
        g m • (TopCat.compactSupportCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
          (M := ModuleCat.of ℚ ℚ) (natIncl n) (isProperMap_natIncl n) 0) (b m) =
        g m • (if n = m then natUnit else 0) := fun m ↦ by
      dsimp only [b]
      rw [natBasis_pullback]
    have hsum_eq :
        (∑ m ∈ s, g m • (TopCat.compactSupportCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
          (M := ModuleCat.of ℚ ℚ) (natIncl n) (isProperMap_natIncl n) 0) (b m)) =
        ∑ m ∈ s, g m • (if n = m then natUnit else 0) :=
      Finset.sum_congr rfl fun m _ ↦ hterm_eq m
    rw [hsum_eq, hterm] at hmap
    exact (smul_eq_zero.mp hmap).resolve_right natUnit_ne_zero
  intro hfin
  have : Module.Finite ℚ
      ((TopCat.of ℕ).compactSupportCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 0) := hfin
  exact Module.Finite.not_linearIndependent_of_infinite (R := ℚ) b hli

/-- Discrete `ℕ` fails the repaired finite-dimensional tameness condition. -/
theorem not_finiteTame_nat : ¬ FiniteTame (TopCat.of ℕ) :=
  fun h ↦ not_finite_compactSupportCohomology_nat_zero (h.1 0)

/-- `ℕ` is homeomorphic to `PUnit ⊕ ℕ`, ruling out any finite additive integer-valued invariant
satisfying `χ(PUnit) = 1`. -/
theorem nonempty_homeomorph_unit_sum_nat : Nonempty (ℕ ≃ₜ PUnit ⊕ ℕ) := by
  refine ⟨⟨⟨fun n ↦ match n with | 0 => Sum.inl PUnit.unit | n + 1 => Sum.inr n,
    fun x ↦ match x with | Sum.inl _ => 0 | Sum.inr n => n + 1,
    fun n ↦ by cases n <;> rfl, fun x ↦ by rcases x with ⟨⟩ | n <;> rfl⟩,
    continuous_of_discreteTopology, continuous_of_discreteTopology⟩⟩

/-! ### 2. Closed topologist's sine curve (Lemma 3.3 without nice local structure) -/

/-- The closed topologist's sine curve `S ⊆ ℝ²`, consisting of the graph `y = sin(1/x)` for
`x ∈ (0, 1]` together with the vertical limit segment `{0} × [-1, 1]`. -/
def topologistsSineCurve : Set (ℝ × ℝ) :=
  {p | (0 < p.1 ∧ p.1 ≤ 1 ∧ p.2 = Real.sin (1 / p.1)) ∨ (p.1 = 0 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1)}

lemma topologistsSineCurve_def :
    topologistsSineCurve = {p : ℝ × ℝ |
      (0 < p.1 ∧ p.1 ≤ 1 ∧ p.2 = Real.sin (1 / p.1)) ∨ (p.1 = 0 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1)} :=
  rfl

/-- The closed topologist's sine curve is closed in `ℝ²`. -/
theorem isClosed_topologistsSineCurve : IsClosed topologistsSineCurve := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro p hp
  rw [Set.mem_compl_iff, topologistsSineCurve_def, Set.mem_ofPred_eq] at hp
  push Not at hp
  rcases lt_or_ge p.1 0 with hlt | hle
  · refine Filter.mem_of_superset (continuous_fst.continuousAt.preimage_mem_nhds
      (Iio_mem_nhds hlt)) fun q hq ↦ ?_
    rw [Set.mem_preimage, Set.mem_Iio] at hq
    rintro (⟨hq1, _⟩ | ⟨hq1, _⟩) <;> linarith
  · rcases eq_or_lt_of_le hle with h0 | hpos
    · have hy : p.2 < -1 ∨ 1 < p.2 := by
        by_contra! h
        have := hp.2 h0.symm h.1
        linarith
      rcases hy with hy1 | hy2
      · refine Filter.mem_of_superset (continuous_snd.continuousAt.preimage_mem_nhds
          (Iio_mem_nhds hy1)) fun q hq ↦ ?_
        rw [Set.mem_preimage, Set.mem_Iio] at hq
        rintro (⟨_, _, hq2⟩ | ⟨_, hq2, _⟩)
        · linarith [Real.neg_one_le_sin (1 / q.1)]
        · linarith
      · refine Filter.mem_of_superset (continuous_snd.continuousAt.preimage_mem_nhds
          (Ioi_mem_nhds hy2)) fun q hq ↦ ?_
        rw [Set.mem_preimage, Set.mem_Ioi] at hq
        rintro (⟨_, _, hq2⟩ | ⟨_, _, hq2⟩)
        · linarith [Real.sin_le_one (1 / q.1)]
        · linarith
    · rcases lt_or_ge 1 p.1 with hgt1 | hle1
      · refine Filter.mem_of_superset (continuous_fst.continuousAt.preimage_mem_nhds
          (Ioi_mem_nhds hgt1)) fun q hq ↦ ?_
        rw [Set.mem_preimage, Set.mem_Ioi] at hq
        rintro (⟨_, hq1, _⟩ | ⟨hq1, _⟩) <;> linarith
      · have hcont : ContinuousAt (fun q : ℝ × ℝ ↦ q.2 - Real.sin (1 / q.1)) p :=
          continuousAt_snd.sub (Real.continuous_sin.continuousAt.comp
            (continuousAt_const.div continuousAt_fst hpos.ne'))
        refine Filter.mem_of_superset (Filter.inter_mem
          (continuous_fst.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hpos))
          (hcont.preimage_mem_nhds (isOpen_ne.mem_nhds (sub_ne_zero.mpr (hp.1 hpos hle1)))))
          fun q ⟨hq1, hq2⟩ ↦ ?_
        rw [Set.mem_preimage, Set.mem_Ioi] at hq1
        rw [Set.mem_preimage, Set.mem_ofPred_eq] at hq2
        rintro (⟨_, _, hsin⟩ | ⟨h0, _⟩)
        · exact hq2 (sub_eq_zero.mpr hsin)
        · linarith

/-- The closed topologist's sine curve is compact in `ℝ²`. -/
theorem isCompact_topologistsSineCurve : IsCompact topologistsSineCurve := by
  refine IsCompact.of_isClosed_subset
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1)))
    isClosed_topologistsSineCurve fun p hp ↦ ?_
  rcases hp with ⟨h1, h2, hsin⟩ | ⟨h1, h2, h3⟩
  · exact ⟨⟨h1.le, h2⟩, hsin ▸ ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩⟩
  · exact ⟨⟨h1.ge, by linarith⟩, ⟨h2, h3⟩⟩

instance instCompactSpaceTopologistsSineCurve : CompactSpace ↥topologistsSineCurve :=
  isCompact_iff_compactSpace.mp isCompact_topologistsSineCurve

/-- The closed vertical limit segment `Z = {0} × [-1, 1]` inside the topologist's sine curve. -/
def sineSegment : Set ↥topologistsSineCurve := {p | p.1.1 = 0}

lemma sineSegment_def : sineSegment = {p : ↥topologistsSineCurve | p.1.1 = 0} := rfl

/-- The open oscillating graph `U = S ∖ Z` inside the topologist's sine curve. -/
def sineGraph : Set ↥topologistsSineCurve := {p | 0 < p.1.1}

lemma sineGraph_def : sineGraph = {p : ↥topologistsSineCurve | 0 < p.1.1} := rfl

theorem isClosed_sineSegment : IsClosed sineSegment :=
  isClosed_singleton.preimage (continuous_fst.comp continuous_subtype_val)

theorem isOpen_sineGraph : IsOpen sineGraph :=
  isOpen_Ioi.preimage (continuous_fst.comp continuous_subtype_val)

theorem sineGraph_eq_compl_sineSegment : sineGraph = sineSegmentᶜ := by
  ext ⟨⟨x, y⟩, hmem⟩
  simp only [sineGraph, sineSegment, Set.mem_compl_iff, Set.mem_ofPred_eq]
  rcases hmem with ⟨hx, _⟩ | ⟨hx, _⟩
  · exact ⟨fun _ ↦ hx.ne', fun _ ↦ hx⟩
  · exact ⟨fun h ↦ (h.ne' hx).elim, fun h ↦ (h hx).elim⟩

private lemma sineCurve_fst_nonneg (p : ↥topologistsSineCurve) : 0 ≤ p.1.1 := by
  rcases p.2 with ⟨hx, _⟩ | ⟨hx, _⟩
  · exact hx.le
  · exact hx.ge

/-- Homeomorphism between the vertical limit segment `sineSegment` and `[-1, 1]`. -/
def sineSegmentHomeomorph : ↥sineSegment ≃ₜ Set.Icc (-1 : ℝ) 1 where
  toFun p := ⟨p.1.1.2, by
    rcases p.1.2 with ⟨hx, _⟩ | ⟨_, h1, h2⟩
    · exact absurd p.2 hx.ne'
    · exact ⟨h1, h2⟩⟩
  invFun y := ⟨⟨(0, y.1), Or.inr ⟨rfl, y.2.1, y.2.2⟩⟩, rfl⟩
  left_inv p := by ext <;> [exact p.2.symm; rfl]
  right_inv _ := rfl
  continuous_toFun := Continuous.subtype_mk
    (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)) fun p ↦ by
      rcases p.1.2 with ⟨hx, _⟩ | ⟨_, h1, h2⟩
      · exact absurd p.2 hx.ne'
      · exact ⟨h1, h2⟩
  continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk
    (continuous_const.prodMk continuous_subtype_val) _) _

/-- Homeomorphism between the oscillating graph `sineGraph` and `(0, 1]`. -/
def sineGraphHomeomorph : ↥sineGraph ≃ₜ Set.Ioc (0 : ℝ) 1 where
  toFun p := ⟨p.1.1.1, by
    rcases p.1.2 with ⟨h1, h2, _⟩ | ⟨hx, _⟩
    · exact ⟨h1, h2⟩
    · exact absurd hx p.2.ne'⟩
  invFun x := ⟨⟨(x.1, Real.sin (1 / x.1)), Or.inl ⟨x.2.1, x.2.2, rfl⟩⟩, x.2.1⟩
  left_inv p := by
    ext
    · rfl
    · rcases p.1.2 with ⟨_, _, hs⟩ | ⟨hx, _⟩ <;> [exact hs.symm; exact absurd hx p.2.ne']
  right_inv _ := rfl
  continuous_toFun := Continuous.subtype_mk
    (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)) fun p ↦ by
      rcases p.1.2 with ⟨h1, h2, _⟩ | ⟨hx, _⟩
      · exact ⟨h1, h2⟩
      · exact absurd hx p.2.ne'
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk
      (Continuous.prodMk continuous_subtype_val ?_) _) _
    rw [continuous_iff_continuousAt]
    exact fun x ↦ Real.continuous_sin.continuousAt.comp
      (continuousAt_const.div continuous_subtype_val.continuousAt x.2.1.ne')

private instance : ContractibleSpace ↥sineSegment :=
  have : ContractibleSpace (Set.Icc (-1 : ℝ) 1) :=
    (convex_Icc (-1 : ℝ) 1).contractibleSpace ⟨0, by norm_num, by norm_num⟩
  sineSegmentHomeomorph.contractibleSpace

private instance : ContractibleSpace ↥sineGraph :=
  have : ContractibleSpace (Set.Ioc (0 : ℝ) 1) :=
    (convex_Ioc (0 : ℝ) 1).contractibleSpace ⟨1, zero_lt_one, le_rfl⟩
  sineGraphHomeomorph.contractibleSpace

private lemma path_not_graph_to_segment {x y : ↥topologistsSineCurve}
    (γ : Path x y) (hx : x ∈ sineGraph) (hy : y ∈ sineSegment) : False := by
  let A : Set ℝ := Subtype.val '' {t : I | (γ t).1.1 = 0}
  have hA_ne : A.Nonempty := ⟨1, ⟨1, by simpa [sineSegment] using hy, rfl⟩⟩
  have hA_bdd : BddBelow A := ⟨0, by rintro _ ⟨t, _, rfl⟩; exact t.2.1⟩
  have hA_closed : IsClosed A := by
    have hsub : IsClosed {t : I | (γ t).1.1 = 0} :=
      isClosed_singleton.preimage (continuous_fst.comp (continuous_subtype_val.comp γ.continuous))
    exact isClosed_Icc.isClosedEmbedding_subtypeVal.isClosedMap _ hsub
  obtain ⟨⟨t₀, ht₀⟩, hgt₀_eq, hAt₀⟩ := hA_closed.csInf_mem hA_ne hA_bdd
  have hgt₀ : (γ ⟨t₀, ht₀⟩).1.1 = 0 := hgt₀_eq
  have ht₀_val : sInf A = t₀ := hAt₀.symm
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀.1 fun h ↦
    hx.ne' (by simpa [← h] using hgt₀)
  let y₀ : ℝ := (γ ⟨t₀, ht₀⟩).1.2
  obtain ⟨θ, s, hs_sin, hs_dist⟩ : ∃ θ s : ℝ, Real.sin θ = s ∧ 1 ≤ |s - y₀| := by
    rcases le_or_gt y₀ 0 with hy₀ | hy₀
    · exact ⟨Real.pi / 2, 1, Real.sin_pi_div_two, by rw [abs_of_nonneg (by linarith)]; linarith⟩
    · exact ⟨-(Real.pi / 2), -1, by simp [Real.sin_pi_div_two],
        by rw [abs_of_nonpos (by linarith)]; linarith⟩
  have hcont_snd : ContinuousAt (fun t : I ↦ (γ t).1.2) ⟨t₀, ht₀⟩ :=
    (continuous_snd.comp (continuous_subtype_val.comp γ.continuous)).continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_snd (1 / 2) (by norm_num)
  let t₁ : ℝ := max 0 (t₀ - δ / 2)
  have ht₁_lt : t₁ < t₀ := max_lt ht₀_pos (by linarith)
  have ht₁_mem : t₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_left _ _, ht₁_lt.le.trans ht₀.2⟩
  have ht₁_dist : |t₁ - t₀| < δ := by
    rw [abs_of_neg (sub_neg.mpr ht₁_lt)]
    linarith [le_max_right (0 : ℝ) (t₀ - δ / 2)]
  have hx₁_pos : 0 < (γ ⟨t₁, ht₁_mem⟩).1.1 := by
    refine lt_of_le_of_ne (sineCurve_fst_nonneg _) fun h ↦ ?_
    have hle : sInf A ≤ t₁ := csInf_le hA_bdd ⟨⟨t₁, ht₁_mem⟩, h.symm, rfl⟩
    linarith [ht₀_val]
  obtain ⟨k, hk⟩ := exists_nat_gt ((1 / (γ ⟨t₁, ht₁_mem⟩).1.1 - θ) / (2 * Real.pi))
  have hk_pos : 0 < 2 * (k : ℝ) * Real.pi + θ := by
    have h1 : 0 < 1 / (γ ⟨t₁, ht₁_mem⟩).1.1 := one_div_pos.mpr hx₁_pos
    nlinarith [(div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hk]
  let xstar : ℝ := (2 * (k : ℝ) * Real.pi + θ)⁻¹
  have hxstar_pos : 0 < xstar := inv_pos.mpr hk_pos
  have hxstar_lt : xstar < (γ ⟨t₁, ht₁_mem⟩).1.1 := by
    have h1 : 1 / (γ ⟨t₁, ht₁_mem⟩).1.1 < 2 * (k : ℝ) * Real.pi + θ := by
      linarith [(div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hk]
    have hmul := mul_lt_mul_of_pos_right h1 (mul_pos hx₁_pos hxstar_pos)
    have hne1 : (γ ⟨t₁, ht₁_mem⟩).1.1 ≠ 0 := hx₁_pos.ne'
    have hne2 : 2 * (k : ℝ) * Real.pi + θ ≠ 0 := hk_pos.ne'
    calc xstar = 1 / (γ ⟨t₁, ht₁_mem⟩).1.1 * ((γ ⟨t₁, ht₁_mem⟩).1.1 * xstar) := by
          field_simp [hne1]
      _ < (2 * (k : ℝ) * Real.pi + θ) * ((γ ⟨t₁, ht₁_mem⟩).1.1 * xstar) := hmul
      _ = (γ ⟨t₁, ht₁_mem⟩).1.1 := by dsimp only [xstar]; field_simp [hne2]
  let clamp : ℝ → I :=
    fun t ↦ ⟨max 0 (min 1 t), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hg_cont : ContinuousOn (fun t ↦ (γ (clamp t)).1.1) (Set.Icc t₁ t₀) :=
    (continuous_fst.comp (continuous_subtype_val.comp (γ.continuous.comp (Continuous.subtype_mk
      (continuous_const.max (continuous_const.min continuous_id)) _)))).continuousOn
  have hclamp : ∀ {t} (ht : t ∈ Set.Icc (0 : ℝ) 1), clamp t = ⟨t, ht⟩ := fun ht ↦ by
    ext; simp [clamp, min_eq_right ht.2, max_eq_right ht.1]
  have hmem_ivt : xstar ∈ Set.Icc (γ (clamp t₀)).1.1 (γ (clamp t₁)).1.1 := by
    rw [hclamp ht₀, hclamp ht₁_mem, hgt₀]
    exact ⟨hxstar_pos.le, hxstar_lt.le⟩
  obtain ⟨tstar, htstar, hgtstar⟩ := intermediate_value_Icc' ht₁_lt.le hg_cont hmem_ivt
  have htstar_Icc : tstar ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨ht₁_mem.1.trans htstar.1, htstar.2.trans ht₀.2⟩
  dsimp only at hgtstar
  rw [hclamp htstar_Icc] at hgtstar
  have htstar_lt : tstar < t₀ := lt_of_le_of_ne htstar.2 fun h ↦ by
    have heq_pt : (⟨tstar, htstar_Icc⟩ : I) = ⟨t₀, ht₀⟩ := Subtype.ext h
    rw [heq_pt, hgt₀] at hgtstar; linarith [hxstar_pos]
  have hy_close : |(γ ⟨tstar, htstar_Icc⟩).1.2 - y₀| < 1 / 2 := by
    refine hδ ?_
    change |tstar - t₀| < δ
    rw [abs_of_neg (sub_neg.mpr htstar_lt)]
    rw [abs_of_neg (sub_neg.mpr ht₁_lt)] at ht₁_dist
    linarith [htstar.1]
  have hsin_eq : (γ ⟨tstar, htstar_Icc⟩).1.2 = s := by
    rcases (γ ⟨tstar, htstar_Icc⟩).2 with ⟨_, _, hsin⟩ | ⟨hx0, _⟩
    · rw [hsin, hgtstar, one_div, inv_inv]
      simpa [add_comm, mul_assoc, mul_left_comm] using
        (Real.sin_add_nat_mul_two_pi θ k).trans hs_sin
    · linarith [hgtstar, hxstar_pos, hx0]
  rw [hsin_eq] at hy_close
  linarith

private def sineSumFam : Bool → TopCat.{0}
  | false => TopCat.of ↥sineSegment
  | true => TopCat.of ↥sineGraph

private def sineSumInclusion :
    TopCat.of (Σ b : Bool, sineSumFam b) ⟶ TopCat.of ↥topologistsSineCurve :=
  TopCat.ofHom ⟨fun ⟨b, x⟩ ↦ match b with | false => x.1 | true => x.1,
    continuous_sigma_iff.mpr fun b ↦ match b with
      | false => continuous_subtype_val
      | true => continuous_subtype_val⟩

private lemma isIso_toSSet_map_sineSumInclusion :
    IsIso (TopCat.toSSet.map sineSumInclusion) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro m
  rw [isIso_iff_bijective]
  constructor
  · intro σ₁ σ₂ hσ
    apply ((TopCat.of (Σ b : Bool, sineSumFam b)).toSSetObjEquiv m).injective
    refine ContinuousMap.ext fun x ↦ ?_
    have hx := congrArg (fun τ ↦ (TopCat.of ↥topologistsSineCurve).toSSetObjEquiv m τ x) hσ
    change sineSumInclusion ((TopCat.of (Σ b : Bool, sineSumFam b)).toSSetObjEquiv m σ₁ x) =
      sineSumInclusion ((TopCat.of (Σ b : Bool, sineSumFam b)).toSSetObjEquiv m σ₂ x) at hx
    rcases h1 : (TopCat.of (Σ b : Bool, sineSumFam b)).toSSetObjEquiv m σ₁ x with ⟨b1, y1⟩
    rcases h2 : (TopCat.of (Σ b : Bool, sineSumFam b)).toSSetObjEquiv m σ₂ x with ⟨b2, y2⟩
    rw [h1, h2] at hx
    rcases b1 with _ | _ <;> rcases b2 with _ | _
    · congr 1; exact Subtype.ext hx
    · exfalso; have hx' : y1.1 = y2.1 := hx; exact y2.2.ne' (hx' ▸ y1.2)
    · exfalso; have hx' : y1.1 = y2.1 := hx; exact y1.2.ne' (hx'.symm ▸ y2.2)
    · congr 1; exact Subtype.ext hx
  · intro τ
    let f := (TopCat.of ↥topologistsSineCurve).toSSetObjEquiv m τ
    let v₀ : StdSimplex ℝ (Fin (m.unop.len + 1)) := StdSimplex.single 0
    by_cases h0 : (f v₀).1.1 = 0
    · have hmem : ∀ v, f v ∈ sineSegment := fun v ↦ by
        by_contra hnot
        obtain ⟨γ⟩ := PathConnectedSpace.joined v v₀
        exact path_not_graph_to_segment (γ.map f.continuous)
          (lt_of_le_of_ne (sineCurve_fst_nonneg _) (Ne.symm hnot)) h0
      let g : C(StdSimplex ℝ (Fin (m.unop.len + 1)), Σ b : Bool, sineSumFam b) :=
        ⟨fun v ↦ ⟨false, ⟨f v, hmem v⟩⟩,
          continuous_sigmaMk.comp (Continuous.subtype_mk f.continuous _)⟩
      refine ⟨((TopCat.of (Σ b : Bool, sineSumFam b)).toSSetObjEquiv m).symm g, ?_⟩
      apply ((TopCat.of ↥topologistsSineCurve).toSSetObjEquiv m).injective
      refine ContinuousMap.ext fun v ↦ ?_
      change sineSumInclusion (((TopCat.of (Σ b : Bool, sineSumFam b)).toSSetObjEquiv m)
        (((TopCat.of (Σ b : Bool, sineSumFam b)).toSSetObjEquiv m).symm g) v) = f v
      rw [Equiv.apply_symm_apply]
      rfl
    · have hv₀_pos : 0 < (f v₀).1.1 :=
        lt_of_le_of_ne (sineCurve_fst_nonneg _) (Ne.symm h0)
      have hmem : ∀ v, f v ∈ sineGraph := fun v ↦
        lt_of_le_of_ne (sineCurve_fst_nonneg _) fun hv0 ↦ by
          obtain ⟨γ⟩ := PathConnectedSpace.joined v₀ v
          exact path_not_graph_to_segment (γ.map f.continuous) hv₀_pos hv0.symm
      let g : C(StdSimplex ℝ (Fin (m.unop.len + 1)), Σ b : Bool, sineSumFam b) :=
        ⟨fun v ↦ ⟨true, ⟨f v, hmem v⟩⟩,
          continuous_sigmaMk.comp (Continuous.subtype_mk f.continuous _)⟩
      refine ⟨((TopCat.of (Σ b : Bool, sineSumFam b)).toSSetObjEquiv m).symm g, ?_⟩
      apply ((TopCat.of ↥topologistsSineCurve).toSSetObjEquiv m).injective
      refine ContinuousMap.ext fun v ↦ ?_
      change sineSumInclusion (((TopCat.of (Σ b : Bool, sineSumFam b)).toSSetObjEquiv m)
        (((TopCat.of (Σ b : Bool, sineSumFam b)).toSSetObjEquiv m).symm g) v) = f v
      rw [Equiv.apply_symm_apply]
      rfl

private lemma isIso_singularCohomologyMap_sineSumInclusion (n : ℕ) :
    IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
      sineSumInclusion n) := by
  have : IsIso (TopCat.toSSet.map sineSumInclusion) := isIso_toSSet_map_sineSumInclusion
  have : IsIso (SSet.chainComplexMap (TopCat.toSSet.map sineSumInclusion) (ModuleCat.of ℚ ℚ)) :=
    ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)).map_isIso _
  have : IsIso (TopCat.singularCochainComplexMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
      (M := ModuleCat.of ℚ ℚ) sineSumInclusion) :=
    (TauCeti.ChainComplex.linearYonedaFunctor ℚ (ModuleCat.of ℚ ℚ)).map_isIso _
  exact (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) n).map_isIso _

/-- In positive degrees `k + 1`, `H^{k+1}_c(S; ℚ) = 0` for the closed topologist's sine curve
`S`. -/
theorem isZero_compactSupportCohomology_topologistsSineCurve_succ (k : ℕ) :
    Limits.IsZero ((TopCat.of ↥topologistsSineCurve).compactSupportCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (k + 1)) := by
  have : IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
      (M := ModuleCat.of ℚ ℚ) sineSumInclusion (k + 1)) :=
    isIso_singularCohomologyMap_sineSumInclusion (k + 1)
  have hfan := TauCeti.isLimitFanSingularCohomology sineSumFam (ModuleCat.{0} ℚ)
    (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (k + 1)
  have hcomp : ∀ b : Bool, Limits.IsZero ((sineSumFam b).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (k + 1)) := fun b ↦ by
    cases b <;> dsimp only [sineSumFam] <;>
      exact TauCeti.isZero_singularCohomology_of_contractibleSpace _ _ _ _
        (Nat.succ_ne_zero k)
  have hsigma : Limits.IsZero ((TopCat.of (Σ b : Bool, sineSumFam b)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (k + 1)) := by
    rw [Limits.IsZero.iff_id_eq_zero]
    refine hfan.hom_ext fun ⟨b⟩ ↦ ?_
    rw [Category.id_comp, Limits.zero_comp]; exact (hcomp b).eq_of_tgt _ _
  exact (hsigma.of_iso (asIso (TopCat.singularCohomologyMap sineSumInclusion (k + 1)))).of_iso
    (TopCat.compactSupportCohomologyIsoOfCompactSpace (k + 1))

/-- For the closed topologist's sine curve `S`, `dim_ℚ H^0_c(S; ℚ) = 2`. -/
theorem finrank_compactSupportCohomology_topologistsSineCurve_zero :
    Module.finrank ℚ ((TopCat.of ↥topologistsSineCurve).compactSupportCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 0) = 2 := by
  have : IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
      (M := ModuleCat.of ℚ ℚ) sineSumInclusion 0) :=
    isIso_singularCohomologyMap_sineSumInclusion 0
  have hfan := TauCeti.isLimitFanSingularCohomology sineSumFam (ModuleCat.{0} ℚ)
    (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 0
  let Z : Bool → ModuleCat.{0} ℚ := fun b ↦
    (sineSumFam b).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 0
  let isoPi := hfan.conePointUniqueUpToIso (ModuleCat.productConeIsLimit Z)
  have hZ : ∀ b : Bool, Module.finrank ℚ (Z b) = 1 := by
    rintro (_ | _)
    · change Module.finrank ℚ ((TopCat.of ↥sineSegment).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 0) = 1
      rw [TopCat.finrank_singularCohomology,
        ModuleCat.finrank_singularHomology_of_contractibleSpace]
      simp
    · change Module.finrank ℚ ((TopCat.of ↥sineGraph).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 0) = 1
      rw [TopCat.finrank_singularCohomology,
        ModuleCat.finrank_singularHomology_of_contractibleSpace]
      simp
  have hfin : ∀ b : Bool, Module.Finite ℚ (Z b) :=
    fun b ↦ Module.finite_of_finrank_pos (by rw [hZ b]; norm_num)
  calc Module.finrank ℚ ((TopCat.of ↥topologistsSineCurve).compactSupportCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 0)
      = Module.finrank ℚ ((TopCat.of ↥topologistsSineCurve).singularCohomology
          (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 0) :=
        (TopCat.compactSupportCohomologyIsoOfCompactSpace 0).toLinearEquiv.finrank_eq
    _ = Module.finrank ℚ ((TopCat.of (Σ b : Bool, sineSumFam b)).singularCohomology
          (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 0) :=
        (asIso (TopCat.singularCohomologyMap sineSumInclusion 0)).toLinearEquiv.finrank_eq
    _ = Module.finrank ℚ (∀ b : Bool, Z b) := isoPi.toLinearEquiv.finrank_eq
    _ = ∑ b : Bool, Module.finrank ℚ (Z b) := Module.finrank_pi_fintype ℚ
    _ = 2 := by simp [hZ]

/-- In positive degrees `k + 1`, `H^{k+1}_c(Z; ℚ) = 0` for the closed vertical segment `Z`. -/
theorem isZero_compactSupportCohomology_sineSegment_succ (k : ℕ) :
    Limits.IsZero ((TopCat.of ↥sineSegment).compactSupportCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (k + 1)) := by
  have : CompactSpace ↥sineSegment := isCompact_iff_compactSpace.mp isClosed_sineSegment.isCompact
  exact (TauCeti.isZero_singularCohomology_of_contractibleSpace (ModuleCat.of ℚ ℚ) ℚ
    (ModuleCat.of ℚ ℚ) (TopCat.of ↥sineSegment) (Nat.succ_ne_zero k)).of_iso
    (TopCat.compactSupportCohomologyIsoOfCompactSpace (k + 1))

/-- For the closed vertical segment `Z`, `dim_ℚ H^0_c(Z; ℚ) = 1`. -/
theorem finrank_compactSupportCohomology_sineSegment_zero :
    Module.finrank ℚ ((TopCat.of ↥sineSegment).compactSupportCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 0) = 1 := by
  have : CompactSpace ↥sineSegment := isCompact_iff_compactSpace.mp isClosed_sineSegment.isCompact
  rw [(TopCat.compactSupportCohomologyIsoOfCompactSpace 0).toLinearEquiv.finrank_eq,
    TopCat.finrank_singularCohomology, ModuleCat.finrank_singularHomology_of_contractibleSpace]
  simp

private lemma isIso_singularCohomologyMap_of_contractible {A B : TopCat.{0}}
    [ContractibleSpace A] [ContractibleSpace B] (f : A ⟶ B) (n : ℕ) :
    IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
      (M := ModuleCat.of ℚ ℚ) f n) := by
  obtain ⟨a₀, ⟨HA⟩⟩ := id_nullhomotopic A
  obtain ⟨b₀, ⟨HB⟩⟩ := id_nullhomotopic B
  let g : B ⟶ A := TopCat.ofHom (ContinuousMap.const B a₀)
  have h1 : (f ≫ g).hom.Homotopic (ContinuousMap.id A) := ⟨HA.symm⟩
  have h2 : (g ≫ f).hom.Homotopic (ContinuousMap.id B) :=
    ⟨(HB.comp (.refl (ContinuousMap.const B (f a₀)))).trans HB.symm⟩
  exact TopCat.isIso_singularCohomologyMap f g h1.some h2.some _ _ _ n

private lemma isZero_compactSupportCohomology_Ioc (k : ℕ) :
    Limits.IsZero ((TopCat.of (Set.Ioc (0 : ℝ) 1)).compactSupportCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k) := by
  classical
  let V : TopCat.{0} := TopCat.of (Set.Ioc (0 : ℝ) 1)
  have : ContractibleSpace (Set.Ioc (0 : ℝ) 1) :=
    (convex_Ioc (0 : ℝ) 1).contractibleSpace ⟨1, zero_lt_one, le_rfl⟩
  have hzero : ∀ x : V.compactSupportCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k,
      x = 0 := by
    intro x
    obtain ⟨K, -, y, rfl⟩ := TopCat.exists_compactSupportCohomologyι_eq x ⊥
    let S_K : Set ℝ := Subtype.val '' (K : Set V)
    have hK_img : IsCompact S_K := K.isCompact.image continuous_subtype_val
    let a : ℝ := if hne : S_K.Nonempty then min (sInf S_K / 2) (1 / 2) else 1 / 2
    have ha_pos : 0 < a := by
      dsimp only [a]; split_ifs with hne
      · obtain ⟨p, hp, hmem⟩ := hK_img.sInf_mem hne
        exact lt_min (by linarith [p.2.1, hmem.symm]) (by norm_num)
      · norm_num
    have ha_le : a ≤ 1 / 2 := by dsimp only [a]; split_ifs <;> [exact min_le_right _ _; norm_num]
    have ha_lt_K : ∀ p ∈ (K : Set V), a < p.1 := fun p hp ↦ by
      have hne : S_K.Nonempty := ⟨p.1, p, hp, rfl⟩
      obtain ⟨q, _, hqm⟩ := hK_img.sInf_mem hne
      have hle : sInf S_K ≤ p.1 := csInf_le hK_img.bddBelow ⟨p, hp, rfl⟩
      dsimp only [a]; rw [dite_eq_left hne]
      exact (min_le_left _ _).trans_lt (by linarith [q.2.1, hqm.symm])
    let LaSet : Set V := Subtype.val ⁻¹' Set.Icc a 1
    have hLa_compact : IsCompact LaSet := by
      let f_inv : Set.Icc a 1 → V := fun t ↦ ⟨t.1, ha_pos.trans_le t.2.1, t.2.2⟩
      have hrange : LaSet = Set.range f_inv := by
        ext p; simp only [LaSet, Set.mem_preimage, Set.mem_Icc, Set.mem_range, f_inv]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨p.1, h1, h2⟩, rfl⟩, fun ⟨t, ht⟩ ↦ ht ▸ t.2⟩
      rw [hrange]
      exact isCompact_range (Continuous.subtype_mk continuous_subtype_val _)
    let L : Compacts V := ⟨LaSet, hLa_compact⟩
    have hKL : K ≤ L := fun p hp ↦ ⟨(ha_lt_K p hp).le, p.2.2⟩
    let P_a := TopPair.ofSubset (L : Set V)ᶜ
    let Q := TopPair.ofSubset (Set.univ : Set V)
    let e_a : P_a.snd ≃ₜ Set.Ioo 0 a :=
      { toFun := fun p ↦ ⟨p.1.1, p.1.2.1, lt_of_not_ge fun hge ↦ p.2 ⟨hge, p.1.2.2⟩⟩
        invFun := fun t ↦ ⟨⟨t.1, t.2.1, t.2.2.le.trans (ha_le.trans (by norm_num))⟩,
          fun hmem ↦ not_lt_of_ge hmem.1 t.2.2⟩
        left_inv _ := rfl
        right_inv _ := rfl
        continuous_toFun := Continuous.subtype_mk
          (continuous_subtype_val.comp continuous_subtype_val) _
        continuous_invFun := Continuous.subtype_mk
          (Continuous.subtype_mk continuous_subtype_val _) _ }
    have : ContractibleSpace (Set.Ioo 0 a) :=
      (convex_Ioo 0 a).contractibleSpace ⟨a / 2, by linarith, by linarith⟩
    have : ContractibleSpace P_a.snd := e_a.contractibleSpace
    have : ContractibleSpace Q.snd := (Homeomorph.Set.univ V).contractibleSpace
    have hmaps : Set.MapsTo (𝟙 V) (L : Set V)ᶜ Set.univ := fun _ _ ↦ Set.mem_univ _
    let f : P_a ⟶ Q := TopPair.ofSubsetMap (𝟙 V) hmaps
    have hfst : ∀ n, IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
        (M := ModuleCat.of ℚ ℚ) (TopPair.Hom.fst f) n) := fun n ↦ by
      dsimp only [f]
      rw [TopPair.ofSubsetMap_fst]
      change IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
        (M := ModuleCat.of ℚ ℚ) (𝟙 V) n)
      rw [TopCat.singularCohomologyMap_id]
      infer_instance
    have hsnd : ∀ n, IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
        (M := ModuleCat.of ℚ ℚ) (TopPair.Hom.snd f) n) := fun n ↦
      isIso_singularCohomologyMap_of_contractible (TopPair.Hom.snd f) n
    have hQ_iso : IsIso Q.map := ⟨TopCat.ofHom ⟨fun x ↦ ⟨x, Set.mem_univ x⟩, by fun_prop⟩,
      TopCat.ext fun _ ↦ rfl, TopCat.ext fun _ ↦ rfl⟩
    have : IsIso (TopPair.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
        (M := ModuleCat.of ℚ ℚ) f k) :=
      TopPair.isIso_singularCohomologyMap_of_forall_isIso f hfst hsnd k
    have hsub_P :
        Subsingleton (P_a.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k) :=
      ModuleCat.isZero_iff_subsingleton.mp
        ((isZero_singularCohomology_of_isIso_map Q hQ_iso k).of_iso
          (asIso (TopPair.singularCohomologyMap f k)).symm)
    rw [← TopCat.singularCohomologyMap_comp_compactSupportCohomologyι_apply k hKL]
    have hval0 : TopPair.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
        (M := ModuleCat.of ℚ ℚ) (TopPair.ofSubsetMap (𝟙 V)
          (TopCat.mapsTo_id_compl_compacts hKL)) k y = 0 := Subsingleton.elim _ _
    rw [hval0, map_zero]
  have : Subsingleton (V.compactSupportCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k) :=
    ⟨fun a b ↦ (hzero a).trans (hzero b).symm⟩
  exact ModuleCat.isZero_of_subsingleton _

private lemma compactSupportCohomologyMap_eq_id {X : TopCat.{0}} {f : X ⟶ X}
    (hf : IsProperMap f) (h : f = 𝟙 X) (k : ℕ) :
    TopCat.compactSupportCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
      (M := ModuleCat.of ℚ ℚ) f hf k = 𝟙 _ := by
  subst h
  simp

/-- For the open oscillating graph `U = S ∖ Z`, `H^k_c(U; ℚ) = 0` in every degree `k : ℕ`. -/
theorem isZero_compactSupportCohomology_sineGraph (k : ℕ) :
    Limits.IsZero ((TopCat.of ↥sineGraph).compactSupportCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k) := by
  let f : TopCat.of ↥sineGraph ⟶ TopCat.of (Set.Ioc (0 : ℝ) 1) :=
    TopCat.ofHom ⟨sineGraphHomeomorph, sineGraphHomeomorph.continuous⟩
  let g : TopCat.of (Set.Ioc (0 : ℝ) 1) ⟶ TopCat.of ↥sineGraph :=
    TopCat.ofHom ⟨sineGraphHomeomorph.symm, sineGraphHomeomorph.symm.continuous⟩
  have hf : IsProperMap f := by dsimp only [f]; exact sineGraphHomeomorph.isProperMap
  have hg : IsProperMap g := by dsimp only [g]; exact sineGraphHomeomorph.symm.isProperMap
  have hiso : IsIso (TopCat.compactSupportCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
      (M := ModuleCat.of ℚ ℚ) f hf k) := by
    refine ⟨TopCat.compactSupportCohomologyMap g hg k, ?_, ?_⟩
    · have hgf : g ≫ f = 𝟙 _ :=
        TopCat.ext fun x ↦ sineGraphHomeomorph.apply_symm_apply x
      rw [← TopCat.compactSupportCohomologyMap_comp]
      exact compactSupportCohomologyMap_eq_id _ hgf k
    · have hfg : f ≫ g = 𝟙 _ :=
        TopCat.ext fun x ↦ sineGraphHomeomorph.symm_apply_apply x
      rw [← TopCat.compactSupportCohomologyMap_comp]
      exact compactSupportCohomologyMap_eq_id _ hfg k
  have := hiso
  exact (isZero_compactSupportCohomology_Ioc k).of_iso
    (asIso (TopCat.compactSupportCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
      (M := ModuleCat.of ℚ ℚ) f hf k)).symm

theorem finiteTame_topologistsSineCurve : FiniteTame (TopCat.of ↥topologistsSineCurve) :=
  finiteTame_of_finrank_zero (by norm_num)
    finrank_compactSupportCohomology_topologistsSineCurve_zero
    isZero_compactSupportCohomology_topologistsSineCurve_succ

theorem finiteTame_sineSegment : FiniteTame (TopCat.of ↥sineSegment) :=
  finiteTame_of_finrank_zero (by norm_num) finrank_compactSupportCohomology_sineSegment_zero
    isZero_compactSupportCohomology_sineSegment_succ

theorem finiteTame_sineGraph : FiniteTame (TopCat.of ↥sineGraph) :=
  ⟨fun k ↦ by
    have : Subsingleton ((TopCat.of ↥sineGraph).compactSupportCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k) :=
      ModuleCat.isZero_iff_subsingleton.mp (isZero_compactSupportCohomology_sineGraph k)
    infer_instance,
   Filter.eventually_atTop.2 ⟨0, fun k _ ↦ isZero_compactSupportCohomology_sineGraph k⟩⟩

theorem chiC_topologistsSineCurve : chiC (TopCat.of ↥topologistsSineCurve) = 2 := by
  rw [chiC_eq_finrank_zero isZero_compactSupportCohomology_topologistsSineCurve_succ,
    finrank_compactSupportCohomology_topologistsSineCurve_zero]; rfl

theorem chiC_sineSegment : chiC (TopCat.of ↥sineSegment) = 1 := by
  rw [chiC_eq_finrank_zero isZero_compactSupportCohomology_sineSegment_succ,
    finrank_compactSupportCohomology_sineSegment_zero]; rfl

theorem chiC_sineGraph : chiC (TopCat.of ↥sineGraph) = 0 := by
  rw [chiC_eq_finrank_zero fun k ↦ isZero_compactSupportCohomology_sineGraph (k + 1)]
  have : Subsingleton ((TopCat.of ↥sineGraph).compactSupportCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 0) :=
    ModuleCat.isZero_iff_subsingleton.mp (isZero_compactSupportCohomology_sineGraph 0)
  simp [Module.finrank_zero_of_subsingleton]

/-- Closed-open additivity fails for singular cohomology with compact supports on the compact
Hausdorff closed topologist's sine curve `S = Z ∪ U`: `χ_c(S) = 2 ≠ 1 + 0 = χ_c(Z) + χ_c(U)`. -/
theorem chiC_topologistsSineCurve_ne_add :
    chiC (TopCat.of ↥topologistsSineCurve) ≠
      chiC (TopCat.of ↥sineSegment) + chiC (TopCat.of ↥sineGraph) := by
  rw [chiC_topologistsSineCurve, chiC_sineSegment, chiC_sineGraph]; decide

/-! ### 3. Index discrepancy in the Euler product factorization of `(1 - t)⁻¹` (L604 / L612) -/

open scoped PowerSeries.WithPiTopology

private lemma one_sub_pow_mul_inv_eq {m : ℕ} (hm : m ≠ 0) :
    (1 - (PowerSeries.X : PowerSeries ℚ) ^ (2 * m)) *
        (1 - (PowerSeries.X : PowerSeries ℚ) ^ m)⁻¹ =
      1 + (PowerSeries.X : PowerSeries ℚ) ^ m := by
  have hcc : PowerSeries.constantCoeff (1 - (PowerSeries.X : PowerSeries ℚ) ^ m) ≠ 0 := by
    simp [hm]
  exact ((PowerSeries.eq_mul_inv_iff_mul_eq hcc).mpr (by ring)).symm

private lemma multipliable_one_add_X_pow_two_pow (c : ℕ) :
    Multipliable fun k : ℕ ↦ 1 + (PowerSeries.X : PowerSeries ℚ) ^ (2 ^ (k + c)) := by
  refine PowerSeries.WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top _ ?_
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n ↦ Filter.eventually_atTop.mpr ⟨n, ?_⟩
  intro m hm
  rw [PowerSeries.order_X_pow]
  norm_cast
  exact hm.trans_lt ((Nat.lt_pow_self (by norm_num)).trans_le
    (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right m c)))

private lemma coeff_one_prod_finset_one_add {s : Finset ℕ} :
    PowerSeries.coeff 1 (∏ k ∈ s, (1 + (PowerSeries.X : PowerSeries ℚ) ^ (2 ^ (k + 1)))) = 0 := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, add_mul, one_mul, map_add, ih, zero_add]
    have hpow : 2 ≤ 2 ^ (a + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos a)
    rw [PowerSeries.coeff_mul, Finset.sum_eq_zero]
    intro ⟨i, j⟩ hij
    rw [Finset.mem_antidiagonal] at hij
    have hi : i < 2 ^ (a + 1) := by omega
    simp [PowerSeries.coeff_X_pow, hi.ne]

/-- Indexing the binary Euler product factorization of `(1 - t)⁻¹` from `k ≥ 1` rather than `k ≥ 0`
gives a power series with `t¹`-coefficient `0 ≠ 1`. -/
theorem prod_k_ge_1_ne_one_div_one_sub_t :
    (∏' k : ℕ, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (2 ^ (k + 2))) *
        (1 - (PowerSeries.X : PowerSeries ℚ) ^ (2 ^ (k + 1)))⁻¹) ≠
      (1 - (PowerSeries.X : PowerSeries ℚ))⁻¹ := by
  let f : ℕ → PowerSeries ℚ := fun k ↦
    (1 - (PowerSeries.X : PowerSeries ℚ) ^ (2 ^ (k + 2))) *
      (1 - (PowerSeries.X : PowerSeries ℚ) ^ (2 ^ (k + 1)))⁻¹
  have hf : ∀ k, f k = 1 + (PowerSeries.X : PowerSeries ℚ) ^ (2 ^ (k + 1)) := fun k ↦ by
    simpa [f, pow_succ, mul_comm 2] using one_sub_pow_mul_inv_eq (pow_ne_zero (k + 1) two_ne_zero)
  have hmult : Multipliable f :=
    (multipliable_one_add_X_pow_two_pow 1).congr fun k ↦ (hf k).symm
  have hcoeff_tend := (PowerSeries.WithPiTopology.continuous_coeff ℚ 1).tendsto _ |>.comp
    hmult.hasProd.tendsto_prod_nat
  have hlim : PowerSeries.coeff 1 (∏' k : ℕ, f k) = 0 :=
    tendsto_nhds_unique hcoeff_tend (tendsto_const_nhds.congr fun n ↦ by
      simp only [Function.comp_apply, hf, coeff_one_prod_finset_one_add])
  intro heq
  have h1 : PowerSeries.coeff 1 (∏' k : ℕ, f k) =
      PowerSeries.coeff 1 (1 - (PowerSeries.X : PowerSeries ℚ))⁻¹ := congrArg _ heq
  have hinv : PowerSeries.coeff 1 (1 - (PowerSeries.X : PowerSeries ℚ))⁻¹ = 1 := by
    have hmul : (1 - (PowerSeries.X : PowerSeries ℚ)) *
        (1 - (PowerSeries.X : PowerSeries ℚ))⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp)
    have hc0 : PowerSeries.coeff 0 (1 - (PowerSeries.X : PowerSeries ℚ))⁻¹ = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv]; simp
    have hc1 := congrArg (PowerSeries.coeff 1) hmul
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one] at hc1
    have hxmul : PowerSeries.coeff 1
        ((PowerSeries.X : PowerSeries ℚ) * (1 - (PowerSeries.X : PowerSeries ℚ))⁻¹) =
        PowerSeries.coeff 0 (1 - (PowerSeries.X : PowerSeries ℚ))⁻¹ := by
      have h := PowerSeries.coeff_X_pow_mul (p := (1 - (PowerSeries.X : PowerSeries ℚ))⁻¹) 1 0
      simp only [zero_add, pow_one] at h
      exact h
    rw [hxmul, hc0] at hc1
    simp only [Nat.one_ne_zero, ↓reduceIte] at hc1
    linarith
  rw [hlim, hinv] at h1
  norm_num at h1

/-- Indexing the binary Euler product factorization of `(1 - t)⁻¹` from `k ≥ 0` gives
`(1 - t)⁻¹`. -/
theorem prod_k_ge_0_eq_one_div_one_sub_t :
    (∏' k : ℕ, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (2 ^ (k + 1))) *
        (1 - (PowerSeries.X : PowerSeries ℚ) ^ (2 ^ k))⁻¹) =
      (1 - (PowerSeries.X : PowerSeries ℚ))⁻¹ := by
  let f : ℕ → PowerSeries ℚ := fun k ↦
    (1 - (PowerSeries.X : PowerSeries ℚ) ^ (2 ^ (k + 1))) *
      (1 - (PowerSeries.X : PowerSeries ℚ) ^ (2 ^ k))⁻¹
  have hf : ∀ k, f k = 1 + (PowerSeries.X : PowerSeries ℚ) ^ (2 ^ k) := fun k ↦ by
    simpa [f, pow_succ, mul_comm 2] using one_sub_pow_mul_inv_eq (pow_ne_zero k two_ne_zero)
  have hmult : Multipliable f :=
    (multipliable_one_add_X_pow_two_pow 0).congr fun k ↦ (hf k).symm
  rw [eq_comm, PowerSeries.inv_eq_iff_mul_eq_one (by simp)]
  have hmul_tend : Filter.Tendsto
      (fun N : ℕ ↦ (1 - (PowerSeries.X : PowerSeries ℚ)) * ∏ k ∈ Finset.range N, f k)
      Filter.atTop (𝓝 ((1 - (PowerSeries.X : PowerSeries ℚ)) * ∏' k : ℕ, f k)) :=
    (continuous_const.mul continuous_id).tendsto _ |>.comp hmult.hasProd.tendsto_prod_nat
  have hfinite : ∀ N : ℕ,
      (1 - (PowerSeries.X : PowerSeries ℚ)) * ∏ k ∈ Finset.range N, f k =
        1 - (PowerSeries.X : PowerSeries ℚ) ^ (2 ^ N) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.prod_range_succ, ← mul_assoc, ih, hf N]; ring
  have hrhs : Filter.Tendsto
      (fun N : ℕ ↦ 1 - (PowerSeries.X : PowerSeries ℚ) ^ (2 ^ N)) Filter.atTop (𝓝 1) := by
    rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
    intro d
    refine tendsto_atTop_of_eventually_const fun N (hN : d + 1 ≤ N) ↦ ?_
    have hlt : d < 2 ^ N :=
      (Nat.lt_succ_self d).trans_le (hN.trans (Nat.lt_pow_self (by norm_num) (n := N)).le)
    simp [PowerSeries.coeff_X_pow, hlt.ne]
  have hprod_mul : (1 - (PowerSeries.X : PowerSeries ℚ)) * ∏' k : ℕ, f k = 1 :=
    tendsto_nhds_unique hmul_tend (hrhs.congr fun N ↦ (hfinite N).symm)
  dsimp only [f] at hprod_mul
  rw [mul_comm]
  exact hprod_mul

end Papers.arxiv_2011_05572
