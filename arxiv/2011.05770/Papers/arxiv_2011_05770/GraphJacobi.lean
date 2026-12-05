module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nir Avni, Jonathan Breuer, Gil Kalai, Barry
   Simon, "Periodic Boundary Conditions for Periodic Jacobi Matrices on Trees",
   arXiv:2011.05770v1, https://arxiv.org/abs/2011.05770. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2011_05770.Basic
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.BorelCalculus.DiagonalMeasure
import TauCeti.Analysis.Matrix.SpectralMeasure.Basic

/-!
# Covering Maps and General Graph Jacobi Operators

Develops covering morphisms of Serre graphs and self-adjoint Jacobi operators on `ℓ²` over
bounded-degree Serre graphs, together with their vertex spectral measures and finite-graph
eigenvalue counting measures, supporting Section 1 of `arXiv:2011.05770v1`:

* `starMap`, `IsCovering`, `IsLeafless`, `geomEdgeMap`, `isCovering_coverOfPermHom`: covering
  morphisms of Serre graphs (local bijections on outgoing dart stars), induced geometric-edge maps,
  and preservation of leaflessness.
* `GraphJacobiParams`, `GraphJacobiParams.pullback`, `graphDiagOp`, `graphAdjOp`, `graphJacobiOp`,
  `graphJacobiOp_isSelfAdjoint`, `graphSpectralMeasureAt`,
  `graphSpectralMeasureAt_compl_Icc_eq_zero`, `integral_pow_graphSpectralMeasureAt`: bounded
  self-adjoint Jacobi operators on `ℓ²(Γ'.V, ℂ)` for locally finite, uniformly bounded-degree
  Serre graphs, their compactly supported vertex spectral measures, and moment formulas.
* `graphJacobiMatrix`, `graphJacobiMatrix_isHermitian`, `graphL2EquivEuclideanSpace`,
  `graphL2EquivEuclideanSpace_graphJacobiOp`, `graphL2EquivEuclideanSpace_graphJacobiOp_pow`,
  `graphEigenvalueCountingMeasure`, `integral_pow_graphEigenvalueCountingMeasure`: finite-graph
  Hermitian matrix representations, unitary identification with `graphJacobiOp`, and trace-moment
  formulas for the normalized eigenvalue counting measure.

## Source correspondence

* Section 1: `IsCovering`, `IsLeafless`, `GraphJacobiParams`, `graphJacobiOp`,
  `graphSpectralMeasureAt`, `graphJacobiMatrix`, `graphEigenvalueCountingMeasure`.

## Formalization notes

None in the definitions and results below.
-/

public section

open MeasureTheory Filter Topology TauCeti
open scoped ENNReal InnerProduct InnerProductSpace lp Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2011_05770

section CoveringMapsAndLeaflessness

/-- Induced map on outgoing dart stars at vertex `x` for a Serre graph morphism `f`. -/
@[expose] def starMap {Γ' Γ : SerreGraph} (f : Γ'.Hom Γ) (x : Γ'.V) :
    {d : Γ'.E // Γ'.src d = x} → {e : Γ.E // Γ.src e = f.mapV x} :=
  fun d ↦ ⟨f.mapE d.1, (f.map_src d.1).trans (congrArg f.mapV d.2)⟩

/-- The underlying edge of `starMap f x d` is `f.mapE d.1`. -/
@[simp] theorem starMap_val {Γ' Γ : SerreGraph} (f : Γ'.Hom Γ) (x : Γ'.V)
    (d : {d : Γ'.E // Γ'.src d = x}) :
    (starMap f x d).1 = f.mapE d.1 := rfl

/-- A Serre graph morphism is a covering map when it induces a bijection on the outgoing dart star
at every vertex. -/
def IsCovering {Γ' Γ : SerreGraph} (f : Γ'.Hom Γ) : Prop :=
  ∀ x : Γ'.V, Function.Bijective (starMap f x)

/-- Characterization of `IsCovering`. -/
theorem isCovering_iff {Γ' Γ : SerreGraph} (f : Γ'.Hom Γ) :
    IsCovering f ↔ ∀ x : Γ'.V, Function.Bijective (starMap f x) := Iff.rfl

/-- Every covering morphism is locally injective. -/
theorem IsCovering.isLocallyInjective {Γ' Γ : SerreGraph} {f : Γ'.Hom Γ} (hf : IsCovering f) :
    IsLocallyInjective f := by
  rw [isLocallyInjective_iff]
  intro d₁ d₂ hsrc hmap
  have heq : starMap f (Γ'.src d₁) ⟨d₁, rfl⟩ = starMap f (Γ'.src d₁) ⟨d₂, hsrc.symm⟩ :=
    Subtype.ext hmap
  exact congrArg Subtype.val ((hf (Γ'.src d₁)).1 heq)

/-- Covering morphisms pull back local finiteness of outgoing dart stars. -/
theorem IsCovering.finite_star {Γ' Γ : SerreGraph} {f : Γ'.Hom Γ} (hf : IsCovering f)
    (hfin : ∀ u : Γ.V, Finite {e : Γ.E // Γ.src e = u}) (x : Γ'.V) :
    Finite {d : Γ'.E // Γ'.src d = x} := by
  have _ := hfin (f.mapV x)
  exact Finite.of_equiv _ (Equiv.ofBijective (starMap f x) (hf x)).symm

/-- Covering morphisms preserve outgoing vertex degrees. -/
theorem IsCovering.natCard_star_eq {Γ' Γ : SerreGraph} {f : Γ'.Hom Γ} (hf : IsCovering f)
    (x : Γ'.V) :
    Nat.card {d : Γ'.E // Γ'.src d = x} = Nat.card {e : Γ.E // Γ.src e = f.mapV x} :=
  Nat.card_congr (Equiv.ofBijective (starMap f x) (hf x))

/-- A Serre graph is leafless when every vertex has finite outgoing degree at least `2`. -/
def IsLeafless (Γ : SerreGraph) : Prop :=
  ∀ v : Γ.V, 2 ≤ Nat.card {e : Γ.E // Γ.src e = v}

/-- Characterization of `IsLeafless`. -/
theorem isLeafless_iff (Γ : SerreGraph) :
    IsLeafless Γ ↔ ∀ v : Γ.V, 2 ≤ Nat.card {e : Γ.E // Γ.src e = v} := Iff.rfl

/-- Characterization of `IsLeafless` on a finite-edge Serre graph via `Fintype.card`. -/
theorem isLeafless_iff_fintype (Γ : SerreGraph) [Fintype Γ.E] [DecidableEq Γ.V] :
    IsLeafless Γ ↔ ∀ v : Γ.V, 2 ≤ Fintype.card {e : Γ.E // Γ.src e = v} := by
  simp only [isLeafless_iff, Nat.card_eq_fintype_card]

/-- Covering morphisms lift leaflessness from the base graph to the cover. -/
theorem IsCovering.isLeafless {Γ' Γ : SerreGraph} {f : Γ'.Hom Γ} (hf : IsCovering f)
    (hΓ : IsLeafless Γ) : IsLeafless Γ' := fun x ↦ by
  rw [hf.natCard_star_eq x]
  exact hΓ (f.mapV x)

/-- Map on undirected geometric edges induced by a Serre graph morphism. -/
@[expose] def geomEdgeMap {Γ' Γ : SerreGraph} (f : Γ'.Hom Γ) : Γ'.GeomEdge → Γ.GeomEdge :=
  SerreGraph.GeomEdge.lift Γ' (fun e ↦ Γ.toGeomEdge (f.mapE e)) fun e ↦ by
    rw [f.map_rev, Γ.toGeomEdge_rev]

/-- Action of `geomEdgeMap f` on the equivalence class `Γ'.toGeomEdge e`. -/
@[simp] theorem geomEdgeMap_toGeomEdge {Γ' Γ : SerreGraph} (f : Γ'.Hom Γ) (e : Γ'.E) :
    geomEdgeMap f (Γ'.toGeomEdge e) = Γ.toGeomEdge (f.mapE e) :=
  SerreGraph.GeomEdge.lift_toGeomEdge Γ' _ _ e

/-- `coverOfPermHom ℓ σ` is a covering morphism onto the `ℓ`-petal rose. -/
theorem isCovering_coverOfPermHom {V : Type*} (ℓ : ℕ) (σ : Fin ℓ → Equiv.Perm V) :
    IsCovering (coverOfPermHom ℓ σ) := by
  intro v
  refine ⟨fun d₁ d₂ h ↦ ?_, fun e ↦ ?_⟩
  · apply Subtype.ext
    have hs : d₁.1.1 = d₂.1.1 := by
      have h1 : (coverOfPerm ℓ σ).src d₁.1 = v := d₁.2
      have h2 : (coverOfPerm ℓ σ).src d₂.1 = v := d₂.2
      rw [coverOfPerm_src] at h1 h2
      exact h1.trans h2.symm
    have hm : d₁.1.2 = d₂.1.2 := by
      have h' : (coverOfPermHom ℓ σ).mapE d₁.1 = (coverOfPermHom ℓ σ).mapE d₂.1 :=
        congrArg Subtype.val h
      rw [coverOfPermHom_mapE, coverOfPermHom_mapE] at h'
      exact h'
    exact Prod.ext hs hm
  · exact ⟨⟨(v, e.1), by rw [coverOfPerm_src]⟩, Subtype.ext rfl⟩

end CoveringMapsAndLeaflessness

section GraphJacobiOperators

/-- Jacobi parameters `(b, a)` on a Serre graph `Γ`: real diagonal potential `b` on vertices and
strictly positive edge weights `a` on undirected geometric edges. -/
@[ext] structure GraphJacobiParams (Γ : SerreGraph) where
  /-- On-site potential `b` on vertices. -/
  b : Γ.V → ℝ
  /-- Strictly positive hopping weight `a` on geometric edges. -/
  a : Γ.GeomEdge → ℝ
  /-- Positivity of edge weights. -/
  ha : ∀ e : Γ.GeomEdge, 0 < a e

/-- Pullback of `GraphJacobiParams` along a Serre graph morphism `Ξ : Γ'.Hom Γ`. -/
@[expose] def GraphJacobiParams.pullback {Γ' Γ : SerreGraph} (Ξ : Γ'.Hom Γ)
    (J : GraphJacobiParams Γ) : GraphJacobiParams Γ' where
  b v := J.b (Ξ.mapV v)
  a e := J.a (geomEdgeMap Ξ e)
  ha e := J.ha (geomEdgeMap Ξ e)

/-- Vertex potential of `J.pullback Ξ` at `v`. -/
@[simp] theorem GraphJacobiParams.pullback_b {Γ' Γ : SerreGraph} (Ξ : Γ'.Hom Γ)
    (J : GraphJacobiParams Γ) (v : Γ'.V) :
    (J.pullback Ξ).b v = J.b (Ξ.mapV v) := rfl

/-- Edge weight of `J.pullback Ξ` at geometric edge `e`. -/
@[simp] theorem GraphJacobiParams.pullback_a {Γ' Γ : SerreGraph} (Ξ : Γ'.Hom Γ)
    (J : GraphJacobiParams Γ) (e : Γ'.GeomEdge) :
    (J.pullback Ξ).a e = J.a (geomEdgeMap Ξ e) := rfl

/-- On a finite-edge graph `Γ`, any covering pullback has uniformly bounded outgoing degree. -/
theorem IsCovering.bdd_star {Γ' Γ : SerreGraph} [Finite Γ.E] {f : Γ'.Hom Γ}
    (hf : IsCovering f) :
    ∃ D : ℕ, ∀ x : Γ'.V, Nat.card {d : Γ'.E // Γ'.src d = x} ≤ D := by
  have _ := Fintype.ofFinite Γ.E
  classical
  refine ⟨Fintype.card Γ.E, fun x ↦ ?_⟩
  rw [hf.natCard_star_eq x, Nat.card_eq_fintype_card]
  exact Fintype.card_subtype_le _

/-- On a finite-vertex base graph `Γ`, the pulled-back vertex potential `|(J.pullback Ξ).b v|` is
bounded above. -/
theorem GraphJacobiParams.pullback_bddAbove_b {Γ' Γ : SerreGraph} [Finite Γ.V]
    (Ξ : Γ'.Hom Γ) (J : GraphJacobiParams Γ) :
    BddAbove (Set.range (fun v ↦ |(J.pullback Ξ).b v|)) := by
  have _ := Fintype.ofFinite Γ.V
  refine ⟨∑ u : Γ.V, |J.b u|, ?_⟩
  rintro _ ⟨v, rfl⟩
  simp only [GraphJacobiParams.pullback_b]
  exact Finset.single_le_sum (fun u _ ↦ abs_nonneg (J.b u)) (Finset.mem_univ (Ξ.mapV v))

/-- On a finite-edge base graph `Γ`, the pulled-back edge weights `(J.pullback Ξ).a` are bounded
above. -/
theorem GraphJacobiParams.pullback_bddAbove_a {Γ' Γ : SerreGraph} [Finite Γ.E]
    (Ξ : Γ'.Hom Γ) (J : GraphJacobiParams Γ) :
    BddAbove (Set.range (J.pullback Ξ).a) := by
  have _ := Fintype.ofFinite Γ.E
  refine ⟨∑ e : Γ.E, J.a (Γ.toGeomEdge e), ?_⟩
  rintro _ ⟨e', rfl⟩
  obtain ⟨d, rfl⟩ := Γ'.toGeomEdge_surjective e'
  rw [GraphJacobiParams.pullback_a, geomEdgeMap_toGeomEdge]
  exact Finset.single_le_sum (fun x _ ↦ (J.ha (Γ.toGeomEdge x)).le) (Finset.mem_univ (Ξ.mapE d))

private lemma lp_norm_sq_eq_tsum_scalar {V : Type*} (f : ℓ²(V, ℂ)) :
    ‖f‖ ^ 2 = ∑' v, ‖f v‖ ^ 2 := by
  simpa [ENNReal.toReal_ofNat, Real.rpow_natCast] using
    lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f

private lemma summable_norm_sq_scalar {V : Type*} (f : ℓ²(V, ℂ)) :
    Summable (fun v ↦ ‖f v‖ ^ 2) := by
  simpa [ENNReal.toReal_ofNat, Real.rpow_natCast] using
    (lp.memℓp f).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)

private lemma summable_norm_sq_src_of_deg {Γ' : SerreGraph} {D : ℕ}
    (hfin : ∀ v : Γ'.V, Finite {e : Γ'.E // Γ'.src e = v})
    (hdeg : ∀ v : Γ'.V, Nat.card {e : Γ'.E // Γ'.src e = v} ≤ D) (f : ℓ²(Γ'.V, ℂ)) :
    Summable (fun e : Γ'.E ↦ ‖f (Γ'.src e)‖ ^ 2) ∧
      ∑' e : Γ'.E, ‖f (Γ'.src e)‖ ^ 2 ≤ (D : ℝ) * ∑' w : Γ'.V, ‖f w‖ ^ 2 := by
  classical
  have hf := summable_norm_sq_scalar f
  have hbound : ∀ s : Finset Γ'.E,
      ∑ e ∈ s, ‖f (Γ'.src e)‖ ^ 2 ≤ (D : ℝ) * ∑' w : Γ'.V, ‖f w‖ ^ 2 := fun s ↦ by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (fun (e : Γ'.E) (he : e ∈ s) ↦ Finset.mem_image_of_mem Γ'.src he)
      (fun (e : Γ'.E) ↦ ‖f (Γ'.src e)‖ ^ 2)
    rw [← hfib]
    calc ∑ w ∈ s.image Γ'.src, ∑ e ∈ s with Γ'.src e = w, ‖f (Γ'.src e)‖ ^ 2
        = ∑ w ∈ s.image Γ'.src, ((s.filter fun e ↦ Γ'.src e = w).card : ℝ) * ‖f w‖ ^ 2 :=
          Finset.sum_congr rfl fun w _ ↦ by
            rw [Finset.sum_congr rfl (fun e he ↦ by rw [(Finset.mem_filter.mp he).2]),
              Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ s.image Γ'.src, (D : ℝ) * ‖f w‖ ^ 2 :=
          Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_right (by
            norm_cast
            have _ := hfin w
            let inj : {e // e ∈ s.filter fun e ↦ Γ'.src e = w} → {e : Γ'.E // Γ'.src e = w} :=
              fun e ↦ ⟨e.1, (Finset.mem_filter.mp e.2).2⟩
            have hinj : Function.Injective inj := fun _ _ hab ↦
              Subtype.ext (congrArg (fun x : {e : Γ'.E // Γ'.src e = w} ↦ x.1) hab)
            have hcard : (s.filter fun e ↦ Γ'.src e = w).card =
                Nat.card {e // e ∈ s.filter fun e ↦ Γ'.src e = w} := by
              rw [Nat.card_eq_fintype_card, Fintype.card_coe]
            rw [hcard]
            exact (Nat.card_le_card_of_injective inj hinj).trans (hdeg w)) (sq_nonneg _)
      _ = (D : ℝ) * ∑ w ∈ s.image Γ'.src, ‖f w‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ (D : ℝ) * ∑' w : Γ'.V, ‖f w‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (hf.sum_le_tsum _ fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg D)
  have hsum : Summable (fun e : Γ'.E ↦ ‖f (Γ'.src e)‖ ^ 2) :=
    summable_of_sum_le (fun _ ↦ sq_nonneg _) hbound
  exact ⟨hsum, hsum.tsum_le_of_sum_le hbound⟩

private lemma summable_norm_sq_tgt_of_deg {Γ' : SerreGraph} {D : ℕ}
    (hfin : ∀ v : Γ'.V, Finite {e : Γ'.E // Γ'.src e = v})
    (hdeg : ∀ v : Γ'.V, Nat.card {e : Γ'.E // Γ'.src e = v} ≤ D) (f : ℓ²(Γ'.V, ℂ)) :
    Summable (fun e : Γ'.E ↦ ‖f (Γ'.tgt e)‖ ^ 2) ∧
      ∑' e : Γ'.E, ‖f (Γ'.tgt e)‖ ^ 2 ≤ (D : ℝ) * ∑' w : Γ'.V, ‖f w‖ ^ 2 := by
  obtain ⟨hs, ht⟩ := summable_norm_sq_src_of_deg hfin hdeg f
  let revEquiv : Γ'.E ≃ Γ'.E := ⟨Γ'.rev, Γ'.rev, Γ'.rev_rev, Γ'.rev_rev⟩
  have hcomp : (fun e : Γ'.E ↦ ‖f (Γ'.tgt e)‖ ^ 2) =
      (fun e : Γ'.E ↦ ‖f (Γ'.src e)‖ ^ 2) ∘ revEquiv := by
    ext e; simp [revEquiv, Γ'.src_rev]
  rw [hcomp]
  exact ⟨revEquiv.summable_iff.2 hs, (revEquiv.tsum_eq (fun e ↦ ‖f (Γ'.src e)‖ ^ 2)).trans_le ht⟩

private def sigmaStarEquiv (Γ' : SerreGraph) :
    (Σ v : Γ'.V, {e : Γ'.E // Γ'.src e = v}) ≃ Γ'.E where
  toFun p := p.2.1
  invFun e := ⟨Γ'.src e, ⟨e, rfl⟩⟩
  left_inv := by rintro ⟨v, ⟨e, rfl⟩⟩; rfl
  right_inv e := rfl

private lemma summable_star_norm_sq {Γ' : SerreGraph} {D : ℕ}
    (hfin : ∀ v : Γ'.V, Finite {e : Γ'.E // Γ'.src e = v})
    (hdeg : ∀ v : Γ'.V, Nat.card {e : Γ'.E // Γ'.src e = v} ≤ D) (f : ℓ²(Γ'.V, ℂ)) :
    Summable (fun v : Γ'.V ↦ ∑' e : {e : Γ'.E // Γ'.src e = v}, ‖f (Γ'.tgt e.1)‖ ^ 2) ∧
      ∑' v : Γ'.V, ∑' e : {e : Γ'.E // Γ'.src e = v}, ‖f (Γ'.tgt e.1)‖ ^ 2 ≤
        (D : ℝ) * ∑' w : Γ'.V, ‖f w‖ ^ 2 := by
  obtain ⟨hs, ht⟩ := summable_norm_sq_tgt_of_deg hfin hdeg f
  have hsig : Summable (fun p : Σ v : Γ'.V, {e : Γ'.E // Γ'.src e = v} ↦
      ‖f (Γ'.tgt p.2.1)‖ ^ 2) := (sigmaStarEquiv Γ').summable_iff.2 hs
  have hsum_v : Summable (fun v : Γ'.V ↦
      ∑' e : {e : Γ'.E // Γ'.src e = v}, ‖f (Γ'.tgt e.1)‖ ^ 2) :=
    (hsig.hasSum.sigma fun v ↦ (hsig.sigma_factor v).hasSum).summable
  have htsum : ∑' v : Γ'.V, ∑' e : {e : Γ'.E // Γ'.src e = v}, ‖f (Γ'.tgt e.1)‖ ^ 2 =
      ∑' e : Γ'.E, ‖f (Γ'.tgt e)‖ ^ 2 := by
    rw [← hsig.tsum_sigma' fun v ↦ hsig.sigma_factor v]
    exact (sigmaStarEquiv Γ').tsum_eq (fun e ↦ ‖f (Γ'.tgt e)‖ ^ 2)
  exact ⟨hsum_v, htsum.symm ▸ ht⟩

/-- Diagonal multiplication operator `f ↦ (v ↦ b v * f v)` on `ℓ²(Γ'.V, ℂ)`. -/
noncomputable def graphDiagOp {Γ' : SerreGraph} (J' : GraphJacobiParams Γ')
    (hb : BddAbove (Set.range (fun v ↦ |J'.b v|))) :
    ℓ²(Γ'.V, ℂ) →L[ℂ] ℓ²(Γ'.V, ℂ) :=
  let B := max hb.some 0
  have hB : ∀ v, |J'.b v| ≤ B := fun v ↦ (hb.some_mem ⟨v, rfl⟩).trans (le_max_left _ _)
  have hpt : ∀ (f : ℓ²(Γ'.V, ℂ)) (v : Γ'.V), ‖(J'.b v : ℂ) * f v‖ ^ 2 ≤ B ^ 2 * ‖f v‖ ^ 2 :=
    fun f v ↦ by
      have h1 : ‖(J'.b v : ℂ) * f v‖ ≤ B * ‖f v‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hB v) (norm_nonneg _)
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h1 2
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨(fun v ↦ (J'.b v : ℂ) * f v : PreLp fun _ : Γ'.V ↦ ℂ),
        memℓp_gen (by
          refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun v ↦ ?_)
            ((summable_norm_sq_scalar f).mul_left (B ^ 2))
          simpa [ENNReal.toReal_ofNat, Real.rpow_natCast] using hpt f v)⟩
      map_add' := fun f g ↦ lp.ext (funext fun v ↦ mul_add _ _ _)
      map_smul' := fun c f ↦ lp.ext (funext fun v ↦ by simp [mul_left_comm]) }
    B
    fun f ↦ by
      refine (Real.rpow_le_rpow_iff (norm_nonneg _) (mul_nonneg (le_max_right _ _)
        (norm_nonneg _)) (by norm_num : (0 : ℝ) < 2)).1 ?_
      have hf := summable_norm_sq_scalar f
      simp only [Real.rpow_two, lp_norm_sq_eq_tsum_scalar, Real.mul_rpow (le_max_right _ _)
        (norm_nonneg _), ← tsum_mul_left]
      exact (Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (hpt f)
        (hf.mul_left _)).tsum_le_tsum (hpt f) (hf.mul_left _)

/-- Pointwise evaluation of the diagonal operator `graphDiagOp`. -/
@[simp] theorem graphDiagOp_apply {Γ' : SerreGraph} (J' : GraphJacobiParams Γ')
    (hb : BddAbove (Set.range (fun v ↦ |J'.b v|))) (f : ℓ²(Γ'.V, ℂ)) (v : Γ'.V) :
    graphDiagOp J' hb f v = (J'.b v : ℂ) * f v := by
  dsimp only [graphDiagOp]; rfl

/-- Weighted adjacency operator on `ℓ²(Γ'.V, ℂ)` for bounded-degree Serre graphs. -/
noncomputable def graphAdjOp {Γ' : SerreGraph} (J' : GraphJacobiParams Γ')
    (hfin : ∀ v : Γ'.V, Finite {e : Γ'.E // Γ'.src e = v})
    (hdeg : ∃ D : ℕ, ∀ v : Γ'.V, Nat.card {e : Γ'.E // Γ'.src e = v} ≤ D)
    (ha : BddAbove (Set.range J'.a)) :
    ℓ²(Γ'.V, ℂ) →L[ℂ] ℓ²(Γ'.V, ℂ) :=
  let D := hdeg.choose
  let hD := hdeg.choose_spec
  let A := max ha.some 0
  have hA : ∀ e, J'.a e ≤ A := fun e ↦ (ha.some_mem ⟨e, rfl⟩).trans (le_max_left _ _)
  have hA0 : 0 ≤ A := le_max_right _ _
  have hpt : ∀ (f : ℓ²(Γ'.V, ℂ)) (v : Γ'.V),
      ‖∑' e : {e : Γ'.E // Γ'.src e = v}, (J'.a (Γ'.toGeomEdge e.1) : ℂ) * f (Γ'.tgt e.1)‖ ^ 2 ≤
        (D : ℝ) * A ^ 2 * ∑' e : {e : Γ'.E // Γ'.src e = v}, ‖f (Γ'.tgt e.1)‖ ^ 2 := fun f v ↦ by
    have _ := Fintype.ofFinite {e : Γ'.E // Γ'.src e = v}
    rw [tsum_fintype, tsum_fintype]
    have htri : ‖∑ e : {e : Γ'.E // Γ'.src e = v},
        (J'.a (Γ'.toGeomEdge e.1) : ℂ) * f (Γ'.tgt e.1)‖ ≤
        A * ∑ e : {e : Γ'.E // Γ'.src e = v}, ‖f (Γ'.tgt e.1)‖ :=
      (norm_sum_le _ _).trans (by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun e _ ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (J'.ha _).le]
        exact mul_le_mul_of_nonneg_right (hA _) (norm_nonneg _))
    have hcs : (∑ e : {e : Γ'.E // Γ'.src e = v}, ‖f (Γ'.tgt e.1)‖) ^ 2 ≤
        (D : ℝ) * ∑ e : {e : Γ'.E // Γ'.src e = v}, ‖f (Γ'.tgt e.1)‖ ^ 2 := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset {e : Γ'.E // Γ'.src e = v})
        (fun _ ↦ (1 : ℝ)) (fun e ↦ ‖f (Γ'.tgt e.1)‖)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_univ] at hsq
      refine hsq.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      rw [← Nat.card_eq_fintype_card]; exact_mod_cast hD v
    calc _ ≤ (A * ∑ e : {e : Γ'.E // Γ'.src e = v}, ‖f (Γ'.tgt e.1)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ = A ^ 2 * (∑ e : {e : Γ'.E // Γ'.src e = v}, ‖f (Γ'.tgt e.1)‖) ^ 2 := by ring
      _ ≤ A ^ 2 * ((D : ℝ) * ∑ e : {e : Γ'.E // Γ'.src e = v}, ‖f (Γ'.tgt e.1)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg A)
      _ = _ := by ring
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ⟨(fun v ↦ ∑' e : {e : Γ'.E // Γ'.src e = v},
            (J'.a (Γ'.toGeomEdge e.1) : ℂ) * f (Γ'.tgt e.1) : PreLp fun _ : Γ'.V ↦ ℂ),
          memℓp_gen (by
            obtain ⟨hs, _⟩ := summable_star_norm_sq hfin hD f
            refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun v ↦ ?_)
              (hs.mul_left ((D : ℝ) * A ^ 2))
            simpa [ENNReal.toReal_ofNat, Real.rpow_natCast] using hpt f v)⟩
      map_add' := fun f g ↦ lp.ext (funext fun v ↦ by
        have _ := Fintype.ofFinite {e : Γ'.E // Γ'.src e = v}
        change (∑' e : {e : Γ'.E // Γ'.src e = v},
            (J'.a (Γ'.toGeomEdge e.1) : ℂ) * (f (Γ'.tgt e.1) + g (Γ'.tgt e.1))) =
          (∑' e : {e : Γ'.E // Γ'.src e = v},
            (J'.a (Γ'.toGeomEdge e.1) : ℂ) * f (Γ'.tgt e.1)) +
          (∑' e : {e : Γ'.E // Γ'.src e = v},
            (J'.a (Γ'.toGeomEdge e.1) : ℂ) * g (Γ'.tgt e.1))
        simp only [tsum_fintype, mul_add, Finset.sum_add_distrib])
      map_smul' := fun c f ↦ lp.ext (funext fun v ↦ by
        have _ := Fintype.ofFinite {e : Γ'.E // Γ'.src e = v}
        change (∑' e : {e : Γ'.E // Γ'.src e = v},
            (J'.a (Γ'.toGeomEdge e.1) : ℂ) * (c * f (Γ'.tgt e.1))) =
          c * ∑' e : {e : Γ'.E // Γ'.src e = v},
            (J'.a (Γ'.toGeomEdge e.1) : ℂ) * f (Γ'.tgt e.1)
        simp only [tsum_fintype, Finset.mul_sum, mul_left_comm]) }
    ((D : ℝ) * A)
    fun f ↦ by
      refine (Real.rpow_le_rpow_iff (norm_nonneg _)
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg D) hA0) (norm_nonneg _))
        (by norm_num : (0 : ℝ) < 2)).1 ?_
      obtain ⟨hs, hle⟩ := summable_star_norm_sq hfin hD f
      simp only [Real.rpow_two, lp_norm_sq_eq_tsum_scalar,
        Real.mul_rpow (mul_nonneg (Nat.cast_nonneg D) hA0) (norm_nonneg _)]
      have hsum_op := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (hpt f)
        (hs.mul_left ((D : ℝ) * A ^ 2))
      calc _ ≤ ∑' v : Γ'.V, (D : ℝ) * A ^ 2 *
              ∑' e : {e : Γ'.E // Γ'.src e = v}, ‖f (Γ'.tgt e.1)‖ ^ 2 :=
            hsum_op.tsum_le_tsum (hpt f) (hs.mul_left ((D : ℝ) * A ^ 2))
        _ = (D : ℝ) * A ^ 2 * ∑' v : Γ'.V,
              ∑' e : {e : Γ'.E // Γ'.src e = v}, ‖f (Γ'.tgt e.1)‖ ^ 2 := tsum_mul_left
        _ ≤ (D : ℝ) * A ^ 2 * ((D : ℝ) * ∑' w : Γ'.V, ‖f w‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hle (mul_nonneg (Nat.cast_nonneg D) (sq_nonneg A))
        _ = ((D : ℝ) * A) ^ 2 * ∑' w : Γ'.V, ‖f w‖ ^ 2 := by ring

/-- Pointwise evaluation of the weighted adjacency operator `graphAdjOp`. -/
@[simp] theorem graphAdjOp_apply {Γ' : SerreGraph} (J' : GraphJacobiParams Γ')
    (hfin : ∀ v : Γ'.V, Finite {e : Γ'.E // Γ'.src e = v})
    (hdeg : ∃ D : ℕ, ∀ v : Γ'.V, Nat.card {e : Γ'.E // Γ'.src e = v} ≤ D)
    (ha : BddAbove (Set.range J'.a)) (f : ℓ²(Γ'.V, ℂ)) (v : Γ'.V) :
    graphAdjOp J' hfin hdeg ha f v =
      ∑' e : {e : Γ'.E // Γ'.src e = v}, (J'.a (Γ'.toGeomEdge e.1) : ℂ) * f (Γ'.tgt e.1) := by
  dsimp only [graphAdjOp]; rfl

/-- Bounded Jacobi operator on `ℓ²(Γ'.V, ℂ)` associated to a locally finite, uniformly
bounded-degree Serre graph `Γ'` and uniformly bounded parameters `J'`. -/
noncomputable def graphJacobiOp {Γ' : SerreGraph} {J' : GraphJacobiParams Γ'}
    (hfin : ∀ v : Γ'.V, Finite {e : Γ'.E // Γ'.src e = v})
    (hdeg : ∃ D : ℕ, ∀ v : Γ'.V, Nat.card {e : Γ'.E // Γ'.src e = v} ≤ D)
    (hb : BddAbove (Set.range (fun v ↦ |J'.b v|)))
    (ha : BddAbove (Set.range J'.a)) :
    ℓ²(Γ'.V, ℂ) →L[ℂ] ℓ²(Γ'.V, ℂ) :=
  graphDiagOp J' hb + graphAdjOp J' hfin hdeg ha

/-- Pointwise evaluation of `graphJacobiOp`. -/
theorem graphJacobiOp_apply {Γ' : SerreGraph} {J' : GraphJacobiParams Γ'}
    (hfin : ∀ v : Γ'.V, Finite {e : Γ'.E // Γ'.src e = v})
    (hdeg : ∃ D : ℕ, ∀ v : Γ'.V, Nat.card {e : Γ'.E // Γ'.src e = v} ≤ D)
    (hb : BddAbove (Set.range (fun v ↦ |J'.b v|)))
    (ha : BddAbove (Set.range J'.a)) (f : ℓ²(Γ'.V, ℂ)) (v : Γ'.V) :
    graphJacobiOp hfin hdeg hb ha f v = (J'.b v : ℂ) * f v +
      ∑' e : {e : Γ'.E // Γ'.src e = v},
        (J'.a (Γ'.toGeomEdge e.1) : ℂ) * f (Γ'.tgt e.1) := by
  dsimp only [graphJacobiOp]
  rw [add_apply, lp.coeFn_add, Pi.add_apply, graphDiagOp_apply, graphAdjOp_apply]

private lemma graphDiagOp_isSelfAdjoint {Γ' : SerreGraph} (J' : GraphJacobiParams Γ')
    (hb : BddAbove (Set.range (fun v ↦ |J'.b v|))) :
    IsSelfAdjoint (graphDiagOp J' hb) := by
  rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint]
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun f g ↦ ?_).symm
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun v ↦ ?_
  simp only [RCLike.inner_apply, graphDiagOp_apply, map_mul, Complex.conj_ofReal]
  ring

private lemma graphAdjOp_isSelfAdjoint {Γ' : SerreGraph} (J' : GraphJacobiParams Γ')
    (hfin : ∀ v : Γ'.V, Finite {e : Γ'.E // Γ'.src e = v})
    (hdeg : ∃ D : ℕ, ∀ v : Γ'.V, Nat.card {e : Γ'.E // Γ'.src e = v} ≤ D)
    (ha : BddAbove (Set.range J'.a)) :
    IsSelfAdjoint (graphAdjOp J' hfin hdeg ha) := by
  rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint]
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun f g ↦ ?_).symm
  obtain ⟨D, hD⟩ := id hdeg
  obtain ⟨A0, hA0⟩ := id ha
  let A := max A0 0
  have hA : ∀ e, J'.a e ≤ A := fun e ↦ (hA0 ⟨e, rfl⟩).trans (le_max_left _ _)
  let F : Γ'.E → ℂ := fun e ↦
    (J'.a (Γ'.toGeomEdge e) : ℂ) * star (f (Γ'.tgt e)) * g (Γ'.src e)
  have hF_sum : Summable F := by
    have hft := (summable_norm_sq_tgt_of_deg hfin hD f).1
    have hgs := (summable_norm_sq_src_of_deg hfin hD g).1
    refine Summable.of_norm_bounded ((hft.add hgs).mul_left A) fun e ↦ ?_
    have h1 : ‖F e‖ = J'.a (Γ'.toGeomEdge e) * ‖f (Γ'.tgt e)‖ * ‖g (Γ'.src e)‖ := by
      simp [F, Complex.norm_real, Real.norm_of_nonneg (J'.ha _).le]
    have h2 : ‖f (Γ'.tgt e)‖ * ‖g (Γ'.src e)‖ ≤ ‖f (Γ'.tgt e)‖ ^ 2 + ‖g (Γ'.src e)‖ ^ 2 := by
      nlinarith [sq_nonneg (‖f (Γ'.tgt e)‖ - ‖g (Γ'.src e)‖), norm_nonneg (f (Γ'.tgt e)),
        norm_nonneg (g (Γ'.src e))]
    rw [h1, mul_assoc]
    exact mul_le_mul (hA _) h2 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (le_trans (J'.ha (Γ'.toGeomEdge e)).le (hA (Γ'.toGeomEdge e)))
  have hF_sig : Summable (fun p : Σ v : Γ'.V, {e : Γ'.E // Γ'.src e = v} ↦ F p.2.1) :=
    (sigmaStarEquiv Γ').summable_iff.2 hF_sum
  have hlhs : ⟪graphAdjOp J' hfin hdeg ha f, g⟫_ℂ = ∑' e : Γ'.E, F e := by
    rw [lp.inner_eq_tsum]
    have hcongr : ∀ v : Γ'.V, ⟪graphAdjOp J' hfin hdeg ha f v, g v⟫_ℂ =
        ∑' e : {e : Γ'.E // Γ'.src e = v}, F e.1 := fun v ↦ by
      have _ := Fintype.ofFinite {e : Γ'.E // Γ'.src e = v}
      rw [RCLike.inner_apply, graphAdjOp_apply, tsum_fintype, tsum_fintype, map_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have hs : Γ'.src e.1 = v := e.2
      simp only [F, map_mul, Complex.conj_ofReal, Complex.star_def, hs]
      ring
    rw [tsum_congr hcongr, ← hF_sig.tsum_sigma' fun v ↦ hF_sig.sigma_factor v]
    exact (sigmaStarEquiv Γ').tsum_eq F
  let revEquiv : Γ'.E ≃ Γ'.E := ⟨Γ'.rev, Γ'.rev, Γ'.rev_rev, Γ'.rev_rev⟩
  let G : Γ'.E → ℂ := fun e ↦ F (Γ'.rev e)
  have hG_sum : Summable G := revEquiv.summable_iff.2 hF_sum
  have hG_sig : Summable (fun p : Σ v : Γ'.V, {e : Γ'.E // Γ'.src e = v} ↦ G p.2.1) :=
    (sigmaStarEquiv Γ').summable_iff.2 hG_sum
  have hrhs : ⟪f, graphAdjOp J' hfin hdeg ha g⟫_ℂ = ∑' e : Γ'.E, G e := by
    rw [lp.inner_eq_tsum]
    have hcongr : ∀ v : Γ'.V, ⟪f v, graphAdjOp J' hfin hdeg ha g v⟫_ℂ =
        ∑' e : {e : Γ'.E // Γ'.src e = v}, G e.1 := fun v ↦ by
      have _ := Fintype.ofFinite {e : Γ'.E // Γ'.src e = v}
      rw [RCLike.inner_apply, graphAdjOp_apply, tsum_fintype, tsum_fintype, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have hs : Γ'.src e.1 = v := e.2
      simp only [G, F, Γ'.toGeomEdge_rev, Γ'.tgt_rev, Γ'.src_rev, Complex.star_def, hs]
      ring
    rw [tsum_congr hcongr, ← hG_sig.tsum_sigma' fun v ↦ hG_sig.sigma_factor v]
    exact (sigmaStarEquiv Γ').tsum_eq G
  rw [hlhs, hrhs]
  exact (revEquiv.tsum_eq F).symm

/-- `graphJacobiOp` is self-adjoint. -/
theorem graphJacobiOp_isSelfAdjoint {Γ' : SerreGraph} {J' : GraphJacobiParams Γ'}
    (hfin : ∀ v : Γ'.V, Finite {e : Γ'.E // Γ'.src e = v})
    (hdeg : ∃ D : ℕ, ∀ v : Γ'.V, Nat.card {e : Γ'.E // Γ'.src e = v} ≤ D)
    (hb : BddAbove (Set.range (fun v ↦ |J'.b v|)))
    (ha : BddAbove (Set.range J'.a)) :
    IsSelfAdjoint (graphJacobiOp hfin hdeg hb ha) := by
  dsimp only [graphJacobiOp]
  rw [isSelfAdjoint_iff, star_add,
    (graphDiagOp_isSelfAdjoint J' hb).star_eq,
    (graphAdjOp_isSelfAdjoint J' hfin hdeg ha).star_eq]

/-- `graphJacobiOp` is normal, as it is self-adjoint. -/
instance graphJacobiOp_isStarNormal {Γ' : SerreGraph} {J' : GraphJacobiParams Γ'}
    (hfin : ∀ v : Γ'.V, Finite {e : Γ'.E // Γ'.src e = v})
    (hdeg : ∃ D : ℕ, ∀ v : Γ'.V, Nat.card {e : Γ'.E // Γ'.src e = v} ≤ D)
    (hb : BddAbove (Set.range (fun v ↦ |J'.b v|)))
    (ha : BddAbove (Set.range J'.a)) :
    IsStarNormal (graphJacobiOp hfin hdeg hb ha) :=
  (graphJacobiOp_isSelfAdjoint hfin hdeg hb ha).isStarNormal

/-- Spectral probability measure of `graphJacobiOp` at vertex `v : Γ'.V`. -/
noncomputable def graphSpectralMeasureAt {Γ' : SerreGraph} [DecidableEq Γ'.V]
    {J' : GraphJacobiParams Γ'}
    (hfin : ∀ v : Γ'.V, Finite {e : Γ'.E // Γ'.src e = v})
    (hdeg : ∃ D : ℕ, ∀ v : Γ'.V, Nat.card {e : Γ'.E // Γ'.src e = v} ≤ D)
    (hb : BddAbove (Set.range (fun v ↦ |J'.b v|)))
    (ha : BddAbove (Set.range J'.a)) (v : Γ'.V) : ProbabilityMeasure ℝ :=
  let H := graphJacobiOp hfin hdeg hb ha
  let ξ : ℓ²(Γ'.V, ℂ) := lp.single 2 v (1 : ℂ)
  ⟨(H.diagMeasure ξ).map (fun z : spectrum ℂ H ↦ z.1.re), ⟨by
    have hm : Measurable (fun z : spectrum ℂ H ↦ z.1.re) :=
      Complex.continuous_re.measurable.comp continuous_subtype_val.measurable
    rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ,
      ContinuousLinearMap.diagMeasure_univ]
    have hnorm : ‖ξ‖ₑ = 1 := by
      rw [eNorm_eq_nnNorm, ← ENNReal.coe_one, ENNReal.coe_inj]
      ext
      simp [ξ, lp.norm_single]
    rw [hnorm]; simp⟩⟩

/-- `graphSpectralMeasureAt` is supported in `[-R, R]` for any `R ≥ ‖graphJacobiOp ...‖`. -/
theorem graphSpectralMeasureAt_compl_Icc_eq_zero {Γ' : SerreGraph} [DecidableEq Γ'.V]
    {J' : GraphJacobiParams Γ'}
    (hfin : ∀ v : Γ'.V, Finite {e : Γ'.E // Γ'.src e = v})
    (hdeg : ∃ D : ℕ, ∀ v : Γ'.V, Nat.card {e : Γ'.E // Γ'.src e = v} ≤ D)
    (hb : BddAbove (Set.range (fun v ↦ |J'.b v|)))
    (ha : BddAbove (Set.range J'.a)) (v : Γ'.V) {R : ℝ}
    (hR : ‖graphJacobiOp hfin hdeg hb ha‖ ≤ R) :
    (graphSpectralMeasureAt hfin hdeg hb ha v : Measure ℝ) (Set.Icc (-R) R)ᶜ = 0 := by
  dsimp only [graphSpectralMeasureAt, ProbabilityMeasure.coe_mk]
  set H := graphJacobiOp hfin hdeg hb ha
  have hm : Measurable (fun z : spectrum ℂ H ↦ z.1.re) :=
    Complex.continuous_re.measurable.comp continuous_subtype_val.measurable
  rw [Measure.map_apply hm measurableSet_Icc.compl]
  have hempty : (fun z : spectrum ℂ H ↦ z.1.re) ⁻¹' (Set.Icc (-R) R)ᶜ = ∅ := by
    ext z
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc, Set.mem_empty_iff_false,
      iff_false, not_not, ← abs_le]
    refine (Complex.abs_re_le_norm z.1).trans ?_
    exact (spectrum.norm_le_norm_mul_of_mem z.2).trans
      ((mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans hR)
  rw [hempty, measure_empty]

/-- Moment identity for `graphSpectralMeasureAt`:
`∫ x^k dμ_v = Re ⟪δ_v, H^k δ_v⟫`. -/
theorem integral_pow_graphSpectralMeasureAt {Γ' : SerreGraph} [DecidableEq Γ'.V]
    {J' : GraphJacobiParams Γ'}
    (hfin : ∀ v : Γ'.V, Finite {e : Γ'.E // Γ'.src e = v})
    (hdeg : ∃ D : ℕ, ∀ v : Γ'.V, Nat.card {e : Γ'.E // Γ'.src e = v} ≤ D)
    (hb : BddAbove (Set.range (fun v ↦ |J'.b v|)))
    (ha : BddAbove (Set.range J'.a)) (v : Γ'.V) (k : ℕ) :
    ∫ x : ℝ, x ^ k ∂(graphSpectralMeasureAt hfin hdeg hb ha v : Measure ℝ) =
      Complex.re ⟪lp.single 2 v (1 : ℂ),
        ((graphJacobiOp hfin hdeg hb ha) ^ k) (lp.single 2 v (1 : ℂ))⟫_ℂ := by
  have hofReal :
      ((∫ x : ℝ, x ^ k ∂(graphSpectralMeasureAt hfin hdeg hb ha v : Measure ℝ) : ℝ) : ℂ) =
        ⟪lp.single 2 v (1 : ℂ),
          ((graphJacobiOp hfin hdeg hb ha) ^ k) (lp.single 2 v (1 : ℂ))⟫_ℂ := by
    dsimp only [graphSpectralMeasureAt, ProbabilityMeasure.coe_mk]
    set H := graphJacobiOp hfin hdeg hb ha
    set ξ : ℓ²(Γ'.V, ℂ) := lp.single 2 v (1 : ℂ)
    have hH_sa : IsSelfAdjoint H := graphJacobiOp_isSelfAdjoint hfin hdeg hb ha
    have hm : AEMeasurable (fun z : spectrum ℂ H ↦ z.1.re) (H.diagMeasure ξ) :=
      (Complex.continuous_re.measurable.comp continuous_subtype_val.measurable).aemeasurable
    have hf_meas : AEStronglyMeasurable (fun x : ℝ ↦ (x : ℂ) ^ k)
        ((H.diagMeasure ξ).map (fun z : spectrum ℂ H ↦ z.1.re)) :=
      (Complex.continuous_ofReal.pow k).aestronglyMeasurable
    calc ((∫ x : ℝ, x ^ k ∂((H.diagMeasure ξ).map (fun z : spectrum ℂ H ↦ z.1.re)) : ℝ) : ℂ)
        = ∫ x : ℝ, ((x ^ k : ℝ) : ℂ)
            ∂((H.diagMeasure ξ).map (fun z : spectrum ℂ H ↦ z.1.re)) :=
          integral_complex_ofReal.symm
      _ = ∫ x : ℝ, (x : ℂ) ^ k ∂((H.diagMeasure ξ).map (fun z : spectrum ℂ H ↦ z.1.re)) := by
          simp [Complex.ofReal_pow]
      _ = ∫ z : spectrum ℂ H, (z.1.re : ℂ) ^ k ∂(H.diagMeasure ξ) :=
          MeasureTheory.integral_map hm hf_meas
      _ = ∫ z : spectrum ℂ H, (z.1 : ℂ) ^ k ∂(H.diagMeasure ξ) := by
          refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
          have hre : (z.1.re : ℂ) = z.1 :=
            Complex.ext rfl (hH_sa.im_eq_zero_of_mem_spectrum z.2).symm
          dsimp only; rw [hre]
      _ = ⟪ξ, cfc (fun w : ℂ ↦ w ^ k) H ξ⟫_ℂ :=
          ContinuousLinearMap.integral_diagMeasure_eq_inner_cfc H ξ (fun w : ℂ ↦ w ^ k)
            (hf := (continuous_pow k).continuousOn)
      _ = ⟪ξ, (H ^ k) ξ⟫_ℂ := by rw [cfc_pow_id H k]
  simpa using congrArg Complex.re hofReal

/-- Finite-graph Jacobi matrix on `Γ'.V` with parameters `J'`. -/
@[expose] def graphJacobiMatrix (Γ' : SerreGraph) [Fintype Γ'.E]
    [DecidableEq Γ'.V] (J' : GraphJacobiParams Γ') : Matrix Γ'.V Γ'.V ℂ :=
  Matrix.of fun u w ↦
    (if u = w then (J'.b u : ℂ) else 0) +
      ∑ e : Γ'.E, if Γ'.src e = u ∧ Γ'.tgt e = w then (J'.a (Γ'.toGeomEdge e) : ℂ) else 0

/-- Entrywise formula for `graphJacobiMatrix`. -/
theorem graphJacobiMatrix_apply (Γ' : SerreGraph) [Fintype Γ'.E] [DecidableEq Γ'.V]
    (J' : GraphJacobiParams Γ') (u w : Γ'.V) :
    graphJacobiMatrix Γ' J' u w =
      (if u = w then (J'.b u : ℂ) else 0) +
        ∑ e : Γ'.E,
          if Γ'.src e = u ∧ Γ'.tgt e = w then (J'.a (Γ'.toGeomEdge e) : ℂ) else 0 := rfl

/-- `graphJacobiMatrix` is Hermitian. -/
theorem graphJacobiMatrix_isHermitian (Γ' : SerreGraph) [Fintype Γ'.E]
    [DecidableEq Γ'.V] (J' : GraphJacobiParams Γ') :
    (graphJacobiMatrix Γ' J').IsHermitian := by
  ext u w
  simp only [Matrix.conjTranspose_apply, graphJacobiMatrix_apply, star_add, star_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · by_cases h : w = u
    · subst h; simp
    · simp [h, Ne.symm h]
  · let revEquiv : Γ'.E ≃ Γ'.E := ⟨Γ'.rev, Γ'.rev, Γ'.rev_rev, Γ'.rev_rev⟩
    rw [← Equiv.sum_comp revEquiv]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [revEquiv, Equiv.coe_fn_mk, Γ'.src_rev, Γ'.tgt_rev, Γ'.toGeomEdge_rev]
    by_cases h1 : Γ'.src e = u <;> by_cases h2 : Γ'.tgt e = w <;> simp [h1, h2]

/-- Canonical linear isometry `ℓ²(V, ℂ) ≃ₗᵢ[ℂ] EuclideanSpace ℂ V` for finite `V`. -/
@[expose] noncomputable def graphL2EquivEuclideanSpace (V : Type*) [Fintype V] :
    ℓ²(V, ℂ) ≃ₗᵢ[ℂ] EuclideanSpace ℂ V where
  toFun f := WithLp.toLp 2 (fun v ↦ f v)
  invFun g := ⟨(fun v ↦ g.ofLp v : PreLp fun _ : V ↦ ℂ),
    memℓp_gen (hasSum_fintype fun v : V ↦ ‖g.ofLp v‖ ^ (2 : ℝ≥0∞).toReal).summable⟩
  left_inv f := lp.ext rfl
  right_inv g := PiLp.ext fun _ ↦ rfl
  map_add' f g := PiLp.ext fun _ ↦ rfl
  map_smul' c f := PiLp.ext fun _ ↦ rfl
  norm_map' f := by
    refine Real.rpow_left_injOn (by norm_num : (2 : ℝ) ≠ 0) (norm_nonneg _) (norm_nonneg _) ?_
    have hn1 : ‖WithLp.toLp 2 (fun v : V ↦ f v)‖ ^ (2 : ℝ) = ∑ v : V, ‖f v‖ ^ 2 := by
      simpa [Real.rpow_natCast] using EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (fun v : V ↦ f v))
    have hn2 : ‖f‖ ^ (2 : ℝ) = ∑ v : V, ‖f v‖ ^ 2 := by
      rw [Real.rpow_two, lp_norm_sq_eq_tsum_scalar, tsum_fintype]
    exact hn1.trans hn2.symm

/-- Pointwise evaluation of `graphL2EquivEuclideanSpace`. -/
@[simp] theorem graphL2EquivEuclideanSpace_apply {V : Type*} [Fintype V] (f : ℓ²(V, ℂ)) (v : V) :
    (graphL2EquivEuclideanSpace V f).ofLp v = f v := rfl

/-- `graphL2EquivEuclideanSpace` sends the `ℓ²` basis vector `lp.single 2 v 1` to
`EuclideanSpace.single v 1`. -/
@[simp] theorem graphL2EquivEuclideanSpace_single {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    graphL2EquivEuclideanSpace V (lp.single 2 v (1 : ℂ)) = EuclideanSpace.single v (1 : ℂ) := by
  ext w
  rw [graphL2EquivEuclideanSpace_apply, lp.single_apply]
  by_cases h : v = w
  · subst h; simp [EuclideanSpace.single]
  · simp [EuclideanSpace.single, Ne.symm h]

/-- Unitary intertwining between `graphJacobiOp` on `ℓ²(Γ'.V, ℂ)` and `graphJacobiMatrix` on
`EuclideanSpace ℂ Γ'.V` for finite `Γ'`. -/
theorem graphL2EquivEuclideanSpace_graphJacobiOp (Γ' : SerreGraph) [Fintype Γ'.V]
    [Fintype Γ'.E] [DecidableEq Γ'.V] (J' : GraphJacobiParams Γ')
    (hfin : ∀ v : Γ'.V, Finite {e : Γ'.E // Γ'.src e = v})
    (hdeg : ∃ D : ℕ, ∀ v : Γ'.V, Nat.card {e : Γ'.E // Γ'.src e = v} ≤ D)
    (hb : BddAbove (Set.range (fun v ↦ |J'.b v|)))
    (ha : BddAbove (Set.range J'.a)) (f : ℓ²(Γ'.V, ℂ)) :
    graphL2EquivEuclideanSpace Γ'.V (graphJacobiOp hfin hdeg hb ha f) =
      Matrix.toEuclideanCLM (n := Γ'.V) (𝕜 := ℂ) (graphJacobiMatrix Γ' J')
        (graphL2EquivEuclideanSpace Γ'.V f) := by
  ext u
  rw [graphL2EquivEuclideanSpace_apply, graphJacobiOp_apply, Matrix.ofLp_toEuclideanCLM,
    Matrix.mulVec, dotProduct]
  simp only [graphJacobiMatrix_apply, add_mul, Finset.sum_add_distrib,
    graphL2EquivEuclideanSpace_apply]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Finset.sum_eq_single u]
    · simp
    · intro w _ hw; simp [Ne.symm hw]
    · intro hu; exact absurd (Finset.mem_univ u) hu
  · have _ := Fintype.ofFinite {e : Γ'.E // Γ'.src e = u}
    rw [tsum_fintype]
    have hsub : ∑ e : {e : Γ'.E // Γ'.src e = u}, (J'.a (Γ'.toGeomEdge e.1) : ℂ) * f (Γ'.tgt e.1) =
        ∑ e : Γ'.E, if Γ'.src e = u then
          (J'.a (Γ'.toGeomEdge e) : ℂ) * f (Γ'.tgt e) else 0 := by
      rw [← Finset.sum_filter]
      exact (Finset.sum_subtype (Finset.univ.filter fun e : Γ'.E ↦ Γ'.src e = u) (by simp)
        (fun e ↦ (J'.a (Γ'.toGeomEdge e) : ℂ) * f (Γ'.tgt e))).symm
    rw [hsub]
    calc _ = ∑ w : Γ'.V, ∑ e : Γ'.E, if Γ'.src e = u ∧ Γ'.tgt e = w then
            (J'.a (Γ'.toGeomEdge e) : ℂ) * f w else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [Finset.sum_eq_single (Γ'.tgt e)]
          · by_cases hs : Γ'.src e = u <;> simp [hs]
          · intro w _ hw; simp [Ne.symm hw]
          · intro hm; exact absurd (Finset.mem_univ _) hm
      _ = ∑ w : Γ'.V, (∑ e : Γ'.E, if Γ'.src e = u ∧ Γ'.tgt e = w then
            (J'.a (Γ'.toGeomEdge e) : ℂ) else 0) * f w :=
          Finset.sum_congr rfl fun w _ ↦ by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            by_cases h : Γ'.src e = u ∧ Γ'.tgt e = w <;> simp [h]

/-- Iterated unitary intertwining between `(graphJacobiOp ...)^k` and
`(graphJacobiMatrix Γ' J')^k`. -/
theorem graphL2EquivEuclideanSpace_graphJacobiOp_pow (Γ' : SerreGraph) [Fintype Γ'.V]
    [Fintype Γ'.E] [DecidableEq Γ'.V] (J' : GraphJacobiParams Γ')
    (hfin : ∀ v : Γ'.V, Finite {e : Γ'.E // Γ'.src e = v})
    (hdeg : ∃ D : ℕ, ∀ v : Γ'.V, Nat.card {e : Γ'.E // Γ'.src e = v} ≤ D)
    (hb : BddAbove (Set.range (fun v ↦ |J'.b v|)))
    (ha : BddAbove (Set.range J'.a)) (k : ℕ) (f : ℓ²(Γ'.V, ℂ)) :
    graphL2EquivEuclideanSpace Γ'.V (((graphJacobiOp hfin hdeg hb ha) ^ k) f) =
      Matrix.toEuclideanCLM (n := Γ'.V) (𝕜 := ℂ) ((graphJacobiMatrix Γ' J') ^ k)
        (graphL2EquivEuclideanSpace Γ'.V f) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.coe_comp,
      Function.comp_apply, graphL2EquivEuclideanSpace_graphJacobiOp, ih]
    ext u; simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec]

/-- Normalized eigenvalue counting measure of `graphJacobiMatrix Γ' J'` on a finite nonempty
Serre graph `Γ'`. -/
noncomputable def graphEigenvalueCountingMeasure (Γ' : SerreGraph) [Fintype Γ'.V] [Fintype Γ'.E]
    [DecidableEq Γ'.V] [Nonempty Γ'.V] (J' : GraphJacobiParams Γ') : ProbabilityMeasure ℝ :=
  (graphJacobiMatrix Γ' J').spectralMeasure (graphJacobiMatrix_isHermitian Γ' J')

/-- `graphEigenvalueCountingMeasure Γ' J'` is supported in
`[-‖graphJacobiMatrix Γ' J'‖, ‖graphJacobiMatrix Γ' J'‖]`. -/
theorem graphEigenvalueCountingMeasure_compl_Icc_eq_zero (Γ' : SerreGraph) [Fintype Γ'.V]
    [Fintype Γ'.E] [DecidableEq Γ'.V] [Nonempty Γ'.V] (J' : GraphJacobiParams Γ') :
    (graphEigenvalueCountingMeasure Γ' J' : Measure ℝ)
      (Set.Icc (-‖graphJacobiMatrix Γ' J'‖) ‖graphJacobiMatrix Γ' J'‖)ᶜ = 0 := by
  dsimp only [graphEigenvalueCountingMeasure]
  set M := graphJacobiMatrix Γ' J'
  have hM := graphJacobiMatrix_isHermitian Γ' J'
  rw [Matrix.spectralMeasure_apply M hM measurableSet_Icc.compl]
  have hsum : ∑ i : Γ'.V,
      (Set.Icc (-‖M‖) ‖M‖)ᶜ.indicator (1 : ℝ → ℝ≥0∞) (hM.eigenvalues i) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hv := hM.eigenvectorBasis.orthonormal.1 i
    have hmul : (hM.eigenvalues i : ℂ) • hM.eigenvectorBasis i =
        Matrix.toEuclideanCLM (n := Γ'.V) (𝕜 := ℂ) M (hM.eigenvectorBasis i) := by
      ext x; change _ = (M *ᵥ ⇑(hM.eigenvectorBasis i)) x
      rw [hM.mulVec_eigenvectorBasis i]; simp [Complex.real_smul]
    have hnorm : ‖(hM.eigenvalues i : ℂ)‖ ≤ ‖M‖ := by
      calc ‖(hM.eigenvalues i : ℂ)‖
          = ‖(hM.eigenvalues i : ℂ) • hM.eigenvectorBasis i‖ := by rw [norm_smul, hv, mul_one]
        _ = ‖Matrix.toEuclideanCLM (n := Γ'.V) (𝕜 := ℂ) M (hM.eigenvectorBasis i)‖ := by rw [hmul]
        _ ≤ ‖Matrix.toEuclideanCLM (n := Γ'.V) (𝕜 := ℂ) M‖ * ‖hM.eigenvectorBasis i‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖M‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM, hv, mul_one]
    have habs : |hM.eigenvalues i| ≤ ‖M‖ := by
      simpa [Complex.norm_real, Real.norm_eq_abs] using hnorm
    simp [abs_le.mp habs]
  rw [hsum, mul_zero]

/-- `k`-th moment of `graphEigenvalueCountingMeasure Γ' J'` via diagonal inner products of
`graphJacobiOp`. -/
theorem integral_pow_graphEigenvalueCountingMeasure (Γ' : SerreGraph) [Fintype Γ'.V]
    [Fintype Γ'.E] [DecidableEq Γ'.V] [Nonempty Γ'.V] (J' : GraphJacobiParams Γ')
    (hfin : ∀ v : Γ'.V, Finite {e : Γ'.E // Γ'.src e = v})
    (hdeg : ∃ D : ℕ, ∀ v : Γ'.V, Nat.card {e : Γ'.E // Γ'.src e = v} ≤ D)
    (hb : BddAbove (Set.range (fun v ↦ |J'.b v|)))
    (ha : BddAbove (Set.range J'.a)) (k : ℕ) :
    ∫ x : ℝ, x ^ k ∂(graphEigenvalueCountingMeasure Γ' J' : Measure ℝ) =
      ((Fintype.card Γ'.V : ℕ) : ℝ)⁻¹ * Complex.re (∑ v : Γ'.V,
        ⟪lp.single 2 v (1 : ℂ),
          ((graphJacobiOp hfin hdeg hb ha) ^ k) (lp.single 2 v (1 : ℂ))⟫_ℂ) := by
  rw [graphEigenvalueCountingMeasure, Matrix.integral_pow_spectralMeasure]
  change ((Fintype.card Γ'.V : ℕ) : ℝ)⁻¹ * Complex.re ((graphJacobiMatrix Γ' J' ^ k).trace) = _
  congr 2
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  let e := graphL2EquivEuclideanSpace Γ'.V
  have hinner : ⟪lp.single 2 v (1 : ℂ),
      ((graphJacobiOp hfin hdeg hb ha) ^ k) (lp.single 2 v (1 : ℂ))⟫_ℂ =
      ⟪e (lp.single 2 v (1 : ℂ)),
        e (((graphJacobiOp hfin hdeg hb ha) ^ k) (lp.single 2 v (1 : ℂ)))⟫_ℂ :=
    (e.inner_map_map _ _).symm
  rw [hinner, graphL2EquivEuclideanSpace_single,
    graphL2EquivEuclideanSpace_graphJacobiOp_pow, graphL2EquivEuclideanSpace_single,
    PiLp.inner_apply]
  have hsingle (x : Γ'.V) :
      ⟪(EuclideanSpace.single v (1 : ℂ)).ofLp x,
        (Matrix.toEuclideanCLM (n := Γ'.V) (𝕜 := ℂ) ((graphJacobiMatrix Γ' J') ^ k)
          (EuclideanSpace.single v (1 : ℂ))).ofLp x⟫_ℂ =
        if x = v then ((graphJacobiMatrix Γ' J') ^ k) v v else 0 := by
    rw [Matrix.ofLp_toEuclideanCLM]
    by_cases hx : x = v
    · subst hx; simp [EuclideanSpace.single, Matrix.mulVec_single]
    · simp [EuclideanSpace.single, hx]
  simp_rw [hsingle]
  simp [Matrix.diag_apply]

end GraphJacobiOperators

end Papers.arxiv_2011_05770
