module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael J. Curran, Leo Goldmakher,
   "Khovanskii's theorem and effective results on sumset structure", arXiv:2009.02140
   (Discrete Analysis 2021:27, DOI 10.19086/da.28814), https://arxiv.org/abs/2009.02140.
   Original paper copyright (c) 2020-2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatticePolytope.NormalizedVolume
public import PaperLib.Combinatorics.LatticePolytope.SimplicialEhrhart
public import PaperLib.Geometry.Convex.Homothetic
public import Mathlib.RingTheory.PowerSeries.Basic

import PaperLib.Geometry.Convex.MinkowskiCaratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lifted Cones, Simplex Vertices, Normalized Volumes, and Cone Shearing

This module formalizes the convex hull $\Delta_A \subseteq \mathbb{R}^d$, extreme-point vertex
finset, difference-set lattice generation, unconditional normalized lattice volume integrality,
lifted cone $\mathcal{C}_A \subseteq \mathbb{Z}^d \times \mathbb{Z}$, sumset cardinality
generating series $\mathcal{C}_A(t)$, integer finset translations, and height-preserving
cone-shearing automorphisms from Sections 2 and 3 of Michael J. Curran and Leo Goldmakher,
*Khovanskii's Theorem and Effective Results on Sumset Structure* (`arXiv:2009.02140`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2009_02140.convexHullA`, `Papers.arxiv_2009_02140.simplexVertices`,
  `Papers.arxiv_2009_02140.GeneratesIntLattice`: convex hull $\Delta_A \subseteq \mathbb{R}^d$,
  extreme-point vertex finset of $\Delta_A$, and difference-set generation of $\mathbb{Z}^d$.
- `Papers.arxiv_2009_02140.normalizedVolumeNat`,
  `Papers.arxiv_2009_02140.cast_normalizedVolumeNat`: integer normalized lattice volume
  $\mathrm{vol}(\Delta_A) \cdot d! \in \mathbb{N}$ and unconditional exact cast identity over
  $\mathbb{R}$.
- `Papers.arxiv_2009_02140.liftPoint`, `Papers.arxiv_2009_02140.pointHeight`,
  `Papers.arxiv_2009_02140.coneOver`, `Papers.arxiv_2009_02140.cardGenSeries`: lifted
  generators $\widetilde{\bm{a}} = (\bm{a}, 1)$, height projection, cone $\mathcal{C}_A$, and
  sumset cardinality generating series $\mathcal{C}_A(t)$.
- `Papers.arxiv_2009_02140.translateFinset`, `Papers.arxiv_2009_02140.shearCone`: finset
  translation $A - \bm{v}_0$ and height-preserving shearing automorphism
  $(\bm{x}, h) \mapsto (\bm{x} - h \bm{v}_0, h)$.

## Source correspondence

- Section 2, Definition 1, and Eq. (4): `convexHullA`, `GeneratesIntLattice`, `simplexVertices`,
  `liftPoint`, `pointHeight`, `coneOver`, `cardGenSeries`, `mem_coneOver_iff_mem_nsmul`,
  `ncard_coneOver_height_eq_card_nsmul`.
- Section 3: `normalizedVolumeNat`, `cast_normalizedVolumeNat`, `translateFinset`, `shearCone`,
  `shearCone_mem_coneOver`.
-/

public section

namespace Papers.arxiv_2009_02140

open scoped Finset Pointwise Polynomial

/-! ### 1. Convex Hull, Simplex Vertices, Normalized Volume, and Lattice Generation -/

/-- The convex hull $\Delta_A = \mathrm{conv}(A) \subseteq \mathbb{R}^d$ of
$A \subseteq \mathbb{Z}^d$. -/
def convexHullA {d : ℕ} (A : Finset (Fin d → ℤ)) : Set (Fin d → ℝ) :=
  LatticePolytope.latticePolytope A

/-- Definitional characterization of `convexHullA`. -/
theorem convexHullA_def {d : ℕ} (A : Finset (Fin d → ℤ)) :
    convexHullA A = LatticePolytope.latticePolytope A := by rfl

/-- Membership in `convexHullA A` unfolds to the real convex hull of $A$. -/
@[simp, grind =] theorem mem_convexHullA {d : ℕ} {A : Finset (Fin d → ℤ)} {x : Fin d → ℝ} :
    x ∈ convexHullA A ↔
      x ∈ convexHull ℝ (LatticePolytope.intCast '' (A : Set (Fin d → ℤ))) := by
  rfl

/-- `convexHullA A` is convex over $\mathbb{R}$. -/
theorem convex_convexHullA {d : ℕ} (A : Finset (Fin d → ℤ)) : Convex ℝ (convexHullA A) :=
  LatticePolytope.convex_latticePolytope A

/-- `convexHullA A` is compact in $\mathbb{R}^d$. -/
theorem isCompact_convexHullA {d : ℕ} (A : Finset (Fin d → ℤ)) : IsCompact (convexHullA A) :=
  LatticePolytope.isCompact_latticePolytope A

/-- `convexHullA A` is bounded in $\mathbb{R}^d$. -/
theorem isBounded_convexHullA {d : ℕ} (A : Finset (Fin d → ℤ)) :
    Bornology.IsBounded (convexHullA A) := LatticePolytope.isBounded_latticePolytope A

/-- Every element of $A$ embeds into `convexHullA A`. -/
theorem intCast_mem_convexHullA {d : ℕ} {A : Finset (Fin d → ℤ)} {a : Fin d → ℤ} (ha : a ∈ A) :
    LatticePolytope.intCast a ∈ convexHullA A := LatticePolytope.intCast_mem_latticePolytope ha

/-- The normalized lattice volume $\mathrm{vol}(\Delta_A) \cdot d! \in \mathbb{N}$ of the convex
hull $\Delta_A \subseteq \mathbb{R}^d$ of $A \subseteq \mathbb{Z}^d$. -/
noncomputable def normalizedVolumeNat {d : ℕ} (A : Finset (Fin d → ℤ)) : ℕ :=
  ⌊MeasureTheory.Measure.real MeasureTheory.volume (convexHullA A) * (d.factorial : ℝ)⌋₊

/-- Definitional characterization of `normalizedVolumeNat`. -/
theorem normalizedVolumeNat_def {d : ℕ} (A : Finset (Fin d → ℤ)) :
    normalizedVolumeNat A =
      ⌊MeasureTheory.Measure.real MeasureTheory.volume (convexHullA A) * (d.factorial : ℝ)⌋₊ := by
  rfl

/-- Unconditional integrality of normalized lattice polytope volume: for every finite subset
$A \subseteq \mathbb{Z}^d$, $\mathrm{vol}(\Delta_A) \cdot d!$ equals
`(normalizedVolumeNat A : ℝ)`. -/
@[simp] theorem cast_normalizedVolumeNat {d : ℕ} (A : Finset (Fin d → ℤ)) :
    (normalizedVolumeNat A : ℝ) =
      MeasureTheory.Measure.real MeasureTheory.volume (convexHullA A) * (d.factorial : ℝ) := by
  let P : Set (Fin d → ℝ) := LatticePolytope.latticePolytope A
  have hnorm : MeasureTheory.Measure.real MeasureTheory.volume (convexHullA A) *
      (d.factorial : ℝ) = LatticePolytope.normalizedVolume P := by
    rw [convexHullA_def, LatticePolytope.normalizedVolume_def, Fintype.card_fin, mul_comm]
  rw [normalizedVolumeNat_def, hnorm]
  by_cases hA : A.Nonempty
  · by_cases hlt : LatticePolytope.affineDim P < Fintype.card (Fin d)
    · rw [LatticePolytope.normalizedVolume_eq_zero_of_affineDim_lt hlt]; simp
    · have hdim : LatticePolytope.affineDim P = Fintype.card (Fin d) :=
        le_antisymm (LatticePolytope.affineDim_le_card P) (Nat.not_lt.mp hlt)
      have hvol := LatticePolytope.normalizedVolume_eq_eval_one_hStarPoly
        (LatticePolytope.isCompact_latticePolytope A)
        (LatticePolytope.convex_latticePolytope A)
        (LatticePolytope.hasEhrhartRationalSeries_latticePolytope hA) hdim
      let q : ℝ[X] := LatticePolytope.hStarPoly P
      have hint : ∀ j : ℕ, ∃ c : ℤ, q.coeff j = (c : ℝ) :=
        LatticePolytope.exists_int_coeff_hStarPoly P
      let c : ℕ → ℤ := fun j ↦ (hint j).choose
      have hc : ∀ j : ℕ, q.coeff j = (c j : ℝ) := fun j ↦ (hint j).choose_spec
      let Z : ℤ := ∑ j ∈ Finset.range (q.natDegree + 1), c j
      have heval : q.eval 1 = (Z : ℝ) := by
        rw [Polynomial.eval_eq_sum_range]
        simp only [one_pow, mul_one, hc, Z, Int.cast_sum]
      have hZ_eq : LatticePolytope.normalizedVolume P = (Z : ℝ) := hvol.trans heval
      have hZ_nn : 0 ≤ Z := by
        have hR : (0 : ℝ) ≤ (Z : ℝ) := hZ_eq ▸ LatticePolytope.normalizedVolume_nonneg P
        exact_mod_cast hR
      have hZ_nat : LatticePolytope.normalizedVolume P = (Z.toNat : ℝ) := by
        rw [hZ_eq, ← Int.cast_natCast, Int.toNat_of_nonneg hZ_nn]
      rw [hZ_nat, Nat.floor_natCast]
  · have hemp : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    have hP : P = ∅ := by simp [P, hemp]
    rw [hP, LatticePolytope.normalizedVolume_empty]; simp

/-- Difference-set generation of $\mathbb{Z}^d$: $A - A$ generates $\mathbb{Z}^d$ additively. -/
def GeneratesIntLattice {d : ℕ} (A : Finset (Fin d → ℤ)) : Prop :=
  AddSubgroup.closure ((A : Set (Fin d → ℤ)) - (A : Set (Fin d → ℤ))) = ⊤

/-- Definitional characterization of `GeneratesIntLattice`. -/
theorem generatesIntLattice_def {d : ℕ} (A : Finset (Fin d → ℤ)) :
    GeneratesIntLattice A =
      (AddSubgroup.closure ((A : Set (Fin d → ℤ)) - (A : Set (Fin d → ℤ))) = ⊤) := by rfl

/-- Equivalence characterization of `GeneratesIntLattice`. -/
@[grind =] theorem generatesIntLattice_iff {d : ℕ} {A : Finset (Fin d → ℤ)} :
    GeneratesIntLattice A ↔
      AddSubgroup.closure ((A : Set (Fin d → ℤ)) - (A : Set (Fin d → ℤ))) = ⊤ := by rfl

/-- When $0 \in A$, difference-set generation is equivalent to $A$ generating $\mathbb{Z}^d$. -/
theorem generatesIntLattice_iff_closure_eq_top_of_zero_mem {d : ℕ} {A : Finset (Fin d → ℤ)}
    (h0 : (0 : Fin d → ℤ) ∈ A) :
    GeneratesIntLattice A ↔ AddSubgroup.closure (A : Set (Fin d → ℤ)) = ⊤ := by
  have hcl : AddSubgroup.closure ((A : Set (Fin d → ℤ)) - (A : Set (Fin d → ℤ))) =
      AddSubgroup.closure (A : Set (Fin d → ℤ)) := by
    apply le_antisymm
    · rw [AddSubgroup.closure_le]; rintro _ ⟨a, ha, b, hb, rfl⟩
      exact sub_mem (AddSubgroup.subset_closure ha) (AddSubgroup.subset_closure hb)
    · rw [AddSubgroup.closure_le]; intro a ha
      exact AddSubgroup.subset_closure ⟨a, ha, 0, h0, sub_zero a⟩
  rw [generatesIntLattice_iff, hcl]

/-- The finset of vertices of $\Delta_A$, consisting of those $v \in A$ whose real embedding is
an extreme point of $\Delta_A$. -/
noncomputable def simplexVertices {d : ℕ} (A : Finset (Fin d → ℤ)) : Finset (Fin d → ℤ) :=
  @Finset.filter (Fin d → ℤ)
    (fun v ↦ LatticePolytope.intCast v ∈ (convexHullA A).extremePoints ℝ) (Classical.decPred _) A

/-- Definitional characterization of `simplexVertices`. -/
theorem simplexVertices_def {d : ℕ} (A : Finset (Fin d → ℤ)) :
    simplexVertices A = @Finset.filter (Fin d → ℤ)
      (fun v ↦ LatticePolytope.intCast v ∈ (convexHullA A).extremePoints ℝ)
      (Classical.decPred _) A := by rfl

/-- Membership characterization for `simplexVertices A`. -/
@[simp, grind =] theorem mem_simplexVertices {d : ℕ} {A : Finset (Fin d → ℤ)} {v : Fin d → ℤ} :
    v ∈ simplexVertices A ↔
      v ∈ A ∧ LatticePolytope.intCast v ∈ (convexHullA A).extremePoints ℝ := by
  rw [simplexVertices_def, @Finset.mem_filter]

/-- Every vertex of $\Delta_A$ belongs to $A$. -/
theorem simplexVertices_subset {d : ℕ} (A : Finset (Fin d → ℤ)) : simplexVertices A ⊆ A :=
  fun _ hv ↦ (mem_simplexVertices.mp hv).1

/-- The real embeddings of `simplexVertices A` are the extreme points of `convexHullA A`. -/
theorem image_intCast_simplexVertices {d : ℕ} (A : Finset (Fin d → ℤ)) :
    LatticePolytope.intCast '' (simplexVertices A : Set (Fin d → ℤ)) =
      (convexHullA A).extremePoints ℝ := by
  ext x; simp only [Set.mem_image, Finset.mem_coe, mem_simplexVertices]
  refine ⟨by rintro ⟨v, hv, rfl⟩; exact hv.2, fun hx ↦ ?_⟩
  obtain ⟨v, hvA, rfl⟩ := extremePoints_convexHull_subset hx
  exact ⟨v, ⟨hvA, hx⟩, rfl⟩

/-- `simplexVertices A` has the same convex hull as $A$. -/
@[simp] theorem convexHullA_simplexVertices {d : ℕ} (A : Finset (Fin d → ℤ)) :
    convexHullA (simplexVertices A) = convexHullA A := by
  rw [convexHullA_def, LatticePolytope.latticePolytope_def, image_intCast_simplexVertices]
  exact (isCompact_convexHullA A).convexHull_extremePoints (convex_convexHullA A)

/-- When $\Delta_A$ is a $d$-dimensional simplex, `simplexVertices A` has cardinality $d + 1$. -/
theorem card_simplexVertices_of_isSimplex {d : ℕ} {A : Finset (Fin d → ℤ)}
    (hSimp : Convex.IsSimplex (convexHullA A)) : #(simplexVertices A) = d + 1 := by
  obtain ⟨s, hs⟩ := Convex.isSimplex_iff.mp hSimp
  have hncard : ((convexHullA A).extremePoints ℝ).ncard = d + 1 := by
    rw [hs, Convex.extremePoints_closedSimplex,
      Set.ncard_range_of_injective s.independent.injective, Nat.card_fin, Module.finrank_fin_fun]
  rwa [← image_intCast_simplexVertices,
    Set.ncard_image_of_injective _ LatticePolytope.intCast_injective,
    Set.ncard_coe_finset] at hncard

/-- When $\Delta_A$ is a $d$-dimensional simplex, `simplexVertices A` is nonempty. -/
theorem simplexVertices_nonempty_of_isSimplex {d : ℕ} {A : Finset (Fin d → ℤ)}
    (hSimp : Convex.IsSimplex (convexHullA A)) : (simplexVertices A).Nonempty := by
  rw [← Finset.card_pos, card_simplexVertices_of_isSimplex hSimp]; exact Nat.succ_pos d

/-- When $\Delta_A$ is a $d$-dimensional simplex, `simplexVertices A` is affinely independent. -/
theorem affineIndependent_simplexVertices_of_isSimplex {d : ℕ} {A : Finset (Fin d → ℤ)}
    (hSimp : Convex.IsSimplex (convexHullA A)) :
    AffineIndependent ℝ (fun v : simplexVertices A ↦ LatticePolytope.intCast v.1) := by
  obtain ⟨s, hs⟩ := Convex.isSimplex_iff.mp hSimp
  have hex : (convexHullA A).extremePoints ℝ = Set.range s.points := by
    rw [hs, Convex.extremePoints_closedSimplex]
  have hmem : ∀ v : simplexVertices A, ∃ i, s.points i = LatticePolytope.intCast v.1 :=
    fun v ↦ by have hv := (mem_simplexVertices.mp v.2).2; rwa [hex, Set.mem_range] at hv
  let f : simplexVertices A → Fin (Module.finrank ℝ (Fin d → ℝ) + 1) :=
    fun v ↦ (hmem v).choose
  have hf : ∀ v, s.points (f v) = LatticePolytope.intCast v.1 := fun v ↦ (hmem v).choose_spec
  have hfinj : Function.Injective f := fun v₁ v₂ heq ↦ Subtype.ext <|
    LatticePolytope.intCast_injective ((hf v₁).symm.trans ((congrArg s.points heq).trans (hf v₂)))
  rw [show (fun v : simplexVertices A ↦ LatticePolytope.intCast v.1) = s.points ∘ f from
    funext fun v ↦ (hf v).symm]
  exact s.independent.comp_embedding ⟨f, hfinj⟩

/-- Any enumeration $v : \mathrm{Fin}(d + 1) \to \mathbb{Z}^d$ of the extreme points of $\Delta_A$
has image `simplexVertices A`. -/
theorem image_univ_eq_simplexVertices {d : ℕ} {A : Finset (Fin d → ℤ)}
    (v : Fin (d + 1) → Fin d → ℤ)
    (hrange : Set.range (fun i ↦ LatticePolytope.intCast (v i)) =
      (convexHullA A).extremePoints ℝ) :
    Finset.univ.image v = simplexVertices A := by
  ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_simplexVertices]
  refine ⟨?_, fun ⟨_, hzext⟩ ↦ ?_⟩
  · rintro ⟨i, rfl⟩
    have hmem : LatticePolytope.intCast (v i) ∈ (convexHullA A).extremePoints ℝ := by
      rw [← hrange]; exact ⟨i, rfl⟩
    obtain ⟨w, hwA, hw⟩ := extremePoints_convexHull_subset hmem
    exact ⟨LatticePolytope.intCast_injective hw ▸ hwA, hmem⟩
  · rw [← hrange] at hzext; rcases hzext with ⟨i, hi⟩
    exact ⟨i, LatticePolytope.intCast_injective hi⟩

/-- Equivalence $\mathrm{Fin}(d + 1) \simeq \mathrm{simplexVertices}\, A$ induced by an affinely
independent enumeration of the extreme points of $\Delta_A$. -/
noncomputable def simplexVerticesEquiv {d : ℕ} {A : Finset (Fin d → ℤ)}
    (v : Fin (d + 1) → Fin d → ℤ)
    (hAff : AffineIndependent ℝ (fun i ↦ LatticePolytope.intCast (v i)))
    (hrange : Set.range (fun i ↦ LatticePolytope.intCast (v i)) =
      (convexHullA A).extremePoints ℝ) :
    Fin (d + 1) ≃ simplexVertices A :=
  Equiv.ofBijective
    (fun i ↦ ⟨v i, by
      rw [← image_univ_eq_simplexVertices v hrange]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    ⟨fun i j hij ↦ hAff.injective (congrArg LatticePolytope.intCast (Subtype.mk.inj hij)),
     fun ⟨z, hz⟩ ↦ by
       rw [← image_univ_eq_simplexVertices v hrange, Finset.mem_image] at hz
       rcases hz with ⟨i, _, rfl⟩; exact ⟨i, rfl⟩⟩

/-- Underlying vertex of `simplexVerticesEquiv`. -/
@[simp, grind =] theorem simplexVerticesEquiv_apply_coe {d : ℕ} {A : Finset (Fin d → ℤ)}
    (v : Fin (d + 1) → Fin d → ℤ)
    (hAff : AffineIndependent ℝ (fun i ↦ LatticePolytope.intCast (v i)))
    (hrange : Set.range (fun i ↦ LatticePolytope.intCast (v i)) =
      (convexHullA A).extremePoints ℝ)
    (i : Fin (d + 1)) : (simplexVerticesEquiv v hAff hrange i).1 = v i := by rfl

private lemma affineIndependent_two_fin_one {b : ℝ} (hb : b ≠ 0) :
    AffineIndependent ℝ (![![(0 : ℝ)], ![b]] : Fin 2 → Fin 1 → ℝ) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 2), Fintype.linearIndependent_iff]
  intro c hc ⟨i, hi⟩
  have hi1 : i = 1 := by fin_cases i <;> simp_all
  subst hi1; have h0 := congrFun hc 0
  have huniv : (Finset.univ : Finset {j : Fin 2 // j ≠ 0}) = {⟨1, by decide⟩} := by
    ext ⟨j, hj⟩
    simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
    fin_cases j
    · exact False.elim (hj rfl)
    · rfl
  rw [huniv, Finset.sum_singleton] at h0
  simpa [hb] using h0

/-- Any finite subset $A \subseteq [0, b] \cap \mathbb{Z}^1$ ($b > 0$) containing $0$ and $b$ has
a $1$-dimensional simplex as its convex hull. -/
theorem isSimplex_convexHullA_fin_one_of_zero_of_max {A : Finset (Fin 1 → ℤ)} {b : ℕ} (hb : 0 < b)
    (h0 : ![0] ∈ A) (hbA : ![(b : ℤ)] ∈ A) (hle : ∀ z ∈ A, 0 ≤ z 0 ∧ z 0 ≤ (b : ℤ)) :
    Convex.IsSimplex (convexHullA A) := by
  rw [Convex.isSimplex_iff]
  let e : Fin (Module.finrank ℝ (Fin 1 → ℝ) + 1) ≃ Fin 2 :=
    finCongr (by rw [Module.finrank_fin_fun])
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  refine ⟨⟨![![(0 : ℝ)], ![(b : ℝ)]] ∘ e,
    (affineIndependent_two_fin_one hb_ne).comp_embedding e.toEmbedding⟩, ?_⟩
  rw [Affine.Simplex.closedSimplex_def, Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
  have hrange : Set.range (![![(0 : ℝ)], ![(b : ℝ)]] : Fin 2 → Fin 1 → ℝ) =
      {LatticePolytope.intCast ![0], LatticePolytope.intCast ![(b : ℤ)]} := by
    ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨j, rfl⟩; fin_cases j
      · exact Or.inl (by ext i; rw [Subsingleton.elim i 0]; simp [LatticePolytope.intCast_apply])
      · exact Or.inr (by ext i; rw [Subsingleton.elim i 0]; simp [LatticePolytope.intCast_apply])
    · rintro (rfl | rfl)
      · exact ⟨0, by ext i; rw [Subsingleton.elim i 0]; simp [LatticePolytope.intCast_apply]⟩
      · exact ⟨1, by ext i; rw [Subsingleton.elim i 0]; simp [LatticePolytope.intCast_apply]⟩
  rw [hrange]
  apply le_antisymm
  · refine convexHull_min ?_ (convex_convexHull _ _)
    rintro _ ⟨z, hz, rfl⟩
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
    have hz0 : (0 : ℝ) ≤ (z 0 : ℝ) := by exact_mod_cast (hle z hz).1
    have hzb : (z 0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (hle z hz).2
    let t : ℝ := (z 0 : ℝ) / (b : ℝ)
    have ht0 : 0 ≤ t := div_nonneg hz0 hb_pos.le
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hb_pos).mpr hzb)
    have hcomb : LatticePolytope.intCast z =
        (1 - t) • LatticePolytope.intCast ![0] + t • LatticePolytope.intCast ![(b : ℤ)] := by
      ext i; rw [Subsingleton.elim i 0]
      simp only [LatticePolytope.intCast_apply, Matrix.cons_val_zero, Int.cast_zero,
        Int.cast_natCast, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_zero, zero_add, t]
      exact (div_mul_cancel₀ _ hb_ne).symm
    rw [hcomb]
    exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (Or.inl rfl))
      (subset_convexHull ℝ _ (Or.inr rfl)) ht1 ht0 (sub_add_cancel 1 t)
  · refine convexHull_mono ?_
    rintro x (rfl | rfl)
    · exact ⟨![0], h0, rfl⟩
    · exact ⟨![(b : ℤ)], hbA, rfl⟩

/-- For any finite subset $A \subseteq [0, b] \cap \mathbb{Z}^1$ ($b > 0$) containing $0$ and $b$,
the vertex finset of $\Delta_A$ is $\{0, b\}$. -/
theorem simplexVertices_fin_one_of_zero_of_max {A : Finset (Fin 1 → ℤ)} {b : ℕ} (hb : 0 < b)
    (h0 : ![0] ∈ A) (hbA : ![(b : ℤ)] ∈ A) (hle : ∀ z ∈ A, 0 ≤ z 0 ∧ z 0 ≤ (b : ℤ)) :
    simplexVertices A = {![0], ![(b : ℤ)]} := by
  have hSimp := isSimplex_convexHullA_fin_one_of_zero_of_max hb h0 hbA hle
  have hsub : simplexVertices A ⊆ {![0], ![(b : ℤ)]} := fun z hz ↦ by
    obtain ⟨hzA, hext⟩ := mem_simplexVertices.mp hz
    obtain ⟨hz0, hzb⟩ := hle z hzA
    by_cases h1 : z 0 = 0
    · exact Finset.mem_insert.mpr (Or.inl (by ext i; rw [Subsingleton.elim i 0]; simp [h1]))
    · by_cases h2 : z 0 = (b : ℤ)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
          (by ext i; rw [Subsingleton.elim i 0]; simp [h2])))
      · exfalso
        have hpos : 0 < z 0 := by omega
        have hlt : z 0 < (b : ℤ) := by omega
        let t : ℝ := (z 0 : ℝ) / (b : ℝ)
        have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
        have ht0 : 0 < t := div_pos (by exact_mod_cast hpos) hbR
        have ht1 : 0 < 1 - t := sub_pos.mpr ((div_lt_one hbR).mpr (by exact_mod_cast hlt))
        have hmid : LatticePolytope.intCast z ∈ openSegment ℝ
            (LatticePolytope.intCast ![0]) (LatticePolytope.intCast ![(b : ℤ)]) := by
          refine ⟨1 - t, t, ht1, ht0, sub_add_cancel 1 t, ?_⟩
          ext i; rw [Subsingleton.elim i 0]
          simp only [LatticePolytope.intCast_apply, Matrix.cons_val_zero, Int.cast_zero,
            Int.cast_natCast, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_zero, zero_add, t]
          exact div_mul_cancel₀ _ hbR.ne'
        have heq0 := hext.2 (intCast_mem_convexHullA h0) (intCast_mem_convexHullA hbA) hmid
        have h0R : (0 : ℝ) = (z 0 : ℝ) := by
          simpa [LatticePolytope.intCast_apply] using congrFun heq0 0
        have h0Z : (0 : ℤ) = z 0 := by exact_mod_cast h0R
        exact h1 h0Z.symm
  apply Finset.eq_of_subset_of_card_le hsub
  rw [card_simplexVertices_of_isSimplex hSimp]
  exact Finset.card_insert_le _ _

/-! ### 2. Lifted Points, Cone Over $A$, Generating Series, and Cone Shearing -/

/-- The lift $\widetilde{\bm{a}} = (\bm{a}, 1) \in \mathbb{Z}^d \times \mathbb{Z}$ of
$\bm{a} \in \mathbb{Z}^d$. -/
def liftPoint {d : ℕ} (a : Fin d → ℤ) : (Fin d → ℤ) × ℤ := (a, 1)

/-- Definitional characterization of `liftPoint`. -/
theorem liftPoint_def {d : ℕ} (a : Fin d → ℤ) : liftPoint a = (a, 1) := by rfl

/-- First coordinate of `liftPoint`. -/
@[simp, grind =] theorem liftPoint_fst {d : ℕ} (a : Fin d → ℤ) : (liftPoint a).1 = a := by rfl

/-- Height coordinate of `liftPoint`. -/
@[simp, grind =] theorem liftPoint_snd {d : ℕ} (a : Fin d → ℤ) : (liftPoint a).2 = 1 := by rfl

/-- `liftPoint` is injective. -/
theorem liftPoint_injective {d : ℕ} : Function.Injective (liftPoint (d := d)) :=
  fun _ _ h ↦ (Prod.mk.inj h).1

/-- The height coordinate $h$ of $(\bm{a}, h) \in \mathbb{Z}^d \times \mathbb{Z}$. -/
def pointHeight {d : ℕ} (p : (Fin d → ℤ) × ℤ) : ℤ := p.2

/-- Definitional characterization of `pointHeight`. -/
theorem pointHeight_def {d : ℕ} (p : (Fin d → ℤ) × ℤ) : pointHeight p = p.2 := by rfl

/-- Evaluation of `pointHeight`. -/
@[simp, grind =] theorem pointHeight_apply {d : ℕ} (p : (Fin d → ℤ) × ℤ) :
    pointHeight p = p.2 := by rfl

/-- Every lifted point has height $1$. -/
theorem pointHeight_liftPoint {d : ℕ} (a : Fin d → ℤ) : pointHeight (liftPoint a) = 1 := by rfl

/-- The cone $\mathcal{C}_A = \mathrm{span}_{\mathbb{N}}\{\widetilde{\bm{a}} : \bm{a} \in A\}$
over $A \subseteq \mathbb{Z}^d$. -/
def coneOver {d : ℕ} (A : Finset (Fin d → ℤ)) : AddSubmonoid ((Fin d → ℤ) × ℤ) :=
  AddSubmonoid.closure (liftPoint '' (A : Set (Fin d → ℤ)))

/-- Definitional characterization of `coneOver`. -/
theorem coneOver_def {d : ℕ} (A : Finset (Fin d → ℤ)) :
    coneOver A = AddSubmonoid.closure (liftPoint '' (A : Set (Fin d → ℤ))) := by rfl

/-- Every lifted element $\widetilde{\bm{a}}$ ($\bm{a} \in A$) belongs to `coneOver A`. -/
theorem liftPoint_mem_coneOver {d : ℕ} {A : Finset (Fin d → ℤ)} {a : Fin d → ℤ} (ha : a ∈ A) :
    liftPoint a ∈ coneOver A := AddSubmonoid.subset_closure ⟨a, ha, rfl⟩

/-- Monotonicity of `coneOver` with respect to subset inclusion. -/
theorem coneOver_mono {d : ℕ} {A B : Finset (Fin d → ℤ)} (hAB : A ⊆ B) :
    coneOver A ≤ coneOver B :=
  AddSubmonoid.closure_mono (Set.image_mono (Finset.coe_subset.mpr hAB))

private lemma exists_nsmul_of_mem_coneOver {d : ℕ} {A : Finset (Fin d → ℤ)}
    {p : (Fin d → ℤ) × ℤ} (hp : p ∈ coneOver A) :
    ∃ h : ℕ, p.2 = (h : ℤ) ∧ p.1 ∈ h • A := by
  refine AddSubmonoid.closure_induction ?_ ⟨0, rfl, by simp⟩ ?_ hp
  · rintro _ ⟨a, ha, rfl⟩; exact ⟨1, by simp, by simpa [one_nsmul] using ha⟩
  · rintro x y _ _ ⟨h₁, hx2, hx1⟩ ⟨h₂, hy2, hy1⟩
    exact ⟨h₁ + h₂, by simp [hx2, hy2], by rw [add_nsmul]; exact Finset.add_mem_add hx1 hy1⟩

/-- Every element of `coneOver A` has nonnegative height. -/
theorem pointHeight_nonneg_of_mem_coneOver {d : ℕ} {A : Finset (Fin d → ℤ)}
    {p : (Fin d → ℤ) × ℤ} (hp : p ∈ coneOver A) : 0 ≤ p.2 := by
  obtain ⟨h, hh, _⟩ := exists_nsmul_of_mem_coneOver hp; rw [hh]; exact Nat.cast_nonneg h

/-- Height-slice characterization: $(\bm{a}, h) \in \mathcal{C}_A$ ($h \in \mathbb{N}$) iff
$\bm{a} \in hA$. -/
@[simp, grind =] theorem mem_coneOver_iff_mem_nsmul {d : ℕ} {A : Finset (Fin d → ℤ)}
    {a : Fin d → ℤ} {h : ℕ} : (a, (h : ℤ)) ∈ coneOver A ↔ a ∈ h • A := by
  refine ⟨fun hp ↦ ?_, fun ha ↦ ?_⟩
  · obtain ⟨h', hh', ha'⟩ := exists_nsmul_of_mem_coneOver hp; rwa [← Nat.cast_inj.mp hh'.symm]
  · induction h generalizing a with
    | zero => simp only [zero_nsmul, Finset.mem_zero] at ha; subst ha; exact zero_mem (coneOver A)
    | succ h ih =>
      rcases Finset.mem_add.mp (succ_nsmul A h ▸ ha) with ⟨b, hb, c, hc, rfl⟩
      have hsum : (b, (h : ℤ)) + (c, (1 : ℤ)) = (b + c, ((h + 1 : ℕ) : ℤ)) := by
        ext <;> simp [Nat.cast_add]
      rw [← hsum]; exact add_mem (ih hb) (liftPoint_mem_coneOver hc)

/-- Explicit $\mathbb{N}$-combination characterization of `coneOver A`. -/
theorem mem_coneOver_iff_exists_nsmul {d : ℕ} {A : Finset (Fin d → ℤ)} {p : (Fin d → ℤ) × ℤ} :
    p ∈ coneOver A ↔ ∃ n : A → ℕ, p = ∑ a : A, n a • liftPoint a.1 := by
  refine ⟨fun hp ↦ ?_,
    fun ⟨n, hn⟩ ↦ hn ▸ sum_mem fun a _ ↦ nsmul_mem (liftPoint_mem_coneOver a.2) _⟩
  refine AddSubmonoid.closure_induction ?_ ⟨0, by simp⟩ ?_ hp
  · rintro _ ⟨a, ha, rfl⟩
    refine ⟨fun x ↦ if x.1 = a then 1 else 0, ?_⟩
    rw [Finset.sum_eq_single ⟨a, ha⟩]
    · simp
    · intro b _ hb; simp [show b.1 ≠ a from fun h ↦ hb (Subtype.ext h)]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · rintro x y _ _ ⟨n₁, rfl⟩ ⟨n₂, rfl⟩
    exact ⟨n₁ + n₂, by simp only [Pi.add_apply, add_nsmul, Finset.sum_add_distrib]⟩

/-- Any element of $M \bullet A$ lifts to an ordered $M$-term sum of lifted points from $A$. -/
theorem exists_fin_sum_liftPoint_of_mem_nsmul {d : ℕ} {A : Finset (Fin d → ℤ)} {M : ℕ}
    {α : Fin d → ℤ} (hα : α ∈ M • A) :
    ∃ a : Fin M → (Fin d → ℤ), (∀ i, a i ∈ A) ∧ (α, (M : ℤ)) = ∑ i : Fin M, liftPoint (a i) := by
  induction M generalizing α with
  | zero =>
    simp only [zero_nsmul, Finset.mem_zero] at hα
    exact ⟨Fin.elim0, fun i ↦ i.elim0, by subst hα; simp⟩
  | succ M ih =>
    rcases Finset.mem_add.mp (succ_nsmul A M ▸ hα) with ⟨β, hβ, c, hc, rfl⟩
    obtain ⟨b, hb, hβeq⟩ := ih hβ
    refine ⟨Fin.cons c b, fun i ↦ Fin.cases hc hb i, ?_⟩
    rw [Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ, ← hβeq]
    ext <;> simp [liftPoint, add_comm]

/-- The cardinality generating series $\mathcal{C}_A(t) = \sum_{h \ge 0} |hA| t^h \in
\mathbb{Q}\llbracket t \rrbracket$. -/
def cardGenSeries {d : ℕ} (A : Finset (Fin d → ℤ)) : PowerSeries ℚ :=
  PowerSeries.mk fun h ↦ (#(h • A) : ℚ)

/-- Definitional characterization of `cardGenSeries`. -/
theorem cardGenSeries_def {d : ℕ} (A : Finset (Fin d → ℤ)) :
    cardGenSeries A = PowerSeries.mk fun h ↦ (#(h • A) : ℚ) := by rfl

/-- Coefficient $h$ of `cardGenSeries A` is $|hA|$. -/
@[simp, grind =] theorem coeff_cardGenSeries {d : ℕ} (A : Finset (Fin d → ℤ)) (h : ℕ) :
    PowerSeries.coeff h (cardGenSeries A) = (#(h • A) : ℚ) := PowerSeries.coeff_mk h _

private lemma coneOver_height_eq_image {d : ℕ} (A : Finset (Fin d → ℤ)) (h : ℕ) :
    {p ∈ (coneOver A : Set ((Fin d → ℤ) × ℤ)) | p.2 = (h : ℤ)} =
      (fun a : Fin d → ℤ ↦ (a, (h : ℤ))) ''
        ((h • A : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) := by
  ext ⟨a, k⟩; simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Set.mem_image, Prod.mk.injEq]
  exact ⟨by rintro ⟨hp, rfl⟩; exact ⟨a, mem_coneOver_iff_mem_nsmul.mp hp, rfl, rfl⟩,
    by rintro ⟨b, hb, rfl, hk⟩; subst hk; exact ⟨mem_coneOver_iff_mem_nsmul.mpr hb, rfl⟩⟩

/-- Each height-$h$ slice of `coneOver A` is finite. -/
theorem finite_coneOver_height {d : ℕ} (A : Finset (Fin d → ℤ)) (h : ℕ) :
    {p ∈ (coneOver A : Set ((Fin d → ℤ) × ℤ)) | p.2 = (h : ℤ)}.Finite := by
  rw [coneOver_height_eq_image]; exact (h • A).finite_toSet.image _

/-- The number of cone points in $\mathcal{C}_A$ at height $h \in \mathbb{N}$ equals $|hA|$. -/
theorem ncard_coneOver_height_eq_card_nsmul {d : ℕ} (A : Finset (Fin d → ℤ)) (h : ℕ) :
    {p ∈ (coneOver A : Set ((Fin d → ℤ) × ℤ)) | p.2 = (h : ℤ)}.ncard = #(h • A) := by
  rw [coneOver_height_eq_image,
    Set.ncard_image_of_injective _ (fun _ _ hxy ↦ (Prod.mk.inj hxy).1), Set.ncard_coe_finset]

/-- The integer translate $A - v_0 = \{a - v_0 : a \in A\}$ of $A \subseteq \mathbb{Z}^d$. -/
def translateFinset {d : ℕ} (A : Finset (Fin d → ℤ)) (v₀ : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  A.image (· - v₀)

/-- Definitional characterization of `translateFinset`. -/
theorem translateFinset_def {d : ℕ} (A : Finset (Fin d → ℤ)) (v₀ : Fin d → ℤ) :
    translateFinset A v₀ = A.image (· - v₀) := by rfl

/-- Membership characterization for `translateFinset A v₀`. -/
@[simp, grind =] theorem mem_translateFinset {d : ℕ} {A : Finset (Fin d → ℤ)}
    {v₀ x : Fin d → ℤ} :
    x ∈ translateFinset A v₀ ↔ x + v₀ ∈ A := by
  rw [translateFinset_def, Finset.mem_image]
  exact ⟨fun ⟨a, ha, hax⟩ ↦ by rwa [← hax, sub_add_cancel],
    fun hx ↦ ⟨x + v₀, hx, add_sub_cancel_right x v₀⟩⟩

/-- Subtracting $v_0$ maps elements of $A$ into `translateFinset A v₀`. -/
theorem sub_mem_translateFinset {d : ℕ} {A : Finset (Fin d → ℤ)} {v₀ a : Fin d → ℤ}
    (ha : a ∈ A) : a - v₀ ∈ translateFinset A v₀ := mem_translateFinset.mpr (by simpa using ha)

/-- Translating by $0$ is the identity on finsets. -/
@[simp] theorem translateFinset_zero {d : ℕ} (A : Finset (Fin d → ℤ)) :
    translateFinset A 0 = A := by ext x; simp

/-- Composition of finset translations. -/
@[simp] theorem translateFinset_translateFinset {d : ℕ} (A : Finset (Fin d → ℤ))
    (v₀ w₀ : Fin d → ℤ) :
    translateFinset (translateFinset A v₀) w₀ = translateFinset A (v₀ + w₀) := by
  ext x; simp [add_assoc, add_comm w₀ v₀]

/-- `translateFinset` preserves cardinality. -/
@[simp] theorem card_translateFinset {d : ℕ} (A : Finset (Fin d → ℤ)) (v₀ : Fin d → ℤ) :
    #(translateFinset A v₀) = #A := Finset.card_image_of_injective A sub_left_injective

/-- Iterated sumsets commute with translation: $h(A - v_0) = hA - h v_0$. -/
theorem nsmul_translateFinset {d : ℕ} (A : Finset (Fin d → ℤ)) (v₀ : Fin d → ℤ) (h : ℕ) :
    h • translateFinset A v₀ = translateFinset (h • A) (h • v₀) := by
  induction h with
  | zero => ext x; simp
  | succ h ih =>
    rw [succ_nsmul, succ_nsmul, ih]; ext x
    rw [Finset.mem_add, mem_translateFinset, Finset.mem_add]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, hy, z, hz, rfl⟩; rw [mem_translateFinset] at hy hz
      exact ⟨y + h • v₀, hy, z + v₀, hz, by rw [succ_nsmul]; abel⟩
    · rintro ⟨b, hb, c, hc, hbc⟩
      refine ⟨b - h • v₀, sub_mem_translateFinset hb, c - v₀, sub_mem_translateFinset hc, ?_⟩
      calc (b - h • v₀) + (c - v₀) = (b + c) - (h + 1) • v₀ := by rw [succ_nsmul]; abel
        _ = x := eq_of_sub_eq_zero (by rw [hbc]; abel)

/-- Sumset cardinalities are translation-invariant. -/
@[simp] theorem card_nsmul_translateFinset {d : ℕ} (A : Finset (Fin d → ℤ)) (v₀ : Fin d → ℤ)
    (h : ℕ) : #(h • translateFinset A v₀) = #(h • A) := by
  rw [nsmul_translateFinset, card_translateFinset]

/-- `cardGenSeries` is translation-invariant. -/
@[simp] theorem cardGenSeries_translateFinset {d : ℕ} (A : Finset (Fin d → ℤ))
    (v₀ : Fin d → ℤ) : cardGenSeries (translateFinset A v₀) = cardGenSeries A := by ext h; simp

/-- `GeneratesIntLattice` is translation-invariant. -/
@[simp] theorem generatesIntLattice_translateFinset {d : ℕ} (A : Finset (Fin d → ℤ))
    (v₀ : Fin d → ℤ) :
    GeneratesIntLattice (translateFinset A v₀) ↔ GeneratesIntLattice A := by
  have hdiff : ((translateFinset A v₀ : Set (Fin d → ℤ)) -
      (translateFinset A v₀ : Set (Fin d → ℤ))) =
      (A : Set (Fin d → ℤ)) - (A : Set (Fin d → ℤ)) := by
    ext x; simp only [Set.mem_sub, Finset.mem_coe, mem_translateFinset]
    exact ⟨fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨a + v₀, ha, b + v₀, hb, by rw [← hab]; abel⟩,
      fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨a - v₀, by simpa using ha, b - v₀, by simpa using hb,
        by rw [← hab]; abel⟩⟩
  rw [generatesIntLattice_iff, generatesIntLattice_iff, hdiff]

/-- Translating $A$ by $-v_0$ translates its real convex hull by $-\mathrm{intCast}(v_0)$. -/
theorem convexHullA_translateFinset {d : ℕ} (A : Finset (Fin d → ℤ)) (v₀ : Fin d → ℤ) :
    convexHullA (translateFinset A v₀) = (-LatticePolytope.intCast v₀) +ᵥ convexHullA A := by
  have himg : LatticePolytope.intCast '' (translateFinset A v₀ : Set (Fin d → ℤ)) =
      (-LatticePolytope.intCast v₀) +ᵥ LatticePolytope.intCast '' (A : Set (Fin d → ℤ)) := by
    ext y; simp only [Set.mem_image, Finset.mem_coe, mem_translateFinset, Set.mem_vadd_set,
      vadd_eq_add]
    exact ⟨by rintro ⟨z, hz, rfl⟩; exact ⟨_, ⟨z + v₀, hz, rfl⟩,
        by rw [LatticePolytope.intCast_add]; abel⟩,
      by rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a - v₀, by simpa using ha,
        by rw [LatticePolytope.intCast_sub]; abel⟩⟩
  rw [convexHullA_def, convexHullA_def, LatticePolytope.latticePolytope_def,
    LatticePolytope.latticePolytope_def, himg, convexHull_vadd]

/-- Simpliciality of `convexHullA` is translation-invariant. -/
theorem isSimplex_convexHullA_translateFinset {d : ℕ} (A : Finset (Fin d → ℤ))
    (v₀ : Fin d → ℤ) :
    Convex.IsSimplex (convexHullA (translateFinset A v₀)) ↔ Convex.IsSimplex (convexHullA A) := by
  rw [convexHullA_translateFinset]
  exact ⟨fun h ↦ Convex.isSimplex_of_isHomotheticSet h
    (Convex.isTranslateSet_vadd _ _).symm.isHomotheticSet,
    fun h ↦ Convex.isSimplex_of_isHomotheticSet h
      (Convex.isTranslateSet_vadd _ _).isHomotheticSet⟩

private lemma affineEquiv_image_extremePoints {d : ℕ} (e : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ))
    (s : Set (Fin d → ℝ)) : e '' s.extremePoints ℝ = (e '' s).extremePoints ℝ := by
  ext y; obtain ⟨x, rfl⟩ := e.surjective y
  have hseg : ∀ a b, e '' openSegment ℝ a b = openSegment ℝ (e a) (e b) :=
    fun a b ↦ image_openSegment ℝ e.toAffineMap a b
  rw [e.injective.mem_set_image]
  refine ⟨fun ⟨hxs, hxext⟩ ↦ ⟨⟨x, hxs, rfl⟩, ?_⟩, fun ⟨hmem, hyext⟩ ↦ ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hopen
    rw [← hseg a b, e.injective.mem_set_image] at hopen
    exact congrArg e (hxext ha hb hopen)
  · rw [e.injective.mem_set_image] at hmem
    refine ⟨hmem, fun a ha b hb hopen ↦ e.injective (hyext ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ ?_)⟩
    rw [← hseg a b]; exact ⟨x, hopen, rfl⟩

/-- `simplexVertices` commutes with finset translation. -/
@[simp] theorem simplexVertices_translateFinset {d : ℕ} (A : Finset (Fin d → ℤ))
    (v₀ : Fin d → ℤ) :
    simplexVertices (translateFinset A v₀) = translateFinset (simplexVertices A) v₀ := by
  let e : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ) :=
    AffineEquiv.vaddConst ℝ (-LatticePolytope.intCast v₀)
  have heimg : ∀ S : Set (Fin d → ℝ), (e : (Fin d → ℝ) → (Fin d → ℝ)) '' S =
      (-LatticePolytope.intCast v₀) +ᵥ S := fun S ↦ by
    ext y
    simp only [Set.mem_image, e, AffineEquiv.vaddConst_apply, Set.mem_vadd_set, vadd_eq_add]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, (add_comm _ _).trans hxy⟩,
      fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, (add_comm _ _).trans hxy⟩⟩
  have hext : ((-LatticePolytope.intCast v₀) +ᵥ convexHullA A).extremePoints ℝ =
      (-LatticePolytope.intCast v₀) +ᵥ (convexHullA A).extremePoints ℝ := by
    rw [← heimg (convexHullA A), ← heimg ((convexHullA A).extremePoints ℝ),
      affineEquiv_image_extremePoints]
  ext x; simp only [mem_simplexVertices, mem_translateFinset, convexHullA_translateFinset, hext,
    Set.mem_vadd_set, vadd_eq_add]
  refine ⟨fun ⟨hxA, y, hy, hyx⟩ ↦ ⟨hxA, ?_⟩, fun ⟨hxA, hxext⟩ ↦ ⟨hxA, ?_⟩⟩
  · have hy_eq : y = LatticePolytope.intCast (x + v₀) := by
      rw [LatticePolytope.intCast_add]
      calc y = -LatticePolytope.intCast v₀ + y + LatticePolytope.intCast v₀ := by abel
        _ = LatticePolytope.intCast x + LatticePolytope.intCast v₀ := by rw [hyx]
    rwa [← hy_eq]
  · exact ⟨LatticePolytope.intCast (x + v₀), hxext, by rw [LatticePolytope.intCast_add]; abel⟩

/-- Real Lebesgue volume of `convexHullA` is translation-invariant. -/
@[simp] theorem volume_real_convexHullA_translateFinset {d : ℕ} (A : Finset (Fin d → ℤ))
    (v₀ : Fin d → ℤ) :
    MeasureTheory.Measure.real MeasureTheory.volume (convexHullA (translateFinset A v₀)) =
      MeasureTheory.Measure.real MeasureTheory.volume (convexHullA A) := by
  rw [convexHullA_translateFinset, MeasureTheory.Measure.real, MeasureTheory.Measure.real,
    MeasureTheory.measure_vadd]

/-- Normalized integer lattice volume is translation-invariant. -/
@[simp] theorem normalizedVolumeNat_translateFinset {d : ℕ} (A : Finset (Fin d → ℤ))
    (v₀ : Fin d → ℤ) :
    normalizedVolumeNat (translateFinset A v₀) = normalizedVolumeNat A := by
  rw [normalizedVolumeNat_def, normalizedVolumeNat_def, volume_real_convexHullA_translateFinset]

/-- The height-preserving cone-shearing additive automorphism
$(\bm{x}, h) \mapsto (\bm{x} - h \bm{v}_0, h)$ on $\mathbb{Z}^d \times \mathbb{Z}$. -/
def shearCone {d : ℕ} (v₀ : Fin d → ℤ) : ((Fin d → ℤ) × ℤ) ≃+ ((Fin d → ℤ) × ℤ) where
  toFun p := (p.1 - p.2 • v₀, p.2)
  invFun q := (q.1 + q.2 • v₀, q.2)
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp
  map_add' p q := Prod.ext (funext fun i ↦ by
    change (p.1 i + q.1 i) - (p.2 + q.2) * v₀ i =
      (p.1 i - p.2 * v₀ i) + (q.1 i - q.2 * v₀ i); ring) rfl

/-- Evaluation of `shearCone`. -/
@[grind =] theorem shearCone_apply {d : ℕ} (v₀ : Fin d → ℤ) (p : (Fin d → ℤ) × ℤ) :
    shearCone v₀ p = (p.1 - p.2 • v₀, p.2) := by rfl

/-- The inverse of `shearCone v₀` is `shearCone (-v₀)`. -/
@[simp] theorem shearCone_symm {d : ℕ} (v₀ : Fin d → ℤ) :
    (shearCone v₀).symm = shearCone (-v₀) := by ext p <;> simp [shearCone]

/-- Shearing by $v_0$ and $-v_0$ cancels. -/
@[simp] theorem shearCone_neg_apply {d : ℕ} (v₀ : Fin d → ℤ) (p : (Fin d → ℤ) × ℤ) :
    shearCone (-v₀) (shearCone v₀ p) = p := by rw [← shearCone_symm, AddEquiv.symm_apply_apply]

/-- First coordinate of `shearCone`. -/
@[simp, grind =] theorem shearCone_fst {d : ℕ} (v₀ : Fin d → ℤ) (p : (Fin d → ℤ) × ℤ) :
    (shearCone v₀ p).1 = p.1 - p.2 • v₀ := by rfl

/-- Height preservation of `shearCone`. -/
@[simp, grind =] theorem shearCone_snd {d : ℕ} (v₀ : Fin d → ℤ) (p : (Fin d → ℤ) × ℤ) :
    (shearCone v₀ p).2 = p.2 := by rfl

/-- `shearCone v₀` maps $\widetilde{\bm{a}}$ to $\widetilde{\bm{a} - \bm{v}_0}$. -/
@[simp] theorem shearCone_liftPoint {d : ℕ} (v₀ a : Fin d → ℤ) :
    shearCone v₀ (liftPoint a) = liftPoint (a - v₀) := by ext <;> simp [liftPoint]

/-- `shearCone v₀` maps `coneOver A` onto `coneOver (translateFinset A v₀)`. -/
@[simp, grind =] theorem shearCone_mem_coneOver {d : ℕ} {A : Finset (Fin d → ℤ)} (v₀ : Fin d → ℤ)
    {p : (Fin d → ℤ) × ℤ} :
    shearCone v₀ p ∈ coneOver (translateFinset A v₀) ↔ p ∈ coneOver A := by
  have hfwd : ∀ {B : Finset (Fin d → ℤ)} (w : Fin d → ℤ) {q : (Fin d → ℤ) × ℤ},
      q ∈ coneOver B → shearCone w q ∈ coneOver (translateFinset B w) := by
    intro B w q hq; refine AddSubmonoid.closure_induction ?_ ?_ ?_ hq
    · rintro _ ⟨a, ha, rfl⟩; rw [shearCone_liftPoint]
      exact liftPoint_mem_coneOver (sub_mem_translateFinset ha)
    · rw [map_zero]; exact zero_mem _
    · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
  refine ⟨fun hp ↦ ?_, hfwd v₀⟩; have hback := hfwd (-v₀) hp
  rwa [shearCone_neg_apply, translateFinset_translateFinset, add_neg_cancel,
    translateFinset_zero] at hback

end Papers.arxiv_2009_02140
