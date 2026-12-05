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

public import Papers.arxiv_2009_02140.ResidueMinimal

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local-Global Sumset Structure for Simplicial Convex Hulls

This module formalizes the explicit minimal-element description of iterated sumsets $hA$ for all
$h \in \mathbb{N}$, vertex tangent cones $T_{\bm{v}}(A)$, the double-union decomposition of
tangent cones over minimal cone elements, the concrete $\{0, 1, 3, 4\}$ vs. $\{0, 1, 2, 3, 4\}$
projection example, the shearing symmetry of minimal elements across vertices, and the effective
local-global structure theorem $hA = \bigcap_{i = 1}^{d + 1} (h \bm{v}_i + T_{\bm{v}_i}(A))$ for
$h \ge \mathrm{vol}(\Delta_A) \cdot (d + 1)! - 2 - 2d$ from Section 4 and Theorem 1.3 of
Michael J. Curran and Leo Goldmakher, *Khovanskii's Theorem and Effective Results on Sumset
Structure* (`arXiv:2009.02140`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2009_02140.explicit_sumsets_simplex`,
  `Papers.arxiv_2009_02140.explicit_sumsets_simplex_indexed`: explicit description of $hA$ for
  all $h \in \mathbb{N}$ in terms of minimal elements of $\mathcal{C}_A$ and vertices of
  $\Delta_A$.
- `Papers.arxiv_2009_02140.tangentCone`,
  `Papers.arxiv_2009_02140.nsmul_subset_iInter_vadd_tangentCone`,
  `Papers.arxiv_2009_02140.tangentCone_eq_biUnion_minimal`: vertex tangent cones
  $T_{\bm{v}}(A) = \bigcup_{k \ge 0} k(A - \bm{v})$, unconditional forward inclusion, and
  double-union decomposition over $\Pi_{\bm{v}}$ and minimal elements.
- `Papers.arxiv_2009_02140.tangentConeExampleA`,
  `Papers.arxiv_2009_02140.tangentConeExampleB`,
  `Papers.arxiv_2009_02140.tangentCone_tangentConeExampleA_eq_B_zero`,
  `Papers.arxiv_2009_02140.tangentCone_tangentConeExampleA_eq_B_four`,
  `Papers.arxiv_2009_02140.minimalInResidue_tangentConeExampleA_two_two`: equality of endpoint
  tangent cones for $\{0, 1, 3, 4\}$ and $\{0, 1, 2, 3, 4\}$ alongside the two distinct minimal
  elements $(2, 2)$ and $(6, 2)$ in $\mathcal{C}_{\{0, 1, 3, 4\}}$.
- `Papers.arxiv_2009_02140.shearCone_isMinimalInResidue_sub_liftPoint`,
  `Papers.arxiv_2009_02140.minimalInResidueShearEquiv`: shearing bijection
  $(\bm{g}, H) \mapsto (\bm{g} - H \bm{v}_i, H)$ between minimal elements of
  $\mathcal{S}_{\bm{\pi}}$ and $\mathcal{S}_{\bm{\pi} - \widetilde{\bm{v}}_i, i}$.
- `Papers.arxiv_2009_02140.simplex_sumset_structure`,
  `Papers.arxiv_2009_02140.simplex_sumset_structure_indexed`: effective local-global sumset
  structure theorem for $h \ge \mathrm{vol}(\Delta_A) \cdot (d + 1)! - 2 - 2d$.

## Source correspondence

- Proposition 4.1 and Section 4 remarks:
  `minimalElements_coneOver_eq_biUnion_fundamentalParallelepiped`, `explicit_sumsets_simplex`,
  `explicit_sumsets_simplex_indexed`.
- Section 4, Definition 2, and Eq. (7) (tangent cone definition and decomposition): `tangentCone`,
  `tangentCone_zero_eq_proj_coneOver`, `tangentCone_translateFinset`,
  `nsmul_subset_iInter_vadd_tangentCone`, `tangentCone_eq_biUnion_minimal`,
  `pairwiseDisjoint_tangentCone_fundamentalParallelepiped`.
- Figure 2 (Section 4 example $A = \{0, 1, 3, 4\}$, $B = \{0, 1, 2, 3, 4\}$):
  `tangentConeExampleA`, `tangentConeExampleB`, `tangentCone_tangentConeExampleA_eq_B_zero`,
  `tangentCone_tangentConeExampleA_eq_B_four`, `minimalInResidue_tangentConeExampleA_two_two`.
- Lemma 4.2: `shearCone_isMinimalInResidue_sub_liftPoint`, `minimalInResidueShearEquiv`,
  `ncard_minimalInResidue_sub_liftPoint`.
- Theorem 1.3 and Eq. (2): `simplex_sumset_structure`, `simplex_sumset_structure_indexed`.
-/

public section

namespace Papers.arxiv_2009_02140

open scoped Finset Pointwise

/-! ### 1. Explicit Sumset Description from Minimal Cone Elements -/

/-- When $\Delta_A$ is a $d$-simplex, the minimal elements across all residue classes coincide
with the union of minimal elements over $\bm{\pi} \in \Pi$. -/
theorem minimalElements_coneOver_eq_biUnion_fundamentalParallelepiped {d : ℕ}
    {A : Finset (Fin d → ℤ)} (hSimp : Convex.IsSimplex (convexHullA A)) :
    {x | ∃ π, IsMinimalInResidue A π x} =
      ⋃ π ∈ fundamentalParallelepiped (simplexVertices A), {x | IsMinimalInResidue A π x} := by
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  refine ⟨fun ⟨π₀, hx⟩ ↦ ?_, fun ⟨π, _, hx⟩ ↦ ⟨π, hx⟩⟩
  obtain ⟨π, ⟨hπ, hxπ⟩, _⟩ := existsUnique_mem_fundamentalParallelepiped_sub_mem_vertexLattice
    (card_simplexVertices_of_isSimplex hSimp)
    (affineIndependent_simplexVertices_of_isSimplex hSimp) x
  have hxπ₀ : x - π₀ ∈ vertexLattice (simplexVertices A) :=
    (mem_residueClass.mp (isMinimalInResidue_iff.mp hx).1).2
  have hsub : π₀ - π ∈ vertexLattice (simplexVertices A) := by
    convert sub_mem hxπ hxπ₀ using 1; abel
  exact ⟨π, hπ, (isMinimalInResidue_congr hsub).mp hx⟩

/-- Explicit representation of $hA$ for all $h \in \mathbb{N}$ when $\Delta_A$ is a $d$-simplex:
every element of $hA$ is of the form $\bm{g} + \sum_{\bm{v}} k_{\bm{v}} \bm{v}$ for a minimal
element $(\bm{g}, H)$ of $\mathcal{C}_A$ and $k_{\bm{v}} \in \mathbb{N}$ with
$\sum_{\bm{v}} k_{\bm{v}} = h - H$. -/
theorem explicit_sumsets_simplex {d : ℕ} {A : Finset (Fin d → ℤ)}
    (hSimp : Convex.IsSimplex (convexHullA A)) (h : ℕ) :
    ((h • A : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) =
      ⋃ g ∈ {x | ∃ π, IsMinimalInResidue A π x},
        {a : Fin d → ℤ | ∃ k : simplexVertices A → ℕ,
          (∑ v : simplexVertices A, (k v : ℤ)) = (h : ℤ) - g.2 ∧
            a = g.1 + ∑ v : simplexVertices A, k v • v.1} := by
  ext a
  simp only [Finset.mem_coe, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  refine ⟨fun ha ↦ ?_, fun ⟨g, ⟨_, hg⟩, k, hksum, ha_eq⟩ ↦ ?_⟩
  · obtain ⟨π, ⟨_, haπ⟩, _⟩ := existsUnique_mem_fundamentalParallelepiped_sub_mem_vertexLattice
      (card_simplexVertices_of_isSimplex hSimp)
      (affineIndependent_simplexVertices_of_isSimplex hSimp) (a, (h : ℤ))
    obtain ⟨g, hg, hvc⟩ := mem_residueClass_iff_exists_minimal.mp
      (mem_residueClass.mpr ⟨mem_coneOver_iff_mem_nsmul.mpr ha, haπ⟩)
    rw [vertexCone_eq_coneOver] at hvc
    obtain ⟨k, hk⟩ := mem_coneOver_iff_exists_nsmul.mp hvc
    refine ⟨g, ⟨π, hg⟩, k, ?_, ?_⟩
    · have hsnd := congrArg Prod.snd hk
      simp only [Prod.snd_sub, Prod.snd_sum, Prod.smul_snd, liftPoint_snd, nsmul_one] at hsnd
      exact hsnd.symm
    · have hfst := congrArg Prod.fst hk
      simp only [Prod.fst_sub, Prod.fst_sum, Prod.smul_fst, liftPoint_fst] at hfst
      exact eq_add_of_sub_eq' hfst
  · have hg_cone : g ∈ coneOver A := (mem_residueClass.mp (isMinimalInResidue_iff.mp hg).1).1
    have hcomb : (a, (h : ℤ)) = g + ∑ v : simplexVertices A, k v • liftPoint v.1 := by
      refine Prod.ext (by simp [ha_eq, Prod.fst_sum]) ?_
      simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, liftPoint_snd, nsmul_one]
      linarith
    exact mem_coneOver_iff_mem_nsmul.mp <| hcomb ▸ add_mem hg_cone
      (sum_mem fun v _ ↦ nsmul_mem (liftPoint_mem_coneOver (simplexVertices_subset A v.2)) _)

/-- Indexed-vertex version of `explicit_sumsets_simplex` for an affinely independent enumeration
$v : \mathrm{Fin}(d + 1) \to \mathbb{Z}^d$ of the vertices of $\Delta_A$. -/
theorem explicit_sumsets_simplex_indexed {d : ℕ} {A : Finset (Fin d → ℤ)}
    (hSimp : Convex.IsSimplex (convexHullA A))
    (v : Fin (d + 1) → Fin d → ℤ)
    (hAff : AffineIndependent ℝ (fun i ↦ LatticePolytope.intCast (v i)))
    (hrange : Set.range (fun i ↦ LatticePolytope.intCast (v i)) =
      (convexHullA A).extremePoints ℝ)
    (h : ℕ) :
    ((h • A : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) =
      ⋃ g ∈ {x | ∃ π, IsMinimalInResidue A π x},
        {a : Fin d → ℤ | ∃ k : Fin (d + 1) → ℕ,
          (∑ i : Fin (d + 1), (k i : ℤ)) = (h : ℤ) - g.2 ∧
            a = g.1 + ∑ i : Fin (d + 1), k i • v i} := by
  let e := simplexVerticesEquiv v hAff hrange
  rw [explicit_sumsets_simplex hSimp h]
  refine Set.iUnion₂_congr fun g _ ↦ Set.ext fun a ↦ ⟨?_, ?_⟩
  · rintro ⟨k, hsum, rfl⟩
    refine ⟨k ∘ e, (e.sum_comp (fun x ↦ (k x : ℤ))).symm ▸ hsum, ?_⟩
    congr 1; exact (e.sum_comp (fun x ↦ k x • x.1)).symm.trans (Finset.sum_congr rfl fun i _ ↦
      by rw [simplexVerticesEquiv_apply_coe]; rfl)
  · rintro ⟨k, hsum, rfl⟩
    refine ⟨k ∘ e.symm, (e.symm.sum_comp (fun i ↦ (k i : ℤ))).symm ▸ hsum, ?_⟩
    congr 1
    refine (e.symm.sum_comp (fun i ↦ k i • v i)).symm.trans (Finset.sum_congr rfl fun u _ ↦ ?_)
    have hv : v (e.symm u) = u.1 := by
      rw [← simplexVerticesEquiv_apply_coe v hAff hrange (e.symm u)]
      exact congrArg Subtype.val (e.apply_symm_apply u)
    simp [hv]

/-! ### 2. Vertex Tangent Cones and Double-Union Decomposition -/

/-- The tangent cone $T_{\bm{v}}(A) = \bigcup_{k \ge 0} k(A - \bm{v}) \subseteq \mathbb{Z}^d$ of
$A \subseteq \mathbb{Z}^d$ at $\bm{v} \in \mathbb{Z}^d$. -/
def tangentCone {d : ℕ} (A : Finset (Fin d → ℤ)) (v : Fin d → ℤ) : Set (Fin d → ℤ) :=
  ⋃ k : ℕ, ((k • translateFinset A v : Finset (Fin d → ℤ)) : Set (Fin d → ℤ))

/-- Definitional characterization of `tangentCone`. -/
theorem tangentCone_def {d : ℕ} (A : Finset (Fin d → ℤ)) (v : Fin d → ℤ) :
    tangentCone A v =
      ⋃ k : ℕ, ((k • translateFinset A v : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) := by rfl

/-- Membership characterization for `tangentCone A v`. -/
@[simp, grind =] theorem mem_tangentCone {d : ℕ} {A : Finset (Fin d → ℤ)} {v x : Fin d → ℤ} :
    x ∈ tangentCone A v ↔ ∃ k : ℕ, x ∈ k • translateFinset A v := by
  rw [tangentCone_def]; simp only [Set.mem_iUnion, Finset.mem_coe]

/-- `tangentCone A v` is the first-coordinate projection of `coneOver (translateFinset A v)`. -/
theorem tangentCone_eq_fst_image_coneOver {d : ℕ} (A : Finset (Fin d → ℤ)) (v : Fin d → ℤ) :
    tangentCone A v = Prod.fst '' (coneOver (translateFinset A v) : Set ((Fin d → ℤ) × ℤ)) := by
  ext x
  simp only [mem_tangentCone, Set.mem_image, SetLike.mem_coe, Prod.exists, exists_and_right,
    exists_eq_right]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨(k : ℤ), mem_coneOver_iff_mem_nsmul.mpr hk⟩, fun ⟨z, hz⟩ ↦ ?_⟩
  exact ⟨z.toNat, mem_coneOver_iff_mem_nsmul.mp
    (by rwa [Int.toNat_of_nonneg (pointHeight_nonneg_of_mem_coneOver hz)])⟩

/-- At the origin, $T_{\bm{0}}(A) = \bigcup_{k \ge 0} kA$ is the projection of $\mathcal{C}_A$
deleting the height coordinate. -/
theorem tangentCone_zero_eq_proj_coneOver {d : ℕ} (A : Finset (Fin d → ℤ)) :
    tangentCone A 0 = Prod.fst '' (coneOver A : Set ((Fin d → ℤ) × ℤ)) := by
  rw [tangentCone_eq_fst_image_coneOver, translateFinset_zero]

/-- Translation equivariance of `tangentCone`. -/
@[simp] theorem tangentCone_translateFinset {d : ℕ} (A : Finset (Fin d → ℤ))
    (v₀ v : Fin d → ℤ) :
    tangentCone (translateFinset A v₀) v = tangentCone A (v₀ + v) := by
  ext x; simp [tangentCone_def, translateFinset_translateFinset]

/-- Unconditional forward inclusion
$hA \subseteq \bigcap_{\bm{v} \in V} (h\bm{v} + T_{\bm{v}}(A))$ for every $h \in \mathbb{N}$. -/
theorem nsmul_subset_iInter_vadd_tangentCone {d : ℕ} (A : Finset (Fin d → ℤ)) (h : ℕ) :
    ((h • A : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) ⊆
      ⋂ v ∈ simplexVertices A, (h • v) +ᵥ tangentCone A v := by
  intro a ha
  simp only [Set.mem_iInter, Set.mem_vadd_set, vadd_eq_add, mem_tangentCone]
  intro v _
  refine ⟨a - h • v, ⟨h, ?_⟩, add_sub_cancel _ _⟩
  rw [nsmul_translateFinset]
  exact sub_mem_translateFinset ha

/-- Double-union decomposition of `tangentCone A v` across $\bm{\pi} \in \Pi_{\bm{v}}$ and minimal
elements of $\mathcal{S}_{\bm{\pi}}$ in $\mathcal{C}_{A - \bm{v}}$ when $\Delta_A$ is a
$d$-simplex. -/
theorem tangentCone_eq_biUnion_minimal {d : ℕ} {A : Finset (Fin d → ℤ)}
    (hSimp : Convex.IsSimplex (convexHullA A)) (v : Fin d → ℤ) :
    tangentCone A v =
      ⋃ π ∈ fundamentalParallelepiped (simplexVertices (translateFinset A v)),
        ⋃ g ∈ {x | IsMinimalInResidue (translateFinset A v) π x},
          {a : Fin d → ℤ | ∃ n : simplexVertices A → ℕ,
            a = g.1 + ∑ u : simplexVertices A, n u • (u.1 - v)} := by
  let A' := translateFinset A v
  let V' := simplexVertices A'
  have hSimp' : Convex.IsSimplex (convexHullA A') :=
    (isSimplex_convexHullA_translateFinset A v).mpr hSimp
  have hV'_eq : V' = translateFinset (simplexVertices A) v := simplexVertices_translateFinset A v
  let e : simplexVertices A ≃ V' :=
    { toFun := fun u ↦ ⟨u.1 - v, hV'_eq ▸ sub_mem_translateFinset u.2⟩
      invFun := fun w ↦ ⟨w.1 + v, mem_translateFinset.mp (hV'_eq ▸ w.2)⟩
      left_inv := fun u ↦ Subtype.ext (sub_add_cancel u.1 v)
      right_inv := fun w ↦ Subtype.ext (add_sub_cancel_right w.1 v) }
  ext a
  simp only [mem_tangentCone, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, ?_⟩
  · obtain ⟨π, ⟨hπ, hkπ⟩, _⟩ := existsUnique_mem_fundamentalParallelepiped_sub_mem_vertexLattice
      (card_simplexVertices_of_isSimplex hSimp')
      (affineIndependent_simplexVertices_of_isSimplex hSimp') (a, (k : ℤ))
    obtain ⟨g, hg, hvc⟩ := mem_residueClass_iff_exists_minimal.mp
      (mem_residueClass.mpr ⟨mem_coneOver_iff_mem_nsmul.mpr hk, hkπ⟩)
    rw [vertexCone_eq_coneOver] at hvc; obtain ⟨m, hm⟩ := mem_coneOver_iff_exists_nsmul.mp hvc
    refine ⟨π, hπ, g, hg, m ∘ e, ?_⟩
    have hfst := congrArg Prod.fst hm
    simp only [Prod.fst_sub, Prod.fst_sum, Prod.smul_fst, liftPoint_fst] at hfst
    rw [eq_add_of_sub_eq' hfst]
    exact congrArg (g.1 + ·) (e.sum_comp (fun w ↦ m w • w.1)).symm
  · rintro ⟨π, _, g, hg, n, rfl⟩
    have hg_cone : g ∈ coneOver A' := (mem_residueClass.mp (isMinimalInResidue_iff.mp hg).1).1
    let p : (Fin d → ℤ) × ℤ := g + ∑ u : simplexVertices A, n u • liftPoint (u.1 - v)
    have hp_cone : p ∈ coneOver A' := add_mem hg_cone (sum_mem fun u _ ↦ nsmul_mem
      (liftPoint_mem_coneOver (sub_mem_translateFinset (simplexVertices_subset A u.2))) _)
    have hp0 := pointHeight_nonneg_of_mem_coneOver hp_cone
    refine ⟨p.2.toNat, mem_coneOver_iff_mem_nsmul.mp ?_⟩
    have hp_eq : (g.1 + ∑ u : simplexVertices A, n u • (u.1 - v), (p.2.toNat : ℤ)) = p :=
      Prod.ext (by simp [p, Prod.fst_sum]) (Int.toNat_of_nonneg hp0)
    exact hp_eq ▸ hp_cone

/-- At any vertex $\bm{v} \in \mathrm{simplexVertices}\, A$ of a $d$-simplex $\Delta_A$, the
outer union in `tangentCone_eq_biUnion_minimal` over $\bm{\pi} \in \Pi_{\bm{v}}$ is pairwise
disjoint. -/
theorem pairwiseDisjoint_tangentCone_fundamentalParallelepiped {d : ℕ} {A : Finset (Fin d → ℤ)}
    (hSimp : Convex.IsSimplex (convexHullA A)) {v : Fin d → ℤ} (hv : v ∈ simplexVertices A) :
    (fundamentalParallelepiped (simplexVertices (translateFinset A v))).PairwiseDisjoint
      (fun π ↦ ⋃ g ∈ {x | IsMinimalInResidue (translateFinset A v) π x},
        {a : Fin d → ℤ | ∃ n : simplexVertices A → ℕ,
          a = g.1 + ∑ u : simplexVertices A, n u • (u.1 - v)}) := by
  let V' := simplexVertices (translateFinset A v)
  have hSimp' : Convex.IsSimplex (convexHullA (translateFinset A v)) :=
    (isSimplex_convexHullA_translateFinset A v).mpr hSimp
  have hV'_eq : V' = translateFinset (simplexVertices A) v := simplexVertices_translateFinset A v
  have h0V' : (0 : Fin d → ℤ) ∈ V' := by
    rw [hV'_eq]; simpa using sub_mem_translateFinset (v₀ := v) hv
  intro π₁ hπ₁ π₂ hπ₂ hne; dsimp only [Function.onFun]; rw [Set.disjoint_left]
  intro a ha1 ha2; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at ha1 ha2
  rcases ha1 with ⟨g₁, hg₁, n₁, ha_eq1⟩; rcases ha2 with ⟨g₂, hg₂, n₂, ha_eq2⟩
  let p₁ : (Fin d → ℤ) × ℤ := g₁ + ∑ u : simplexVertices A, n₁ u • liftPoint (u.1 - v)
  let p₂ : (Fin d → ℤ) × ℤ := g₂ + ∑ u : simplexVertices A, n₂ u • liftPoint (u.1 - v)
  have hp_lat : ∀ {g π} (n : simplexVertices A → ℕ), IsMinimalInResidue (translateFinset A v) π g →
      (g + ∑ u : simplexVertices A, n u • liftPoint (u.1 - v)) - π ∈ vertexLattice V' :=
    fun {g π} n hg ↦ by
      have hg_lat := (mem_residueClass.mp (isMinimalInResidue_iff.mp hg).1).2
      have hs : ∑ u : simplexVertices A, n u • liftPoint (u.1 - v) ∈ vertexLattice V' :=
        sum_mem fun u _ ↦ nsmul_mem
          (liftPoint_mem_vertexLattice (hV'_eq ▸ sub_mem_translateFinset u.2)) _
      convert add_mem hg_lat hs using 1; abel
  have hp_fst : p₁.1 = p₂.1 :=
    (by simp [p₁, Prod.fst_sum, ha_eq1] : p₁.1 = a).trans
      (by simp [p₂, Prod.fst_sum, ha_eq2] : p₂.1 = a).symm
  have hp_diff : p₁ - p₂ ∈ vertexLattice V' := by
    have heq : p₁ - p₂ = (p₁.2 - p₂.2) • liftPoint 0 := by
      ext i; · simp [liftPoint_def, sub_eq_zero.mpr (congrFun hp_fst i)]
      · simp [liftPoint_def]
    rw [heq]; exact zsmul_mem (liftPoint_mem_vertexLattice h0V') _
  have hp1_π₂ : p₁ - π₂ ∈ vertexLattice V' := by
    have hsum : (p₁ - p₂) + (p₂ - π₂) = p₁ - π₂ := by abel
    exact hsum ▸ add_mem hp_diff (hp_lat n₂ hg₂)
  exact hne ((existsUnique_mem_fundamentalParallelepiped_sub_mem_vertexLattice
    (card_simplexVertices_of_isSimplex hSimp')
    (affineIndependent_simplexVertices_of_isSimplex hSimp') p₁).unique
    ⟨hπ₁, hp_lat n₁ hg₁⟩ ⟨hπ₂, hp1_π₂⟩)

/-! ### 3. Concrete Projection Example $\{0, 1, 3, 4\}$ vs. $\{0, 1, 2, 3, 4\}$ -/

/-- The four-element subset $A = \{0, 1, 3, 4\} \subseteq \mathbb{Z}^1$. -/
def tangentConeExampleA : Finset (Fin 1 → ℤ) := {![0], ![1], ![3], ![4]}

/-- Definitional characterization of `tangentConeExampleA`. -/
theorem tangentConeExampleA_def : tangentConeExampleA = {![0], ![1], ![3], ![4]} := by rfl

/-- The five-element subset $B = \{0, 1, 2, 3, 4\} \subseteq \mathbb{Z}^1$. -/
def tangentConeExampleB : Finset (Fin 1 → ℤ) := {![0], ![1], ![2], ![3], ![4]}

/-- Definitional characterization of `tangentConeExampleB`. -/
theorem tangentConeExampleB_def : tangentConeExampleB = {![0], ![1], ![2], ![3], ![4]} := by rfl

private lemma nsmul_mem_of_mem {d : ℕ} {S : Finset (Fin d → ℤ)} {a : Fin d → ℤ} (ha : a ∈ S)
    (k : ℕ) : k • a ∈ k • S := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, succ_nsmul]; exact Finset.add_mem_add ih ha

private lemma tangentCone_fin_one_eq_nonneg {S : Finset (Fin 1 → ℤ)}
    (hS : ∀ z ∈ S, 0 ≤ z 0) (h1 : ![1] ∈ S) :
    tangentCone S ![0] = {x : Fin 1 → ℤ | 0 ≤ x 0} := by
  have h0_nonneg : ∀ k : ℕ, ∀ x ∈ k • S, 0 ≤ x 0 := by
    intro k
    induction k with
    | zero => intro x hx; simp only [zero_nsmul, Finset.mem_zero] at hx; subst hx; simp
    | succ k ih =>
      intro x hx
      rcases Finset.mem_add.mp (succ_nsmul S k ▸ hx) with ⟨y, hy, z, hz, rfl⟩
      exact add_nonneg (ih y hy) (hS z hz)
  have h0eq : (![0] : Fin 1 → ℤ) = 0 := by ext i; fin_cases i; rfl
  ext x; rw [h0eq, mem_tangentCone, translateFinset_zero, Set.mem_ofPred_eq]
  refine ⟨fun ⟨k, hk⟩ ↦ h0_nonneg k x hk, fun hx0 ↦ ?_⟩
  refine ⟨(x 0).toNat, ?_⟩
  convert nsmul_mem_of_mem h1 (x 0).toNat using 1; ext i; fin_cases i
  simpa using (Int.toNat_of_nonneg hx0).symm

private lemma tangentCone_fin_one_eq_nonpos {S : Finset (Fin 1 → ℤ)}
    (hS : ∀ z ∈ S, z 0 ≤ 4) (h3 : ![3] ∈ S) :
    tangentCone S ![4] = {x : Fin 1 → ℤ | x 0 ≤ 0} := by
  have h0_nonpos : ∀ k : ℕ, ∀ x ∈ k • translateFinset S ![4], x 0 ≤ 0 := by
    intro k
    induction k with
    | zero => intro x hx; simp only [zero_nsmul, Finset.mem_zero] at hx; subst hx; simp
    | succ k ih =>
      intro x hx
      rcases Finset.mem_add.mp (succ_nsmul (translateFinset S ![4]) k ▸ hx) with
        ⟨y, hy, z, hz, rfl⟩
      have hz4 := hS _ (mem_translateFinset.mp hz)
      have hz0 : z 0 ≤ 0 := by simp only [Pi.add_apply, Matrix.cons_val_zero] at hz4; omega
      exact add_nonpos (ih y hy) hz0
  ext x; rw [mem_tangentCone, Set.mem_ofPred_eq]
  refine ⟨fun ⟨k, hk⟩ ↦ h0_nonpos k x hk, fun hx0 ↦ ?_⟩
  have hneg1 : ![-1] ∈ translateFinset S ![4] := mem_translateFinset.mpr
    (by rwa [show ![-1] + ![4] = (![3] : Fin 1 → ℤ) by ext i; fin_cases i; rfl])
  refine ⟨(-x 0).toNat, ?_⟩
  convert nsmul_mem_of_mem hneg1 (-x 0).toNat using 1; ext i; fin_cases i
  have hn : ((-x 0).toNat : ℤ) = -x 0 := Int.toNat_of_nonneg (by omega)
  simp [hn]

/-- The tangent cone of $\{0, 1, 3, 4\}$ at $0$ is $\mathbb{N} \subseteq \mathbb{Z}^1$. -/
theorem tangentCone_tangentConeExampleA_zero :
    tangentCone tangentConeExampleA ![0] = {x : Fin 1 → ℤ | 0 ≤ x 0} :=
  tangentCone_fin_one_eq_nonneg (by
    rintro z hz; simp only [tangentConeExampleA, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> simp) (by simp [tangentConeExampleA])

/-- The tangent cone of $\{0, 1, 2, 3, 4\}$ at $0$ is $\mathbb{N} \subseteq \mathbb{Z}^1$. -/
theorem tangentCone_tangentConeExampleB_zero :
    tangentCone tangentConeExampleB ![0] = {x : Fin 1 → ℤ | 0 ≤ x 0} :=
  tangentCone_fin_one_eq_nonneg (by
    rintro z hz; simp only [tangentConeExampleB, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp) (by simp [tangentConeExampleB])

/-- Equal tangent cones at $0$: $T_0(\{0, 1, 3, 4\}) = T_0(\{0, 1, 2, 3, 4\})$. -/
theorem tangentCone_tangentConeExampleA_eq_B_zero :
    tangentCone tangentConeExampleA ![0] = tangentCone tangentConeExampleB ![0] := by
  rw [tangentCone_tangentConeExampleA_zero, tangentCone_tangentConeExampleB_zero]

/-- The tangent cone of $\{0, 1, 3, 4\}$ at $4$ is $-\mathbb{N} \subseteq \mathbb{Z}^1$. -/
theorem tangentCone_tangentConeExampleA_four :
    tangentCone tangentConeExampleA ![4] = {x : Fin 1 → ℤ | x 0 ≤ 0} :=
  tangentCone_fin_one_eq_nonpos (by
    rintro z hz; simp only [tangentConeExampleA, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> simp) (by simp [tangentConeExampleA])

/-- The tangent cone of $\{0, 1, 2, 3, 4\}$ at $4$ is $-\mathbb{N} \subseteq \mathbb{Z}^1$. -/
theorem tangentCone_tangentConeExampleB_four :
    tangentCone tangentConeExampleB ![4] = {x : Fin 1 → ℤ | x 0 ≤ 0} :=
  tangentCone_fin_one_eq_nonpos (by
    rintro z hz; simp only [tangentConeExampleB, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp) (by simp [tangentConeExampleB])

/-- Equal tangent cones at $4$: $T_4(\{0, 1, 3, 4\}) = T_4(\{0, 1, 2, 3, 4\})$. -/
theorem tangentCone_tangentConeExampleA_eq_B_four :
    tangentCone tangentConeExampleA ![4] = tangentCone tangentConeExampleB ![4] := by
  rw [tangentCone_tangentConeExampleA_four, tangentCone_tangentConeExampleB_four]

private lemma mem_vertexLattice_zero_four_iff (p : (Fin 1 → ℤ) × ℤ) :
    p ∈ vertexLattice ({![0], ![4]} : Finset (Fin 1 → ℤ)) ↔ (4 : ℤ) ∣ p.1 0 := by
  refine ⟨fun hp ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
  · rw [vertexLattice_def] at hp
    exact AddSubgroup.closure_induction
      (by rintro _ ⟨v, hv, rfl⟩
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl <;> [exact ⟨0, by simp⟩; exact ⟨1, by simp⟩])
      ⟨0, by simp⟩ (fun _ _ _ _ h₁ h₂ ↦ dvd_add h₁ h₂) (fun _ _ h₁ ↦ dvd_neg.mpr h₁) hp
  · have hcomb : p = (p.2 - q) • liftPoint (![0] : Fin 1 → ℤ) +
        q • liftPoint (![4] : Fin 1 → ℤ) := by
      ext i; · rw [Subsingleton.elim i 0]; simp [liftPoint_def, hq, mul_comm]
      · simp [liftPoint_def]
    rw [hcomb]; exact add_mem (zsmul_mem (liftPoint_mem_vertexLattice (by simp)) _)
      (zsmul_mem (liftPoint_mem_vertexLattice (by simp)) _)

private lemma bounds_of_mem_nsmul_tangentConeExampleA {k : ℕ} {z : Fin 1 → ℤ}
    (hz : z ∈ k • tangentConeExampleA) : 0 ≤ z 0 ∧ z 0 ≤ 4 * (k : ℤ) := by
  induction k generalizing z with
  | zero => simp only [zero_nsmul, Finset.mem_zero] at hz; subst hz; simp
  | succ k ih =>
    rcases Finset.mem_add.mp (succ_nsmul tangentConeExampleA k ▸ hz) with ⟨x, hx, y, hy, rfl⟩
    obtain ⟨hx0, hxk⟩ := ih hx
    have hyb : 0 ≤ y 0 ∧ y 0 ≤ 4 := by
      simp only [tangentConeExampleA, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> simp
    simp only [Pi.add_apply, Nat.cast_add, Nat.cast_one]; constructor <;> omega

/-- In $\mathcal{C}_{\{0, 1, 3, 4\}}$, the residue class of $(2, 2)$ has the exact two distinct
minimal elements $(2, 2)$ and $(6, 2)$. -/
theorem minimalInResidue_tangentConeExampleA_two_two :
    {x | IsMinimalInResidue tangentConeExampleA (![2], 2) x} = {(![2], 2), (![6], 2)} ∧
      ((![2], 2) : (Fin 1 → ℤ) × ℤ) ≠ (![6], 2) := by
  let A := tangentConeExampleA
  have hV : simplexVertices A = {![0], ![4]} :=
    simplexVertices_fin_one_of_zero_of_max (b := 4) (by decide) (by simp [A, tangentConeExampleA])
      (by simp [A, tangentConeExampleA]) (by
        rintro z hz; simp only [A, tangentConeExampleA, Finset.mem_insert,
          Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> simp)
  have h22_cone : ((![2], (2 : ℤ)) : (Fin 1 → ℤ) × ℤ) ∈ coneOver A :=
    (mem_coneOver_iff_mem_nsmul (h := 2)).mpr <| two_nsmul A ▸ Finset.mem_add.mpr
      ⟨![1], by simp [A, tangentConeExampleA], ![1], by simp [A, tangentConeExampleA],
        by ext i; fin_cases i; rfl⟩
  have h62_cone : ((![6], (2 : ℤ)) : (Fin 1 → ℤ) × ℤ) ∈ coneOver A :=
    (mem_coneOver_iff_mem_nsmul (h := 2)).mpr <| two_nsmul A ▸ Finset.mem_add.mpr
      ⟨![3], by simp [A, tangentConeExampleA], ![3], by simp [A, tangentConeExampleA],
        by ext i; fin_cases i; rfl⟩
  have h22_res : (![2], (2 : ℤ)) ∈ residueClass A (![2], 2) :=
    mem_residueClass.mpr ⟨h22_cone, by simp⟩
  have h62_res : (![6], (2 : ℤ)) ∈ residueClass A (![2], 2) :=
    mem_residueClass.mpr ⟨h62_cone, by rw [hV, mem_vertexLattice_zero_four_iff]; exact ⟨1, rfl⟩⟩
  have hnotA : ∀ c : ℤ, c ≠ 0 → c ≠ 1 → c ≠ 3 → c ≠ 4 → (![c], (1 : ℤ)) ∉ coneOver A := by
    intro c h0 h1 h3 h4 hc
    have hmem := (mem_coneOver_iff_mem_nsmul (h := 1)).mp hc; rw [one_nsmul] at hmem
    simp only [A, tangentConeExampleA, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h <;> (have := congrFun h 0; simp at this; omega)
  have h_not_sub : ∀ (x₀ c v : ℤ), x₀ - v = c → (c ≠ 0 ∧ c ≠ 1 ∧ c ≠ 3 ∧ c ≠ 4) →
      (![x₀], (2 : ℤ)) - liftPoint ![v] ∉ coneOver A := by
    intro x₀ c v hcv hc hmem
    have heq : (![x₀], (2 : ℤ)) - liftPoint ![v] = (![c], (1 : ℤ)) := by
      ext i; · rw [Subsingleton.elim i 0]; simp [liftPoint_def, hcv]
      · simp [liftPoint_def]
    exact hnotA c hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 (heq ▸ hmem)
  have h22_min : IsMinimalInResidue A (![2], 2) (![2], 2) := by
    rw [isMinimalInResidue_iff, hV]; refine ⟨h22_res, fun v hv ↦ ?_⟩
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact h_not_sub 2 2 0 rfl (by decide)
    · rw [Finset.mem_singleton.mp hv']; exact h_not_sub 2 (-2) 4 rfl (by decide)
  have h62_min : IsMinimalInResidue A (![2], 2) (![6], 2) := by
    rw [isMinimalInResidue_iff, hV]; refine ⟨h62_res, fun v hv ↦ ?_⟩
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact h_not_sub 6 6 0 rfl (by decide)
    · rw [Finset.mem_singleton.mp hv']; exact h_not_sub 6 2 4 rfl (by decide)
  refine ⟨?_, fun h ↦ by have := congrFun (congrArg Prod.fst h) 0; simp at this⟩
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, by rintro (rfl | rfl); exacts [h22_min, h62_min]⟩
  obtain ⟨hx_cone, hx_lat⟩ := mem_residueClass.mp (isMinimalInResidue_iff.mp hx).1
  rw [hV, mem_vertexLattice_zero_four_iff] at hx_lat; rcases hx_lat with ⟨q, hq⟩
  have hx0 : 0 ≤ x.2 := pointHeight_nonneg_of_mem_coneOver hx_cone
  let H : ℕ := x.2.toNat; have hxH : x.2 = (H : ℤ) := (Int.toNat_of_nonneg hx0).symm
  have hx_mem : x.1 ∈ H • A := mem_coneOver_iff_mem_nsmul.mp (by rwa [← hxH])
  obtain ⟨hlo, hhi⟩ := bounds_of_mem_nsmul_tangentConeExampleA hx_mem
  have hx1_eq : x.1 0 = 2 + 4 * q := by
    simp only [Prod.fst_sub, Pi.sub_apply, Matrix.cons_val_zero] at hq; omega
  have hH_ge2 : 2 ≤ H := by
    by_contra hlt; rcases (by omega : H = 0 ∨ H = 1) with hH | hH <;> rw [hH] at hx_mem
    · simp only [zero_nsmul, Finset.mem_zero] at hx_mem
      have : x.1 0 = 0 := by rw [hx_mem]; rfl
      omega
    · rw [one_nsmul] at hx_mem
      simp only [A, tangentConeExampleA, Finset.mem_insert, Finset.mem_singleton] at hx_mem
      rcases hx_mem with h | h | h | h <;> (have := congrFun h 0; simp at this; omega)
  by_cases hq_zero : q = 0
  · refine Or.inl ((isMinimalInResidue_iff_poset_minimal.mp hx).2 (![2], 2) h22_res ?_).symm
    rw [hV, vertexCone_eq_coneOver]
    have heq : x - (![2], 2) = (H - 2) • liftPoint ![0] := by
      ext i; · rw [Subsingleton.elim i 0]; simp [liftPoint_def, hx1_eq, hq_zero]
      · simp [liftPoint_def, hxH]; omega
    rw [heq]; exact nsmul_mem (liftPoint_mem_coneOver (by simp)) _
  · refine Or.inr ((isMinimalInResidue_iff_poset_minimal.mp hx).2 (![6], 2) h62_res ?_).symm
    let c₁ : ℕ := (q - 1).toNat; let c₀ : ℕ := ((H : ℤ) - 1 - q).toNat
    have hc₁ : (c₁ : ℤ) = q - 1 := Int.toNat_of_nonneg (by omega)
    have hc₀ : (c₀ : ℤ) = (H : ℤ) - 1 - q := Int.toNat_of_nonneg (by omega)
    rw [hV, vertexCone_eq_coneOver]
    have heq : x - (![6], 2) = c₁ • liftPoint ![4] + c₀ • liftPoint ![0] := by
      ext i
      · rw [Subsingleton.elim i 0]
        simp only [Prod.fst_sub, Pi.sub_apply, Matrix.cons_val_zero, Prod.fst_add,
          Pi.add_apply, Prod.smul_fst, liftPoint_fst]
        simp only [Pi.smul_apply, nsmul_eq_mul, Matrix.cons_val_zero]
        omega
      · simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, liftPoint_snd, nsmul_one]
        omega
    rw [heq]
    exact add_mem (nsmul_mem (liftPoint_mem_coneOver (by simp)) _)
      (nsmul_mem (liftPoint_mem_coneOver (by simp)) _)

/-! ### 4. Shearing Symmetry of Minimal Elements Across Vertices -/

private lemma shearCone_sub_sub_liftPoint_mem_vertexLattice {d : ℕ} {V : Finset (Fin d → ℤ)}
    (h0 : (0 : Fin d → ℤ) ∈ V) {vᵢ : Fin d → ℤ} (hv : vᵢ ∈ V) (π : (Fin d → ℤ) × ℤ) :
    shearCone vᵢ π - (π - liftPoint vᵢ) ∈ vertexLattice (translateFinset V vᵢ) := by
  have heq : shearCone vᵢ π - (π - liftPoint vᵢ) =
      (π.2 - 1) • liftPoint ((0 : Fin d → ℤ) - vᵢ) + (2 - π.2) • liftPoint (vᵢ - vᵢ) := by
    refine Prod.ext (funext fun k ↦ ?_) ?_
    · simp only [Prod.fst_sub, shearCone_fst, Prod.fst_add, Prod.smul_fst, liftPoint_fst]
      simp only [zero_sub, sub_self, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.zero_apply,
        Pi.smul_apply]
      simp only [zsmul_eq_mul, Int.cast_id]
      ring
    · simp only [Prod.snd_sub, shearCone_snd, Prod.snd_add, Prod.smul_snd, liftPoint_snd,
        zsmul_one, Int.cast_id]
      ring
  rw [heq]
  exact add_mem (zsmul_mem (liftPoint_mem_vertexLattice (sub_mem_translateFinset h0)) _)
    (zsmul_mem (liftPoint_mem_vertexLattice (sub_mem_translateFinset hv)) _)

/-- When $\bm{0}$ and $\bm{v}_i$ are vertices of $\Delta_A$, `shearCone vᵢ` maps minimal elements
of $\mathcal{S}_{\bm{\pi}}$ in $\mathcal{C}_A$ to minimal elements of
$\mathcal{S}_{\bm{\pi} - \widetilde{\bm{v}}_i}$ in $\mathcal{C}_{A - \bm{v}_i}$ and vice versa. -/
theorem shearCone_isMinimalInResidue_sub_liftPoint {d : ℕ} {A : Finset (Fin d → ℤ)}
    (h0 : (0 : Fin d → ℤ) ∈ simplexVertices A) {vᵢ : Fin d → ℤ}
    (hv : vᵢ ∈ simplexVertices A) (π x : (Fin d → ℤ) × ℤ) :
    IsMinimalInResidue (translateFinset A vᵢ) (π - liftPoint vᵢ) (shearCone vᵢ x) ↔
      IsMinimalInResidue A π x := by
  have hlat : shearCone vᵢ π - (π - liftPoint vᵢ) ∈
      vertexLattice (simplexVertices (translateFinset A vᵢ)) := by
    rw [simplexVertices_translateFinset]
    exact shearCone_sub_sub_liftPoint_mem_vertexLattice h0 hv π
  rw [← isMinimalInResidue_congr hlat, shearCone_isMinimalInResidue]

/-- Bijection between the minimal elements of $\mathcal{S}_{\bm{\pi}}$ in $\mathcal{C}_A$ and
the minimal elements of $\mathcal{S}_{\bm{\pi} - \widetilde{\bm{v}}_i}$ in
$\mathcal{C}_{A - \bm{v}_i}$ sending $(\bm{g}, H) \mapsto (\bm{g} - H \bm{v}_i, H)$ when
$\bm{0}$ and $\bm{v}_i$ are vertices of $\Delta_A$. -/
def minimalInResidueShearEquiv {d : ℕ} {A : Finset (Fin d → ℤ)}
    (h0 : (0 : Fin d → ℤ) ∈ simplexVertices A) {vᵢ : Fin d → ℤ}
    (hv : vᵢ ∈ simplexVertices A) (π : (Fin d → ℤ) × ℤ) :
    {g // IsMinimalInResidue A π g} ≃
      {g' // IsMinimalInResidue (translateFinset A vᵢ) (π - liftPoint vᵢ) g'} where
  toFun g := ⟨shearCone vᵢ g.1,
    (shearCone_isMinimalInResidue_sub_liftPoint h0 hv π g.1).mpr g.2⟩
  invFun g' := ⟨(shearCone vᵢ).symm g'.1, by
    rw [← shearCone_isMinimalInResidue_sub_liftPoint h0 hv π, AddEquiv.apply_symm_apply]
    exact g'.2⟩
  left_inv g := Subtype.ext ((shearCone vᵢ).symm_apply_apply g.1)
  right_inv g' := Subtype.ext ((shearCone vᵢ).apply_symm_apply g'.1)

/-- First coordinate of `minimalInResidueShearEquiv`:
$\bm{g}_{\bm{\pi} - \widetilde{\bm{v}}_i, i}^j = \bm{g}_j - H_j \bm{v}_i$. -/
@[simp, grind =] theorem minimalInResidueShearEquiv_apply_fst {d : ℕ} {A : Finset (Fin d → ℤ)}
    (h0 : (0 : Fin d → ℤ) ∈ simplexVertices A) {vᵢ : Fin d → ℤ}
    (hv : vᵢ ∈ simplexVertices A) (π : (Fin d → ℤ) × ℤ)
    (g : {g // IsMinimalInResidue A π g}) :
    (minimalInResidueShearEquiv h0 hv π g).1.1 = g.1.1 - g.1.2 • vᵢ :=
  shearCone_fst vᵢ g.1

/-- Height preservation of `minimalInResidueShearEquiv`:
$H_{\bm{\pi} - \widetilde{\bm{v}}_i, i}^j = H_j$. -/
@[simp, grind =] theorem minimalInResidueShearEquiv_apply_snd {d : ℕ} {A : Finset (Fin d → ℤ)}
    (h0 : (0 : Fin d → ℤ) ∈ simplexVertices A) {vᵢ : Fin d → ℤ}
    (hv : vᵢ ∈ simplexVertices A) (π : (Fin d → ℤ) × ℤ)
    (g : {g // IsMinimalInResidue A π g}) :
    (minimalInResidueShearEquiv h0 hv π g).1.2 = g.1.2 :=
  shearCone_snd vᵢ g.1

/-- Equality of minimal-element counts between $\mathcal{S}_{\bm{\pi}}$ in $\mathcal{C}_A$ and
$\mathcal{S}_{\bm{\pi} - \widetilde{\bm{v}}_i}$ in $\mathcal{C}_{A - \bm{v}_i}$. -/
theorem ncard_minimalInResidue_sub_liftPoint {d : ℕ} {A : Finset (Fin d → ℤ)}
    (h0 : (0 : Fin d → ℤ) ∈ simplexVertices A) {vᵢ : Fin d → ℤ}
    (hv : vᵢ ∈ simplexVertices A) (π : (Fin d → ℤ) × ℤ) :
    {g' | IsMinimalInResidue (translateFinset A vᵢ) (π - liftPoint vᵢ) g'}.ncard =
      {g | IsMinimalInResidue A π g}.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (minimalInResidueShearEquiv h0 hv π).symm

/-! ### 5. Proof of the Local-Global Sumset Structure Theorem -/

private lemma sum_vertices_eq_zero_add_erase {d : ℕ} {V : Finset (Fin d → ℤ)}
    {M : Type*} [AddCommMonoid M] (h0 : (0 : Fin d → ℤ) ∈ V) (f : V → M) :
    ∑ v : V, f v =
      f ⟨0, h0⟩ + ∑ u : V.erase 0, f ⟨u.1, Finset.mem_of_mem_erase u.2⟩ := by
  classical
  let emb : V.erase 0 ↪ V := ⟨fun u ↦ ⟨u.1, Finset.mem_of_mem_erase u.2⟩,
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  have hv_erase : (Finset.univ.erase ⟨0, h0⟩ : Finset V) = Finset.univ.map emb := by
    ext ⟨v, hv⟩
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map]
    refine ⟨fun hv0 ↦ ⟨⟨v, Finset.mem_erase.mpr ⟨Subtype.mk_eq_mk.not.mp hv0, hv⟩⟩,
      trivial, rfl⟩, fun ⟨u, _, hu⟩ ↦ ?_⟩
    intro heq
    have hval := congrArg Subtype.val (hu.trans heq)
    exact (Finset.mem_erase.mp u.2).1 hval
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, h0⟩ : V)), hv_erase, Finset.sum_map]
  rfl

private lemma zsmul_erase_zero_eq_iff {d : ℕ} {V : Finset (Fin d → ℤ)}
    (hAff : AffineIndependent ℝ (fun v : V ↦ LatticePolytope.intCast v.1))
    (h0 : (0 : Fin d → ℤ) ∈ V) {c₁ c₂ : V.erase 0 → ℤ}
    (heq : ∑ u : V.erase 0, c₁ u • u.1 = ∑ u : V.erase 0, c₂ u • u.1) : c₁ = c₂ := by
  classical
  let extCoeff : (V.erase 0 → ℤ) → (V → ℤ) := fun c v ↦
    if hv0 : v.1 = 0 then -∑ u : V.erase 0, c u
    else c ⟨v.1, Finset.mem_erase.mpr ⟨hv0, v.2⟩⟩
  have hsum_lift : ∀ c : V.erase 0 → ℤ,
      ∑ v : V, extCoeff c v • liftPoint v.1 = (∑ u : V.erase 0, c u • u.1, 0) := fun c ↦ by
    rw [sum_vertices_eq_zero_add_erase h0]
    have h0_eval : extCoeff c ⟨0, h0⟩ • liftPoint (0 : Fin d → ℤ) =
        ((0 : Fin d → ℤ), -∑ u : V.erase 0, c u) := by
      ext <;> simp [extCoeff, liftPoint_def]
    have hcongr : ∀ u : V.erase 0,
        extCoeff c ⟨u.1, Finset.mem_of_mem_erase u.2⟩ • liftPoint u.1 = (c u • u.1, c u) := by
      intro u; have hu0 : u.1 ≠ 0 := (Finset.mem_erase.mp u.2).1
      ext <;> simp [extCoeff, hu0, liftPoint_def]
    have her_eval : ∑ u : V.erase 0, extCoeff c ⟨u.1, Finset.mem_of_mem_erase u.2⟩ •
        liftPoint u.1 = (∑ u : V.erase 0, c u • u.1, ∑ u : V.erase 0, c u) := by
      simp only [hcongr]; ext <;> simp [Prod.fst_sum, Prod.snd_sum]
    rw [h0_eval, her_eval]; ext <;> simp
  have hext_eq : extCoeff c₁ = extCoeff c₂ := zsmul_liftPoint_eq_iff hAff
    ((hsum_lift c₁).trans ((congrArg (fun z ↦ (z, (0 : ℤ))) heq).trans (hsum_lift c₂).symm))
  funext u; have hu := congrFun hext_eq ⟨u.1, Finset.mem_of_mem_erase u.2⟩
  simpa [extCoeff, (Finset.mem_erase.mp u.2).1] using hu

private lemma mem_vadd_tangentCone_exists_minimal {d : ℕ} {A : Finset (Fin d → ℤ)}
    (hSimp : Convex.IsSimplex (convexHullA A)) (h0 : (0 : Fin d → ℤ) ∈ simplexVertices A)
    {π : (Fin d → ℤ) × ℤ} {a : Fin d → ℤ}
    (haπ : (a, (0 : ℤ)) - π ∈ vertexLattice (simplexVertices A))
    {vᵢ : Fin d → ℤ} (hv : vᵢ ∈ simplexVertices A) {h : ℕ}
    (ha : a ∈ (h • vᵢ) +ᵥ tangentCone A vᵢ) :
    ∃ g, IsMinimalInResidue A π g ∧ ∃ n : simplexVertices A → ℕ,
      a = (h : ℤ) • vᵢ + g.1 - g.2 • vᵢ +
        ∑ v : simplexVertices A, (n v : ℤ) • (v.1 - vᵢ) := by
  rcases Set.mem_vadd_set.mp ha with ⟨t, ht, rfl⟩
  change h • vᵢ + t ∈ _ at *
  rw [tangentCone_eq_biUnion_minimal hSimp vᵢ] at ht
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at ht
  rcases ht with ⟨πᵢ, _, g', hg', n, rfl⟩
  let Vᵢ := simplexVertices (translateFinset A vᵢ)
  have hVᵢ_eq : Vᵢ = translateFinset (simplexVertices A) vᵢ :=
    simplexVertices_translateFinset A vᵢ
  let pᵢ : (Fin d → ℤ) × ℤ := g' + ∑ v : simplexVertices A, n v • liftPoint (v.1 - vᵢ)
  have hpᵢ_πᵢ : pᵢ - πᵢ ∈ vertexLattice Vᵢ := by
    have hg'_lat := (mem_residueClass.mp (isMinimalInResidue_iff.mp hg').1).2
    have hsum_lat : ∑ v : simplexVertices A, n v • liftPoint (v.1 - vᵢ) ∈ vertexLattice Vᵢ :=
      sum_mem fun v _ ↦ nsmul_mem
        (liftPoint_mem_vertexLattice (hVᵢ_eq ▸ sub_mem_translateFinset v.2)) _
    convert add_mem hg'_lat hsum_lat using 1; dsimp only [pᵢ]; abel
  have ha0_shear : ((h • vᵢ + (g'.1 + ∑ v : simplexVertices A, n v • (v.1 - vᵢ)), (0 : ℤ)) -
      shearCone vᵢ π) ∈ vertexLattice Vᵢ := by
    have hsh := (shearCone_mem_vertexLattice vᵢ).mpr haπ
    rw [hVᵢ_eq]; convert hsh using 1; ext <;> simp [shearCone_apply, sub_eq_add_neg]; abel
  have hsh_sub : shearCone vᵢ π - (π - liftPoint vᵢ) ∈ vertexLattice Vᵢ := by
    rw [hVᵢ_eq]; exact shearCone_sub_sub_liftPoint_mem_vertexLattice h0 hv π
  have hpᵢ_a0 : pᵢ - (h • vᵢ + (g'.1 + ∑ v : simplexVertices A, n v • (v.1 - vᵢ)), (0 : ℤ)) ∈
      vertexLattice Vᵢ := by
    have hp1 : pᵢ.1 = g'.1 + ∑ v : simplexVertices A, n v • (v.1 - vᵢ) := by
      simp [pᵢ, Prod.fst_sum]
    have hcomb : pᵢ - (h • vᵢ + (g'.1 + ∑ v : simplexVertices A, n v • (v.1 - vᵢ)), (0 : ℤ)) =
        (h : ℤ) • liftPoint ((0 : Fin d → ℤ) - vᵢ) +
          (pᵢ.2 - (h : ℤ)) • liftPoint (vᵢ - vᵢ) := by
      refine Prod.ext (funext fun k ↦ ?_) ?_
      · simp only [Prod.fst_sub, hp1, Prod.fst_add, Prod.smul_fst, liftPoint_fst]
        simp only [zero_sub, sub_self, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.zero_apply,
          Finset.sum_apply, Pi.smul_apply]
        simp only [zsmul_eq_mul, nsmul_eq_mul, Int.cast_natCast]
        ring
      · simp only [Prod.snd_sub, sub_zero, Prod.snd_add, Prod.smul_snd, liftPoint_snd,
          zsmul_one, Int.cast_id]
        ring
    rw [hcomb, hVᵢ_eq]
    exact add_mem (zsmul_mem (liftPoint_mem_vertexLattice (sub_mem_translateFinset h0)) _)
      (zsmul_mem (liftPoint_mem_vertexLattice (sub_mem_translateFinset hv)) _)
  have hπᵢ_congr : πᵢ - (π - liftPoint vᵢ) ∈ vertexLattice Vᵢ := by
    have hpᵢ_target : pᵢ - (π - liftPoint vᵢ) ∈ vertexLattice Vᵢ := by
      convert add_mem hpᵢ_a0 (add_mem ha0_shear hsh_sub) using 1; abel
    convert sub_mem hpᵢ_target hpᵢ_πᵢ using 1; abel
  let g := (minimalInResidueShearEquiv h0 hv π).symm
    ⟨g', (isMinimalInResidue_congr hπᵢ_congr).mp hg'⟩
  have hg'1 : g'.1 = g.1.1 - g.1.2 • vᵢ := by
    have h1 := congrArg (fun z ↦ z.1.1)
      ((minimalInResidueShearEquiv h0 hv π).apply_symm_apply
        ⟨g', (isMinimalInResidue_congr hπᵢ_congr).mp hg'⟩)
    rw [minimalInResidueShearEquiv_apply_fst] at h1
    exact h1.symm
  refine ⟨g.1, g.2, n, ?_⟩
  rw [hg'1, vadd_eq_add]; simp only [natCast_zsmul]; abel

private lemma exists_erase_zero_coord_of_mem_vertexCone {d : ℕ} {V : Finset (Fin d → ℤ)}
    (h0 : (0 : Fin d → ℤ) ∈ V) {x g : (Fin d → ℤ) × ℤ} (hxg : x - g ∈ vertexCone V) :
    ∃ c : V.erase 0 → ℕ,
      x.1 - g.1 = ∑ u : V.erase 0, (c u : ℤ) • u.1 ∧
        (∑ u : V.erase 0, (c u : ℤ)) ≤ x.2 - g.2 := by
  rw [vertexCone_eq_coneOver] at hxg
  obtain ⟨cV, hcV⟩ := mem_coneOver_iff_exists_nsmul.mp hxg
  refine ⟨fun u ↦ cV ⟨u.1, Finset.mem_of_mem_erase u.2⟩, ?_, ?_⟩
  · have h1 := congrArg Prod.fst hcV; rw [sum_vertices_eq_zero_add_erase h0] at h1
    simpa [Prod.fst_sum, natCast_zsmul] using h1
  · have h2 := congrArg Prod.snd hcV; rw [sum_vertices_eq_zero_add_erase h0] at h2
    simp only [Prod.snd_sub, Prod.snd_add, Prod.snd_sum, Prod.smul_snd, liftPoint_snd,
      nsmul_one] at h2
    have h0_nn : (0 : ℤ) ≤ (cV ⟨0, h0⟩ : ℤ) := Nat.cast_nonneg _
    change (∑ u : V.erase 0, (cV ⟨u.1, Finset.mem_of_mem_erase u.2⟩ : ℤ)) ≤ _; omega

private lemma mem_nsmul_of_le_sub_snd {d : ℕ} {A : Finset (Fin d → ℤ)}
    (h0 : (0 : Fin d → ℤ) ∈ simplexVertices A) {g : (Fin d → ℤ) × ℤ} (hg : g ∈ coneOver A)
    {h : ℕ} {k : (simplexVertices A).erase 0 → ℕ}
    (hsum : (∑ u : (simplexVertices A).erase 0, (k u : ℤ)) ≤ (h : ℤ) - g.2)
    {a : Fin d → ℤ} (ha : a = g.1 + ∑ u : (simplexVertices A).erase 0, (k u : ℤ) • u.1) :
    a ∈ h • A := by
  let k₀ : ℕ := ((h : ℤ) - g.2 - ∑ u : (simplexVertices A).erase 0, (k u : ℤ)).toNat
  have hk₀ : (k₀ : ℤ) = (h : ℤ) - g.2 - ∑ u : (simplexVertices A).erase 0, (k u : ℤ) :=
    Int.toNat_of_nonneg (by omega)
  let q : (Fin d → ℤ) × ℤ :=
    g + k₀ • liftPoint 0 + ∑ u : (simplexVertices A).erase 0, k u • liftPoint u.1
  have hq_cone : q ∈ coneOver A := add_mem
    (add_mem hg (nsmul_mem (liftPoint_mem_coneOver (simplexVertices_subset A h0)) k₀))
    (sum_mem fun u _ ↦ nsmul_mem
      (liftPoint_mem_coneOver (simplexVertices_subset A (Finset.mem_of_mem_erase u.2))) _)
  have hq_eq : q = (a, (h : ℤ)) := Prod.ext (by simp [q, ha, Prod.fst_sum])
    (by simp only [q, Prod.snd_add, Prod.snd_sum, Prod.smul_snd, liftPoint_snd, nsmul_one]
        omega)
  exact mem_coneOver_iff_mem_nsmul.mp (hq_eq ▸ hq_cone)

private lemma xpi_eq_zero_of_mem_vertexLattice {d : ℕ} {A : Finset (Fin d → ℤ)}
    (hSimp : Convex.IsSimplex (convexHullA A)) {π x_π : (Fin d → ℤ) × ℤ}
    (hπ_lat : π ∈ vertexLattice (simplexVertices A)) (hx_res : x_π ∈ residueClass A π)
    (hx_iff : ∀ y, (∀ x, IsMinimalInResidue A π x → y - x ∈ vertexCone (simplexVertices A)) ↔
      y - x_π ∈ vertexCone (simplexVertices A)) : x_π = 0 := by
  have h0_le_x := pointHeight_nonneg_of_mem_coneOver (mem_residueClass.mp hx_res).1
  have h0m : (0 : (Fin d → ℤ) × ℤ) - x_π ∈ vertexCone (simplexVertices A) :=
    (hx_iff 0).mp fun x hx ↦ by
      simp [(isMinimalInResidue_iff_eq_zero_of_mem_vertexLattice hSimp hπ_lat).mp hx]
  rw [vertexCone_eq_coneOver] at h0m
  have h0m_snd : 0 ≤ -x_π.2 := by simpa using pointHeight_nonneg_of_mem_coneOver h0m
  have hx_snd0 : x_π.2 = 0 := le_antisymm (by omega) h0_le_x
  have hc0 : (x_π.1, (0 : ℤ)) ∈ coneOver A := hx_snd0 ▸ (mem_residueClass.mp hx_res).1
  exact Prod.ext (by simpa using (mem_coneOver_iff_mem_nsmul (h := 0)).mp hc0) hx_snd0

private lemma iInter_vadd_tangentCone_subset_nsmul_of_zero_mem {d : ℕ}
    {A : Finset (Fin d → ℤ)} (hGen : GeneratesIntLattice A)
    (hSimp : Convex.IsSimplex (convexHullA A))
    (h0 : (0 : Fin d → ℤ) ∈ simplexVertices A) {h : ℕ}
    (hh : MeasureTheory.Measure.real MeasureTheory.volume (convexHullA A) *
      ((d + 1).factorial : ℝ) - 2 - 2 * (d : ℝ) ≤ (h : ℝ)) :
    (⋂ v ∈ simplexVertices A, (h • v) +ᵥ tangentCone A v) ⊆
      ((h • A : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) := by
  classical
  intro a ha
  by_cases hd0 : d = 0
  · subst hd0; rw [Subsingleton.elim a 0, Finset.mem_coe]
    simpa using nsmul_mem_of_mem (simplexVertices_subset A h0) h
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    let V := simplexVertices A; let W := V.erase 0
    have hcardV : #V = d + 1 := card_simplexVertices_of_isSimplex hSimp
    have hAffV := affineIndependent_simplexVertices_of_isSimplex hSimp
    have hcardW : #W = d := by rw [Finset.card_erase_of_mem h0, hcardV]; omega
    obtain ⟨π, ⟨_, haπ⟩, _⟩ :=
      existsUnique_mem_fundamentalParallelepiped_sub_mem_vertexLattice hcardV hAffV (a, 0)
    obtain ⟨x_π, hx_res, hx_iff, hx_le⟩ := iInter_minimal_add_vertexCone hGen hSimp π
    have hx_above : ∀ g, IsMinimalInResidue A π g → x_π - g ∈ vertexCone V :=
      fun g hg ↦ (hx_iff x_π).mpr (by simp) g hg
    have ha_vert : ∀ v ∈ V, a ∈ (h • v) +ᵥ tangentCone A v := fun v hv ↦ by
      simp only [Set.mem_iInter] at ha; exact ha v hv
    obtain ⟨g₀, hg₀, n₀, ha_g₀⟩ :=
      mem_vadd_tangentCone_exists_minimal hSimp h0 haπ h0 (ha_vert 0 h0)
    let k₀ : W → ℕ := fun u ↦ n₀ ⟨u.1, Finset.mem_of_mem_erase u.2⟩
    have ha_k₀ : a = g₀.1 + ∑ u : W, (k₀ u : ℤ) • u.1 := by
      have h_er := sum_vertices_eq_zero_add_erase (V := V) h0
        (fun v : V ↦ (n₀ ⟨v.1, v.2⟩ : ℤ) • (v.1 - 0))
      rw [ha_g₀]; simp only [smul_zero, sub_zero, zero_add] at h_er ⊢
      rw [h_er]
    obtain ⟨c, hx_g₀_fst, hc_sum_le⟩ :=
      exists_erase_zero_coord_of_mem_vertexCone (V := V) h0 (hx_above g₀ hg₀)
    let m : W → ℤ := fun u ↦ (k₀ u : ℤ) - (c u : ℤ)
    have ha_xπ : a = x_π.1 + ∑ u : W, m u • u.1 := by
      have hsub : ∑ u : W, m u • u.1 =
          (∑ u : W, (k₀ u : ℤ) • u.1) - (∑ u : W, (c u : ℤ) • u.1) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun u _ ↦ sub_smul (k₀ u : ℤ) (c u : ℤ) u.1
      rw [hsub, ← hx_g₀_fst, ha_k₀]; abel
    by_cases hm_neg : ∀ u : W, m u ≤ -1
    · have hnot_lat : π ∉ vertexLattice V := by
        intro hπ_lat
        have hx0 := xpi_eq_zero_of_mem_vertexLattice hSimp hπ_lat hx_res hx_iff
        have hg0_z : g₀ = 0 :=
          (isMinimalInResidue_iff_eq_zero_of_mem_vertexLattice hSimp hπ_lat).mp hg₀
        have hc_eq0 : c = 0 := by
          have h_sum_c : ∑ u : W, (c u : ℤ) ≤ 0 := by simpa [hx0, hg0_z] using hc_sum_le
          funext u
          have hle : (c u : ℤ) ≤ 0 := (Finset.single_le_sum (f := fun v : W ↦ (c v : ℤ))
            (fun v _ ↦ Nat.cast_nonneg _) (Finset.mem_univ u)).trans h_sum_c
          exact Nat.cast_inj.mp (le_antisymm hle (Nat.cast_nonneg _))
        obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by rw [hcardW]; exact hd_pos)
        have hmu0 := hm_neg ⟨u₀, hu₀⟩
        have hk0_nn : (0 : ℤ) ≤ (k₀ ⟨u₀, hu₀⟩ : ℤ) := Nat.cast_nonneg _
        dsimp only [m] at hmu0; simp [hc_eq0] at hmu0; omega
      have hx_le_h : x_π.2 - 1 ≤ (h : ℤ) := by
        have hR : (x_π.2 : ℝ) - 1 ≤ (h : ℝ) := by
          rcases le_max_iff.mp hx_le with h1 | h2
          · linarith
          · have hnot0 : x_π ≠ 0 := fun h0eq ↦ hnot_lat <| by
              have h1 := (mem_residueClass.mp hx_res).2
              rw [h0eq, zero_sub, neg_mem_iff] at h1; exact h1
            have hx_nn := pointHeight_nonneg_of_mem_coneOver (mem_residueClass.mp hx_res).1
            have hx_ne : x_π.2 ≠ 0 := fun h0snd ↦ hnot0 <| by
              have hc0 : (x_π.1, (0 : ℤ)) ∈ coneOver A := h0snd ▸ (mem_residueClass.mp hx_res).1
              exact Prod.ext (by simpa using (mem_coneOver_iff_mem_nsmul (h := 0)).mp hc0) h0snd
            have hxpos : (0 : ℝ) < (x_π.2 : ℝ) := by
              exact_mod_cast lt_of_le_of_ne hx_nn hx_ne.symm
            linarith
        exact_mod_cast hR
      have hsum_m : ∑ u : W, m u ≤ -(d : ℤ) := by
        have h1 : ∑ u : W, m u ≤ ∑ _u : W, (-1 : ℤ) := Finset.sum_le_sum fun u _ ↦ hm_neg u
        have h2 : ∑ _u : W, (-1 : ℤ) = -(d : ℤ) := by simp [hcardW]
        omega
      have hk₀_sum : (∑ u : W, (k₀ u : ℤ)) ≤ (h : ℤ) - g₀.2 := by
        have hsplit : ∑ u : W, (k₀ u : ℤ) = (∑ u : W, (c u : ℤ)) + ∑ u : W, m u := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun u _ ↦ by dsimp only [m]; omega
        have hd1 : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd_pos
        have hc_diff : (∑ u : W, (c u : ℤ)) ≤ x_π.2 - g₀.2 := hc_sum_le
        omega
      exact mem_nsmul_of_le_sub_snd h0 (mem_residueClass.mp (isMinimalInResidue_iff.mp hg₀).1).1
        hk₀_sum ha_k₀
    · push Not at hm_neg; rcases hm_neg with ⟨u₁, hu₁_gt⟩
      obtain ⟨gⱼ, hgⱼ, n₁, ha_gⱼ⟩ := mem_vadd_tangentCone_exists_minimal hSimp h0 haπ
        (Finset.mem_of_mem_erase u₁.2) (ha_vert u₁.1 (Finset.mem_of_mem_erase u₁.2))
      let n_zero : ℕ := n₁ ⟨0, h0⟩
      let nW : W → ℕ := fun u ↦ if u = u₁ then 0 else n₁ ⟨u.1, Finset.mem_of_mem_erase u.2⟩
      let S_other : ℕ := ∑ u : W, nW u
      let K₁ : ℤ := (h : ℤ) - gⱼ.2 - (n_zero : ℤ) - (S_other : ℤ)
      have hnW_u₁ : nW u₁ = 0 := by simp [nW]
      have ha_K₁ : a = gⱼ.1 + ∑ u : W, (if u = u₁ then K₁ else (nW u : ℤ)) • u.1 := by
        have hsum_V : ∑ v : V, (n₁ v : ℤ) • (v.1 - u₁.1) =
            -(n_zero : ℤ) • u₁.1 + ∑ u : W, (nW u : ℤ) • (u.1 - u₁.1) := by
          rw [sum_vertices_eq_zero_add_erase h0]; congr 1
          · simp [n_zero]
          · exact Finset.sum_congr rfl fun u _ ↦ by by_cases hu : u = u₁ <;> simp [nW, hu]
        have hsum_W : ∑ u : W, (nW u : ℤ) • (u.1 - u₁.1) =
            (∑ u : W, (nW u : ℤ) • u.1) - (S_other : ℤ) • u₁.1 := by
          have h1 : ∑ u : W, (nW u : ℤ) • (u.1 - u₁.1) =
              (∑ u : W, (nW u : ℤ) • u.1) - ∑ u : W, (nW u : ℤ) • u₁.1 := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun u _ ↦ smul_sub (nW u : ℤ) u.1 u₁.1
          rw [h1, ← Finset.sum_smul, show (∑ u : W, (nW u : ℤ)) = (S_other : ℤ) from
            (Nat.cast_sum _ _).symm]
        have hite_sum : ∑ u : W, (if u = u₁ then K₁ else (nW u : ℤ)) • u.1 =
            K₁ • u₁.1 + ∑ u : W, (nW u : ℤ) • u.1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u₁),
            ← Finset.add_sum_erase _ (fun u : W ↦ (nW u : ℤ) • u.1) (Finset.mem_univ u₁)]
          simp only [↓reduceIte, hnW_u₁, Nat.cast_zero, zero_smul, zero_add]
          congr 1; exact Finset.sum_congr rfl fun u hu ↦ by simp [Finset.ne_of_mem_erase hu]
        rw [hite_sum, ha_gⱼ, hsum_V, hsum_W]; dsimp only [K₁]
        simp only [sub_smul, neg_smul, add_sub_assoc]; abel
      obtain ⟨dW, hx_gⱼ_fst, _⟩ :=
        exists_erase_zero_coord_of_mem_vertexCone (V := V) h0 (hx_above gⱼ hgⱼ)
      have hlin_eq : ∑ u : W, ((dW u : ℤ) + m u) • u.1 =
          ∑ u : W, (if u = u₁ then K₁ else (nW u : ℤ)) • u.1 := by
        have hlhs : ∑ u : W, ((dW u : ℤ) + m u) • u.1 = a - gⱼ.1 := by
          have hadd : ∑ u : W, ((dW u : ℤ) + m u) • u.1 =
              (∑ u : W, (dW u : ℤ) • u.1) + ∑ u : W, m u • u.1 := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun u _ ↦ add_smul (dW u : ℤ) (m u) u.1
          rw [hadd, ← hx_gⱼ_fst, ha_xπ]; abel
        exact hlhs.trans (by rw [ha_K₁]; abel)
      have hK₁_eq : (dW u₁ : ℤ) + m u₁ = K₁ := by
        simpa using congrFun (zsmul_erase_zero_eq_iff hAffV h0 hlin_eq) u₁
      have hK₁_nn : 0 ≤ K₁ := by have : (0 : ℤ) ≤ (dW u₁ : ℤ) := Nat.cast_nonneg _; omega
      let k : W → ℕ := fun u ↦ if u = u₁ then K₁.toNat else nW u
      have hk_cast : ∀ u : W, (k u : ℤ) = if u = u₁ then K₁ else (nW u : ℤ) := fun u ↦ by
        by_cases hu : u = u₁
        · subst hu; simp [k, Int.toNat_of_nonneg hK₁_nn]
        · simp [k, hu]
      have hk_sum : (∑ u : W, (k u : ℤ)) ≤ (h : ℤ) - gⱼ.2 := by
        have hsum_eq : ∑ u : W, (k u : ℤ) = K₁ + (S_other : ℤ) := by
          simp only [hk_cast]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u₁),
            show (S_other : ℤ) = ∑ u : W, (nW u : ℤ) from Nat.cast_sum _ _,
            ← Finset.add_sum_erase _ (fun u : W ↦ (nW u : ℤ)) (Finset.mem_univ u₁)]
          simp only [↓reduceIte, hnW_u₁, Nat.cast_zero, zero_add]
          congr 1; exact Finset.sum_congr rfl fun u hu ↦ by simp [Finset.ne_of_mem_erase hu]
        have hn0_nn : (0 : ℤ) ≤ (n_zero : ℤ) := Nat.cast_nonneg _
        dsimp only [K₁] at hsum_eq; omega
      exact mem_nsmul_of_le_sub_snd h0 (mem_residueClass.mp (isMinimalInResidue_iff.mp hgⱼ).1).1
        hk_sum (by simpa only [hk_cast] using ha_K₁)

/-- Effective local-global structure theorem for simplicial sumsets: if $A \subseteq \mathbb{Z}^d$
is a finite set such that $A - A$ generates $\mathbb{Z}^d$ additively and $\Delta_A$ is a
$d$-dimensional simplex, then $hA = \bigcap_{\bm{v} \in V} (h\bm{v} + T_{\bm{v}}(A))$ for all
nonnegative integers $h \ge \mathrm{vol}(\Delta_A) \cdot (d + 1)! - 2 - 2d$. -/
theorem simplex_sumset_structure {d : ℕ} {A : Finset (Fin d → ℤ)}
    (hGen : GeneratesIntLattice A) (hSimp : Convex.IsSimplex (convexHullA A))
    {h : ℕ}
    (hh : MeasureTheory.Measure.real MeasureTheory.volume (convexHullA A) *
      ((d + 1).factorial : ℝ) - 2 - 2 * (d : ℝ) ≤ (h : ℝ)) :
    ((h • A : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) =
      ⋂ v ∈ simplexVertices A, (h • v) +ᵥ tangentCone A v := by
  refine Set.Subset.antisymm (nsmul_subset_iInter_vadd_tangentCone A h) ?_
  intro a ha
  obtain ⟨v₀, hv₀⟩ := simplexVertices_nonempty_of_isSimplex hSimp
  let A' := translateFinset A v₀
  have hGen' : GeneratesIntLattice A' := (generatesIntLattice_translateFinset A v₀).mpr hGen
  have hSimp' : Convex.IsSimplex (convexHullA A') :=
    (isSimplex_convexHullA_translateFinset A v₀).mpr hSimp
  have h0' : (0 : Fin d → ℤ) ∈ simplexVertices A' := by
    rw [simplexVertices_translateFinset]; simpa using sub_mem_translateFinset (v₀ := v₀) hv₀
  have hh' : MeasureTheory.Measure.real MeasureTheory.volume (convexHullA A') *
      ((d + 1).factorial : ℝ) - 2 - 2 * (d : ℝ) ≤ (h : ℝ) := by
    rwa [volume_real_convexHullA_translateFinset]
  have ha' : a - h • v₀ ∈ ⋂ w ∈ simplexVertices A', (h • w) +ᵥ tangentCone A' w := by
    simp only [Set.mem_iInter] at ha ⊢; intro w hw
    have hwV : w + v₀ ∈ simplexVertices A := by
      rw [simplexVertices_translateFinset] at hw; exact mem_translateFinset.mp hw
    rcases Set.mem_vadd_set.mp (ha (w + v₀) hwV) with ⟨t, ht, hat⟩
    rw [vadd_eq_add] at hat
    refine Set.mem_vadd_set.mpr ⟨t, ?_, ?_⟩
    · rwa [tangentCone_translateFinset, add_comm v₀ w]
    · rw [vadd_eq_add, ← hat, smul_add]; abel
  have hmem' : a - h • v₀ ∈ h • A' :=
    iInter_vadd_tangentCone_subset_nsmul_of_zero_mem hGen' hSimp' h0' hh' ha'
  rw [nsmul_translateFinset, mem_translateFinset, sub_add_cancel] at hmem'
  exact hmem'

/-- Indexed-vertex version of `simplex_sumset_structure` for an enumeration
$v : \mathrm{Fin}(d + 1) \to \mathbb{Z}^d$ of the vertices of $\Delta_A$: for all
$h \ge \mathrm{vol}(\Delta_A) \cdot (d + 1)! - 2 - 2d$,
$hA = \bigcap_{i = 1}^{d + 1} (h \bm{v}_i + T_{\bm{v}_i}(A))$. -/
theorem simplex_sumset_structure_indexed {d : ℕ} {A : Finset (Fin d → ℤ)}
    (hGen : GeneratesIntLattice A) (hSimp : Convex.IsSimplex (convexHullA A))
    (v : Fin (d + 1) → Fin d → ℤ)
    (hrange : Set.range (fun i ↦ LatticePolytope.intCast (v i)) =
      (convexHullA A).extremePoints ℝ)
    {h : ℕ}
    (hh : MeasureTheory.Measure.real MeasureTheory.volume (convexHullA A) *
      ((d + 1).factorial : ℝ) - 2 - 2 * (d : ℝ) ≤ (h : ℝ)) :
    ((h • A : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) =
      ⋂ i : Fin (d + 1), (h • v i) +ᵥ tangentCone A (v i) := by
  rw [simplex_sumset_structure hGen hSimp hh, ← image_univ_eq_simplexVertices v hrange]
  ext a; simp

end Papers.arxiv_2009_02140
