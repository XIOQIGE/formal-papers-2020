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

public import Papers.arxiv_2009_02140.VertexLattice

import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Residue Classes, Minimal Cone Elements, Height Bounds, and Cone Intersections

This module formalizes the vertex-lattice residue classes $\mathcal{S}_{\bm{\pi}} \subseteq
\mathcal{C}_A$, minimal elements of $\mathcal{S}_{\bm{\pi}}$, poset decomposition into shifted
vertex cones, nonemptiness under difference-set generation, minimal-element height bounds,
residue-class generating series $\mathcal{S}_{\bm{\pi}}(t)$, and finite intersections of shifted
vertex cones from Section 3 of Michael J. Curran and Leo Goldmakher, *Khovanskii's Theorem and
Effective Results on Sumset Structure* (`arXiv:2009.02140`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2009_02140.residueClass`, `Papers.arxiv_2009_02140.IsMinimalInResidue`,
  `Papers.arxiv_2009_02140.isMinimalInResidue_iff_poset_minimal`,
  `Papers.arxiv_2009_02140.residueClass_eq_biUnion_minimal`: residue classes modulo $\Lambda$,
  minimal elements, poset characterization, and shifted-cone decomposition.
- `Papers.arxiv_2009_02140.residueClass_nonempty`,
  `Papers.arxiv_2009_02140.minimalInResidue_nonempty`: nonemptiness of every residue class and
  its minimal set when $A - A$ generates $\mathbb{Z}^d$ and $\Delta_A$ is a $d$-simplex.
- `Papers.arxiv_2009_02140.pointHeight_le_index_sub_one_of_isMinimalInResidue`,
  `Papers.arxiv_2009_02140.minHeightBound`,
  `Papers.arxiv_2009_02140.finite_isMinimalInResidue`: height bound
  $M \le \mathrm{vol}(\Delta_A) \cdot d! - 1$ and finiteness of minimal elements.
- `Papers.arxiv_2009_02140.residueGenSeries`,
  `Papers.arxiv_2009_02140.cardGenSeries_eq_sum_residueGenSeries`: residue generating series and
  coset decomposition of $\mathcal{C}_A(t)$.
- `Papers.arxiv_2009_02140.cone_intersection_and_height_bound`,
  `Papers.arxiv_2009_02140.iInter_minimal_add_vertexCone`: single-cone representation and height
  bound for intersections of shifted vertex cones in a residue class.

## Source correspondence

- Section 3: `residueClass`, `IsMinimalInResidue`, `isMinimalInResidue_iff_poset_minimal`,
  `mem_residueClass_iff_exists_minimal`, `residueClass_eq_biUnion_minimal`,
  `residueClass_nonempty`, `minimalInResidue_nonempty`, `residueGenSeries`,
  `cardGenSeries_eq_sum_residueGenSeries`.
- Lemma 3.1: `pointHeight_le_index_sub_one_of_isMinimalInResidue`, `minHeightBound`,
  `finite_isMinimalInResidue`, `finite_minimalElements_coneOver`.
- Lemma 3.2 (cone-intersection step): `cone_intersection_and_height_bound`,
  `iInter_minimal_add_vertexCone`.
-/

public section

namespace Papers.arxiv_2009_02140

open scoped Finset Pointwise Polynomial

/-! ### 1. Residue Classes, Minimal Elements, and Poset Decomposition -/

/-- The residue class
$\mathcal{S}_{\bm{\pi}} = \{x \in \mathcal{C}_A : x - \bm{\pi} \in \Lambda\}$
of cone elements congruent to $\bm{\pi}$ modulo the vertex lattice $\Lambda$. -/
noncomputable def residueClass {d : ℕ} (A : Finset (Fin d → ℤ)) (π : (Fin d → ℤ) × ℤ) :
    Set ((Fin d → ℤ) × ℤ) :=
  {x ∈ (coneOver A : Set ((Fin d → ℤ) × ℤ)) | x - π ∈ vertexLattice (simplexVertices A)}

/-- Definitional characterization of `residueClass`. -/
theorem residueClass_def {d : ℕ} (A : Finset (Fin d → ℤ)) (π : (Fin d → ℤ) × ℤ) :
    residueClass A π =
      {x ∈ (coneOver A : Set ((Fin d → ℤ) × ℤ)) | x - π ∈ vertexLattice (simplexVertices A)} := by
  rfl

/-- Membership characterization for `residueClass A π`. -/
@[grind =] theorem mem_residueClass {d : ℕ} {A : Finset (Fin d → ℤ)}
    {π x : (Fin d → ℤ) × ℤ} :
    x ∈ residueClass A π ↔ x ∈ coneOver A ∧ x - π ∈ vertexLattice (simplexVertices A) := by rfl

/-- `residueClass A π` depends only on the coset of $\bm{\pi}$ modulo $\Lambda$. -/
theorem residueClass_congr {d : ℕ} {A : Finset (Fin d → ℤ)} {π₁ π₂ : (Fin d → ℤ) × ℤ}
    (hπ : π₁ - π₂ ∈ vertexLattice (simplexVertices A)) :
    residueClass A π₁ = residueClass A π₂ := by
  ext x; simp only [mem_residueClass]
  exact and_congr_right fun _ ↦
    ⟨fun h ↦ by simpa using add_mem h hπ, fun h ↦ by simpa using sub_mem h hπ⟩

/-- `shearCone` equivariance of `residueClass`. -/
@[simp, grind =] theorem shearCone_mem_residueClass {d : ℕ} {A : Finset (Fin d → ℤ)}
    (v₀ : Fin d → ℤ) {π x : (Fin d → ℤ) × ℤ} :
    shearCone v₀ x ∈ residueClass (translateFinset A v₀) (shearCone v₀ π) ↔
      x ∈ residueClass A π := by
  simp only [mem_residueClass, shearCone_mem_coneOver, ← map_sub, simplexVertices_translateFinset,
    shearCone_mem_vertexLattice]

/-- An element $x \in \mathcal{S}_{\bm{\pi}}$ is minimal if $x - \widetilde{\bm{v}} \notin
\mathcal{C}_A$ for every vertex $\bm{v}$ of $\Delta_A$. -/
def IsMinimalInResidue {d : ℕ} (A : Finset (Fin d → ℤ)) (π x : (Fin d → ℤ) × ℤ) : Prop :=
  x ∈ residueClass A π ∧ ∀ v ∈ simplexVertices A, x - liftPoint v ∉ coneOver A

/-- Definitional characterization of `IsMinimalInResidue`. -/
theorem isMinimalInResidue_def {d : ℕ} (A : Finset (Fin d → ℤ)) (π x : (Fin d → ℤ) × ℤ) :
    IsMinimalInResidue A π x =
      (x ∈ residueClass A π ∧ ∀ v ∈ simplexVertices A, x - liftPoint v ∉ coneOver A) := by rfl

/-- Characterization of `IsMinimalInResidue`. -/
@[grind =] theorem isMinimalInResidue_iff {d : ℕ} {A : Finset (Fin d → ℤ)}
    {π x : (Fin d → ℤ) × ℤ} :
    IsMinimalInResidue A π x ↔
      x ∈ residueClass A π ∧ ∀ v ∈ simplexVertices A, x - liftPoint v ∉ coneOver A := by rfl

/-- `IsMinimalInResidue` depends only on the coset of $\bm{\pi}$ modulo $\Lambda$. -/
theorem isMinimalInResidue_congr {d : ℕ} {A : Finset (Fin d → ℤ)} {π₁ π₂ x : (Fin d → ℤ) × ℤ}
    (hπ : π₁ - π₂ ∈ vertexLattice (simplexVertices A)) :
    IsMinimalInResidue A π₁ x ↔ IsMinimalInResidue A π₂ x := by
  rw [isMinimalInResidue_iff, isMinimalInResidue_iff, residueClass_congr hπ]

/-- `shearCone` equivariance of `IsMinimalInResidue`. -/
@[simp, grind =] theorem shearCone_isMinimalInResidue {d : ℕ} {A : Finset (Fin d → ℤ)}
    (v₀ : Fin d → ℤ) {π x : (Fin d → ℤ) × ℤ} :
    IsMinimalInResidue (translateFinset A v₀) (shearCone v₀ π) (shearCone v₀ x) ↔
      IsMinimalInResidue A π x := by
  simp only [isMinimalInResidue_iff, shearCone_mem_residueClass, simplexVertices_translateFinset]
  refine and_congr_right fun _ ↦ ⟨fun h v hv hmem ↦ ?_, fun h w hw hmem ↦ ?_⟩
  · refine h (v - v₀) (sub_mem_translateFinset hv) ?_
    rwa [← shearCone_liftPoint, ← map_sub, shearCone_mem_coneOver]
  · have hwA : w + v₀ ∈ simplexVertices A := mem_translateFinset.mp hw
    have hw_eq : liftPoint w = shearCone v₀ (liftPoint (w + v₀)) := by
      rw [shearCone_liftPoint, add_sub_cancel_right]
    rw [hw_eq, ← map_sub, shearCone_mem_coneOver] at hmem; exact h (w + v₀) hwA hmem

/-- Poset characterization of minimal elements: $x \in \mathcal{S}_{\bm{\pi}}$ is minimal iff no
distinct $y \in \mathcal{S}_{\bm{\pi}}$ satisfies $x - y \in \Lambda^+$. -/
theorem isMinimalInResidue_iff_poset_minimal {d : ℕ} {A : Finset (Fin d → ℤ)}
    {π x : (Fin d → ℤ) × ℤ} :
    IsMinimalInResidue A π x ↔
      x ∈ residueClass A π ∧
        ∀ y ∈ residueClass A π, x - y ∈ vertexCone (simplexVertices A) → y = x := by
  refine ⟨fun ⟨hx, hmin⟩ ↦ ⟨hx, fun y hy hxy ↦ ?_⟩, fun ⟨hx, hpos⟩ ↦ ⟨hx, fun v hv hmem ↦ ?_⟩⟩
  · rw [vertexCone_eq_coneOver] at hxy; obtain ⟨n, hn⟩ := mem_coneOver_iff_exists_nsmul.mp hxy
    by_cases h0 : ∀ v : simplexVertices A, n v = 0
    · exact (sub_eq_zero.mp
        (hn.trans (Finset.sum_eq_zero fun v _ ↦ by rw [h0 v, zero_smul]))).symm
    · classical
      push Not at h0; rcases h0 with ⟨v₀, hv₀⟩
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hv₀
      have hsplit : ∑ u : simplexVertices A, n u • liftPoint u.1 =
          liftPoint v₀.1 + (k • liftPoint v₀.1 +
            ∑ u ∈ Finset.univ.erase v₀, n u • liftPoint u.1) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀), hk, succ_nsmul, add_comm (k • _),
          add_assoc]
      have hsub : x - liftPoint v₀.1 = y + (k • liftPoint v₀.1 +
          ∑ u ∈ Finset.univ.erase v₀, n u • liftPoint u.1) := by
        calc x - liftPoint v₀.1 = y + (x - y) - liftPoint v₀.1 := by abel
          _ = y + (k • liftPoint v₀.1 + ∑ u ∈ Finset.univ.erase v₀, n u • liftPoint u.1) := by
            rw [hn, hsplit]; abel
      have hconeV : coneOver (simplexVertices A) ≤ coneOver A :=
        coneOver_mono (simplexVertices_subset A)
      exact False.elim (hmin v₀.1 v₀.2 (hsub ▸ add_mem hy.1 (hconeV (add_mem
        (nsmul_mem (liftPoint_mem_coneOver v₀.2) k)
        (sum_mem fun u _ ↦ nsmul_mem (liftPoint_mem_coneOver u.2) _)))))
  · let y := x - liftPoint v
    have hy : y ∈ residueClass A π :=
      ⟨hmem, by
        rw [mem_residueClass] at hx
        simpa [y, sub_right_comm] using sub_mem hx.2 (liftPoint_mem_vertexLattice hv)⟩
    have heq := congrArg Prod.snd (hpos y hy
      (by simpa [y, vertexCone_eq_coneOver] using liftPoint_mem_coneOver hv))
    simp [y, liftPoint_def] at heq

/-- Every element of $\mathcal{S}_{\bm{\pi}}$ lies in $x + \Lambda^+$ for some minimal element
$x$. -/
theorem mem_residueClass_iff_exists_minimal {d : ℕ} {A : Finset (Fin d → ℤ)}
    {π y : (Fin d → ℤ) × ℤ} :
    y ∈ residueClass A π ↔
      ∃ x, IsMinimalInResidue A π x ∧ y - x ∈ vertexCone (simplexVertices A) := by
  refine ⟨fun hy ↦ ?_, fun ⟨x, hx, hyx⟩ ↦ ?_⟩
  · classical
    have hstrong : ∀ k : ℕ, ∀ z : (Fin d → ℤ) × ℤ, z ∈ residueClass A π → z.2.toNat = k →
        ∃ x, IsMinimalInResidue A π x ∧ z - x ∈ vertexCone (simplexVertices A) := by
      intro k; induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro z hz hzk
        by_cases hmin : ∀ v ∈ simplexVertices A, z - liftPoint v ∉ coneOver A
        · exact ⟨z, ⟨hz, hmin⟩, by simp⟩
        · push Not at hmin; rcases hmin with ⟨v, hv, hzv⟩
          let z' := z - liftPoint v
          have hz' : z' ∈ residueClass A π :=
            ⟨hzv, by
              rw [mem_residueClass] at hz
              simpa [z', sub_right_comm] using sub_mem hz.2 (liftPoint_mem_vertexLattice hv)⟩
          have hlt : z'.2.toNat < k := by
            have hz_cone : z ∈ coneOver A := (mem_residueClass.mp hz).1
            have h1 : (z'.2.toNat : ℤ) + 1 = (k : ℤ) := by
              rw [← hzk, Int.toNat_of_nonneg (pointHeight_nonneg_of_mem_coneOver hzv),
                Int.toNat_of_nonneg (pointHeight_nonneg_of_mem_coneOver hz_cone)]
              simp [Prod.snd_sub]
            omega
          obtain ⟨x, hx, hz'x⟩ := ih z'.2.toNat hlt z' hz' rfl
          exact ⟨x, hx, (show z - x = (z' - x) + liftPoint v by simp [z']; abel) ▸
            add_mem hz'x (by rw [vertexCone_eq_coneOver]; exact liftPoint_mem_coneOver hv)⟩
    exact hstrong y.2.toNat y hy rfl
  · have hcone : vertexCone (simplexVertices A) ≤ coneOver A := by
      rw [vertexCone_eq_coneOver]; exact coneOver_mono (simplexVertices_subset A)
    obtain ⟨hx_cone, hx_lat⟩ := mem_residueClass.mp (isMinimalInResidue_iff.mp hx).1
    exact mem_residueClass.mpr ⟨by simpa using add_mem hx_cone (hcone hyx),
      by simpa using add_mem (mem_vertexLattice_of_mem_vertexCone hyx) hx_lat⟩

/-- Decomposition of $\mathcal{S}_{\bm{\pi}}$ as the union of cones $x + \Lambda^+$ over minimal
elements. -/
theorem residueClass_eq_biUnion_minimal {d : ℕ} (A : Finset (Fin d → ℤ)) (π : (Fin d → ℤ) × ℤ) :
    residueClass A π =
      ⋃ x ∈ {x | IsMinimalInResidue A π x}, {y | y - x ∈ vertexCone (simplexVertices A)} := by
  ext y; simp only [mem_residueClass_iff_exists_minimal, Set.mem_iUnion, Set.mem_ofPred_eq,
    exists_prop]

private lemma addSubmonoid_closure_eq_top_of_addSubgroup_closure_eq_top {G : Type*}
    [AddCommGroup G] [Finite G] {S : Set G} (hS : AddSubgroup.closure S = ⊤) :
    AddSubmonoid.closure S = ⊤ := by
  let H : AddSubgroup G :=
    { carrier := (AddSubmonoid.closure S : Set G)
      add_mem' := add_mem
      zero_mem' := zero_mem _
      neg_mem' := fun {g} hg ↦ by
        obtain ⟨m, hmpos, hmg⟩ :=
          isOfFinAddOrder_iff_nsmul_eq_zero.mp (isOfFinAddOrder_of_finite g)
        have hneg : -g = (m - 1) • g := add_left_cancel (a := g)
          (by rw [add_neg_cancel, ← succ_nsmul', Nat.sub_add_cancel hmpos, hmg])
        rw [hneg]; exact nsmul_mem hg _ }
  have hle : AddSubgroup.closure S ≤ H := by
    rw [AddSubgroup.closure_le]; exact fun x hx ↦ AddSubmonoid.subset_closure hx
  rw [hS] at hle; exact eq_top_iff.mpr fun g _ ↦ hle trivial

/-- When $A - A$ generates $\mathbb{Z}^d$ and $\Delta_A$ is a $d$-simplex, every residue class
$\mathcal{S}_{\bm{\pi}}$ is nonempty. -/
theorem residueClass_nonempty {d : ℕ} {A : Finset (Fin d → ℤ)} (hGen : GeneratesIntLattice A)
    (hSimp : Convex.IsSimplex (convexHullA A)) (π : (Fin d → ℤ) × ℤ) :
    (residueClass A π).Nonempty := by
  obtain ⟨v₀, hv₀⟩ := simplexVertices_nonempty_of_isSimplex hSimp
  let A' := translateFinset A v₀
  have hSimp' : Convex.IsSimplex (convexHullA A') :=
    (isSimplex_convexHullA_translateFinset A v₀).mpr hSimp
  have h0V' : (0 : Fin d → ℤ) ∈ simplexVertices A' := by
    rw [simplexVertices_translateFinset]; simpa using sub_mem_translateFinset (v₀ := v₀) hv₀
  have hclA' : AddSubgroup.closure (A' : Set (Fin d → ℤ)) = ⊤ :=
    (generatesIntLattice_iff_closure_eq_top_of_zero_mem (simplexVertices_subset A' h0V')).mp
      ((generatesIntLattice_translateFinset A v₀).mpr hGen)
  let V' := simplexVertices A'
  let Q := ((Fin d → ℤ) × ℤ) ⧸ vertexLattice V'
  have : Finite (fundamentalParallelepiped V') := (finite_fundamentalParallelepiped V').to_subtype
  have : Finite Q := Finite.of_equiv _
    (fundamentalParallelepipedEquivQuotient (card_simplexVertices_of_isSimplex hSimp')
      (affineIndependent_simplexVertices_of_isSimplex hSimp'))
  let q : ((Fin d → ℤ) × ℤ) →+ Q := QuotientAddGroup.mk' (vertexLattice V')
  have hq01 : q (0, 1) = 0 := by
    rw [← liftPoint_def 0]
    exact (QuotientAddGroup.eq_zero_iff _).mpr (liftPoint_mem_vertexLattice h0V')
  have hq_proj : ∀ p : (Fin d → ℤ) × ℤ, q p = q (p.1, 0) := fun p ↦ by
    have hp : p = (p.1, 0) + p.2 • ((0 : Fin d → ℤ), (1 : ℤ)) := by ext <;> simp
    nth_rw 1 [hp]; rw [map_add, map_zsmul, hq01, zsmul_zero, add_zero]
  let φ : (Fin d → ℤ) →+ Q :=
    { toFun := fun x ↦ q (x, 0)
      map_zero' := map_zero q
      map_add' := fun x y ↦ by simpa using map_add q (x, 0) (y, 0) }
  let S : Set Q := q '' (liftPoint '' (A' : Set (Fin d → ℤ)))
  have hclS : AddSubgroup.closure S = ⊤ := by
    rw [eq_top_iff]; intro z _; obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective z
    change q p ∈ AddSubgroup.closure S; rw [hq_proj p]
    have hp1 : p.1 ∈ AddSubgroup.closure (A' : Set (Fin d → ℤ)) := by rw [hclA']; trivial
    have hmap : φ p.1 ∈ AddSubgroup.closure (φ '' (A' : Set (Fin d → ℤ))) := by
      rw [← AddMonoidHom.map_closure]; exact ⟨p.1, hp1, rfl⟩
    exact AddSubgroup.closure_mono
      (by rintro _ ⟨a, ha, rfl⟩
          exact ⟨liftPoint a, ⟨a, ha, rfl⟩, (hq_proj (liftPoint a)).trans (by simp [φ])⟩)
      hmap
  have hmap_cone : AddSubmonoid.map q (coneOver A') = ⊤ := by
    rw [coneOver_def, AddMonoidHom.map_mclosure]
    exact addSubmonoid_closure_eq_top_of_addSubgroup_closure_eq_top hclS
  have hmem : q (shearCone v₀ π) ∈ AddSubmonoid.map q (coneOver A') := by rw [hmap_cone]; trivial
  rcases AddSubmonoid.mem_map.mp hmem with ⟨y', hy'cone, hy'eq⟩
  refine ⟨(shearCone v₀).symm y', ?_⟩
  rw [← shearCone_mem_residueClass v₀, AddEquiv.apply_symm_apply, mem_residueClass]
  refine ⟨hy'cone, ?_⟩
  convert neg_mem (QuotientAddGroup.eq.mp hy'eq) using 1; abel

/-- When $A - A$ generates $\mathbb{Z}^d$ and $\Delta_A$ is a $d$-simplex, every residue class
$\mathcal{S}_{\bm{\pi}}$ has at least one minimal element. -/
theorem minimalInResidue_nonempty {d : ℕ} {A : Finset (Fin d → ℤ)} (hGen : GeneratesIntLattice A)
    (hSimp : Convex.IsSimplex (convexHullA A)) (π : (Fin d → ℤ) × ℤ) :
    {x | IsMinimalInResidue A π x}.Nonempty := by
  obtain ⟨y, hy⟩ := residueClass_nonempty hGen hSimp π
  obtain ⟨x, hx, _⟩ := mem_residueClass_iff_exists_minimal.mp hy; exact ⟨x, hx⟩

/-- For simplicial $\Delta_A$, $\mathcal{C}_A \cap \Lambda = \Lambda^+$. -/
theorem mem_vertexLattice_iff_mem_vertexCone_of_mem_coneOver {d : ℕ} {A : Finset (Fin d → ℤ)}
    (hSimp : Convex.IsSimplex (convexHullA A)) {p : (Fin d → ℤ) × ℤ} (hp : p ∈ coneOver A) :
    p ∈ vertexLattice (simplexVertices A) ↔ p ∈ vertexCone (simplexVertices A) := by
  refine ⟨fun hlat ↦ ?_, mem_vertexLattice_of_mem_vertexCone⟩
  obtain ⟨c, rfl⟩ := mem_vertexLattice_iff_exists_zsmul.mp hlat
  rw [sum_zsmul_mem_vertexCone_iff_nonneg (affineIndependent_simplexVertices_of_isSimplex hSimp)]
  intro v; have hnonneg := coneCoord_nonneg_of_mem_coneOver hSimp hp v
  rw [coneCoord_sum_zsmul] at hnonneg; exact_mod_cast hnonneg

/-- On the origin residue class ($\bm{\pi} \in \Lambda$), $\mathcal{S}_{\bm{\pi}} = \Lambda^+$. -/
theorem residueClass_eq_vertexCone_of_mem_vertexLattice {d : ℕ} {A : Finset (Fin d → ℤ)}
    (hSimp : Convex.IsSimplex (convexHullA A)) {π : (Fin d → ℤ) × ℤ}
    (hπ : π ∈ vertexLattice (simplexVertices A)) :
    residueClass A π = (vertexCone (simplexVertices A) : Set ((Fin d → ℤ) × ℤ)) := by
  rw [residueClass_congr (by simpa using hπ : π - 0 ∈ vertexLattice (simplexVertices A))]
  ext x; simp only [mem_residueClass, sub_zero, SetLike.mem_coe]
  refine ⟨fun ⟨hx, hlat⟩ ↦
    (mem_vertexLattice_iff_mem_vertexCone_of_mem_coneOver hSimp hx).mp hlat, fun hx ↦ ?_⟩
  have hcone : vertexCone (simplexVertices A) ≤ coneOver A := by
    rw [vertexCone_eq_coneOver]; exact coneOver_mono (simplexVertices_subset A)
  exact ⟨hcone hx, mem_vertexLattice_of_mem_vertexCone hx⟩

/-- On the origin residue class ($\bm{\pi} \in \Lambda$), $(0, 0)$ is the unique minimal element.
-/
theorem isMinimalInResidue_iff_eq_zero_of_mem_vertexLattice {d : ℕ} {A : Finset (Fin d → ℤ)}
    (hSimp : Convex.IsSimplex (convexHullA A)) {π x : (Fin d → ℤ) × ℤ}
    (hπ : π ∈ vertexLattice (simplexVertices A)) :
    IsMinimalInResidue A π x ↔ x = 0 := by
  rw [isMinimalInResidue_iff_poset_minimal,
    residueClass_eq_vertexCone_of_mem_vertexLattice hSimp hπ]
  refine ⟨fun ⟨hx, hmin⟩ ↦ (hmin 0 (zero_mem _) (by simpa using hx)).symm, ?_⟩
  rintro rfl; refine ⟨zero_mem _, fun y hy h0y ↦ ?_⟩
  have hy0 : y.2 = 0 := le_antisymm
    (by
      have h := pointHeight_nonneg_of_mem_coneOver (vertexCone_eq_coneOver _ ▸ h0y)
      simpa using h)
    (pointHeight_nonneg_of_mem_coneOver (vertexCone_eq_coneOver _ ▸ hy))
  have hyA : (y.1, (0 : ℤ)) ∈ coneOver (simplexVertices A) := by
    rw [← hy0, ← vertexCone_eq_coneOver]; exact hy
  have hy1 : y.1 = 0 := by simpa using (mem_coneOver_iff_mem_nsmul (h := 0)).mp hyA
  ext <;> simp [hy1, hy0]

/-! ### 2. Minimal-Element Height Bounds, Residue Series, and Cone Intersections -/

/-- Integer minimal-height bound: when $\Delta_A$ is a $d$-simplex, every minimal element
$x \in \mathcal{S}_{\bm{\pi}}$ has height at most
$[(\mathbb{Z}^d \times \mathbb{Z}) : \Lambda] - 1$. -/
theorem pointHeight_le_index_sub_one_of_isMinimalInResidue {d : ℕ} {A : Finset (Fin d → ℤ)}
    (hSimp : Convex.IsSimplex (convexHullA A)) {π x : (Fin d → ℤ) × ℤ}
    (hmin : IsMinimalInResidue A π x) :
    x.2 ≤ ((vertexLattice (simplexVertices A)).index : ℤ) - 1 := by
  obtain ⟨hx_cone, hx_lat⟩ := mem_residueClass.mp (isMinimalInResidue_iff.mp hmin).1
  have hx0 : 0 ≤ x.2 := pointHeight_nonneg_of_mem_coneOver hx_cone
  let M : ℕ := x.2.toNat
  have hxM : x.2 = (M : ℤ) := (Int.toNat_of_nonneg hx0).symm
  obtain ⟨a, ha, hxeq⟩ := exists_fin_sum_liftPoint_of_mem_nsmul
    (mem_coneOver_iff_mem_nsmul.mp (by rw [← hxM]; exact hx_cone))
  have hxeq' : x = ∑ i : Fin M, liftPoint (a i) := by rw [← hxeq, ← hxM]
  let V := simplexVertices A
  let pref : Fin (M + 1) → (Fin d → ℤ) × ℤ := fun k ↦
    ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ i.1 < k.1), liftPoint (a i)
  have hinj : Function.Injective (fun k : Fin (M + 1) ↦
      (QuotientAddGroup.mk (pref k) : ((Fin d → ℤ) × ℤ) ⧸ vertexLattice V)) := by
    intro k₁ k₂ heq
    wlog hlt : k₁.1 < k₂.1 generalizing k₁ k₂
    · rcases lt_trichotomy k₁.1 k₂.1 with h1 | h2 | h3
      · exact False.elim (hlt h1)
      · exact Fin.ext h2
      · exact (this heq.symm h3).symm
    exfalso
    let S : Finset (Fin M) := Finset.univ.filter (fun i : Fin M ↦ k₁.1 ≤ i.1 ∧ i.1 < k₂.1)
    let w : (Fin d → ℤ) × ℤ := ∑ i ∈ S, liftPoint (a i)
    let y : (Fin d → ℤ) × ℤ := ∑ i ∈ Finset.univ \ S, liftPoint (a i)
    have hpref_split : pref k₂ = pref k₁ + w := by
      have hunion : Finset.univ.filter (fun i : Fin M ↦ i.1 < k₂.1) =
          Finset.univ.filter (fun i : Fin M ↦ i.1 < k₁.1) ∪ S := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S]
        omega
      have hdisj : Disjoint (Finset.univ.filter (fun i : Fin M ↦ i.1 < k₁.1)) S := by
        rw [Finset.disjoint_filter]; intro i _ hi1 hi2; omega
      simp only [pref, w, hunion, Finset.sum_union hdisj]
    have hw_lat : w ∈ vertexLattice V := by
      simpa [hpref_split] using QuotientAddGroup.eq.mp heq
    have hw_vcone : w ∈ vertexCone V :=
      (mem_vertexLattice_iff_mem_vertexCone_of_mem_coneOver hSimp
        (sum_mem fun i _ ↦ liftPoint_mem_coneOver (ha i))).mp hw_lat
    have hx_wy : x = w + y := by
      rw [hxeq', ← Finset.sum_sdiff (Finset.subset_univ S), add_comm]
    have hy_res : y ∈ residueClass A π := mem_residueClass.mpr
      ⟨sum_mem fun i _ ↦ liftPoint_mem_coneOver (ha i),
       (show y - π = (x - π) - w by rw [hx_wy]; abel) ▸ sub_mem hx_lat hw_lat⟩
    have hy_eq_x := (isMinimalInResidue_iff_poset_minimal.mp hmin).2 y hy_res
      (by rw [hx_wy, add_sub_cancel_right]; exact hw_vcone)
    have hw0 : w = 0 := by rw [hy_eq_x] at hx_wy; simpa using hx_wy
    have hm_mem : (⟨k₁.1, by omega⟩ : Fin M) ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hw2_pos : 0 < w.2 := by
      rw [show w.2 = (#S : ℤ) by simp [w, Prod.snd_sum]]
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_, hm_mem⟩)
    rw [hw0] at hw2_pos; exact lt_irrefl 0 hw2_pos
  have : Finite (fundamentalParallelepiped V) := (finite_fundamentalParallelepiped V).to_subtype
  have : Finite (((Fin d → ℤ) × ℤ) ⧸ vertexLattice V) := Finite.of_equiv _
    (fundamentalParallelepipedEquivQuotient (card_simplexVertices_of_isSimplex hSimp)
      (affineIndependent_simplexVertices_of_isSimplex hSimp))
  have hle : M + 1 ≤ (vertexLattice V).index := by
    simpa [Nat.card_fin, AddSubgroup.index] using Nat.card_le_card_of_injective _ hinj
  have hleZ : (M : ℤ) + 1 ≤ ((vertexLattice V).index : ℤ) := by exact_mod_cast hle
  rw [hxM]; linarith

/-- Real minimal-height bound: when $\Delta_A$ is a $d$-dimensional simplex, every minimal
element $(\bm{\alpha}, M) \in \mathcal{S}_{\bm{\pi}}$ satisfies
$M \le \mathrm{vol}(\Delta_A) \cdot d! - 1$. -/
theorem minHeightBound {d : ℕ} {A : Finset (Fin d → ℤ)}
    (hSimp : Convex.IsSimplex (convexHullA A)) {π x : (Fin d → ℤ) × ℤ}
    (hmin : IsMinimalInResidue A π x) :
    (x.2 : ℝ) ≤
      MeasureTheory.Measure.real MeasureTheory.volume (convexHullA A) *
        (d.factorial : ℝ) - 1 := by
  have hle : (x.2 : ℝ) ≤ ((vertexLattice (simplexVertices A)).index : ℝ) - 1 := by
    exact_mod_cast pointHeight_le_index_sub_one_of_isMinimalInResidue hSimp hmin
  rwa [cast_index_vertexLattice_eq_volume_mul_factorial hSimp] at hle

/-- Every residue class $\mathcal{S}_{\bm{\pi}}$ has finitely many minimal elements. -/
theorem finite_isMinimalInResidue {d : ℕ} {A : Finset (Fin d → ℤ)}
    (hSimp : Convex.IsSimplex (convexHullA A)) {π : (Fin d → ℤ) × ℤ} :
    {x | IsMinimalInResidue A π x}.Finite := by
  let D := (vertexLattice (simplexVertices A)).index
  refine ((Finset.range D).finite_toSet.biUnion fun h _ ↦ finite_coneOver_height A h).subset ?_
  intro x hx
  have hx_cone := (mem_residueClass.mp (isMinimalInResidue_iff.mp hx).1).1
  have hx0 := pointHeight_nonneg_of_mem_coneOver hx_cone
  have hle := pointHeight_le_index_sub_one_of_isMinimalInResidue hSimp hx
  have hlt : x.2.toNat < D := by
    have h1 : (x.2.toNat : ℤ) ≤ (D : ℤ) - 1 := by rwa [Int.toNat_of_nonneg hx0]
    omega
  exact Set.mem_biUnion (Finset.mem_range.mpr hlt) ⟨hx_cone, (Int.toNat_of_nonneg hx0).symm⟩

/-- The set of all minimal elements across all residue classes of $\mathcal{C}_A$ is finite. -/
theorem finite_minimalElements_coneOver {d : ℕ} {A : Finset (Fin d → ℤ)}
    (hSimp : Convex.IsSimplex (convexHullA A)) :
    {x | ∃ π, IsMinimalInResidue A π x}.Finite := by
  let D := (vertexLattice (simplexVertices A)).index
  refine ((Finset.range D).finite_toSet.biUnion fun h _ ↦ finite_coneOver_height A h).subset ?_
  rintro x ⟨π, hx⟩
  have hx_cone := (mem_residueClass.mp (isMinimalInResidue_iff.mp hx).1).1
  have hx0 := pointHeight_nonneg_of_mem_coneOver hx_cone
  have hle := pointHeight_le_index_sub_one_of_isMinimalInResidue hSimp hx
  have hlt : x.2.toNat < D := by
    have h1 : (x.2.toNat : ℤ) ≤ (D : ℤ) - 1 := by rwa [Int.toNat_of_nonneg hx0]
    omega
  exact Set.mem_biUnion (Finset.mem_range.mpr hlt) ⟨hx_cone, (Int.toNat_of_nonneg hx0).symm⟩

/-- The generating series $\mathcal{S}_{\bm{\pi}}(t) = \sum_{x \in \mathcal{S}_{\bm{\pi}}}
t^{\mathrm{height}(x)} \in \mathbb{Q}\llbracket t \rrbracket$ of a residue class. -/
noncomputable def residueGenSeries {d : ℕ} (A : Finset (Fin d → ℤ)) (π : (Fin d → ℤ) × ℤ) :
    PowerSeries ℚ :=
  PowerSeries.mk fun h ↦ ({x ∈ residueClass A π | x.2 = (h : ℤ)}.ncard : ℚ)

/-- Definitional characterization of `residueGenSeries`. -/
theorem residueGenSeries_def {d : ℕ} (A : Finset (Fin d → ℤ)) (π : (Fin d → ℤ) × ℤ) :
    residueGenSeries A π =
      PowerSeries.mk fun h ↦ ({x ∈ residueClass A π | x.2 = (h : ℤ)}.ncard : ℚ) := by rfl

/-- Coefficient $h$ of `residueGenSeries A π`. -/
@[simp, grind =] theorem coeff_residueGenSeries {d : ℕ} (A : Finset (Fin d → ℤ))
    (π : (Fin d → ℤ) × ℤ) (h : ℕ) :
    PowerSeries.coeff h (residueGenSeries A π) =
      ({x ∈ residueClass A π | x.2 = (h : ℤ)}.ncard : ℚ) := PowerSeries.coeff_mk h _

/-- Decomposition of $\mathcal{C}_A(t)$ across $\Pi$:
$\mathcal{C}_A(t) = \sum_{\bm{\pi} \in \Pi} \mathcal{S}_{\bm{\pi}}(t)$. -/
theorem cardGenSeries_eq_sum_residueGenSeries {d : ℕ} {A : Finset (Fin d → ℤ)}
    (hSimp : Convex.IsSimplex (convexHullA A)) :
    cardGenSeries A =
      ∑ π ∈ (finite_fundamentalParallelepiped (simplexVertices A)).toFinset,
        residueGenSeries A π := by
  classical
  let V := simplexVertices A; let Pfin := (finite_fundamentalParallelepiped V).toFinset
  ext h; rw [coeff_cardGenSeries, map_sum, ← ncard_coneOver_height_eq_card_nsmul]
  let Sh := (finite_coneOver_height A h).toFinset
  let F : ((Fin d → ℤ) × ℤ) → Finset ((Fin d → ℤ) × ℤ) := fun π ↦
    Sh.filter (fun x ↦ x - π ∈ vertexLattice V)
  have hunion : Sh = Pfin.biUnion F := by
    ext x; simp only [Finset.mem_biUnion, F, Finset.mem_filter]
    refine ⟨fun hx ↦ ?_, fun ⟨_, _, hx, _⟩ ↦ hx⟩
    obtain ⟨π, ⟨hπ, hxπ⟩, _⟩ := existsUnique_mem_fundamentalParallelepiped_sub_mem_vertexLattice
      (card_simplexVertices_of_isSimplex hSimp)
      (affineIndependent_simplexVertices_of_isSimplex hSimp) x
    exact ⟨π, (finite_fundamentalParallelepiped V).mem_toFinset.mpr hπ, hx, hxπ⟩
  have hdisj : (Pfin : Set ((Fin d → ℤ) × ℤ)).PairwiseDisjoint F := by
    intro π₁ hπ₁ π₂ hπ₂ hne
    change Disjoint (F π₁) (F π₂); rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [F, Finset.mem_filter] at hx1 hx2
    exact hne ((existsUnique_mem_fundamentalParallelepiped_sub_mem_vertexLattice
      (card_simplexVertices_of_isSimplex hSimp)
      (affineIndependent_simplexVertices_of_isSimplex hSimp) x).unique
      ⟨(finite_fundamentalParallelepiped V).mem_toFinset.mp hπ₁, hx1.2⟩
      ⟨(finite_fundamentalParallelepiped V).mem_toFinset.mp hπ₂, hx2.2⟩)
  rw [Set.ncard_eq_toFinset_card _ (finite_coneOver_height A h),
    congrArg Finset.card hunion, Finset.card_biUnion hdisj, Nat.cast_sum]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [coeff_residueGenSeries, show {x ∈ residueClass A π | x.2 = (h : ℤ)} = (F π : Set _) by
    ext x; simp only [Set.mem_ofPred_eq, mem_residueClass, Finset.mem_coe, F, Finset.mem_filter,
      Sh, Set.Finite.mem_toFinset]; tauto, Set.ncard_coe_finset]

/-- Finite intersection of shifted vertex cones in a residue class: for any nonempty finite subset
$t \subseteq \mathcal{S}_{\bm{\pi}}$, $\bigcap_{x \in t} (x + \Lambda^+) = x_t + \Lambda^+$ for an
element $x_t \in \mathcal{S}_{\bm{\pi}}$ satisfying $x_t.2 \le (d + 1) \max_{x \in t} x.2 - d$
whenever $\bm{\pi} \notin \Lambda$. -/
theorem cone_intersection_and_height_bound {d : ℕ} {A : Finset (Fin d → ℤ)}
    (hSimp : Convex.IsSimplex (convexHullA A)) {π : (Fin d → ℤ) × ℤ}
    {t : Finset ((Fin d → ℤ) × ℤ)} (ht : t.Nonempty) (ht_res : ∀ x ∈ t, x ∈ residueClass A π) :
    ∃ x_t ∈ residueClass A π,
      (∀ y, (∀ x ∈ t, y - x ∈ vertexCone (simplexVertices A)) ↔
        y - x_t ∈ vertexCone (simplexVertices A)) ∧
      (π ∉ vertexLattice (simplexVertices A) →
        x_t.2 ≤ (d + 1 : ℤ) * t.sup' ht Prod.snd - (d : ℤ)) := by
  let V := simplexVertices A
  have hcard := card_simplexVertices_of_isSimplex hSimp
  have hAff := affineIndependent_simplexVertices_of_isSimplex hSimp
  let π₀ := canonRep hcard hAff π
  obtain ⟨hπ₀_mem, hπ_π₀, hπ₀_fract⟩ := canonRep_mem_and_fract hcard hAff π
  have hrep_eq : ∀ x ∈ t, canonRep hcard hAff x = π₀ := fun x hxt ↦
    (canonRep_eq_iff hcard hAff).mpr (mem_residueClass.mp (ht_res x hxt)).2
  have hc_nonneg : ∀ x ∈ t, ∀ v : V, 0 ≤ coordFloor hcard hAff x v := fun x hxt v ↦ by
    rw [coordFloor_def]
    exact Int.floor_nonneg.mpr
      (coneCoord_nonneg_of_mem_coneOver hSimp (mem_residueClass.mp (ht_res x hxt)).1 v)
  let cSup : V → ℤ := fun v ↦ t.sup' ht (fun x ↦ coordFloor hcard hAff x v)
  let x_t : (Fin d → ℤ) × ℤ := π₀ + ∑ v : V, cSup v • liftPoint v.1
  have hiff : ∀ y, (∀ x ∈ t, y - x ∈ vertexCone V) ↔ y - x_t ∈ vertexCone V := fun y ↦ by
    refine ⟨fun hy ↦ ?_, fun hy x hxt ↦ ?_⟩
    · rcases ht with ⟨x₁, hx₁⟩
      have hy_rep : canonRep hcard hAff y = π₀ := (canonRep_eq_iff hcard hAff).mpr <| by
        have h1 := mem_vertexLattice_of_mem_vertexCone (hy x₁ hx₁)
        have h2 := (mem_residueClass.mp (ht_res x₁ hx₁)).2
        simpa using add_mem h1 h2
      have hy_diff : y - x_t = ∑ v : V, (coordFloor hcard hAff y v - cSup v) • liftPoint v.1 := by
        dsimp only [x_t]
        nth_rw 1 [← canonRep_add_sum_coordFloor hcard hAff y]
        rw [hy_rep, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ (sub_zsmul ..).symm
      rw [hy_diff, sum_zsmul_mem_vertexCone_iff_nonneg hAff]; intro v; rw [sub_nonneg]
      refine Finset.sup'_le _ _ fun x hxt ↦ ?_
      have hyx : y - x =
          ∑ u : V, (coordFloor hcard hAff y u - coordFloor hcard hAff x u) • liftPoint u.1 := by
        conv_lhs =>
          rw [← canonRep_add_sum_coordFloor hcard hAff y,
            ← canonRep_add_sum_coordFloor hcard hAff x]
        rw [hy_rep, hrep_eq x hxt, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ (sub_zsmul ..).symm
      exact sub_nonneg.mp ((sum_zsmul_mem_vertexCone_iff_nonneg hAff _).mp (hyx ▸ hy x hxt) v)
    · have hxt_x : x_t - x =
          ∑ v : V, (cSup v - coordFloor hcard hAff x v) • liftPoint v.1 := by
        conv_lhs => rw [← canonRep_add_sum_coordFloor hcard hAff x]
        dsimp only [x_t]
        rw [hrep_eq x hxt, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ (sub_zsmul ..).symm
      have hmem : x_t - x ∈ vertexCone V := by
        rw [hxt_x, sum_zsmul_mem_vertexCone_iff_nonneg hAff]; intro v; rw [sub_nonneg]
        exact Finset.le_sup' (fun z ↦ coordFloor hcard hAff z v) hxt
      simpa using add_mem hy hmem
  have hxt_res : x_t ∈ residueClass A π := by
    rcases ht with ⟨x₁, hx₁⟩
    have h0 : x_t - x₁ ∈ vertexCone V := (hiff x_t).mpr (by simp) x₁ hx₁
    have hcone : vertexCone V ≤ coneOver A := by
      rw [vertexCone_eq_coneOver]; exact coneOver_mono (simplexVertices_subset A)
    refine mem_residueClass.mpr
      ⟨by simpa using add_mem (mem_residueClass.mp (ht_res x₁ hx₁)).1 (hcone h0), ?_⟩
    have h1 : x_t - π₀ ∈ vertexLattice V := by
      simp only [x_t, add_sub_cancel_left]; exact mem_vertexLattice_iff_exists_zsmul.mpr ⟨_, rfl⟩
    have h2 : π - π₀ ∈ vertexLattice V := hπ_π₀
    convert sub_mem h1 h2 using 1; abel
  refine ⟨x_t, hxt_res, hiff, fun hπ_not ↦ ?_⟩
  have hπ₀_ne : π₀ ≠ 0 := fun h0 ↦ hπ_not <| by
    have h2 : π - π₀ ∈ vertexLattice V := hπ_π₀
    rwa [h0, sub_zero] at h2
  let l : V → ℝ := fun v ↦ Int.fract (coneCoord hcard hAff π v)
  have hl_bounds : ∀ v : V, 0 ≤ l v ∧ l v < 1 := fun v ↦ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hl_π₀_snd : (π₀.2 : ℝ) = ∑ v : V, l v := by
    have h := congrFun hπ₀_fract none
    simpa [LatticePolytope.intCast_apply, l] using h
  let v₀ : V := ⟨(simplexVertices_nonempty_of_isSimplex hSimp).choose,
    (simplexVertices_nonempty_of_isSimplex hSimp).choose_spec⟩
  have hl_pos : 0 < ∑ u ∈ Finset.univ.erase v₀, l u := by
    by_contra hle; push Not at hle
    have h0_erase : ∀ u ∈ Finset.univ.erase v₀, l u = 0 := fun u hu ↦
      le_antisymm ((Finset.single_le_sum (fun z _ ↦ (hl_bounds z).1) hu).trans hle)
        (hl_bounds u).1
    have hπ2_eq : (π₀.2 : ℝ) = l v₀ := by
      rw [hl_π₀_snd, ← Finset.add_sum_erase _ _ (Finset.mem_univ v₀),
        Finset.sum_eq_zero h0_erase, add_zero]
    have hπ2_zero : π₀.2 = 0 := by
      have h0Z : 0 ≤ π₀.2 := by exact_mod_cast (hπ2_eq ▸ (hl_bounds v₀).1 : (0 : ℝ) ≤ π₀.2)
      have h1Z : π₀.2 < 1 := by exact_mod_cast (hπ2_eq ▸ (hl_bounds v₀).2 : (π₀.2 : ℝ) < 1)
      omega
    have hl_all : ∀ u : V, l u = 0 := fun u ↦ by
      by_cases huv : u = v₀
      · rw [huv, ← hπ2_eq, hπ2_zero, Int.cast_zero]
      · exact h0_erase u (Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩)
    have hπ_zero : LatticePolytope.intCast (liftEquivOption d π₀) =
        LatticePolytope.intCast (liftEquivOption d 0) := by
      rw [hπ₀_fract, map_zero, LatticePolytope.intCast_zero]
      exact Finset.sum_eq_zero fun u _ ↦ by change l u • _ = 0; rw [hl_all u, zero_smul]
    exact hπ₀_ne ((liftEquivOption d).injective (LatticePolytope.intCast_injective hπ_zero))
  have hc_le : ∀ x ∈ t, ∀ u ∈ Finset.univ.erase v₀,
      coordFloor hcard hAff x u ≤ t.sup' ht Prod.snd - 1 := by
    intro x hxt u hu
    have hx_eq : x = π₀ + ∑ z : V, coordFloor hcard hAff x z • liftPoint z.1 := by
      rw [← hrep_eq x hxt, canonRep_add_sum_coordFloor]
    have hx2 : x.2 = π₀.2 + ∑ z : V, coordFloor hcard hAff x z := by
      nth_rw 1 [hx_eq]; simp [Prod.snd_sum]
    have hl_v₀_nonneg : 0 ≤ l v₀ + (coordFloor hcard hAff x v₀ : ℝ) :=
      add_nonneg (hl_bounds v₀).1 (by exact_mod_cast hc_nonneg x hxt v₀)
    have herase_lt_real :
        ((∑ z ∈ Finset.univ.erase v₀, coordFloor hcard hAff x z : ℤ) : ℝ) < (x.2 : ℝ) := by
      have htot : (x.2 : ℝ) = (l v₀ + (coordFloor hcard hAff x v₀ : ℝ)) +
          ((∑ z ∈ Finset.univ.erase v₀, l z) +
            ∑ z ∈ Finset.univ.erase v₀, (coordFloor hcard hAff x z : ℝ)) := by
        rw [hx2, Int.cast_add, hl_π₀_snd, Int.cast_sum,
          ← Finset.add_sum_erase _ l (Finset.mem_univ v₀),
          ← Finset.add_sum_erase _ (fun z ↦ (coordFloor hcard hAff x z : ℝ))
            (Finset.mem_univ v₀)]
        ring
      rw [Int.cast_sum]; linarith
    have herase_lt : ∑ z ∈ Finset.univ.erase v₀, coordFloor hcard hAff x z < x.2 := by
      exact_mod_cast herase_lt_real
    have hcu_le := Finset.single_le_sum (fun z _ ↦ hc_nonneg x hxt z) hu
    have hx_le := Finset.le_sup' Prod.snd hxt
    omega
  obtain ⟨x₀, hx₀, hx₀_eq⟩ := Finset.exists_mem_eq_sup' ht (fun x ↦ coordFloor hcard hAff x v₀)
  have hbase : π₀.2 + cSup v₀ ≤ t.sup' ht Prod.snd := by
    have hx₀_snd : x₀.2 = π₀.2 + coordFloor hcard hAff x₀ v₀ +
        ∑ z ∈ Finset.univ.erase v₀, coordFloor hcard hAff x₀ z := by
      have h1 : x₀ = π₀ + ∑ z : V, coordFloor hcard hAff x₀ z • liftPoint z.1 := by
        rw [← hrep_eq x₀ hx₀, canonRep_add_sum_coordFloor]
      have h2 : x₀.2 = π₀.2 + ∑ z : V, coordFloor hcard hAff x₀ z := by
        nth_rw 1 [h1]; simp [Prod.snd_sum]
      rw [h2, ← Finset.add_sum_erase _ _ (Finset.mem_univ v₀), add_assoc]
    have her_nn : 0 ≤ ∑ z ∈ Finset.univ.erase v₀, coordFloor hcard hAff x₀ z :=
      Finset.sum_nonneg fun z _ ↦ hc_nonneg x₀ hx₀ z
    have hcSup_v₀ : cSup v₀ = coordFloor hcard hAff x₀ v₀ := hx₀_eq
    have hx₀_le := Finset.le_sup' Prod.snd hx₀
    omega
  have herase_sup : ∑ u ∈ Finset.univ.erase v₀, cSup u ≤ (d : ℤ) * (t.sup' ht Prod.snd - 1) := by
    have hcard_erase : #(Finset.univ.erase v₀ : Finset V) = d := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, Fintype.card_coe,
        hcard]
      omega
    calc ∑ u ∈ Finset.univ.erase v₀, cSup u
        ≤ ∑ _u ∈ Finset.univ.erase v₀, (t.sup' ht Prod.snd - 1) :=
          Finset.sum_le_sum fun u hu ↦ Finset.sup'_le _ _ fun x hxt ↦ hc_le x hxt u hu
      _ = (d : ℤ) * (t.sup' ht Prod.snd - 1) := by
          rw [Finset.sum_const, hcard_erase, nsmul_eq_mul]
  have hxt_snd : x_t.2 = (π₀.2 + cSup v₀) + ∑ u ∈ Finset.univ.erase v₀, cSup u := by
    have h1 : x_t.2 = π₀.2 + ∑ u : V, cSup u := by simp [x_t, Prod.snd_sum]
    rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ v₀), add_assoc]
  linarith

/-- Intersection of minimal cones in a residue class: when $A - A$ generates $\mathbb{Z}^d$ and
$\Delta_A$ is a $d$-simplex, $\bigcap_{x \text{ minimal in } \mathcal{S}_{\bm{\pi}}}
(x + \Lambda^+) = x_{\bm{\pi}} + \Lambda^+$ for an element $x_{\bm{\pi}} \in
\mathcal{S}_{\bm{\pi}}$ of height at most $\max(\mathrm{vol}(\Delta_A) \cdot (d + 1)! - 1 - 2d,
0)$. -/
theorem iInter_minimal_add_vertexCone {d : ℕ} {A : Finset (Fin d → ℤ)}
    (hGen : GeneratesIntLattice A) (hSimp : Convex.IsSimplex (convexHullA A))
    (π : (Fin d → ℤ) × ℤ) :
    ∃ x_π ∈ residueClass A π,
      (∀ y, (∀ x, IsMinimalInResidue A π x → y - x ∈ vertexCone (simplexVertices A)) ↔
        y - x_π ∈ vertexCone (simplexVertices A)) ∧
      (x_π.2 : ℝ) ≤ max (MeasureTheory.Measure.real MeasureTheory.volume (convexHullA A) *
        ((d + 1).factorial : ℝ) - 1 - 2 * (d : ℝ)) 0 := by
  by_cases hπ_lat : π ∈ vertexLattice (simplexVertices A)
  · refine ⟨0, ?_, fun y ↦ ?_, by simp⟩
    · rw [residueClass_eq_vertexCone_of_mem_vertexLattice hSimp hπ_lat]; exact zero_mem _
    · simp only [isMinimalInResidue_iff_eq_zero_of_mem_vertexLattice hSimp hπ_lat, forall_eq,
        sub_zero]
  · let Mfin := (finite_isMinimalInResidue hSimp (π := π)).toFinset
    have hMne : Mfin.Nonempty := by
      obtain ⟨x, hx⟩ := minimalInResidue_nonempty hGen hSimp π
      exact ⟨x, (finite_isMinimalInResidue hSimp).mem_toFinset.mpr hx⟩
    obtain ⟨x_π, hx_res, hx_iff, hx_le⟩ := cone_intersection_and_height_bound hSimp hMne
      fun x hx ↦ (isMinimalInResidue_iff.mp
        ((finite_isMinimalInResidue hSimp).mem_toFinset.mp hx)).1
    refine ⟨x_π, hx_res, fun y ↦ ?_, le_max_of_le_left ?_⟩
    · rw [← hx_iff y]
      exact ⟨fun h x hx ↦ h x ((finite_isMinimalInResidue hSimp).mem_toFinset.mp hx),
        fun h x hx ↦ h x ((finite_isMinimalInResidue hSimp).mem_toFinset.mpr hx)⟩
    · obtain ⟨x₁, hx₁, hx₁_eq⟩ := Finset.exists_mem_eq_sup' hMne Prod.snd
      have hsup_le : ((Mfin.sup' hMne Prod.snd : ℤ) : ℝ) ≤
          MeasureTheory.Measure.real MeasureTheory.volume (convexHullA A) *
            (d.factorial : ℝ) - 1 := by
        rw [hx₁_eq]
        exact minHeightBound hSimp ((finite_isMinimalInResidue hSimp).mem_toFinset.mp hx₁)
      have hx_real : (x_π.2 : ℝ) ≤
          (d + 1 : ℝ) * ((Mfin.sup' hMne Prod.snd : ℤ) : ℝ) - (d : ℝ) := by
        exact_mod_cast hx_le hπ_lat
      have hfac : ((d + 1).factorial : ℝ) = (d + 1 : ℝ) * (d.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hd1_nn : (0 : ℝ) ≤ (d + 1 : ℝ) := by positivity
      calc (x_π.2 : ℝ)
          ≤ (d + 1 : ℝ) * ((Mfin.sup' hMne Prod.snd : ℤ) : ℝ) - (d : ℝ) := hx_real
        _ ≤ (d + 1 : ℝ) * (MeasureTheory.Measure.real MeasureTheory.volume (convexHullA A) *
              (d.factorial : ℝ) - 1) - (d : ℝ) :=
            sub_le_sub_right (mul_le_mul_of_nonneg_left hsup_le hd1_nn) _
        _ = MeasureTheory.Measure.real MeasureTheory.volume (convexHullA A) *
              ((d + 1).factorial : ℝ) - 1 - 2 * (d : ℝ) := by rw [hfac]; ring

end Papers.arxiv_2009_02140
