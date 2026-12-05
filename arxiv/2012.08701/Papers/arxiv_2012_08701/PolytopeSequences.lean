module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cory V. Frontin, Gage S. Walters, Freddie D. Witherden, Carl W. Lee, David M. Williams, and
David L. Darmofal, "Foundations of Space-Time Finite Element Methods: Polytopes, Interpolation,
and Integration", arXiv:2012.08701, https://arxiv.org/abs/2012.08701. Original paper copyright
(c) 2020 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, constructions, and theorems translated and formalized in
Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.RegularPolytope

/-!
# 0/1-Polytope Degeneration Sequences (`arXiv:2012.08701`, Section 2)

Formalization of Section 2 of Frontin, Walters, Witherden, Lee, Williams, and Darmofal,
*Foundations of Space-Time Finite Element Methods: Polytopes, Interpolation, and Integration*
(`main.tex`).

## Main declarations

- **Coordinate helpers**: `Papers.«arxiv-2012.08701».toLp2`, `Papers.«arxiv-2012.08701».snoc2`.
- **Unit cube, standard simplex, 0/1-polytopes, and prisms**:
  `Papers.«arxiv-2012.08701».unitCubeVerts`, `Papers.«arxiv-2012.08701».unitCube`,
  `Papers.«arxiv-2012.08701».convexHull_unitCubeVerts`,
  `Papers.«arxiv-2012.08701».stdSimplexVerts`, `Papers.«arxiv-2012.08701».stdSimplex`,
  `Papers.«arxiv-2012.08701».mem_stdSimplex_iff`,
  `Papers.«arxiv-2012.08701».isFullDimensional_stdSimplex`,
  `Papers.«arxiv-2012.08701».IsZeroOnePolytope`,
  `Papers.«arxiv-2012.08701».extremePoints_convexHull_of_subset_unitCubeVerts`,
  `Papers.«arxiv-2012.08701».isPolytope_of_isZeroOnePolytope`,
  `Papers.«arxiv-2012.08701».polytopePrism`,
  `Papers.«arxiv-2012.08701».polytopePrism_convexHull`.
- **First degeneration sequence**: `Papers.«arxiv-2012.08701».degenVertexList`,
`Papers.«arxiv-2012.08701».degenPolyVerts`,
  `Papers.«arxiv-2012.08701».degenPoly`, `Papers.«arxiv-2012.08701».degenVertexList_length`,
  `Papers.«arxiv-2012.08701».degenVertexList_nodup`,
  `Papers.«arxiv-2012.08701».degenVertexList_toFinset`,
  `Papers.«arxiv-2012.08701».degenPoly_zero`,
  `Papers.«arxiv-2012.08701».degenPoly_isZeroOnePolytope`,
  `Papers.«arxiv-2012.08701».degenPoly_isFullDimensional`,
  `Papers.«arxiv-2012.08701».degenVertex_mem_extremePoints`,
  `Papers.«arxiv-2012.08701».degenPoly_succ`, `Papers.«arxiv-2012.08701».degenPoly_two_mul`,
  `Papers.«arxiv-2012.08701».degenPoly_prism_step`, `Papers.«arxiv-2012.08701».degenPoly_last`,
  `Papers.«arxiv-2012.08701».degenPoly_four_eight`,
  `Papers.«arxiv-2012.08701».degenPoly_four_eleven`, and low-dimensional
  explicit sequences (`degenVertexList_{two,three,four}`, `degenPoly_four_{zero,two,four,six}`).

## Source correspondence

`main.tex`, Section 2 (lines 197–373):
- Unit $d$-cube, 0/1-polytopes, standard $d$-simplex (lines 201–207): `unitCubeVerts`, `unitCube`,
  `convexHull_unitCubeVerts`, `stdSimplexVerts`, `stdSimplex`, `mem_stdSimplex_iff`,
  `isFullDimensional_stdSimplex`, `IsZeroOnePolytope`, `isPolytope_of_isZeroOnePolytope`,
  `extremePoints_convexHull_of_subset_unitCubeVerts`.
- First sequence, prism recursion, and Table 1 (lines 210–316):
  `polytopePrism`, `polytopePrism_convexHull`, `degenVertexList`, `degenPoly`, `degenPoly_two_mul`,
  `degenPoly_prism_step`, `degenPoly_last`, `degenVertexList_{two,three,four}`,
  `degenPoly_four_{zero,two,four,six,eight,eleven}`.
-/

@[expose] public section

open Set Finset

namespace Papers.arxiv_2012_08701

/-! ### 1. Euclidean coordinate helpers -/

section CoordHelpers

/-- Embed a coordinate vector `Fin d → ℝ` into `EuclideanSpace ℝ (Fin d)`. -/
def toLp2 {d : ℕ} (x : Fin d → ℝ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
theorem toLp2_def {d : ℕ} (x : Fin d → ℝ) : toLp2 x = WithLp.toLp 2 x := rfl
@[simp, grind =] theorem toLp2_apply {d : ℕ} (x : Fin d → ℝ) (i : Fin d) : toLp2 x i = x i := rfl
@[simp] theorem toLp2_ofLp {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : toLp2 x.ofLp = x := rfl

/-- `Papers.«arxiv-2012.08701».toLp2` is injective. -/
theorem toLp2_injective {d : ℕ} : Function.Injective (toLp2 (d := d)) := fun _ _ h ↦ by
  ext i; exact congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z i) h

@[simp] theorem toLp2_inj {d : ℕ} {x y : Fin d → ℝ} : toLp2 x = toLp2 y ↔ x = y :=
  toLp2_injective.eq_iff
@[simp] theorem toLp2_zero {d : ℕ} : toLp2 (0 : Fin d → ℝ) = 0 := rfl

/-- Append a real coordinate `c` to `v : EuclideanSpace ℝ (Fin d)` via `Fin.snoc`. -/
def snoc2 {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) := toLp2 (Fin.snoc v c)
theorem snoc2_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    snoc2 v c = toLp2 (Fin.snoc v c) := rfl
@[simp, grind =] theorem snoc2_castSucc {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (c : ℝ)
    (i : Fin d) : snoc2 v c i.castSucc = v i := by simp [snoc2]
@[simp, grind =] theorem snoc2_last {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    snoc2 v c (Fin.last d) = c := by simp [snoc2]
@[simp, grind =] theorem toLp2_init_snoc2 {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    toLp2 (Fin.init (snoc2 v c)) = v := by ext i; simp [Fin.init]
@[simp] theorem snoc2_init_last {d : ℕ} (x : EuclideanSpace ℝ (Fin (d + 1))) :
    snoc2 (toLp2 (Fin.init x)) (x (Fin.last d)) = x := by
  ext i; refine Fin.lastCases (by simp) (fun j ↦ by simp [Fin.init]) i

/-- `Papers.«arxiv-2012.08701».snoc2` is injective in `(v, c)`. -/
theorem snoc2_injective {d : ℕ} {v₁ v₂ : EuclideanSpace ℝ (Fin d)} {c₁ c₂ : ℝ}
    (h : snoc2 v₁ c₁ = snoc2 v₂ c₂) : v₁ = v₂ ∧ c₁ = c₂ :=
  ⟨by simpa only [toLp2_init_snoc2] using
      congrArg (fun z : EuclideanSpace ℝ (Fin (d + 1)) ↦ toLp2 (Fin.init z)) h,
   by simpa only [snoc2_last] using
      congrArg (fun z : EuclideanSpace ℝ (Fin (d + 1)) ↦ z (Fin.last d)) h⟩

@[simp] theorem snoc2_inj {d : ℕ} {v₁ v₂ : EuclideanSpace ℝ (Fin d)} {c₁ c₂ : ℝ} :
    snoc2 v₁ c₁ = snoc2 v₂ c₂ ↔ v₁ = v₂ ∧ c₁ = c₂ :=
  ⟨snoc2_injective, fun ⟨h₁, h₂⟩ ↦ by subst h₁ h₂; rfl⟩

end CoordHelpers

/-! ### 2. Unit cube, standard simplex, 0/1-polytopes, and prisms -/

section CubeAndSimplex

/-- The `2 ^ d` vertices of the unit `d`-cube in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def unitCubeVerts (d : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) := by
  classical
  exact (Finset.univ : Finset (Fin d → Bool)).image
    (fun b ↦ toLp2 fun i ↦ if b i then (1 : ℝ) else 0)

theorem unitCubeVerts_def (d : ℕ) :
    unitCubeVerts d = @Finset.image (Fin d → Bool) (EuclideanSpace ℝ (Fin d))
      (Classical.decEq _) (fun b ↦ toLp2 fun i ↦ if b i then (1 : ℝ) else 0) Finset.univ := by
  classical ext v; simp [unitCubeVerts]

@[simp, grind =] theorem mem_unitCubeVerts_iff {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} :
    v ∈ unitCubeVerts d ↔ ∀ i, v i = 0 ∨ v i = 1 := by
  classical
  refine ⟨fun hv i ↦ ?_, fun hv ↦ Finset.mem_image.mpr
    ⟨fun i ↦ decide (v i = 1), Finset.mem_univ _, ?_⟩⟩
  · rcases Finset.mem_image.mp hv with ⟨b, _, rfl⟩; cases b i <;> simp
  · ext i; rcases hv i with h | h <;> simp [h]

/-- The vertex set of the unit `d`-cube has cardinality `2 ^ d`. -/
@[simp] theorem card_unitCubeVerts (d : ℕ) : (unitCubeVerts d).card = 2 ^ d := by
  classical
  rw [unitCubeVerts, Finset.card_image_of_injective _ fun b₁ b₂ h ↦ funext fun i ↦ by
    have hi := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z i) h
    simp only [toLp2_apply] at hi
    cases h₁ : b₁ i <;> cases h₂ : b₂ i <;> first | rfl | simp [h₁, h₂] at hi]
  simp

/-- The origin `0` is a vertex of the unit `d`-cube. -/
theorem zero_mem_unitCubeVerts (d : ℕ) : (0 : EuclideanSpace ℝ (Fin d)) ∈ unitCubeVerts d :=
  mem_unitCubeVerts_iff.mpr fun _ ↦ Or.inl rfl

/-- The vertex set of the unit `d`-cube is nonempty. -/
theorem unitCubeVerts_nonempty (d : ℕ) : (unitCubeVerts d).Nonempty := ⟨0, zero_mem_unitCubeVerts d⟩

/-- The unit `d`-cube `[0, 1]^d` in `EuclideanSpace ℝ (Fin d)`. -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}
theorem unitCube_def (d : ℕ) :
    unitCube d = {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} := rfl
@[simp, grind =] theorem mem_unitCube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitCube d ↔ ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

/-- The unit `d`-cube is convex. -/
theorem convex_unitCube (d : ℕ) : Convex ℝ (unitCube d) := by
  intro x hx y hy a b ha hb hab i; have hx' := hx i; have hy' := hy i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact ⟨by nlinarith [hx'.1, hy'.1], by nlinarith [hx'.2, hy'.2]⟩

/-- The `d + 1` vertices of the standard `d`-simplex: `0` and the coordinate unit vectors. -/
noncomputable def stdSimplexVerts (d : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) := by
  classical exact insert 0 (Finset.univ.image (fun i : Fin d ↦ toLp2 (Pi.single i (1 : ℝ))))

theorem stdSimplexVerts_def (d : ℕ) :
    stdSimplexVerts d = @insert (EuclideanSpace ℝ (Fin d)) _
      (@Finset.instInsert _ (Classical.decEq _)) 0
      (@Finset.image (Fin d) (EuclideanSpace ℝ (Fin d)) (Classical.decEq _)
        (fun i : Fin d ↦ toLp2 (Pi.single i (1 : ℝ))) Finset.univ) := by
  classical ext v; simp [stdSimplexVerts]

@[simp, grind =] theorem mem_stdSimplexVerts_iff {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} :
    v ∈ stdSimplexVerts d ↔ v = 0 ∨ ∃ i : Fin d, v = toLp2 (Pi.single i (1 : ℝ)) := by
  classical simp [stdSimplexVerts, eq_comm]

/-- The vertex set of the standard `d`-simplex has cardinality `d + 1`. -/
@[simp] theorem card_stdSimplexVerts (d : ℕ) : (stdSimplexVerts d).card = d + 1 := by
  classical
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∉
      Finset.univ.image (fun i : Fin d ↦ toLp2 (Pi.single i (1 : ℝ))) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]; rintro ⟨i, hi⟩
    have hi' := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z i) hi; simp at hi'
  have hinj : Function.Injective (fun i : Fin d ↦ toLp2 (Pi.single i (1 : ℝ))) := fun i j hij ↦ by
    have hij' := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z i) hij
    simp only [toLp2_apply, Pi.single_apply] at hij'
    by_contra hne; simp [hne] at hij'
  rw [stdSimplexVerts, Finset.card_insert_of_notMem h0, Finset.card_image_of_injective _ hinj,
    Finset.card_fin]

/-- The vertex set of the standard `d`-simplex is nonempty. -/
theorem stdSimplexVerts_nonempty (d : ℕ) : (stdSimplexVerts d).Nonempty :=
  ⟨0, mem_stdSimplexVerts_iff.mpr (Or.inl rfl)⟩

/-- Every vertex of the standard `d`-simplex is a vertex of the unit `d`-cube. -/
theorem stdSimplexVerts_subset_unitCubeVerts (d : ℕ) : stdSimplexVerts d ⊆ unitCubeVerts d := by
  intro v hv; rw [mem_unitCubeVerts_iff]
  rcases mem_stdSimplexVerts_iff.mp hv with rfl | ⟨j, rfl⟩
  · intro _; exact Or.inl rfl
  · intro i; by_cases hij : i = j <;> simp [hij]

/-- A `0/1`-vertex lies in `stdSimplexVerts d` iff its coordinate sum is at most `1`. -/
theorem mem_stdSimplexVerts_iff_sum_le_one {d : ℕ} {v : EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ unitCubeVerts d) : v ∈ stdSimplexVerts d ↔ ∑ i, v i ≤ 1 := by
  rw [mem_unitCubeVerts_iff] at hv; rw [mem_stdSimplexVerts_iff]
  refine ⟨by rintro (rfl | ⟨j, rfl⟩) <;> simp, fun hsum ↦ ?_⟩
  by_cases h0 : ∀ i, v i = 0
  · left; ext i; exact h0 i
  · push Not at h0; obtain ⟨j, hj⟩ := h0; have hvj : v j = 1 := (hv j).resolve_left hj
    refine Or.inr ⟨j, ?_⟩; ext i; by_cases hij : i = j
    · simp [hij, hvj]
    · have hvi0 : v i = 0 := (hv i).elim id fun _ ↦ by
        have hnn : ∀ k ∈ (Finset.univ : Finset (Fin d)), 0 ≤ v k := fun k _ ↦ by
          rcases hv k with hk | hk <;> linarith
        have hpair := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ ({i, j} : Finset (Fin d))) fun k _ _ ↦ hnn k (Finset.mem_univ k)
        rw [Finset.sum_pair hij] at hpair; linarith
      simp [hij, hvi0]

/-- The standard `d`-simplex in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def stdSimplex (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  convexHull ℝ (stdSimplexVerts d : Set (EuclideanSpace ℝ (Fin d)))
theorem stdSimplex_def (d : ℕ) :
    stdSimplex d = convexHull ℝ (stdSimplexVerts d : Set (EuclideanSpace ℝ (Fin d))) := rfl

/-- Coordinate characterization of the standard `d`-simplex. -/
theorem mem_stdSimplex_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ stdSimplex d ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1 := by
  constructor
  · intro hx
    have hconv : Convex ℝ {y : EuclideanSpace ℝ (Fin d) | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1} := by
      intro y₁ hy₁ y₂ hy₂ a b ha hb _
      refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hy₁.1 i)) (mul_nonneg hb (hy₂.1 i)), ?_⟩
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]; nlinarith [hy₁.2, hy₂.2]
    refine convexHull_min (fun v hv ↦ ?_) hconv hx
    rcases mem_stdSimplexVerts_iff.mp (Finset.mem_coe.mp hv) with rfl | ⟨j, rfl⟩
    · simp
    · exact ⟨fun i ↦ by by_cases h : i = j <;> simp [h], by simp⟩
  · rintro ⟨hnonneg, hsum⟩
    let w : Option (Fin d) → ℝ := fun o ↦ o.elim (1 - ∑ i, x i) x
    let p : Option (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun o ↦ o.elim 0 (fun i ↦ toLp2 (Pi.single i (1 : ℝ)))
    have hw_nn : ∀ o ∈ (Finset.univ : Finset (Option (Fin d))), 0 ≤ w o := fun o _ ↦ by
      cases o with | none => simpa [w] using sub_nonneg.mpr hsum | some i => exact hnonneg i
    have hw_sum : ∑ o ∈ (Finset.univ : Finset (Option (Fin d))), w o = 1 := by
      rw [Fintype.sum_option]; simp [w]
    have hp_mem : ∀ o ∈ (Finset.univ : Finset (Option (Fin d))),
        p o ∈ convexHull ℝ (stdSimplexVerts d : Set (EuclideanSpace ℝ (Fin d))) := fun o _ ↦
      subset_convexHull ℝ _ (Finset.mem_coe.mpr (by
        cases o with
        | none => exact mem_stdSimplexVerts_iff.mpr (Or.inl rfl)
        | some i => exact mem_stdSimplexVerts_iff.mpr (Or.inr ⟨i, rfl⟩)))
    have hrepr : ∑ o ∈ (Finset.univ : Finset (Option (Fin d))), w o • p o = x := by
      rw [Fintype.sum_option]; ext j
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, w, p, Option.elim_none,
        Option.elim_some, PiLp.zero_apply, mul_zero, zero_add]
      change (∑ k : Fin d, x k • toLp2 (Pi.single k (1 : ℝ))) j = x j; simp [Pi.single_apply]
    have hmem := (convex_convexHull ℝ (stdSimplexVerts d : Set (EuclideanSpace ℝ (Fin d)))).sum_mem
      (z := p) hw_nn hw_sum hp_mem
    rwa [hrepr] at hmem

/-- The standard `d`-simplex is contained in the unit `d`-cube. -/
theorem stdSimplex_subset_unitCube (d : ℕ) : stdSimplex d ⊆ unitCube d :=
  convexHull_min ((Finset.coe_subset.mpr (stdSimplexVerts_subset_unitCubeVerts d)).trans
    fun _ hv i ↦ by rcases mem_unitCubeVerts_iff.mp hv i with h | h <;> simp [h])
    (convex_unitCube d)

/-- The standard `d`-simplex is full-dimensional in `EuclideanSpace ℝ (Fin d)`. -/
theorem isFullDimensional_stdSimplex (d : ℕ) : Convex.IsFullDimensional (stdSimplex d) := by
  rw [Convex.isFullDimensional_iff, eq_top_iff]; intro x _
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ affineSpan ℝ (stdSimplex d) :=
    subset_affineSpan ℝ _ (mem_stdSimplex_iff.mpr ⟨fun _ ↦ le_rfl, by simp⟩)
  have hvec : ∀ i : Fin d,
      toLp2 (Pi.single i (1 : ℝ)) ∈ (affineSpan ℝ (stdSimplex d)).direction := fun i ↦ by
    have h := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ (stdSimplex d)
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr (mem_stdSimplexVerts_iff.mpr (Or.inr ⟨i, rfl⟩)))))
      h0
    rwa [vsub_eq_sub, sub_zero] at h
  rw [show x = (∑ i : Fin d, x i • toLp2 (Pi.single i (1 : ℝ))) +ᵥ
      (0 : EuclideanSpace ℝ (Fin d)) from by ext j; simp [Pi.single_apply]]
  exact AffineSubspace.vadd_mem_of_mem_direction
    (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (x i) (hvec i)) h0

/-- A subset of `EuclideanSpace ℝ (Fin d)` is a **0/1-polytope** if it is the convex hull of a
nonempty subset of the vertices of the unit `d`-cube. -/
def IsZeroOnePolytope (d : ℕ) (P : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ V ⊆ unitCubeVerts d, V.Nonempty ∧ P = convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin d)))

theorem isZeroOnePolytope_def (d : ℕ) (P : Set (EuclideanSpace ℝ (Fin d))) :
    IsZeroOnePolytope d P = (∃ V ⊆ unitCubeVerts d, V.Nonempty ∧
      P = convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin d)))) := rfl
@[simp, grind =] theorem isZeroOnePolytope_iff {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))} :
    IsZeroOnePolytope d P ↔ ∃ V ⊆ unitCubeVerts d, V.Nonempty ∧
      P = convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin d))) := Iff.rfl

/-- Every 0/1-polytope is a convex polytope (`Convex.IsPolytope`). -/
theorem isPolytope_of_isZeroOnePolytope {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsZeroOnePolytope d P) : Convex.IsPolytope P := by
  obtain ⟨V, _, _, rfl⟩ := hP; exact ⟨V, rfl⟩

/-- Every 0/1-polytope is nonempty. -/
theorem IsZeroOnePolytope.nonempty {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsZeroOnePolytope d P) : P.Nonempty := by
  obtain ⟨V, _, hVne, rfl⟩ := hP; exact (Finset.coe_nonempty.mpr hVne).convexHull

private noncomputable def separatingCubeFunctional {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    StrongDual ℝ (EuclideanSpace ℝ (Fin d)) := ∑ i : Fin d, (2 * v i - 1) • EuclideanSpace.proj i

private lemma separatingCubeFunctional_le_and_eq {d : ℕ} {v y : EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ unitCubeVerts d) (hy : y ∈ unitCube d) :
    separatingCubeFunctional v y ≤ separatingCubeFunctional v v ∧
      (separatingCubeFunctional v y = separatingCubeFunctional v v → y = v) := by
  rw [mem_unitCubeVerts_iff] at hv; rw [mem_unitCube_iff] at hy
  have happ : ∀ x : EuclideanSpace ℝ (Fin d),
      separatingCubeFunctional v x = ∑ i : Fin d, (2 * v i - 1) * x i := fun x ↦ by
    simp [separatingCubeFunctional]
  have hterm : ∀ i : Fin d, (2 * v i - 1) * y i ≤ (2 * v i - 1) * v i := fun i ↦ by
    rcases hv i with h0 | h1 <;> rcases hy i with ⟨_, _⟩ <;>
      [simp only [h0]; simp only [h1]] <;> linarith
  refine ⟨by rw [happ, happ]; exact Finset.sum_le_sum fun i _ ↦ hterm i, fun heq ↦ ?_⟩
  rw [happ, happ] at heq; have hpt := (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ hterm i)).mp heq
  ext i; have hi := hpt i (Finset.mem_univ i)
  rcases hv i with h0 | h1 <;> [simp only [h0] at hi; simp only [h1] at hi] <;> linarith

/-- Every vertex `v ∈ V` of a `0/1`-vertex set `V ⊆ unitCubeVerts d` forms an exposed
singleton face of `convexHull ℝ V`. -/
theorem isFace_singleton_of_mem_unitCubeVerts {d : ℕ}
    {V : Finset (EuclideanSpace ℝ (Fin d))} (hV : V ⊆ unitCubeVerts d)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ V) :
    Convex.IsFace (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin d)))) {v} := by
  rw [Convex.isFace_iff]; intro _; refine ⟨separatingCubeFunctional v, ?_⟩
  have hsub : convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin d))) ⊆ unitCube d :=
    convexHull_min ((Finset.coe_subset.mpr hV).trans fun w hw i ↦ by
      rcases mem_unitCubeVerts_iff.mp hw i with h | h <;> simp [h]) (convex_unitCube d)
  ext y; simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
  refine ⟨by rintro rfl; exact ⟨subset_convexHull ℝ _ (Finset.mem_coe.mpr hv),
      fun z hz ↦ (separatingCubeFunctional_le_and_eq (hV hv) (hsub hz)).1⟩,
    fun ⟨hy, hmax⟩ ↦ (separatingCubeFunctional_le_and_eq (hV hv) (hsub hy)).2
      (le_antisymm (separatingCubeFunctional_le_and_eq (hV hv) (hsub hy)).1
        (hmax v (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv))))⟩

/-- For any `V ⊆ unitCubeVerts d`, `(convexHull ℝ (V : Set _)).extremePoints ℝ = V`. -/
theorem extremePoints_convexHull_of_subset_unitCubeVerts {d : ℕ}
    {V : Finset (EuclideanSpace ℝ (Fin d))} (hV : V ⊆ unitCubeVerts d) :
    (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin d)))).extremePoints ℝ =
      (V : Set (EuclideanSpace ℝ (Fin d))) :=
  Set.Subset.antisymm extremePoints_convexHull_subset fun _ hv ↦
    exposedPoints_subset_extremePoints (mem_exposedPoints_iff_exposed_singleton.mpr
      (Convex.isFace_iff.mp (isFace_singleton_of_mem_unitCubeVerts hV (Finset.mem_coe.mp hv))))

/-- Two subsets of `unitCubeVerts d` with the same convex hull are equal. -/
theorem eq_of_convexHull_eq_of_subset_unitCubeVerts {d : ℕ}
    {V₁ V₂ : Finset (EuclideanSpace ℝ (Fin d))}
    (hV₁ : V₁ ⊆ unitCubeVerts d) (hV₂ : V₂ ⊆ unitCubeVerts d)
    (heq : convexHull ℝ (V₁ : Set (EuclideanSpace ℝ (Fin d))) =
      convexHull ℝ (V₂ : Set (EuclideanSpace ℝ (Fin d)))) : V₁ = V₂ :=
  Finset.coe_injective (by
    rw [← extremePoints_convexHull_of_subset_unitCubeVerts hV₁,
      ← extremePoints_convexHull_of_subset_unitCubeVerts hV₂, heq])

/-- The prism over `P`, extruding `P` along `[0, 1]` in the last coordinate. -/
def polytopePrism {d : ℕ} (P : Set (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  {x | toLp2 (Fin.init x) ∈ P ∧ x (Fin.last d) ∈ Set.Icc (0 : ℝ) 1}

theorem polytopePrism_def {d : ℕ} (P : Set (EuclideanSpace ℝ (Fin d))) :
    polytopePrism P = {x : EuclideanSpace ℝ (Fin (d + 1)) |
      toLp2 (Fin.init x) ∈ P ∧ x (Fin.last d) ∈ Set.Icc (0 : ℝ) 1} := rfl
@[simp, grind =] theorem mem_polytopePrism_iff {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin (d + 1))} :
    x ∈ polytopePrism P ↔ toLp2 (Fin.init x) ∈ P ∧ x (Fin.last d) ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

private def snoc2Affine {d : ℕ} (c : ℝ) :
    EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) where
  toFun v := snoc2 v c
  linear :=
    { toFun := fun v ↦ snoc2 v 0
      map_add' := fun _ _ ↦ by ext i; refine Fin.lastCases (by simp) (fun _ ↦ by simp) i
      map_smul' := fun _ _ ↦ by ext i; refine Fin.lastCases (by simp) (fun _ ↦ by simp) i }
  map_vadd' _ _ := by ext i; refine Fin.lastCases (by simp) (fun _ ↦ by simp) i

/-- The prism over `convexHull ℝ V` is the convex hull of `V × {0} ∪ V × {1}`. -/
theorem polytopePrism_convexHull {d : ℕ} (V : Set (EuclideanSpace ℝ (Fin d))) :
    polytopePrism (convexHull ℝ V) =
      convexHull ℝ ((fun v ↦ snoc2 v 0) '' V ∪ (fun v ↦ snoc2 v 1) '' V) := by
  apply Set.Subset.antisymm
  · intro x hx; rw [mem_polytopePrism_iff] at hx
    let y : EuclideanSpace ℝ (Fin d) := toLp2 (Fin.init x); let t : ℝ := x (Fin.last d)
    have hy0 : snoc2 y 0 ∈ convexHull ℝ ((fun v ↦ snoc2 v 0) '' V ∪ (fun v ↦ snoc2 v 1) '' V) := by
      refine convexHull_mono Set.subset_union_left ?_
      change snoc2Affine 0 y ∈ convexHull ℝ (snoc2Affine 0 '' V)
      rw [← (snoc2Affine 0).image_convexHull]; exact Set.mem_image_of_mem _ hx.1
    have hy1 : snoc2 y 1 ∈ convexHull ℝ ((fun v ↦ snoc2 v 0) '' V ∪ (fun v ↦ snoc2 v 1) '' V) := by
      refine convexHull_mono Set.subset_union_right ?_
      change snoc2Affine 1 y ∈ convexHull ℝ (snoc2Affine 1 '' V)
      rw [← (snoc2Affine 1).image_convexHull]; exact Set.mem_image_of_mem _ hx.1
    have hx_combo : (1 - t) • snoc2 y 0 + t • snoc2 y 1 = x := by
      ext i; refine Fin.lastCases (by simp [t]) (fun j ↦ ?_) i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, snoc2_castSucc, y, toLp2_apply,
        Fin.init]; ring
    rw [← hx_combo]
    exact (convex_convexHull ℝ _) hy0 hy1 (sub_nonneg.mpr hx.2.2) hx.2.1 (sub_add_cancel 1 t)
  · refine convexHull_min ?_ fun x hx y hy a b ha hb hab ↦ ?_
    · rintro _ (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) <;>
        exact ⟨by simpa using subset_convexHull ℝ V hv, by norm_num⟩
    · rw [mem_polytopePrism_iff] at hx hy ⊢
      have hinit : toLp2 (Fin.init (a • x + b • y)) =
          a • toLp2 (Fin.init x) + b • toLp2 (Fin.init y) := by ext i; simp [Fin.init]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact ⟨hinit ▸ (convex_convexHull ℝ V) hx.1 hy.1 ha hb hab,
        ⟨by nlinarith [hx.2.1, hy.2.1], by nlinarith [hx.2.2, hy.2.2]⟩⟩

/-- The prism over the unit `d`-cube is the unit `(d + 1)`-cube. -/
theorem polytopePrism_unitCube (d : ℕ) : polytopePrism (unitCube d) = unitCube (d + 1) := by
  ext x; simp only [mem_polytopePrism_iff, mem_unitCube_iff, toLp2_apply, Fin.init]
  exact ⟨fun ⟨h1, h2⟩ i ↦ Fin.lastCases h2 h1 i, fun hx ↦ ⟨fun i ↦ hx i.castSucc, hx _⟩⟩

private lemma unitCubeVerts_succ (d : ℕ) :
    (unitCubeVerts (d + 1) : Set (EuclideanSpace ℝ (Fin (d + 1)))) =
      (fun v ↦ snoc2 v 0) '' (unitCubeVerts d : Set (EuclideanSpace ℝ (Fin d))) ∪
      (fun v ↦ snoc2 v 1) '' (unitCubeVerts d : Set (EuclideanSpace ℝ (Fin d))) := by
  ext w; simp only [Finset.mem_coe, mem_unitCubeVerts_iff, Set.mem_union, Set.mem_image]
  constructor
  · intro hw
    have hinit : ∀ i : Fin d, toLp2 (Fin.init w) i = 0 ∨ toLp2 (Fin.init w) i = 1 :=
      fun i ↦ hw i.castSucc
    rcases hw (Fin.last d) with h0 | h1
    · exact Or.inl ⟨toLp2 (Fin.init w), hinit, by rw [← h0, snoc2_init_last]⟩
    · exact Or.inr ⟨toLp2 (Fin.init w), hinit, by rw [← h1, snoc2_init_last]⟩
  · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) i
    · exact Fin.lastCases (Or.inl (snoc2_last v 0)) (fun j ↦ by simpa using hv j) i
    · exact Fin.lastCases (Or.inr (snoc2_last v 1)) (fun j ↦ by simpa using hv j) i

/-- The convex hull of the vertices of the unit `d`-cube is the unit `d`-cube. -/
theorem convexHull_unitCubeVerts (d : ℕ) :
    convexHull ℝ (unitCubeVerts d : Set (EuclideanSpace ℝ (Fin d))) = unitCube d := by
  induction d with
  | zero =>
    refine Set.Subset.antisymm (convexHull_min (fun _ _ i ↦ Fin.elim0 i) (convex_unitCube 0)) ?_
    intro x _; rw [show x = 0 from by ext i; exact Fin.elim0 i]
    exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (zero_mem_unitCubeVerts 0))
  | succ d ih => rw [unitCubeVerts_succ, ← polytopePrism_convexHull, ih, polytopePrism_unitCube]

/-- The unit `d`-cube is a `0/1`-polytope. -/
theorem isZeroOnePolytope_unitCube (d : ℕ) : IsZeroOnePolytope d (unitCube d) :=
  ⟨unitCubeVerts d, Finset.Subset.rfl, unitCubeVerts_nonempty d, (convexHull_unitCubeVerts d).symm⟩

/-- The standard `d`-simplex is a `0/1`-polytope. -/
theorem isZeroOnePolytope_stdSimplex (d : ℕ) : IsZeroOnePolytope d (stdSimplex d) :=
  ⟨stdSimplexVerts d, stdSimplexVerts_subset_unitCubeVerts d, stdSimplexVerts_nonempty d, rfl⟩

/-- Any set containing `stdSimplex d` is full-dimensional in `EuclideanSpace ℝ (Fin d)`. -/
theorem isFullDimensional_of_stdSimplex_subset {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : stdSimplex d ⊆ P) : Convex.IsFullDimensional P := by
  rw [Convex.isFullDimensional_iff, eq_top_iff]
  exact (Convex.isFullDimensional_iff.mp (isFullDimensional_stdSimplex d)).symm.le.trans
    (affineSpan_mono ℝ hP)

/-- The unit `d`-cube is full-dimensional. -/
theorem isFullDimensional_unitCube (d : ℕ) : Convex.IsFullDimensional (unitCube d) :=
  isFullDimensional_of_stdSimplex_subset (stdSimplex_subset_unitCube d)

/-- The prism over a `0/1`-polytope is a `0/1`-polytope. -/
theorem IsZeroOnePolytope.polytopePrism {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsZeroOnePolytope d P) : IsZeroOnePolytope (d + 1) (polytopePrism P) := by
  classical
  obtain ⟨V, hV, ⟨v₀, hv₀⟩, rfl⟩ := hP
  refine ⟨V.image (snoc2 · 0) ∪ V.image (snoc2 · 1), fun w hw ↦ ?_,
    ⟨snoc2 v₀ 0, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv₀)⟩,
    by rw [polytopePrism_convexHull]; simp only [Finset.coe_union, Finset.coe_image]⟩
  rcases Finset.mem_union.mp hw with h | h <;> rcases Finset.mem_image.mp h with ⟨v, hv, rfl⟩ <;>
    exact mem_unitCubeVerts_iff.mpr fun i ↦ Fin.lastCases (by simp)
      (fun j ↦ by simpa using mem_unitCubeVerts_iff.mp (hV hv) j) i

/-- The prism over a full-dimensional set is full-dimensional. -/
theorem isFullDimensional_polytopePrism {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : Convex.IsFullDimensional P) : Convex.IsFullDimensional (polytopePrism P) := by
  rw [Convex.isFullDimensional_iff] at hP ⊢
  have hPne : P.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hle : affineSpan ℝ P ≤ (⊥ : AffineSubspace ℝ _) :=
      affineSpan_le.mpr (by rw [hemp]; exact Set.empty_subset _)
    rw [hP] at hle
    exact False.elim (top_ne_bot (le_bot_iff.mp hle))
  obtain ⟨p, hp⟩ := hPne; rw [eq_top_iff]; intro z _
  have hdir : snoc2 (0 : EuclideanSpace ℝ (Fin d)) 1 ∈
      (affineSpan ℝ (polytopePrism P)).direction := by
    have hsub : snoc2 p 1 -ᵥ snoc2 p 0 = snoc2 (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      ext i; refine Fin.lastCases (by simp) (fun _ ↦ by simp) i
    rw [← hsub]; exact AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ _ ⟨by simpa using hp, by simp⟩)
      (subset_affineSpan ℝ _ ⟨by simpa using hp, by simp⟩)
  have hmap : AffineSubspace.map (snoc2Affine (d := d) 0) (affineSpan ℝ P) ≤
      affineSpan ℝ (polytopePrism P) := by
    rw [AffineSubspace.map_span]
    exact affineSpan_le.mpr fun _ ⟨q, hq, hqe⟩ ↦
      hqe ▸ subset_affineSpan ℝ _ ⟨by simpa [snoc2Affine] using hq, by simp [snoc2Affine]⟩
  have hq0 := hmap ⟨toLp2 (Fin.init z), by rw [hP]; exact AffineSubspace.mem_top ℝ _ _, rfl⟩
  rw [show z = z (Fin.last d) • snoc2 (0 : EuclideanSpace ℝ (Fin d)) 1 +ᵥ
      snoc2 (toLp2 (Fin.init z)) 0 from by
    ext i; refine Fin.lastCases (by simp) (fun j ↦ by simp [Fin.init]) i]
  exact AffineSubspace.vadd_mem_of_mem_direction
    (Submodule.smul_mem _ (z (Fin.last d)) hdir) hq0

end CubeAndSimplex

/-! ### 3. Generic 0/1-vertex sequence helpers and first degeneration sequence -/

section FirstSequence

/-- Removing any prefix of a non-simplex `0/1`-vertex list preserves all standard simplex
vertices. -/
theorem stdSimplexVerts_subset_sdiff_take {d : ℕ} (L : List (EuclideanSpace ℝ (Fin d)))
    (hL_fin : (by classical exact L.toFinset) = unitCubeVerts d \ stdSimplexVerts d)
    (i : ℕ) (V : Finset (EuclideanSpace ℝ (Fin d)))
    (hV : ∀ v, v ∈ V ↔ v ∈ unitCubeVerts d ∧ v ∉ L.take i) : stdSimplexVerts d ⊆ V := by
  classical
  intro v hv; refine (hV v).mpr ⟨stdSimplexVerts_subset_unitCubeVerts d hv, fun ht ↦ ?_⟩
  have hmem : v ∈ L.toFinset := List.mem_toFinset.mpr (List.mem_of_mem_take ht)
  rw [hL_fin] at hmem; exact (Finset.mem_sdiff.mp hmem).2 hv

/-- After removing all `2 ^ d - d - 1` non-simplex vertices, only `stdSimplexVerts d` remains. -/
theorem seqVerts_last {d : ℕ} (L : List (EuclideanSpace ℝ (Fin d)))
    (hL_len : L.length = 2 ^ d - d - 1)
    (hL_fin : (by classical exact L.toFinset) = unitCubeVerts d \ stdSimplexVerts d)
    (V : Finset (EuclideanSpace ℝ (Fin d)))
    (hV : ∀ v, v ∈ V ↔ v ∈ unitCubeVerts d ∧ v ∉ L.take (2 ^ d - d - 1)) :
    V = stdSimplexVerts d := by
  classical
  ext v; have htake : L.take (2 ^ d - d - 1) = L := by rw [← hL_len, List.take_length]
  rw [hV, htake, ← List.mem_toFinset, hL_fin, Finset.mem_sdiff]
  exact ⟨fun ⟨hvU, hnot⟩ ↦ by_contra fun hvS ↦ hnot ⟨hvU, hvS⟩,
    fun hvS ↦ ⟨stdSimplexVerts_subset_unitCubeVerts d hvS, fun h ↦ h.2 hvS⟩⟩

/-- At step `i < 2 ^ d - d - 1`, the next vertex `L[i]` is an extreme point of the current
polytope. -/
theorem seqVertex_mem_extremePoints {d i : ℕ} (L : List (EuclideanSpace ℝ (Fin d)))
    (hL_nd : L.Nodup) (hL_len : L.length = 2 ^ d - d - 1)
    (hL_fin : (by classical exact L.toFinset) = unitCubeVerts d \ stdSimplexVerts d)
    (V : Finset (EuclideanSpace ℝ (Fin d)))
    (hV : ∀ v, v ∈ V ↔ v ∈ unitCubeVerts d ∧ v ∉ L.take i) (hi : i < 2 ^ d - d - 1) :
    L[i]'(by rw [hL_len]; exact hi) ∈
      (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin d)))).extremePoints ℝ := by
  classical
  have hlen : i < L.length := by rw [hL_len]; exact hi
  rw [extremePoints_convexHull_of_subset_unitCubeVerts (fun _ hv ↦ (hV _).mp hv |>.1),
    Finset.mem_coe, hV]
  refine ⟨?_, fun htake ↦ ?_⟩
  · have hv : L[i]'hlen ∈ L.toFinset := List.mem_toFinset.mpr (List.getElem_mem hlen)
    rw [hL_fin] at hv; exact (Finset.mem_sdiff.mp hv).1
  · rw [List.mem_iff_getElem] at htake; obtain ⟨j, hj, hjeq⟩ := htake
    have hj_len : j < i := lt_of_lt_of_le (by rwa [← List.length_take]) (Nat.min_le_left _ _)
    rw [List.getElem_take] at hjeq
    have hidx : j = i := (hL_nd.getElem_inj_iff).mp hjeq; omega

/-- Removing `L[i]` from the extreme points of step `i` produces the convex hull at step
`i + 1`. -/
theorem seqPoly_succ {d i : ℕ} (L : List (EuclideanSpace ℝ (Fin d)))
    (hL_len : L.length = 2 ^ d - d - 1) (V₁ V₀ : Finset (EuclideanSpace ℝ (Fin d)))
    (hV₁ : ∀ v, v ∈ V₁ ↔ v ∈ unitCubeVerts d ∧ v ∉ L.take (i + 1))
    (hV₀ : ∀ v, v ∈ V₀ ↔ v ∈ unitCubeVerts d ∧ v ∉ L.take i) (hi : i < 2 ^ d - d - 1) :
    convexHull ℝ (V₁ : Set (EuclideanSpace ℝ (Fin d))) =
      convexHull ℝ ((convexHull ℝ (V₀ : Set _)).extremePoints ℝ \
        {L[i]'(by rw [hL_len]; exact hi)}) := by
  have hlen : i < L.length := by rw [hL_len]; exact hi
  rw [extremePoints_convexHull_of_subset_unitCubeVerts (fun _ hv ↦ (hV₀ _).mp hv |>.1)]
  congr 1; ext x; simp only [Finset.mem_coe, hV₁, hV₀, Set.mem_sdiff, Set.mem_singleton_iff]
  rw [List.take_add_one, List.getElem?_eq_getElem hlen, Option.toList_some, List.mem_append,
    List.mem_cons, List.mem_nil_iff, or_false]; tauto

/-- Recursive list of `2 ^ d - d - 1` vertices removed in the first degeneration sequence from
the unit `d`-cube to the standard `d`-simplex. -/
noncomputable def degenVertexList : (d : ℕ) → List (EuclideanSpace ℝ (Fin d))
  | 0 => []
  | 1 => []
  | 2 => [toLp2 ![1, 1]]
  | d + 3 =>
    (degenVertexList (d + 2)).flatMap (fun v ↦ [snoc2 v 1, snoc2 v 0]) ++
      (List.finRange (d + 2)).map fun j ↦
        toLp2 (Pi.single j.castSucc (1 : ℝ) + Pi.single (Fin.last (d + 2)) (1 : ℝ))

@[simp] theorem degenVertexList_zero : degenVertexList 0 = [] := rfl
@[simp] theorem degenVertexList_one : degenVertexList 1 = [] := rfl
/-- Explicit vertex list in dimension `2` matching Table 1 (`![1, 1]`). -/
theorem degenVertexList_two : degenVertexList 2 = [toLp2 ![1, 1]] := rfl

/-- Unified successor recurrence for `degenVertexList (d + 1)` valid for all `d : ℕ`. -/
theorem degenVertexList_succ (d : ℕ) :
    degenVertexList (d + 1) =
      (degenVertexList d).flatMap (fun v ↦ [snoc2 v 1, snoc2 v 0]) ++
        (List.finRange d).map fun j ↦
          toLp2 (Pi.single j.castSucc (1 : ℝ) + Pi.single (Fin.last d) (1 : ℝ)) := by
  cases d with
  | zero => simp [degenVertexList]
  | succ d =>
    cases d with
    | zero =>
      simp only [degenVertexList, List.flatMap_nil, List.nil_append, List.finRange_succ,
        List.finRange_zero, List.map_cons, List.map_nil, List.cons.injEq, and_true]
      ext i; fin_cases i <;> simp
    | succ d => rfl

private lemma succ_le_two_pow (d : ℕ) : d + 1 ≤ 2 ^ d := by
  induction d with | zero => simp | succ d ih => rw [pow_succ']; omega

/-- Length of `degenVertexList d`: `2 ^ d - d - 1` for all `d`. -/
theorem degenVertexList_length (d : ℕ) : (degenVertexList d).length = 2 ^ d - d - 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [degenVertexList_succ, List.length_append, List.length_flatMap, List.length_map,
      List.length_finRange]
    have hflat : (List.map (fun v ↦ [snoc2 v 1, snoc2 v 0].length) (degenVertexList d)).sum =
        2 * (degenVertexList d).length := by simp [List.map_const', mul_comm]
    rw [hflat, ih, pow_succ']; have hpow := succ_le_two_pow d; omega

/-- Appending `0` or `1` to a vertex of `unitCubeVerts d` yields a vertex of
`unitCubeVerts (d + 1)`. -/
theorem snoc2_mem_unitCubeVerts {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (hv : v ∈ unitCubeVerts d) (hc : c = 0 ∨ c = 1) : snoc2 v c ∈ unitCubeVerts (d + 1) :=
  mem_unitCubeVerts_iff.mpr fun i ↦
    Fin.lastCases (hc.imp (by simp) (by simp))
      (fun j ↦ by simpa using mem_unitCubeVerts_iff.mp hv j) i

/-- The elements of `degenVertexList d` form precisely `unitCubeVerts d \ stdSimplexVerts d`. -/
theorem degenVertexList_toFinset (d : ℕ) :
    (by classical exact (degenVertexList d).toFinset) = unitCubeVerts d \ stdSimplexVerts d := by
  classical
  induction d with
  | zero =>
    ext x; simp only [degenVertexList_zero, List.toFinset_nil, Finset.notMem_empty,
      Finset.mem_sdiff, mem_unitCubeVerts_iff, mem_stdSimplexVerts_iff, false_iff, not_and,
      not_not]; intro _; left; ext i; exact Fin.elim0 i
  | succ d ih =>
    have hflat : (degenVertexList (d + 1)).toFinset =
        (degenVertexList d).toFinset.image (snoc2 · 1) ∪
          (degenVertexList d).toFinset.image (snoc2 · 0) ∪
          ((List.finRange d).map fun j ↦
            toLp2 (Pi.single j.castSucc (1 : ℝ) + Pi.single (Fin.last d) (1 : ℝ))).toFinset := by
      rw [degenVertexList_succ, List.toFinset_append]; congr 1; ext x
      simp only [List.mem_toFinset, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
        Finset.mem_union, Finset.mem_image]
      exact ⟨by rintro ⟨a, ha, rfl | rfl⟩; exacts [Or.inl ⟨a, ha, rfl⟩, Or.inr ⟨a, ha, rfl⟩],
        by rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩); exacts [⟨a, ha, Or.inl rfl⟩, ⟨a, ha, Or.inr rfl⟩]⟩
    rw [hflat, ih]; ext w
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_sdiff, List.mem_toFinset,
      List.mem_map, List.mem_finRange, true_and]
    let u := toLp2 (Fin.init w); let c := w (Fin.last d)
    have hw_eq : snoc2 u c = w := snoc2_init_last w
    have hsnoc_single (j : Fin d) : snoc2 (toLp2 (Pi.single j (1 : ℝ))) 1 =
        toLp2 (Pi.single j.castSucc (1 : ℝ) + Pi.single (Fin.last d) (1 : ℝ)) := by
      ext i; refine Fin.lastCases (by simp [Ne.symm (Fin.castSucc_lt_last j).ne])
        (fun k ↦ by simp [Pi.single_apply, (Fin.castSucc_lt_last k).ne]) i
    have hsnoc_notS (v : EuclideanSpace ℝ (Fin d)) (hvU : v ∈ unitCubeVerts d)
        (hvS : v ∉ stdSimplexVerts d) (b : ℝ) (hb : b = 0 ∨ b = 1) :
        snoc2 v b ∈ unitCubeVerts (d + 1) ∧ snoc2 v b ∉ stdSimplexVerts (d + 1) := by
      have h1 := snoc2_mem_unitCubeVerts hvU hb
      refine ⟨h1, fun hS ↦ hvS ((mem_stdSimplexVerts_iff_sum_le_one hvU).mpr ?_)⟩
      rw [mem_stdSimplexVerts_iff_sum_le_one h1, Fin.sum_univ_castSucc] at hS
      simp only [snoc2_castSucc, snoc2_last] at hS; rcases hb with rfl | rfl <;> linarith
    constructor
    · rintro ((⟨v, ⟨hvU, hvS⟩, rfl⟩ | ⟨v, ⟨hvU, hvS⟩, rfl⟩) | ⟨j, rfl⟩)
      · exact hsnoc_notS v hvU hvS 1 (Or.inr rfl)
      · exact hsnoc_notS v hvU hvS 0 (Or.inl rfl)
      · rw [← hsnoc_single j]
        have hvU := snoc2_mem_unitCubeVerts
          (stdSimplexVerts_subset_unitCubeVerts d (mem_stdSimplexVerts_iff.mpr (Or.inr ⟨j, rfl⟩)))
          (Or.inr rfl)
        refine ⟨hvU, fun hS ↦ ?_⟩
        rw [mem_stdSimplexVerts_iff_sum_le_one hvU, Fin.sum_univ_castSucc] at hS
        simp only [snoc2_castSucc, snoc2_last, toLp2_apply, Finset.sum_pi_single',
          Finset.mem_univ, ↓reduceIte] at hS; linarith
    · rintro ⟨hwU, hwS⟩
      have huU : u ∈ unitCubeVerts d := mem_unitCubeVerts_iff.mpr fun i ↦ by
        simpa [u, Fin.init] using mem_unitCubeVerts_iff.mp hwU i.castSucc
      have hc01 : c = 0 ∨ c = 1 := mem_unitCubeVerts_iff.mp hwU (Fin.last d)
      by_cases huS : u ∈ stdSimplexVerts d
      · right; rcases mem_stdSimplexVerts_iff.mp huS with hu0 | ⟨j, huj⟩
        · exfalso; apply hwS; rcases hc01 with hc0 | hc1
          · rw [← hw_eq, hu0, hc0]; exact mem_stdSimplexVerts_iff.mpr
              (Or.inl (by ext i; refine Fin.lastCases (by simp) (by simp) i))
          · rw [← hw_eq, hu0, hc1]; exact mem_stdSimplexVerts_iff.mpr (Or.inr ⟨Fin.last d, by
              ext i; refine Fin.lastCases (by simp)
                (fun k ↦ by simp [(Fin.castSucc_lt_last k).ne]) i⟩)
        · rcases hc01 with hc0 | hc1
          · exfalso; apply hwS; rw [← hw_eq, huj, hc0]
            exact mem_stdSimplexVerts_iff.mpr (Or.inr ⟨j.castSucc, by
              ext i; refine Fin.lastCases (by simp [(Fin.castSucc_lt_last j).ne'])
                (fun k ↦ by simp [Pi.single_apply]) i⟩)
          · exact ⟨j, by rw [← hsnoc_single j, ← huj, ← hc1, hw_eq]⟩
      · left; rcases hc01 with hc0 | hc1
        · exact Or.inr ⟨u, ⟨huU, huS⟩, by rw [← hc0, hw_eq]⟩
        · exact Or.inl ⟨u, ⟨huU, huS⟩, by rw [← hc1, hw_eq]⟩

/-- The vertex list `degenVertexList d` has no duplicate entries. -/
theorem degenVertexList_nodup (d : ℕ) : (degenVertexList d).Nodup := by
  classical
  induction d with
  | zero => simp
  | succ d ih =>
    rw [degenVertexList_succ, List.nodup_append]; refine ⟨?_, ?_, ?_⟩
    · rw [List.nodup_flatMap]; refine ⟨fun v _ ↦ by simp [snoc2_inj], ?_⟩
      refine (List.nodup_iff_pairwise_ne.mp ih).imp fun {v₁ v₂} hne x hx₁ hx₂ ↦ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
      rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;> exact hne (snoc2_inj.mp h).1
    · refine List.Nodup.map (fun j₁ j₂ h ↦ ?_) (List.nodup_finRange d)
      have hj := congrArg (fun z : EuclideanSpace ℝ (Fin (d + 1)) ↦ z j₁.castSucc) h
      simp only [toLp2_apply, Pi.add_apply, Pi.single_apply, Fin.castSucc_inj,
        (Fin.castSucc_lt_last j₁).ne, ↓reduceIte, add_zero] at hj
      by_contra hne; exact (one_ne_zero (α := ℝ)) (by simpa [hne] using hj.symm)
    · intro x hx1 y hy hEq; subst hEq
      obtain ⟨v, hv, hxv⟩ := List.mem_flatMap.mp hx1
      obtain ⟨j, _, hjeq⟩ := List.mem_map.mp hy
      have hv_not : v ∉ stdSimplexVerts d := by
        have hv' : v ∈ (degenVertexList d).toFinset := List.mem_toFinset.mpr hv
        rw [degenVertexList_toFinset] at hv'; exact (Finset.mem_sdiff.mp hv').2
      have hv_eq : v = toLp2 (Pi.single j (1 : ℝ)) := by
        have hinit : toLp2 (Fin.init (toLp2 (Pi.single j.castSucc (1 : ℝ) +
            Pi.single (Fin.last d) (1 : ℝ)))) = v := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hxv
          rcases hxv with h | h <;> rw [hjeq, h, toLp2_init_snoc2]
        rw [← hinit]; ext k; simp [Fin.init, Pi.single_apply, (Fin.castSucc_lt_last k).ne]
      exact hv_not (hv_eq ▸ mem_stdSimplexVerts_iff.mpr (Or.inr ⟨j, rfl⟩))
/-- Remaining `0/1`-vertices at step `i` of the first degeneration sequence. -/
noncomputable def degenPolyVerts (d i : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) := by
  classical exact unitCubeVerts d \ ((degenVertexList d).take i).toFinset

@[simp, grind =] theorem mem_degenPolyVerts_iff {d i : ℕ} {v : EuclideanSpace ℝ (Fin d)} :
    v ∈ degenPolyVerts d i ↔ v ∈ unitCubeVerts d ∧ v ∉ (degenVertexList d).take i := by
  classical simp [degenPolyVerts]

/-- Set-level definitional unfolding of `Papers.«arxiv-2012.08701».degenPolyVerts`. -/
theorem degenPolyVerts_def (d i : ℕ) :
    (degenPolyVerts d i : Set (EuclideanSpace ℝ (Fin d))) =
      {v ∈ (unitCubeVerts d : Set (EuclideanSpace ℝ (Fin d))) |
        v ∉ (degenVertexList d).take i} := by ext v; simp

/-- The `i`-th polytope `P_i` in the first degeneration sequence in dimension `d`. -/
noncomputable def degenPoly (d i : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  convexHull ℝ (degenPolyVerts d i : Set (EuclideanSpace ℝ (Fin d)))
theorem degenPoly_def (d i : ℕ) :
    degenPoly d i = convexHull ℝ (degenPolyVerts d i : Set (EuclideanSpace ℝ (Fin d))) := rfl

private lemma degenPolyVerts_subset (d i : ℕ) : degenPolyVerts d i ⊆ unitCubeVerts d :=
  fun _ hv ↦ (mem_degenPolyVerts_iff.mp hv).1

@[simp] theorem degenPoly_zero (d : ℕ) : degenPoly d 0 = unitCube d := by
  rw [degenPoly, show degenPolyVerts d 0 = unitCubeVerts d from by ext v; simp,
    convexHull_unitCubeVerts]

/-- Every polytope in the first degeneration sequence is a `0/1`-polytope. -/
theorem degenPoly_isZeroOnePolytope (d i : ℕ) : IsZeroOnePolytope d (degenPoly d i) :=
  ⟨degenPolyVerts d i, degenPolyVerts_subset d i, (stdSimplexVerts_nonempty d).mono
    (stdSimplexVerts_subset_sdiff_take _ (degenVertexList_toFinset d) i _ fun _ ↦
      mem_degenPolyVerts_iff), rfl⟩

/-- Every polytope in the first degeneration sequence is full-dimensional. -/
theorem degenPoly_isFullDimensional (d i : ℕ) : Convex.IsFullDimensional (degenPoly d i) :=
  isFullDimensional_of_stdSimplex_subset (convexHull_mono (Finset.coe_subset.mpr
    (stdSimplexVerts_subset_sdiff_take _ (degenVertexList_toFinset d) i _ fun _ ↦
      mem_degenPolyVerts_iff)))

/-- At step `i < 2 ^ d - d - 1`, `v_i` is an extreme point of `degenPoly d i`. -/
theorem degenVertex_mem_extremePoints {d i : ℕ} (hi : i < 2 ^ d - d - 1) :
    (degenVertexList d)[i]'(by rw [degenVertexList_length]; exact hi) ∈
      (degenPoly d i).extremePoints ℝ :=
  seqVertex_mem_extremePoints (degenVertexList d) (degenVertexList_nodup d)
    (degenVertexList_length d) (degenVertexList_toFinset d) (degenPolyVerts d i)
    (fun _ ↦ mem_degenPolyVerts_iff) hi

/-- Degeneration step: `degenPoly d (i + 1)` removes `v_i` from the extreme points. -/
theorem degenPoly_succ {d i : ℕ} (hi : i < 2 ^ d - d - 1) :
    degenPoly d (i + 1) = convexHull ℝ ((degenPoly d i).extremePoints ℝ \
      {(degenVertexList d)[i]'(by rw [degenVertexList_length]; exact hi)}) :=
  seqPoly_succ (degenVertexList d) (degenVertexList_length d) (degenPolyVerts d (i + 1))
    (degenPolyVerts d i) (fun _ ↦ mem_degenPolyVerts_iff) (fun _ ↦ mem_degenPolyVerts_iff) hi

private lemma flatMap_pair_take_two_mul {α β : Type*} (f g : α → β) :
    ∀ (i : ℕ) (L : List α),
      (L.flatMap (fun a ↦ [f a, g a])).take (2 * i) = (L.take i).flatMap (fun a ↦ [f a, g a])
  | 0, _ => by simp
  | _ + 1, [] => by simp
  | i + 1, a :: L => by
    have h2 : 2 * (i + 1) = (2 * i + 1) + 1 := by omega
    rw [h2, List.flatMap_cons, List.cons_append, List.cons_append, List.nil_append,
      List.take_succ_cons, List.take_succ_cons, List.take_succ_cons, List.flatMap_cons,
      List.cons_append, List.cons_append, List.nil_append, flatMap_pair_take_two_mul f g i L]

/-- **Prism recursion**: `degenPoly (d + 1) (2 * i) = polytopePrism (degenPoly d i)`. -/
theorem degenPoly_two_mul {d i : ℕ} (hi : i ≤ 2 ^ d - d - 1) :
    degenPoly (d + 1) (2 * i) = polytopePrism (degenPoly d i) := by
  rw [degenPoly, degenPoly, polytopePrism_convexHull]
  have hphase1_len : 2 * i ≤
      ((degenVertexList d).flatMap (fun v ↦ [snoc2 v 1, snoc2 v 0])).length := by
    rw [List.length_flatMap]
    have hflat : (List.map (fun v ↦ [snoc2 v 1, snoc2 v 0].length) (degenVertexList d)).sum =
        2 * (degenVertexList d).length := by simp [List.map_const', mul_comm]
    rw [hflat, degenVertexList_length]; omega
  have htake : (degenVertexList (d + 1)).take (2 * i) =
      ((degenVertexList d).take i).flatMap (fun v ↦ [snoc2 v 1, snoc2 v 0]) := by
    rw [degenVertexList_succ, List.take_append_of_le_length hphase1_len,
      flatMap_pair_take_two_mul]
  congr 1; ext w
  simp only [Finset.mem_coe, mem_degenPolyVerts_iff, htake, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false, Set.mem_union, Set.mem_image]
  let u := toLp2 (Fin.init w); let c := w (Fin.last d)
  have hw_eq : snoc2 u c = w := snoc2_init_last w
  constructor
  · rintro ⟨hwU, hnot⟩
    have huU : u ∈ unitCubeVerts d := mem_unitCubeVerts_iff.mpr fun j ↦ by
      simpa [u, Fin.init] using mem_unitCubeVerts_iff.mp hwU j.castSucc
    rcases mem_unitCubeVerts_iff.mp hwU (Fin.last d) with hc0 | hc1
    · exact Or.inl ⟨u, ⟨huU, fun hut ↦ hnot ⟨u, hut, Or.inr (by rw [← hc0, hw_eq])⟩⟩,
        by rw [← hc0, hw_eq]⟩
    · exact Or.inr ⟨u, ⟨huU, fun hut ↦ hnot ⟨u, hut, Or.inl (by rw [← hc1, hw_eq])⟩⟩,
        by rw [← hc1, hw_eq]⟩
  · rintro (⟨v, ⟨hvU, hvnot⟩, rfl⟩ | ⟨v, ⟨hvU, hvnot⟩, rfl⟩)
    · refine ⟨snoc2_mem_unitCubeVerts hvU (Or.inl rfl), ?_⟩
      rintro ⟨v', hv', hEq | hEq⟩
      · exact absurd (snoc2_inj.mp hEq).2 zero_ne_one
      · exact hvnot ((snoc2_inj.mp hEq).1 ▸ hv')
    · refine ⟨snoc2_mem_unitCubeVerts hvU (Or.inr rfl), ?_⟩
      rintro ⟨v', hv', hEq | hEq⟩
      · exact hvnot ((snoc2_inj.mp hEq).1 ▸ hv')
      · exact absurd (snoc2_inj.mp hEq).2 one_ne_zero

/-- The last polytope in the first degeneration sequence (`i = 2 ^ d - d - 1`) is `stdSimplex d`. -/
theorem degenPoly_last (d : ℕ) : degenPoly d (2 ^ d - d - 1) = stdSimplex d := by
  rw [degenPoly, seqVerts_last _ (degenVertexList_length d) (degenVertexList_toFinset d)
    (degenPolyVerts d (2 ^ d - d - 1)) (fun _ ↦ mem_degenPolyVerts_iff), stdSimplex]

/-- **Intermediate simplex prism**: `degenPoly (d + 1) (2 ^ (d + 1) - 2 * (d + 1))` is the prism
over `stdSimplex d`. -/
theorem degenPoly_prism_step (d : ℕ) :
    degenPoly (d + 1) (2 ^ (d + 1) - 2 * (d + 1)) = polytopePrism (stdSimplex d) := by
  have hpow := succ_le_two_pow d
  have hid : 2 ^ (d + 1) - 2 * (d + 1) = 2 * (2 ^ d - d - 1) := by rw [pow_succ']; omega
  rw [hid, degenPoly_two_mul le_rfl, degenPoly_last]

/-- Explicit vertex list in dimension `3` matching Table 1 (`vertexsequences`). -/
theorem degenVertexList_three :
    degenVertexList 3 =
      [toLp2 ![1, 1, 1], toLp2 ![1, 1, 0], toLp2 ![1, 0, 1], toLp2 ![0, 1, 1]] := by
  simp only [degenVertexList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.cons_append, List.nil_append, List.finRange_succ, List.finRange_zero, List.map_cons,
    List.map_nil, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext i; fin_cases i <;> first | rfl | simp)

/-- Explicit vertex list in dimension `4` matching Table 1 (`vertexsequences`). -/
theorem degenVertexList_four :
    degenVertexList 4 =
      [toLp2 ![1, 1, 1, 1], toLp2 ![1, 1, 1, 0], toLp2 ![1, 1, 0, 1], toLp2 ![1, 1, 0, 0],
       toLp2 ![1, 0, 1, 1], toLp2 ![1, 0, 1, 0], toLp2 ![0, 1, 1, 1], toLp2 ![0, 1, 1, 0],
       toLp2 ![1, 0, 0, 1], toLp2 ![0, 1, 0, 1], toLp2 ![0, 0, 1, 1]] := by
  rw [degenVertexList_succ, degenVertexList_three]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
    List.nil_append, List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
    List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext i; fin_cases i <;> first | rfl | simp)

/-- `degenPoly 4 0` is a prism over `degenPoly 3 0`. -/
theorem degenPoly_four_zero : degenPoly 4 0 = polytopePrism (degenPoly 3 0) :=
  degenPoly_two_mul (d := 3) (i := 0) (by norm_num)
/-- `degenPoly 4 2` is a prism over `degenPoly 3 1`. -/
theorem degenPoly_four_two : degenPoly 4 2 = polytopePrism (degenPoly 3 1) :=
  degenPoly_two_mul (d := 3) (i := 1) (by norm_num)
/-- `degenPoly 4 4` is a prism over `degenPoly 3 2`. -/
theorem degenPoly_four_four : degenPoly 4 4 = polytopePrism (degenPoly 3 2) :=
  degenPoly_two_mul (d := 3) (i := 2) (by norm_num)
/-- `degenPoly 4 6` is a prism over `degenPoly 3 3`. -/
theorem degenPoly_four_six : degenPoly 4 6 = polytopePrism (degenPoly 3 3) :=
  degenPoly_two_mul (d := 3) (i := 3) (by norm_num)
/-- In dimension `4`, `degenPoly 4 8` is the tetrahedral prism (`polytopePrism (stdSimplex 3)`). -/
theorem degenPoly_four_eight : degenPoly 4 8 = polytopePrism (stdSimplex 3) :=
  degenPoly_prism_step 3
/-- In dimension `4`, `degenPoly 4 11` is the pentatope (`stdSimplex 4`). -/
theorem degenPoly_four_eleven : degenPoly 4 11 = stdSimplex 4 := degenPoly_last 4

end FirstSequence


end Papers.arxiv_2012_08701
