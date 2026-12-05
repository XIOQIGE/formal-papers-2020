module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex H. Barnett, "Efficient high-order
   accurate Fresnel diffraction via areal quadrature and the nonuniform FFT", arXiv:2010.05978
   (v2), https://arxiv.org/abs/2010.05978. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2010_05978.TriangleQuadrature

import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Fractal Koch Snowflake Aperture: Area Scaling and Richardson Extrapolation

This module formalizes the Koch snowflake domain hierarchy $\Omega_L$, limit domain
$\Omega_\infty$, exact area scaling, Fresnel diffraction convergence rate, and Richardson
extrapolation factor from Section 3.3 of `arXiv:2010.05978v2`:

1. **Koch snowflake construction $\Omega_L$ and limit domain $\Omega_\infty$**: base equilateral
   triangle $\Omega_0$ of side length $\sqrt{3}$ inscribed in the unit circle ($R = 1$), inductive
   edge and triangle subdivision `kochEdges`, `kochStageTriangles`, `kochDomain L`, and
   `kochLimit`, exact triangle count $1 + 3 \sum_{k=0}^{L-1} 4^k = 4^L$ ($4^{13} = 67108864$) and
   edge count $3 \cdot 4^L$, pairwise disjointness of added triangles, nestedness
   $\Omega_L \subseteq \Omega_{L+1}$, enclosure $\Omega_L \subseteq B_1(0)$, and exact area
   formulas
   $$\mathrm{Area}(\Omega_L) = \frac{6\sqrt{3}}{5} - \frac{9\sqrt{3}}{20}\left(\frac{4}{9}\right)^L,
   \qquad \mathrm{Area}(\Omega_\infty) = \frac{6\sqrt{3}}{5}.$$
2. **Fresnel diffraction $(4/9)^L$ convergence bound and $4/5$ Richardson extrapolation factor**:
   uniform bound $|\uap_{\Omega_\infty}(w) - \uap_{\Omega_L}(w)| \le
   \frac{9\sqrt{3}}{20|\lambda z|}(4/9)^L$ and exact geometric Richardson extrapolation factor
   $(u_\infty - u_{L+1}) = \frac{4}{5}(u_{L+1} - u_L)$ for $(4/9)^L$ error scaling.

## Main declarations

- `Papers.arxiv_2010_05978.kochBaseV0`, `Papers.arxiv_2010_05978.kochBaseV1`,
  `Papers.arxiv_2010_05978.kochBaseV2`, `Papers.arxiv_2010_05978.kochSubdivideEdge`,
  `Papers.arxiv_2010_05978.kochSpawnTriangle`, `Papers.arxiv_2010_05978.kochEdges`,
  `Papers.arxiv_2010_05978.kochStageTriangles`, `Papers.arxiv_2010_05978.kochDomain`,
  `Papers.arxiv_2010_05978.kochLimit`, `Papers.arxiv_2010_05978.kochEdgeCount`,
  `Papers.arxiv_2010_05978.kochTriangleCount`,
  `Papers.arxiv_2010_05978.kochTriangleCount_eq_sum`,
  `Papers.arxiv_2010_05978.kochTriangleCount_eq_pow`,
  `Papers.arxiv_2010_05978.kochTriangleCount_thirteen`,
  `Papers.arxiv_2010_05978.kochEdgeCount_eq`, `Papers.arxiv_2010_05978.kochDomain_mono`,
  `Papers.arxiv_2010_05978.kochDomain_sub_ball`,
  `Papers.arxiv_2010_05978.volume_real_kochDomain`,
  `Papers.arxiv_2010_05978.volume_real_kochLimit`,
  `Papers.arxiv_2010_05978.volume_real_kochLimit_sdiff`
- `Papers.arxiv_2010_05978.norm_fresnelPotential_kochLimit_sub_le`,
  `Papers.arxiv_2010_05978.richardson_koch_ratio`,
  `Papers.arxiv_2010_05978.richardson_koch_ratio_complex`

## Source correspondence

In `paper_resub.tex` (`arXiv:2010.05978v2`, Section 3.3):
- Base equilateral triangle $\Omega_0$ of side $\sqrt{3}$ and radius $R = 1$: `kochBaseV0`,
  `kochBaseV1`, `kochBaseV2`, `dist_kochBaseV0_kochBaseV1`, `dist_kochBaseV1_kochBaseV2`,
  `dist_kochBaseV2_kochBaseV0`, `volume_real_kochDomain_zero`.
- Level-$L$ Koch snowflake $\Omega_L$, triangle count $n_{\mathrm{tri}} = 1 + 3\sum_{k=0}^{L-1} 4^k
  = 4^L$ ($4^{13} = 67108864$), and edge count $3 \cdot 4^L$: `kochEdges`,
  `kochStageTriangles`, `kochDomain`, `kochTriangleCount_eq_sum`, `kochTriangleCount_eq_pow`,
  `kochTriangleCount_thirteen`, `kochEdgeCount_eq`.
- Limit fractal domain $\Omega_\infty = \bigcup_{L \ge 0} \Omega_L$, $(4/9)^L$ remainder area and
  diffraction error bound, and $4/5$ Richardson extrapolation factor: `kochLimit`,
  `volume_real_kochDomain`, `volume_real_kochLimit`, `volume_real_kochLimit_sdiff`,
  `norm_fresnelPotential_kochLimit_sub_le`, `richardson_koch_ratio`.
-/

public section

noncomputable section

open Complex MeasureTheory Set Filter Metric
open scoped Topology Real

namespace Papers.arxiv_2010_05978

/-- First base vertex `1` of the inscribed equilateral triangle $\Omega_0$ ($R = 1$). -/
def kochBaseV0 : ℂ := 1

/-- Second base vertex `(-1/2, √3/2)` of $\Omega_0$. -/
def kochBaseV1 : ℂ := ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩

/-- Third base vertex `(-1/2, -√3/2)` of $\Omega_0$. -/
def kochBaseV2 : ℂ := ⟨-(1 / 2 : ℝ), -(Real.sqrt 3 / 2)⟩

private lemma normSq_kochBaseV0 : Complex.normSq kochBaseV0 = 1 := by
  simp [kochBaseV0]

private lemma normSq_kochBaseV1 : Complex.normSq kochBaseV1 = 1 := by
  simp only [kochBaseV1, Complex.normSq_apply]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

private lemma normSq_kochBaseV2 : Complex.normSq kochBaseV2 = 1 := by
  simp only [kochBaseV2, Complex.normSq_apply]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

/-- First base vertex lies on the unit circle (`‖kochBaseV0‖ = 1`). -/
theorem norm_kochBaseV0 : ‖kochBaseV0‖ = 1 := by simp [kochBaseV0]

/-- Second base vertex lies on the unit circle (`‖kochBaseV1‖ = 1`). -/
theorem norm_kochBaseV1 : ‖kochBaseV1‖ = 1 := by
  have h : ‖kochBaseV1‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, normSq_kochBaseV1]
  nlinarith [norm_nonneg kochBaseV1]

/-- Third base vertex lies on the unit circle (`‖kochBaseV2‖ = 1`). -/
theorem norm_kochBaseV2 : ‖kochBaseV2‖ = 1 := by
  have h : ‖kochBaseV2‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, normSq_kochBaseV2]
  nlinarith [norm_nonneg kochBaseV2]

/-- Side length `dist kochBaseV0 kochBaseV1 = √3`. -/
theorem dist_kochBaseV0_kochBaseV1 : dist kochBaseV0 kochBaseV1 = Real.sqrt 3 := by
  rw [dist_eq_norm]
  have hsq : ‖kochBaseV0 - kochBaseV1‖ ^ 2 = Real.sqrt 3 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    simp only [kochBaseV0, kochBaseV1, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  nlinarith [norm_nonneg (kochBaseV0 - kochBaseV1), Real.sqrt_nonneg 3]

/-- Side length `dist kochBaseV1 kochBaseV2 = √3`. -/
theorem dist_kochBaseV1_kochBaseV2 : dist kochBaseV1 kochBaseV2 = Real.sqrt 3 := by
  rw [dist_eq_norm]
  have hsq : ‖kochBaseV1 - kochBaseV2‖ ^ 2 = Real.sqrt 3 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    simp only [kochBaseV1, kochBaseV2, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  nlinarith [norm_nonneg (kochBaseV1 - kochBaseV2), Real.sqrt_nonneg 3]

/-- Side length `dist kochBaseV2 kochBaseV0 = √3`. -/
theorem dist_kochBaseV2_kochBaseV0 : dist kochBaseV2 kochBaseV0 = Real.sqrt 3 := by
  rw [dist_eq_norm]
  have hsq : ‖kochBaseV2 - kochBaseV0‖ ^ 2 = Real.sqrt 3 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    simp only [kochBaseV2, kochBaseV0, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  nlinarith [norm_nonneg (kochBaseV2 - kochBaseV0), Real.sqrt_nonneg 3]

/-- Positive orientation and cross product `3√3 / 2` of the base equilateral triangle $\Omega_0$. -/
theorem cross2D_kochBase :
    cross2D (kochBaseV1 - kochBaseV0) (kochBaseV2 - kochBaseV0) = 3 * Real.sqrt 3 / 2 := by
  simp only [cross2D_apply, kochBaseV0, kochBaseV1, kochBaseV2, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im]
  ring

/-- Outward apex `m - (√3 / 6) • (I * (q - p))` of the equilateral triangle erected on the
middle third of a counterclockwise-oriented edge `(p, q)`. -/
def kochSubdivideApex (e : ℂ × ℂ) : ℂ :=
  let m := e.1 + (1 / 2 : ℝ) • (e.2 - e.1)
  m - (Real.sqrt 3 / 6 : ℝ) • (Complex.I * (e.2 - e.1))

theorem kochSubdivideApex_def (e : ℂ × ℂ) :
    kochSubdivideApex e =
      (e.1 + (1 / 2 : ℝ) • (e.2 - e.1)) -
        (Real.sqrt 3 / 6 : ℝ) • (Complex.I * (e.2 - e.1)) := by rfl

/-- Outward equilateral triangle spawned on the middle third of edge `e = (p, q)`. -/
def kochSpawnTriangle (e : ℂ × ℂ) : ℂ × ℂ × ℂ :=
  (e.1 + (1 / 3 : ℝ) • (e.2 - e.1), kochSubdivideApex e, e.1 + (2 / 3 : ℝ) • (e.2 - e.1))

theorem kochSpawnTriangle_def (e : ℂ × ℂ) :
    kochSpawnTriangle e =
      (e.1 + (1 / 3 : ℝ) • (e.2 - e.1), kochSubdivideApex e,
        e.1 + (2 / 3 : ℝ) • (e.2 - e.1)) := by rfl

/-- Subdivision of an outward-oriented edge `(p, q)` into `4` child edges of length `1/3`. -/
def kochSubdivideEdge (e : ℂ × ℂ) : List (ℂ × ℂ) :=
  let p₁ := e.1 + (1 / 3 : ℝ) • (e.2 - e.1)
  let p₂ := e.1 + (2 / 3 : ℝ) • (e.2 - e.1)
  let a := kochSubdivideApex e
  [(e.1, p₁), (p₁, a), (a, p₂), (p₂, e.2)]

theorem kochSubdivideEdge_def (e : ℂ × ℂ) :
    kochSubdivideEdge e =
      [(e.1, e.1 + (1 / 3 : ℝ) • (e.2 - e.1)),
       (e.1 + (1 / 3 : ℝ) • (e.2 - e.1), kochSubdivideApex e),
       (kochSubdivideApex e, e.1 + (2 / 3 : ℝ) • (e.2 - e.1)),
       (e.1 + (2 / 3 : ℝ) • (e.2 - e.1), e.2)] := by rfl

/-- Boundary edges of the level-$L$ Koch snowflake $\Omega_L$. -/
def kochEdges : ℕ → List (ℂ × ℂ)
  | 0 => [(kochBaseV0, kochBaseV1), (kochBaseV1, kochBaseV2), (kochBaseV2, kochBaseV0)]
  | L + 1 => (kochEdges L).flatMap kochSubdivideEdge

/-- List of triangles added at level $L$ of the Koch snowflake construction ($1$ base triangle at
$L = 0$, and $3 \cdot 4^{L-1}$ triangles added at stage $L \ge 1$). -/
def kochStageTriangles : ℕ → List (ℂ × ℂ × ℂ)
  | 0 => [(kochBaseV0, kochBaseV1, kochBaseV2)]
  | L + 1 => (kochEdges L).map kochSpawnTriangle

/-- Level-$L$ Koch snowflake domain $\Omega_L \subset \mathbb{C}$, defined inductively as the
union of $\Omega_{L-1}$ with the $3 \cdot 4^{L-1}$ outward equilateral triangles at stage $L$. -/
def kochDomain : ℕ → Set ℂ
  | 0 => triangleSet kochBaseV0 kochBaseV1 kochBaseV2
  | L + 1 => kochDomain L ∪ ⋃ t ∈ kochStageTriangles (L + 1), triangleSet t.1 t.2.1 t.2.2

/-- Limit Koch snowflake domain $\Omega_\infty = \bigcup_{L \ge 0} \Omega_L$ with fractal
boundary (`paper_resub.tex`, Section 3.3). -/
def kochLimit : Set ℂ := ⋃ L : ℕ, kochDomain L

theorem kochLimit_def : kochLimit = ⋃ L : ℕ, kochDomain L := by rfl

/-- Number of boundary edges `3 * 4 ^ L` of $\Omega_L$. -/
def kochEdgeCount (L : ℕ) : ℕ := (kochEdges L).length

/-- Total number of triangles `1 + 3 * ∑ k ∈ Finset.range L, 4 ^ k = 4 ^ L` forming $\Omega_L$. -/
def kochTriangleCount (L : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (L + 1), (kochStageTriangles k).length

/-- Exact boundary edge count `kochEdgeCount L = 3 * 4 ^ L`. -/
theorem kochEdgeCount_eq (L : ℕ) : kochEdgeCount L = 3 * 4 ^ L := by
  unfold kochEdgeCount
  induction L with
  | zero => simp [kochEdges]
  | succ L ih =>
    simp only [kochEdges, List.length_flatMap, kochSubdivideEdge_def, List.length_cons,
      List.length_nil, Nat.reduceAdd, List.map_const', List.sum_replicate, smul_eq_mul, ih]
    ring

/-- At level `L = 13`, $\Omega_{13}$ has `3 * 4 ^ 13` boundary edges
(`paper_resub.tex`, Section 3.3). -/
theorem kochEdgeCount_thirteen : kochEdgeCount 13 = 3 * 4 ^ 13 :=
  kochEdgeCount_eq 13

/-- Exact triangle count sum formula `kochTriangleCount L = 1 + 3 * ∑ k ∈ Finset.range L, 4 ^ k`. -/
theorem kochTriangleCount_eq_sum (L : ℕ) :
    kochTriangleCount L = 1 + 3 * ∑ k ∈ Finset.range L, 4 ^ k := by
  unfold kochTriangleCount
  rw [Finset.sum_range_succ']
  simp only [kochStageTriangles, List.length_cons, List.length_nil, Nat.reduceAdd,
    List.length_map, Finset.mul_sum]
  have hlen : ∀ k : ℕ, (kochEdges k).length = 3 * 4 ^ k := kochEdgeCount_eq
  simp_rw [hlen, add_comm]

/-- Closed-form triangle count `kochTriangleCount L = 4 ^ L`. -/
theorem kochTriangleCount_eq_pow (L : ℕ) : kochTriangleCount L = 4 ^ L := by
  induction L with
  | zero => simp [kochTriangleCount_eq_sum]
  | succ L ih =>
    rw [kochTriangleCount_eq_sum, Finset.sum_range_succ, mul_add, ← add_assoc,
      ← kochTriangleCount_eq_sum, ih]
    ring

/-- At level `L = 13`, $\Omega_{13}$ comprises `67108864` (`4 ^ 13`) triangles. -/
theorem kochTriangleCount_thirteen : kochTriangleCount 13 = 67108864 := by
  rw [kochTriangleCount_eq_pow]
  norm_num

/-- Each level $\Omega_L$ is contained in $\Omega_{L+1}$. -/
theorem kochDomain_subset_succ (L : ℕ) : kochDomain L ⊆ kochDomain (L + 1) :=
  subset_union_left

/-- Monotonicity $\Omega_{L_1} \subseteq \Omega_{L_2}$ for $L_1 \le L_2$. -/
theorem kochDomain_mono : Monotone kochDomain :=
  monotone_nat_of_le_succ kochDomain_subset_succ

/-- Every level $\Omega_L$ is Borel measurable. -/
theorem measurableSet_kochDomain (L : ℕ) : MeasurableSet (kochDomain L) := by
  induction L with
  | zero => exact measurableSet_triangleSet _ _ _
  | succ L ih =>
    refine ih.union ?_
    have hstage_eq : (⋃ t ∈ kochStageTriangles (L + 1), triangleSet t.1 t.2.1 t.2.2) =
        ⋃ t ∈ (kochStageTriangles (L + 1)).toFinset, triangleSet t.1 t.2.1 t.2.2 := by
      ext z; simp
    rw [hstage_eq]
    exact Finset.measurableSet_biUnion (kochStageTriangles (L + 1)).toFinset
      fun t _ ↦ measurableSet_triangleSet _ _ _

/-- The limit Koch snowflake $\Omega_\infty$ is Borel measurable. -/
theorem measurableSet_kochLimit : MeasurableSet kochLimit :=
  MeasurableSet.iUnion measurableSet_kochDomain

/-! #### Disjointness and exact area of $\Omega_L$ and $\Omega_\infty$ -/

private def kochCapApex (e : ℂ × ℂ) : ℂ :=
  (e.1 + (1 / 2 : ℝ) • (e.2 - e.1)) -
    (Real.sqrt 3 / 2 : ℝ) • (Complex.I * (e.2 - e.1))

private def kochCapSet (e : ℂ × ℂ) : Set ℂ :=
  triangleSet e.1 (kochCapApex e) e.2

private lemma kochCapApex_sub_left (e : ℂ × ℂ) :
    kochCapApex e - e.1 =
      (1 / 2 : ℝ) • (e.2 - e.1) - (Real.sqrt 3 / 2 : ℝ) • (Complex.I * (e.2 - e.1)) := by
  dsimp [kochCapApex]
  abel

private lemma spawn_in_cap_barycentric (e : ℂ × ℂ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (huv : u + v < 1) :
    let t := kochSpawnTriangle e
    let z := t.1 + u • (t.2.1 - t.1) + v • (t.2.2 - t.1)
    let c₀ := (2 - u - v) / 3
    let ca := u / 3
    let c₁ := (1 + v) / 3
    z = c₀ • e.1 + ca • kochCapApex e + c₁ • e.2 ∧
      1 / 3 < c₀ ∧ 0 < ca ∧ ca < 1 / 3 ∧ 1 / 3 < c₁ ∧ c₀ + ca + c₁ = 1 := by
  refine ⟨?_, by linarith, by linarith, by linarith, by linarith, by ring⟩
  dsimp only [kochSpawnTriangle, kochSubdivideApex, kochCapApex]
  simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_ofNat, Complex.ofReal_one]
  ring

private lemma spawnTriangle_subset_cap (e : ℂ × ℂ) :
    let t := kochSpawnTriangle e
    triangleSet t.1 t.2.1 t.2.2 ⊆ kochCapSet e := by
  dsimp only [kochCapSet]
  intro z hz
  rw [mem_triangleSet_iff] at hz ⊢
  rcases hz with ⟨u, v, hu, hv, huv, rfl⟩
  obtain ⟨hz, _, _, _, _, _⟩ := spawn_in_cap_barycentric e hu hv huv
  refine ⟨u / 3, (1 + v) / 3, by linarith, by linarith, by linarith, ?_⟩
  rw [hz]
  have h1 : (2 - u - v) / 3 = 1 - u / 3 - (1 + v) / 3 := by ring
  rw [h1]
  simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_ofNat, Complex.ofReal_one]
  ring

private lemma cap_sub0_barycentric (e : ℂ × ℂ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (huv : u + v < 1) :
    let c₀ := (e.1, e.1 + (1 / 3 : ℝ) • (e.2 - e.1))
    let z := c₀.1 + u • (kochCapApex c₀ - c₀.1) + v • (c₀.2 - c₀.1)
    let b₀ := 1 - (u + v) / 3
    let ba := u / 3
    let b₁ := v / 3
    z = b₀ • e.1 + ba • kochCapApex e + b₁ • e.2 ∧
      2 / 3 < b₀ ∧ 0 < ba ∧ ba < 1 / 3 ∧ 0 < b₁ ∧ b₁ < 1 / 3 ∧ b₀ + ba + b₁ = 1 := by
  refine ⟨?_, by linarith, by linarith, by linarith, by linarith, by linarith, by ring⟩
  dsimp only [kochCapApex]
  simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_ofNat, Complex.ofReal_one]
  ring

private lemma cap_sub1_barycentric (e : ℂ × ℂ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (huv : u + v < 1) :
    let p₁ := e.1 + (1 / 3 : ℝ) • (e.2 - e.1)
    let c₁ := (p₁, kochSubdivideApex e)
    let z := c₁.1 + u • (kochCapApex c₁ - c₁.1) + v • (c₁.2 - c₁.1)
    let b₀ := (2 - v) / 3
    let ba := (u + v) / 3
    let b₁ := (1 - u) / 3
    z = b₀ • e.1 + ba • kochCapApex e + b₁ • e.2 ∧
      1 / 3 < b₀ ∧ b₀ < 2 / 3 ∧ 0 < ba ∧ ba < 1 / 3 ∧ 0 < b₁ ∧ b₁ < 1 / 3 ∧
      b₀ + ba + b₁ = 1 := by
  refine ⟨?_, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by ring⟩
  dsimp only [kochSubdivideApex, kochCapApex]
  simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_ofNat, Complex.ofReal_one]
  have hsq : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  ring_nf
  rw [hsq, Complex.I_sq]
  ring

private lemma cap_sub2_barycentric (e : ℂ × ℂ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (huv : u + v < 1) :
    let p₂ := e.1 + (2 / 3 : ℝ) • (e.2 - e.1)
    let c₂ := (kochSubdivideApex e, p₂)
    let z := c₂.1 + u • (kochCapApex c₂ - c₂.1) + v • (c₂.2 - c₂.1)
    let b₀ := (1 - u) / 3
    let ba := (1 - v) / 3
    let b₁ := (1 + u + v) / 3
    z = b₀ • e.1 + ba • kochCapApex e + b₁ • e.2 ∧
      0 < b₀ ∧ b₀ < 1 / 3 ∧ 0 < ba ∧ ba < 1 / 3 ∧ 1 / 3 < b₁ ∧ b₁ < 2 / 3 ∧
      b₀ + ba + b₁ = 1 := by
  refine ⟨?_, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by ring⟩
  dsimp only [kochSubdivideApex, kochCapApex]
  simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_ofNat, Complex.ofReal_one]
  have hsq : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  ring_nf
  rw [hsq, Complex.I_sq]
  ring

private lemma cap_sub3_barycentric (e : ℂ × ℂ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (huv : u + v < 1) :
    let c₃ := (e.1 + (2 / 3 : ℝ) • (e.2 - e.1), e.2)
    let z := c₃.1 + u • (kochCapApex c₃ - c₃.1) + v • (c₃.2 - c₃.1)
    let b₀ := (1 - u - v) / 3
    let ba := u / 3
    let b₁ := (2 + v) / 3
    z = b₀ • e.1 + ba • kochCapApex e + b₁ • e.2 ∧
      0 < b₀ ∧ b₀ < 1 / 3 ∧ 0 < ba ∧ ba < 1 / 3 ∧ 2 / 3 < b₁ ∧ b₀ + ba + b₁ = 1 := by
  refine ⟨?_, by linarith, by linarith, by linarith, by linarith, by linarith, by ring⟩
  dsimp only [kochCapApex]
  simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_ofNat, Complex.ofReal_one]
  ring

private lemma barycentric_cap_unique {e : ℂ × ℂ} (hne : e.1 ≠ e.2)
    {a₀ aa a₁ b₀ ba b₁ : ℝ}
    (hsum_a : a₀ + aa + a₁ = 1) (hsum_b : b₀ + ba + b₁ = 1)
    (heq : a₀ • e.1 + aa • kochCapApex e + a₁ • e.2 =
      b₀ • e.1 + ba • kochCapApex e + b₁ • e.2) :
    a₀ = b₀ ∧ aa = ba ∧ a₁ = b₁ := by
  set d : ℂ := e.2 - e.1
  have hd : d ≠ 0 := sub_ne_zero.mpr hne.symm
  have hnsq : 0 < Complex.normSq d := Complex.normSq_pos.mpr hd
  have hrel : ((aa - ba : ℝ) : ℂ) * (kochCapApex e - e.1) + ((a₁ - b₁ : ℝ) : ℂ) * d = 0 := by
    have ha0 : a₀ = 1 - aa - a₁ := by linarith
    have hb0 : b₀ = 1 - ba - b₁ := by linarith
    rw [ha0, hb0] at heq
    simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one] at heq ⊢
    dsimp [d]
    linear_combination heq
  have hre_im : (((aa - ba) / 2 + (a₁ - b₁) : ℝ) : ℂ) * d +
      ((-(aa - ba) * Real.sqrt 3 / 2 : ℝ) : ℂ) * (Complex.I * d) = 0 := by
    rw [kochCapApex_sub_left] at hrel
    simp only [Complex.real_smul, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat] at hrel ⊢
    dsimp [d] at hrel ⊢
    linear_combination hrel
  have hmul_conj := congrArg (fun w : ℂ ↦ w * starRingEnd ℂ d) hre_im
  simp only [zero_mul, add_mul, mul_assoc, Complex.mul_conj] at hmul_conj
  have him := congrArg Complex.im hmul_conj
  have hre := congrArg Complex.re hmul_conj
  simp only [Complex.zero_im, Complex.zero_re, Complex.add_im, Complex.add_re, Complex.mul_im,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul,
    sub_zero, zero_add, one_mul] at him hre
  have hsqrt : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have haa : aa = ba := by
    have h0 : (-(aa - ba) * Real.sqrt 3 / 2) * Complex.normSq d = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h1 | h2
    · linarith [(div_eq_zero_iff.mp h1).resolve_right (by norm_num) |>
        mul_eq_zero.mp |>.resolve_right hsqrt]
    · exact absurd h2 hnsq.ne'
  have ha₁ : a₁ = b₁ := by
    rw [haa] at hre
    have h0 : (a₁ - b₁) * Complex.normSq d = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h1 | h2
    · linarith
    · exact absurd h2 hnsq.ne'
  exact ⟨by linarith, haa, ha₁⟩

private lemma kochSubdivideEdge_caps_subset_and_disjoint {e : ℂ × ℂ} (hne : e.1 ≠ e.2) :
    (∀ c ∈ kochSubdivideEdge e, kochCapSet c ⊆ kochCapSet e) ∧
    (∀ c ∈ kochSubdivideEdge e,
      Disjoint (triangleSet (kochSpawnTriangle e).1 (kochSpawnTriangle e).2.1
        (kochSpawnTriangle e).2.2) (kochCapSet c)) ∧
    (kochSubdivideEdge e).Pairwise (fun c₁ c₂ ↦ Disjoint (kochCapSet c₁) (kochCapSet c₂)) := by
  let c₀ := (e.1, e.1 + (1 / 3 : ℝ) • (e.2 - e.1))
  let c₁ := (e.1 + (1 / 3 : ℝ) • (e.2 - e.1), kochSubdivideApex e)
  let c₂ := (kochSubdivideApex e, e.1 + (2 / 3 : ℝ) • (e.2 - e.1))
  let c₃ := (e.1 + (2 / 3 : ℝ) • (e.2 - e.1), e.2)
  have hsub0 : kochCapSet c₀ ⊆ kochCapSet e := by
    dsimp only [kochCapSet, c₀]; intro z hz; rw [mem_triangleSet_iff] at hz ⊢
    rcases hz with ⟨u, v, hu, hv, huv, rfl⟩
    obtain ⟨hz, _, _, _, _, _, _⟩ := cap_sub0_barycentric e hu hv huv
    refine ⟨u / 3, v / 3, by linarith, by linarith, by linarith, ?_⟩
    rw [hz, show 1 - (u + v) / 3 = 1 - u / 3 - v / 3 by ring]
    simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_ofNat]
    ring
  have hsub1 : kochCapSet c₁ ⊆ kochCapSet e := by
    dsimp only [kochCapSet, c₁]; intro z hz; rw [mem_triangleSet_iff] at hz ⊢
    rcases hz with ⟨u, v, hu, hv, huv, rfl⟩
    obtain ⟨hz, _, _, _, _, _, _, _⟩ := cap_sub1_barycentric e hu hv huv
    refine ⟨(u + v) / 3, (1 - u) / 3, by linarith, by linarith, by linarith, ?_⟩
    rw [hz, show (2 - v) / 3 = 1 - (u + v) / 3 - (1 - u) / 3 by ring]
    simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add,
      Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  have hsub2 : kochCapSet c₂ ⊆ kochCapSet e := by
    dsimp only [kochCapSet, c₂]; intro z hz; rw [mem_triangleSet_iff] at hz ⊢
    rcases hz with ⟨u, v, hu, hv, huv, rfl⟩
    obtain ⟨hz, _, _, _, _, _, _, _⟩ := cap_sub2_barycentric e hu hv huv
    refine ⟨(1 - v) / 3, (1 + u + v) / 3, by linarith, by linarith, by linarith, ?_⟩
    rw [hz, show (1 - u) / 3 = 1 - (1 - v) / 3 - (1 + u + v) / 3 by ring]
    simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add,
      Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  have hsub3 : kochCapSet c₃ ⊆ kochCapSet e := by
    dsimp only [kochCapSet, c₃]; intro z hz; rw [mem_triangleSet_iff] at hz ⊢
    rcases hz with ⟨u, v, hu, hv, huv, rfl⟩
    obtain ⟨hz, _, _, _, _, _, _⟩ := cap_sub3_barycentric e hu hv huv
    refine ⟨u / 3, (2 + v) / 3, by linarith, by linarith, by linarith, ?_⟩
    rw [hz, show (1 - u - v) / 3 = 1 - u / 3 - (2 + v) / 3 by ring]
    simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add,
      Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    simp only [kochSubdivideEdge_def, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact hsub0
    · exact hsub1
    · exact hsub2
    · exact hsub3
  · intro c hc
    rw [Set.disjoint_left]
    intro z hzs hzc
    rw [mem_triangleSet_iff] at hzs
    rcases hzs with ⟨u, v, hu, hv, huv, rfl⟩
    obtain ⟨hz_sp, h0_sp, _, _, h1_sp, hsum_sp⟩ := spawn_in_cap_barycentric e hu hv huv
    simp only [kochSubdivideEdge_def, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · rw [kochCapSet, mem_triangleSet_iff] at hzc
      obtain ⟨u', v', hu', hv', huv', hzc'⟩ := hzc
      obtain ⟨hz_c, _, _, _, _, h1_c, hsum_c⟩ := cap_sub0_barycentric e hu' hv' huv'
      obtain ⟨_, _, h1⟩ :=
        barycentric_cap_unique hne hsum_sp hsum_c (hz_sp.symm.trans (hzc'.trans hz_c))
      linarith
    · rw [kochCapSet, mem_triangleSet_iff] at hzc
      obtain ⟨u', v', hu', hv', huv', hzc'⟩ := hzc
      obtain ⟨hz_c, _, _, _, _, _, h1_c, hsum_c⟩ := cap_sub1_barycentric e hu' hv' huv'
      obtain ⟨_, _, h1⟩ :=
        barycentric_cap_unique hne hsum_sp hsum_c (hz_sp.symm.trans (hzc'.trans hz_c))
      linarith
    · rw [kochCapSet, mem_triangleSet_iff] at hzc
      obtain ⟨u', v', hu', hv', huv', hzc'⟩ := hzc
      obtain ⟨hz_c, _, h0_c, _, _, _, _, hsum_c⟩ := cap_sub2_barycentric e hu' hv' huv'
      obtain ⟨h0, _, _⟩ :=
        barycentric_cap_unique hne hsum_sp hsum_c (hz_sp.symm.trans (hzc'.trans hz_c))
      linarith
    · rw [kochCapSet, mem_triangleSet_iff] at hzc
      obtain ⟨u', v', hu', hv', huv', hzc'⟩ := hzc
      obtain ⟨hz_c, _, h0_c, _, _, _, hsum_c⟩ := cap_sub3_barycentric e hu' hv' huv'
      obtain ⟨h0, _, _⟩ :=
        barycentric_cap_unique hne hsum_sp hsum_c (hz_sp.symm.trans (hzc'.trans hz_c))
      linarith
  · rw [kochSubdivideEdge_def]
    refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_,
      List.pairwise_singleton _ _⟩⟩⟩
    · intro c hc
      rw [Set.disjoint_left]
      intro z hz0 hzc
      rw [kochCapSet, mem_triangleSet_iff] at hz0
      rcases hz0 with ⟨u, v, hu, hv, huv, rfl⟩
      obtain ⟨hz0, h00, _, _, _, _, hsum0⟩ := cap_sub0_barycentric e hu hv huv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · rw [kochCapSet, mem_triangleSet_iff] at hzc
        obtain ⟨u', v', hu', hv', huv', hzc'⟩ := hzc
        obtain ⟨hz1, _, h01, _, _, _, _, hsum1⟩ := cap_sub1_barycentric e hu' hv' huv'
        obtain ⟨h0, _, _⟩ :=
          barycentric_cap_unique hne hsum0 hsum1 (hz0.symm.trans (hzc'.trans hz1))
        linarith
      · rw [kochCapSet, mem_triangleSet_iff] at hzc
        obtain ⟨u', v', hu', hv', huv', hzc'⟩ := hzc
        obtain ⟨hz2, _, h02, _, _, _, _, hsum2⟩ := cap_sub2_barycentric e hu' hv' huv'
        obtain ⟨h0, _, _⟩ :=
          barycentric_cap_unique hne hsum0 hsum2 (hz0.symm.trans (hzc'.trans hz2))
        linarith
      · rw [kochCapSet, mem_triangleSet_iff] at hzc
        obtain ⟨u', v', hu', hv', huv', hzc'⟩ := hzc
        obtain ⟨hz3, _, h03, _, _, _, hsum3⟩ := cap_sub3_barycentric e hu' hv' huv'
        obtain ⟨h0, _, _⟩ :=
          barycentric_cap_unique hne hsum0 hsum3 (hz0.symm.trans (hzc'.trans hz3))
        linarith
    · intro c hc
      rw [Set.disjoint_left]
      intro z hz1 hzc
      rw [kochCapSet, mem_triangleSet_iff] at hz1
      rcases hz1 with ⟨u, v, hu, hv, huv, rfl⟩
      obtain ⟨hz1, h01, _, _, _, _, _, hsum1⟩ := cap_sub1_barycentric e hu hv huv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · rw [kochCapSet, mem_triangleSet_iff] at hzc
        obtain ⟨u', v', hu', hv', huv', hzc'⟩ := hzc
        obtain ⟨hz2, _, h02, _, _, _, _, hsum2⟩ := cap_sub2_barycentric e hu' hv' huv'
        obtain ⟨h0, _, _⟩ :=
          barycentric_cap_unique hne hsum1 hsum2 (hz1.symm.trans (hzc'.trans hz2))
        linarith
      · rw [kochCapSet, mem_triangleSet_iff] at hzc
        obtain ⟨u', v', hu', hv', huv', hzc'⟩ := hzc
        obtain ⟨hz3, _, h03, _, _, _, hsum3⟩ := cap_sub3_barycentric e hu' hv' huv'
        obtain ⟨h0, _, _⟩ :=
          barycentric_cap_unique hne hsum1 hsum3 (hz1.symm.trans (hzc'.trans hz3))
        linarith
    · intro c hc
      rw [Set.disjoint_left]
      intro z hz2 hzc
      rw [kochCapSet, mem_triangleSet_iff] at hz2
      rcases hz2 with ⟨u, v, hu, hv, huv, rfl⟩
      obtain ⟨hz2, _, _, _, _, _, h12, hsum2⟩ := cap_sub2_barycentric e hu hv huv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      rw [kochCapSet, mem_triangleSet_iff] at hzc
      obtain ⟨u', v', hu', hv', huv', hzc'⟩ := hzc
      obtain ⟨hz3, _, _, _, _, h13, hsum3⟩ := cap_sub3_barycentric e hu' hv' huv'
      obtain ⟨_, _, h1⟩ :=
        barycentric_cap_unique hne hsum2 hsum3 (hz2.symm.trans (hzc'.trans hz3))
      linarith

private lemma kochCapApex_eq_of_coord {p q r : ℂ}
    (hre : (p.re + q.re) / 2 + (Real.sqrt 3 / 2) * (q.im - p.im) = p.re + q.re - r.re)
    (him : (p.im + q.im) / 2 - (Real.sqrt 3 / 2) * (q.re - p.re) = p.im + q.im - r.im) :
    kochCapApex (p, q) = p + q - r := by
  dsimp only [kochCapApex]
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_im,
      zero_mul, one_mul, sub_zero]
    ring_nf at hre ⊢
    linarith
  · simp only [Complex.sub_im, Complex.add_im, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re,
      zero_mul, one_mul, zero_add]
    ring_nf at him ⊢
    linarith

private lemma kochCapApex_base0 : kochCapApex (kochBaseV0, kochBaseV1) =
    kochBaseV0 + kochBaseV1 - kochBaseV2 := by
  refine kochCapApex_eq_of_coord ?_ ?_
  · dsimp only [kochBaseV0, kochBaseV1, kochBaseV2]; simp only [Complex.one_re]
    ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num
  · dsimp only [kochBaseV0, kochBaseV1, kochBaseV2]; simp only [Complex.one_re, Complex.one_im]
    ring_nf

private lemma kochCapApex_base1 : kochCapApex (kochBaseV1, kochBaseV2) =
    kochBaseV1 + kochBaseV2 - kochBaseV0 := by
  refine kochCapApex_eq_of_coord ?_ ?_
  · dsimp only [kochBaseV0, kochBaseV1, kochBaseV2]; simp only [Complex.one_re]
    ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num
  · dsimp only [kochBaseV0, kochBaseV1, kochBaseV2]; simp only [Complex.one_im]
    ring_nf

private lemma kochCapApex_base2 : kochCapApex (kochBaseV2, kochBaseV0) =
    kochBaseV2 + kochBaseV0 - kochBaseV1 := by
  refine kochCapApex_eq_of_coord ?_ ?_
  · dsimp only [kochBaseV0, kochBaseV1, kochBaseV2]; simp only [Complex.one_re]
    ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num
  · dsimp only [kochBaseV0, kochBaseV1, kochBaseV2]; simp only [Complex.one_re, Complex.one_im]
    ring_nf

private lemma base_barycentric_unique {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ}
    (hsum_a : a₀ + a₁ + a₂ = 1) (hsum_b : b₀ + b₁ + b₂ = 1)
    (heq : a₀ • kochBaseV0 + a₁ • kochBaseV1 + a₂ • kochBaseV2 =
      b₀ • kochBaseV0 + b₁ • kochBaseV1 + b₂ • kochBaseV2) :
    a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ := by
  have hre := congrArg Complex.re heq
  have him := congrArg Complex.im heq
  dsimp only [kochBaseV0, kochBaseV1, kochBaseV2] at hre him
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, zero_add, mul_one] at hre him
  have hsqrt : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h12 : a₁ - a₂ = b₁ - b₂ := by
    have h0 : (a₁ - a₂ - (b₁ - b₂)) * (Real.sqrt 3 / 2) = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h1 | h2
    · linarith
    · exact absurd h2 (div_ne_zero hsqrt (by norm_num))
  have ha₀ : a₀ = b₀ := by linarith
  exact ⟨ha₀, by linarith, by linarith⟩

private lemma kochEdges_base_disjoint :
    (∀ e ∈ kochEdges 0, Disjoint (kochDomain 0) (kochCapSet e)) ∧
    (kochEdges 0).Pairwise (fun e₁ e₂ ↦ Disjoint (kochCapSet e₁) (kochCapSet e₂)) := by
  have hc0 : ∀ z ∈ kochCapSet (kochBaseV0, kochBaseV1),
      ∃ b₀ b₁ b₂ : ℝ, 0 < b₀ ∧ 0 < b₁ ∧ b₂ < 0 ∧ b₀ + b₁ + b₂ = 1 ∧
        z = b₀ • kochBaseV0 + b₁ • kochBaseV1 + b₂ • kochBaseV2 := by
    intro z hz; rw [kochCapSet, mem_triangleSet_iff] at hz
    rcases hz with ⟨u, v, hu, hv, huv, rfl⟩
    refine ⟨1 - v, u + v, -u, by linarith, by linarith, by linarith, by ring, ?_⟩
    rw [kochCapApex_base0]
    simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_neg,
      Complex.ofReal_one]
    ring
  have hc1 : ∀ z ∈ kochCapSet (kochBaseV1, kochBaseV2),
      ∃ b₀ b₁ b₂ : ℝ, b₀ < 0 ∧ 0 < b₁ ∧ 0 < b₂ ∧ b₀ + b₁ + b₂ = 1 ∧
        z = b₀ • kochBaseV0 + b₁ • kochBaseV1 + b₂ • kochBaseV2 := by
    intro z hz; rw [kochCapSet, mem_triangleSet_iff] at hz
    rcases hz with ⟨u, v, hu, hv, huv, rfl⟩
    refine ⟨-u, 1 - v, u + v, by linarith, by linarith, by linarith, by ring, ?_⟩
    rw [kochCapApex_base1]
    simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_neg,
      Complex.ofReal_one]
    ring
  have hc2 : ∀ z ∈ kochCapSet (kochBaseV2, kochBaseV0),
      ∃ b₀ b₁ b₂ : ℝ, 0 < b₀ ∧ b₁ < 0 ∧ 0 < b₂ ∧ b₀ + b₁ + b₂ = 1 ∧
        z = b₀ • kochBaseV0 + b₁ • kochBaseV1 + b₂ • kochBaseV2 := by
    intro z hz; rw [kochCapSet, mem_triangleSet_iff] at hz
    rcases hz with ⟨u, v, hu, hv, huv, rfl⟩
    refine ⟨u + v, -u, 1 - v, by linarith, by linarith, by linarith, by ring, ?_⟩
    rw [kochCapApex_base2]
    simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_neg,
      Complex.ofReal_one]
    ring
  have hdom : ∀ z ∈ kochDomain 0,
      ∃ b₀ b₁ b₂ : ℝ, 0 < b₀ ∧ 0 < b₁ ∧ 0 < b₂ ∧ b₀ + b₁ + b₂ = 1 ∧
        z = b₀ • kochBaseV0 + b₁ • kochBaseV1 + b₂ • kochBaseV2 := by
    intro z hz; rw [kochDomain, mem_triangleSet_iff] at hz
    rcases hz with ⟨u, v, hu, hv, huv, rfl⟩
    refine ⟨1 - u - v, u, v, by linarith, hu, hv, by ring, ?_⟩
    simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  refine ⟨?_, ?_⟩
  · intro e he
    rw [Set.disjoint_left]
    intro z hzd hze
    obtain ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hsuma, rfl⟩ := hdom z hzd
    simp only [kochEdges, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · obtain ⟨b₀, b₁, b₂, _, _, hb₂, hsumb, hze'⟩ := hc0 _ hze
      obtain ⟨_, _, h2⟩ := base_barycentric_unique hsuma hsumb hze'
      linarith
    · obtain ⟨b₀, b₁, b₂, hb₀, _, _, hsumb, hze'⟩ := hc1 _ hze
      obtain ⟨h0, _, _⟩ := base_barycentric_unique hsuma hsumb hze'
      linarith
    · obtain ⟨b₀, b₁, b₂, _, hb₁, _, hsumb, hze'⟩ := hc2 _ hze
      obtain ⟨_, h1, _⟩ := base_barycentric_unique hsuma hsumb hze'
      linarith
  · simp only [kochEdges]
    refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩⟩
    · intro e he
      rw [Set.disjoint_left]
      intro z hz0 hze
      obtain ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hsuma, rfl⟩ := hc0 z hz0
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · obtain ⟨b₀, b₁, b₂, hb₀, _, _, hsumb, hze'⟩ := hc1 _ hze
        obtain ⟨h0, _, _⟩ := base_barycentric_unique hsuma hsumb hze'
        linarith
      · obtain ⟨b₀, b₁, b₂, _, hb₁, _, hsumb, hze'⟩ := hc2 _ hze
        obtain ⟨_, h1, _⟩ := base_barycentric_unique hsuma hsumb hze'
        linarith
    · intro e he
      rw [Set.disjoint_left]
      intro z hz1 hze
      obtain ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hsuma, rfl⟩ := hc1 z hz1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl
      obtain ⟨b₀, b₁, b₂, _, _, hb₂, hsumb, hze'⟩ := hc2 _ hze
      obtain ⟨_, _, h2⟩ := base_barycentric_unique hsuma hsumb hze'
      linarith

private def hexOmega : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩

private def hexOmegaInv : ℂ := ⟨1 / 2, -(Real.sqrt 3 / 2)⟩

private lemma hexOmega_mul_inv : hexOmega * hexOmegaInv = 1 := by
  apply Complex.ext
  · simp only [hexOmega, hexOmegaInv, Complex.mul_re, Complex.one_re]
    ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num
  · simp only [hexOmega, hexOmegaInv, Complex.mul_im, Complex.one_im]
    ring

private lemma norm_hexOmega : ‖hexOmega‖ = 1 := by
  have hsq : ‖hexOmega‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [hexOmega]
    ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith [norm_nonneg hexOmega]

private def inKochHex (z : ℂ) : Prop :=
  |z.im| ≤ Real.sqrt 3 / 2 ∧
  |(Real.sqrt 3 / 2) * z.re + (1 / 2) * z.im| ≤ Real.sqrt 3 / 2 ∧
  |(Real.sqrt 3 / 2) * z.re - (1 / 2) * z.im| ≤ Real.sqrt 3 / 2

private lemma abs_le_of_convex_comb {x y B α β : ℝ} (hx : |x| ≤ B) (hy : |y| ≤ B)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hsum : α + β = 1) :
    |α * x + β * y| ≤ B := by
  rw [abs_le] at hx hy ⊢
  constructor <;> nlinarith

private lemma inKochHex_convex {p q : ℂ} (hp : inKochHex p) (hq : inKochHex q)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hsum : α + β = 1) :
    inKochHex (α • p + β • q) := by
  obtain ⟨hp0, hp1, hp2⟩ := hp
  obtain ⟨hq0, hq1, hq2⟩ := hq
  refine ⟨?_, ?_, ?_⟩
  · simpa using abs_le_of_convex_comb hp0 hq0 hα hβ hsum
  · have h : (Real.sqrt 3 / 2) * (α • p + β • q).re + (1 / 2) * (α • p + β • q).im =
        α * ((Real.sqrt 3 / 2) * p.re + (1 / 2) * p.im) +
          β * ((Real.sqrt 3 / 2) * q.re + (1 / 2) * q.im) := by simp; ring
    rw [h]; exact abs_le_of_convex_comb hp1 hq1 hα hβ hsum
  · have h : (Real.sqrt 3 / 2) * (α • p + β • q).re - (1 / 2) * (α • p + β • q).im =
        α * ((Real.sqrt 3 / 2) * p.re - (1 / 2) * p.im) +
          β * ((Real.sqrt 3 / 2) * q.re - (1 / 2) * q.im) := by simp; ring
    rw [h]; exact abs_le_of_convex_comb hp2 hq2 hα hβ hsum

private lemma norm_le_one_of_inKochHex {z : ℂ} (hz : inKochHex z) : ‖z‖ ≤ 1 := by
  obtain ⟨h0, h1, h2⟩ := hz
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq3_pos : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  set u : ℝ := (Real.sqrt 3 / 2) * z.re
  set v : ℝ := (1 / 2) * z.im
  have huv_sq : (|u| + |v|) ^ 2 ≤ 3 / 4 := by
    have habs_uv : |u * v| = |u| * |v| := abs_mul u v
    have hexp : (|u| + |v|) ^ 2 = u ^ 2 + 2 * |u * v| + v ^ 2 := by
      calc (|u| + |v|) ^ 2 = |u| ^ 2 + 2 * (|u| * |v|) + |v| ^ 2 := by ring
        _ = u ^ 2 + 2 * |u * v| + v ^ 2 := by rw [sq_abs, sq_abs, habs_uv]
    rw [hexp]
    rcases le_total 0 (u * v) with hprod | hprod
    · rw [abs_of_nonneg hprod]
      have hsq : (u + v) ^ 2 ≤ 3 / 4 := by
        rw [← sq_abs (u + v)]
        nlinarith [abs_nonneg (u + v)]
      linarith
    · rw [abs_of_nonpos hprod]
      have hsq : (u - v) ^ 2 ≤ 3 / 4 := by
        rw [← sq_abs (u - v)]
        nlinarith [abs_nonneg (u - v)]
      linarith
  have huv_sum : |u| + |v| ≤ Real.sqrt 3 / 2 := by
    nlinarith [abs_nonneg u, abs_nonneg v]
  have hu_sq : u ^ 2 ≤ (Real.sqrt 3 / 2 - |v|) ^ 2 := by
    have ha : 0 ≤ |u| := abs_nonneg u
    have hb : 0 ≤ Real.sqrt 3 / 2 - |v| := by linarith
    rw [← sq_abs u]
    nlinarith
  have hv_bound : |v| ≤ Real.sqrt 3 / 4 := by
    have : |v| = (1 / 2) * |z.im| := by dsimp [v]; rw [abs_mul, abs_of_nonneg (by norm_num)]
    linarith
  have hv_nonneg : 0 ≤ |v| := abs_nonneg v
  have hnorm_sq : ‖z‖ ^ 2 ≤ 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have h4 : 0 ≤ (4 / 3 : ℝ) * |v| * (Real.sqrt 3 - 4 * |v|) := by nlinarith
    have hu_def : u ^ 2 = (3 / 4 : ℝ) * z.re ^ 2 := by
      dsimp [u]
      calc ((Real.sqrt 3 / 2) * z.re) ^ 2 = (Real.sqrt 3 ^ 2 / 4) * z.re ^ 2 := by ring
        _ = (3 / 4 : ℝ) * z.re ^ 2 := by rw [hsq3]
    have hv_def : |v| ^ 2 = (1 / 4 : ℝ) * z.im ^ 2 := by
      rw [sq_abs]; dsimp [v]; ring
    linarith
  nlinarith [norm_nonneg z]

private lemma inKochHex_mul_omega {z : ℂ} : inKochHex (hexOmega * z) ↔ inKochHex z := by
  have him : (hexOmega * z).im = (Real.sqrt 3 / 2) * z.re + (1 / 2) * z.im := by
    simp [hexOmega]; ring
  have hl1 : (Real.sqrt 3 / 2) * (hexOmega * z).re + (1 / 2) * (hexOmega * z).im =
      (Real.sqrt 3 / 2) * z.re - (1 / 2) * z.im := by
    simp only [hexOmega, Complex.mul_re, Complex.mul_im]
    ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
  have hl2 : (Real.sqrt 3 / 2) * (hexOmega * z).re - (1 / 2) * (hexOmega * z).im = -z.im := by
    simp only [hexOmega, Complex.mul_re, Complex.mul_im]
    ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
  dsimp only [inKochHex]
  rw [hl1, hl2, him, abs_neg]
  tauto

private lemma inKochHex_mul_omegaInv {z : ℂ} : inKochHex (hexOmegaInv * z) ↔ inKochHex z := by
  have h := @inKochHex_mul_omega (hexOmegaInv * z)
  rw [← mul_assoc, hexOmega_mul_inv, one_mul] at h
  exact h.symm

private lemma inKochHex_mul_omegaInv_pow (k : ℕ) (z : ℂ) :
    inKochHex (hexOmegaInv ^ k * z) ↔ inKochHex z := by
  induction k with
  | zero => simp
  | succ m ihm => rw [pow_succ', mul_assoc, inKochHex_mul_omegaInv, ihm]

private lemma kochSubdivideApex_mul (w p q : ℂ) :
    kochSubdivideApex (w * p, w * q) = w * kochSubdivideApex (p, q) := by
  dsimp only [kochSubdivideApex]
  simp only [Complex.real_smul]
  ring

private def hexBaseDir : ℂ := ⟨Real.sqrt 3 / 2, 1 / 2⟩

private lemma kochHex_subdivide_unit {p q : ℂ} {t : ℝ}
    (hdir : q - p = t • hexBaseDir) (hp : inKochHex p) (hq : inKochHex q)
    (ha : inKochHex (kochSubdivideApex (p, q))) :
    ∀ c ∈ kochSubdivideEdge (p, q),
      (∃ k : ℕ, c.2 - c.1 = (t / 3) • (hexBaseDir * hexOmega ^ k)) ∧
      inKochHex c.1 ∧ inKochHex c.2 ∧ inKochHex (kochSubdivideApex c) := by
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hq_re : q.re = p.re + (Real.sqrt 3 / 2) * t := by
    have := congrArg Complex.re hdir
    simp only [hexBaseDir, Complex.sub_re, Complex.real_smul, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, zero_mul, sub_zero] at this
    linarith
  have hq_im : q.im = p.im + (1 / 2) * t := by
    have := congrArg Complex.im hdir
    simp only [hexBaseDir, Complex.sub_im, Complex.real_smul, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_im, zero_mul, add_zero] at this
    linarith
  set p₁ : ℂ := p + (1 / 3 : ℝ) • (q - p)
  set p₂ : ℂ := p + (2 / 3 : ℝ) • (q - p)
  set a : ℂ := kochSubdivideApex (p, q)
  have hsq3_3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
    calc Real.sqrt 3 ^ 3 = (Real.sqrt 3 * Real.sqrt 3) * Real.sqrt 3 := by ring
      _ = 3 * Real.sqrt 3 := by rw [hsq3]
  have ha_re : a.re = p.re + (Real.sqrt 3 / 3) * t := by
    dsimp [a, kochSubdivideApex]; simp [hq_re, hq_im]; ring
  have ha_im : a.im = p.im := by
    dsimp [a, kochSubdivideApex]; simp [hq_re, hq_im]
    ring_nf; simp only [sq, hsq3]; ring
  have hp₁_eq : p₁ = (2 / 3 : ℝ) • p + (1 / 3 : ℝ) • q := by
    apply Complex.ext <;> (dsimp [p₁]; simp; ring)
  have hp₂_eq : p₂ = (1 / 3 : ℝ) • p + (2 / 3 : ℝ) • q := by
    apply Complex.ext <;> (dsimp [p₂]; simp; ring)
  have hp₁_hex : inKochHex p₁ := by
    rw [hp₁_eq]; exact inKochHex_convex hp hq (by norm_num) (by norm_num) (by norm_num)
  have hp₂_hex : inKochHex p₂ := by
    rw [hp₂_eq]; exact inKochHex_convex hp hq (by norm_num) (by norm_num) (by norm_num)
  have h2 : hexOmega ^ 2 = ⟨-(1 / 2), Real.sqrt 3 / 2⟩ := by
    apply Complex.ext
    · simp only [hexOmega, sq, Complex.mul_re]; ring_nf; simp only [sq, hsq3]; ring
    · simp only [hexOmega, sq, Complex.mul_im]; ring
  have h3 : hexOmega ^ 3 = -1 := by
    calc hexOmega ^ 3 = hexOmega ^ 2 * hexOmega := by ring
      _ = -1 := by
        rw [h2]; apply Complex.ext
        · simp only [hexOmega, Complex.mul_re, Complex.neg_re, Complex.one_re]
          ring_nf; simp only [sq, hsq3]; ring
        · simp only [hexOmega, Complex.mul_im, Complex.neg_im, Complex.one_im]; ring
  have h5 : hexOmega ^ 5 = ⟨1 / 2, -(Real.sqrt 3 / 2)⟩ := by
    calc hexOmega ^ 5 = hexOmega ^ 3 * hexOmega ^ 2 := by ring
      _ = ⟨1 / 2, -(Real.sqrt 3 / 2)⟩ := by rw [h3, h2]; apply Complex.ext <;> simp
  intro c hc
  simp only [kochSubdivideEdge_def, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · refine ⟨⟨0, ?_⟩, hp, hp₁_hex, ?_⟩
    · calc p + (1 / 3 : ℝ) • (q - p) - p = (1 / 3 : ℝ) • (q - p) := by ring
        _ = (1 / 3 : ℝ) • (t • hexBaseDir) := by rw [hdir]
        _ = (t / 3) • (hexBaseDir * hexOmega ^ 0) := by
          simp only [pow_zero, mul_one, Complex.real_smul]; push_cast; ring
    · have hcomb : kochSubdivideApex (p, p₁) = (2 / 3 : ℝ) • p + (1 / 3 : ℝ) • a := by
        apply Complex.ext
        · dsimp [kochSubdivideApex, p₁]; simp [hq_re, hq_im, ha_re]; ring
        · dsimp [kochSubdivideApex, p₁]; simp [hq_re, hq_im, ha_im]
          ring_nf; simp only [sq, hsq3]; ring
      rw [hcomb]; exact inKochHex_convex hp ha (by norm_num) (by norm_num) (by norm_num)
  · refine ⟨⟨5, ?_⟩, hp₁_hex, ha, ?_⟩
    · rw [h5]
      apply Complex.ext
      · dsimp [p₁, a, kochSubdivideApex, hexBaseDir]; simp [hq_re, hq_im]; ring_nf
      · dsimp [p₁, a, kochSubdivideApex, hexBaseDir]; simp [hq_re, hq_im]; ring_nf
    · have hcomb : kochSubdivideApex (p₁, a) = (1 / 3 : ℝ) • p + (2 / 3 : ℝ) • a := by
        apply Complex.ext
        · dsimp [kochSubdivideApex, p₁, a]; simp [hq_re, hq_im]
          ring_nf; rw [hsq3_3]; ring
        · dsimp [kochSubdivideApex, p₁, a]; simp [hq_re, hq_im]
          ring_nf; simp only [sq, hsq3]; ring
      rw [hcomb]; exact inKochHex_convex hp ha (by norm_num) (by norm_num) (by norm_num)
  · refine ⟨⟨1, ?_⟩, ha, hp₂_hex, ?_⟩
    · apply Complex.ext
      · dsimp [p₂, a, kochSubdivideApex, hexBaseDir, hexOmega]; simp [hq_re, hq_im]; ring_nf
      · dsimp [p₂, a, kochSubdivideApex, hexBaseDir, hexOmega]; simp [hq_re, hq_im]; ring_nf
    · have hcomb : kochSubdivideApex (a, p₂) = (1 / 3 : ℝ) • q + (2 / 3 : ℝ) • a := by
        apply Complex.ext
        · dsimp [kochSubdivideApex, p₂, a]; simp [hq_re, hq_im]
          ring_nf; rw [hsq3_3]; ring
        · dsimp [kochSubdivideApex, p₂, a]; simp [hq_re, hq_im]
          ring_nf; simp only [sq, hsq3]; ring
      rw [hcomb]; exact inKochHex_convex hq ha (by norm_num) (by norm_num) (by norm_num)
  · refine ⟨⟨0, ?_⟩, hp₂_hex, hq, ?_⟩
    · calc q - (p + (2 / 3 : ℝ) • (q - p)) = (1 / 3 : ℝ) • (q - p) := by
            simp only [Complex.real_smul]; push_cast; ring
        _ = (1 / 3 : ℝ) • (t • hexBaseDir) := by rw [hdir]
        _ = (t / 3) • (hexBaseDir * hexOmega ^ 0) := by
          simp only [pow_zero, mul_one, Complex.real_smul]; push_cast; ring
    · have hcomb : kochSubdivideApex (p₂, q) = (2 / 3 : ℝ) • q + (1 / 3 : ℝ) • a := by
        apply Complex.ext
        · dsimp [kochSubdivideApex, p₂]; simp [hq_re, hq_im, ha_re]; ring
        · dsimp [kochSubdivideApex, p₂]; simp [hq_re, hq_im, ha_im]
          ring_nf; simp only [sq, hsq3]; ring
      rw [hcomb]; exact inKochHex_convex hq ha (by norm_num) (by norm_num) (by norm_num)

private lemma kochEdge_hex_invariant (L : ℕ) :
    ∀ e ∈ kochEdges L,
      (∃ k : ℕ, e.2 - e.1 = (Real.sqrt 3 * (1 / 3 : ℝ) ^ L) • (hexBaseDir * hexOmega ^ k)) ∧
      inKochHex e.1 ∧ inKochHex e.2 ∧ inKochHex (kochSubdivideApex e) := by
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hsq3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq3_3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
    calc Real.sqrt 3 ^ 3 = (Real.sqrt 3 * Real.sqrt 3) * Real.sqrt 3 := by ring
      _ = 3 * Real.sqrt 3 := by rw [hsq3]
  have hsq3_pos : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hhex_v0 : inKochHex kochBaseV0 := by
    simp only [inKochHex, kochBaseV0, Complex.one_re, Complex.one_im, abs_zero, mul_one, mul_zero,
      add_zero, sub_zero, abs_of_nonneg (show (0 : ℝ) ≤ Real.sqrt 3 / 2 by positivity)]
    exact ⟨by positivity, le_rfl, le_rfl⟩
  have hhex_v1 : inKochHex kochBaseV1 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      (dsimp only [inKochHex, kochBaseV1]; rw [abs_le]; constructor <;> nlinarith)
  have hhex_v2 : inKochHex kochBaseV2 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      (dsimp only [inKochHex, kochBaseV2]; rw [abs_le]; constructor <;> nlinarith)
  have hhex_neg_v0 : inKochHex (-kochBaseV0) := by
    simp only [inKochHex, kochBaseV0, Complex.neg_re, Complex.neg_im, Complex.one_re,
      Complex.one_im, neg_zero, abs_zero, mul_neg, mul_one, mul_zero, add_zero, sub_zero,
      abs_neg, abs_of_nonneg (show (0 : ℝ) ≤ Real.sqrt 3 / 2 by positivity)]
    exact ⟨by positivity, le_rfl, le_rfl⟩
  have hhex_neg_v1 : inKochHex (-kochBaseV1) := by
    refine ⟨?_, ?_, ?_⟩ <;>
      (dsimp only [inKochHex, kochBaseV1, Complex.neg_re, Complex.neg_im];
       rw [abs_le]; constructor <;> nlinarith)
  have hhex_neg_v2 : inKochHex (-kochBaseV2) := by
    refine ⟨?_, ?_, ?_⟩ <;>
      (dsimp only [inKochHex, kochBaseV2, Complex.neg_re, Complex.neg_im];
       rw [abs_le]; constructor <;> nlinarith)
  have h2 : hexOmega ^ 2 = ⟨-(1 / 2), Real.sqrt 3 / 2⟩ := by
    apply Complex.ext
    · simp only [hexOmega, sq, Complex.mul_re]; ring_nf; rw [hsq3_sq]; ring
    · simp only [hexOmega, sq, Complex.mul_im]; ring
  have h4 : hexOmega ^ 4 = ⟨-(1 / 2), -(Real.sqrt 3 / 2)⟩ := by
    calc hexOmega ^ 4 = (hexOmega ^ 2) ^ 2 := by ring
      _ = ⟨-(1 / 2), -(Real.sqrt 3 / 2)⟩ := by
        rw [h2]; apply Complex.ext
        · simp only [sq, Complex.mul_re]; ring_nf; rw [hsq3_sq]; ring
        · simp only [sq, Complex.mul_im]; ring
  induction L with
  | zero =>
    intro e he
    simp only [kochEdges, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · refine ⟨⟨2, ?_⟩, hhex_v0, hhex_v1, ?_⟩
      · rw [h2]; apply Complex.ext
        · dsimp [kochBaseV0, kochBaseV1, hexBaseDir]; simp; ring_nf; rw [hsq3_sq]; ring
        · dsimp [kochBaseV0, kochBaseV1, hexBaseDir]; simp; ring_nf; rw [hsq3_3]; ring
      · have ha : kochSubdivideApex (kochBaseV0, kochBaseV1) = -kochBaseV2 := by
          apply Complex.ext
          · dsimp [kochSubdivideApex, kochBaseV0, kochBaseV1, kochBaseV2]; simp
            ring_nf; rw [hsq3_sq]; ring
          · dsimp [kochSubdivideApex, kochBaseV0, kochBaseV1, kochBaseV2]; simp; ring
        rw [ha]; exact hhex_neg_v2
    · refine ⟨⟨4, ?_⟩, hhex_v1, hhex_v2, ?_⟩
      · rw [h4]; apply Complex.ext
        · dsimp [kochBaseV1, kochBaseV2, hexBaseDir]; simp; ring
        · dsimp [kochBaseV1, kochBaseV2, hexBaseDir]; simp; ring_nf; rw [hsq3_3]; ring
      · have ha : kochSubdivideApex (kochBaseV1, kochBaseV2) = -kochBaseV0 := by
          apply Complex.ext
          · dsimp [kochSubdivideApex, kochBaseV0, kochBaseV1, kochBaseV2]; simp
            ring_nf; rw [hsq3_sq]; ring
          · dsimp [kochSubdivideApex, kochBaseV0, kochBaseV1, kochBaseV2]; simp; ring
        rw [ha]; exact hhex_neg_v0
    · refine ⟨⟨0, ?_⟩, hhex_v2, hhex_v0, ?_⟩
      · apply Complex.ext
        · dsimp [kochBaseV2, kochBaseV0, hexBaseDir]; simp; ring_nf; rw [hsq3_sq]; ring
        · dsimp [kochBaseV2, kochBaseV0, hexBaseDir]; simp; ring
      · have ha : kochSubdivideApex (kochBaseV2, kochBaseV0) = -kochBaseV1 := by
          apply Complex.ext
          · dsimp [kochSubdivideApex, kochBaseV0, kochBaseV1, kochBaseV2]; simp
            ring_nf; rw [hsq3_sq]; ring
          · dsimp [kochSubdivideApex, kochBaseV0, kochBaseV1, kochBaseV2]; simp; ring
        rw [ha]; exact hhex_neg_v1
  | succ L ih =>
    intro c hc
    rw [kochEdges, List.mem_flatMap] at hc
    obtain ⟨e, he, hce⟩ := hc
    obtain ⟨⟨k, hdir⟩, hp, hq, ha⟩ := ih e he
    let w : ℂ := hexOmegaInv ^ k
    have hrot_hex : ∀ z : ℂ, inKochHex (w * z) ↔ inKochHex z := fun z =>
      inKochHex_mul_omegaInv_pow k z
    have hw_mul : w * hexOmega ^ k = 1 := by
      dsimp [w]; rw [← mul_pow, mul_comm hexOmegaInv hexOmega, hexOmega_mul_inv, one_pow]
    have hrot_dir : (w * e.2) - (w * e.1) = (Real.sqrt 3 * (1 / 3 : ℝ) ^ L) • hexBaseDir := by
      calc (w * e.2) - (w * e.1) = w * (e.2 - e.1) := by ring
        _ = w * ((Real.sqrt 3 * (1 / 3 : ℝ) ^ L) • (hexBaseDir * hexOmega ^ k)) := by rw [hdir]
        _ = (Real.sqrt 3 * (1 / 3 : ℝ) ^ L) • (hexBaseDir * (w * hexOmega ^ k)) := by
              simp only [Complex.real_smul]; ring
        _ = (Real.sqrt 3 * (1 / 3 : ℝ) ^ L) • hexBaseDir := by rw [hw_mul, mul_one]
    have ha_rot : inKochHex (kochSubdivideApex (w * e.1, w * e.2)) := by
      rw [kochSubdivideApex_mul]; exact (hrot_hex _).mpr ha
    have hce_rot : (w * c.1, w * c.2) ∈ kochSubdivideEdge (w * e.1, w * e.2) := by
      simp only [kochSubdivideEdge_def, List.mem_cons, List.not_mem_nil, or_false] at hce ⊢
      rcases hce with rfl | rfl | rfl | rfl
      · left; exact congrArg (Prod.mk (w * e.1)) (by simp only [Complex.real_smul]; ring)
      · right; left; refine Prod.ext ?_ ?_
        · dsimp only; simp only [Complex.real_smul]; ring
        · exact (kochSubdivideApex_mul w e.1 e.2).symm
      · right; right; left; refine Prod.ext ?_ ?_
        · exact (kochSubdivideApex_mul w e.1 e.2).symm
        · dsimp only; simp only [Complex.real_smul]; ring
      · right; right; right
        exact congrArg (fun x => (x, w * e.2)) (by simp only [Complex.real_smul]; ring)
    obtain ⟨⟨j, hdir_c⟩, hc1, hc2, hca⟩ :=
      kochHex_subdivide_unit hrot_dir ((hrot_hex e.1).mpr hp)
        ((hrot_hex e.2).mpr hq) ha_rot (w * c.1, w * c.2) hce_rot
    have hwinv : hexOmega ^ k * w = 1 := by rw [mul_comm, hw_mul]
    refine ⟨⟨k + j, ?_⟩, (hrot_hex c.1).mp hc1, (hrot_hex c.2).mp hc2, ?_⟩
    · calc c.2 - c.1 = (hexOmega ^ k * w) * (c.2 - c.1) := by rw [hwinv, one_mul]
        _ = hexOmega ^ k * ((w * c.2) - (w * c.1)) := by ring
        _ = hexOmega ^ k *
              (((Real.sqrt 3 * (1 / 3 : ℝ) ^ L) / 3) • (hexBaseDir * hexOmega ^ j)) := by
              rw [hdir_c]
        _ = (Real.sqrt 3 * (1 / 3 : ℝ) ^ (L + 1)) • (hexBaseDir * hexOmega ^ (k + j)) := by
              simp only [Complex.real_smul, pow_succ, pow_add]; push_cast; ring
    · rw [← hrot_hex (kochSubdivideApex c), ← kochSubdivideApex_mul]
      exact hca

private lemma kochEdge_geom_invariant (L : ℕ) :
    ∀ e ∈ kochEdges L,
      ‖e.1‖ ≤ 1 ∧ ‖e.2‖ ≤ 1 ∧ ‖e.2 - e.1‖ = Real.sqrt 3 / (3 : ℝ) ^ L ∧ e.1 ≠ e.2 := by
  have hnorm_base : ‖hexBaseDir‖ = 1 := by
    have hsq : ‖hexBaseDir‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [hexBaseDir]
      ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [norm_nonneg hexBaseDir]
  intro e he
  obtain ⟨⟨k, hdir⟩, he1, he2, _⟩ := kochEdge_hex_invariant L e he
  have hlen : ‖e.2 - e.1‖ = Real.sqrt 3 / (3 : ℝ) ^ L := by
    rw [hdir, norm_smul, Real.norm_of_nonneg (by positivity), norm_mul, hnorm_base, one_mul,
      norm_pow, norm_hexOmega, one_pow, mul_one, one_div, inv_pow, div_eq_mul_inv]
  have hlen_pos : 0 < Real.sqrt 3 / (3 : ℝ) ^ L := by positivity
  refine ⟨norm_le_one_of_inKochHex he1, norm_le_one_of_inKochHex he2, hlen, ?_⟩
  intro h
  rw [h, sub_self, norm_zero] at hlen
  linarith

private lemma list_pairwise_imp_mem {α : Type*} {R R' : α → α → Prop} :
    ∀ {l : List α}, l.Pairwise R → (∀ x ∈ l, ∀ y ∈ l, R x y → R' x y) → l.Pairwise R'
  | [], _, _ => List.Pairwise.nil
  | _ :: _, hpair, himp => by
    rw [List.pairwise_cons] at hpair ⊢
    exact ⟨fun y hy ↦ himp _ List.mem_cons_self y (List.mem_cons_of_mem _ hy) (hpair.1 y hy),
      list_pairwise_imp_mem hpair.2 fun x hx y hy hxy ↦
        himp x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy⟩

private lemma koch_disjoint_invariant (L : ℕ) :
    (∀ e ∈ kochEdges L, Disjoint (kochDomain L) (kochCapSet e)) ∧
    (kochEdges L).Pairwise (fun e₁ e₂ ↦ Disjoint (kochCapSet e₁) (kochCapSet e₂)) := by
  induction L with
  | zero => exact kochEdges_base_disjoint
  | succ L ih =>
    obtain ⟨ih_dom, ih_pair⟩ := ih
    have hsub_props : ∀ e ∈ kochEdges L,
        (∀ c ∈ kochSubdivideEdge e, kochCapSet c ⊆ kochCapSet e) ∧
        (∀ c ∈ kochSubdivideEdge e,
          Disjoint (triangleSet (kochSpawnTriangle e).1 (kochSpawnTriangle e).2.1
            (kochSpawnTriangle e).2.2) (kochCapSet c)) ∧
        (kochSubdivideEdge e).Pairwise (fun c₁ c₂ ↦ Disjoint (kochCapSet c₁) (kochCapSet c₂)) :=
      fun e he ↦ kochSubdivideEdge_caps_subset_and_disjoint (kochEdge_geom_invariant L e he).2.2.2
    refine ⟨?_, ?_⟩
    · intro c hc
      rw [kochEdges, List.mem_flatMap] at hc
      obtain ⟨e, he, hce⟩ := hc
      obtain ⟨hsub_e, hdisj_sp_e, _⟩ := hsub_props e he
      rw [kochDomain, Set.disjoint_union_left]
      refine ⟨(ih_dom e he).mono_right (hsub_e c hce), ?_⟩
      rw [Set.disjoint_iUnion_left]
      intro t
      rw [Set.disjoint_iUnion_left]
      intro ht
      rw [kochStageTriangles, List.mem_map] at ht
      obtain ⟨e', he', rfl⟩ := ht
      by_cases hee' : e = e'
      · subst hee'; exact hdisj_sp_e c hce
      · have hpair_ee' : Disjoint (kochCapSet e') (kochCapSet e) := by
          rcases List.pairwise_iff_getElem.mp ih_pair with hp
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he'
          rcases lt_trichotomy i j with hij | rfl | hji
          · exact (hp i j hi hj hij).symm
          · exact absurd rfl hee'
          · exact hp j i hj hi hji
        exact hpair_ee'.mono (spawnTriangle_subset_cap e') (hsub_e c hce)
    · rw [kochEdges, List.pairwise_flatMap]
      refine ⟨fun e he ↦ (hsub_props e he).2.2, ?_⟩
      refine list_pairwise_imp_mem ih_pair ?_
      intro e₁ he₁ e₂ he₂ hdisj c₁ hc₁ c₂ hc₂
      exact hdisj.mono ((hsub_props e₁ he₁).1 c₁ hc₁) ((hsub_props e₂ he₂).1 c₂ hc₂)

private lemma kochStageTriangles_pairwise_disjoint (L : ℕ) :
    (kochStageTriangles (L + 1)).Pairwise (fun t₁ t₂ ↦
      Disjoint (triangleSet t₁.1 t₁.2.1 t₁.2.2) (triangleSet t₂.1 t₂.2.1 t₂.2.2)) := by
  rw [kochStageTriangles, List.pairwise_map]
  refine (koch_disjoint_invariant L).2.imp ?_
  intro e₁ e₂ hdisj
  exact hdisj.mono (spawnTriangle_subset_cap e₁) (spawnTriangle_subset_cap e₂)

private lemma kochDomain_disjoint_stageTriangles (L : ℕ) :
    Disjoint (kochDomain L)
      (⋃ t ∈ kochStageTriangles (L + 1), triangleSet t.1 t.2.1 t.2.2) := by
  rw [Set.disjoint_iUnion_right]
  intro t
  rw [Set.disjoint_iUnion_right]
  intro ht
  rw [kochStageTriangles, List.mem_map] at ht
  obtain ⟨e, he, rfl⟩ := ht
  exact ((koch_disjoint_invariant L).1 e he).mono_right (spawnTriangle_subset_cap e)

private lemma cross2D_kochSpawnTriangle {L : ℕ} {e : ℂ × ℂ}
    (h : ‖e.2 - e.1‖ = Real.sqrt 3 / (3 : ℝ) ^ L) :
    cross2D ((kochSpawnTriangle e).2.1 - (kochSpawnTriangle e).1)
      ((kochSpawnTriangle e).2.2 - (kochSpawnTriangle e).1) =
      (3 * Real.sqrt 3 / 2) / (9 : ℝ) ^ (L + 1) := by
  set d : ℂ := e.2 - e.1
  have he₁ : (kochSpawnTriangle e).2.1 - (kochSpawnTriangle e).1 =
      (1 / 6 : ℝ) • d - (Real.sqrt 3 / 6 : ℝ) • (Complex.I * d) := by
    dsimp [kochSpawnTriangle, kochSubdivideApex, d]
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  have he₂ : (kochSpawnTriangle e).2.2 - (kochSpawnTriangle e).1 = (1 / 3 : ℝ) • d := by
    dsimp [kochSpawnTriangle, d]
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  rw [he₁, he₂]
  have hcross : cross2D ((1 / 6 : ℝ) • d - (Real.sqrt 3 / 6 : ℝ) • (Complex.I * d))
      ((1 / 3 : ℝ) • d) = (Real.sqrt 3 / 18) * ‖d‖ ^ 2 := by
    simp only [cross2D_apply, Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hcross, h]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpow9 : ((3 : ℝ) ^ L) ^ 2 = (9 : ℝ) ^ L := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  calc (Real.sqrt 3 / 18) * (Real.sqrt 3 / (3 : ℝ) ^ L) ^ 2
      = (Real.sqrt 3 * Real.sqrt 3 ^ 2) / (18 * ((3 : ℝ) ^ L) ^ 2) := by ring
    _ = (3 * Real.sqrt 3) / (18 * (9 : ℝ) ^ L) := by rw [hsq3, hpow9]; ring
    _ = (3 * Real.sqrt 3 / 2) / (9 : ℝ) ^ (L + 1) := by rw [pow_succ]; ring

private lemma volume_real_biUnion_triangles :
    ∀ ts : List (ℂ × ℂ × ℂ),
      ts.Pairwise (fun t₁ t₂ ↦
        Disjoint (triangleSet t₁.1 t₁.2.1 t₁.2.2) (triangleSet t₂.1 t₂.2.1 t₂.2.2)) →
      volume.real (⋃ t ∈ ts, triangleSet t.1 t.2.1 t.2.2) =
        (ts.map fun t ↦ volume.real (triangleSet t.1 t.2.1 t.2.2)).sum
  | [], _ => by simp
  | t :: rest, hpair => by
    rw [List.pairwise_cons] at hpair
    have hbi : (⋃ s ∈ t :: rest, triangleSet s.1 s.2.1 s.2.2) =
        triangleSet t.1 t.2.1 t.2.2 ∪ ⋃ s ∈ rest, triangleSet s.1 s.2.1 s.2.2 := by
      ext z; simp
    have hdisj : Disjoint (triangleSet t.1 t.2.1 t.2.2)
        (⋃ s ∈ rest, triangleSet s.1 s.2.1 s.2.2) := by
      rw [Set.disjoint_iUnion_right]
      intro s
      rw [Set.disjoint_iUnion_right]
      intro hs
      exact hpair.1 s hs
    have hrest_eq : (⋃ s ∈ rest, triangleSet s.1 s.2.1 s.2.2) =
        ⋃ s ∈ rest.toFinset, triangleSet s.1 s.2.1 s.2.2 := by
      ext z; simp
    have hmeas_rest : MeasurableSet (⋃ s ∈ rest, triangleSet s.1 s.2.1 s.2.2) := by
      rw [hrest_eq]
      exact Finset.measurableSet_biUnion rest.toFinset fun s _ ↦ measurableSet_triangleSet _ _ _
    have hfin_rest : volume (⋃ s ∈ rest, triangleSet s.1 s.2.1 s.2.2) ≠ ⊤ := by
      rw [hrest_eq]
      refine ne_top_of_le_ne_top ?_
        (measure_biUnion_finset_le rest.toFinset fun s ↦ triangleSet s.1 s.2.1 s.2.2)
      rw [ENNReal.sum_ne_top]
      intro s _; exact measure_triangleSet_ne_top _ _ _
    rw [hbi, MeasureTheory.measureReal_union hdisj hmeas_rest
      (measure_triangleSet_ne_top _ _ _) hfin_rest,
      volume_real_biUnion_triangles rest hpair.2, List.map_cons, List.sum_cons]

/-- Every level $\Omega_L$ is strictly contained in the open unit disc `Metric.ball 0 1` ($R = 1$).
-/
theorem kochDomain_sub_ball (L : ℕ) : kochDomain L ⊆ Metric.ball 0 1 := by
  induction L with
  | zero =>
    intro z hz
    rw [kochDomain, mem_triangleSet_iff] at hz
    rcases hz with ⟨u, v, hu, hv, huv, rfl⟩
    rw [Metric.mem_ball, dist_zero_right]
    have hw : 0 < 1 - u - v := by linarith
    have hsq : ‖kochBaseV0 + u • (kochBaseV1 - kochBaseV0) +
        v • (kochBaseV2 - kochBaseV0)‖ ^ 2 < 1 := by
      rw [← Complex.normSq_eq_norm_sq]
      simp only [kochBaseV0, kochBaseV1, kochBaseV2, Complex.normSq_apply, Complex.add_re,
        Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
        zero_mul, sub_zero, add_zero, zero_add]
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
      have hid : (1 + u * (-(1 / 2) - 1) + v * (-(1 / 2) - 1)) *
            (1 + u * (-(1 / 2) - 1) + v * (-(1 / 2) - 1)) +
          (u * (Real.sqrt 3 / 2) + v * -(Real.sqrt 3 / 2)) *
            (u * (Real.sqrt 3 / 2) + v * -(Real.sqrt 3 / 2)) =
          1 - 3 * (u * (1 - u - v) + v * (1 - u - v) + u * v) +
            ((u - v) ^ 2 / 4) * (Real.sqrt 3 ^ 2 - 3) := by ring
      rw [hid, hsq3]
      nlinarith
    nlinarith [norm_nonneg (kochBaseV0 + u • (kochBaseV1 - kochBaseV0) +
      v • (kochBaseV2 - kochBaseV0))]
  | succ L ih =>
    rw [kochDomain]
    refine union_subset ih ?_
    intro z hz
    simp only [mem_iUnion] at hz
    obtain ⟨t, ht, hzt⟩ := hz
    rw [kochStageTriangles, List.mem_map] at ht
    obtain ⟨e, he, rfl⟩ := ht
    obtain ⟨h1, h2, hlen, hne⟩ := kochEdge_geom_invariant L e he
    have hp1_lt : (kochSpawnTriangle e).1 ∈ Metric.ball 0 1 := by
      rw [Metric.mem_ball, dist_zero_right]
      have hp1_eq : (kochSpawnTriangle e).1 = (2 / 3 : ℝ) • e.1 + (1 / 3 : ℝ) • e.2 := by
        dsimp [kochSpawnTriangle]
        simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
        ring
      have hpar : ‖(2 / 3 : ℝ) • e.1 + (1 / 3 : ℝ) • e.2‖ ^ 2 =
          (2 / 3 : ℝ) * ‖e.1‖ ^ 2 + (1 / 3 : ℝ) * ‖e.2‖ ^ 2 -
            (2 / 9 : ℝ) * ‖e.2 - e.1‖ ^ 2 := by
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
          Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      have hd_pos : 0 < ‖e.2 - e.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
      have h1sq : ‖e.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg e.1]
      have h2sq : ‖e.2‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg e.2]
      have hsq_lt : ‖(kochSpawnTriangle e).1‖ ^ 2 < 1 := by
        rw [hp1_eq, hpar]; nlinarith
      nlinarith [norm_nonneg (kochSpawnTriangle e).1]
    have ha_le : ‖(kochSpawnTriangle e).2.1 - 0‖ ≤ 1 := by
      rw [sub_zero]
      have hmem : ((kochSpawnTriangle e).1, (kochSpawnTriangle e).2.1) ∈
          kochSubdivideEdge e := by
        simp [kochSubdivideEdge_def, kochSpawnTriangle_def]
      exact (kochEdge_geom_invariant (L + 1) _
        (by rw [kochEdges, List.mem_flatMap]; exact ⟨e, he, hmem⟩)).2.1
    have hp2_le : ‖(kochSpawnTriangle e).2.2 - 0‖ ≤ 1 := by
      rw [sub_zero]
      have hmem : ((kochSpawnTriangle e).2.2, e.2) ∈ kochSubdivideEdge e := by
        simp [kochSubdivideEdge_def, kochSpawnTriangle_def]
      exact (kochEdge_geom_invariant (L + 1) _
        (by rw [kochEdges, List.mem_flatMap]; exact ⟨e, he, hmem⟩)).1
    exact triangleSet_sub_ball_of_le hp1_lt ha_le hp2_le hzt

/-- The fractal limit domain $\Omega_\infty$ lies inside `Metric.ball 0 1` ($R = 1$). -/
theorem kochLimit_sub_ball : kochLimit ⊆ Metric.ball 0 1 :=
  iUnion_subset kochDomain_sub_ball

/-- Finite Lebesgue measure of $\Omega_L$. -/
theorem measure_kochDomain_ne_top (L : ℕ) : volume (kochDomain L) ≠ ⊤ :=
  ((measure_mono (kochDomain_sub_ball L)).trans_lt
    (by simp [Complex.volume_ball])).ne

/-- Finite Lebesgue measure of $\Omega_\infty$. -/
theorem measure_kochLimit_ne_top : volume kochLimit ≠ ⊤ :=
  ((measure_mono kochLimit_sub_ball).trans_lt
    (by simp [Complex.volume_ball])).ne

/-- Exact area `3√3 / 4` of the base equilateral triangle $\Omega_0$. -/
theorem volume_real_kochDomain_zero :
    volume.real (kochDomain 0) = 3 * Real.sqrt 3 / 4 := by
  rw [kochDomain, volume_real_triangleSet, cross2D_kochBase,
    abs_of_pos (by positivity)]
  ring

/-- **Exact area of the level-$L$ Koch snowflake**:
$\mathrm{Area}(\Omega_L) = \frac{6\sqrt{3}}{5} - \frac{9\sqrt{3}}{20}(4/9)^L$. -/
theorem volume_real_kochDomain (L : ℕ) :
    volume.real (kochDomain L) =
      6 * Real.sqrt 3 / 5 - (9 * Real.sqrt 3 / 20) * (4 / 9 : ℝ) ^ L := by
  induction L with
  | zero =>
    rw [volume_real_kochDomain_zero, pow_zero, mul_one]
    ring
  | succ L ih =>
    have hstage_eq : (⋃ t ∈ kochStageTriangles (L + 1), triangleSet t.1 t.2.1 t.2.2) =
        ⋃ t ∈ (kochStageTriangles (L + 1)).toFinset, triangleSet t.1 t.2.1 t.2.2 := by
      ext z; simp
    have hmeas_stage : MeasurableSet
        (⋃ t ∈ kochStageTriangles (L + 1), triangleSet t.1 t.2.1 t.2.2) := by
      rw [hstage_eq]
      exact Finset.measurableSet_biUnion (kochStageTriangles (L + 1)).toFinset
        fun t _ ↦ measurableSet_triangleSet _ _ _
    have hfin_stage : volume
        (⋃ t ∈ kochStageTriangles (L + 1), triangleSet t.1 t.2.1 t.2.2) ≠ ⊤ := by
      rw [hstage_eq]
      refine ne_top_of_le_ne_top ?_
        (measure_biUnion_finset_le (kochStageTriangles (L + 1)).toFinset
          fun t ↦ triangleSet t.1 t.2.1 t.2.2)
      rw [ENNReal.sum_ne_top]
      intro t _; exact measure_triangleSet_ne_top _ _ _
    rw [kochDomain, MeasureTheory.measureReal_union (kochDomain_disjoint_stageTriangles L)
      hmeas_stage (measure_kochDomain_ne_top L) hfin_stage,
      volume_real_biUnion_triangles _ (kochStageTriangles_pairwise_disjoint L), ih]
    have hmap : ((kochStageTriangles (L + 1)).map
        fun t ↦ volume.real (triangleSet t.1 t.2.1 t.2.2)) =
        List.replicate (3 * 4 ^ L) ((3 * Real.sqrt 3 / 4) / (9 : ℝ) ^ (L + 1)) := by
      apply List.ext_getElem
      · simp only [kochStageTriangles, List.length_map, List.length_replicate]
        exact kochEdgeCount_eq L
      · intro i hi1 hi2
        rw [List.getElem_map, List.getElem_replicate]
        simp only [kochStageTriangles, List.getElem_map] at hi1 ⊢
        rw [volume_real_triangleSet,
          cross2D_kochSpawnTriangle (kochEdge_geom_invariant L _ (List.getElem_mem _)).2.2.1,
          abs_of_pos (by positivity)]
        ring
    rw [hmap, List.sum_replicate, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
      Nat.cast_ofNat, pow_succ (4 / 9 : ℝ), pow_succ (9 : ℝ), div_pow]
    ring

/-- **Exact area of the limit fractal Koch snowflake**:
$\mathrm{Area}(\Omega_\infty) = \frac{6\sqrt{3}}{5}$. -/
theorem volume_real_kochLimit : volume.real kochLimit = 6 * Real.sqrt 3 / 5 := by
  have htend_enn : Tendsto (fun L : ℕ ↦ volume (kochDomain L)) atTop (𝓝 (volume kochLimit)) :=
    MeasureTheory.tendsto_measure_iUnion_atTop kochDomain_mono
  have htend_real : Tendsto (fun L : ℕ ↦ volume.real (kochDomain L)) atTop
      (𝓝 (volume.real kochLimit)) :=
    (ENNReal.continuousAt_toReal measure_kochLimit_ne_top).tendsto.comp htend_enn
  have hpow : Tendsto (fun L : ℕ ↦ (4 / 9 : ℝ) ^ L) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have htend_formula : Tendsto
      (fun L : ℕ ↦ 6 * Real.sqrt 3 / 5 - (9 * Real.sqrt 3 / 20) * (4 / 9 : ℝ) ^ L)
      atTop (𝓝 (6 * Real.sqrt 3 / 5)) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hpow)
  simp_rw [volume_real_kochDomain] at htend_real
  exact tendsto_nhds_unique htend_real htend_formula

/-- **Exact symmetric-difference remainder area**:
$\mathrm{Area}(\Omega_\infty \setminus \Omega_L) = \frac{9\sqrt{3}}{20}(4/9)^L$. -/
theorem volume_real_kochLimit_sdiff (L : ℕ) :
    volume.real (kochLimit \ kochDomain L) = (9 * Real.sqrt 3 / 20) * (4 / 9 : ℝ) ^ L := by
  have hsub : kochDomain L ⊆ kochLimit := subset_iUnion kochDomain L
  have hunion : kochDomain L ∪ (kochLimit \ kochDomain L) = kochLimit :=
    Set.union_sdiff_cancel hsub
  have hfin_sdiff : volume (kochLimit \ kochDomain L) ≠ ⊤ :=
    ne_top_of_le_ne_top measure_kochLimit_ne_top (measure_mono Set.sdiff_subset)
  have hadd : volume.real kochLimit =
      volume.real (kochDomain L) + volume.real (kochLimit \ kochDomain L) := by
    nth_rw 1 [← hunion]
    exact MeasureTheory.measureReal_union disjoint_sdiff_self_right
      (measurableSet_kochLimit.diff (measurableSet_kochDomain L))
      (measure_kochDomain_ne_top L) hfin_sdiff
  linarith [volume_real_kochLimit, volume_real_kochDomain L]

/-- **Uniform Fresnel diffraction error bound for the Koch snowflake hierarchy**: for any
`lam ≠ 0`, `z ≠ 0`, level `L : ℕ`, and target point `w : ℂ`,
$$\left|\uap_{\Omega_\infty}(w) - \uap_{\Omega_L}(w)\right|
  \le \frac{9\sqrt{3}}{20 |\lambda z|} \left(\frac{4}{9}\right)^L.$$ -/
theorem norm_fresnelPotential_kochLimit_sub_le {lam z : ℝ} (hlam : lam ≠ 0) (hz : z ≠ 0)
    (L : ℕ) (w : ℂ) :
    ‖fresnelPotential lam z kochLimit w - fresnelPotential lam z (kochDomain L) w‖ ≤
      ((9 * Real.sqrt 3 / 20) / |lam * z|) * (4 / 9 : ℝ) ^ L := by
  have hκ : lam * z ≠ 0 := mul_ne_zero hlam hz
  have hsub : kochDomain L ⊆ kochLimit := subset_iUnion kochDomain L
  have hunion : kochDomain L ∪ (kochLimit \ kochDomain L) = kochLimit :=
    Set.union_sdiff_cancel hsub
  have hint_lim : IntegrableOn (fresnelKernel lam z w) kochLimit :=
    integrableOn_fresnelKernel lam z measure_kochLimit_ne_top w
  have hint_dom : IntegrableOn (fresnelKernel lam z w) (kochDomain L) :=
    hint_lim.mono_set hsub
  have hint_sdiff : IntegrableOn (fresnelKernel lam z w) (kochLimit \ kochDomain L) :=
    hint_lim.mono_set Set.sdiff_subset
  have hsplit : (∫ ζ in kochLimit, fresnelKernel lam z w ζ) =
      (∫ ζ in kochDomain L, fresnelKernel lam z w ζ) +
        (∫ ζ in kochLimit \ kochDomain L, fresnelKernel lam z w ζ) := by
    nth_rw 1 [← hunion]
    exact MeasureTheory.setIntegral_union disjoint_sdiff_self_right
      (measurableSet_kochLimit.diff (measurableSet_kochDomain L)) hint_dom hint_sdiff
  have hpot_diff : fresnelPotential lam z kochLimit w - fresnelPotential lam z (kochDomain L) w =
      fresnelPotential lam z (kochLimit \ kochDomain L) w := by
    simp only [fresnelPotential_apply, hsplit]
    ring
  rw [hpot_diff]
  calc ‖fresnelPotential lam z (kochLimit \ kochDomain L) w‖
      ≤ volume.real (kochLimit \ kochDomain L) / |lam * z| :=
        norm_fresnelPotential_le lam z w
    _ = ((9 * Real.sqrt 3 / 20) * (4 / 9 : ℝ) ^ L) / |lam * z| := by
        rw [volume_real_kochLimit_sdiff]
    _ = ((9 * Real.sqrt 3 / 20) / |lam * z|) * (4 / 9 : ℝ) ^ L :=
        mul_div_right_comm _ _ _

/-- **Richardson extrapolation factor `4 / 5` for $(4/9)^L$ error scaling** (`paper_resub.tex`,
Section 3.3): if $u_L = u_\infty - c (4/9)^L$, then the remaining error at level $L + 1$ satisfies
$u_\infty - u_{L+1} = \frac{4}{5}(u_{L+1} - u_L)$. -/
theorem richardson_koch_ratio {u_inf c : ℝ} {u : ℕ → ℝ}
    (hu : ∀ L : ℕ, u L = u_inf - c * (4 / 9 : ℝ) ^ L) (L : ℕ) :
    u_inf - u (L + 1) = (4 / 5 : ℝ) * (u (L + 1) - u L) := by
  rw [hu (L + 1), hu L, pow_succ]
  ring

/-- Complex-valued Richardson extrapolation factor `4 / 5` for $(4/9)^L$ error scaling. -/
theorem richardson_koch_ratio_complex {u_inf c : ℂ} {u : ℕ → ℂ}
    (hu : ∀ L : ℕ, u L = u_inf - c * ((4 / 9 : ℝ) : ℂ) ^ L) (L : ℕ) :
    u_inf - u (L + 1) = ((4 / 5 : ℝ) : ℂ) * (u (L + 1) - u L) := by
  rw [hu (L + 1), hu L, pow_succ]
  push_cast
  ring

end Papers.arxiv_2010_05978
