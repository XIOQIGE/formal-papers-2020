module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Timsit, "Moduli of Legendrian
   foliations and quadratic differentials in the Heisenberg group", arXiv:2012.02694,
   https://arxiv.org/abs/2012.02694, DOI: https://doi.org/10.2140/pjm.2021.314.233. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_02694.SphericalCROperators
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions

/-!
# Global Spherical CR Operators (`D'_2`, `D''_2`, `B_2`) and Half-Translation Flattening

Formalization of the global Section 1.1 spherical CR differential operators and
the spherical half-translation flattening theorem from Robin Timsit,
*Moduli of Legendrian foliations and quadratic differentials in the Heisenberg group*
(`arXiv:2012.02694`, `main.tex` lines 198–229):

1. **Well-defined global operators**: `sphericalD2Prime`,
   `sphericalD2DoublePrime`, and `sphericalB2` defined on global CR quadratic differentials via
   chartwise Heisenberg lifts on a `SphericalCRAtlas`, chart-overlap invariance
   (`sphericalChartD2Prime_eq_of_mem_source`, `_DoublePrime`, `_B2`), kernel characterizations, and
   regularity of chart components.
2. **Global half-translation flattening**: `exists_spherical_flattening_of_ker`
   (local CR chart `φ` around any nonvanishing point in `ker D'_2 ∩ ker D''_2 ∩ ker B_2` with
   `q = φ^* [dz²]_ω`), `spherical_flattening_overlap_leftSignTrans` (overlap transitions are left
   sign-translations `heisenbergLeftSignTrans q₀ ε`, repairing the right-translation sign in
   `main.tex:228`), and `spherical_prop105_nonvacuity` on `(CRHeisenberg 1, sphericalCRAtlas ω)`.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2012_02694

open Bundle Complex CRManifold Filter Function MeasureTheory Metric Set TauCeti Topology
open scoped ComplexConjugate ContDiff Manifold TensorProduct

local notation:max "Euclid3" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Global Spherical CR Differential Operators -/

section SphericalGlobalOperators

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ Euclid3 H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M] {k k' m : ℕ∞ω} {ι : Type*}

private lemma pd_left_inv_loc {E₁ H₁ M₁ E₂ H₂ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
    {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}
    [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    {n : ℕ∞ω} (φ : PartialDiffeomorph I₁ I₂ M₁ M₂ n) {x : M₁} (hx : x ∈ φ.source) :
    φ.symm (φ x) = x := by
  rw [PartialDiffeomorph.symm_toPartialEquiv]; exact φ.left_inv hx

private lemma pd_right_inv_loc {E₁ H₁ M₁ E₂ H₂ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
    {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}
    [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    {n : ℕ∞ω} (φ : PartialDiffeomorph I₁ I₂ M₁ M₂ n) {p : M₂} (hp : p ∈ φ.target) :
    φ (φ.symm p) = p := by
  rw [PartialDiffeomorph.symm_toPartialEquiv]; exact φ.right_inv hp

lemma crDistMapLe (A : SphericalCRAtlas I M k ι) (hk' : 1 ≤ k') (hkk' : k' + 1 ≤ k) {i : ι}
    {x : M} (hx : x ∈ (A.chart i).source) :
    ((A.inducedCRStructure hk' hkk').dist x).map
        ((mfderiv I (𝓡 3) (A.chart i) x).toLinearMap.baseChange ℂ) ≤
      CRHeisenberg.standardCRStructure.dist (A.chart i x) := by
  have h := (A.map_inducedCRStructure_dist hk' hkk' i hx).le
  rwa [complexMfderiv_def] at h

/-- Chartwise expression of `D'_2 q` at `x ∈ (A.chart i).source`. -/
def sphericalChartD2Prime (A : SphericalCRAtlas I M k ι) (hk' : 1 ≤ k') (hkk' : k' + 1 ≤ k)
    (hmk' : m ≤ k') (q : CRQuadraticDifferential I M (A.inducedCRStructure hk' hkk') m)
    (i : ι) (x : M) (hx : x ∈ (A.chart i).source) :
    ((lambda10Fiber ((A.inducedCRStructure hk' hkk').dist x) ⊗[ℂ]
        lambda10Fiber ((A.inducedCRStructure hk' hkk').dist x)) ⊗[ℂ]
      lambda10Fiber ((A.inducedCRStructure hk' hkk').dist x)) ⊗[ℂ]
    wedge20Fiber ((A.inducedCRStructure hk' hkk').dist x) :=
  let c := sphericalQDCocycleEquiv A hk' hkk' hmk' q
  let p := A.chart i x
  let L := mfderiv I (𝓡 3) (A.chart i) x
  let hmap := crDistMapLe A hk' hkk' hx
  let dz := lambda10Pullback L hmap (heisenbergDZClass p)
  heisenbergD2Prime (c.toFun i) p •
    (((dz ⊗ₜ[ℂ] dz) ⊗ₜ[ℂ] dz) ⊗ₜ[ℂ] wedge20Pullback L hmap (heisenbergOmegaDZ p))

/-- Chartwise expression of `D''_2 q` at `x ∈ (A.chart i).source`. -/
def sphericalChartD2DoublePrime (A : SphericalCRAtlas I M k ι) (hk' : 1 ≤ k')
    (hkk' : k' + 1 ≤ k) (hmk' : m ≤ k')
    (q : CRQuadraticDifferential I M (A.inducedCRStructure hk' hkk') m)
    (i : ι) (x : M) (hx : x ∈ (A.chart i).source) :
    ((lambda10Fiber ((A.inducedCRStructure hk' hkk').dist x) ⊗[ℂ]
        lambda10Fiber ((A.inducedCRStructure hk' hkk').dist x)) ⊗[ℂ]
      lambda10Fiber ((A.inducedCRStructure hk' hkk').dist x)) ⊗[ℂ]
    wedge11Fiber ((A.inducedCRStructure hk' hkk').dist x) :=
  let c := sphericalQDCocycleEquiv A hk' hkk' hmk' q
  let p := A.chart i x
  let L := mfderiv I (𝓡 3) (A.chart i) x
  let hmap := crDistMapLe A hk' hkk' hx
  let dz := lambda10Pullback L hmap (heisenbergDZClass p)
  heisenbergD2DoublePrime (c.toFun i) p •
    (((dz ⊗ₜ[ℂ] dz) ⊗ₜ[ℂ] dz) ⊗ₜ[ℂ] wedge11Pullback L hmap (heisenbergOmegaDZBar p))

/-- Chartwise expression of `B_2 q` at `x ∈ (A.chart i).source`. -/
def sphericalChartB2 (A : SphericalCRAtlas I M k ι) (hk' : 1 ≤ k') (hkk' : k' + 1 ≤ k)
    (hmk' : m ≤ k') (q : CRQuadraticDifferential I M (A.inducedCRStructure hk' hkk') m)
    (i : ι) (x : M) (hx : x ∈ (A.chart i).source) :
    wedge11Fiber ((A.inducedCRStructure hk' hkk').dist x) ⊗[ℂ]
      contactAnnihilatorSubmodule ((A.inducedCRStructure hk' hkk').dist x) :=
  let c := sphericalQDCocycleEquiv A hk' hkk' hmk' q
  let p := A.chart i x
  let L := mfderiv I (𝓡 3) (A.chart i) x
  let hmap := crDistMapLe A hk' hkk' hx
  heisenbergB2 (c.toFun i) p •
    (wedge11Pullback L hmap (heisenbergOmegaDZBar p) ⊗ₜ[ℂ]
      contactAnnihilatorPullback L hmap (heisenbergOmegaAnnihilator p))

private lemma tmul_smul_left {A B : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] (a : ℂ) (x : A) (y : B) :
    (a • x) ⊗ₜ[ℂ] y = a • (x ⊗ₜ[ℂ] y) :=
  LinearMap.congr_fun ((TensorProduct.mk ℂ A B).map_smul a x) y

private lemma tmul_smul_right {A B : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] (b : ℂ) (x : A) (y : B) :
    x ⊗ₜ[ℂ] (b • y) = b • (x ⊗ₜ[ℂ] y) :=
  (TensorProduct.mk ℂ A B x).map_smul b y

private lemma smul_tensor2_fast {A B : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] (a b : ℂ) (x : A) (y : B) :
    (a • x) ⊗ₜ[ℂ] (b • y) = (a * b) • (x ⊗ₜ[ℂ] y) :=
  (tmul_smul_left a x (b • y)).trans ((congrArg (a • ·) (tmul_smul_right b x y)).trans
    ((smul_smul a b (x ⊗ₜ[ℂ] y)).trans (mul_comm a b ▸ rfl)))

private lemma smul_tensor4_fast {A B : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] (c d : ℂ) (x : A) (y : B) :
    (((c • x) ⊗ₜ[ℂ] (c • x)) ⊗ₜ[ℂ] (c • x)) ⊗ₜ[ℂ] (d • y) =
      (c ^ 3 * d) • (((x ⊗ₜ[ℂ] x) ⊗ₜ[ℂ] x) ⊗ₜ[ℂ] y) := by
  have h2 : (c • x) ⊗ₜ[ℂ] (c • x) = (c * c) • (x ⊗ₜ[ℂ] x) := smul_tensor2_fast c c x x
  have h3 : ((c • x) ⊗ₜ[ℂ] (c • x)) ⊗ₜ[ℂ] (c • x) =
      ((c * c) * c) • ((x ⊗ₜ[ℂ] x) ⊗ₜ[ℂ] x) :=
    (congrArg (· ⊗ₜ[ℂ] (c • x)) h2).trans (smul_tensor2_fast (c * c) c _ x)
  have h4 : (((c • x) ⊗ₜ[ℂ] (c • x)) ⊗ₜ[ℂ] (c • x)) ⊗ₜ[ℂ] (d • y) =
      (((c * c) * c) * d) • (((x ⊗ₜ[ℂ] x) ⊗ₜ[ℂ] x) ⊗ₜ[ℂ] y) :=
    (congrArg (· ⊗ₜ[ℂ] (d • y)) h3).trans (smul_tensor2_fast ((c * c) * c) d _ y)
  exact h4.trans (by congr 1; ring)

private lemma smul_tensor2_sq {A : Type*} [AddCommGroup A] [Module ℂ A] (c : ℂ) (x : A) :
    (c • x) ⊗ₜ[ℂ] (c • x) = (c ^ 2) • (x ⊗ₜ[ℂ] x) :=
  (smul_tensor2_fast c c x x).trans (congrArg (· • (x ⊗ₜ[ℂ] x)) (sq c).symm)

private lemma zero_smul_tensor2_fast {A B : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] {c : ℂ} (hc : c = 0) (x : A) (y : B) :
    c • (x ⊗ₜ[ℂ] y) = 0 := by
  subst hc
  have hy : (0 : ℂ) • y = 0 := by
    have h : (0 : ℂ) • y + (0 : ℂ) • y = (0 : ℂ) • y + 0 := by
      rw [← add_smul, zero_add, add_zero]
    exact add_left_cancel h
  have htz : x ⊗ₜ[ℂ] (0 : B) = 0 := by simp
  exact ((tmul_smul_right 0 x y).symm.trans (congrArg (x ⊗ₜ[ℂ] ·) hy)).trans htz

private lemma zero_smul_tensor4_fast {A B : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] {c : ℂ} (hc : c = 0) (x : A) (y : B) :
    c • (((x ⊗ₜ[ℂ] x) ⊗ₜ[ℂ] x) ⊗ₜ[ℂ] y) = 0 := by
  subst hc
  have hx : (0 : ℂ) • x = 0 := by
    have h : (0 : ℂ) • x + (0 : ℂ) • x = (0 : ℂ) • x + 0 := by
      rw [← add_smul, zero_add, add_zero]
    exact add_left_cancel h
  have h1 := smul_tensor4_fast (0 : ℂ) (1 : ℂ) x y
  have hpow : (0 : ℂ) ^ 3 * 1 = 0 := by norm_num
  rw [one_smul, hx, hpow, TensorProduct.zero_tmul, TensorProduct.zero_tmul,
    TensorProduct.zero_tmul] at h1
  exact h1.symm

private lemma chart_overlap_setup (A : SphericalCRAtlas I M k ι) {k' : ℕ∞ω}
    (hkk' : k' + 1 ≤ k) (hmk' : m ≤ k') (hm2 : 2 ≤ m) {i j : ι} {x : M}
    (hxi : x ∈ (A.chart i).source) (hxj : x ∈ (A.chart j).source) :
    let g := A.chart j ∘ (A.chart i).symm
    let O := (A.chart i).symm ⁻¹' (A.chart j).source ∩ (A.chart i).target
    let p_i := A.chart i x
    IsOpen O ∧ p_i ∈ O ∧ MapsTo g O (A.chart j).target ∧
      CRHeisenberg.IsAnalyticCRMapOn O g ∧ ContMDiffOn (𝓡 3) (𝓡 3) 3 g O ∧
      A.chart j x = g p_i ∧
      (mfderiv I (𝓡 3) (A.chart j) x : TangentSpace I x →L[ℝ] Euclid3) =
        (mfderiv (𝓡 3) (𝓡 3) g p_i).comp (mfderiv I (𝓡 3) (A.chart i) x) ∧
      (CRHeisenberg.standardCRStructure.dist p_i).map
          ((mfderiv (𝓡 3) (𝓡 3) g p_i).toLinearMap.baseChange ℂ) ≤
        CRHeisenberg.standardCRStructure.dist (g p_i) := by
  have hk3 : (3 : ℕ∞ω) ≤ k :=
    (le_trans (by norm_num : (3 : ℕ∞ω) ≤ 2 + 1)
      (add_le_add (hm2.trans hmk') le_rfl)).trans hkk'
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk3
  let g := A.chart j ∘ (A.chart i).symm
  let O := (A.chart i).symm ⁻¹' (A.chart j).source ∩ (A.chart i).target
  let p_i := A.chart i x
  have hp_i : p_i ∈ O :=
    ⟨by rw [Set.mem_preimage, pd_left_inv_loc (A.chart i) hxi]; exact hxj,
      (A.chart i).map_source hxi⟩
  let tr := (A.chart i).symm.trans (A.chart j)
  have htr_src : tr.source = O := by
    rw [PartialDiffeomorph.trans_source, inter_comm]
    rfl
  have hg3 : ContMDiffOn (𝓡 3) (𝓡 3) 3 g O := by
    rw [← htr_src]
    exact (tr.contMDiffOn.of_le hk3).congr fun _ _ ↦ rfl
  have hg_d : MDifferentiableAt (𝓡 3) (𝓡 3) g p_i :=
    ((hg3.contMDiffAt ((A.isOpen_overlap i j).mem_nhds hp_i)).of_le (by norm_num)).mdifferentiableAt
      one_ne_zero
  have hev : A.chart j =ᶠ[𝓝 x] g ∘ A.chart i :=
    eventually_of_mem ((A.chart i).open_source.mem_nhds hxi) fun y hy ↦
      (congrArg (A.chart j) (pd_left_inv_loc (A.chart i) hy)).symm
  have hmf : (mfderiv I (𝓡 3) (A.chart j) x : TangentSpace I x →L[ℝ] Euclid3) =
      (mfderiv (𝓡 3) (𝓡 3) g p_i).comp (mfderiv I (𝓡 3) (A.chart i) x) :=
    hev.mfderiv_eq.trans (mfderiv_comp x hg_d ((A.chart i).mdifferentiableAt hk0 hxi))
  have hmap_g : (CRHeisenberg.standardCRStructure.dist p_i).map
      ((mfderiv (𝓡 3) (𝓡 3) g p_i).toLinearMap.baseChange ℂ) ≤
        CRHeisenberg.standardCRStructure.dist (g p_i) := by
    have hcr := (isCRMapOn_iff.mp ((CRHeisenberg.isCRMapOn_standardCRStructure_iff
      (A.isOpen_overlap i j)).mpr (A.transition_cr i j))).2 p_i hp_i
    rwa [complexMfderiv_def] at hcr
  exact ⟨A.isOpen_overlap i j, hp_i, fun _ hp ↦ (A.chart j).map_source hp.1,
    A.transition_cr i j, hg3, (congrArg (A.chart j) (pd_left_inv_loc (A.chart i) hxi)).symm,
    hmf, hmap_g⟩

private lemma chartD2Prime_overlap_core {W : Type*} [AddCommGroup W] [Module ℝ W]
    [TopologicalSpace W] {V : Submodule ℂ (ℂ ⊗[ℝ] W)} {O U_j : Set (CRHeisenberg 1)}
    (hO : IsOpen O) (hU_j : IsOpen U_j) {g : CRHeisenberg 1 → CRHeisenberg 1}
    (hg_cr : CRHeisenberg.IsAnalyticCRMapOn O g) (hg3 : ContMDiffOn (𝓡 3) (𝓡 3) 3 g O)
    {q_i q_j : CRHeisenberg 1 → ℂ} (hq_j : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) 2 q_j U_j)
    {p_i p_j : CRHeisenberg 1} (hp_j : p_j = g p_i) (hp_i : p_i ∈ O) (hmaps : MapsTo g O U_j)
    (hq_ev : q_i =ᶠ[𝓝 p_i] heisenbergQDPullback g q_j)
    {L_i : W →L[ℝ] TangentSpace (𝓡 3) p_i} {L_j : W →L[ℝ] TangentSpace (𝓡 3) p_j}
    (hL : (L_j : W →L[ℝ] Euclid3) = (mfderiv (𝓡 3) (𝓡 3) g p_i).comp L_i)
    (hmap_i : V.map (L_i.toLinearMap.baseChange ℂ) ≤ CRHeisenberg.standardCRStructure.dist p_i)
    (hmap_j : V.map (L_j.toLinearMap.baseChange ℂ) ≤ CRHeisenberg.standardCRStructure.dist p_j)
    (hmap_g : (CRHeisenberg.standardCRStructure.dist p_i).map
      ((mfderiv (𝓡 3) (𝓡 3) g p_i).toLinearMap.baseChange ℂ) ≤
        CRHeisenberg.standardCRStructure.dist (g p_i)) :
    let dz_i := lambda10Pullback L_i hmap_i (heisenbergDZClass p_i)
    let dz_j := lambda10Pullback L_j hmap_j (heisenbergDZClass p_j)
    heisenbergD2Prime q_i p_i •
        (((dz_i ⊗ₜ[ℂ] dz_i) ⊗ₜ[ℂ] dz_i) ⊗ₜ[ℂ]
          wedge20Pullback L_i hmap_i (heisenbergOmegaDZ p_i)) =
      heisenbergD2Prime q_j p_j •
        (((dz_j ⊗ₜ[ℂ] dz_j) ⊗ₜ[ℂ] dz_j) ⊗ₜ[ℂ]
          wedge20Pullback L_j hmap_j (heisenbergOmegaDZ p_j)) := by
  subst hp_j
  have hL' : L_j = (mfderiv (𝓡 3) (𝓡 3) g p_i).comp L_i := hL
  subst hL'
  set ψ := CRHeisenberg.crZ1 (CRHeisenberg.zCoord ∘ g) p_i
  have hdz_eq : lambda10Pullback ((mfderiv (𝓡 3) (𝓡 3) g p_i).comp L_i) hmap_j
      (heisenbergDZClass (g p_i)) =
      ψ • lambda10Pullback L_i hmap_i (heisenbergDZClass p_i) := by
    rw [lambda10Pullback_comp hmap_i hmap_g hmap_j,
      lambda10Pullback_heisenbergDZClass hO hg_cr hp_i hmap_g, map_smul]
  have hw20_eq : wedge20Pullback ((mfderiv (𝓡 3) (𝓡 3) g p_i).comp L_i) hmap_j
      (heisenbergOmegaDZ (g p_i)) =
      (ψ ^ 2 * star ψ) • wedge20Pullback L_i hmap_i (heisenbergOmegaDZ p_i) := by
    rw [wedge20Pullback_comp hmap_i hmap_g hmap_j,
      wedge20Pullback_heisenbergOmegaDZ hO hg_cr (hg3.of_le (by norm_num)) hp_i hmap_g, map_smul]
  have hD : heisenbergD2Prime q_i p_i = ψ ^ 5 * star ψ * heisenbergD2Prime q_j (g p_i) := by
    rw [heisenbergD2Prime_congr_nhds hq_ev]
    exact heisenbergD2Prime_pullback hO hU_j hmaps hg_cr hg3 hq_j hp_i
  dsimp only
  set dz_i := lambda10Pullback L_i hmap_i (heisenbergDZClass p_i)
  set w_i := wedge20Pullback L_i hmap_i (heisenbergOmegaDZ p_i)
  have h1 : heisenbergD2Prime q_j (g p_i) •
        (((lambda10Pullback ((mfderiv (𝓡 3) (𝓡 3) g p_i).comp L_i) hmap_j
            (heisenbergDZClass (g p_i)) ⊗ₜ[ℂ]
          lambda10Pullback ((mfderiv (𝓡 3) (𝓡 3) g p_i).comp L_i) hmap_j
            (heisenbergDZClass (g p_i))) ⊗ₜ[ℂ]
          lambda10Pullback ((mfderiv (𝓡 3) (𝓡 3) g p_i).comp L_i) hmap_j
            (heisenbergDZClass (g p_i))) ⊗ₜ[ℂ]
          wedge20Pullback ((mfderiv (𝓡 3) (𝓡 3) g p_i).comp L_i) hmap_j
            (heisenbergOmegaDZ (g p_i))) =
      heisenbergD2Prime q_j (g p_i) •
        ((((ψ • dz_i) ⊗ₜ[ℂ] (ψ • dz_i)) ⊗ₜ[ℂ] (ψ • dz_i)) ⊗ₜ[ℂ]
          ((ψ ^ 2 * star ψ) • w_i)) :=
    congrArg (heisenbergD2Prime q_j (g p_i) • ·) (by rw [hdz_eq, hw20_eq])
  have h2 := smul_tensor4_fast ψ (ψ ^ 2 * star ψ) dz_i w_i
  have h3 : heisenbergD2Prime q_j (g p_i) •
        ((ψ ^ 3 * (ψ ^ 2 * star ψ)) • (((dz_i ⊗ₜ[ℂ] dz_i) ⊗ₜ[ℂ] dz_i) ⊗ₜ[ℂ] w_i)) =
      (heisenbergD2Prime q_j (g p_i) * (ψ ^ 3 * (ψ ^ 2 * star ψ))) •
        (((dz_i ⊗ₜ[ℂ] dz_i) ⊗ₜ[ℂ] dz_i) ⊗ₜ[ℂ] w_i) :=
    smul_smul _ _ _
  have h4 : heisenbergD2Prime q_i p_i =
      heisenbergD2Prime q_j (g p_i) * (ψ ^ 3 * (ψ ^ 2 * star ψ)) := by
    rw [hD]; ring
  exact ((congrArg (· • _) h4).trans h3.symm).trans
    ((congrArg (heisenbergD2Prime q_j (g p_i) • ·) h2.symm).trans h1.symm)

private lemma chartD2DoublePrime_overlap_core {W : Type*} [AddCommGroup W] [Module ℝ W]
    [TopologicalSpace W] {V : Submodule ℂ (ℂ ⊗[ℝ] W)} {O U_j : Set (CRHeisenberg 1)}
    (hO : IsOpen O) (hU_j : IsOpen U_j) {g : CRHeisenberg 1 → CRHeisenberg 1}
    (hg_cr : CRHeisenberg.IsAnalyticCRMapOn O g) (hg3 : ContMDiffOn (𝓡 3) (𝓡 3) 3 g O)
    {q_i q_j : CRHeisenberg 1 → ℂ} (hq_j : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) 2 q_j U_j)
    {p_i p_j : CRHeisenberg 1} (hp_j : p_j = g p_i) (hp_i : p_i ∈ O) (hmaps : MapsTo g O U_j)
    (hq_ev : q_i =ᶠ[𝓝 p_i] heisenbergQDPullback g q_j)
    {L_i : W →L[ℝ] TangentSpace (𝓡 3) p_i} {L_j : W →L[ℝ] TangentSpace (𝓡 3) p_j}
    (hL : (L_j : W →L[ℝ] Euclid3) = (mfderiv (𝓡 3) (𝓡 3) g p_i).comp L_i)
    (hmap_i : V.map (L_i.toLinearMap.baseChange ℂ) ≤ CRHeisenberg.standardCRStructure.dist p_i)
    (hmap_j : V.map (L_j.toLinearMap.baseChange ℂ) ≤ CRHeisenberg.standardCRStructure.dist p_j)
    (hmap_g : (CRHeisenberg.standardCRStructure.dist p_i).map
      ((mfderiv (𝓡 3) (𝓡 3) g p_i).toLinearMap.baseChange ℂ) ≤
        CRHeisenberg.standardCRStructure.dist (g p_i)) :
    let dz_i := lambda10Pullback L_i hmap_i (heisenbergDZClass p_i)
    let dz_j := lambda10Pullback L_j hmap_j (heisenbergDZClass p_j)
    heisenbergD2DoublePrime q_i p_i •
        (((dz_i ⊗ₜ[ℂ] dz_i) ⊗ₜ[ℂ] dz_i) ⊗ₜ[ℂ]
          wedge11Pullback L_i hmap_i (heisenbergOmegaDZBar p_i)) =
      heisenbergD2DoublePrime q_j p_j •
        (((dz_j ⊗ₜ[ℂ] dz_j) ⊗ₜ[ℂ] dz_j) ⊗ₜ[ℂ]
          wedge11Pullback L_j hmap_j (heisenbergOmegaDZBar p_j)) := by
  subst hp_j
  have hL' : L_j = (mfderiv (𝓡 3) (𝓡 3) g p_i).comp L_i := hL
  subst hL'
  set ψ := CRHeisenberg.crZ1 (CRHeisenberg.zCoord ∘ g) p_i
  have hdz_eq : lambda10Pullback ((mfderiv (𝓡 3) (𝓡 3) g p_i).comp L_i) hmap_j
      (heisenbergDZClass (g p_i)) =
      ψ • lambda10Pullback L_i hmap_i (heisenbergDZClass p_i) := by
    rw [lambda10Pullback_comp hmap_i hmap_g hmap_j,
      lambda10Pullback_heisenbergDZClass hO hg_cr hp_i hmap_g, map_smul]
  have hw11_eq : wedge11Pullback ((mfderiv (𝓡 3) (𝓡 3) g p_i).comp L_i) hmap_j
      (heisenbergOmegaDZBar (g p_i)) =
      (ψ * star ψ ^ 2) • wedge11Pullback L_i hmap_i (heisenbergOmegaDZBar p_i) := by
    rw [wedge11Pullback_comp hmap_i hmap_g hmap_j,
      wedge11Pullback_heisenbergOmegaDZBar hO hg_cr (hg3.of_le (by norm_num)) hp_i hmap_g, map_smul]
  have hD : heisenbergD2DoublePrime q_i p_i =
      ψ ^ 4 * star ψ ^ 2 * heisenbergD2DoublePrime q_j (g p_i) := by
    rw [heisenbergD2DoublePrime_congr_nhds hq_ev]
    exact heisenbergD2DoublePrime_pullback hO hU_j hmaps hg_cr hg3 hq_j hp_i
  dsimp only
  set dz_i := lambda10Pullback L_i hmap_i (heisenbergDZClass p_i)
  set w_i := wedge11Pullback L_i hmap_i (heisenbergOmegaDZBar p_i)
  have h1 : heisenbergD2DoublePrime q_j (g p_i) •
        (((lambda10Pullback ((mfderiv (𝓡 3) (𝓡 3) g p_i).comp L_i) hmap_j
            (heisenbergDZClass (g p_i)) ⊗ₜ[ℂ]
          lambda10Pullback ((mfderiv (𝓡 3) (𝓡 3) g p_i).comp L_i) hmap_j
            (heisenbergDZClass (g p_i))) ⊗ₜ[ℂ]
          lambda10Pullback ((mfderiv (𝓡 3) (𝓡 3) g p_i).comp L_i) hmap_j
            (heisenbergDZClass (g p_i))) ⊗ₜ[ℂ]
          wedge11Pullback ((mfderiv (𝓡 3) (𝓡 3) g p_i).comp L_i) hmap_j
            (heisenbergOmegaDZBar (g p_i))) =
      heisenbergD2DoublePrime q_j (g p_i) •
        ((((ψ • dz_i) ⊗ₜ[ℂ] (ψ • dz_i)) ⊗ₜ[ℂ] (ψ • dz_i)) ⊗ₜ[ℂ]
          ((ψ * star ψ ^ 2) • w_i)) :=
    congrArg (heisenbergD2DoublePrime q_j (g p_i) • ·) (by rw [hdz_eq, hw11_eq])
  have h2 := smul_tensor4_fast ψ (ψ * star ψ ^ 2) dz_i w_i
  have h3 : heisenbergD2DoublePrime q_j (g p_i) •
        ((ψ ^ 3 * (ψ * star ψ ^ 2)) • (((dz_i ⊗ₜ[ℂ] dz_i) ⊗ₜ[ℂ] dz_i) ⊗ₜ[ℂ] w_i)) =
      (heisenbergD2DoublePrime q_j (g p_i) * (ψ ^ 3 * (ψ * star ψ ^ 2))) •
        (((dz_i ⊗ₜ[ℂ] dz_i) ⊗ₜ[ℂ] dz_i) ⊗ₜ[ℂ] w_i) :=
    smul_smul _ _ _
  have h4 : heisenbergD2DoublePrime q_i p_i =
      heisenbergD2DoublePrime q_j (g p_i) * (ψ ^ 3 * (ψ * star ψ ^ 2)) := by
    rw [hD]; ring
  exact ((congrArg (· • _) h4).trans h3.symm).trans
    ((congrArg (heisenbergD2DoublePrime q_j (g p_i) • ·) h2.symm).trans h1.symm)

private lemma chartB2_overlap_core {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    {V : Submodule ℂ (ℂ ⊗[ℝ] W)} {O U_j : Set (CRHeisenberg 1)} (hO : IsOpen O)
    (hU_j : IsOpen U_j) {g : CRHeisenberg 1 → CRHeisenberg 1}
    (hg_cr : CRHeisenberg.IsAnalyticCRMapOn O g) (hg3 : ContMDiffOn (𝓡 3) (𝓡 3) 3 g O)
    {q_i q_j : CRHeisenberg 1 → ℂ} (hq_j : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) 2 q_j U_j)
    {p_i p_j : CRHeisenberg 1} (hp_j : p_j = g p_i) (hp_i : p_i ∈ O) (hmaps : MapsTo g O U_j)
    (hq_ev : q_i =ᶠ[𝓝 p_i] heisenbergQDPullback g q_j)
    {L_i : W →L[ℝ] TangentSpace (𝓡 3) p_i} {L_j : W →L[ℝ] TangentSpace (𝓡 3) p_j}
    (hL : (L_j : W →L[ℝ] Euclid3) = (mfderiv (𝓡 3) (𝓡 3) g p_i).comp L_i)
    (hmap_i : V.map (L_i.toLinearMap.baseChange ℂ) ≤ CRHeisenberg.standardCRStructure.dist p_i)
    (hmap_j : V.map (L_j.toLinearMap.baseChange ℂ) ≤ CRHeisenberg.standardCRStructure.dist p_j)
    (hmap_g : (CRHeisenberg.standardCRStructure.dist p_i).map
      ((mfderiv (𝓡 3) (𝓡 3) g p_i).toLinearMap.baseChange ℂ) ≤
        CRHeisenberg.standardCRStructure.dist (g p_i)) :
    heisenbergB2 q_i p_i •
        (wedge11Pullback L_i hmap_i (heisenbergOmegaDZBar p_i) ⊗ₜ[ℂ]
          contactAnnihilatorPullback L_i hmap_i (heisenbergOmegaAnnihilator p_i)) =
      heisenbergB2 q_j p_j •
        (wedge11Pullback L_j hmap_j (heisenbergOmegaDZBar p_j) ⊗ₜ[ℂ]
          contactAnnihilatorPullback L_j hmap_j (heisenbergOmegaAnnihilator p_j)) := by
  subst hp_j
  have hL' : L_j = (mfderiv (𝓡 3) (𝓡 3) g p_i).comp L_i := hL
  subst hL'
  set ψ := CRHeisenberg.crZ1 (CRHeisenberg.zCoord ∘ g) p_i
  have hw11_eq : wedge11Pullback ((mfderiv (𝓡 3) (𝓡 3) g p_i).comp L_i) hmap_j
      (heisenbergOmegaDZBar (g p_i)) =
      (ψ * star ψ ^ 2) • wedge11Pullback L_i hmap_i (heisenbergOmegaDZBar p_i) := by
    rw [wedge11Pullback_comp hmap_i hmap_g hmap_j,
      wedge11Pullback_heisenbergOmegaDZBar hO hg_cr (hg3.of_le (by norm_num)) hp_i hmap_g, map_smul]
  have hann_eq : contactAnnihilatorPullback ((mfderiv (𝓡 3) (𝓡 3) g p_i).comp L_i) hmap_j
      (heisenbergOmegaAnnihilator (g p_i)) =
      ((‖ψ‖ ^ 2 : ℝ) : ℂ) •
        contactAnnihilatorPullback L_i hmap_i (heisenbergOmegaAnnihilator p_i) := by
    rw [contactAnnihilatorPullback_comp hmap_i hmap_g hmap_j,
      contactAnnihilatorPullback_heisenbergOmegaAnnihilator hO hg_cr (hg3.of_le (by norm_num)) hp_i
        hmap_g, map_smul]
  have hB : heisenbergB2 q_i p_i =
      (‖ψ‖ ^ 4 : ℂ) * star ψ * heisenbergB2 q_j (g p_i) := by
    rw [heisenbergB2_congr_nhds hq_ev]
    exact heisenbergB2_pullback hO hU_j hmaps hg_cr hg3 hq_j hp_i
  have hnorm : ((‖ψ‖ ^ 2 : ℝ) : ℂ) = ψ * star ψ := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hnorm4 : (‖ψ‖ ^ 4 : ℂ) = (ψ * star ψ) ^ 2 := by
    rw [show (‖ψ‖ ^ 4 : ℂ) = (((‖ψ‖ ^ 2 : ℝ) : ℂ)) ^ 2 by push_cast; ring, hnorm]
  set w_i := wedge11Pullback L_i hmap_i (heisenbergOmegaDZBar p_i)
  set a_i := contactAnnihilatorPullback L_i hmap_i (heisenbergOmegaAnnihilator p_i)
  have h1 : heisenbergB2 q_j (g p_i) •
        (wedge11Pullback ((mfderiv (𝓡 3) (𝓡 3) g p_i).comp L_i) hmap_j
            (heisenbergOmegaDZBar (g p_i)) ⊗ₜ[ℂ]
          contactAnnihilatorPullback ((mfderiv (𝓡 3) (𝓡 3) g p_i).comp L_i) hmap_j
            (heisenbergOmegaAnnihilator (g p_i))) =
      heisenbergB2 q_j (g p_i) •
        (((ψ * star ψ ^ 2) • w_i) ⊗ₜ[ℂ] (((‖ψ‖ ^ 2 : ℝ) : ℂ) • a_i)) :=
    congrArg (heisenbergB2 q_j (g p_i) • ·) (by rw [hw11_eq, hann_eq])
  have h2 := smul_tensor2_fast (ψ * star ψ ^ 2) ((‖ψ‖ ^ 2 : ℝ) : ℂ) w_i a_i
  have h3 : heisenbergB2 q_j (g p_i) •
        (((ψ * star ψ ^ 2) * ((‖ψ‖ ^ 2 : ℝ) : ℂ)) • (w_i ⊗ₜ[ℂ] a_i)) =
      (heisenbergB2 q_j (g p_i) * ((ψ * star ψ ^ 2) * ((‖ψ‖ ^ 2 : ℝ) : ℂ))) •
        (w_i ⊗ₜ[ℂ] a_i) :=
    smul_smul _ _ _
  have h4 : heisenbergB2 q_i p_i =
      heisenbergB2 q_j (g p_i) * ((ψ * star ψ ^ 2) * ((‖ψ‖ ^ 2 : ℝ) : ℂ)) := by
    rw [hB, hnorm, hnorm4]; ring
  exact ((congrArg (· • _) h4).trans h3.symm).trans
    ((congrArg (heisenbergB2 q_j (g p_i) • ·) h2.symm).trans h1.symm)

private lemma cocycle_eventuallyEq (A : SphericalCRAtlas I M k ι) (hk' : 1 ≤ k')
    (hkk' : k' + 1 ≤ k) (hmk' : m ≤ k')
    (q : CRQuadraticDifferential I M (A.inducedCRStructure hk' hkk') m) {i j : ι}
    {p_i : CRHeisenberg 1}
    (hp_i : p_i ∈ (A.chart i).symm ⁻¹' (A.chart j).source ∩ (A.chart i).target) :
    let c := sphericalQDCocycleEquiv A hk' hkk' hmk' q
    c.toFun i =ᶠ[𝓝 p_i] heisenbergQDPullback (A.chart j ∘ (A.chart i).symm) (c.toFun j) :=
  eventually_of_mem ((A.isOpen_overlap i j).mem_nhds hp_i) fun r hr ↦
    (sphericalQDCocycleEquiv A hk' hkk' hmk' q).cocycle i j r hr

/-- **Chart-overlap invariance of `sphericalChartD2Prime`**. -/
theorem sphericalChartD2Prime_eq_of_mem_source (A : SphericalCRAtlas I M k ι) (hk' : 1 ≤ k')
    (hkk' : k' + 1 ≤ k) (hmk' : m ≤ k') (hm2 : 2 ≤ m)
    (q : CRQuadraticDifferential I M (A.inducedCRStructure hk' hkk') m) {i j : ι} {x : M}
    (hxi : x ∈ (A.chart i).source) (hxj : x ∈ (A.chart j).source) :
    sphericalChartD2Prime A hk' hkk' hmk' q i x hxi =
      sphericalChartD2Prime A hk' hkk' hmk' q j x hxj := by
  obtain ⟨hO, hp_i, hmaps, hg_cr, hg3, hgp, hmf, hmap_g⟩ :=
    chart_overlap_setup A hkk' hmk' hm2 hxi hxj
  exact chartD2Prime_overlap_core hO (A.chart j).open_target hg_cr hg3
    ((sphericalQDCocycleEquiv A hk' hkk' hmk' q).contMDiffOn j |>.of_le hm2)
    hgp hp_i hmaps (cocycle_eventuallyEq A hk' hkk' hmk' q hp_i) hmf
    (crDistMapLe A hk' hkk' hxi) (crDistMapLe A hk' hkk' hxj) hmap_g

/-- **Chart-overlap invariance of `sphericalChartD2DoublePrime`**. -/
theorem sphericalChartD2DoublePrime_eq_of_mem_source (A : SphericalCRAtlas I M k ι) (hk' : 1 ≤ k')
    (hkk' : k' + 1 ≤ k) (hmk' : m ≤ k') (hm2 : 2 ≤ m)
    (q : CRQuadraticDifferential I M (A.inducedCRStructure hk' hkk') m) {i j : ι} {x : M}
    (hxi : x ∈ (A.chart i).source) (hxj : x ∈ (A.chart j).source) :
    sphericalChartD2DoublePrime A hk' hkk' hmk' q i x hxi =
      sphericalChartD2DoublePrime A hk' hkk' hmk' q j x hxj := by
  obtain ⟨hO, hp_i, hmaps, hg_cr, hg3, hgp, hmf, hmap_g⟩ :=
    chart_overlap_setup A hkk' hmk' hm2 hxi hxj
  exact chartD2DoublePrime_overlap_core hO (A.chart j).open_target hg_cr hg3
    ((sphericalQDCocycleEquiv A hk' hkk' hmk' q).contMDiffOn j |>.of_le hm2)
    hgp hp_i hmaps (cocycle_eventuallyEq A hk' hkk' hmk' q hp_i) hmf
    (crDistMapLe A hk' hkk' hxi) (crDistMapLe A hk' hkk' hxj) hmap_g

/-- **Chart-overlap invariance of `sphericalChartB2`**. -/
theorem sphericalChartB2_eq_of_mem_source (A : SphericalCRAtlas I M k ι) (hk' : 1 ≤ k')
    (hkk' : k' + 1 ≤ k) (hmk' : m ≤ k') (hm2 : 2 ≤ m)
    (q : CRQuadraticDifferential I M (A.inducedCRStructure hk' hkk') m) {i j : ι} {x : M}
    (hxi : x ∈ (A.chart i).source) (hxj : x ∈ (A.chart j).source) :
    sphericalChartB2 A hk' hkk' hmk' q i x hxi =
      sphericalChartB2 A hk' hkk' hmk' q j x hxj := by
  obtain ⟨hO, hp_i, hmaps, hg_cr, hg3, hgp, hmf, hmap_g⟩ :=
    chart_overlap_setup A hkk' hmk' hm2 hxi hxj
  exact chartB2_overlap_core hO (A.chart j).open_target hg_cr hg3
    ((sphericalQDCocycleEquiv A hk' hkk' hmk' q).contMDiffOn j |>.of_le hm2)
    hgp hp_i hmaps (cocycle_eventuallyEq A hk' hkk' hmk' q hp_i) hmf
    (crDistMapLe A hk' hkk' hxi) (crDistMapLe A hk' hkk' hxj) hmap_g

/-- **Global spherical operator `D'_2`**:
`Γ((∧^{1,0})^{⊗ 2}) → Γ((∧^{1,0})^{⊗ 3} ⊗ ∧^{2,0})`. -/
def sphericalD2Prime (A : SphericalCRAtlas I M k ι) (hk' : 1 ≤ k') (hkk' : k' + 1 ≤ k)
    (hmk' : m ≤ k') (q : CRQuadraticDifferential I M (A.inducedCRStructure hk' hkk') m)
    (x : M) :
    ((lambda10Fiber ((A.inducedCRStructure hk' hkk').dist x) ⊗[ℂ]
        lambda10Fiber ((A.inducedCRStructure hk' hkk').dist x)) ⊗[ℂ]
      lambda10Fiber ((A.inducedCRStructure hk' hkk').dist x)) ⊗[ℂ]
    wedge20Fiber ((A.inducedCRStructure hk' hkk').dist x) :=
  sphericalChartD2Prime A hk' hkk' hmk' q (A.exists_mem_source x).choose x
    (A.exists_mem_source x).choose_spec

/-- **Global spherical operator `D''_2`**:
`Γ((∧^{1,0})^{⊗ 2}) → Γ((∧^{1,0})^{⊗ 3} ⊗ ∧^{1,1})`. -/
def sphericalD2DoublePrime (A : SphericalCRAtlas I M k ι) (hk' : 1 ≤ k') (hkk' : k' + 1 ≤ k)
    (hmk' : m ≤ k') (q : CRQuadraticDifferential I M (A.inducedCRStructure hk' hkk') m)
    (x : M) :
    ((lambda10Fiber ((A.inducedCRStructure hk' hkk').dist x) ⊗[ℂ]
        lambda10Fiber ((A.inducedCRStructure hk' hkk').dist x)) ⊗[ℂ]
      lambda10Fiber ((A.inducedCRStructure hk' hkk').dist x)) ⊗[ℂ]
    wedge11Fiber ((A.inducedCRStructure hk' hkk').dist x) :=
  sphericalChartD2DoublePrime A hk' hkk' hmk' q (A.exists_mem_source x).choose x
    (A.exists_mem_source x).choose_spec

/-- **Global spherical operator `B_2`**:
`Γ((∧^{1,0})^{⊗ 2}) → Γ(∧^{1,1} ⊗ A)`. -/
def sphericalB2 (A : SphericalCRAtlas I M k ι) (hk' : 1 ≤ k') (hkk' : k' + 1 ≤ k)
    (hmk' : m ≤ k') (q : CRQuadraticDifferential I M (A.inducedCRStructure hk' hkk') m)
    (x : M) :
    wedge11Fiber ((A.inducedCRStructure hk' hkk').dist x) ⊗[ℂ]
      contactAnnihilatorSubmodule ((A.inducedCRStructure hk' hkk').dist x) :=
  sphericalChartB2 A hk' hkk' hmk' q (A.exists_mem_source x).choose x
    (A.exists_mem_source x).choose_spec

/-- Chart evaluation theorem for `sphericalD2Prime`: agrees with `sphericalChartD2Prime` on
every chart. -/
theorem sphericalD2Prime_eq_chart (A : SphericalCRAtlas I M k ι) (hk' : 1 ≤ k') (hkk' : k' + 1 ≤ k)
    (hmk' : m ≤ k') (hm2 : 2 ≤ m)
    (q : CRQuadraticDifferential I M (A.inducedCRStructure hk' hkk') m) {i : ι} {x : M}
    (hx : x ∈ (A.chart i).source) :
    sphericalD2Prime A hk' hkk' hmk' q x = sphericalChartD2Prime A hk' hkk' hmk' q i x hx :=
  sphericalChartD2Prime_eq_of_mem_source A hk' hkk' hmk' hm2 q
    (A.exists_mem_source x).choose_spec hx

/-- Chart evaluation theorem for `sphericalD2DoublePrime`: agrees with
`sphericalChartD2DoublePrime` on every chart. -/
theorem sphericalD2DoublePrime_eq_chart (A : SphericalCRAtlas I M k ι) (hk' : 1 ≤ k')
    (hkk' : k' + 1 ≤ k) (hmk' : m ≤ k') (hm2 : 2 ≤ m)
    (q : CRQuadraticDifferential I M (A.inducedCRStructure hk' hkk') m) {i : ι} {x : M}
    (hx : x ∈ (A.chart i).source) :
    sphericalD2DoublePrime A hk' hkk' hmk' q x =
      sphericalChartD2DoublePrime A hk' hkk' hmk' q i x hx :=
  sphericalChartD2DoublePrime_eq_of_mem_source A hk' hkk' hmk' hm2 q
    (A.exists_mem_source x).choose_spec hx

/-- Chart evaluation theorem for `sphericalB2`: agrees with `sphericalChartB2` on every chart. -/
theorem sphericalB2_eq_chart (A : SphericalCRAtlas I M k ι) (hk' : 1 ≤ k') (hkk' : k' + 1 ≤ k)
    (hmk' : m ≤ k') (hm2 : 2 ≤ m)
    (q : CRQuadraticDifferential I M (A.inducedCRStructure hk' hkk') m) {i : ι} {x : M}
    (hx : x ∈ (A.chart i).source) :
    sphericalB2 A hk' hkk' hmk' q x = sphericalChartB2 A hk' hkk' hmk' q i x hx :=
  sphericalChartB2_eq_of_mem_source A hk' hkk' hmk' hm2 q
    (A.exists_mem_source x).choose_spec hx

private def pairFunctional {M₁ M₂ : Type*} [AddCommMonoid M₁] [Module ℂ M₁]
    [AddCommMonoid M₂] [Module ℂ M₂] (f : M₁ →ₗ[ℂ] ℂ) (g : M₂ →ₗ[ℂ] ℂ) :
    M₁ ⊗[ℂ] M₂ →ₗ[ℂ] ℂ :=
  TensorProduct.lift
    { toFun := fun x ↦ f x • g
      map_add' := fun x₁ x₂ ↦ by ext y; simp [add_mul]
      map_smul' := fun c x ↦ by ext y; simp [smul_eq_mul, mul_assoc] }

@[simp] private lemma pairFunctional_tmul {M₁ M₂ : Type*} [AddCommMonoid M₁] [Module ℂ M₁]
    [AddCommMonoid M₂] [Module ℂ M₂] (f : M₁ →ₗ[ℂ] ℂ) (g : M₂ →ₗ[ℂ] ℂ) (x : M₁) (y : M₂) :
    pairFunctional f g (x ⊗ₜ[ℂ] y) = f x * g y := rfl

private lemma chart_dual_eval_one (A : SphericalCRAtlas I M k ι) (hk' : 1 ≤ k')
    (hkk' : k' + 1 ≤ k) {i : ι} {x : M} (hx : x ∈ (A.chart i).source) :
    let V := A.inducedCRStructure hk' hkk'
    let p := A.chart i x
    let L := mfderiv I (𝓡 3) (A.chart i) x
    let hmap := crDistMapLe A hk' hkk' hx
    (∃ zF : lambda10Fiber (V.dist x) →ₗ[ℂ] ℂ,
        zF (lambda10Pullback L hmap (heisenbergDZClass p)) = 1) ∧
      (∃ w20F : wedge20Fiber (V.dist x) →ₗ[ℂ] ℂ,
        w20F (wedge20Pullback L hmap (heisenbergOmegaDZ p)) = 1) ∧
      (∃ w11F : wedge11Fiber (V.dist x) →ₗ[ℂ] ℂ,
        w11F (wedge11Pullback L hmap (heisenbergOmegaDZBar p)) = 1) ∧
      (∃ annF : contactAnnihilatorSubmodule (V.dist x) →ₗ[ℂ] ℂ,
        annF (contactAnnihilatorPullback L hmap (heisenbergOmegaAnnihilator p)) = 1) := by
  have hk0 : k ≠ 0 := by rintro rfl; simp at hkk'
  let V := A.inducedCRStructure hk' hkk'
  let p := A.chart i x
  let L := mfderiv I (𝓡 3) (A.chart i) x
  let hmap := crDistMapLe A hk' hkk' hx
  have hinv := ((A.chart i).isLocalDiffeomorphAt I (𝓡 3) k hx).isInvertible_mfderiv hk0
  let vT := L.inverse (CRHeisenberg.vertTTangent p)
  let vX := L.inverse (CRHeisenberg.leftXTangent p)
  have hvT : L vT = CRHeisenberg.vertTTangent p := hinv.self_apply_inverse _
  have hvX : L vX = CRHeisenberg.leftXTangent p := hinv.self_apply_inverse _
  let zF : lambda10Fiber (V.dist x) →ₗ[ℂ] ℂ :=
    { toFun := fun α ↦ lambda10FiberEquivDual (V.disjoint_conj x) α
        ⟨sphericalChartFrame A i x, sphericalChartFrame_mem A hk' hkk' hx⟩
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  let w20F : wedge20Fiber (V.dist x) →ₗ[ℂ] ℂ :=
    { toFun := fun η ↦ η.1 ![vT, vX]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let w11F : wedge11Fiber (V.dist x) →ₗ[ℂ] ℂ :=
    { toFun := fun η ↦ η.1 ![vT, vX]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let annF : contactAnnihilatorSubmodule (V.dist x) →ₗ[ℂ] ℂ :=
    { toFun := fun α ↦ α.1 ((1 : ℂ) ⊗ₜ[ℝ] vT)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hz1 : zF (lambda10Pullback L hmap (heisenbergDZClass p)) = 1 := by
    dsimp only [zF, LinearMap.coe_mk, AddHom.coe_mk]
    rw [lambda10FiberEquivDual_lambda10Pullback (V.disjoint_conj x)
      (CRHeisenberg.standardCRStructure.disjoint_conj p) L hmap]
    have hcmf := complexMfderiv_sphericalChartFrame A hk0 hx
    rw [complexMfderiv_def] at hcmf
    have hsub : (⟨L.toLinearMap.baseChange ℂ (sphericalChartFrame A i x),
        hmap (Submodule.mem_map_of_mem (sphericalChartFrame_mem A hk' hkk' hx))⟩ :
        CRHeisenberg.standardCRStructure.dist p) =
        ⟨CRHeisenberg.standardCRGenerator p, standardCRGenerator_mem_standardCRStructure p⟩ :=
      Subtype.ext hcmf
    rw [hsub, lambda10FiberEquivDual_heisenbergDZClass]
  have hw20 : w20F (wedge20Pullback L hmap (heisenbergOmegaDZ p)) = 1 := by
    dsimp only [w20F, LinearMap.coe_mk, AddHom.coe_mk]
    rw [coe_wedge20Pullback_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      show (⇑L ∘ ![vT, vX]) = ![CRHeisenberg.vertTTangent p, CRHeisenberg.leftXTangent p] by
        ext j; fin_cases j <;> simp [hvT, hvX],
      heisenbergOmegaDZ_eval]
  have hw11 : w11F (wedge11Pullback L hmap (heisenbergOmegaDZBar p)) = 1 := by
    dsimp only [w11F, LinearMap.coe_mk, AddHom.coe_mk]
    rw [coe_wedge11Pullback_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      show (⇑L ∘ ![vT, vX]) = ![CRHeisenberg.vertTTangent p, CRHeisenberg.leftXTangent p] by
        ext j; fin_cases j <;> simp [hvT, hvX],
      heisenbergOmegaDZBar_eval]
  have hann : annF (contactAnnihilatorPullback L hmap (heisenbergOmegaAnnihilator p)) = 1 := by
    dsimp only [annF, LinearMap.coe_mk, AddHom.coe_mk]
    rw [coe_contactAnnihilatorPullback_apply, dualPullback_apply, LinearMap.baseChange_tmul,
      ContinuousLinearMap.coe_coe, hvT, heisenbergOmegaAnnihilator_vertTTangent]
  exact ⟨⟨zF, hz1⟩, ⟨w20F, hw20⟩, ⟨w11F, hw11⟩, ⟨annF, hann⟩⟩

/-- **Pointwise kernel equivalence for `sphericalD2Prime`**: vanishes at `x` iff the chart
representative vanishes under `heisenbergD2Prime` at `A.chart i x`. -/
theorem sphericalD2Prime_eq_zero_iff (A : SphericalCRAtlas I M k ι) (hk' : 1 ≤ k')
    (hkk' : k' + 1 ≤ k) (hmk' : m ≤ k') (hm2 : 2 ≤ m)
    (q : CRQuadraticDifferential I M (A.inducedCRStructure hk' hkk') m) {i : ι} {x : M}
    (hx : x ∈ (A.chart i).source) :
    sphericalD2Prime A hk' hkk' hmk' q x = 0 ↔
      heisenbergD2Prime ((sphericalQDCocycleEquiv A hk' hkk' hmk' q).toFun i)
        (A.chart i x) = 0 := by
  rw [sphericalD2Prime_eq_chart A hk' hkk' hmk' hm2 q hx]
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · obtain ⟨⟨zF, hz1⟩, ⟨w20F, hw20⟩, _, _⟩ := chart_dual_eval_one A hk' hkk' hx
    let Φ := pairFunctional (pairFunctional (pairFunctional zF zF) zF) w20F
    have hΦ := congrArg Φ h0
    simp only [sphericalChartD2Prime, map_smul, map_zero, Φ, pairFunctional_tmul, hz1, hw20,
      mul_one, smul_eq_mul] at hΦ
    exact hΦ
  · dsimp only [sphericalChartD2Prime]
    exact zero_smul_tensor4_fast h0
      (lambda10Pullback _ (crDistMapLe A hk' hkk' hx) (heisenbergDZClass _))
      (wedge20Pullback _ (crDistMapLe A hk' hkk' hx) (heisenbergOmegaDZ _))

/-- **Pointwise kernel equivalence for `sphericalD2DoublePrime`**: vanishes at `x` iff the chart
representative vanishes under `heisenbergD2DoublePrime` at `A.chart i x`. -/
theorem sphericalD2DoublePrime_eq_zero_iff (A : SphericalCRAtlas I M k ι) (hk' : 1 ≤ k')
    (hkk' : k' + 1 ≤ k) (hmk' : m ≤ k') (hm2 : 2 ≤ m)
    (q : CRQuadraticDifferential I M (A.inducedCRStructure hk' hkk') m) {i : ι} {x : M}
    (hx : x ∈ (A.chart i).source) :
    sphericalD2DoublePrime A hk' hkk' hmk' q x = 0 ↔
      heisenbergD2DoublePrime ((sphericalQDCocycleEquiv A hk' hkk' hmk' q).toFun i)
        (A.chart i x) = 0 := by
  rw [sphericalD2DoublePrime_eq_chart A hk' hkk' hmk' hm2 q hx]
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · obtain ⟨⟨zF, hz1⟩, _, ⟨w11F, hw11⟩, _⟩ := chart_dual_eval_one A hk' hkk' hx
    let Φ := pairFunctional (pairFunctional (pairFunctional zF zF) zF) w11F
    have hΦ := congrArg Φ h0
    simp only [sphericalChartD2DoublePrime, map_smul, map_zero, Φ, pairFunctional_tmul, hz1, hw11,
      mul_one, smul_eq_mul] at hΦ
    exact hΦ
  · dsimp only [sphericalChartD2DoublePrime]
    exact zero_smul_tensor4_fast h0
      (lambda10Pullback _ (crDistMapLe A hk' hkk' hx) (heisenbergDZClass _))
      (wedge11Pullback _ (crDistMapLe A hk' hkk' hx) (heisenbergOmegaDZBar _))

/-- **Pointwise kernel equivalence for `sphericalB2`**: vanishes at `x` iff the chart
representative vanishes under `heisenbergB2` at `A.chart i x`. -/
theorem sphericalB2_eq_zero_iff (A : SphericalCRAtlas I M k ι) (hk' : 1 ≤ k') (hkk' : k' + 1 ≤ k)
    (hmk' : m ≤ k') (hm2 : 2 ≤ m)
    (q : CRQuadraticDifferential I M (A.inducedCRStructure hk' hkk') m) {i : ι} {x : M}
    (hx : x ∈ (A.chart i).source) :
    sphericalB2 A hk' hkk' hmk' q x = 0 ↔
      heisenbergB2 ((sphericalQDCocycleEquiv A hk' hkk' hmk' q).toFun i) (A.chart i x) = 0 := by
  rw [sphericalB2_eq_chart A hk' hkk' hmk' hm2 q hx]
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · obtain ⟨_, _, ⟨w11F, hw11⟩, ⟨annF, hann⟩⟩ := chart_dual_eval_one A hk' hkk' hx
    let Φ := pairFunctional w11F annF
    have hΦ := congrArg Φ h0
    simp only [sphericalChartB2, map_smul, map_zero, Φ, pairFunctional_tmul, hw11, hann, mul_one,
      smul_eq_mul] at hΦ
    exact hΦ
  · dsimp only [sphericalChartB2]
    exact zero_smul_tensor2_fast h0
      (wedge11Pullback _ (crDistMapLe A hk' hkk' hx) (heisenbergOmegaDZBar _))
      (contactAnnihilatorPullback _ (crDistMapLe A hk' hkk' hx) (heisenbergOmegaAnnihilator _))

@[simp] theorem sphericalD2Prime_zero (A : SphericalCRAtlas I M k ι) (hk' : 1 ≤ k')
    (hkk' : k' + 1 ≤ k) (hmk' : m ≤ k') (x : M) :
    sphericalD2Prime A hk' hkk' hmk' 0 x = 0 := by
  have h0 : (sphericalQDCocycleEquiv A hk' hkk' hmk' 0).toFun (A.exists_mem_source x).choose = 0 :=
    funext fun p ↦ by
      by_cases hp : p ∈ (A.chart (A.exists_mem_source x).choose).target
      · rw [sphericalQDCocycleEquiv_apply A hk' hkk' hmk' 0 _ hp]; simp
      · exact (sphericalQDCocycleEquiv A hk' hkk' hmk' 0).zero_of_notMem _ p hp
  dsimp only [sphericalD2Prime, sphericalChartD2Prime]
  have h1 : heisenbergD2Prime ((sphericalQDCocycleEquiv A hk' hkk' hmk' 0).toFun
      (A.exists_mem_source x).choose) (A.chart (A.exists_mem_source x).choose x) = 0 := by
    rw [h0, heisenbergD2Prime_zero, Pi.zero_apply]
  exact zero_smul_tensor4_fast h1
    (lambda10Pullback _ (crDistMapLe A hk' hkk' (A.exists_mem_source x).choose_spec)
      (heisenbergDZClass _))
    (wedge20Pullback _ (crDistMapLe A hk' hkk' (A.exists_mem_source x).choose_spec)
      (heisenbergOmegaDZ _))

@[simp] theorem sphericalD2DoublePrime_zero (A : SphericalCRAtlas I M k ι) (hk' : 1 ≤ k')
    (hkk' : k' + 1 ≤ k) (hmk' : m ≤ k') (x : M) :
    sphericalD2DoublePrime A hk' hkk' hmk' 0 x = 0 := by
  have h0 : (sphericalQDCocycleEquiv A hk' hkk' hmk' 0).toFun (A.exists_mem_source x).choose = 0 :=
    funext fun p ↦ by
      by_cases hp : p ∈ (A.chart (A.exists_mem_source x).choose).target
      · rw [sphericalQDCocycleEquiv_apply A hk' hkk' hmk' 0 _ hp]; simp
      · exact (sphericalQDCocycleEquiv A hk' hkk' hmk' 0).zero_of_notMem _ p hp
  dsimp only [sphericalD2DoublePrime, sphericalChartD2DoublePrime]
  have h1 : heisenbergD2DoublePrime ((sphericalQDCocycleEquiv A hk' hkk' hmk' 0).toFun
      (A.exists_mem_source x).choose) (A.chart (A.exists_mem_source x).choose x) = 0 := by
    rw [h0, heisenbergD2DoublePrime_zero, Pi.zero_apply]
  exact zero_smul_tensor4_fast h1
    (lambda10Pullback _ (crDistMapLe A hk' hkk' (A.exists_mem_source x).choose_spec)
      (heisenbergDZClass _))
    (wedge11Pullback _ (crDistMapLe A hk' hkk' (A.exists_mem_source x).choose_spec)
      (heisenbergOmegaDZBar _))

@[simp] theorem sphericalB2_zero (A : SphericalCRAtlas I M k ι) (hk' : 1 ≤ k') (hkk' : k' + 1 ≤ k)
    (hmk' : m ≤ k') (x : M) : sphericalB2 A hk' hkk' hmk' 0 x = 0 := by
  have h0 : (sphericalQDCocycleEquiv A hk' hkk' hmk' 0).toFun (A.exists_mem_source x).choose = 0 :=
    funext fun p ↦ by
      by_cases hp : p ∈ (A.chart (A.exists_mem_source x).choose).target
      · rw [sphericalQDCocycleEquiv_apply A hk' hkk' hmk' 0 _ hp]; simp
      · exact (sphericalQDCocycleEquiv A hk' hkk' hmk' 0).zero_of_notMem _ p hp
  dsimp only [sphericalB2, sphericalChartB2]
  have h1 : heisenbergB2 ((sphericalQDCocycleEquiv A hk' hkk' hmk' 0).toFun
      (A.exists_mem_source x).choose) (A.chart (A.exists_mem_source x).choose x) = 0 := by
    rw [h0, heisenbergB2_zero, Pi.zero_apply]
  exact zero_smul_tensor2_fast h1
    (wedge11Pullback _ (crDistMapLe A hk' hkk' (A.exists_mem_source x).choose_spec)
      (heisenbergOmegaDZBar _))
    (contactAnnihilatorPullback _ (crDistMapLe A hk' hkk' (A.exists_mem_source x).choose_spec)
      (heisenbergOmegaAnnihilator _))

/-- Chart-component regularity for `D'_2`, `D''_2`, and `B_2`: if `n + 2 ≤ m`,
the local scalar coefficients along `A.chart i` are `C^n` on `(A.chart i).source`. -/
theorem contMDiffOn_sphericalOperators_chart_coeffs (A : SphericalCRAtlas I M k ι) (hk' : 1 ≤ k')
    (hkk' : k' + 1 ≤ k) (hmk' : m ≤ k') {n : ℕ∞ω} (hn : n + 2 ≤ m)
    (q : CRQuadraticDifferential I M (A.inducedCRStructure hk' hkk') m) (i : ι) :
    let qi := (sphericalQDCocycleEquiv A hk' hkk' hmk' q).toFun i
    ContMDiffOn I 𝓘(ℝ, ℂ) n (fun x ↦ heisenbergD2Prime qi (A.chart i x)) (A.chart i).source ∧
    ContMDiffOn I 𝓘(ℝ, ℂ) n (fun x ↦ heisenbergD2DoublePrime qi (A.chart i x))
      (A.chart i).source ∧
    ContMDiffOn I 𝓘(ℝ, ℂ) n (fun x ↦ heisenbergB2 qi (A.chart i x)) (A.chart i).source := by
  intro qi
  let U := (A.chart i).target
  have hU : IsOpen U := (A.chart i).open_target
  have hq : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) m qi U :=
    (sphericalQDCocycleEquiv A hk' hkk' hmk' q).contMDiffOn i
  have hnk : n ≤ k :=
    ((le_self_add : n ≤ n + 2).trans hn).trans (hmk'.trans (le_self_add.trans hkk'))
  have hnp1 : n + 1 + 1 ≤ m := by rwa [add_assoc, show (1 : ℕ∞ω) + 1 = 2 by norm_num]
  have hn1 : n + 1 ≤ m := (add_le_add le_rfl (by norm_num : (1 : ℕ∞ω) ≤ 2)).trans hn
  have hn_le_np1 : n ≤ n + 1 := le_self_add
  have hqn : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) n qi U := hq.of_le (le_self_add.trans hn)
  have hzqi : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) n (CRHeisenberg.crZ1 qi) U :=
    (contMDiffOn_crZ1 hU hnp1 hq).of_le hn_le_np1
  have hzbqi_p1 : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) (n + 1) (CRHeisenberg.crZBar1 qi) U :=
    contMDiffOn_crZBar1 hU hnp1 hq
  have hzbqi : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) n (CRHeisenberg.crZBar1 qi) U := hzbqi_p1.of_le hn_le_np1
  have hTqi : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) n (CRHeisenberg.vertTC qi) U :=
    (contMDiffOn_vertTC hU hnp1 hq).of_le hn_le_np1
  have hzzb : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) n (CRHeisenberg.crZ1 (CRHeisenberg.crZBar1 qi)) U :=
    contMDiffOn_crZ1 hU le_rfl hzbqi_p1
  have hzbzb : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) n (CRHeisenberg.crZBar1 (CRHeisenberg.crZBar1 qi)) U :=
    contMDiffOn_crZBar1 hU le_rfl hzbqi_p1
  have hmul : ∀ {f g : CRHeisenberg 1 → ℂ},
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) n f U → ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) n g U →
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) n (fun p ↦ f p * g p) U := fun hf hg ↦
    (contDiff_mul.of_le le_top).contMDiff.comp_contMDiffOn (hf.prodMk_space hg)
  have hcmul : ∀ (c : ℂ) {f : CRHeisenberg 1 → ℂ},
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) n f U →
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) n (fun p ↦ c * f p) U := fun c {f} hf ↦
    (contDiff_mul.of_le le_top).contMDiff.comp_contMDiffOn (contMDiffOn_const.prodMk_space hf)
  have hstar : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) m (fun p ↦ star (qi p)) U :=
    (Complex.conjCLE.contDiff.of_le le_top).contMDiff.comp_contMDiffOn hq
  have hnorm_sq : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) m (fun p ↦ (‖qi p‖ ^ 2 : ℂ)) U :=
    ((contDiff_mul.of_le le_top).contMDiff.comp_contMDiffOn (hq.prodMk_space hstar)).congr
      fun p _ ↦ by
        dsimp only [Function.comp_apply]
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hD1 : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) n (heisenbergD2Prime qi) U := by
    rw [heisenbergD2Prime_def]
    exact (((hcmul 2 (hmul hqn hzzb)).sub (hmul hzqi hzbqi)).sub
      (hcmul (4 * Complex.I) (hmul hqn hTqi))).congr fun p _ ↦ by ring
  have hD2 : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) n (heisenbergD2DoublePrime qi) U := by
    rw [heisenbergD2DoublePrime_def]
    exact ((hcmul 2 (hmul hqn hzbzb)).sub (hmul hzbqi hzbqi)).congr fun p _ ↦ by ring
  have hB : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) n (heisenbergB2 qi) U := by
    rw [heisenbergB2_def]
    exact (contMDiffOn_crZBar1 hU hn1 hnorm_sq).add
      (hmul (hstar.of_le (le_self_add.trans hn)) hzbqi)
  have hφ := (A.chart i).contMDiffOn.of_le hnk
  exact ⟨hD1.comp hφ (A.chart i).mapsTo, hD2.comp hφ (A.chart i).mapsTo,
    hB.comp hφ (A.chart i).mapsTo⟩

end SphericalGlobalOperators

/-! ### 2. Global Half-Translation Flattening -/

section SphericalFlatteningSection

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ Euclid3 H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

private lemma spherical_flattening_rhs_eval {k k' : ℕ∞ω} {ι : Type*}
    (A : SphericalCRAtlas I M k ι) (hk' : 1 ≤ k') (hkk' : k' + 1 ≤ k) (hk0 : k ≠ 0)
    (ψ : PartialDiffeomorph (𝓡 3) (𝓡 3) (CRHeisenberg 1) (CRHeisenberg 1) ∞)
    (φ : PartialDiffeomorph I (𝓡 3) M (CRHeisenberg 1) ∞)
    (hψ_cr : CRHeisenberg.IsAnalyticCRMapOn ψ.source ψ) {i : ι}
    (hφ_eq : (φ : M → CRHeisenberg 1) = ψ ∘ A.chart i) {x : M}
    (hx_i : x ∈ (A.chart i).source) (hpx : A.chart i x ∈ ψ.source)
    (hmap_q : ((A.inducedCRStructure hk' hkk').dist x).map
        ((mfderiv I (𝓡 3) φ x).toLinearMap.baseChange ℂ) ≤
      CRHeisenberg.standardCRStructure.dist (φ x)) :
    crQDPointwiseEval (A.inducedCRStructure hk' hkk') x
        (crQDPullbackFiber (mfderiv I (𝓡 3) φ x) hmap_q
          (heisenbergDZClass (φ x) ⊗ₜ[ℂ] heisenbergDZClass (φ x)))
        ⟨sphericalChartFrame A i x, sphericalChartFrame_mem A hk' hkk' hx_i⟩ =
      (CRHeisenberg.crZ1 (CRHeisenberg.zCoord ∘ ψ) (A.chart i x)) ^ 2 := by
  have hψ_cr' := (CRHeisenberg.isCRMapOn_standardCRStructure_iff ψ.open_source).mpr hψ_cr
  have hmd_ψ := (((isCRMapOn_iff.mp hψ_cr').1 _ hpx).contMDiffAt
    (ψ.open_source.mem_nhds hpx)).mdifferentiableAt one_ne_zero
  have hmd_i := (A.chart i).mdifferentiableAt hk0 hx_i
  have hmf : (mfderiv I (𝓡 3) φ x : TangentSpace I x →L[ℝ] Euclid3) =
      (mfderiv (𝓡 3) (𝓡 3) ψ (A.chart i x)).comp (mfderiv I (𝓡 3) (A.chart i) x) :=
    (EventuallyEq.of_eq hφ_eq).mfderiv_eq.trans (mfderiv_comp x hmd_ψ hmd_i)
  have hmap_ψ : (CRHeisenberg.standardCRStructure.dist (A.chart i x)).map
      ((mfderiv (𝓡 3) (𝓡 3) ψ (A.chart i x)).toLinearMap.baseChange ℂ) ≤
      CRHeisenberg.standardCRStructure.dist (ψ (A.chart i x)) := by
    have h := (isCRMapOn_iff.mp hψ_cr').2 (A.chart i x) hpx
    rwa [complexMfderiv_def] at h
  have hcmf := complexMfderiv_sphericalChartFrame A hk0 hx_i
  rw [complexMfderiv_def] at hcmf
  have hvec : (mfderiv I (𝓡 3) φ x).toLinearMap.baseChange ℂ (sphericalChartFrame A i x) =
      (mfderiv (𝓡 3) (𝓡 3) ψ (A.chart i x)).toLinearMap.baseChange ℂ
        (CRHeisenberg.standardCRGenerator (A.chart i x)) := by
    have h1 := congrArg (fun F : TangentSpace I x →L[ℝ] Euclid3 ↦
      F.toLinearMap.baseChange ℂ (sphericalChartFrame A i x)) hmf
    have hR : ((mfderiv (𝓡 3) (𝓡 3) ψ (A.chart i x)).comp
          (mfderiv I (𝓡 3) (A.chart i) x)).toLinearMap.baseChange ℂ
            (sphericalChartFrame A i x) =
        (mfderiv (𝓡 3) (𝓡 3) ψ (A.chart i x)).toLinearMap.baseChange ℂ
          (CRHeisenberg.standardCRGenerator (A.chart i x)) := by
      rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.baseChange_comp,
        LinearMap.comp_apply, hcmf]
    exact h1.trans hR
  have hsub_eval (qpt : CRHeisenberg 1) (hqpt : qpt = ψ (A.chart i x))
      (hmap_q' : ((A.inducedCRStructure hk' hkk').dist x).map
          ((mfderiv I (𝓡 3) φ x).toLinearMap.baseChange ℂ) ≤
        CRHeisenberg.standardCRStructure.dist qpt) :
      lambda10FiberEquivDual (CRHeisenberg.standardCRStructure.disjoint_conj qpt)
        (heisenbergDZClass qpt)
        ⟨(mfderiv I (𝓡 3) φ x).toLinearMap.baseChange ℂ (sphericalChartFrame A i x),
          hmap_q' (Submodule.mem_map_of_mem (sphericalChartFrame_mem A hk' hkk' hx_i))⟩ =
        CRHeisenberg.crZ1 (CRHeisenberg.zCoord ∘ ψ) (A.chart i x) := by
    subst hqpt
    have harg : (⟨(mfderiv I (𝓡 3) φ x).toLinearMap.baseChange ℂ (sphericalChartFrame A i x),
        hmap_q' (Submodule.mem_map_of_mem (sphericalChartFrame_mem A hk' hkk' hx_i))⟩ :
        CRHeisenberg.standardCRStructure.dist (ψ (A.chart i x))) =
        ⟨(mfderiv (𝓡 3) (𝓡 3) ψ (A.chart i x)).toLinearMap.baseChange ℂ
          (CRHeisenberg.standardCRGenerator (A.chart i x)),
          hmap_ψ (Submodule.mem_map_of_mem
            (standardCRGenerator_mem_standardCRStructure (A.chart i x)))⟩ :=
      Subtype.ext hvec
    have hpb := (lambda10FiberEquivDual_lambda10Pullback
      (CRHeisenberg.standardCRStructure.disjoint_conj (A.chart i x))
      (CRHeisenberg.standardCRStructure.disjoint_conj (ψ (A.chart i x)))
      (mfderiv (𝓡 3) (𝓡 3) ψ (A.chart i x)) hmap_ψ
      (heisenbergDZClass (ψ (A.chart i x)))
      ⟨CRHeisenberg.standardCRGenerator (A.chart i x),
        standardCRGenerator_mem_standardCRStructure (A.chart i x)⟩).symm
    rw [harg, hpb, lambda10Pullback_heisenbergDZClass ψ.open_source hψ_cr hpx hmap_ψ,
      LinearEquiv.map_smul, LinearMap.smul_apply, smul_eq_mul (α := ℂ),
      lambda10FiberEquivDual_heisenbergDZClass, mul_one]
  rw [crQDPullbackFiber_tmul_pair]
  exact congrArg (· ^ 2) (hsub_eval (φ x) (congrFun hφ_eq x) hmap_q)

private lemma exists_spherical_flattening_of_cocycle {k k' m : ℕ∞ω} {ι : Type*}
    (A : SphericalCRAtlas I M k ι) (hk' : 1 ≤ k') (hkk' : k' + 1 ≤ k) (hmk' : m ≤ k')
    (hm : ∞ ≤ m) (q : CRQuadraticDifferential I M (A.inducedCRStructure hk' hkk') m)
    (c : SphericalQDCocycle A m) (hc : c = sphericalQDCocycleEquiv A hk' hkk' hmk' q)
    {x₀ : M} (hq₀ : q.toFun x₀ ≠ 0)
    (hd1 : ∀ x, sphericalD2Prime A hk' hkk' hmk' q x = 0)
    (hd2 : ∀ x, sphericalD2DoublePrime A hk' hkk' hmk' q x = 0)
    (hb2 : ∀ x, sphericalB2 A hk' hkk' hmk' q x = 0) :
    ∃ φ : PartialDiffeomorph I (𝓡 3) M (CRHeisenberg 1) ∞,
      ∃ hφ : IsCRMapOn I (𝓡 3) (A.inducedCRStructure hk' hkk')
          CRHeisenberg.standardCRStructure φ.source φ,
        x₀ ∈ φ.source ∧
        ∀ (x : M) (hx : x ∈ φ.source),
          q.toFun x = crQDPullbackFiber (mfderiv I (𝓡 3) φ x)
            ((isCRMapOn_iff.mp hφ).2 x hx |> fun h ↦ by rwa [complexMfderiv_def] at h)
            (heisenbergDZClass (φ x) ⊗ₜ[ℂ] heisenbergDZClass (φ x)) := by
  have hm2 : (2 : ℕ∞ω) ≤ m := (by simp : (2 : ℕ∞ω) ≤ ∞).trans hm
  have hinfk : ∞ ≤ k := hm.trans (hmk'.trans (le_self_add.trans hkk'))
  have hk0 : k ≠ 0 := by rintro rfl; simp at hkk'
  let V := A.inducedCRStructure hk' hkk'
  let i := (A.exists_mem_source x₀).choose
  have hxi₀ : x₀ ∈ (A.chart i).source := (A.exists_mem_source x₀).choose_spec
  let p₀ := A.chart i x₀
  have hp₀ : p₀ ∈ (A.chart i).target := (A.chart i).map_source hxi₀
  have hqp₀ : c.toFun i p₀ ≠ 0 := by
    intro h0
    have hz_ne : (⟨sphericalChartFrame A i x₀, sphericalChartFrame_mem A hk' hkk' hxi₀⟩ :
        V.dist x₀) ≠ 0 :=
      fun h ↦ sphericalChartFrame_ne_zero A hk0 hxi₀ (congrArg Subtype.val h)
    have hval := sphericalQDCocycleEquiv_eval_chart A hk' hkk' hmk' q i hxi₀
    rw [← hc] at hval
    change c.toFun i p₀ = _ at hval
    rw [h0] at hval
    apply hq₀
    apply crQDPointwiseEval_injective_of_rankOne V x₀ hz_ne
    dsimp only
    rw [crQDPointwiseEval_zero_left, ← hval]
  have hqi_d1 : ∀ p ∈ (A.chart i).target, heisenbergD2Prime (c.toFun i) p = 0 := fun p hp ↦ by
    have hx := (A.chart i).symm.map_source hp
    have h := (sphericalD2Prime_eq_zero_iff A hk' hkk' hmk' hm2 q hx).mp (hd1 ((A.chart i).symm p))
    rw [← hc] at h
    rwa [pd_right_inv_loc (A.chart i) hp] at h
  have hqi_d2 : ∀ p ∈ (A.chart i).target,
      heisenbergD2DoublePrime (c.toFun i) p = 0 := fun p hp ↦ by
    have hx := (A.chart i).symm.map_source hp
    have h := (sphericalD2DoublePrime_eq_zero_iff A hk' hkk' hmk' hm2 q hx).mp
      (hd2 ((A.chart i).symm p))
    rw [← hc] at h
    rwa [pd_right_inv_loc (A.chart i) hp] at h
  have hqi_b2 : ∀ p ∈ (A.chart i).target, heisenbergB2 (c.toFun i) p = 0 := fun p hp ↦ by
    have hx := (A.chart i).symm.map_source hp
    have h := (sphericalB2_eq_zero_iff A hk' hkk' hmk' hm2 q hx).mp (hb2 ((A.chart i).symm p))
    rw [← hc] at h
    rwa [pd_right_inv_loc (A.chart i) hp] at h
  have hflat := exists_local_heisenberg_flattening
    (A.chart i).open_target hp₀ ((c.contMDiffOn i).of_le hm) hqp₀ hqi_d1 hqi_d2 hqi_b2
  let ψ := hflat.choose
  have hp₀_ψ : p₀ ∈ ψ.source := hflat.choose_spec.1
  have hψ_cr : CRHeisenberg.IsAnalyticCRMapOn ψ.source ψ := hflat.choose_spec.2.2.1
  have hψ_pull : ∀ p ∈ ψ.source,
      c.toFun i p = heisenbergQDPullback ψ (fun _ ↦ 1) p := hflat.choose_spec.2.2.2
  let φ : PartialDiffeomorph I (𝓡 3) M (CRHeisenberg 1) ∞ := ((A.chart i).ofLE hinfk).trans ψ
  have hofLE_src : ((A.chart i).ofLE hinfk).source = (A.chart i).source :=
    congrArg PartialEquiv.source (PartialDiffeomorph.ofLE_toPartialEquiv (A.chart i) hinfk)
  have hofLE_coe : (⇑((A.chart i).ofLE hinfk) : M → CRHeisenberg 1) = A.chart i :=
    congrArg (fun e : PartialEquiv M (CRHeisenberg 1) ↦ (e : M → CRHeisenberg 1))
      (PartialDiffeomorph.ofLE_toPartialEquiv (A.chart i) hinfk)
  have hφ_src : φ.source = (A.chart i).source ∩ A.chart i ⁻¹' ψ.source := by
    dsimp only [φ]
    rw [PartialDiffeomorph.trans_source, hofLE_src, hofLE_coe]
  have hφ_eq : (φ : M → CRHeisenberg 1) = ψ ∘ A.chart i := by
    dsimp only [φ]
    rw [PartialDiffeomorph.coe_trans, hofLE_coe]
  have hx₀_φ : x₀ ∈ φ.source := by
    rw [hφ_src]
    exact ⟨hxi₀, hp₀_ψ⟩
  have hψ_cr' := (CRHeisenberg.isCRMapOn_standardCRStructure_iff ψ.open_source).mpr hψ_cr
  have hφ_cr : IsCRMapOn I (𝓡 3) V CRHeisenberg.standardCRStructure φ.source φ := by
    refine isCRMapOn_iff.mpr ⟨φ.contMDiffOn.of_le (by simp), fun x hx ↦ ?_⟩
    rw [hφ_src] at hx
    have hx_i : x ∈ (A.chart i).source := hx.1
    have hpx : A.chart i x ∈ ψ.source := hx.2
    have hmd_ψ := (((isCRMapOn_iff.mp hψ_cr').1 _ hpx).contMDiffAt
      (ψ.open_source.mem_nhds hpx)).mdifferentiableAt one_ne_zero
    have hmd_i := (A.chart i).mdifferentiableAt hk0 hx_i
    rw [hφ_eq, complexMfderiv_comp I (𝓡 3) (𝓡 3) hmd_ψ hmd_i, Submodule.map_comp,
      A.map_inducedCRStructure_dist hk' hkk' i hx_i]
    exact (isCRMapOn_iff.mp hψ_cr').2 _ hpx
  refine ⟨φ, hφ_cr, hx₀_φ, fun x hx ↦ ?_⟩
  have hx' : x ∈ (A.chart i).source ∩ A.chart i ⁻¹' ψ.source := hφ_src ▸ hx
  have hx_i : x ∈ (A.chart i).source := hx'.1
  have hpx : A.chart i x ∈ ψ.source := hx'.2
  have hz_ne : (⟨sphericalChartFrame A i x, sphericalChartFrame_mem A hk' hkk' hx_i⟩ :
      V.dist x) ≠ 0 :=
    fun h ↦ sphericalChartFrame_ne_zero A hk0 hx_i (congrArg Subtype.val h)
  apply crQDPointwiseEval_injective_of_rankOne V x hz_ne
  have hLHS : crQDPointwiseEval V x (q.toFun x)
      ⟨sphericalChartFrame A i x, sphericalChartFrame_mem A hk' hkk' hx_i⟩ =
      (CRHeisenberg.crZ1 (CRHeisenberg.zCoord ∘ ψ) (A.chart i x)) ^ 2 := by
    rw [← sphericalQDCocycleEquiv_eval_chart A hk' hkk' hmk' q i hx_i, ← hc]
    have hq_eq := hψ_pull (A.chart i x) hpx
    rw [heisenbergQDPullback_apply, one_mul] at hq_eq
    exact hq_eq
  have hRHS := spherical_flattening_rhs_eval A hk' hkk' hk0 ψ φ hψ_cr hφ_eq hx_i hpx
    ((isCRMapOn_iff.mp hφ_cr).2 x hx |> fun h ↦ by rwa [complexMfderiv_def] at h)
  exact hLHS.trans hRHS.symm

/-- **Spherical CR half-translation flattening (, existence)**: if `q` is a `C^∞`
(or `C^ω`) global CR quadratic differential on `(M, A.inducedCRStructure)` annihilated by
`D'_2`, `D''_2`, and `B_2`, and `q(x₀) ≠ 0`, then around `x₀` there is a `C^∞` local CR chart
`φ : PartialDiffeomorph I (𝓡 3) M (CRHeisenberg 1) ∞` with `q = φ^* [dz²]_ω` on `φ.source`. -/
theorem exists_spherical_flattening_of_ker {k k' m : ℕ∞ω} {ι : Type*}
    (A : SphericalCRAtlas I M k ι) (hk' : 1 ≤ k') (hkk' : k' + 1 ≤ k) (hmk' : m ≤ k')
    (hm : ∞ ≤ m) (q : CRQuadraticDifferential I M (A.inducedCRStructure hk' hkk') m)
    {x₀ : M} (hq₀ : q.toFun x₀ ≠ 0)
    (hd1 : ∀ x, sphericalD2Prime A hk' hkk' hmk' q x = 0)
    (hd2 : ∀ x, sphericalD2DoublePrime A hk' hkk' hmk' q x = 0)
    (hb2 : ∀ x, sphericalB2 A hk' hkk' hmk' q x = 0) :
    ∃ φ : PartialDiffeomorph I (𝓡 3) M (CRHeisenberg 1) ∞,
      ∃ hφ : IsCRMapOn I (𝓡 3) (A.inducedCRStructure hk' hkk')
          CRHeisenberg.standardCRStructure φ.source φ,
        x₀ ∈ φ.source ∧
        ∀ (x : M) (hx : x ∈ φ.source),
          q.toFun x = crQDPullbackFiber (mfderiv I (𝓡 3) φ x)
            ((isCRMapOn_iff.mp hφ).2 x hx |> fun h ↦ by rwa [complexMfderiv_def] at h)
            (heisenbergDZClass (φ x) ⊗ₜ[ℂ] heisenbergDZClass (φ x)) :=
  exists_spherical_flattening_of_cocycle A hk' hkk' hmk' hm q
    (sphericalQDCocycleEquiv A hk' hkk' hmk' q) rfl hq₀ hd1 hd2 hb2

private lemma pullback_overlap_weight_eq_one {W₁ H₁ M₁ : Type*} [NormedAddCommGroup W₁]
    [NormedSpace ℝ W₁] [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ W₁ H₁}
    [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ 1 M₁] {k₀ : ℕ∞ω}
    (V : CRStructure I₁ M₁ k₀ 1) {x : M₁} {O : Set (CRHeisenberg 1)} (hO : IsOpen O)
    {g : CRHeisenberg 1 → CRHeisenberg 1} (hg_cr : CRHeisenberg.IsAnalyticCRMapOn O g)
    {p₁ p₂ : CRHeisenberg 1} (hp₂ : p₂ = g p₁) (hp₁ : p₁ ∈ O)
    {L₁ : TangentSpace I₁ x →L[ℝ] TangentSpace (𝓡 3) p₁}
    {L₂ : TangentSpace I₁ x →L[ℝ] TangentSpace (𝓡 3) p₂}
    (hL : (L₂ : TangentSpace I₁ x →L[ℝ] Euclid3) = (mfderiv (𝓡 3) (𝓡 3) g p₁).comp L₁)
    (hmap₁ : (V.dist x).map (L₁.toLinearMap.baseChange ℂ) ≤
      CRHeisenberg.standardCRStructure.dist p₁)
    (heq₁ : (V.dist x).map (L₁.toLinearMap.baseChange ℂ) =
      CRHeisenberg.standardCRStructure.dist p₁)
    (hmap₂ : (V.dist x).map (L₂.toLinearMap.baseChange ℂ) ≤
      CRHeisenberg.standardCRStructure.dist p₂)
    (hmap_g : (CRHeisenberg.standardCRStructure.dist p₁).map
      ((mfderiv (𝓡 3) (𝓡 3) g p₁).toLinearMap.baseChange ℂ) ≤
        CRHeisenberg.standardCRStructure.dist (g p₁))
    (hq : crQDPullbackFiber L₁ hmap₁ (heisenbergDZClass p₁ ⊗ₜ[ℂ] heisenbergDZClass p₁) =
      crQDPullbackFiber L₂ hmap₂ (heisenbergDZClass p₂ ⊗ₜ[ℂ] heisenbergDZClass p₂)) :
    (CRHeisenberg.crZ1 (CRHeisenberg.zCoord ∘ g) p₁) ^ 2 = 1 := by
  subst hp₂
  have hL' : L₂ = (mfderiv (𝓡 3) (𝓡 3) g p₁).comp L₁ := hL
  subst hL'
  rw [crQDPullbackFiber_comp hmap₁ hmap_g hmap₂] at hq
  have hinj := crQDPullbackFiber_injective_of_surjective V L₁ heq₁ hmap₁ hq
  have hpull : crQDPullbackFiber (mfderiv (𝓡 3) (𝓡 3) g p₁) hmap_g
      (heisenbergDZClass (g p₁) ⊗ₜ[ℂ] heisenbergDZClass (g p₁)) =
      ((CRHeisenberg.crZ1 (CRHeisenberg.zCoord ∘ g) p₁) ^ 2) •
        (heisenbergDZClass p₁ ⊗ₜ[ℂ] heisenbergDZClass p₁) := by
    apply crQDPointwiseEval_injective_of_rankOne CRHeisenberg.standardCRStructure p₁
      (z := ⟨CRHeisenberg.standardCRGenerator p₁,
        standardCRGenerator_mem_standardCRStructure p₁⟩)
      (fun h0 ↦ CRHeisenberg.standardCRGenerator_ne_zero p₁ (congrArg Subtype.val h0))
    have h1 : crQDPointwiseEval CRHeisenberg.standardCRStructure p₁
        (crQDPullbackFiber (mfderiv (𝓡 3) (𝓡 3) g p₁) hmap_g
          (heisenbergDZClass (g p₁) ⊗ₜ[ℂ] heisenbergDZClass (g p₁)))
        ⟨CRHeisenberg.standardCRGenerator p₁,
          standardCRGenerator_mem_standardCRStructure p₁⟩ =
        (CRHeisenberg.crZ1 (CRHeisenberg.zCoord ∘ g) p₁) ^ 2 := by
      rw [crQDPullbackFiber_tmul_pair, ← lambda10FiberEquivDual_lambda10Pullback
        (CRHeisenberg.standardCRStructure.disjoint_conj p₁)
        (CRHeisenberg.standardCRStructure.disjoint_conj (g p₁))
        (mfderiv (𝓡 3) (𝓡 3) g p₁) hmap_g,
        lambda10Pullback_heisenbergDZClass hO hg_cr hp₁ hmap_g, map_smul,
        LinearMap.smul_apply, smul_eq_mul (α := ℂ),
        lambda10FiberEquivDual_heisenbergDZClass, mul_one]
    have h2 : crQDPointwiseEval CRHeisenberg.standardCRStructure p₁
        (((CRHeisenberg.crZ1 (CRHeisenberg.zCoord ∘ g) p₁) ^ 2) •
          (heisenbergDZClass p₁ ⊗ₜ[ℂ] heisenbergDZClass p₁))
        ⟨CRHeisenberg.standardCRGenerator p₁,
          standardCRGenerator_mem_standardCRStructure p₁⟩ =
        (CRHeisenberg.crZ1 (CRHeisenberg.zCoord ∘ g) p₁) ^ 2 := by
      rw [crQDPointwiseEval_smul_left, crQDPointwiseEval_tmul,
        lambda10FiberEquivDual_heisenbergDZClass, mul_one, mul_one]
    exact h1.trans h2.symm
  rw [hpull] at hinj
  have hev := congrArg (fun T ↦ crQDPointwiseEval CRHeisenberg.standardCRStructure p₁ T
    ⟨CRHeisenberg.standardCRGenerator p₁, standardCRGenerator_mem_standardCRStructure p₁⟩) hinj
  simp only [crQDPointwiseEval_tmul, crQDPointwiseEval_smul_left,
    lambda10FiberEquivDual_heisenbergDZClass, mul_one] at hev
  exact hev.symm

/-- **Spherical CR half-translation uniqueness (, overlap law)**: on any open
connected set `W ⊆ φ₁.source ∩ φ₂.source` where two `C^{k₁}, C^{k₂}` (`2 ≤ k₁, k₂`) CR charts
`φ₁, φ₂` pull back `[dz²]_ω` to the same `q`, there exist `q₀ : CRHeisenberg 1` and `ε ∈ {1, -1}`
such that `φ₂ x = heisenbergLeftSignTrans q₀ ε (φ₁ x) = q₀ * dilation ε (φ₁ x)` on `W`. -/
theorem spherical_flattening_overlap_leftSignTrans {k₀ k₁ k₂ m₀ : ℕ∞ω} (hk₁ : 2 ≤ k₁)
    (hk₂ : 2 ≤ k₂) (V : CRStructure I M k₀ 1) (q : CRQuadraticDifferential I M V m₀)
    (φ₁ : PartialDiffeomorph I (𝓡 3) M (CRHeisenberg 1) k₁)
    (φ₂ : PartialDiffeomorph I (𝓡 3) M (CRHeisenberg 1) k₂)
    (hφ₁ : IsCRMapOn I (𝓡 3) V CRHeisenberg.standardCRStructure φ₁.source φ₁)
    (hφ₂ : IsCRMapOn I (𝓡 3) V CRHeisenberg.standardCRStructure φ₂.source φ₂)
    {W : Set M} (hW_open : IsOpen W) (hW_conn : IsConnected W)
    (hW₁ : W ⊆ φ₁.source) (hW₂ : W ⊆ φ₂.source)
    (hq₁ : ∀ (x : M) (hx : x ∈ W), q.toFun x = crQDPullbackFiber (mfderiv I (𝓡 3) φ₁ x)
      ((isCRMapOn_iff.mp hφ₁).2 x (hW₁ hx) |> fun h ↦ by rwa [complexMfderiv_def] at h)
      (heisenbergDZClass (φ₁ x) ⊗ₜ[ℂ] heisenbergDZClass (φ₁ x)))
    (hq₂ : ∀ (x : M) (hx : x ∈ W), q.toFun x = crQDPullbackFiber (mfderiv I (𝓡 3) φ₂ x)
      ((isCRMapOn_iff.mp hφ₂).2 x (hW₂ hx) |> fun h ↦ by rwa [complexMfderiv_def] at h)
      (heisenbergDZClass (φ₂ x) ⊗ₜ[ℂ] heisenbergDZClass (φ₂ x))) :
    ∃ q₀ : CRHeisenberg 1, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ x ∈ W, φ₂ x = heisenbergLeftSignTrans q₀ ε (φ₁ x) := by
  have hk₁0 : k₁ ≠ 0 := (zero_lt_two.trans_le hk₁).ne'
  let U' := φ₁ '' W
  have hU'_eq : U' = φ₁.target ∩ φ₁.symm ⁻¹' W := by
    ext p
    refine ⟨?_, fun ⟨hp, hpW⟩ ↦ ⟨φ₁.symm p, hpW, pd_right_inv_loc φ₁ hp⟩⟩
    rintro ⟨x, hxW, rfl⟩
    exact ⟨φ₁.map_source (hW₁ hxW), by rwa [Set.mem_preimage, pd_left_inv_loc φ₁ (hW₁ hxW)]⟩
  have hU'_open : IsOpen U' := by
    rw [hU'_eq]
    exact φ₁.symm.contMDiffOn.continuousOn.isOpen_inter_preimage φ₁.open_target hW_open
  have hU'_conn : IsConnected U' :=
    hW_conn.image φ₁ ((isCRMapOn_iff.mp hφ₁).1.continuousOn.mono hW₁)
  have hmaps_U' : MapsTo φ₁.symm U' W := fun p hp ↦ (hU'_eq ▸ hp).2
  have hU'_tgt : U' ⊆ φ₁.target := fun p hp ↦ (hU'_eq ▸ hp).1
  let g : CRHeisenberg 1 → CRHeisenberg 1 := φ₂ ∘ φ₁.symm
  have hsymm_cr : IsCRMapOn (𝓡 3) I CRHeisenberg.standardCRStructure V U' φ₁.symm :=
    (φ₁.isCRMapOn_symm hk₁0 hφ₁).mono hU'_tgt
  have hg_crmap : IsCRMapOn (𝓡 3) (𝓡 3) CRHeisenberg.standardCRStructure
      CRHeisenberg.standardCRStructure U' g :=
    (hφ₂.mono hW₂).comp hsymm_cr hU'_open hW_open hmaps_U'
  have hg_cr : CRHeisenberg.IsAnalyticCRMapOn U' g :=
    (CRHeisenberg.isCRMapOn_standardCRStructure_iff hU'_open).mp hg_crmap
  have hg2 : ContMDiffOn (𝓡 3) (𝓡 3) 2 g U' :=
    ((φ₂.contMDiffOn.of_le hk₂).mono hW₂).comp
      ((φ₁.symm.contMDiffOn.of_le hk₁).mono hU'_tgt) hmaps_U'
  have hpull : ∀ p ∈ U', heisenbergQDPullback g (fun _ ↦ 1) p = 1 := by
    rintro p ⟨x, hxW, rfl⟩
    have hx₁ : x ∈ φ₁.source := hW₁ hxW
    have hx₂ : x ∈ φ₂.source := hW₂ hxW
    have hp₁ : φ₁ x ∈ U' := ⟨x, hxW, rfl⟩
    have hp_inv : φ₁.symm (φ₁ x) = x := pd_left_inv_loc φ₁ hx₁
    have hgp : φ₂ x = g (φ₁ x) := (congrArg φ₂ hp_inv).symm
    have hmd_g : MDifferentiableAt (𝓡 3) (𝓡 3) g (φ₁ x) :=
      ((hg2.contMDiffAt (hU'_open.mem_nhds hp₁)).of_le one_le_two).mdifferentiableAt one_ne_zero
    have hev : φ₂ =ᶠ[𝓝 x] g ∘ φ₁ :=
      eventually_of_mem (φ₁.open_source.mem_nhds hx₁) fun y hy ↦
        (congrArg φ₂ (pd_left_inv_loc φ₁ hy)).symm
    have hmf : (mfderiv I (𝓡 3) φ₂ x : TangentSpace I x →L[ℝ] Euclid3) =
        (mfderiv (𝓡 3) (𝓡 3) g (φ₁ x)).comp (mfderiv I (𝓡 3) φ₁ x) :=
      hev.mfderiv_eq.trans (mfderiv_comp x hmd_g (φ₁.mdifferentiableAt hk₁0 hx₁))
    have heq₁ : (V.dist x).map ((mfderiv I (𝓡 3) φ₁ x).toLinearMap.baseChange ℂ) =
        CRHeisenberg.standardCRStructure.dist (φ₁ x) := by
      have h := φ₁.map_dist_eq_of_isCRMapOn hk₁0 hφ₁ hx₁
      rwa [complexMfderiv_def] at h
    have hmap₁ : (V.dist x).map ((mfderiv I (𝓡 3) φ₁ x).toLinearMap.baseChange ℂ) ≤
        CRHeisenberg.standardCRStructure.dist (φ₁ x) := heq₁.le
    have hmap₂ : (V.dist x).map ((mfderiv I (𝓡 3) φ₂ x).toLinearMap.baseChange ℂ) ≤
        CRHeisenberg.standardCRStructure.dist (φ₂ x) := by
      have h := (isCRMapOn_iff.mp hφ₂).2 x hx₂
      rwa [complexMfderiv_def] at h
    have hmap_g : (CRHeisenberg.standardCRStructure.dist (φ₁ x)).map
        ((mfderiv (𝓡 3) (𝓡 3) g (φ₁ x)).toLinearMap.baseChange ℂ) ≤
        CRHeisenberg.standardCRStructure.dist (g (φ₁ x)) := by
      have h := (isCRMapOn_iff.mp hg_crmap).2 (φ₁ x) hp₁
      rwa [complexMfderiv_def] at h
    have hqeq : crQDPullbackFiber (mfderiv I (𝓡 3) φ₁ x) hmap₁
          (heisenbergDZClass (φ₁ x) ⊗ₜ[ℂ] heisenbergDZClass (φ₁ x)) =
        crQDPullbackFiber (mfderiv I (𝓡 3) φ₂ x) hmap₂
          (heisenbergDZClass (φ₂ x) ⊗ₜ[ℂ] heisenbergDZClass (φ₂ x)) :=
      (hq₁ x hxW).symm.trans (hq₂ x hxW)
    have hsq := pullback_overlap_weight_eq_one V hU'_open hg_cr hgp hp₁ hmf
      hmap₁ heq₁ hmap₂ hmap_g hqeq
    rw [heisenbergQDPullback_apply, one_mul, hsq]
  obtain ⟨q₀, ε, hε, hg_eq⟩ :=
    (isAnalyticCRMapOn_and_pullback_one_iff_exists_leftSignTrans hU'_open hU'_conn hg2).mp
      ⟨hg_cr, hpull⟩
  exact ⟨q₀, ε, hε, fun x hxW ↦ (congrArg φ₂ (pd_left_inv_loc φ₁ (hW₁ hxW))).symm.trans
    (hg_eq (φ₁ x) ⟨x, hxW, rfl⟩)⟩

/-- Every CR flattening chart `φ` compatible with `A.inducedCRStructure` has analytic CR
transitions with every chart `A.chart j` of the spherical CR atlas `A`. -/
theorem isAnalyticCRMapOn_chart_transition_of_isCRMapOn {k k' m₁ : ℕ∞ω} {ι : Type*}
    (hk' : 1 ≤ k') (hkk' : k' + 1 ≤ k) (hm₁ : m₁ ≠ 0) (A : SphericalCRAtlas I M k ι)
    (φ : PartialDiffeomorph I (𝓡 3) M (CRHeisenberg 1) m₁)
    (hφ : IsCRMapOn I (𝓡 3) (A.inducedCRStructure hk' hkk') CRHeisenberg.standardCRStructure
      φ.source φ) (j : ι) :
    CRHeisenberg.IsAnalyticCRMapOn (φ.symm ⁻¹' (A.chart j).source ∩ φ.target)
      ((A.chart j) ∘ φ.symm) := by
  have hk2 : 2 ≤ k := (add_le_add_left hk' 1).trans hkk'
  let O := φ.symm ⁻¹' (A.chart j).source ∩ φ.target
  have hO : IsOpen O := by
    rw [show O = φ.target ∩ φ.symm ⁻¹' (A.chart j).source from inter_comm _ _]
    exact φ.symm.contMDiffOn.continuousOn.isOpen_inter_preimage φ.open_target
      (A.chart j).open_source
  have hmaps : MapsTo φ.symm O (A.chart j).source := fun _ hp ↦ hp.1
  have hsymm_cr : IsCRMapOn (𝓡 3) I CRHeisenberg.standardCRStructure
      (A.inducedCRStructure hk' hkk') O φ.symm :=
    (φ.isCRMapOn_symm hm₁ hφ).mono inter_subset_right
  have hj_cr : IsCRMapOn I (𝓡 3) (A.inducedCRStructure hk' hkk')
      CRHeisenberg.standardCRStructure (A.chart j).source (A.chart j) :=
    isCRMapOn_iff.mpr ⟨(A.chart j).contMDiffOn.of_le (le_trans (by norm_num) hk2),
      fun y hy ↦ (A.map_inducedCRStructure_dist hk' hkk' j hy).le⟩
  exact (CRHeisenberg.isCRMapOn_standardCRStructure_iff hO).mp
    (hj_cr.comp hsymm_cr hO (A.chart j).open_source hmaps)

/-- **Joint intended-domain non-vacuity for  and **: on
`(CRHeisenberg 1, CRHeisenberg.sphericalCRAtlas ω)` with `q = [dz²]_ω`, `q` vanishes nowhere,
`sphericalD2Prime`, `sphericalD2DoublePrime`, and `sphericalB2` all vanish identically, and
flattening produces a CR chart `φ` pulling `[dz²]_ω` back to `q`. -/
theorem spherical_prop105_nonvacuity :
    let A := CRHeisenberg.sphericalCRAtlas ω
    let hk' : (1 : ℕ∞ω) ≤ ω := by simp
    let hkk' : ω + 1 ≤ ω := by simp
    let V := A.inducedCRStructure hk' hkk'
    let q : CRQuadraticDifferential (𝓡 3) (CRHeisenberg 1) V ω :=
      CRQuadraticDifferential.ofLocal (V := V) (m := ω) le_rfl
        (fun p ↦
          let hz : (⟨CRHeisenberg.standardCRGenerator p, by
              dsimp only [V]
              rw [CRHeisenberg.inducedCRStructure_sphericalCRAtlas hk' hkk',
                CRStructure.ofLe_dist]
              exact standardCRGenerator_mem_standardCRStructure p⟩ : V.dist p) ≠ 0 :=
            fun h ↦ CRHeisenberg.standardCRGenerator_ne_zero p (congrArg Subtype.val h)
          let α := lambda10DualOfGenerator V p hz
          α ⊗ₜ[ℂ] α)
        fun p₀ ↦ ⟨Set.univ, isOpen_univ, Set.mem_univ p₀, CRHeisenberg.standardCRGenerator,
          (contMDiff_realPart_standardCRGenerator_univ ω).contMDiffOn,
          (contMDiff_imaginaryPart_standardCRGenerator_univ ω).contMDiffOn,
          fun y _ ↦ CRHeisenberg.standardCRGenerator_ne_zero y,
          fun y _ ↦ by
            dsimp only [V]
            rw [CRHeisenberg.inducedCRStructure_sphericalCRAtlas hk' hkk', CRStructure.ofLe_dist]
            exact standardCRGenerator_mem_standardCRStructure y,
          fun _ ↦ 1, contMDiffOn_const, fun y _ ↦ by
            dsimp only
            rw [crQDPointwiseEval_tmul, lambda10FiberEquivDual_lambda10DualOfGenerator, mul_one]⟩
    (∀ p, q.toFun p ≠ 0) ∧
      (∀ p, sphericalD2Prime A hk' hkk' le_rfl q p = 0) ∧
      (∀ p, sphericalD2DoublePrime A hk' hkk' le_rfl q p = 0) ∧
      (∀ p, sphericalB2 A hk' hkk' le_rfl q p = 0) ∧
      (∃ φ : PartialDiffeomorph (𝓡 3) (𝓡 3) (CRHeisenberg 1) (CRHeisenberg 1) ∞,
        ∃ hφ : IsCRMapOn (𝓡 3) (𝓡 3) V CRHeisenberg.standardCRStructure φ.source φ,
          (1 : CRHeisenberg 1) ∈ φ.source ∧
          ∀ (p : CRHeisenberg 1) (hp : p ∈ φ.source),
            q.toFun p = crQDPullbackFiber (mfderiv (𝓡 3) (𝓡 3) φ p)
              ((isCRMapOn_iff.mp hφ).2 p hp |> fun h ↦ by rwa [complexMfderiv_def] at h)
              (heisenbergDZClass (φ p) ⊗ₜ[ℂ] heisenbergDZClass (φ p))) := by
  intro A hk' hkk' V q
  have hmem : ∀ p : CRHeisenberg 1, CRHeisenberg.standardCRGenerator p ∈ V.dist p := fun p ↦ by
    dsimp only [V]
    rw [CRHeisenberg.inducedCRStructure_sphericalCRAtlas hk' hkk', CRStructure.ofLe_dist]
    exact standardCRGenerator_mem_standardCRStructure p
  have hq_toFun : ∀ p : CRHeisenberg 1, q.toFun p =
      let hz : (⟨CRHeisenberg.standardCRGenerator p, hmem p⟩ : V.dist p) ≠ 0 :=
        fun h ↦ CRHeisenberg.standardCRGenerator_ne_zero p (congrArg Subtype.val h)
      let α := lambda10DualOfGenerator V p hz
      α ⊗ₜ[ℂ] α := fun _ ↦ rfl
  have hne : ∀ p : CRHeisenberg 1, q.toFun p ≠ 0 := fun p h0 ↦ by
    have hz : (⟨CRHeisenberg.standardCRGenerator p, hmem p⟩ : V.dist p) ≠ 0 :=
      fun h ↦ CRHeisenberg.standardCRGenerator_ne_zero p (congrArg Subtype.val h)
    have hev := congrArg (fun T ↦ crQDPointwiseEval V p T
      ⟨CRHeisenberg.standardCRGenerator p, hmem p⟩) h0
    rw [hq_toFun p, crQDPointwiseEval_tmul, lambda10FiberEquivDual_lambda10DualOfGenerator,
      crQDPointwiseEval_zero_left] at hev
    norm_num at hev
  have hfun : ∀ u, (sphericalQDCocycleEquiv A hk' hkk' le_rfl q).toFun u =
      fun _ ↦ 1 := fun u ↦ by
    ext p
    have hp_src : p ∈ (A.chart u).source := by simp [A]
    have hval := sphericalQDCocycleEquiv_eval_chart A hk' hkk' le_rfl q u hp_src
    have hchart : A.chart u p = p := CRHeisenberg.sphericalCRAtlas_chart_apply ω u p
    rw [hchart] at hval
    rw [hval]
    have hfr : sphericalChartFrame A u p = CRHeisenberg.standardCRGenerator p := by
      have hmap := complexMfderiv_sphericalChartFrame A (by simp) hp_src
      have hchart_fn : (A.chart u : CRHeisenberg 1 → CRHeisenberg 1) = id :=
        funext (CRHeisenberg.sphericalCRAtlas_chart_apply ω u)
      rw [complexMfderiv_def, hchart_fn, mfderiv_id, ContinuousLinearMap.coe_id,
        LinearMap.baseChange_id, LinearMap.id_apply, id_eq] at hmap
      exact hmap
    have hz_eq : (⟨sphericalChartFrame A u p, sphericalChartFrame_mem A hk' hkk' hp_src⟩ :
        V.dist p) = ⟨CRHeisenberg.standardCRGenerator p, hmem p⟩ := Subtype.ext hfr
    rw [hz_eq, hq_toFun p, crQDPointwiseEval_tmul,
      lambda10FiberEquivDual_lambda10DualOfGenerator, mul_one]
  have hd1 : ∀ p, sphericalD2Prime A hk' hkk' le_rfl q p = 0 := fun p ↦
    (sphericalD2Prime_eq_zero_iff A hk' hkk' le_rfl (by simp) q (by simp [A])).mpr (by
      rw [hfun ()]
      exact congrFun (heisenbergD2Prime_const 1) _)
  have hd2 : ∀ p, sphericalD2DoublePrime A hk' hkk' le_rfl q p = 0 := fun p ↦
    (sphericalD2DoublePrime_eq_zero_iff A hk' hkk' le_rfl (by simp) q (by simp [A])).mpr (by
      rw [hfun ()]
      exact congrFun (heisenbergD2DoublePrime_const 1) _)
  have hb2 : ∀ p, sphericalB2 A hk' hkk' le_rfl q p = 0 := fun p ↦
    (sphericalB2_eq_zero_iff A hk' hkk' le_rfl (by simp) q (by simp [A])).mpr (by
      rw [hfun ()]
      exact congrFun (heisenbergB2_const 1) _)
  exact ⟨hne, hd1, hd2, hb2,
    exists_spherical_flattening_of_ker A hk' hkk' le_rfl le_top q (hne 1) hd1 hd2 hb2⟩

end SphericalFlatteningSection

end Papers.arxiv_2012_02694
