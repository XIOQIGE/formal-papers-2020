/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Armen Edigarian, "A characterization of holomorphic mappings on a poly-plane", arXiv:2012.10984 (v1)
(2020-12-20), https://arxiv.org/abs/2012.10984. Original paper copyright (c) 2020 Armen Edigarian,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.UniformSpace.Equicontinuity
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Papers.arxiv_2012_10984.Defs

import PaperLib.Analysis.Complex.HalfPlaneRigidity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Topology.UniformSpace.Ascoli
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Normal Families on the Poly-Plane and Affine Rigidity

Normal-family compactness and convergence principles on the poly-plane
`Papers.arxiv_2012_10984.polySet n` together with the characterization of holomorphic maps
$\mathbb{H}^n \to \mathbb{H}$ invariant under diagonal real translations:

1. **Cayley equicontinuity, pointwise-to-locally-uniform convergence, and Montel selection**:
   `Papers.arxiv_2012_10984.equicontinuousOn_cayley_comp_of_mapsTo`,
   `Papers.arxiv_2012_10984.tendstoLocallyUniformlyOn_of_tendsto_polySet`, and
   `Papers.arxiv_2012_10984.exists_subseq_tendstoLocallyUniformlyOn_polySet`.
2. **Passage from discrete to continuous real translation invariance**:
   `Papers.arxiv_2012_10984.eq_add_real_of_tendsto_div_of_add_const`.
3. **Entire linear-growth Liouville theorem in several complex variables**:
   `Papers.arxiv_2012_10984.exists_affine_eq_of_re_le_norm` and
   `Papers.arxiv_2012_10984.exists_affine_eq_of_re_le_sup'`.
4. **Convex-combination characterization of translation-invariant maps**:
   `Papers.arxiv_2012_10984.exists_affine_convex_eq_of_add_real`.

## Main declarations

* `Papers.arxiv_2012_10984.equicontinuousOn_cayley_comp_of_mapsTo`
* `Papers.arxiv_2012_10984.tendstoLocallyUniformlyOn_of_tendsto_polySet`
* `Papers.arxiv_2012_10984.exists_subseq_tendstoLocallyUniformlyOn_polySet`
* `Papers.arxiv_2012_10984.eq_add_real_of_tendsto_div_of_add_const`
* `Papers.arxiv_2012_10984.exists_affine_eq_of_re_le_norm`
* `Papers.arxiv_2012_10984.exists_affine_eq_of_re_le_sup'`
* `Papers.arxiv_2012_10984.exists_affine_convex_eq_of_add_real`

## Source correspondence

Corresponds to Section 2 of `main.tex` (`arXiv:2012.10984v1`, lines 78–167):

* Lines 79–88 (Proposition 3):
  `Papers.arxiv_2012_10984.eq_add_real_of_tendsto_div_of_add_const`.
* Lines 111–117 (Lemma 5):
  `Papers.arxiv_2012_10984.exists_affine_eq_of_re_le_norm` and
  `Papers.arxiv_2012_10984.exists_affine_eq_of_re_le_sup'`.
* Lines 100–109 (Theorem 4):
  `Papers.arxiv_2012_10984.exists_affine_convex_eq_of_add_real`.

-/

public section

open Complex Filter Metric Set Topology UpperHalfPlane

namespace Papers.arxiv_2012_10984

/-! ### Normal families and locally uniform convergence on `polySet n` -/

section NormalFamilies

private theorem add_I_ne_zero_of_mem_upperHalfPlaneSet {w : ℂ}
    (hw : w ∈ upperHalfPlaneSet) : w + Complex.I ≠ 0 :=
  TauCeti.add_I_ne_zero_of_im_nonneg (le_of_lt hw)

private theorem differentiableOn_cayley_comp {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (polySet n))
    (hmaps : MapsTo f (polySet n) upperHalfPlaneSet) :
    DifferentiableOn ℂ (fun z ↦ (f z - Complex.I) / (f z + Complex.I)) (polySet n) := by
  simp_rw [div_eq_mul_inv]
  exact (hf.fun_sub (differentiableOn_const Complex.I)).fun_mul
    ((hf.fun_add (differentiableOn_const Complex.I)).fun_inv
      fun z hz ↦ add_I_ne_zero_of_mem_upperHalfPlaneSet (hmaps hz))

private theorem mapsTo_cayley_comp_ball {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hmaps : MapsTo f (polySet n) upperHalfPlaneSet) :
    MapsTo (fun z ↦ (f z - Complex.I) / (f z + Complex.I)) (polySet n) (ball 0 1) :=
  TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo.comp hmaps

private theorem tendstoLocallyUniformlyOn_differentiableOn_polySet {n : ℕ}
    {F : ℕ → (Fin n → ℂ) → ℂ} {g : (Fin n → ℂ) → ℂ}
    (hg : TendstoLocallyUniformlyOn F g atTop (polySet n))
    (hF : ∀ k, DifferentiableOn ℂ (F k) (polySet n)) :
    DifferentiableOn ℂ g (polySet n) := by
  intro z hz
  obtain ⟨r, hr, hsub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp ((isOpen_polySet n).mem_nhds hz)
  have hunif_cl : TendstoUniformlyOn F g atTop (closedBall z r) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_polySet n)).mp hg
      (closedBall z r) hsub (isCompact_closedBall z r)
  have hunif : TendstoUniformlyOn F g atTop (ball z r) :=
    hunif_cl.mono ball_subset_closedBall
  have hdiff : ∀ k, DifferentiableOn ℂ (F k) (ball z r) :=
    fun k ↦ (hF k).mono (ball_subset_closedBall.trans hsub)
  have hgb : DifferentiableOn ℂ g (ball z r) :=
    hunif.differentiableOn (Eventually.of_forall hdiff) isOpen_ball
  exact (hgb.differentiableAt (ball_mem_nhds z hr)).differentiableWithinAt

/-- **Cayley equicontinuity on the poly-plane.** Any family of holomorphic maps from
`polySet n` into `upperHalfPlaneSet` becomes equicontinuous on `polySet n` after composing
with the Cayley transform `w ↦ (w - i) / (w + i)`. -/
theorem equicontinuousOn_cayley_comp_of_mapsTo {n : ℕ} {ι : Type*}
    {F : ι → (Fin n → ℂ) → ℂ}
    (hFdiff : ∀ i, DifferentiableOn ℂ (F i) (polySet n))
    (hFmaps : ∀ i, MapsTo (F i) (polySet n) upperHalfPlaneSet) :
    EquicontinuousOn (fun i z ↦ (F i z - Complex.I) / (F i z + Complex.I)) (polySet n) := by
  intro z₀ hz₀
  refine EquicontinuousAt.equicontinuousWithinAt ?_ (polySet n)
  obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.mp (isOpen_polySet n) z₀ hz₀
  refine Metric.equicontinuousAt_of_continuity_modulus (fun z ↦ (2 / δ) * dist z₀ z) ?_ _ ?_
  · have hcont : Continuous fun z : Fin n → ℂ ↦ (2 / δ) * dist z₀ z :=
      continuous_const.mul (continuous_const.dist continuous_id)
    simpa using hcont.tendsto z₀
  · filter_upwards [ball_mem_nhds z₀ hδ] with z hz i
    let G : (Fin n → ℂ) → ℂ := fun w ↦ (F i w - Complex.I) / (F i w + Complex.I)
    have hGdiff : DifferentiableOn ℂ G (ball z₀ δ) :=
      (differentiableOn_cayley_comp (hFdiff i) (hFmaps i)).mono hδsub
    have hGmaps : MapsTo G (ball z₀ δ) (closedBall (G z₀) 2) := by
      intro w hw
      have hw' : G w ∈ ball (0 : ℂ) 1 := mapsTo_cayley_comp_ball (hFmaps i) (hδsub hw)
      have hz₀' : G z₀ ∈ ball (0 : ℂ) 1 := mapsTo_cayley_comp_ball (hFmaps i) hz₀
      rw [mem_closedBall]
      calc
        dist (G w) (G z₀) ≤ dist (G w) 0 + dist 0 (G z₀) := dist_triangle _ _ _
        _ = ‖G w‖ + ‖G z₀‖ := by simp [dist_zero_right, dist_zero_left]
        _ ≤ 1 + 1 := add_le_add (mem_ball_zero_iff.mp hw').le (mem_ball_zero_iff.mp hz₀').le
        _ = 2 := by norm_num
    have hdist := Complex.dist_le_div_mul_dist_of_mapsTo_ball hGdiff hGmaps hz
    rw [dist_comm (G z₀) (G z), dist_comm z₀ z]
    exact hdist

/-- **Pointwise convergence implies locally uniform convergence on `polySet n`.** A sequence of
holomorphic maps eventually defined and holomorphic on `polySet n` with values in
`upperHalfPlaneSet` that converges pointwise to a continuous map into `upperHalfPlaneSet`
converges locally uniformly on `polySet n`. -/
theorem tendstoLocallyUniformlyOn_of_tendsto_polySet {n : ℕ} {F : ℕ → (Fin n → ℂ) → ℂ}
    {h : (Fin n → ℂ) → ℂ}
    (hFdiff : ∀ᶠ j in atTop, DifferentiableOn ℂ (F j) (polySet n))
    (hFmaps : ∀ᶠ j in atTop, MapsTo (F j) (polySet n) upperHalfPlaneSet)
    (hmaps : MapsTo h (polySet n) upperHalfPlaneSet)
    (hh_cont : ContinuousOn h (polySet n))
    (hpoint : ∀ z ∈ polySet n, Tendsto (fun j ↦ F j z) atTop (𝓝 (h z))) :
    TendstoLocallyUniformlyOn F h atTop (polySet n) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hFdiff.and hFmaps)
  let F' : ℕ → (Fin n → ℂ) → ℂ := fun k ↦ F (k + N)
  have hF'diff : ∀ k, DifferentiableOn ℂ (F' k) (polySet n) :=
    fun k ↦ (hN (k + N) (Nat.le_add_left N k)).1
  have hF'maps : ∀ k, MapsTo (F' k) (polySet n) upperHalfPlaneSet :=
    fun k ↦ (hN (k + N) (Nat.le_add_left N k)).2
  let ψ : ℂ → ℂ := fun w ↦ (w - Complex.I) / (w + Complex.I)
  let ψInv : ℂ → ℂ := fun u ↦ Complex.I * (1 + u) / (1 - u)
  let G : ℕ → (Fin n → ℂ) → ℂ := fun k z ↦ ψ (F' k z)
  let g : (Fin n → ℂ) → ℂ := fun z ↦ ψ (h z)
  have hequi : EquicontinuousOn G (polySet n) :=
    equicontinuousOn_cayley_comp_of_mapsTo hF'diff hF'maps
  have hGpoint : ∀ z ∈ polySet n, Tendsto (fun k ↦ G k z) atTop (𝓝 (g z)) := by
    intro z hz
    have hcontAt : ContinuousAt ψ (h z) :=
      (continuousAt_id.sub continuousAt_const).div (continuousAt_id.add continuousAt_const)
        (add_I_ne_zero_of_mem_upperHalfPlaneSet (hmaps hz))
    exact hcontAt.tendsto.comp ((hpoint z hz).comp (tendsto_add_atTop_nat N))
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_polySet n)]
  intro K hKsub hK
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp [TendstoUniformlyOn]
  have hGunif : TendstoUniformlyOn G g atTop K := by
    have : CompactSpace K := isCompact_iff_compactSpace.mp hK
    have heqK : Equicontinuous (K.domRestrict ∘ G) :=
      (equicontinuous_restrict_iff G).2 (hequi.mono hKsub)
    rw [tendstoUniformlyOn_iff_restrict]
    exact UniformFun.tendsto_iff_tendstoUniformly.1
      ((heqK.tendsto_uniformFun_iff_pi atTop (K.domRestrict g)).2
        (tendsto_pi_nhds.2 fun z ↦ hGpoint z (hKsub z.2)))
  have hg_cont : ContinuousOn g K := by
    refine (hh_cont.mono hKsub).sub continuousOn_const |>.div
      ((hh_cont.mono hKsub).add continuousOn_const) fun z hz ↦ ?_
    exact add_I_ne_zero_of_mem_upperHalfPlaneSet (hmaps (hKsub hz))
  obtain ⟨z₀, hz₀K, hz₀max⟩ := hK.exists_isMaxOn hKne hg_cont.norm
  have hgz₀_lt : ‖g z₀‖ < 1 :=
    mem_ball_zero_iff.mp (mapsTo_cayley_comp_ball hmaps (hKsub hz₀K))
  let r : ℝ := (‖g z₀‖ + 1) / 2
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have hgz₀_lt_r : ‖g z₀‖ < r := by dsimp [r]; linarith
  have hψInv_cont : ContinuousOn ψInv (closedBall 0 r) := by
    refine (continuousOn_const.mul (continuousOn_const.add continuousOn_id)).div
      (continuousOn_const.sub continuousOn_id) fun u hu ↦ sub_ne_zero.mpr ?_
    intro hu1
    have hnorm : ‖u‖ ≤ r := mem_closedBall_zero_iff.mp hu
    rw [← hu1, norm_one] at hnorm
    linarith
  have hψInv_unif : UniformContinuousOn ψInv (closedBall 0 r) :=
    (isCompact_closedBall 0 r).uniformContinuousOn_of_continuous hψInv_cont
  have hF'unif : TendstoUniformlyOn F' h atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδunif⟩ := Metric.uniformContinuousOn_iff.mp hψInv_unif ε hε
    let η : ℝ := min δ (r - ‖g z₀‖)
    have hη : 0 < η := lt_min hδ (sub_pos.mpr hgz₀_lt_r)
    obtain ⟨M, hM⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hGunif) η hη)
    refine eventually_atTop.mpr ⟨M, fun k hk z hzK ↦ ?_⟩
    have hGdist : dist (g z) (G k z) < η := hM k hk z hzK
    have hg_mem : g z ∈ closedBall (0 : ℂ) r := by
      rw [mem_closedBall_zero_iff]
      exact (hz₀max hzK).out.trans hgz₀_lt_r.le
    have hG_mem : G k z ∈ closedBall (0 : ℂ) r := by
      rw [mem_closedBall_zero_iff]
      have h1 : dist (G k z) (g z) < r - ‖g z₀‖ :=
        (dist_comm (g z) (G k z) ▸ hGdist).trans_le (min_le_right _ _)
      have hnorm : ‖G k z‖ < r := by
        calc
          ‖G k z‖ ≤ ‖G k z - g z‖ + ‖g z‖ := norm_le_norm_sub_add (G k z) (g z)
          _ = ‖g z‖ + dist (G k z) (g z) := by rw [dist_eq_norm, add_comm]
          _ < ‖g z₀‖ + (r - ‖g z₀‖) := add_lt_add_of_le_of_lt (hz₀max hzK) h1
          _ = r := by ring
      exact hnorm.le
    have hFG : ψInv (G k z) = F' k z :=
      TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub
        (add_I_ne_zero_of_mem_upperHalfPlaneSet (hF'maps k (hKsub hzK)))
    have hhg : ψInv (g z) = h z :=
      TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub
        (add_I_ne_zero_of_mem_upperHalfPlaneSet (hmaps (hKsub hzK)))
    rw [← hFG, ← hhg]
    exact hδunif (g z) hg_mem (G k z) hG_mem (hGdist.trans_le (min_le_left _ _))
  rw [Metric.tendstoUniformlyOn_iff] at hF'unif ⊢
  intro ε hε
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hF'unif ε hε)
  refine eventually_atTop.mpr ⟨M + N, fun j hj z hzK ↦ ?_⟩
  have hsub : j - N + N = j := Nat.sub_add_cancel (le_trans (Nat.le_add_left N M) hj)
  rw [← hsub]
  exact hM (j - N) (Nat.le_sub_of_add_le hj) z hzK

/-- **Montel normal-family selection on `polySet n`.** A sequence of holomorphic maps
`polySet n → upperHalfPlaneSet` fixing `diag n Complex.I ↦ Complex.I` has a subsequence
converging locally uniformly on `polySet n` to a holomorphic map
`polySet n → upperHalfPlaneSet`. -/
theorem exists_subseq_tendstoLocallyUniformlyOn_polySet {n : ℕ} {F : ℕ → (Fin n → ℂ) → ℂ}
    (hFdiff : ∀ k, DifferentiableOn ℂ (F k) (polySet n))
    (hFmaps : ∀ k, MapsTo (F k) (polySet n) upperHalfPlaneSet)
    (hfix : ∀ k, F k (diag n Complex.I) = Complex.I) :
    ∃ (φ : ℕ → ℕ) (h : (Fin n → ℂ) → ℂ), StrictMono φ ∧
      DifferentiableOn ℂ h (polySet n) ∧ MapsTo h (polySet n) upperHalfPlaneSet ∧
      TendstoLocallyUniformlyOn (fun k ↦ F (φ k)) h atTop (polySet n) := by
  classical
  let G : ℕ → (Fin n → ℂ) → ℂ := fun k z ↦ (F k z - Complex.I) / (F k z + Complex.I)
  have hGdiff : ∀ k, DifferentiableOn ℂ (G k) (polySet n) :=
    fun k ↦ differentiableOn_cayley_comp (hFdiff k) (hFmaps k)
  have hGmaps : ∀ k, MapsTo (G k) (polySet n) (ball 0 1) :=
    fun k ↦ mapsTo_cayley_comp_ball (hFmaps k)
  have hequi : EquicontinuousOn G (polySet n) :=
    equicontinuousOn_cayley_comp_of_mapsTo hFdiff hFmaps
  let gMap : ℕ → C(↥(polySet n), ℂ) := fun k ↦
    ⟨(polySet n).domRestrict (G k), (hGdiff k).continuousOn.domRestrict⟩
  have : LocallyCompactSpace (↥(polySet n)) := (isOpen_polySet n).locallyCompactSpace
  have heqMap : Equicontinuous fun k ↦ ⇑(gMap k) :=
    (equicontinuous_restrict_iff G).2 hequi
  have hcpt : IsCompact (closure (range gMap)) := by
    refine ArzelaAscoli.isCompact_closure_range_of_equicontinuous heqMap fun x ↦ ?_
    refine ⟨closedBall 0 1, isCompact_closedBall 0 1, fun k ↦ ?_⟩
    exact ball_subset_closedBall (hGmaps k x.2)
  obtain ⟨a, -, φ, hφ, hconv⟩ := hcpt.tendsto_subseq (x := gMap) fun k ↦ subset_closure ⟨k, rfl⟩
  let g : (Fin n → ℂ) → ℂ := fun z ↦ if hz : z ∈ polySet n then a ⟨z, hz⟩ else 0
  have hlim : (g ∘ (Subtype.val : ↥(polySet n) → Fin n → ℂ)) = fun x ↦ a x := by
    funext x
    dsimp only [g, Function.comp_def]
    split_ifs with hnx
    · rfl
    · exact absurd x.2 hnx
  have hconvOn : TendstoLocallyUniformlyOn (fun k ↦ G (φ k)) g atTop (polySet n) := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe, hlim]
    exact ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hconv
  have hgdiff : DifferentiableOn ℂ g (polySet n) :=
    tendstoLocallyUniformlyOn_differentiableOn_polySet hconvOn fun k ↦ hGdiff (φ k)
  have hg_le : ∀ z ∈ polySet n, ‖g z‖ ≤ 1 := by
    intro z hz
    have hpt : Tendsto (fun k ↦ G (φ k) z) atTop (𝓝 (g z)) := hconvOn.tendsto_at hz
    exact mem_closedBall_zero_iff.mp
      (isClosed_closedBall.mem_of_tendsto hpt (Eventually.of_forall fun k ↦
        ball_subset_closedBall (hGmaps (φ k) hz)))
  have hdiag : diag n Complex.I ∈ polySet n := diag_mem_polySet (by simp)
  have hg_diag : g (diag n Complex.I) = 0 := by
    have hpt : Tendsto (fun k ↦ G (φ k) (diag n Complex.I)) atTop (𝓝 (g (diag n Complex.I))) :=
      hconvOn.tendsto_at hdiag
    have hzero : (fun k ↦ G (φ k) (diag n Complex.I)) = fun _ ↦ 0 := by
      funext k
      simp [G, hfix (φ k)]
    rw [hzero] at hpt
    exact tendsto_nhds_unique hpt tendsto_const_nhds
  have hg_lt : ∀ z ∈ polySet n, ‖g z‖ < 1 := by
    intro z hz
    refine lt_of_le_of_ne (hg_le z hz) fun heq ↦ ?_
    have hmax : IsMaxOn (norm ∘ g) (polySet n) z := by
      intro w hw
      simpa [Function.comp_apply, heq] using hg_le w hw
    have hconst := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
      (isPreconnected_polySet n) (isOpen_polySet n) hgdiff hz hmax hdiag
    simp only [Function.comp_apply, Function.const_apply, hg_diag, norm_zero, heq] at hconst
    norm_num at hconst
  let h : (Fin n → ℂ) → ℂ := fun z ↦ Complex.I * (1 + g z) / (1 - g z)
  have hhdiff : DifferentiableOn ℂ h (polySet n) := by
    have hmul : DifferentiableOn ℂ (fun z ↦ Complex.I * (1 + g z) * (1 - g z)⁻¹) (polySet n) := by
      refine (((differentiableOn_const (1 : ℂ)).fun_add hgdiff).const_mul Complex.I).fun_mul
        (((differentiableOn_const (1 : ℂ)).fun_sub hgdiff).fun_inv fun z hz hzero ↦ ?_)
      have hgz1 : g z = 1 := (sub_eq_zero.mp hzero).symm
      have := hg_lt z hz
      rw [hgz1, norm_one] at this
      exact lt_irrefl 1 this
    exact hmul.congr fun z _ ↦ (div_eq_mul_inv _ _).symm
  have hhmaps : MapsTo h (polySet n) upperHalfPlaneSet := fun z hz ↦
    TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo (mem_ball_zero_iff.mpr (hg_lt z hz))
  have hpt_F : ∀ z ∈ polySet n, Tendsto (fun k ↦ F (φ k) z) atTop (𝓝 (h z)) := by
    intro z hz
    have hne : 1 - g z ≠ 0 := by
      intro hzero
      have hgz1 : g z = 1 := (sub_eq_zero.mp hzero).symm
      have := hg_lt z hz
      rw [hgz1, norm_one] at this
      exact lt_irrefl 1 this
    have hcont : ContinuousAt (fun u : ℂ ↦ Complex.I * (1 + u) / (1 - u)) (g z) :=
      (continuousAt_const.mul (continuousAt_const.add continuousAt_id)).div
        (continuousAt_const.sub continuousAt_id) hne
    have hlim' : Tendsto (fun k ↦ Complex.I * (1 + G (φ k) z) / (1 - G (φ k) z)) atTop
        (𝓝 (h z)) :=
      hcont.tendsto.comp (hconvOn.tendsto_at hz)
    refine hlim'.congr fun k ↦ ?_
    exact TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub
      (add_I_ne_zero_of_mem_upperHalfPlaneSet (hFmaps (φ k) hz))
  exact ⟨φ, h, hφ, hhdiff, hhmaps,
    tendstoLocallyUniformlyOn_of_tendsto_polySet (Eventually.of_forall fun k ↦ hFdiff (φ k))
      (Eventually.of_forall fun k ↦ hFmaps (φ k)) hhmaps hhdiff.continuousOn hpt_F⟩

end NormalFamilies

/-! ### Translation invariance from rescaled limits -/

section TranslationInvariance

private theorem add_diag_ofReal_mem_polySet {n : ℕ} {z : Fin n → ℂ} (hz : z ∈ polySet n)
    (s : ℝ) : z + diag n (s : ℂ) ∈ polySet n := by
  rw [mem_polySet_iff] at hz ⊢
  intro j
  simpa [diag_apply] using hz j

private theorem pos_smul_mem_polySet {n : ℕ} {z : Fin n → ℂ} (hz : z ∈ polySet n)
    {r : ℝ} (hr : 0 < r) : r • z ∈ polySet n := by
  rw [mem_polySet_iff] at hz ⊢
  intro j
  simpa [Complex.real_smul] using mul_pos hr (hz j)

private theorem eq_add_nat_mul_of_add_const {n : ℕ} {f : (Fin n → ℂ) → ℂ} {c : ℝ}
    (hper : ∀ z ∈ polySet n, f (z + diag n (c : ℂ)) = f z + (c : ℂ))
    {z : Fin n → ℂ} (hz : z ∈ polySet n) (ℓ : ℕ) :
    f (z + diag n (((ℓ : ℝ) * c) : ℂ)) = f z + (((ℓ : ℝ) * c) : ℂ) := by
  induction ℓ with
  | zero =>
    have h0 : diag n (0 : ℂ) = 0 := by ext j; simp
    simp [h0]
  | succ k ih =>
    have hstep : z + diag n ((((k + 1 : ℕ) : ℝ) * c) : ℂ) =
        (z + diag n (((k : ℝ) * c) : ℂ)) + diag n (c : ℂ) := by
      ext j
      simp only [Pi.add_apply, diag_apply]
      push_cast
      ring
    have hmem : z + diag n (((k : ℝ) * c) : ℂ) ∈ polySet n := by
      rw [← Complex.ofReal_mul]
      exact add_diag_ofReal_mem_polySet hz ((k : ℝ) * c)
    have hper_k := hper (z + diag n (((k : ℝ) * c) : ℂ)) hmem
    rw [hstep, hper_k, ih]
    push_cast
    ring

/-- **Discrete-to-continuous translation invariance.** If a holomorphic map
`f : polySet n → upperHalfPlaneSet` is invariant under diagonal translation by `c > 0` and
`(t j)⁻¹ * f (t j • z)` converges pointwise on `polySet n` to a holomorphic map
`h : polySet n → upperHalfPlaneSet` as `t j → ∞`, then `h` is invariant under diagonal
translation by every `s : ℝ`. -/
theorem eq_add_real_of_tendsto_div_of_add_const {n : ℕ} {f h : (Fin n → ℂ) → ℂ} {c : ℝ}
    (hc : 0 < c) (hf : DifferentiableOn ℂ f (polySet n))
    (hmaps_f : MapsTo f (polySet n) upperHalfPlaneSet)
    (hper : ∀ z ∈ polySet n, f (z + diag n (c : ℂ)) = f z + (c : ℂ))
    (hh : DifferentiableOn ℂ h (polySet n))
    (hmaps_h : MapsTo h (polySet n) upperHalfPlaneSet)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (hlim : ∀ z ∈ polySet n, Tendsto (fun j ↦ (t j : ℂ)⁻¹ * f (t j • z)) atTop (𝓝 (h z)))
    {z : Fin n → ℂ} (hz : z ∈ polySet n) (s : ℝ) :
    h (z + diag n (s : ℂ)) = h z + (s : ℂ) := by
  have hpos_aux : ∀ (w : Fin n → ℂ), w ∈ polySet n → ∀ r : ℝ, 0 < r →
      h (w + diag n (r : ℂ)) = h w + (r : ℂ) := by
    intro w hw r hr
    let F : ℕ → (Fin n → ℂ) → ℂ := fun j u ↦ (t j : ℂ)⁻¹ * f (t j • u)
    have hFdiff : ∀ᶠ j in atTop, DifferentiableOn ℂ (F j) (polySet n) := by
      filter_upwards [ht.eventually (eventually_gt_atTop 0)] with j hj
      have hsmul : Differentiable ℂ (fun u : Fin n → ℂ ↦ t j • u) := by
        have hfn : (fun u : Fin n → ℂ ↦ t j • u) = fun u ↦ (t j : ℂ) • u := by
          ext u k
          simp [Complex.real_smul]
        rw [hfn]
        exact differentiable_id.const_smul (t j : ℂ)
      exact (hf.comp hsmul.differentiableOn fun u hu ↦ pos_smul_mem_polySet hu hj).const_mul _
    have hFmaps : ∀ᶠ j in atTop, MapsTo (F j) (polySet n) upperHalfPlaneSet := by
      filter_upwards [ht.eventually (eventually_gt_atTop 0)] with j hj u hu
      have hfm : 0 < (f (t j • u)).im := hmaps_f (pos_smul_mem_polySet hu hj)
      have him : (F j u).im = (t j)⁻¹ * (f (t j • u)).im := by
        simp [F, Complex.mul_im, Complex.inv_im, Complex.inv_re, Complex.ofReal_im]
      change 0 < (F j u).im
      rw [him]
      exact mul_pos (inv_pos.mpr hj) hfm
    have hloc : TendstoLocallyUniformlyOn F h atTop (polySet n) :=
      tendstoLocallyUniformlyOn_of_tendsto_polySet hFdiff hFmaps hmaps_h hh.continuousOn hlim
    let ℓ : ℕ → ℕ := fun j ↦ Nat.floor (t j * r / c)
    let q : ℕ → ℝ := fun j ↦ t j * r - (ℓ j : ℝ) * c
    have hq_nonneg : ∀ᶠ j in atTop, 0 ≤ q j := by
      filter_upwards [ht.eventually (eventually_gt_atTop 0)] with j hj
      have hle : (ℓ j : ℝ) ≤ t j * r / c :=
        Nat.floor_le (div_nonneg (mul_nonneg hj.le hr.le) hc.le)
      have hmul : (ℓ j : ℝ) * c ≤ t j * r := (le_div_iff₀ hc).mp hle
      dsimp [q]
      linarith
    have hq_lt : ∀ᶠ j in atTop, q j < c := by
      filter_upwards [ht.eventually (eventually_gt_atTop 0)] with j _
      have hlt : t j * r / c < (ℓ j : ℝ) + 1 := Nat.lt_floor_add_one _
      have hmul : t j * r < ((ℓ j : ℝ) + 1) * c := (div_lt_iff₀ hc).mp hlt
      dsimp [q]
      linarith
    let wseq : ℕ → Fin n → ℂ := fun j ↦ w + diag n ((q j / t j : ℝ) : ℂ)
    have hqt_zero : Tendsto (fun j ↦ q j / t j) atTop (𝓝 0) := by
      have hzero : Tendsto (fun j ↦ c / t j) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ht
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero ?_ ?_
      · filter_upwards [hq_nonneg, ht.eventually (eventually_gt_atTop 0)] with j hqn htj
        exact div_nonneg hqn htj.le
      · filter_upwards [hq_lt, ht.eventually (eventually_gt_atTop 0)] with j hql htj
        exact div_le_div_of_nonneg_right hql.le htj.le
    have hwseq_lim : Tendsto wseq atTop (𝓝[polySet n] w) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hdiag0 : Tendsto (fun j ↦ diag n ((q j / t j : ℝ) : ℂ)) atTop (𝓝 0) := by
          have h0 : diag n ((0 : ℝ) : ℂ) = 0 := by ext k; simp
          rw [← h0]
          exact (continuous_diag n).continuousAt.tendsto.comp
            (Complex.continuous_ofReal.continuousAt.tendsto.comp hqt_zero)
        simpa [wseq] using tendsto_const_nhds.add hdiag0
      · exact Eventually.of_forall fun j ↦ add_diag_ofReal_mem_polySet hw _
    have hF_wseq : Tendsto (fun j ↦ F j (wseq j)) atTop (𝓝 (h w)) :=
      hloc.tendsto_comp (hh.continuousOn w hw) hw hwseq_lim
    have hrem : Tendsto (fun j ↦ (((ℓ j : ℝ) * c / t j : ℝ) : ℂ)) atTop (𝓝 (r : ℂ)) := by
      have hreal : Tendsto (fun j ↦ (ℓ j : ℝ) * c / t j) atTop (𝓝 r) := by
        have hsub : Tendsto (fun j ↦ r - q j / t j) atTop (𝓝 (r - 0)) :=
          tendsto_const_nhds.sub hqt_zero
        rw [sub_zero] at hsub
        refine hsub.congr' ?_
        filter_upwards [ht.eventually (eventually_gt_atTop 0)] with j hj
        dsimp [q]
        field_simp [hj.ne']
        ring
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
    have hrhs : Tendsto (fun j ↦ F j (w + diag n (r : ℂ))) atTop (𝓝 (h w + (r : ℂ))) := by
      refine (hF_wseq.add hrem).congr' ?_
      filter_upwards [ht.eventually (eventually_gt_atTop 0)] with j hj
      have htj_ne : (t j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hj.ne'
      have hsplit : t j • (w + diag n (r : ℂ)) =
          t j • wseq j + diag n (((ℓ j : ℝ) * c) : ℂ) := by
        ext k
        simp only [Pi.smul_apply, Pi.add_apply, diag_apply, Complex.real_smul, wseq]
        dsimp [q]
        push_cast
        field_simp [htj_ne]
        ring
      have hmem_j : t j • wseq j ∈ polySet n :=
        pos_smul_mem_polySet (add_diag_ofReal_mem_polySet hw _) hj
      have hper_j := eq_add_nat_mul_of_add_const hper hmem_j (ℓ j)
      change F j (wseq j) + (((ℓ j : ℝ) * c / t j : ℝ) : ℂ) = F j (w + diag n (r : ℂ))
      dsimp [F]
      rw [hsplit, hper_j]
      push_cast
      field_simp [htj_ne]
    have hlhs : Tendsto (fun j ↦ F j (w + diag n (r : ℂ))) atTop
        (𝓝 (h (w + diag n (r : ℂ)))) :=
      hlim (w + diag n (r : ℂ)) (add_diag_ofReal_mem_polySet hw r)
    exact tendsto_nhds_unique hlhs hrhs
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hneg : 0 < -s := neg_pos.mpr hs
    have hback := hpos_aux (z + diag n (s : ℂ)) (add_diag_ofReal_mem_polySet hz s) (-s) hneg
    have hsum : (z + diag n (s : ℂ)) + diag n ((-s : ℝ) : ℂ) = z := by
      ext k
      simp
    rw [hsum, Complex.ofReal_neg] at hback
    linear_combination -hback
  · have h0 : diag n (0 : ℂ) = 0 := by ext k; simp
    simp [h0]
  · exact hpos_aux z hz s hs

end TranslationInvariance

/-! ### Linear-growth Liouville theorem in several complex variables -/

section EntireLinearGrowth

/-- **Several-variable linear-growth Liouville theorem (`‖·‖` form).** An entire function
`f : (Fin n → ℂ) → ℂ` satisfying `(f z).re ≤ A * ‖z‖ + B` with `0 < A` and `0 < B` is affine. -/
theorem exists_affine_eq_of_re_le_norm {n : ℕ} {f : (Fin n → ℂ) → ℂ} (hf : Differentiable ℂ f)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hbound : ∀ z : Fin n → ℂ, (f z).re ≤ A * ‖z‖ + B) :
    ∃ (α₀ : ℂ) (α : Fin n → ℂ), ∀ z : Fin n → ℂ, f z = α₀ + ∑ j : Fin n, α j * z j := by
  refine ⟨f 0, fun j ↦ fderiv ℂ f 0 (Pi.single j 1), fun z ↦ ?_⟩
  let g : ℂ → ℂ := fun w ↦ f (w • z)
  have hg : Differentiable ℂ g := hf.comp (differentiable_id.smul_const z)
  have hderiv : deriv g 0 = fderiv ℂ f 0 z := by
    have hline : HasDerivAt (fun w : ℂ ↦ w • z) z 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const z
    have hcomp : HasDerivAt g (fderiv ℂ f 0 z) 0 := by
      have hf0 : HasFDerivAt f (fderiv ℂ f 0) ((0 : ℂ) • z) := by
        simpa using (hf 0).hasFDerivAt
      exact hf0.comp_hasDerivAt 0 hline
    exact hcomp.deriv
  have hlin_bound : ∃ C : ℝ, ∀ w : ℂ, ‖g w‖ ≤ C * (1 + ‖w‖) := by
    refine ⟨4 * A * ‖z‖ + 2 * B + 3 * ‖f 0‖, fun w ↦ ?_⟩
    set R : ℝ := 2 * (‖w‖ + 1)
    have hR : 0 < R := by positivity
    have hwR : w ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff]
      linarith [norm_nonneg w]
    set M : ℝ := A * ‖z‖ * R + B
    have hM : 0 < M := by positivity
    have hre : MapsTo g (ball (0 : ℂ) R) {u : ℂ | u.re ≤ M} := by
      intro u hu
      have huR : ‖u‖ < R := mem_ball_zero_iff.mp hu
      calc
        (g u).re = (f (u • z)).re := rfl
        _ ≤ A * ‖u • z‖ + B := hbound (u • z)
        _ = A * (‖u‖ * ‖z‖) + B := by rw [norm_smul]
        _ ≤ A * (R * ‖z‖) + B := by gcongr
        _ = M := by ring
    have hbc := Complex.borelCaratheodory hM hg.differentiableOn hre hR hwR
    have hden : 0 < R - ‖w‖ := by
      have : R - ‖w‖ = ‖w‖ + 2 := by dsimp [R]; ring
      linarith [norm_nonneg w]
    have h1 : ‖w‖ / (R - ‖w‖) ≤ 1 := by
      rw [div_le_one hden]
      dsimp [R]
      linarith [norm_nonneg w]
    have h2 : (R + ‖w‖) / (R - ‖w‖) ≤ 3 := by
      rw [div_le_iff₀ hden]
      dsimp [R]
      linarith [norm_nonneg w]
    have hg0 : g 0 = f 0 := by simp [g]
    rw [hg0] at hbc
    calc
      ‖g w‖ ≤ 2 * M * ‖w‖ / (R - ‖w‖) + ‖f 0‖ * (R + ‖w‖) / (R - ‖w‖) := hbc
      _ = 2 * M * (‖w‖ / (R - ‖w‖)) + ‖f 0‖ * ((R + ‖w‖) / (R - ‖w‖)) := by ring
      _ ≤ 2 * M * 1 + ‖f 0‖ * 3 := by gcongr
      _ = 4 * A * ‖z‖ * (1 + ‖w‖) + 2 * B + 3 * ‖f 0‖ := by dsimp [M, R]; ring
      _ ≤ (4 * A * ‖z‖ + 2 * B + 3 * ‖f 0‖) * (1 + ‖w‖) := by
        have hw1 : 1 ≤ 1 + ‖w‖ := by linarith [norm_nonneg w]
        nlinarith [norm_nonneg (f 0)]
  have h1 := Complex.eq_deriv_zero_mul_add_of_norm_le hg hlin_bound 1
  have hz_sum : z = ∑ j : Fin n, z j • Pi.single j (1 : ℂ) := by
    ext k
    simp [Pi.single_apply]
  have hfderiv_sum : fderiv ℂ f 0 z = ∑ j : Fin n, fderiv ℂ f 0 (Pi.single j 1) * z j := by
    conv_lhs => rw [hz_sum]
    simp [map_sum, map_smul, smul_eq_mul, mul_comm]
  calc
    f z = g 1 := by simp [g]
    _ = deriv g 0 * 1 + g 0 := h1
    _ = f 0 + fderiv ℂ f 0 z := by simp [g, hderiv, add_comm]
    _ = f 0 + ∑ j : Fin n, fderiv ℂ f 0 (Pi.single j 1) * z j := by rw [hfderiv_sum]

/-- **Several-variable linear-growth Liouville theorem (`sup'` form).** An entire function
`f : (Fin n → ℂ) → ℂ` (`1 ≤ n`) satisfying `(f z).re ≤ A * max_j ‖z j‖ + B` with `0 < A` and
`0 < B` is affine. -/
theorem exists_affine_eq_of_re_le_sup' {n : ℕ} (hn : 1 ≤ n) {f : (Fin n → ℂ) → ℂ}
    (hf : Differentiable ℂ f) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hbound : ∀ z : Fin n → ℂ, (f z).re ≤ A * Finset.univ.sup'
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) (fun j ↦ ‖z j‖) + B) :
    ∃ (α₀ : ℂ) (α : Fin n → ℂ), ∀ z : Fin n → ℂ, f z = α₀ + ∑ j : Fin n, α j * z j := by
  refine exists_affine_eq_of_re_le_norm hf hA hB fun z ↦ ?_
  simpa [pi_norm_eq_sup' hn z] using hbound z

end EntireLinearGrowth

/-! ### Characterization of translation-invariant maps `polySet n → upperHalfPlaneSet` -/

section TranslationCharacterization

private theorem snoc_add_diag_convex {m : ℕ} (w : Fin m → ℂ) :
    Convex ℝ {ζ : ℂ | Fin.snoc w (0 : ℂ) + diag (m + 1) ζ ∈ polySet (m + 1)} := by
  intro ζ₁ hζ₁ ζ₂ hζ₂ a b ha hb hab
  let v : Fin (m + 1) → ℂ := Fin.snoc w (0 : ℂ)
  have h1 : v + diag (m + 1) (a • ζ₁ + b • ζ₂) =
      a • (v + diag (m + 1) ζ₁) + b • (v + diag (m + 1) ζ₂) := by
    ext k
    simp only [Pi.add_apply, Pi.smul_apply, diag_apply, Complex.real_smul]
    have hsm : (a : ℂ) * v k + (b : ℂ) * v k = v k := by
      calc
        (a : ℂ) * v k + (b : ℂ) * v k = ((a + b : ℝ) : ℂ) * v k := by push_cast; ring
        _ = v k := by rw [hab, Complex.ofReal_one, one_mul]
    linear_combination -hsm
  rw [Set.mem_ofPred_eq]
  change v + diag (m + 1) (a • ζ₁ + b • ζ₂) ∈ polySet (m + 1)
  rw [h1]
  exact (convex_polySet (m + 1)) hζ₁ hζ₂ ha hb hab

private theorem snoc_add_diag_isOpen {m : ℕ} (w : Fin m → ℂ) :
    IsOpen {ζ : ℂ | Fin.snoc w (0 : ℂ) + diag (m + 1) ζ ∈ polySet (m + 1)} := by
  have hcont : Continuous (fun ζ : ℂ ↦ Fin.snoc w (0 : ℂ) + diag (m + 1) ζ) :=
    continuous_const.add (continuous_diag (m + 1))
  exact (isOpen_polySet (m + 1)).preimage hcont

private theorem snoc_add_diag_const {m : ℕ} {h : (Fin (m + 1) → ℂ) → ℂ}
    (hh : DifferentiableOn ℂ h (polySet (m + 1)))
    (hper : ∀ z ∈ polySet (m + 1), ∀ s : ℝ, h (z + diag (m + 1) (s : ℂ)) = h z + (s : ℂ))
    (w : Fin m → ℂ) {ζ₁ ζ₂ : ℂ}
    (hζ₁ : Fin.snoc w (0 : ℂ) + diag (m + 1) ζ₁ ∈ polySet (m + 1))
    (hζ₂ : Fin.snoc w (0 : ℂ) + diag (m + 1) ζ₂ ∈ polySet (m + 1)) :
    h (Fin.snoc w (0 : ℂ) + diag (m + 1) ζ₁) - ζ₁ =
      h (Fin.snoc w (0 : ℂ) + diag (m + 1) ζ₂) - ζ₂ := by
  let U : Set ℂ := {ζ : ℂ | Fin.snoc w (0 : ℂ) + diag (m + 1) ζ ∈ polySet (m + 1)}
  let ψ : ℂ → ℂ := fun ζ ↦ h (Fin.snoc w (0 : ℂ) + diag (m + 1) ζ) - ζ
  have hUopen : IsOpen U := snoc_add_diag_isOpen w
  have hUconn : IsPreconnected U := (snoc_add_diag_convex w).isPreconnected
  have hψdiff : DifferentiableOn ℂ ψ U := by
    have hmap : Differentiable ℂ (fun ζ : ℂ ↦ Fin.snoc w (0 : ℂ) + diag (m + 1) ζ) :=
      (differentiable_const _).add (differentiable_diag (m + 1))
    exact (hh.comp hmap.differentiableOn fun ζ hζ ↦ hζ).sub differentiableOn_id
  have hψderiv : ∀ ζ ∈ U, deriv ψ ζ = 0 := by
    intro ζ hζ
    have hdat : HasDerivAt ψ (deriv ψ ζ) (ζ + 0) := by
      rw [add_zero]
      exact (hψdiff.differentiableAt (hUopen.mem_nhds hζ)).hasDerivAt
    have hshift : HasDerivAt (fun u : ℂ ↦ ψ (ζ + u)) (deriv ψ ζ) 0 := by
      have hadd : HasDerivAt (fun u : ℂ ↦ ζ + u) 1 0 := (hasDerivAt_id (0 : ℂ)).const_add ζ
      have hcomp := hdat.comp 0 hadd
      rw [mul_one] at hcomp
      exact hcomp
    have hreal : HasDerivAt (fun s : ℝ ↦ ψ (ζ + (s : ℂ))) (deriv ψ ζ) 0 :=
      hshift.comp_ofReal
    have hconst : (fun s : ℝ ↦ ψ (ζ + (s : ℂ))) = fun _ ↦ ψ ζ := by
      funext s
      have harg : Fin.snoc w (0 : ℂ) + diag (m + 1) (ζ + (s : ℂ)) =
          (Fin.snoc w (0 : ℂ) + diag (m + 1) ζ) + diag (m + 1) (s : ℂ) := by
        ext k
        simp only [Pi.add_apply, diag_apply]
        ring
      dsimp only [ψ]
      rw [harg, hper _ hζ s]
      ring
    rw [hconst] at hreal
    exact hreal.unique (hasDerivAt_const (0 : ℝ) (ψ ζ))
  exact hUopen.is_const_of_deriv_eq_zero hUconn hψdiff hψderiv hζ₁ hζ₂

private theorem snoc_add_diag_mem_of_norm_sum {m : ℕ} (w : Fin m → ℂ) :
    Fin.snoc w (0 : ℂ) + diag (m + 1) (((1 + ∑ j : Fin m, ‖w j‖ : ℝ) : ℂ) * Complex.I) ∈
      polySet (m + 1) := by
  rw [mem_polySet_iff]
  intro k
  refine Fin.lastCases ?_ (fun j ↦ ?_) k
  · simp only [Pi.add_apply, Fin.snoc_last, diag_apply, zero_add, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    simp only [Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
    positivity
  · simp only [Pi.add_apply, Fin.snoc_castSucc, diag_apply, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    simp only [Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
    have hle1 : -(w j).im ≤ ‖w j‖ :=
      (neg_le_abs (w j).im).trans (Complex.abs_im_le_norm (w j))
    have hle2 : ‖w j‖ ≤ ∑ i : Fin m, ‖w i‖ :=
      Finset.single_le_sum (fun i _ ↦ norm_nonneg (w i)) (Finset.mem_univ j)
    linarith

private theorem exists_holomorphic_reduced_of_add_real {m : ℕ} {h : (Fin (m + 1) → ℂ) → ℂ}
    (hh : DifferentiableOn ℂ h (polySet (m + 1)))
    (hper : ∀ z ∈ polySet (m + 1), ∀ s : ℝ, h (z + diag (m + 1) (s : ℂ)) = h z + (s : ℂ)) :
    ∃ H : (Fin m → ℂ) → ℂ, Differentiable ℂ H ∧
      (∀ w : Fin m → ℂ, ∀ ζ : ℂ, Fin.snoc w (0 : ℂ) + diag (m + 1) ζ ∈ polySet (m + 1) →
        H w = h (Fin.snoc w (0 : ℂ) + diag (m + 1) ζ) - ζ) ∧
      ∀ z ∈ polySet (m + 1),
        h z = z (Fin.last m) + H (fun j : Fin m ↦ z (Fin.castSucc j) - z (Fin.last m)) := by
  let lam₀ : (Fin m → ℂ) → ℂ := fun w ↦ ((1 + ∑ j : Fin m, ‖w j‖ : ℝ) : ℂ) * Complex.I
  let H : (Fin m → ℂ) → ℂ := fun w ↦ h (Fin.snoc w (0 : ℂ) + diag (m + 1) (lam₀ w)) - lam₀ w
  have hH_eq : ∀ w : Fin m → ℂ, ∀ ζ : ℂ,
      Fin.snoc w (0 : ℂ) + diag (m + 1) ζ ∈ polySet (m + 1) →
      H w = h (Fin.snoc w (0 : ℂ) + diag (m + 1) ζ) - ζ := fun w ζ hζ ↦
    snoc_add_diag_const hh hper w (snoc_add_diag_mem_of_norm_sum w) hζ
  have hH_diff : Differentiable ℂ H := by
    intro w₀
    let ζ₀ : ℂ := ((2 + ∑ j : Fin m, ‖w₀ j‖ : ℝ) : ℂ) * Complex.I
    have hmem : ∀ w ∈ ball w₀ 1, Fin.snoc w (0 : ℂ) + diag (m + 1) ζ₀ ∈ polySet (m + 1) := by
      intro w hw
      rw [mem_polySet_iff]
      intro k
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · simp only [Pi.add_apply, Fin.snoc_last, diag_apply, zero_add, ζ₀, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero,
          add_zero]
        positivity
      · simp only [Pi.add_apply, Fin.snoc_castSucc, diag_apply, ζ₀, Complex.add_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero,
          add_zero]
        have hdist : ‖w j - w₀ j‖ < 1 :=
          (norm_le_pi_norm (w - w₀) j).trans_lt (mem_ball_iff_norm.mp hw)
        have hnw : ‖w j‖ < ‖w₀ j‖ + 1 := by
          have := norm_le_norm_sub_add (w j) (w₀ j)
          linarith
        have hle1 : -(w j).im ≤ ‖w j‖ :=
          (neg_le_abs (w j).im).trans (Complex.abs_im_le_norm (w j))
        have hle2 : ‖w₀ j‖ ≤ ∑ i : Fin m, ‖w₀ i‖ :=
          Finset.single_le_sum (fun i _ ↦ norm_nonneg (w₀ i)) (Finset.mem_univ j)
        linarith
    have heqOn : EqOn H (fun w ↦ h (Fin.snoc w (0 : ℂ) + diag (m + 1) ζ₀) - ζ₀) (ball w₀ 1) :=
      fun w hw ↦ hH_eq w ζ₀ (hmem w hw)
    have hsnoc_diff :
        Differentiable ℂ (fun w : Fin m → ℂ ↦ Fin.snoc w (0 : ℂ) + diag (m + 1) ζ₀) := by
      refine Differentiable.add (differentiable_pi.mpr fun k ↦ ?_) (differentiable_const _)
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · simp only [Fin.snoc_last]
        exact differentiable_const 0
      · simp only [Fin.snoc_castSucc]
        exact differentiable_apply j
    have hball_diff : DifferentiableOn ℂ
        (fun w ↦ h (Fin.snoc w (0 : ℂ) + diag (m + 1) ζ₀) - ζ₀) (ball w₀ 1) :=
      (hh.comp hsnoc_diff.differentiableOn fun w hw ↦ hmem w hw).sub (differentiableOn_const _)
    exact (hball_diff.congr heqOn).differentiableAt (ball_mem_nhds w₀ zero_lt_one)
  have hH_repr : ∀ z ∈ polySet (m + 1),
      h z = z (Fin.last m) + H (fun j : Fin m ↦ z (Fin.castSucc j) - z (Fin.last m)) := by
    intro z hz
    let w : Fin m → ℂ := fun j ↦ z (Fin.castSucc j) - z (Fin.last m)
    have hdecomp : Fin.snoc w (0 : ℂ) + diag (m + 1) (z (Fin.last m)) = z := by
      ext k
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · simp [diag_apply]
      · simp [w, diag_apply]
    have hHw := hH_eq w (z (Fin.last m)) (by rwa [hdecomp])
    rw [hdecomp] at hHw
    linear_combination -hHw
  exact ⟨H, hH_diff, hH_eq, hH_repr⟩

private theorem exists_complex_affine_of_add_real {m : ℕ} {h : (Fin (m + 1) → ℂ) → ℂ}
    (hh : DifferentiableOn ℂ h (polySet (m + 1)))
    (hmaps : MapsTo h (polySet (m + 1)) upperHalfPlaneSet)
    (hper : ∀ z ∈ polySet (m + 1), ∀ s : ℝ, h (z + diag (m + 1) (s : ℂ)) = h z + (s : ℂ)) :
    ∃ (a₀ : ℂ) (β : Fin (m + 1) → ℂ), (∑ k : Fin (m + 1), β k = 1) ∧
      ∀ z ∈ polySet (m + 1), h z = a₀ + ∑ k : Fin (m + 1), β k * z k := by
  obtain ⟨H, hH_diff, hH_eq, hH_repr⟩ := exists_holomorphic_reduced_of_add_real hh hper
  have hH0_im : 0 ≤ (H 0).im := by
    by_contra hlt
    push Not at hlt
    have hpos : 0 < (-(H 0).im) / 2 := by linarith
    let z : Fin (m + 1) → ℂ := diag (m + 1) (((-(H 0).im / 2 : ℝ) : ℂ) * Complex.I)
    have hz : z ∈ polySet (m + 1) := by
      refine diag_mem_polySet ?_
      simp [Complex.mul_im, hpos]
    have hhz := hmaps hz
    have hval := hH_repr z hz
    have hw0 : (fun j : Fin m ↦ z (Fin.castSucc j) - z (Fin.last m)) = 0 := by
      ext j
      simp [z, diag_apply]
    rw [hw0] at hval
    have him : 0 < (h z).im := hhz
    rw [hval] at him
    simp only [z, diag_apply, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero] at him
    linarith
  have hH_bound : ∀ w : Fin m → ℂ, ((fun u ↦ Complex.I * H u) w).re ≤ 2 * ‖w‖ + 1 := by
    intro w
    have hre : (Complex.I * H w).re = -(H w).im := by simp [Complex.mul_re]
    rw [hre]
    rcases eq_or_ne w 0 with rfl | hw0
    · simp only [norm_zero, mul_zero, zero_add]
      linarith
    · have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      let ζ : ℂ := ((2 * ‖w‖ : ℝ) : ℂ) * Complex.I
      have hz_mem : Fin.snoc w (0 : ℂ) + diag (m + 1) ζ ∈ polySet (m + 1) := by
        rw [mem_polySet_iff]
        intro k
        refine Fin.lastCases ?_ (fun j ↦ ?_) k
        · simp only [Pi.add_apply, Fin.snoc_last, diag_apply, zero_add, ζ, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero,
            add_zero]
          linarith
        · simp only [Pi.add_apply, Fin.snoc_castSucc, diag_apply, ζ, Complex.add_im,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
            mul_one, mul_zero, add_zero]
          have hle1 : -(w j).im ≤ ‖w j‖ :=
            (neg_le_abs (w j).im).trans (Complex.abs_im_le_norm (w j))
          have hle2 : ‖w j‖ ≤ ‖w‖ := norm_le_pi_norm w j
          linarith
      have hHw := hH_eq w ζ hz_mem
      have him_pos : 0 < (h (Fin.snoc w (0 : ℂ) + diag (m + 1) ζ)).im := hmaps hz_mem
      have him_eq : (h (Fin.snoc w (0 : ℂ) + diag (m + 1) ζ)).im = 2 * ‖w‖ + (H w).im := by
        have h1 : h (Fin.snoc w (0 : ℂ) + diag (m + 1) ζ) = ζ + H w := by
          linear_combination -hHw
        rw [h1]
        simp [ζ, Complex.mul_im]
      linarith
  obtain ⟨b₀, b, hb⟩ := exists_affine_eq_of_re_le_norm (hH_diff.const_mul Complex.I)
    two_pos one_pos hH_bound
  let a₀ : ℂ := -Complex.I * b₀
  let a : Fin m → ℂ := fun j ↦ -Complex.I * b j
  have ha : ∀ w : Fin m → ℂ, H w = a₀ + ∑ j : Fin m, a j * w j := by
    intro w
    have hbw := hb w
    have hmul : H w = -Complex.I * (Complex.I * H w) := by
      calc
        H w = 1 * H w := (one_mul _).symm
        _ = (-Complex.I * Complex.I) * H w := by simp [neg_mul, Complex.I_mul_I]
        _ = -Complex.I * (Complex.I * H w) := mul_assoc _ _ _
    rw [hmul, hbw]
    simp only [a₀, a, mul_add, Finset.mul_sum, mul_assoc]
  let β : Fin (m + 1) → ℂ := Fin.snoc a (1 - ∑ j : Fin m, a j)
  refine ⟨a₀, β, ?_, ?_⟩
  · rw [Fin.sum_univ_castSucc]
    simp [β]
  · intro z hz
    rw [hH_repr z hz, ha, Fin.sum_univ_castSucc]
    have hsub : ∑ j : Fin m, a j * (z (Fin.castSucc j) - z (Fin.last m)) =
        (∑ j : Fin m, a j * z (Fin.castSucc j)) -
          (∑ j : Fin m, a j) * z (Fin.last m) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [hsub]
    simp only [β, Fin.snoc_castSucc, Fin.snoc_last]
    ring

private theorem affine_real_coeffs_of_mapsTo_upperHalfPlaneSet {m : ℕ}
    {h : (Fin (m + 1) → ℂ) → ℂ} (hmaps : MapsTo h (polySet (m + 1)) upperHalfPlaneSet)
    {a₀ : ℂ} {β : Fin (m + 1) → ℂ} (hβ_sum : ∑ k : Fin (m + 1), β k = 1)
    (hβ_repr : ∀ z ∈ polySet (m + 1), h z = a₀ + ∑ k : Fin (m + 1), β k * z k) :
    ∃ (α₀ : ℂ) (α : Fin (m + 1) → ℝ), 0 ≤ α₀.im ∧ (∀ j : Fin (m + 1), 0 ≤ α j) ∧
      (∑ j : Fin (m + 1), α j = 1) ∧
      ∀ z ∈ polySet (m + 1), h z = α₀ + ∑ j : Fin (m + 1), (α j : ℂ) * z j := by
  have hβ_im : ∀ k : Fin (m + 1), (β k).im = 0 := by
    intro k
    by_contra hne
    let zfun : ℝ → Fin (m + 1) → ℂ := fun x j ↦ if j = k then (x : ℂ) + Complex.I else Complex.I
    have hzmem : ∀ x : ℝ, zfun x ∈ polySet (m + 1) := by
      intro x
      rw [mem_polySet_iff]
      intro j
      dsimp [zfun]
      split_ifs <;> simp
    let C : ℝ := a₀.im + ∑ j ∈ Finset.univ.erase k, (β j * Complex.I).im + (β k * Complex.I).im
    have him_eq : ∀ x : ℝ, (h (zfun x)).im = (β k).im * x + C := by
      intro x
      rw [hβ_repr (zfun x) (hzmem x), ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
      have hterm : (β k * zfun x k).im = (β k).im * x + (β k * Complex.I).im := by
        simp [zfun, mul_add, Complex.mul_im]
      have hrest : ∑ j ∈ Finset.univ.erase k, (β j * zfun x j).im =
          ∑ j ∈ Finset.univ.erase k, (β j * Complex.I).im := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
        simp [zfun, hjk]
      simp only [Complex.add_im, Complex.im_sum]
      rw [hrest, hterm]
      dsimp [C]
      ring
    have hbad := hmaps (hzmem ((-C - 1) / (β k).im))
    have him_pos : 0 < (h (zfun ((-C - 1) / (β k).im))).im := hbad
    rw [him_eq] at him_pos
    have hcalc : (β k).im * ((-C - 1) / (β k).im) + C = -1 := by
      field_simp [hne]
      ring
    linarith
  let α : Fin (m + 1) → ℝ := fun k ↦ (β k).re
  have hα_coe : ∀ k : Fin (m + 1), (α k : ℂ) = β k := by
    intro k
    exact Complex.ext rfl (by simp [hβ_im k])
  have hα_sum : ∑ k : Fin (m + 1), α k = 1 := by
    have hre : (∑ k : Fin (m + 1), β k).re = (1 : ℂ).re := congrArg Complex.re hβ_sum
    simpa [α, Complex.re_sum] using hre
  have hα_repr : ∀ z ∈ polySet (m + 1), h z = a₀ + ∑ k : Fin (m + 1), (α k : ℂ) * z k := by
    intro z hz
    rw [hβ_repr z hz]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hα_coe k]
  have hα_nonneg : ∀ k : Fin (m + 1), 0 ≤ α k := by
    intro k
    by_contra hlt
    push Not at hlt
    let zfun : ℝ → Fin (m + 1) → ℂ :=
      fun r j ↦ if j = k then (r : ℂ) * Complex.I else Complex.I
    have hzmem : ∀ r : ℝ, 0 < r → zfun r ∈ polySet (m + 1) := by
      intro r hr
      rw [mem_polySet_iff]
      intro j
      dsimp [zfun]
      split_ifs <;> simp [hr]
    let C : ℝ := a₀.im + ∑ j ∈ Finset.univ.erase k, α j
    have him_eq : ∀ r : ℝ, 0 < r → (h (zfun r)).im = α k * r + C := by
      intro r hr
      rw [hα_repr (zfun r) (hzmem r hr), Complex.add_im, Complex.im_sum,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
      have hterm : ((α k : ℂ) * zfun r k).im = α k * r := by
        simp [zfun, Complex.mul_im]
      have hrest : ∑ j ∈ Finset.univ.erase k, ((α j : ℂ) * zfun r j).im =
          ∑ j ∈ Finset.univ.erase k, α j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
        simp [zfun, hjk, Complex.mul_im]
      rw [hterm, hrest]
      dsimp [C]
      ring
    set r : ℝ := max 1 ((|C| + 1) / (-α k))
    have hr_pos : 0 < r := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hr_ge : (|C| + 1) / (-α k) ≤ r := le_max_right _ _
    have hneg_pos : 0 < -α k := neg_pos.mpr hlt
    have hmul : |C| + 1 ≤ (-α k) * r := (div_le_iff₀' hneg_pos).mp hr_ge
    have him_pos : 0 < (h (zfun r)).im := hmaps (hzmem r hr_pos)
    rw [him_eq r hr_pos] at him_pos
    linarith [le_abs_self C]
  have ha₀_im : 0 ≤ a₀.im := by
    by_contra hlt
    push Not at hlt
    let ε : ℝ := (-a₀.im) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    let z : Fin (m + 1) → ℂ := diag (m + 1) ((ε : ℂ) * Complex.I)
    have hz : z ∈ polySet (m + 1) := diag_mem_polySet (by simp [hε])
    have him_pos : 0 < (h z).im := hmaps hz
    rw [hα_repr z hz, Complex.add_im, Complex.im_sum] at him_pos
    have hsum_im : ∑ k : Fin (m + 1), ((α k : ℂ) * z k).im = ε := by
      calc
        ∑ k : Fin (m + 1), ((α k : ℂ) * z k).im = ∑ k : Fin (m + 1), α k * ε := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [z, diag_apply, Complex.mul_im]
        _ = (∑ k : Fin (m + 1), α k) * ε := (Finset.sum_mul _ _ _).symm
        _ = ε := by rw [hα_sum, one_mul]
    rw [hsum_im] at him_pos
    dsimp [ε] at him_pos
    linarith
  exact ⟨a₀, α, ha₀_im, hα_nonneg, hα_sum, hα_repr⟩

/-- **Translation-invariant holomorphic maps on `polySet n` are real convex combinations.**
Every holomorphic map `h : polySet n → upperHalfPlaneSet` invariant under all diagonal real
translations `z ↦ z + diag n (s : ℂ)` has the form `h z = α₀ + ∑ j, (α j : ℂ) * z j` with
`0 ≤ α₀.im`, `0 ≤ α j`, and `∑ j, α j = 1`. -/
theorem exists_affine_convex_eq_of_add_real {n : ℕ} {h : (Fin n → ℂ) → ℂ}
    (hh : DifferentiableOn ℂ h (polySet n))
    (hmaps : MapsTo h (polySet n) upperHalfPlaneSet)
    (hper : ∀ z ∈ polySet n, ∀ s : ℝ, h (z + diag n (s : ℂ)) = h z + (s : ℂ)) :
    ∃ (α₀ : ℂ) (α : Fin n → ℝ), 0 ≤ α₀.im ∧ (∀ j : Fin n, 0 ≤ α j) ∧
      (∑ j : Fin n, α j = 1) ∧ ∀ z ∈ polySet n, h z = α₀ + ∑ j : Fin n, (α j : ℂ) * z j := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exfalso
    have hz : (0 : Fin 0 → ℂ) ∈ polySet 0 := by simp
    have h0 := hper 0 hz 1
    have heq : (0 : Fin 0 → ℂ) + diag 0 ((1 : ℝ) : ℂ) = 0 := Subsingleton.elim _ _
    rw [heq] at h0
    norm_num at h0
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨a₀, β, hβ_sum, hβ_repr⟩ := exists_complex_affine_of_add_real hh hmaps hper
  exact affine_real_coeffs_of_mapsTo_upperHalfPlaneSet hmaps hβ_sum hβ_repr

end TranslationCharacterization

end Papers.arxiv_2012_10984
