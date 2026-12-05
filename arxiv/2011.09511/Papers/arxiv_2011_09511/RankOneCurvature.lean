module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tito Alexandro Medina Tejeda,
   "Extendibility and boundedness of invariants on singularities of wavefronts",
   arXiv:2011.09511v2, https://arxiv.org/abs/2011.09511. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_09511.ParallelAndInvariance
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Analysis.Calculus.Hadamard

/-!
# Singularities of Rank 1: Behavior and Curvature Invariance

This module formalizes the first part of Section 4 of T. A. Medina-Tejeda,
*Extendibility and boundedness of invariants on singularities of wavefronts*
(`arXiv:2011.09511v2`), under standard Lean axioms:

* **Proposition 4.1 (`\label{prin1}`)**: Behavior of `k_{1Ω}, k_{2Ω}`, smooth extendibility of one
  of `k₁, k₂`, and divergence of the other principal curvature, `|H|`, and `|K|` (when
  `K_Ω(p) ≠ 0`) at a rank-1 singular point of a proper wavefront.
* **Lemma 4.1 (`\label{la}`)**: Independence of local boundedness `|a| ≤ C |λ_Ω|` and ideal
  membership `a ∈ 𝔗_Ω(V)` from the choice of tangent moving base `Ω`.
* **Lemma 4.2 (`\label{lb}`)**: Invariance of boundedness and ideal membership of the second
  fundamental form coefficients `(e, f, g)` under local and global domain diffeomorphisms
  (`tmb_reparam_secondForm_bound`, `tmb_reparam_secondForm_bound_iff`,
  `inPrincipalIdealOn_tmb_reparam_secondForm`, and
  `inPrincipalIdealOn_tmb_reparam_secondForm_iff`).
* **Non-umbilicity of regular parallel surfaces**
  (`not_isUmbilicalAt_parallelSurface_of_rankOne`): at a rank-1 singular point `q₀`, any regular
  parallel surface `y_l = x + l n'` (`l ≠ 0`) is not umbilical at `q₀` (the full rank-1
  equivalence of Lemma 3.2 lives in `ParallelAndInvariance.lean`; Theorems 4.1, 4.2 and
  Corollary 4.1 live in `GaussianExtendibility.lean` and `GermIdeals.lean`).
-/

@[expose] public section

noncomputable section

open Filter Function InnerProductGeometry Matrix Metric Set Topology WaveFront WithLp
open scoped ContDiff Manifold Matrix RealInnerProductSpace

namespace Papers.arxiv_2011_09511

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Proposition 4.1 (`\label{prin1}`): Principal, Mean, and Gaussian Curvatures at Rank 1 -/

/-- On a wave front `(x, w)` on `U`, a singular point `p ∈ U ∩ Σ(x)` has rank `1` if and only if
`H_Ω(p) ≠ 0`. -/
theorem isRankOneSingularPoint_iff_tmbRelMeanCurv_ne_zero {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) (hf : IsFrontOn x (tmbNormal w) U)
    {p : ℝ²} (hpu : p ∈ U) (hsing : IsSingularPoint x p) :
    IsRankOneSingularPoint x p ↔ tmbRelMeanCurv x w p ≠ 0 := by
  refine ⟨fun hr1 ↦ (isFrontNear_rankOne_iff hw hpu hsing).mp
    ⟨U, hw.isOpen, hpu, subset_rfl, hf, hr1⟩, fun hne ↦ ?_⟩
  rcases (isFrontNear_rankOne_iff hw hpu hsing).mpr hne with ⟨_, _, _, _, _, hr1⟩
  exact hr1

/-- **Proposition 4.1(1) (`\label{prin1}`)**: at a rank-1 singular point `p ∈ U ∩ Σ(x)` of a
wavefront, `(k_{1Ω}(p), k_{2Ω}(p)) ≠ (0, 0)`, exactly one of `k_{1Ω}(p), k_{2Ω}(p)` is nonzero,
and `H_Ω(p) < 0 ↔ k_{1Ω}(p) ≠ 0` while `0 < H_Ω(p) ↔ k_{2Ω}(p) ≠ 0`. -/
theorem relPrincipalCurvs_rankOne {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) (hf : IsFrontOn x (tmbNormal w) U)
    {p : ℝ²} (hpu : p ∈ U) (hrk1 : IsRankOneSingularPoint x p) :
    (tmbRelPrincipalCurv1 x w p, tmbRelPrincipalCurv2 x w p) ≠ (0, 0) ∧
      (tmbRelPrincipalCurv1 x w p ≠ 0 → tmbRelPrincipalCurv2 x w p = 0) ∧
      (tmbRelPrincipalCurv2 x w p ≠ 0 → tmbRelPrincipalCurv1 x w p = 0) ∧
      (tmbRelMeanCurv x w p < 0 ↔ tmbRelPrincipalCurv1 x w p ≠ 0) ∧
      (0 < tmbRelMeanCurv x w p ↔ tmbRelPrincipalCurv2 x w p ≠ 0) := by
  have hlam0 : tmbDensity x w p = 0 :=
    not_ne_iff.mp ((mem_diff_singularSet_iff_tmbDensity_ne_zero hw hpu).not.mp
      (fun h ↦ h.2 hrk1.1))
  have hH_ne : tmbRelMeanCurv x w p ≠ 0 :=
    (isRankOneSingularPoint_iff_tmbRelMeanCurv_ne_zero hw hf hpu hrk1.1).mp hrk1
  have hk1 : tmbRelPrincipalCurv1 x w p =
      tmbRelMeanCurv x w p - |tmbRelMeanCurv x w p| := by
    rw [tmbRelPrincipalCurv1_def, hlam0, zero_mul, sub_zero, Real.sqrt_sq_eq_abs]
  have hk2 : tmbRelPrincipalCurv2 x w p =
      tmbRelMeanCurv x w p + |tmbRelMeanCurv x w p| := by
    rw [tmbRelPrincipalCurv2_def, hlam0, zero_mul, sub_zero, Real.sqrt_sq_eq_abs]
  rcases lt_or_gt_of_ne hH_ne with hneg | hpos
  · have hk1_eq : tmbRelPrincipalCurv1 x w p = 2 * tmbRelMeanCurv x w p := by
      rw [hk1, abs_of_neg hneg]; ring
    have hk2_eq : tmbRelPrincipalCurv2 x w p = 0 := by
      rw [hk2, abs_of_neg hneg]; ring
    have hk1_ne : tmbRelPrincipalCurv1 x w p ≠ 0 := by rw [hk1_eq]; linarith
    refine ⟨fun hpair ↦ hk1_ne (congrArg Prod.fst hpair), fun _ ↦ hk2_eq,
      fun h2 ↦ absurd hk2_eq h2, ?_, ?_⟩
    · exact ⟨fun _ ↦ hk1_ne, fun _ ↦ hneg⟩
    · exact ⟨fun hp ↦ absurd hp (not_lt.mpr hneg.le), fun h2 ↦ absurd hk2_eq h2⟩
  · have hk1_eq : tmbRelPrincipalCurv1 x w p = 0 := by
      rw [hk1, abs_of_pos hpos]; ring
    have hk2_eq : tmbRelPrincipalCurv2 x w p = 2 * tmbRelMeanCurv x w p := by
      rw [hk2, abs_of_pos hpos]; ring
    have hk2_ne : tmbRelPrincipalCurv2 x w p ≠ 0 := by rw [hk2_eq]; linarith
    refine ⟨fun hpair ↦ hk2_ne (congrArg Prod.snd hpair), fun h1 ↦ absurd hk1_eq h1,
      fun _ ↦ hk1_eq, ?_, ?_⟩
    · exact ⟨fun hn ↦ absurd hpos (not_lt.mpr hn.le), fun h1 ↦ absurd hk1_eq h1⟩
    · exact ⟨fun _ ↦ hk2_ne, fun _ ↦ hpos⟩

/-- Product identity `k_{1Ω}(q) · k_{2Ω}(q) = λ_Ω(q) · K_Ω(q)` for `q ∈ U`. -/
lemma tmbRelPrincipalCurv1_mul_tmbRelPrincipalCurv2 {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) {q : ℝ²} (hq : q ∈ U) :
    tmbRelPrincipalCurv1 x w q * tmbRelPrincipalCurv2 x w q =
      tmbDensity x w q * tmbRelCurv w q := by
  rw [tmbRelPrincipalCurv1_def, tmbRelPrincipalCurv2_def]
  have hsq : √(tmbRelMeanCurv x w q ^ 2 - tmbDensity x w q * tmbRelCurv w q) ^ 2 =
      tmbRelMeanCurv x w q ^ 2 - tmbDensity x w q * tmbRelCurv w q :=
    Real.sq_sqrt (hw.sq_tmbRelMeanCurv_sub_nonneg hq)
  linear_combination -hsq

/-- Near any rank-1 singular point `p ∈ U ∩ Σ(x)`, the relative discriminant
`H_Ω² - λ_Ω K_Ω` is strictly positive, so `k_{1Ω}` and `k_{2Ω}` are `C^∞` on an open
neighborhood of `p`. -/
lemma exists_nhds_contDiffOn_tmbRelPrincipalCurvs {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) (hf : IsFrontOn x (tmbNormal w) U)
    {p : ℝ²} (hpu : p ∈ U) (hrk1 : IsRankOneSingularPoint x p) :
    ∃ W : Set ℝ², IsOpen W ∧ p ∈ W ∧ W ⊆ U ∧
      ContDiffOn ℝ ∞ (tmbRelPrincipalCurv1 x w) W ∧
      ContDiffOn ℝ ∞ (tmbRelPrincipalCurv2 x w) W := by
  have hlam0 : tmbDensity x w p = 0 :=
    not_ne_iff.mp ((mem_diff_singularSet_iff_tmbDensity_ne_zero hw hpu).not.mp
      (fun h ↦ h.2 hrk1.1))
  have hH_ne : tmbRelMeanCurv x w p ≠ 0 :=
    (isRankOneSingularPoint_iff_tmbRelMeanCurv_ne_zero hw hf hpu hrk1.1).mp hrk1
  let Δ : ℝ² → ℝ := fun q ↦ tmbRelMeanCurv x w q ^ 2 - tmbDensity x w q * tmbRelCurv w q
  have hΔ_cd : ContDiffOn ℝ ∞ Δ U :=
    (hw.contDiffOn_tmbRelMeanCurv.pow 2).sub
      (hw.contDiffOn_tmbDensity.mul hw.contDiffOn_tmbRelCurv)
  have hΔp : 0 < Δ p := by
    dsimp [Δ]; rw [hlam0, zero_mul, sub_zero]; exact sq_pos_of_ne_zero hH_ne
  let W : Set ℝ² := {q ∈ U | 0 < Δ q}
  have hW_open : IsOpen W := hΔ_cd.continuousOn.isOpen_inter_preimage hw.isOpen isOpen_Ioi
  have hW_sub : W ⊆ U := fun _ hq ↦ hq.1
  have hsqrt_cd : ContDiffOn ℝ ∞ (fun q ↦ √(Δ q)) W :=
    (hΔ_cd.mono hW_sub).sqrt fun _ hq ↦ hq.2.ne'
  refine ⟨W, hW_open, ⟨hpu, hΔp⟩, hW_sub, ?_, ?_⟩
  · exact (hw.contDiffOn_tmbRelMeanCurv.mono hW_sub).sub hsqrt_cd
  · exact (hw.contDiffOn_tmbRelMeanCurv.mono hW_sub).add hsqrt_cd

/-- **Proposition 4.1(2) (`\label{prin1}`, forward direction)**: if `k_{1Ω}(p) = 0` at a rank-1
singular point `p ∈ U ∩ Σ(x)`, then there exists an open neighborhood `V ⊆ U` of `p` on which
`k₁` admits a `C^∞` extension (`K_Ω / k_{2Ω}`). -/
theorem exists_nhds_smooth_extension_principalCurv1 {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) (hf : IsFrontOn x (tmbNormal w) U)
    {p : ℝ²} (hpu : p ∈ U) (hrk1 : IsRankOneSingularPoint x p)
    (hk1_zero : tmbRelPrincipalCurv1 x w p = 0) :
    ∃ V : Set ℝ², IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧
      HasSmoothExtensionOn (tmbPrincipalCurv1 x w) (singularSet x) V := by
  have hk2_ne : tmbRelPrincipalCurv2 x w p ≠ 0 := by
    intro h2
    exact (relPrincipalCurvs_rankOne hw hf hpu hrk1).1 (Prod.ext hk1_zero h2)
  obtain ⟨W, hW_open, hpW, hWU, _, hk2_cd⟩ :=
    exists_nhds_contDiffOn_tmbRelPrincipalCurvs hw hf hpu hrk1
  let V : Set ℝ² := {q ∈ W | tmbRelPrincipalCurv2 x w q ≠ 0}
  have hV_open : IsOpen V :=
    hk2_cd.continuousOn.isOpen_inter_preimage hW_open isOpen_compl_singleton
  have hVW : V ⊆ W := fun _ hq ↦ hq.1
  refine ⟨V, hV_open, ⟨hpW, hk2_ne⟩, fun _ hq ↦ hWU hq.1, ?_⟩
  refine ⟨fun q ↦ tmbRelCurv w q / tmbRelPrincipalCurv2 x w q, ?_, fun q ⟨hqV, hqreg⟩ ↦ ?_⟩
  · exact (hw.contDiffOn_tmbRelCurv.mono (hVW.trans hWU)).div
      (hk2_cd.mono hVW) fun _ hq ↦ hq.2
  · have hqU : q ∈ U := hWU hqV.1
    have hlam_ne : tmbDensity x w q ≠ 0 :=
      (mem_diff_singularSet_iff_tmbDensity_ne_zero hw hqU).mp ⟨hqU, hqreg⟩
    have hprod := tmbRelPrincipalCurv1_mul_tmbRelPrincipalCurv2 hw hqU
    have hk1_rel := (relPrincipalCurv_eq_mul_on_regular hw ⟨hqU, hqreg⟩).1
    rw [hk1_rel] at hprod
    have hmul : tmbPrincipalCurv1 x w q * tmbRelPrincipalCurv2 x w q = tmbRelCurv w q :=
      mul_left_cancel₀ hlam_ne (by linear_combination hprod)
    dsimp only
    rw [div_eq_iff hqV.2]
    exact hmul.symm

/-- **Proposition 4.1(2) (`\label{prin1}`, forward direction for `k₂`)**: if `k_{2Ω}(p) = 0` at a
rank-1 singular point `p ∈ U ∩ Σ(x)`, then there exists an open neighborhood `V ⊆ U` of `p` on
which `k₂` admits a `C^∞` extension (`K_Ω / k_{1Ω}`). -/
theorem exists_nhds_smooth_extension_principalCurv2 {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) (hf : IsFrontOn x (tmbNormal w) U)
    {p : ℝ²} (hpu : p ∈ U) (hrk1 : IsRankOneSingularPoint x p)
    (hk2_zero : tmbRelPrincipalCurv2 x w p = 0) :
    ∃ V : Set ℝ², IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧
      HasSmoothExtensionOn (tmbPrincipalCurv2 x w) (singularSet x) V := by
  have hk1_ne : tmbRelPrincipalCurv1 x w p ≠ 0 := by
    intro h1
    exact (relPrincipalCurvs_rankOne hw hf hpu hrk1).1 (Prod.ext h1 hk2_zero)
  obtain ⟨W, hW_open, hpW, hWU, hk1_cd, _⟩ :=
    exists_nhds_contDiffOn_tmbRelPrincipalCurvs hw hf hpu hrk1
  let V : Set ℝ² := {q ∈ W | tmbRelPrincipalCurv1 x w q ≠ 0}
  have hV_open : IsOpen V :=
    hk1_cd.continuousOn.isOpen_inter_preimage hW_open isOpen_compl_singleton
  have hVW : V ⊆ W := fun _ hq ↦ hq.1
  refine ⟨V, hV_open, ⟨hpW, hk1_ne⟩, fun _ hq ↦ hWU hq.1, ?_⟩
  refine ⟨fun q ↦ tmbRelCurv w q / tmbRelPrincipalCurv1 x w q, ?_, fun q ⟨hqV, hqreg⟩ ↦ ?_⟩
  · exact (hw.contDiffOn_tmbRelCurv.mono (hVW.trans hWU)).div
      (hk1_cd.mono hVW) fun _ hq ↦ hq.2
  · have hqU : q ∈ U := hWU hqV.1
    have hlam_ne : tmbDensity x w q ≠ 0 :=
      (mem_diff_singularSet_iff_tmbDensity_ne_zero hw hqU).mp ⟨hqU, hqreg⟩
    have hprod := tmbRelPrincipalCurv1_mul_tmbRelPrincipalCurv2 hw hqU
    have hk2_rel := (relPrincipalCurv_eq_mul_on_regular hw ⟨hqU, hqreg⟩).2
    rw [hk2_rel] at hprod
    have hmul : tmbPrincipalCurv2 x w q * tmbRelPrincipalCurv1 x w q = tmbRelCurv w q :=
      mul_left_cancel₀ hlam_ne (by linear_combination hprod)
    dsimp only
    rw [div_eq_iff hqV.2]
    exact hmul.symm

private lemma eq_at_of_eqOn_diff_singularSet {f g : ℝ² → ℝ} {x : ℝ² → ℝ³}
    {w : ℝ² → (Fin 2 → ℝ³)} {U VW : Set ℝ²} (hprop : IsProperFrontalOn x w U)
    (hVW : IsOpen VW) (hVWU : VW ⊆ U)
    (hf : ContinuousOn f VW) (hg : ContinuousOn g VW)
    (heq : EqOn f g (VW \ singularSet x)) {p : ℝ²} (hp : p ∈ VW) :
    f p = g p := by
  have hdense : VW ⊆ closure (VW \ singularSet x) := hprop.subset_closure_diff hVW hVWU
  have hlim := hdense hp
  rw [mem_closure_iff_nhds] at hlim
  by_contra hne
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    ((hf.sub hg).continuousAt (hVW.mem_nhds hp) |>.eventually_ne (sub_ne_zero.mpr hne))
  obtain ⟨r, hr_ball, hr_reg⟩ := hlim (Metric.ball p ε) (Metric.ball_mem_nhds p hε)
  exact hball hr_ball (sub_eq_zero.mpr (heq hr_reg))

/-- **Proposition 4.1(2) (`\label{prin1}`, exact biconditional)**: on a proper wavefront, `k₁`
(resp. `k₂`) admits a `C^∞` extension to an open neighborhood `V ⊆ U` of a rank-1 singular point
`p` if and only if `k_{1Ω}(p) = 0` (resp. `k_{2Ω}(p) = 0`), and at least one of `k₁, k₂` always
admits such a smooth extension. -/
theorem hasSmoothExtensionOn_principalCurvs_rankOne {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hprop : IsProperFrontOn x w U)
    {p : ℝ²} (hpu : p ∈ U) (hrk1 : IsRankOneSingularPoint x p) :
    ((∃ V : Set ℝ², IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧
        HasSmoothExtensionOn (tmbPrincipalCurv1 x w) (singularSet x) V) ↔
      tmbRelPrincipalCurv1 x w p = 0) ∧
    ((∃ V : Set ℝ², IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧
        HasSmoothExtensionOn (tmbPrincipalCurv2 x w) (singularSet x) V) ↔
      tmbRelPrincipalCurv2 x w p = 0) ∧
    (∃ V : Set ℝ², IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧
      (HasSmoothExtensionOn (tmbPrincipalCurv1 x w) (singularSet x) V ∨
        HasSmoothExtensionOn (tmbPrincipalCurv2 x w) (singularSet x) V)) := by
  have hw := hprop.1.1
  have hf := hprop.2
  have hlam0 : tmbDensity x w p = 0 :=
    not_ne_iff.mp ((mem_diff_singularSet_iff_tmbDensity_ne_zero hw hpu).not.mp
      (fun h ↦ h.2 hrk1.1))
  obtain ⟨W, hW_open, hpW, hWU, hk1_cd, hk2_cd⟩ :=
    exists_nhds_contDiffOn_tmbRelPrincipalCurvs hw hf hpu hrk1
  have hiff1 : (∃ V : Set ℝ², IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧
      HasSmoothExtensionOn (tmbPrincipalCurv1 x w) (singularSet x) V) ↔
      tmbRelPrincipalCurv1 x w p = 0 := by
    refine ⟨?_, exists_nhds_smooth_extension_principalCurv1 hw hf hpu hrk1⟩
    rintro ⟨V, hV, hpV, hVU, g, hg_cd, hg_eq⟩
    let VW := V ∩ W
    have hVW : IsOpen VW := hV.inter hW_open
    have hpVW : p ∈ VW := ⟨hpV, hpW⟩
    have hVWU : VW ⊆ U := fun _ hq ↦ hVU hq.1
    have heq_on : EqOn (tmbRelPrincipalCurv1 x w) (fun q ↦ tmbDensity x w q * g q)
        (VW \ singularSet x) := by
      intro q hq
      dsimp only
      rw [(relPrincipalCurv_eq_mul_on_regular hw ⟨hVU hq.1.1, hq.2⟩).1, hg_eq q ⟨hq.1.1, hq.2⟩]
    have hc1 : ContinuousOn (tmbRelPrincipalCurv1 x w) VW :=
      hk1_cd.continuousOn.mono fun _ hq ↦ hq.2
    have hc2 : ContinuousOn (fun q ↦ tmbDensity x w q * g q) VW :=
      (hw.contDiffOn_tmbDensity.continuousOn.mono hVWU).mul
        (hg_cd.continuousOn.mono fun _ hq ↦ hq.1)
    have heq_p := eq_at_of_eqOn_diff_singularSet hprop.1 hVW hVWU hc1 hc2 heq_on hpVW
    rw [heq_p, hlam0, zero_mul]
  have hiff2 : (∃ V : Set ℝ², IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧
      HasSmoothExtensionOn (tmbPrincipalCurv2 x w) (singularSet x) V) ↔
      tmbRelPrincipalCurv2 x w p = 0 := by
    refine ⟨?_, exists_nhds_smooth_extension_principalCurv2 hw hf hpu hrk1⟩
    rintro ⟨V, hV, hpV, hVU, g, hg_cd, hg_eq⟩
    let VW := V ∩ W
    have hVW : IsOpen VW := hV.inter hW_open
    have hpVW : p ∈ VW := ⟨hpV, hpW⟩
    have hVWU : VW ⊆ U := fun _ hq ↦ hVU hq.1
    have heq_on : EqOn (tmbRelPrincipalCurv2 x w) (fun q ↦ tmbDensity x w q * g q)
        (VW \ singularSet x) := by
      intro q hq
      dsimp only
      rw [(relPrincipalCurv_eq_mul_on_regular hw ⟨hVU hq.1.1, hq.2⟩).2, hg_eq q ⟨hq.1.1, hq.2⟩]
    have hc1 : ContinuousOn (tmbRelPrincipalCurv2 x w) VW :=
      hk2_cd.continuousOn.mono fun _ hq ↦ hq.2
    have hc2 : ContinuousOn (fun q ↦ tmbDensity x w q * g q) VW :=
      (hw.contDiffOn_tmbDensity.continuousOn.mono hVWU).mul
        (hg_cd.continuousOn.mono fun _ hq ↦ hq.1)
    have heq_p := eq_at_of_eqOn_diff_singularSet hprop.1 hVW hVWU hc1 hc2 heq_on hpVW
    rw [heq_p, hlam0, zero_mul]
  have hor : tmbRelPrincipalCurv1 x w p = 0 ∨ tmbRelPrincipalCurv2 x w p = 0 := by
    by_cases h1 : tmbRelPrincipalCurv1 x w p = 0
    · exact Or.inl h1
    · exact Or.inr ((relPrincipalCurvs_rankOne hw hf hpu hrk1).2.1 h1)
  refine ⟨hiff1, hiff2, ?_⟩
  rcases hor with h1 | h2
  · obtain ⟨V, hV, hpV, hVU, hext⟩ := hiff1.mpr h1
    exact ⟨V, hV, hpV, hVU, Or.inl hext⟩
  · obtain ⟨V, hV, hpV, hVU, hext⟩ := hiff2.mpr h2
    exact ⟨V, hV, hpV, hVU, Or.inr hext⟩

/-- **Proposition 4.1(3)–(5) (`\label{prin1}`)**: at a rank-1 singular point `p ∈ U ∩ Σ(x)` of a
proper wavefront:
* (3) `|k₁| → ∞` iff `k_{1Ω}(p) ≠ 0`, and `|k₂| → ∞` iff `k_{2Ω}(p) ≠ 0` (so at least one of
  `|k₁|, |k₂|` diverges to `∞`);
* (4) `|H| → ∞`;
* (5) if `K_Ω(p) ≠ 0`, then `|K| → ∞`. -/
theorem tendsto_abs_curvatures_rankOne {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hprop : IsProperFrontOn x w U)
    {p : ℝ²} (hpu : p ∈ U) (hrk1 : IsRankOneSingularPoint x p) :
    (Tendsto (fun q ↦ |tmbPrincipalCurv1 x w q|) (𝓝[U \ singularSet x] p) atTop ↔
      tmbRelPrincipalCurv1 x w p ≠ 0) ∧
    (Tendsto (fun q ↦ |tmbPrincipalCurv2 x w q|) (𝓝[U \ singularSet x] p) atTop ↔
      tmbRelPrincipalCurv2 x w p ≠ 0) ∧
    (Tendsto (fun q ↦ |tmbPrincipalCurv1 x w q|) (𝓝[U \ singularSet x] p) atTop ∨
      Tendsto (fun q ↦ |tmbPrincipalCurv2 x w q|) (𝓝[U \ singularSet x] p) atTop) ∧
    Tendsto (fun q ↦ |tmbMeanCurv x w q|) (𝓝[U \ singularSet x] p) atTop ∧
    (tmbRelCurv w p ≠ 0 →
      Tendsto (fun q ↦ |tmbGaussCurv x w q|) (𝓝[U \ singularSet x] p) atTop) := by
  have hw := hprop.1.1
  have hf := hprop.2
  have : NeBot (𝓝[U \ singularSet x] p) := hprop.1.nhdsWithin_reg_neBot hpu
  have hlam0 : tmbDensity x w p = 0 :=
    not_ne_iff.mp ((mem_diff_singularSet_iff_tmbDensity_ne_zero hw hpu).not.mp
      (fun h ↦ h.2 hrk1.1))
  have hlam_cont : ContinuousAt (tmbDensity x w) p :=
    hw.contDiffOn_tmbDensity.continuousOn.continuousAt (hw.isOpen.mem_nhds hpu)
  have hlam_ne : ∀ q ∈ U \ singularSet x, tmbDensity x w q ≠ 0 :=
    fun q hq ↦ (mem_diff_singularSet_iff_tmbDensity_ne_zero hw hq.1).mp hq
  obtain ⟨W, hW_open, hpW, _, hk1_cd, hk2_cd⟩ :=
    exists_nhds_contDiffOn_tmbRelPrincipalCurvs hw hf hpu hrk1
  have hk1_tendsto_of_ne : tmbRelPrincipalCurv1 x w p ≠ 0 →
      Tendsto (fun q ↦ |tmbPrincipalCurv1 x w q|) (𝓝[U \ singularSet x] p) atTop := by
    intro hne
    have hcont : ContinuousAt (tmbRelPrincipalCurv1 x w) p :=
      hk1_cd.continuousOn.continuousAt (hW_open.mem_nhds hpW)
    refine (tendsto_abs_div_atTop_of_ne_zero hcont hne hlam_cont hlam0 hlam_ne).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    rw [(relPrincipalCurv_eq_mul_on_regular hw hq).1, mul_div_cancel_left₀ _ (hlam_ne q hq)]
  have hk2_tendsto_of_ne : tmbRelPrincipalCurv2 x w p ≠ 0 →
      Tendsto (fun q ↦ |tmbPrincipalCurv2 x w q|) (𝓝[U \ singularSet x] p) atTop := by
    intro hne
    have hcont : ContinuousAt (tmbRelPrincipalCurv2 x w) p :=
      hk2_cd.continuousOn.continuousAt (hW_open.mem_nhds hpW)
    refine (tendsto_abs_div_atTop_of_ne_zero hcont hne hlam_cont hlam0 hlam_ne).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    rw [(relPrincipalCurv_eq_mul_on_regular hw hq).2, mul_div_cancel_left₀ _ (hlam_ne q hq)]
  have hk1_iff : Tendsto (fun q ↦ |tmbPrincipalCurv1 x w q|) (𝓝[U \ singularSet x] p) atTop ↔
      tmbRelPrincipalCurv1 x w p ≠ 0 := by
    refine ⟨fun ht h0 ↦ ?_, hk1_tendsto_of_ne⟩
    obtain ⟨V, hV, hpV, _, g, hg_cd, hg_eq⟩ :=
      exists_nhds_smooth_extension_principalCurv1 hw hf hpu hrk1 h0
    have hg_cont : ContinuousAt (fun q ↦ |g q|) p :=
      (hg_cd.continuousOn.continuousAt (hV.mem_nhds hpV)).norm
    have hlim_fin : Tendsto (fun q ↦ |tmbPrincipalCurv1 x w q|)
        (𝓝[U \ singularSet x] p) (𝓝 |g p|) := by
      refine (hg_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [nhdsWithin_le_nhds (hV.mem_nhds hpV), self_mem_nhdsWithin] with q hqV hqreg
      rw [hg_eq q ⟨hqV, hqreg.2⟩]
    exact not_tendsto_atTop_of_tendsto_nhds hlim_fin ht
  have hk2_iff : Tendsto (fun q ↦ |tmbPrincipalCurv2 x w q|) (𝓝[U \ singularSet x] p) atTop ↔
      tmbRelPrincipalCurv2 x w p ≠ 0 := by
    refine ⟨fun ht h0 ↦ ?_, hk2_tendsto_of_ne⟩
    obtain ⟨V, hV, hpV, _, g, hg_cd, hg_eq⟩ :=
      exists_nhds_smooth_extension_principalCurv2 hw hf hpu hrk1 h0
    have hg_cont : ContinuousAt (fun q ↦ |g q|) p :=
      (hg_cd.continuousOn.continuousAt (hV.mem_nhds hpV)).norm
    have hlim_fin : Tendsto (fun q ↦ |tmbPrincipalCurv2 x w q|)
        (𝓝[U \ singularSet x] p) (𝓝 |g p|) := by
      refine (hg_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [nhdsWithin_le_nhds (hV.mem_nhds hpV), self_mem_nhdsWithin] with q hqV hqreg
      rw [hg_eq q ⟨hqV, hqreg.2⟩]
    exact not_tendsto_atTop_of_tendsto_nhds hlim_fin ht
  have hor_div : Tendsto (fun q ↦ |tmbPrincipalCurv1 x w q|) (𝓝[U \ singularSet x] p) atTop ∨
      Tendsto (fun q ↦ |tmbPrincipalCurv2 x w q|) (𝓝[U \ singularSet x] p) atTop := by
    by_cases h1 : tmbRelPrincipalCurv1 x w p = 0
    · have h2 : tmbRelPrincipalCurv2 x w p ≠ 0 := fun h2 ↦
        (relPrincipalCurvs_rankOne hw hf hpu hrk1).1 (Prod.ext h1 h2)
      exact Or.inr (hk2_tendsto_of_ne h2)
    · exact Or.inl (hk1_tendsto_of_ne h1)
  have hH_div : Tendsto (fun q ↦ |tmbMeanCurv x w q|) (𝓝[U \ singularSet x] p) atTop := by
    have hH_ne : tmbRelMeanCurv x w p ≠ 0 :=
      (isRankOneSingularPoint_iff_tmbRelMeanCurv_ne_zero hw hf hpu hrk1.1).mp hrk1
    have hH_cont : ContinuousAt (tmbRelMeanCurv x w) p :=
      hw.contDiffOn_tmbRelMeanCurv.continuousOn.continuousAt (hw.isOpen.mem_nhds hpu)
    refine (tendsto_abs_div_atTop_of_ne_zero hH_cont hH_ne hlam_cont hlam0 hlam_ne).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    rw [(relCurv_and_relMeanCurv_eq_mul_on_regular hw hq).2, mul_div_cancel_left₀ _ (hlam_ne q hq)]
  have hK_div : tmbRelCurv w p ≠ 0 →
      Tendsto (fun q ↦ |tmbGaussCurv x w q|) (𝓝[U \ singularSet x] p) atTop := by
    intro hK_ne
    have hK_cont : ContinuousAt (tmbRelCurv w) p :=
      hw.contDiffOn_tmbRelCurv.continuousOn.continuousAt (hw.isOpen.mem_nhds hpu)
    refine (tendsto_abs_div_atTop_of_ne_zero hK_cont hK_ne hlam_cont hlam0 hlam_ne).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    rw [(relCurv_and_relMeanCurv_eq_mul_on_regular hw hq).1, mul_div_cancel_left₀ _ (hlam_ne q hq)]
  exact ⟨hk1_iff, hk2_iff, hor_div, hH_div, hK_div⟩

/-! ### 2. Lemma 4.1 (`\label{la}`) and Lemma 4.2 (`\label{lb}`): Base and Coordinate Invariance -/

private lemma contDiffOn_tmb_vec {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)} {U : Set ℝ²}
    (hw : IsTangentMovingBaseOn x w U) (i : Fin 2) :
    ContDiffOn ℝ ∞ (fun q ↦ w q i) U := by
  intro q hq
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ³) i).contDiff.contDiffAt.comp q
    (hw.2.2.1.contDiffAt (hw.isOpen.mem_nhds hq))).contDiffWithinAt

private lemma lagrange_cross_decomp (a b v : ℝ³) :
    inner ℝ (cross3 a b) (cross3 a b) • v - inner ℝ v (cross3 a b) • cross3 a b =
      (inner ℝ b b * inner ℝ v a - inner ℝ a b * inner ℝ v b) • a +
      (inner ℝ a a * inner ℝ v b - inner ℝ a b * inner ℝ v a) • b := by
  ext idx
  fin_cases idx <;>
    simp [cross3_def, cross_apply, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, dotProduct, Fin.sum_univ_three] <;>
    ring

private lemma tmbNormal_eq_pm_on_properFrontal {x : ℝ² → ℝ³} {w₁ w₂ : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hprop₁ : IsProperFrontalOn x w₁ U) (hw₂ : IsTangentMovingBaseOn x w₂ U)
    {q : ℝ²} (hq : q ∈ U) :
    tmbNormal w₁ q = tmbNormal w₂ q ∨ tmbNormal w₁ q = -tmbNormal w₂ q := by
  have hw₁ := hprop₁.1
  have hreg : ∀ r ∈ U \ singularSet x,
      tmbNormal w₁ r = tmbNormal w₂ r ∨ tmbNormal w₁ r = -tmbNormal w₂ r := by
    intro r hr
    have hlam₁ : tmbDensity x w₁ r ≠ 0 :=
      (mem_diff_singularSet_iff_tmbDensity_ne_zero hw₁ hr.1).mp hr
    have hlam₂ : tmbDensity x w₂ r ≠ 0 :=
      (mem_diff_singularSet_iff_tmbDensity_ne_zero hw₂ hr.1).mp hr
    have hc₁ := hw₁.normalCross_eq_tmbDensity_smul hr.1
    have hc₂ := hw₂.normalCross_eq_tmbDensity_smul hr.1
    have hrel : tmbDensity x w₁ r • tmbCross w₁ r = tmbDensity x w₂ r • tmbCross w₂ r :=
      hc₁.symm.trans hc₂
    let c : ℝ := tmbDensity x w₂ r / tmbDensity x w₁ r
    have hc_ne : c ≠ 0 := div_ne_zero hlam₂ hlam₁
    have hsc : tmbCross w₁ r = c • tmbCross w₂ r := by
      calc
        tmbCross w₁ r = (tmbDensity x w₁ r)⁻¹ • (tmbDensity x w₁ r • tmbCross w₁ r) := by
            rw [inv_smul_smul₀ hlam₁]
        _ = (tmbDensity x w₁ r)⁻¹ • (tmbDensity x w₂ r • tmbCross w₂ r) := by rw [hrel]
        _ = c • tmbCross w₂ r := by rw [smul_smul]; dsimp [c]; rw [div_eq_inv_mul]
    have h1 : tmbNormal w₁ r = (c / |c|) • tmbNormal w₂ r := by
      rw [tmbNormal_def, tmbNormal_def, hsc, norm_smul, Real.norm_eq_abs, mul_inv,
        smul_smul, smul_smul, div_eq_mul_inv]
      congr 1; ring
    rcases lt_or_gt_of_ne hc_ne with hneg | hpos
    · right; rw [h1, abs_of_neg hneg, div_neg_self hneg.ne, neg_one_smul]
    · left; rw [h1, abs_of_pos hpos, div_self hpos.ne', one_smul]
  by_contra hneither
  push Not at hneither
  have hc1 : ContinuousAt (tmbNormal w₁) q :=
    hw₁.contDiffOn_tmbNormal.continuousOn.continuousAt (hw₁.isOpen.mem_nhds hq)
  have hc2 : ContinuousAt (tmbNormal w₂) q :=
    hw₂.contDiffOn_tmbNormal.continuousOn.continuousAt (hw₂.isOpen.mem_nhds hq)
  have hev1 : ∀ᶠ r in 𝓝 q, tmbNormal w₁ r ≠ tmbNormal w₂ r := by
    filter_upwards [(hc1.sub hc2).eventually_ne (sub_ne_zero.mpr hneither.1)] with r hr heq
    exact hr (sub_eq_zero.mpr heq)
  have hev2 : ∀ᶠ r in 𝓝 q, tmbNormal w₁ r ≠ -tmbNormal w₂ r := by
    have h0 : (tmbNormal w₁ + tmbNormal w₂) q ≠ 0 := fun h ↦
      hneither.2 (eq_neg_of_add_eq_zero_left h)
    filter_upwards [(hc1.add hc2).eventually_ne h0] with r hr heq
    exact hr (add_eq_zero_iff_eq_neg.mpr heq)
  have hq_cl := hprop₁.subset_closure_diff hw₁.isOpen Subset.rfl hq
  obtain ⟨r, ⟨hr1, hr2⟩, hr_reg⟩ :=
    (mem_closure_iff_nhds.mp hq_cl) _ (hev1.and hev2)
  rcases hreg r hr_reg with hpos | hneg
  · exact hr1 hpos
  · exact hr2 hneg

/-- Smooth change-of-basis ratio between two tangent moving bases `w₁` and `w₂` of a proper
frontal `(x, w₁)` on `U`: there exists `ρ ∈ C^∞(U, ℝ)` nonvanishing on `U` such that
`λ_{Ω₁} = ρ · λ_{Ω₂}` on `U`. -/
theorem exists_smooth_tmbDensity_ratio {x : ℝ² → ℝ³} {w₁ w₂ : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hprop₁ : IsProperFrontalOn x w₁ U) (hw₂ : IsTangentMovingBaseOn x w₂ U) :
    ∃ ρ : ℝ² → ℝ, ContDiffOn ℝ ∞ ρ U ∧ (∀ q ∈ U, ρ q ≠ 0) ∧
      ∀ q ∈ U, tmbDensity x w₁ q = ρ q * tmbDensity x w₂ q := by
  have hw₁ := hprop₁.1
  let I₁ : ℝ² → Matrix (Fin 2) (Fin 2) ℝ := tmbFirstForm w₁
  let G : ℝ² → Matrix (Fin 2) (Fin 2) ℝ := fun q ↦
    Matrix.of fun i j ↦ inner ℝ (w₁ q i) (w₂ q j)
  let A : ℝ² → Matrix (Fin 2) (Fin 2) ℝ := fun q ↦
    ((I₁ q).det)⁻¹ • ((I₁ q).adjugate * G q)
  have hI₁_cd (i j : Fin 2) : ContDiffOn ℝ ∞ (fun q ↦ I₁ q i j) U :=
    (contDiffOn_tmb_vec hw₁ i).inner ℝ (contDiffOn_tmb_vec hw₁ j)
  have hG_cd (i j : Fin 2) : ContDiffOn ℝ ∞ (fun q ↦ G q i j) U :=
    (contDiffOn_tmb_vec hw₁ i).inner ℝ (contDiffOn_tmb_vec hw₂ j)
  have hdet_pos : ∀ q ∈ U, 0 < (I₁ q).det := fun q hq ↦ (hw₁.tmbFirstForm_posDef hq).det_pos
  have hdet_cd : ContDiffOn ℝ ∞ (fun q ↦ (I₁ q).det) U := by
    have heq : (fun q ↦ (I₁ q).det) =
        fun q ↦ I₁ q 0 0 * I₁ q 1 1 - I₁ q 0 1 * I₁ q 1 0 := by
      funext q; simp [Matrix.det_fin_two]
    rw [heq]
    exact ((hI₁_cd 0 0).mul (hI₁_cd 1 1)).sub ((hI₁_cd 0 1).mul (hI₁_cd 1 0))
  have hadj_cd (i j : Fin 2) : ContDiffOn ℝ ∞ (fun q ↦ (I₁ q).adjugate i j) U := by
    fin_cases i <;> fin_cases j
    · convert hI₁_cd 1 1 using 2; simp [Matrix.adjugate_fin_two]
    · convert (hI₁_cd 0 1).neg using 2; simp [Matrix.adjugate_fin_two]
    · convert (hI₁_cd 1 0).neg using 2; simp [Matrix.adjugate_fin_two]
    · convert hI₁_cd 0 0 using 2; simp [Matrix.adjugate_fin_two]
  have hA_cd (i j : Fin 2) : ContDiffOn ℝ ∞ (fun q ↦ A q i j) U := by
    have hinv_cd : ContDiffOn ℝ ∞ (fun q ↦ ((I₁ q).det)⁻¹) U :=
      hdet_cd.inv fun q hq ↦ (hdet_pos q hq).ne'
    have hmul_cd : ContDiffOn ℝ ∞ (fun q ↦ ((I₁ q).adjugate * G q) i j) U := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      exact ((hadj_cd i 0).mul (hG_cd 0 j)).add ((hadj_cd i 1).mul (hG_cd 1 j))
    exact hinv_cd.mul hmul_cd
  have hA_basis (q : ℝ²) (hq : q ∈ U) (k : Fin 2) :
      w₂ q k = A q 0 k • w₁ q 0 + A q 1 k • w₁ q 1 := by
    have hmem : w₂ q k ∈ Submodule.span ℝ (Set.range (w₁ q)) := by
      have hdecomp := lagrange_cross_decomp (w₁ q 0) (w₁ q 1) (w₂ q k)
      have horth : inner ℝ (w₂ q k) (cross3 (w₁ q 0) (w₁ q 1)) = 0 := by
        have h1 : inner ℝ (w₂ q k) (tmbNormal w₁ q) = 0 := by
          rcases tmbNormal_eq_pm_on_properFrontal hprop₁ hw₂ hq with hp | hm
          · rw [hp]; exact inner_base_tmbNormal w₂ q k
          · rw [hm, inner_neg_right, inner_base_tmbNormal w₂ q k, neg_zero]
        rw [tmbNormal_def, tmbCross_def, real_inner_smul_right] at h1
        have hn_ne : ‖cross3 (w₁ q 0) (w₁ q 1)‖ ≠ 0 :=
          norm_ne_zero_iff.mpr (hw₁.tmbCross_ne_zero hq)
        exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hn_ne)
      have hcn_sq : inner ℝ (cross3 (w₁ q 0) (w₁ q 1)) (cross3 (w₁ q 0) (w₁ q 1)) ≠ 0 := by
        rw [real_inner_self_eq_norm_sq]
        exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (hw₁.tmbCross_ne_zero hq))
      rw [horth, zero_smul, sub_zero] at hdecomp
      have hw₂_eq : w₂ q k =
          ((inner ℝ (cross3 (w₁ q 0) (w₁ q 1)) (cross3 (w₁ q 0) (w₁ q 1)))⁻¹ *
            (inner ℝ (w₁ q 1) (w₁ q 1) * inner ℝ (w₂ q k) (w₁ q 0) -
              inner ℝ (w₁ q 0) (w₁ q 1) * inner ℝ (w₂ q k) (w₁ q 1))) • w₁ q 0 +
          ((inner ℝ (cross3 (w₁ q 0) (w₁ q 1)) (cross3 (w₁ q 0) (w₁ q 1)))⁻¹ *
            (inner ℝ (w₁ q 0) (w₁ q 0) * inner ℝ (w₂ q k) (w₁ q 1) -
              inner ℝ (w₁ q 0) (w₁ q 1) * inner ℝ (w₂ q k) (w₁ q 0))) • w₁ q 1 := by
        calc
          w₂ q k = (inner ℝ (cross3 (w₁ q 0) (w₁ q 1)) (cross3 (w₁ q 0) (w₁ q 1)))⁻¹ •
              (inner ℝ (cross3 (w₁ q 0) (w₁ q 1)) (cross3 (w₁ q 0) (w₁ q 1)) • w₂ q k) := by
              rw [inv_smul_smul₀ hcn_sq]
          _ = _ := by rw [hdecomp, smul_add, smul_smul, smul_smul]
      rw [hw₂_eq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    rcases Finsupp.mem_span_range_iff_exists_finsupp.mp hmem with ⟨c, hc⟩
    have hc' : c 0 • w₁ q 0 + c 1 • w₁ q 1 = w₂ q k := by
      simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using hc
    have hI₁_unit : IsUnit (I₁ q).det := (hdet_pos q hq).ne'.isUnit
    have hI₁_inv : (I₁ q)⁻¹ = ((I₁ q).det)⁻¹ • (I₁ q).adjugate := by
      have h1 : (I₁ q).adjugate * I₁ q = (I₁ q).det • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
        Matrix.adjugate_mul (I₁ q)
      calc
        (I₁ q)⁻¹ = ((I₁ q).det)⁻¹ • (((I₁ q).det • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * (I₁ q)⁻¹) := by
            rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ (hdet_pos q hq).ne',
              one_smul]
        _ = ((I₁ q).det)⁻¹ • (((I₁ q).adjugate * I₁ q) * (I₁ q)⁻¹) := by rw [← h1]
        _ = ((I₁ q).det)⁻¹ • (I₁ q).adjugate := by
            rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hI₁_unit, Matrix.mul_one]
    have hG_col : (fun i ↦ G q i k) = I₁ q *ᵥ (fun i ↦ c i) := by
      ext i
      simp only [G, I₁, Matrix.of_apply, Matrix.mulVec, dotProduct, tmbFirstForm_apply,
        Fin.sum_univ_two, ← hc', inner_add_right, inner_smul_right]
      ring
    have hc_eq : (fun i ↦ c i) = fun i ↦ A q i k := by
      calc
        (fun i ↦ c i) = (I₁ q)⁻¹ *ᵥ (I₁ q *ᵥ (fun i ↦ c i)) := by
            rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hI₁_unit, Matrix.one_mulVec]
        _ = (((I₁ q).det)⁻¹ • (I₁ q).adjugate) *ᵥ (fun i ↦ G q i k) := by rw [hI₁_inv, hG_col]
        _ = fun i ↦ A q i k := by
            ext i
            simp only [A, Matrix.smul_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
              smul_eq_mul, Fin.sum_univ_two]
            ring
    rw [← hc', congrFun hc_eq 0, congrFun hc_eq 1]
  have hA_det_ne : ∀ q ∈ U, (A q).det ≠ 0 := by
    intro q hq hdet0
    obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hcomb : v 0 • w₂ q 0 + v 1 • w₂ q 1 = 0 := by
      rw [hA_basis q hq 0, hA_basis q hq 1]
      have hv0 : A q 0 0 * v 0 + A q 0 1 * v 1 = 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv_mul 0
      have hv1 : A q 1 0 * v 0 + A q 1 1 * v 1 = 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv_mul 1
      calc
        v 0 • (A q 0 0 • w₁ q 0 + A q 1 0 • w₁ q 1) +
            v 1 • (A q 0 1 • w₁ q 0 + A q 1 1 • w₁ q 1)
          = (A q 0 0 * v 0 + A q 0 1 * v 1) • w₁ q 0 +
            (A q 1 0 * v 0 + A q 1 1 * v 1) • w₁ q 1 := by module
        _ = (0 : ℝ) • w₁ q 0 + (0 : ℝ) • w₁ q 1 := by rw [hv0, hv1]
        _ = 0 := by simp
    have hli := Fintype.linearIndependent_iff.mp (hw₂.linearIndependent hq) v
      (by simpa [Fin.sum_univ_two] using hcomb)
    exact hv_ne (funext hli)
  have hL_rel : ∀ q ∈ U, tmbLambda x w₁ q = tmbLambda x w₂ q * (A q)ᵀ := by
    intro q hq
    have hcol (i : Fin 2) :
        tmbLambda x w₁ q i 0 • w₁ q 0 + tmbLambda x w₁ q i 1 • w₁ q 1 =
        (tmbLambda x w₂ q * (A q)ᵀ) i 0 • w₁ q 0 +
          (tmbLambda x w₂ q * (A q)ᵀ) i 1 • w₁ q 1 := by
      rw [← hw₁.paramTangent_eq_sum_base hq i, hw₂.paramTangent_eq_sum_base hq i,
        hA_basis q hq 0, hA_basis q hq 1]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
      module
    ext i j
    have hdiff : (tmbLambda x w₁ q i 0 - (tmbLambda x w₂ q * (A q)ᵀ) i 0) • w₁ q 0 +
        (tmbLambda x w₁ q i 1 - (tmbLambda x w₂ q * (A q)ᵀ) i 1) • w₁ q 1 = 0 := by
      calc
        (tmbLambda x w₁ q i 0 - (tmbLambda x w₂ q * (A q)ᵀ) i 0) • w₁ q 0 +
            (tmbLambda x w₁ q i 1 - (tmbLambda x w₂ q * (A q)ᵀ) i 1) • w₁ q 1
          = (tmbLambda x w₁ q i 0 • w₁ q 0 + tmbLambda x w₁ q i 1 • w₁ q 1) -
            ((tmbLambda x w₂ q * (A q)ᵀ) i 0 • w₁ q 0 +
              (tmbLambda x w₂ q * (A q)ᵀ) i 1 • w₁ q 1) := by module
        _ = 0 := by rw [hcol i, sub_self]
    have hc := Fintype.linearIndependent_iff.mp (hw₁.linearIndependent hq)
      ![tmbLambda x w₁ q i 0 - (tmbLambda x w₂ q * (A q)ᵀ) i 0,
        tmbLambda x w₁ q i 1 - (tmbLambda x w₂ q * (A q)ᵀ) i 1]
      (by simpa [Fin.sum_univ_two] using hdiff)
    fin_cases j
    · exact sub_eq_zero.mp (hc 0)
    · exact sub_eq_zero.mp (hc 1)
  refine ⟨fun q ↦ (A q).det, ?_, hA_det_ne, fun q hq ↦ ?_⟩
  · have heq : (fun q ↦ (A q).det) =
        fun q ↦ A q 0 0 * A q 1 1 - A q 0 1 * A q 1 0 := by
      funext q; simp [Matrix.det_fin_two]
    rw [heq]
    exact ((hA_cd 0 0).mul (hA_cd 1 1)).sub ((hA_cd 0 1).mul (hA_cd 1 0))
  · rw [tmbDensity_def, hL_rel q hq, Matrix.det_mul, Matrix.det_transpose,
      mul_comm, ← tmbDensity_def]

/-- **Lemma 4.1(1) (`\label{la}`)**: on any compact subset `W ⊆ U`, local boundedness
`|a| ≤ C₁ |λ_{Ω₁}|` implies `|a| ≤ C₂ |λ_{Ω₂}|` for any other tangent moving base `w₂` of `x`. -/
theorem tmb_changeOfBasis_bound {x : ℝ² → ℝ³} {w₁ w₂ : ℝ² → (Fin 2 → ℝ³)}
    {U W : Set ℝ²} {a : ℝ² → ℝ}
    (hprop₁ : IsProperFrontalOn x w₁ U) (hw₂ : IsTangentMovingBaseOn x w₂ U)
    (hW : IsCompact W) (hWU : W ⊆ U)
    (hb : ∃ C₁ > 0, ∀ q ∈ W, |a q| ≤ C₁ * |tmbDensity x w₁ q|) :
    ∃ C₂ > 0, ∀ q ∈ W, |a q| ≤ C₂ * |tmbDensity x w₂ q| := by
  obtain ⟨ρ, hρ_cd, _, hρ_eq⟩ := exists_smooth_tmbDensity_ratio hprop₁ hw₂
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := hb
  by_cases hW_ne : W.Nonempty
  · obtain ⟨q₀, hq₀, hmax⟩ := hW.exists_isMaxOn hW_ne (hρ_cd.continuousOn.norm.mono hWU)
    let C₂ : ℝ := C₁ * |ρ q₀| + 1
    refine ⟨C₂, by positivity, fun q hq ↦ ?_⟩
    have hρ_le : |ρ q| ≤ |ρ q₀| := hmax hq
    have h1 := hC₁ q hq
    rw [hρ_eq q (hWU hq), abs_mul] at h1
    have h2 : C₁ * (|ρ q| * |tmbDensity x w₂ q|) ≤ C₂ * |tmbDensity x w₂ q| := by
      have hnn1 : 0 ≤ |tmbDensity x w₂ q| := abs_nonneg _
      have hnn2 : 0 ≤ C₁ * |tmbDensity x w₂ q| := by positivity
      calc
        C₁ * (|ρ q| * |tmbDensity x w₂ q|)
          = |ρ q| * (C₁ * |tmbDensity x w₂ q|) := by ring
        _ ≤ |ρ q₀| * (C₁ * |tmbDensity x w₂ q|) := mul_le_mul_of_nonneg_right hρ_le hnn2
        _ ≤ (C₁ * |ρ q₀| + 1) * |tmbDensity x w₂ q| := by nlinarith
    exact h1.trans h2
  · rw [Set.not_nonempty_iff_eq_empty] at hW_ne
    exact ⟨1, zero_lt_one, fun q hq ↦ by simp [hW_ne] at hq⟩

/-- **Lemma 4.1(2) (`\label{la}`)**: on any open subset `V ⊆ U`, `a ∈ 𝔗_{Ω₁}(V) ↔ a ∈ 𝔗_{Ω₂}(V)`. -/
theorem inPrincipalIdealOn_tmbDensity_iff {x : ℝ² → ℝ³} {w₁ w₂ : ℝ² → (Fin 2 → ℝ³)}
    {U V : Set ℝ²} {a : ℝ² → ℝ}
    (hprop₁ : IsProperFrontalOn x w₁ U) (hw₂ : IsTangentMovingBaseOn x w₂ U)
    (hVU : V ⊆ U) :
    InPrincipalIdealOn a (tmbDensity x w₁) V ↔ InPrincipalIdealOn a (tmbDensity x w₂) V := by
  obtain ⟨ρ, hρ_cd, hρ_ne, hρ_eq⟩ := exists_smooth_tmbDensity_ratio hprop₁ hw₂
  refine ⟨?_, ?_⟩
  · rintro ⟨φ, hφ_cd, hφ_eq⟩
    refine ⟨fun q ↦ φ q * ρ q, hφ_cd.mul (hρ_cd.mono hVU), fun q hq ↦ ?_⟩
    rw [hφ_eq q hq, hρ_eq q (hVU hq)]
    ring
  · rintro ⟨φ, hφ_cd, hφ_eq⟩
    refine ⟨fun q ↦ φ q / ρ q,
      hφ_cd.div (hρ_cd.mono hVU) fun q hq ↦ hρ_ne q (hVU hq), fun q hq ↦ ?_⟩
    rw [hφ_eq q hq, hρ_eq q (hVU hq)]
    have hne := hρ_ne q (hVU hq)
    field_simp [hne]

private lemma contDiffAt_jacobianMat_entry {h : ℝ² → ℝ²} {q : ℝ²}
    (hh : ContDiffAt ℝ ∞ h q) (i j : Fin 2) :
    ContDiffAt ℝ ∞ (fun r ↦ jacobianMat h r i j) q := by
  have heq : (fun r ↦ jacobianMat h r i j) =
      fun r ↦ (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) i)
        ((fderiv ℝ h r) (EuclideanSpace.single j 1)) := by
    funext r; rw [jacobianMat_apply]; rfl
  rw [heq]
  exact (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) i).contDiff.contDiffAt.comp q
    ((hh.fderiv_right (by simp)).clm_apply contDiffAt_const)

private lemma contDiffOn_jacobianMat_entry {h : ℝ² → ℝ²} {Z : Set ℝ²}
    (hZ : IsOpen Z) (hh : ContDiffOn ℝ ∞ h Z) (i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun r ↦ jacobianMat h r i j) Z :=
  fun _ hq ↦
    (contDiffAt_jacobianMat_entry (hh.contDiffAt (hZ.mem_nhds hq)) i j).contDiffWithinAt

private lemma paramTangent_comp_eq_sum {f : ℝ² → ℝ³} {h : ℝ² → ℝ²} {q : ℝ²}
    (hf : DifferentiableAt ℝ f (h q)) (hh : DifferentiableAt ℝ h q) (i : Fin 2) :
    ParametricSurface.paramTangent (f ∘ h) q i =
      jacobianMat h q 0 i • ParametricSurface.paramTangent f (h q) 0 +
      jacobianMat h q 1 i • ParametricSurface.paramTangent f (h q) 1 := by
  rw [ParametricSurface.paramTangent_def, fderiv_comp q hf hh, ContinuousLinearMap.comp_apply]
  have hv : fderiv ℝ h q (EuclideanSpace.single i 1) =
      jacobianMat h q 0 i • EuclideanSpace.single 0 1 +
      jacobianMat h q 1 i • EuclideanSpace.single 1 1 := by
    ext k; fin_cases k <;> simp [jacobianMat_apply]
  rw [hv, map_add, map_smul, map_smul, ParametricSurface.paramTangent_def,
    ParametricSurface.paramTangent_def]

/-- Transformation of the second fundamental form matrix `II` under pullback:
`II_{x ∘ h, Ω^h}(q) = sgn(det Dh(q)) (Dh(q))ᵀ II_{x, Ω}(h(q)) Dh(q)`. -/
theorem tmbSurfaceSecondForm_comp_tmbPullback {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U V : Set ℝ²} {h : ℝ² → ℝ²} (hw : IsTangentMovingBaseOn x w U) (hV : IsOpen V)
    (hh : ContDiffOn ℝ ∞ h V) (hmaps : MapsTo h V U)
    (hdet : ∀ q ∈ V, (jacobianMat h q).det ≠ 0) {q : ℝ²} (hq : q ∈ V) :
    tmbSurfaceSecondForm (x ∘ h) (tmbPullback w h) q =
      (if 0 < (jacobianMat h q).det then (1 : ℝ) else -1) •
        ((jacobianMat h q)ᵀ * tmbSurfaceSecondForm x w (h q) * jacobianMat h q) := by
  let J := jacobianMat h q
  let s : ℝ := if 0 < J.det then 1 else -1
  have hdet_cont : ContinuousAt (fun r ↦ (jacobianMat h r).det) q := by
    have heq : (fun r ↦ (jacobianMat h r).det) =
        fun r ↦ jacobianMat h r 0 0 * jacobianMat h r 1 1 -
          jacobianMat h r 0 1 * jacobianMat h r 1 0 := by
      funext r; simp [Matrix.det_fin_two]
    rw [heq]
    have hhi := hh.contDiffAt (hV.mem_nhds hq)
    exact (((contDiffAt_jacobianMat_entry hhi 0 0).continuousAt.mul
      (contDiffAt_jacobianMat_entry hhi 1 1).continuousAt).sub
      ((contDiffAt_jacobianMat_entry hhi 0 1).continuousAt.mul
      (contDiffAt_jacobianMat_entry hhi 1 0).continuousAt))
  have hneq_ev : ∀ᶠ r in 𝓝 q, (jacobianMat h r).det ≠ 0 :=
    hdet_cont.eventually_ne (hdet q hq)
  have hs_ev : ∀ᶠ r in 𝓝 q,
      (if 0 < (jacobianMat h r).det then (1 : ℝ) else -1) = s := by
    rcases lt_or_gt_of_ne (hdet q hq) with hneg | hpos
    · filter_upwards [hdet_cont.eventually (gt_mem_nhds hneg)] with r hr
      simp [s, J, not_lt.mpr hr.le, not_lt.mpr hneg.le]
    · filter_upwards [hdet_cont.eventually (lt_mem_nhds hpos)] with r hr
      simp [s, J, hr, hpos]
  have hn_ev : tmbNormal (tmbPullback w h) =ᶠ[𝓝 q] fun r ↦ s • tmbNormal w (h r) := by
    filter_upwards [hneq_ev, hs_ev] with r hr1 hr2
    rw [tmbNormal_tmbPullback hr1, hr2]
  have hnd : DifferentiableAt ℝ (tmbNormal w) (h q) :=
    (hw.contDiffOn_tmbNormal.contDiffAt (hw.isOpen.mem_nhds (hmaps hq))).differentiableAt (by simp)
  have hhd : DifferentiableAt ℝ h q := (hh.contDiffAt (hV.mem_nhds hq)).differentiableAt (by simp)
  have hcomp_nd : DifferentiableAt ℝ (tmbNormal w ∘ h) q := hnd.comp q hhd
  have hcomp_smul : (fun r ↦ s • tmbNormal w (h r)) = s • (tmbNormal w ∘ h) := rfl
  have hfd_n : ParametricSurface.paramTangent (tmbNormal (tmbPullback w h)) q =
      fun j ↦ s • ParametricSurface.paramTangent (tmbNormal w ∘ h) q j := by
    funext j
    rw [ParametricSurface.paramTangent_def, hn_ev.fderiv_eq, hcomp_smul,
      fderiv_const_smul hcomp_nd s, smul_apply, ParametricSurface.paramTangent_def]
  have hII_w : tmbSecondForm (tmbPullback w h) q =
      s • (Jᵀ * tmbSecondForm w (h q) * J) := by
    ext i j
    simp only [tmbSecondForm_apply, tmbPullback_eq_sum, hfd_n, Matrix.smul_apply,
      Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul, Fin.sum_univ_two]
    rw [paramTangent_comp_eq_sum hnd hhd j,
      inner_smul_right, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right]
    simp only [RCLike.conj_to_real]
    dsimp [J]
    ring
  have hw_pb := tmbPullback_isTangentMovingBaseOn hw hV hh hmaps hdet
  have hJT : IsUnit Jᵀ.det := by rw [Matrix.det_transpose]; exact (hdet q hq).isUnit
  rw [hw_pb.secondFundForm_eq hq, tmbLambda_tmbPullback hw hV hh hmaps hdet hq,
    hII_w, hw.secondFundForm_eq (hmaps hq)]
  dsimp [J, s]
  calc
    (jacobianMat h q)ᵀ * tmbLambda x w (h q) * ((jacobianMat h q)ᵀ)⁻¹ *
        ((if 0 < (jacobianMat h q).det then (1 : ℝ) else -1) •
          ((jacobianMat h q)ᵀ * tmbSecondForm w (h q) * jacobianMat h q))
      = (if 0 < (jacobianMat h q).det then (1 : ℝ) else -1) •
          ((jacobianMat h q)ᵀ * tmbLambda x w (h q) *
            (((jacobianMat h q)ᵀ)⁻¹ * (jacobianMat h q)ᵀ) *
            tmbSecondForm w (h q) * jacobianMat h q) := by
          simp only [Matrix.mul_smul, Matrix.mul_assoc]
    _ = (if 0 < (jacobianMat h q).det then (1 : ℝ) else -1) •
          ((jacobianMat h q)ᵀ * (tmbLambda x w (h q) * tmbSecondForm w (h q)) *
            jacobianMat h q) := by
          rw [Matrix.nonsing_inv_mul _ hJT, Matrix.mul_one]
          simp only [Matrix.mul_assoc]

/-- **Lemma 4.2(1) (`\label{lb}`)**: boundedness of the second fundamental form coefficients
`e, f, g` relative to `|λ_Ω|` on a compact set `W` is invariant under local diffeomorphisms. -/
theorem tmb_reparam_secondForm_bound {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U Z W : Set ℝ²} {h : ℝ² → ℝ²}
    (hw : IsTangentMovingBaseOn x w U) (hZ : IsOpen Z)
    (hh : ContDiffOn ℝ ∞ h Z) (hmaps : MapsTo h Z U)
    (hdet : ∀ r ∈ Z, (jacobianMat h r).det ≠ 0)
    (hW_comp : IsCompact W) (hWZ : W ⊆ Z)
    (hb : ∃ C₁ > 0, ∀ q ∈ W,
      |tmbSurfaceSecondForm x w (h q) 0 0| ≤ C₁ * |tmbDensity x w (h q)| ∧
      |tmbSurfaceSecondForm x w (h q) 0 1| ≤ C₁ * |tmbDensity x w (h q)| ∧
      |tmbSurfaceSecondForm x w (h q) 1 1| ≤ C₁ * |tmbDensity x w (h q)|) :
    ∃ C₂ > 0, ∀ q ∈ W,
      |tmbSurfaceSecondForm (x ∘ h) (tmbPullback w h) q 0 0| ≤
        C₂ * |tmbDensity (x ∘ h) (tmbPullback w h) q| ∧
      |tmbSurfaceSecondForm (x ∘ h) (tmbPullback w h) q 0 1| ≤
        C₂ * |tmbDensity (x ∘ h) (tmbPullback w h) q| ∧
      |tmbSurfaceSecondForm (x ∘ h) (tmbPullback w h) q 1 1| ≤
        C₂ * |tmbDensity (x ∘ h) (tmbPullback w h) q| := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := hb
  by_cases hW_ne : W.Nonempty
  · have hJ_cont : ContinuousOn (fun q ↦
        |jacobianMat h q 0 0| + |jacobianMat h q 0 1| +
        |jacobianMat h q 1 0| + |jacobianMat h q 1 1|) W :=
      (((((contDiffOn_jacobianMat_entry hZ hh 0 0).continuousOn.mono hWZ).norm.add
        ((contDiffOn_jacobianMat_entry hZ hh 0 1).continuousOn.mono hWZ).norm).add
        ((contDiffOn_jacobianMat_entry hZ hh 1 0).continuousOn.mono hWZ).norm).add
        ((contDiffOn_jacobianMat_entry hZ hh 1 1).continuousOn.mono hWZ).norm)
    obtain ⟨q₀, hq₀, hmax⟩ := hW_comp.exists_isMaxOn hW_ne hJ_cont
    let B : ℝ := |jacobianMat h q₀ 0 0| + |jacobianMat h q₀ 0 1| +
      |jacobianMat h q₀ 1 0| + |jacobianMat h q₀ 1 1| + 1
    have hB_pos : 0 < B := by positivity
    let C₂ : ℝ := 4 * B ^ 2 * C₁ + 1
    refine ⟨C₂, by positivity, fun q hq ↦ ?_⟩
    have hlam_eq := tmbDensity_tmbPullback hw hZ hh hmaps hdet (hWZ hq)
    have hII_eq := tmbSurfaceSecondForm_comp_tmbPullback hw hZ hh hmaps hdet (hWZ hq)
    have hsym := hw.tmbSurfaceSecondForm_isSymm (hmaps (hWZ hq))
    have hf10 : tmbSurfaceSecondForm x w (h q) 1 0 = tmbSurfaceSecondForm x w (h q) 0 1 :=
      (congrFun (congrFun hsym.eq 1) 0).symm
    have hJ_le : ∀ a b : Fin 2, |jacobianMat h q a b| ≤ B := by
      have hm := hmax hq
      intro a b
      have h0 : 0 ≤ |jacobianMat h q 0 0| := abs_nonneg _
      have h1 : 0 ≤ |jacobianMat h q 0 1| := abs_nonneg _
      have h2 : 0 ≤ |jacobianMat h q 1 0| := abs_nonneg _
      have h3 : 0 ≤ |jacobianMat h q 1 1| := abs_nonneg _
      fin_cases a <;> fin_cases b <;> dsimp [B] at hm ⊢ <;> linarith
    obtain ⟨he0, hf0, hg0⟩ := hC₁ q hq
    have hs_abs : |if 0 < (jacobianMat h q).det then (1 : ℝ) else -1| = 1 := by
      split_ifs <;> norm_num
    have hentry (a b : Fin 2) :
        |tmbSurfaceSecondForm (x ∘ h) (tmbPullback w h) q a b| ≤
          C₂ * |tmbDensity (x ∘ h) (tmbPullback w h) q| := by
      rw [hII_eq, hlam_eq]
      simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_two, smul_eq_mul, abs_mul, hs_abs, one_mul, hf10]
      have hJa0 : |jacobianMat h q 0 a| ≤ B := hJ_le 0 a
      have hJa1 : |jacobianMat h q 1 a| ≤ B := hJ_le 1 a
      have hJb0 : |jacobianMat h q 0 b| ≤ B := hJ_le 0 b
      have hJb1 : |jacobianMat h q 1 b| ≤ B := hJ_le 1 b
      set L := |tmbDensity x w (h q)|
      have hL_nn : 0 ≤ L := abs_nonneg _
      have hprod_le (u v : ℝ) (hu : |u| ≤ B) (hv : |v| ≤ B) (w_val : ℝ) (hw_le : |w_val| ≤ C₁ * L) :
          |u * w_val * v| ≤ B ^ 2 * (C₁ * L) := by
        rw [abs_mul, abs_mul]
        have h1 : |u| * |w_val| ≤ B * (C₁ * L) :=
          mul_le_mul hu hw_le (abs_nonneg _) hB_pos.le
        have h2 : |u| * |w_val| * |v| ≤ (B * (C₁ * L)) * B :=
          mul_le_mul h1 hv (abs_nonneg _) (by positivity)
        linarith [show (B * (C₁ * L)) * B = B ^ 2 * (C₁ * L) by ring]
      have ht1 := hprod_le (jacobianMat h q 0 a) (jacobianMat h q 0 b) hJa0 hJb0
        (tmbSurfaceSecondForm x w (h q) 0 0) he0
      have ht2 := hprod_le (jacobianMat h q 1 a) (jacobianMat h q 0 b) hJa1 hJb0
        (tmbSurfaceSecondForm x w (h q) 0 1) hf0
      have ht3 := hprod_le (jacobianMat h q 0 a) (jacobianMat h q 1 b) hJa0 hJb1
        (tmbSurfaceSecondForm x w (h q) 0 1) hf0
      have ht4 := hprod_le (jacobianMat h q 1 a) (jacobianMat h q 1 b) hJa1 hJb1
        (tmbSurfaceSecondForm x w (h q) 1 1) hg0
      have htri : |((jacobianMat h q 0 a * tmbSurfaceSecondForm x w (h q) 0 0 +
            jacobianMat h q 1 a * tmbSurfaceSecondForm x w (h q) 0 1) * jacobianMat h q 0 b +
          (jacobianMat h q 0 a * tmbSurfaceSecondForm x w (h q) 0 1 +
            jacobianMat h q 1 a * tmbSurfaceSecondForm x w (h q) 1 1) * jacobianMat h q 1 b)| ≤
          |jacobianMat h q 0 a * tmbSurfaceSecondForm x w (h q) 0 0 * jacobianMat h q 0 b| +
          |jacobianMat h q 1 a * tmbSurfaceSecondForm x w (h q) 0 1 * jacobianMat h q 0 b| +
          |jacobianMat h q 0 a * tmbSurfaceSecondForm x w (h q) 0 1 * jacobianMat h q 1 b| +
          |jacobianMat h q 1 a * tmbSurfaceSecondForm x w (h q) 1 1 * jacobianMat h q 1 b| := by
        have hring : ((jacobianMat h q 0 a * tmbSurfaceSecondForm x w (h q) 0 0 +
              jacobianMat h q 1 a * tmbSurfaceSecondForm x w (h q) 0 1) * jacobianMat h q 0 b +
            (jacobianMat h q 0 a * tmbSurfaceSecondForm x w (h q) 0 1 +
              jacobianMat h q 1 a * tmbSurfaceSecondForm x w (h q) 1 1) * jacobianMat h q 1 b) =
            (jacobianMat h q 0 a * tmbSurfaceSecondForm x w (h q) 0 0 * jacobianMat h q 0 b +
              jacobianMat h q 1 a * tmbSurfaceSecondForm x w (h q) 0 1 * jacobianMat h q 0 b) +
            (jacobianMat h q 0 a * tmbSurfaceSecondForm x w (h q) 0 1 * jacobianMat h q 1 b +
              jacobianMat h q 1 a * tmbSurfaceSecondForm x w (h q) 1 1 * jacobianMat h q 1 b) := by
          ring
        rw [hring]
        linarith [abs_add_le
          (jacobianMat h q 0 a * tmbSurfaceSecondForm x w (h q) 0 0 * jacobianMat h q 0 b +
            jacobianMat h q 1 a * tmbSurfaceSecondForm x w (h q) 0 1 * jacobianMat h q 0 b)
          (jacobianMat h q 0 a * tmbSurfaceSecondForm x w (h q) 0 1 * jacobianMat h q 1 b +
            jacobianMat h q 1 a * tmbSurfaceSecondForm x w (h q) 1 1 * jacobianMat h q 1 b),
          abs_add_le
            (jacobianMat h q 0 a * tmbSurfaceSecondForm x w (h q) 0 0 * jacobianMat h q 0 b)
            (jacobianMat h q 1 a * tmbSurfaceSecondForm x w (h q) 0 1 * jacobianMat h q 0 b),
          abs_add_le
            (jacobianMat h q 0 a * tmbSurfaceSecondForm x w (h q) 0 1 * jacobianMat h q 1 b)
            (jacobianMat h q 1 a * tmbSurfaceSecondForm x w (h q) 1 1 * jacobianMat h q 1 b)]
      dsimp [C₂]
      nlinarith
    exact ⟨hentry 0 0, hentry 0 1, hentry 1 1⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hW_ne
    exact ⟨1, zero_lt_one, fun q hq ↦ by simp [hW_ne] at hq⟩

/-- **Lemma 4.2(2) (`\label{lb}`)**: membership of the second fundamental form coefficients
`e, f, g` in the principal ideal `𝔗_Ω` is invariant under local diffeomorphisms. -/
theorem inPrincipalIdealOn_tmb_reparam_secondForm {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U Z : Set ℝ²} {h : ℝ² → ℝ²}
    (hw : IsTangentMovingBaseOn x w U) (hZ : IsOpen Z)
    (hh : ContDiffOn ℝ ∞ h Z) (hmaps : MapsTo h Z U)
    (hdet : ∀ q ∈ Z, (jacobianMat h q).det ≠ 0)
    (hid : InPrincipalIdealOn (fun r ↦ tmbSurfaceSecondForm x w r 0 0) (tmbDensity x w) U ∧
      InPrincipalIdealOn (fun r ↦ tmbSurfaceSecondForm x w r 0 1) (tmbDensity x w) U ∧
      InPrincipalIdealOn (fun r ↦ tmbSurfaceSecondForm x w r 1 1) (tmbDensity x w) U) :
    InPrincipalIdealOn (fun q ↦ tmbSurfaceSecondForm (x ∘ h) (tmbPullback w h) q 0 0)
        (tmbDensity (x ∘ h) (tmbPullback w h)) Z ∧
      InPrincipalIdealOn (fun q ↦ tmbSurfaceSecondForm (x ∘ h) (tmbPullback w h) q 0 1)
        (tmbDensity (x ∘ h) (tmbPullback w h)) Z ∧
      InPrincipalIdealOn (fun q ↦ tmbSurfaceSecondForm (x ∘ h) (tmbPullback w h) q 1 1)
        (tmbDensity (x ∘ h) (tmbPullback w h)) Z := by
  obtain ⟨⟨φe, hφe_cd, hφe_eq⟩, ⟨φf, hφf_cd, hφf_eq⟩, ⟨φg, hφg_cd, hφg_eq⟩⟩ := hid
  let s : ℝ² → ℝ := fun q ↦ if 0 < (jacobianMat h q).det then 1 else -1
  have hs_cd : ContDiffOn ℝ ∞ s Z := by
    intro q hq
    have hdet_cont : ContinuousAt (fun r ↦ (jacobianMat h r).det) q := by
      have heq : (fun r ↦ (jacobianMat h r).det) =
          fun r ↦ jacobianMat h r 0 0 * jacobianMat h r 1 1 -
            jacobianMat h r 0 1 * jacobianMat h r 1 0 := by
        funext r; simp [Matrix.det_fin_two]
      rw [heq]
      have hhi := hh.contDiffAt (hZ.mem_nhds hq)
      exact (((contDiffAt_jacobianMat_entry hhi 0 0).continuousAt.mul
        (contDiffAt_jacobianMat_entry hhi 1 1).continuousAt).sub
        ((contDiffAt_jacobianMat_entry hhi 0 1).continuousAt.mul
        (contDiffAt_jacobianMat_entry hhi 1 0).continuousAt))
    have hs_ev : s =ᶠ[𝓝 q] fun _ ↦ s q := by
      rcases lt_or_gt_of_ne (hdet q hq) with hneg | hpos
      · filter_upwards [hdet_cont.eventually (gt_mem_nhds hneg)] with r hr
        simp [s, not_lt.mpr hr.le, not_lt.mpr hneg.le]
      · filter_upwards [hdet_cont.eventually (lt_mem_nhds hpos)] with r hr
        simp [s, hr, hpos]
    exact (contDiffAt_const.congr_of_eventuallyEq hs_ev).contDiffWithinAt
  have hcomp (a b : Fin 2) :
      InPrincipalIdealOn (fun q ↦ tmbSurfaceSecondForm (x ∘ h) (tmbPullback w h) q a b)
        (tmbDensity (x ∘ h) (tmbPullback w h)) Z := by
    let ψ : ℝ² → ℝ := fun q ↦ s q *
      ((jacobianMat h q 0 a * φe (h q) + jacobianMat h q 1 a * φf (h q)) * jacobianMat h q 0 b +
       (jacobianMat h q 0 a * φf (h q) + jacobianMat h q 1 a * φg (h q)) * jacobianMat h q 1 b)
    have hψ_cd : ContDiffOn ℝ ∞ ψ Z := by
      refine hs_cd.mul ?_
      have h0a := contDiffOn_jacobianMat_entry hZ hh 0 a
      have h1a := contDiffOn_jacobianMat_entry hZ hh 1 a
      have h0b := contDiffOn_jacobianMat_entry hZ hh 0 b
      have h1b := contDiffOn_jacobianMat_entry hZ hh 1 b
      have hφeh := hφe_cd.comp hh hmaps
      have hφfh := hφf_cd.comp hh hmaps
      have hφgh := hφg_cd.comp hh hmaps
      exact (((h0a.mul hφeh).add (h1a.mul hφfh)).mul h0b).add
        (((h0a.mul hφfh).add (h1a.mul hφgh)).mul h1b)
    refine ⟨ψ, hψ_cd, fun q hq ↦ ?_⟩
    have hsym := hw.tmbSurfaceSecondForm_isSymm (hmaps hq)
    have hf10 : tmbSurfaceSecondForm x w (h q) 1 0 = tmbSurfaceSecondForm x w (h q) 0 1 :=
      (congrFun (congrFun hsym.eq 1) 0).symm
    dsimp only
    rw [tmbSurfaceSecondForm_comp_tmbPullback hw hZ hh hmaps hdet hq,
      tmbDensity_tmbPullback hw hZ hh hmaps hdet hq]
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, smul_eq_mul, hf10, hφe_eq (h q) (hmaps hq),
      hφf_eq (h q) (hmaps hq), hφg_eq (h q) (hmaps hq)]
    dsimp [ψ, s]
    ring
  exact ⟨hcomp 0 0, hcomp 0 1, hcomp 1 1⟩

private lemma isTangentMovingBaseOn_mono {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U V : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) (hV : IsOpen V) (hVU : V ⊆ U) :
    IsTangentMovingBaseOn x w V :=
  (isTangentMovingBaseOn_def x w V).mpr
    ⟨hV, hw.contDiffOn_surface.mono hVU, hw.contDiffOn_base.mono hVU,
      fun q hq ↦ ((isTangentMovingBaseOn_def x w U).mp hw).2.2.2 q (hVU hq)⟩

private lemma jacobianMat_mul_eq_one_of_leftInvOn {Z U : Set ℝ²} {h hInv : ℝ² → ℝ²}
    (hZ : IsOpen Z) (hU : IsOpen U) (hh : ContDiffOn ℝ ∞ h Z) (hhInv : ContDiffOn ℝ ∞ hInv U)
    (hmap : MapsTo h Z U) (hLeft : LeftInvOn hInv h Z) {q : ℝ²} (hq : q ∈ Z) :
    jacobianMat hInv (h q) * jacobianMat h q = 1 := by
  have hev : hInv ∘ h =ᶠ[𝓝 q] id :=
    Filter.eventually_of_mem (hZ.mem_nhds hq) fun _ hr ↦ hLeft hr
  have hhd : DifferentiableAt ℝ h q := (hh.contDiffAt (hZ.mem_nhds hq)).differentiableAt (by simp)
  have hhInvd : DifferentiableAt ℝ hInv (h q) :=
    (hhInv.contDiffAt (hU.mem_nhds (hmap hq))).differentiableAt (by simp)
  have hcomp : (fderiv ℝ hInv (h q)).comp (fderiv ℝ h q) = ContinuousLinearMap.id ℝ ℝ² := by
    rw [← fderiv_comp q hhInvd hhd, hev.fderiv_eq, fderiv_id]
  ext i j
  have hv : fderiv ℝ h q (EuclideanSpace.single j 1) =
      jacobianMat h q 0 j • EuclideanSpace.single 0 1 +
      jacobianMat h q 1 j • EuclideanSpace.single 1 1 := by
    ext k; fin_cases k <;> simp [jacobianMat_apply]
  have happ : ((fderiv ℝ hInv (h q)).comp (fderiv ℝ h q) (EuclideanSpace.single j 1)) i =
      (ContinuousLinearMap.id ℝ ℝ² (EuclideanSpace.single j 1)) i :=
    congrArg (fun f : ℝ² →L[ℝ] ℝ² ↦ f (EuclideanSpace.single j 1) i) hcomp
  rw [ContinuousLinearMap.comp_apply, hv, map_add, map_smul, map_smul] at happ
  simp only [Matrix.mul_apply, Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    ← jacobianMat_apply, ContinuousLinearMap.id_apply] at happ ⊢
  rw [mul_comm (jacobianMat h q 0 j), mul_comm (jacobianMat h q 1 j)] at happ
  fin_cases i <;> fin_cases j <;> simpa [Matrix.one_apply] using happ

private lemma det_jacobianMat_ne_zero_of_leftInvOn {Z U : Set ℝ²} {h hInv : ℝ² → ℝ²}
    (hZ : IsOpen Z) (hU : IsOpen U) (hh : ContDiffOn ℝ ∞ h Z) (hhInv : ContDiffOn ℝ ∞ hInv U)
    (hmap : MapsTo h Z U) (hLeft : LeftInvOn hInv h Z) {q : ℝ²} (hq : q ∈ Z) :
    (jacobianMat h q).det ≠ 0 := by
  have hmul := jacobianMat_mul_eq_one_of_leftInvOn hZ hU hh hhInv hmap hLeft hq
  have hdet : (jacobianMat hInv (h q)).det * (jacobianMat h q).det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  exact right_ne_zero_of_mul_eq_one hdet

private lemma tmbPullback_tmbPullback_eqOn {w : ℝ² → (Fin 2 → ℝ³)} {Z U : Set ℝ²}
    {h hInv : ℝ² → ℝ²} (hZ : IsOpen Z) (hU : IsOpen U) (hh : ContDiffOn ℝ ∞ h Z)
    (hhInv : ContDiffOn ℝ ∞ hInv U) (hmapInv : MapsTo hInv U Z) (hRight : RightInvOn hInv h U) :
    EqOn (tmbPullback (tmbPullback w h) hInv) w U := by
  intro q hq
  have hmul := jacobianMat_mul_eq_one_of_leftInvOn hU hZ hhInv hh hmapInv hRight hq
  funext k
  rw [tmbPullback_eq_sum, tmbPullback_eq_sum, tmbPullback_eq_sum, hRight hq]
  have h0k : jacobianMat h (hInv q) 0 0 * jacobianMat hInv q 0 k +
      jacobianMat h (hInv q) 0 1 * jacobianMat hInv q 1 k =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 k := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hmul 0) k
  have h1k : jacobianMat h (hInv q) 1 0 * jacobianMat hInv q 0 k +
      jacobianMat h (hInv q) 1 1 * jacobianMat hInv q 1 k =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 k := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hmul 1) k
  calc
    jacobianMat hInv q 0 k • (jacobianMat h (hInv q) 0 0 • w q 0 +
        jacobianMat h (hInv q) 1 0 • w q 1) +
      jacobianMat hInv q 1 k • (jacobianMat h (hInv q) 0 1 • w q 0 +
        jacobianMat h (hInv q) 1 1 • w q 1)
      = (jacobianMat h (hInv q) 0 0 * jacobianMat hInv q 0 k +
          jacobianMat h (hInv q) 0 1 * jacobianMat hInv q 1 k) • w q 0 +
        (jacobianMat h (hInv q) 1 0 * jacobianMat hInv q 0 k +
          jacobianMat h (hInv q) 1 1 * jacobianMat hInv q 1 k) • w q 1 := by module
    _ = (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 k • w q 0 +
        (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 k • w q 1 := by rw [h0k, h1k]
    _ = w q k := by fin_cases k <;> simp [Matrix.one_apply]

private lemma tmbDensity_and_secondForm_eq_of_eqOn {x₁ x₂ : ℝ² → ℝ³}
    {w₁ w₂ : ℝ² → (Fin 2 → ℝ³)} {U : Set ℝ²}
    (hw₁ : IsTangentMovingBaseOn x₁ w₁ U) (hw₂ : IsTangentMovingBaseOn x₂ w₂ U)
    (hx : EqOn x₁ x₂ U) (hw_eq : EqOn w₁ w₂ U) {q : ℝ²} (hq : q ∈ U) :
    tmbDensity x₁ w₁ q = tmbDensity x₂ w₂ q ∧
      tmbSurfaceSecondForm x₁ w₁ q = tmbSurfaceSecondForm x₂ w₂ q := by
  have hx_ev : x₁ =ᶠ[𝓝 q] x₂ := Filter.eventually_of_mem (hw₁.isOpen.mem_nhds hq) hx
  have htan_x (i : Fin 2) :
      ParametricSurface.paramTangent x₁ q i = ParametricSurface.paramTangent x₂ q i := by
    rw [ParametricSurface.paramTangent_def, ParametricSurface.paramTangent_def, hx_ev.fderiv_eq]
  have hI_eq : tmbFirstForm w₁ q = tmbFirstForm w₂ q := by
    ext i j; simp [tmbFirstForm_apply, hw_eq hq]
  have hL_eq : tmbLambda x₁ w₁ q = tmbLambda x₂ w₂ q := by
    rw [tmbLambda_def, tmbLambda_def, hI_eq]
    congr 1; ext i j; simp [htan_x i, hw_eq hq]
  have hn_ev : tmbNormal w₁ =ᶠ[𝓝 q] tmbNormal w₂ :=
    Filter.eventually_of_mem (hw₁.isOpen.mem_nhds hq) fun _ hr ↦ by
      simp [tmbNormal_def, tmbCross_def, hw_eq hr]
  have hII_w : tmbSecondForm w₁ q = tmbSecondForm w₂ q := by
    ext i j
    simp [tmbSecondForm_apply, hw_eq hq, ParametricSurface.paramTangent_def, hn_ev.fderiv_eq]
  refine ⟨by rw [tmbDensity_def, tmbDensity_def, hL_eq], ?_⟩
  rw [hw₁.secondFundForm_eq hq, hw₂.secondFundForm_eq hq, hL_eq, hII_w]

/-- **Lemma 4.2(1) (`\label{lb}`)**: for a smooth diffeomorphism `(h, hInv)` between open sets
`Z` and `U` and a compact subset `W ⊆ U`, boundedness of the second fundamental form coefficients
`(e, f, g)` relative to `|λ_Ω|` on `W` holds if and only if the corresponding bound holds for
`(x ∘ h, Ω^h)` on `hInv '' W`. -/
theorem tmb_reparam_secondForm_bound_iff {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U Z W : Set ℝ²} {h hInv : ℝ² → ℝ²}
    (hw : IsTangentMovingBaseOn x w U) (hZ : IsOpen Z)
    (hh : ContDiffOn ℝ ∞ h Z) (hhInv : ContDiffOn ℝ ∞ hInv U)
    (hmap : MapsTo h Z U) (hmapInv : MapsTo hInv U Z)
    (hLeft : LeftInvOn hInv h Z) (hRight : RightInvOn hInv h U)
    (hW_comp : IsCompact W) (hWU : W ⊆ U) :
    (∃ C₁ > 0, ∀ q ∈ W,
      |tmbSurfaceSecondForm x w q 0 0| ≤ C₁ * |tmbDensity x w q| ∧
      |tmbSurfaceSecondForm x w q 0 1| ≤ C₁ * |tmbDensity x w q| ∧
      |tmbSurfaceSecondForm x w q 1 1| ≤ C₁ * |tmbDensity x w q|) ↔
    (∃ C₂ > 0, ∀ q ∈ hInv '' W,
      |tmbSurfaceSecondForm (x ∘ h) (tmbPullback w h) q 0 0| ≤
        C₂ * |tmbDensity (x ∘ h) (tmbPullback w h) q| ∧
      |tmbSurfaceSecondForm (x ∘ h) (tmbPullback w h) q 0 1| ≤
        C₂ * |tmbDensity (x ∘ h) (tmbPullback w h) q| ∧
      |tmbSurfaceSecondForm (x ∘ h) (tmbPullback w h) q 1 1| ≤
        C₂ * |tmbDensity (x ∘ h) (tmbPullback w h) q|) := by
  have hdet : ∀ r ∈ Z, (jacobianMat h r).det ≠ 0 :=
    fun _ hr ↦ det_jacobianMat_ne_zero_of_leftInvOn hZ hw.isOpen hh hhInv hmap hLeft hr
  have hdetInv : ∀ r ∈ U, (jacobianMat hInv r).det ≠ 0 :=
    fun _ hr ↦ det_jacobianMat_ne_zero_of_leftInvOn hw.isOpen hZ hhInv hh hmapInv hRight hr
  constructor
  · rintro ⟨C₁, hC₁_pos, hC₁⟩
    have hW'_comp : IsCompact (hInv '' W) :=
      hW_comp.image_of_continuousOn (hhInv.continuousOn.mono hWU)
    have hW'Z : hInv '' W ⊆ Z := by
      rintro z ⟨q, hqW, rfl⟩
      exact hmapInv (hWU hqW)
    refine tmb_reparam_secondForm_bound hw hZ hh hmap hdet hW'_comp hW'Z
      ⟨C₁, hC₁_pos, fun z hz ↦ ?_⟩
    rcases hz with ⟨q, hqW, rfl⟩
    rw [hRight (hWU hqW)]
    exact hC₁ q hqW
  · rintro ⟨C₂, hC₂_pos, hC₂⟩
    have hw₂ : IsTangentMovingBaseOn (x ∘ h) (tmbPullback w h) Z :=
      tmbPullback_isTangentMovingBaseOn hw hZ hh hmap hdet
    have hw₃ : IsTangentMovingBaseOn ((x ∘ h) ∘ hInv)
        (tmbPullback (tmbPullback w h) hInv) U :=
      tmbPullback_isTangentMovingBaseOn hw₂ hw.isOpen hhInv hmapInv hdetInv
    have hx_eq : EqOn ((x ∘ h) ∘ hInv) x U := fun q hq ↦ congrArg x (hRight hq)
    have hw_eq : EqOn (tmbPullback (tmbPullback w h) hInv) w U :=
      tmbPullback_tmbPullback_eqOn hZ hw.isOpen hh hhInv hmapInv hRight
    obtain ⟨C₁, hC₁_pos, hC₁⟩ := tmb_reparam_secondForm_bound hw₂ hw.isOpen hhInv hmapInv hdetInv
      hW_comp hWU ⟨C₂, hC₂_pos, fun q hqW ↦ hC₂ (hInv q) (mem_image_of_mem hInv hqW)⟩
    refine ⟨C₁, hC₁_pos, fun q hqW ↦ ?_⟩
    obtain ⟨hlam, hII⟩ := tmbDensity_and_secondForm_eq_of_eqOn hw₃ hw hx_eq hw_eq (hWU hqW)
    simpa only [hlam, hII] using hC₁ q hqW

/-- **Lemma 4.2(2) (`\label{lb}`)**: for a smooth diffeomorphism `(h, hInv)` between open sets
`Z` and `U` and an open subset `V ⊆ U`, membership of the second fundamental form coefficients
`(e, f, g)` in `𝔗_Ω(V)` holds if and only if the corresponding coefficients for `(x ∘ h, Ω^h)`
belong to `𝔗_{Ω^h}(hInv '' V)`. -/
theorem inPrincipalIdealOn_tmb_reparam_secondForm_iff {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U Z V : Set ℝ²} {h hInv : ℝ² → ℝ²}
    (hw : IsTangentMovingBaseOn x w U) (hZ : IsOpen Z)
    (hh : ContDiffOn ℝ ∞ h Z) (hhInv : ContDiffOn ℝ ∞ hInv U)
    (hmap : MapsTo h Z U) (hmapInv : MapsTo hInv U Z)
    (hLeft : LeftInvOn hInv h Z) (hRight : RightInvOn hInv h U)
    (hV : IsOpen V) (hVU : V ⊆ U) :
    (InPrincipalIdealOn (fun q ↦ tmbSurfaceSecondForm x w q 0 0) (tmbDensity x w) V ∧
      InPrincipalIdealOn (fun q ↦ tmbSurfaceSecondForm x w q 0 1) (tmbDensity x w) V ∧
      InPrincipalIdealOn (fun q ↦ tmbSurfaceSecondForm x w q 1 1) (tmbDensity x w) V) ↔
    (InPrincipalIdealOn (fun q ↦ tmbSurfaceSecondForm (x ∘ h) (tmbPullback w h) q 0 0)
        (tmbDensity (x ∘ h) (tmbPullback w h)) (hInv '' V) ∧
      InPrincipalIdealOn (fun q ↦ tmbSurfaceSecondForm (x ∘ h) (tmbPullback w h) q 0 1)
        (tmbDensity (x ∘ h) (tmbPullback w h)) (hInv '' V) ∧
      InPrincipalIdealOn (fun q ↦ tmbSurfaceSecondForm (x ∘ h) (tmbPullback w h) q 1 1)
        (tmbDensity (x ∘ h) (tmbPullback w h)) (hInv '' V)) := by
  have hdet : ∀ r ∈ Z, (jacobianMat h r).det ≠ 0 :=
    fun _ hr ↦ det_jacobianMat_ne_zero_of_leftInvOn hZ hw.isOpen hh hhInv hmap hLeft hr
  have hdetInv : ∀ r ∈ U, (jacobianMat hInv r).det ≠ 0 :=
    fun _ hr ↦ det_jacobianMat_ne_zero_of_leftInvOn hw.isOpen hZ hhInv hh hmapInv hRight hr
  have hV'_eq : hInv '' V = Z ∩ h ⁻¹' V := by
    ext z
    constructor
    · rintro ⟨q, hqV, rfl⟩
      exact ⟨hmapInv (hVU hqV), by simpa [mem_preimage, hRight (hVU hqV)] using hqV⟩
    · rintro ⟨hzZ, hzhV⟩
      exact ⟨h z, hzhV, hLeft hzZ⟩
  have hV'_open : IsOpen (hInv '' V) := by
    rw [hV'_eq]
    exact hh.continuousOn.isOpen_inter_preimage hZ hV
  have hV'Z : hInv '' V ⊆ Z := by
    rw [hV'_eq]; exact inter_subset_left
  have hmapV : MapsTo h (hInv '' V) V := by
    rintro z ⟨q, hqV, rfl⟩
    rw [hRight (hVU hqV)]
    exact hqV
  have hmapInvV : MapsTo hInv V (hInv '' V) := fun q hqV ↦ mem_image_of_mem hInv hqV
  constructor
  · intro hid
    exact inPrincipalIdealOn_tmb_reparam_secondForm (isTangentMovingBaseOn_mono hw hV hVU)
      hV'_open (hh.mono hV'Z) hmapV (fun q hq ↦ hdet q (hV'Z hq)) hid
  · intro hid'
    have hw₂ : IsTangentMovingBaseOn (x ∘ h) (tmbPullback w h) Z :=
      tmbPullback_isTangentMovingBaseOn hw hZ hh hmap hdet
    have hw₃ : IsTangentMovingBaseOn ((x ∘ h) ∘ hInv)
        (tmbPullback (tmbPullback w h) hInv) U :=
      tmbPullback_isTangentMovingBaseOn hw₂ hw.isOpen hhInv hmapInv hdetInv
    have hx_eq : EqOn ((x ∘ h) ∘ hInv) x U := fun q hq ↦ congrArg x (hRight hq)
    have hw_eq : EqOn (tmbPullback (tmbPullback w h) hInv) w U :=
      tmbPullback_tmbPullback_eqOn hZ hw.isOpen hh hhInv hmapInv hRight
    obtain ⟨h00, h01, h11⟩ := inPrincipalIdealOn_tmb_reparam_secondForm
      (isTangentMovingBaseOn_mono hw₂ hV'_open hV'Z) hV (hhInv.mono hVU) hmapInvV
      (fun q hq ↦ hdetInv q (hVU hq)) hid'
    have htr (a b : Fin 2)
        (hab : InPrincipalIdealOn
          (fun q ↦ tmbSurfaceSecondForm ((x ∘ h) ∘ hInv)
            (tmbPullback (tmbPullback w h) hInv) q a b)
          (tmbDensity ((x ∘ h) ∘ hInv) (tmbPullback (tmbPullback w h) hInv)) V) :
        InPrincipalIdealOn (fun q ↦ tmbSurfaceSecondForm x w q a b) (tmbDensity x w) V := by
      rcases hab with ⟨φ, hφ_cd, hφ_eq⟩
      refine ⟨φ, hφ_cd, fun q hqV ↦ ?_⟩
      obtain ⟨hlam, hII⟩ := tmbDensity_and_secondForm_eq_of_eqOn hw₃ hw hx_eq hw_eq (hVU hqV)
      simpa only [hlam, hII] using hφ_eq q hqV
    exact ⟨htr 0 0 h00, htr 0 1 h01, htr 1 1 h11⟩

/-! ### 3. Non-umbilicity of the Local Parallel Surface at Rank-1 Singularities -/

/-- At a rank-1 singular point `q₀ ∈ U ∩ Σ(x)`, any regular parallel surface `y_l = x + l n'`
(`l ≠ 0`, `Λ_{D y_l} = I - l μ_{D y_l}`) is not umbilical at `q₀`. -/
theorem not_isUmbilicalAt_parallelSurface_of_rankOne {x yl : ℝ² → ℝ³} {V : Set ℝ²} {l : ℝ}
    (hl0 : l ≠ 0)
    (hwl : IsTangentMovingBaseOn x (fun q i ↦ ParametricSurface.paramTangent yl q i) V)
    (hfl : IsFrontOn x (tmbNormal (fun q i ↦ ParametricSurface.paramTangent yl q i)) V)
    (hyl_cd : ContDiffOn ℝ ∞ yl V)
    (hL_eq : ∀ q ∈ V,
      tmbLambda x (fun r i ↦ ParametricSurface.paramTangent yl r i) q =
        1 - l • tmbMu (fun r i ↦ ParametricSurface.paramTangent yl r i) q)
    {q₀ : ℝ²} (hq₀ : q₀ ∈ V) (hrk1 : IsRankOneSingularPoint x q₀) :
    ¬TauCeti.IsUmbilicalAt yl q₀ := by
  intro humb
  let wl := fun r i ↦ ParametricSurface.paramTangent yl r i
  obtain ⟨hI, _, _, _, _, hH, hlam, _, _⟩ :=
    parallelSurface_tmb_curvatures hwl hyl_cd hL_eq hq₀
  have hnc : ParametricSurface.normalCross yl q₀ ≠ 0 := by
    rw [← ParametricSurface.firstFundForm_det_pos_iff, ← hI]
    exact (hwl.tmbFirstForm_posDef hq₀).det_pos
  have hyl2 : ContDiffAt ℝ 2 yl q₀ :=
    (hyl_cd.contDiffAt (hwl.isOpen.mem_nhds hq₀)).of_le (by simp)
  have hdisc :=
    (ParametricSurface.isUmbilicalAt_iff_sq_meanCurvature_eq_gaussCurvature hyl2 hnc).mp humb
  have hlam0 : tmbDensity x wl q₀ = 0 :=
    not_ne_iff.mp ((mem_diff_singularSet_iff_tmbDensity_ne_zero hwl hq₀).not.mp
      (fun h ↦ h.2 hrk1.1))
  have hlam_sq : tmbDensity x wl q₀ = (1 + l * ParametricSurface.meanCurvature yl q₀) ^ 2 := by
    rw [hlam, ← hdisc]; ring
  have h1 : 1 + l * ParametricSurface.meanCurvature yl q₀ = 0 :=
    sq_eq_zero_iff.mp (hlam_sq.symm.trans hlam0)
  have hH_eq : ParametricSurface.meanCurvature yl q₀ = -1 / l := by
    field_simp [hl0]; linarith
  have hK_eq : ParametricSurface.gaussCurvature yl q₀ = 1 / l ^ 2 := by
    rw [← hdisc, hH_eq]; field_simp [hl0]
  have hHrel0 : tmbRelMeanCurv x wl q₀ = 0 := by
    rw [hH, hH_eq, hK_eq]; field_simp [hl0]; ring
  have hHrel_ne : tmbRelMeanCurv x wl q₀ ≠ 0 :=
    (isRankOneSingularPoint_iff_tmbRelMeanCurv_ne_zero hwl hfl hq₀ hrk1.1).mp hrk1
  exact hHrel_ne hHrel0

end Papers.arxiv_2011_09511
