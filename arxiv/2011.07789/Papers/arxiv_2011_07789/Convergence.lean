module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun-hua Weng, Tao Chen, Nan-jing Huang,
   Donal O'Regan, "A new class of fractional impulsive differential hemivariational inequalities
   with an application", arXiv:2011.07789v1, https://arxiv.org/abs/2011.07789. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_07789.ImpulsiveLoad

/-!
# Perturbation Stability and Convergence for Fractional Impulsive Differential HVIs

This module formalizes Section 4 (`\label{sec.4}`, lines 525–650 of `main.tex`) of
Weng–Chen–Huang–O'Regan (`arXiv:2011.07789v1`), establishing unique solvability of the perturbed
FIDHVIs (Theorem 4.1(i), `\label{hvpre5dl}`), the pointwise perturbed inclusion error estimate
(`\label{e4.017}`), the impulsive fractional Gronwall state stability bound (`\label{la2.77aa}`),
uniform a priori trajectory bounds, and convergence `(z_δ(t), y_δ(t)) → (z(t), y(t))` as `δ → 0⁺`
(Theorem 4.1(ii), `\label{hvpre5dl,e4900}`).

## Main declarations

* `Papers.«arxiv-2011.07789».existsUnique_perturbed_fidhvi`,
  `Papers.«arxiv-2011.07789».existsUnique_perturbed_fidhvi_diff`: Theorem 4.1(i)
  (`\label{hvpre5dl}`, line 560 of `main.tex`), unique mild and regularized Caputo differential
  solvability of the perturbed FIDHVI for every `δ > 0`.
* `Papers.«arxiv-2011.07789».perturbed_inclusion_error_pointwise`: pointwise algebraic stability
  estimate (`\label{e4.017}`) bounding `‖y - y_δ‖` in terms of `‖z - z_δ‖` and the Clarke
  subdifferential perturbation bound `E_δ` at `(t, y_δ)`.
* `Papers.«arxiv-2011.07789».perturbationGronwallConst`,
  `Papers.«arxiv-2011.07789».perturbationGronwallConst_nonneg`,
  `Papers.«arxiv-2011.07789».perturbed_state_gronwall_bound`: impulsive fractional Gronwall bound
  `‖z_δ(t) - z(t)‖ ≤ H^* E_δ` on `[0, T]`.
* `Papers.«arxiv-2011.07789».hypOStar_to_hypO`: specialization of `(HO^*)` to `(HO)` at each
  perturbation level `δ > 0`.
* `Papers.«arxiv-2011.07789».uniform_bound_perturbed_fidhvi`: uniform a priori trajectory bound
  on `[0, T]` for perturbed solutions.
* `Papers.«arxiv-2011.07789».converges_perturbed_fidhvi_of_trajectory_bound`,
  `Papers.«arxiv-2011.07789».converges_perturbed_fidhvi_of_linear_trajectory_bound`,
  `Papers.«arxiv-2011.07789».converges_perturbed_fidhvi_of_linear_trajectory_bound_impulsive`:
  convergence under trajectory-localized and linear-in-state perturbation bounds.
* `Papers.«arxiv-2011.07789».converges_perturbed_fidhvi`: Theorem 4.1(ii)
  (`\label{hvpre5dl,e4900}`), uniform convergence in `ImpulsiveCont` norm and pointwise
  convergence on `[0, T]` as `δ → 0⁺`.

## Source correspondence

* `main.tex` (`arXiv:2011.07789v1`, Section 4 `\label{sec.4}`):
  - Theorem 4.1(i) (`\label{hvpre5dl}`, line 560): `existsUnique_perturbed_fidhvi`,
    `existsUnique_perturbed_fidhvi_diff`.
  - Pointwise inclusion error (`\label{e4.017}`): `perturbed_inclusion_error_pointwise`.
  - State Gronwall bound (lines 622–639): `perturbationGronwallConst`,
    `perturbationGronwallConst_nonneg`, `perturbed_state_gronwall_bound`.
  - Parameter specialization (`(HO^*)` to `(HO)`, lines 548–552): `hypOStar_to_hypO`.
  - Theorem 4.1(ii) (`\label{hvpre5dl,e4900}`, lines 561–564): `converges_perturbed_fidhvi`,
    `converges_perturbed_fidhvi_of_trajectory_bound`,
    `converges_perturbed_fidhvi_of_linear_trajectory_bound`,
    `converges_perturbed_fidhvi_of_linear_trajectory_bound_impulsive`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti Topology VariationalAnalysis
open scoped ENNReal NNReal

namespace Papers.arxiv_2011_07789

/-! ### 1. Auxiliary Norm and Integrability Helpers -/

section Helpers

private lemma norm_impulsiveCont_le_of_forall_Icc {m : ℕ} {g : ImpulseGrid m} {E : Type*}
    [NormedAddCommGroup E] {w : ImpulsiveCont g E} {C : ℝ}
    (hw : ∀ t ∈ Icc 0 g.T, ‖w t‖ ≤ C) : ‖w‖ ≤ C := by
  rw [w.norm_eq_iSup_Icc]
  let _ : Nonempty (Icc (0 : ℝ) g.T) := ⟨⟨0, le_rfl, g.pos_T.le⟩⟩
  exact ciSup_le fun t ↦ hw t.1 t.2

private lemma aestronglyMeasurable_comp_impulsive {m : ℕ} {g : ImpulseGrid m}
    {Z₁ Z₂ : Type*} [NormedAddCommGroup Z₁] [NormedAddCommGroup Z₂]
    {κ p M₁ : ℝ} {φ : ℝ → ℝ} {f : ℝ → Z₁ → Z₂ → Z₁}
    (hf : Hypf g κ p M₁ φ f) (z : ImpulsiveCont g Z₁) (y : ImpulsiveCont g Z₂) :
    AEStronglyMeasurable (fun s ↦ f s (z s) (y s)) (volume.restrict (Icc 0 g.T)) := by
  rw [hypf_iff] at hf
  obtain ⟨_, _, _, hm1, hf_t, hf_lip, _, _, _⟩ := hf
  let fzy : ImpulsiveCont g Z₁ := ImpulsiveCont.compOfLipschitz₂ f hm1.le hm1.le hf_t
    (fun t ht x₁ x₂ y₁ y₂ ↦ by linarith [hf_lip t ht x₁ x₂ y₁ y₂]) z y
  refine fzy.aestronglyMeasurable_Icc.congr ?_
  refine ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ ?_
  exact ImpulsiveCont.compOfLipschitz₂_apply f hm1.le hm1.le hf_t _ z y ht

private lemma riemannLiouvilleIntegrable_comp_impulsive {m : ℕ} {g : ImpulseGrid m}
    {Z₁ Z₂ : Type*} [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁] [NormedAddCommGroup Z₂]
    {κ p M₁ : ℝ} {φ : ℝ → ℝ} {f : ℝ → Z₁ → Z₂ → Z₁}
    (hf : Hypf g κ p M₁ φ f) (z : ImpulsiveCont g Z₁) (y : ImpulsiveCont g Z₂)
    {t : ℝ} (ht : t ∈ Icc 0 g.T) :
    RiemannLiouvilleIntegrable κ 0 (fun s ↦ f s (z s) (y s)) t := by
  have hmeas := aestronglyMeasurable_comp_impulsive hf z y
  rw [hypf_iff] at hf
  obtain ⟨hp, hpκ, hκ1, _, _, _, hφ_lp, hφ_nn, hf_dom⟩ := hf
  exact riemannLiouvilleIntegrable_of_memLp hp hpκ hκ1 hφ_lp hφ_nn hmeas
    (fun s hs ↦ hf_dom s hs (z s) (y s)) ht

private lemma isImpulsiveCont_of_continuousOn_Icc {m : ℕ} {g : ImpulseGrid m}
    {E : Type*} [NormedAddCommGroup E] {h : ℝ → E} (hh : ContinuousOn h (Icc 0 g.T)) :
    IsImpulsiveCont g h := by
  let hic := ImpulsiveCont.ofContinuousOn hh
  rw [isImpulsiveCont_iff]
  refine ⟨fun j ↦ (hic.continuousOn_subinterval j).congr
      (fun t ht ↦ (ImpulsiveCont.ofContinuousOn_apply hh (g.subinterval_subset_Icc j ht)).symm),
    fun j ↦ ⟨hic.rightLim j, (hic.tendsto_rightLim j).congr' ?_⟩⟩
  filter_upwards [Ioo_mem_nhdsGT (g.node_mem_Ioo j).2] with t ht
  exact ImpulsiveCont.ofContinuousOn_apply hh ⟨(g.node_mem_Ioo j).1.le.trans ht.1.le, ht.2.le⟩

end Helpers

/-! ### 2. Pointwise Inclusion Error and Impulsive Gronwall Stability Estimates -/

section PerturbationBounds

variable {m : ℕ} {g : ImpulseGrid m}
variable {Z₁ Z₂ Y : Type*}
variable [NormedAddCommGroup Z₁]
variable [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma perturbed_inclusion_error_pointwise_of_lip
    {m_A m_J c_J m_g E_δ : ℝ}
    {A : ℝ → Z₂ → StrongDual ℝ Z₂} {N : Z₂ →L[ℝ] Y}
    {J J_tδ : ℝ → Y → ℝ} {gOp : ℝ → Z₁ → StrongDual ℝ Z₂}
    (hA : HypA g m_A A) (hJ : HypJ g m_J c_J J)
    (hm_g : 0 < m_g)
    (hg_lip : ∀ t ∈ Icc 0 g.T, ∀ z₁ z₂ : Z₁, ‖gOp t z₁ - gOp t z₂‖ ≤ m_g * ‖z₁ - z₂‖)
    (hsmall : c_J * ‖N‖ ^ 2 < m_A) (hE : 0 ≤ E_δ)
    {t : ℝ} (ht : t ∈ Icc 0 g.T) {z z_δ : Z₁} {y y_δ : Z₂}
    (hy : ∃ η ∈ (ContinuousLinearMap.precomp ℝ N) '' clarkeSubdiff (J t) (N y),
      A t y + η = gOp t z)
    (hy_δ : ∃ η_δ ∈ (ContinuousLinearMap.precomp ℝ N) '' clarkeSubdiff (J_tδ t) (N y_δ),
      A t y_δ + η_δ = gOp t z_δ)
    (hpert : ∀ θ ∈ clarkeSubdiff (J t) (N y_δ), ∀ θ_δ ∈ clarkeSubdiff (J_tδ t) (N y_δ),
      ‖ContinuousLinearMap.precomp ℝ N θ - ContinuousLinearMap.precomp ℝ N θ_δ‖ ≤ E_δ) :
    ‖y - y_δ‖ ≤ E_δ / (m_A - c_J * ‖N‖ ^ 2) + (m_g / (m_A - c_J * ‖N‖ ^ 2)) * ‖z - z_δ‖ := by
  obtain ⟨_, _, hA_all⟩ := (hypA_iff g).mp hA
  obtain ⟨_, hcJ, _, hJ_lip, _, hJ_relax⟩ := (hypJ_iff g).mp hJ
  rcases hy with ⟨_, ⟨θ, hθ, rfl⟩, heq⟩
  rcases hy_δ with ⟨_, ⟨θ_δ, hθ_δ, rfl⟩, heq_δ⟩
  obtain ⟨ξ_δ, hξ_δ⟩ := nonempty_clarkeSubdiff isOpen_univ (hJ_lip t ht) (mem_univ (N y_δ))
  have hAt_strong := (hA_all t ht).2.2
  have hrelax := hJ_relax t ht (N y) (N y_δ) θ hθ ξ_δ hξ_δ
  have hglip := hg_lip t ht z z_δ
  have hgap : 0 < m_A - c_J * ‖N‖ ^ 2 := sub_pos.mpr hsmall
  have hpair_eq :
      (A t y - A t y_δ) (y - y_δ) + (θ - ξ_δ) (N y - N y_δ) =
        (ContinuousLinearMap.precomp ℝ N (θ_δ - ξ_δ)) (y - y_δ) +
          (gOp t z - gOp t z_δ) (y - y_δ) := by
    have hdiff :
        (A t y - A t y_δ) + ContinuousLinearMap.precomp ℝ N (θ - ξ_δ) =
          ContinuousLinearMap.precomp ℝ N (θ_δ - ξ_δ) + (gOp t z - gOp t z_δ) := by
      ext v
      have h1 := DFunLike.congr_fun heq v
      have h2 := DFunLike.congr_fun heq_δ v
      simp only [add_apply, sub_apply, ContinuousLinearMap.precomp_apply,
        ContinuousLinearMap.comp_apply, map_sub] at h1 h2 ⊢
      linarith
    have hdiff' := DFunLike.congr_fun hdiff (y - y_δ)
    simp only [add_apply, sub_apply, ContinuousLinearMap.precomp_apply,
      ContinuousLinearMap.comp_apply, map_sub] at hdiff' ⊢
    linarith
  have hN_sq : ‖N y - N y_δ‖ ^ 2 ≤ ‖N‖ ^ 2 * ‖y - y_δ‖ ^ 2 := by
    calc ‖N y - N y_δ‖ ^ 2 = ‖N (y - y_δ)‖ ^ 2 := by rw [map_sub]
      _ ≤ (‖N‖ * ‖y - y_δ‖) ^ 2 := by gcongr; exact N.le_opNorm (y - y_δ)
      _ = ‖N‖ ^ 2 * ‖y - y_δ‖ ^ 2 := by ring
  have hlow_J : -c_J * ‖N‖ ^ 2 * ‖y - y_δ‖ ^ 2 ≤ (θ - ξ_δ) (N y - N y_δ) := by nlinarith
  have hlow_A : m_A * ‖y - y_δ‖ ^ 2 ≤ (A t y - A t y_δ) (y - y_δ) := hAt_strong.2 y y_δ
  have hsub_norm : ‖ContinuousLinearMap.precomp ℝ N (θ_δ - ξ_δ)‖ ≤ E_δ := by
    have heq_sub : ContinuousLinearMap.precomp ℝ N (θ_δ - ξ_δ) =
        -(ContinuousLinearMap.precomp ℝ N ξ_δ - ContinuousLinearMap.precomp ℝ N θ_δ) := by
      ext v; simp [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply]
    rw [heq_sub, norm_neg]
    exact hpert ξ_δ hξ_δ θ_δ hθ_δ
  have hrhs_J :
      (ContinuousLinearMap.precomp ℝ N (θ_δ - ξ_δ)) (y - y_δ) ≤ E_δ * ‖y - y_δ‖ :=
    (Real.le_norm_self _).trans <|
      ((ContinuousLinearMap.precomp ℝ N (θ_δ - ξ_δ)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hsub_norm (norm_nonneg _))
  have hrhs_g : (gOp t z - gOp t z_δ) (y - y_δ) ≤ m_g * ‖z - z_δ‖ * ‖y - y_δ‖ :=
    (Real.le_norm_self _).trans <|
      ((gOp t z - gOp t z_δ).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hglip (norm_nonneg _))
  have hquad :
      (m_A - c_J * ‖N‖ ^ 2) * ‖y - y_δ‖ ^ 2 ≤ (E_δ + m_g * ‖z - z_δ‖) * ‖y - y_δ‖ := by
    nlinarith
  rcases (norm_nonneg (y - y_δ)).eq_or_lt with hy_zero | hy_pos
  · rw [← hy_zero]
    exact add_nonneg (div_nonneg hE hgap.le)
      (mul_nonneg (div_nonneg hm_g.le hgap.le) (norm_nonneg _))
  · have hlin : (m_A - c_J * ‖N‖ ^ 2) * ‖y - y_δ‖ ≤ E_δ + m_g * ‖z - z_δ‖ := by nlinarith
    rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀' hgap]
    exact hlin

/-- **Pointwise perturbed hemivariational inclusion error estimate (`\label{e4.017}`)**:
if `y` solves `A(t, y) + N^* ∂_C J(t, N y) ∋ g(t, z)` and `y_δ` solves
`A(t, y_δ) + N^* ∂_C J_δ(t, N y_δ) ∋ g(t, z_δ)` at `t ∈ [0, T]`, and
`‖N^* θ - N^* θ_δ‖ ≤ E_δ` for all `θ ∈ ∂_C J(t, N y_δ)` and `θ_δ ∈ ∂_C J_δ(t, N y_δ)`, then
`‖y - y_δ‖ ≤ E_δ / (m_A - c_J ‖N‖²) + (m_g / (m_A - c_J ‖N‖²)) ‖z - z_δ‖`. -/
theorem perturbed_inclusion_error_pointwise
    {m_A m_J c_J m_g E_δ : ℝ}
    {A : ℝ → Z₂ → StrongDual ℝ Z₂} {N : Z₂ →L[ℝ] Y}
    {J J_tδ : ℝ → Y → ℝ} {gOp : ℝ → Z₁ → StrongDual ℝ Z₂}
    (hA : HypA g m_A A) (hJ : HypJ g m_J c_J J) (hg : Hypg g m_g gOp)
    (hsmall : c_J * ‖N‖ ^ 2 < m_A) (hE : 0 ≤ E_δ)
    {t : ℝ} (ht : t ∈ Icc 0 g.T) {z z_δ : Z₁} {y y_δ : Z₂}
    (hy : ∃ η ∈ (ContinuousLinearMap.precomp ℝ N) '' clarkeSubdiff (J t) (N y),
      A t y + η = gOp t z)
    (hy_δ : ∃ η_δ ∈ (ContinuousLinearMap.precomp ℝ N) '' clarkeSubdiff (J_tδ t) (N y_δ),
      A t y_δ + η_δ = gOp t z_δ)
    (hpert : ∀ θ ∈ clarkeSubdiff (J t) (N y_δ), ∀ θ_δ ∈ clarkeSubdiff (J_tδ t) (N y_δ),
      ‖ContinuousLinearMap.precomp ℝ N θ - ContinuousLinearMap.precomp ℝ N θ_δ‖ ≤ E_δ) :
    ‖y - y_δ‖ ≤ E_δ / (m_A - c_J * ‖N‖ ^ 2) + (m_g / (m_A - c_J * ‖N‖ ^ 2)) * ‖z - z_δ‖ :=
  perturbed_inclusion_error_pointwise_of_lip hA hJ ((hypg_iff g).mp hg).1 ((hypg_iff g).mp hg).2.2
    hsmall hE ht hy hy_δ hpert

variable [NormedSpace ℝ Z₁]

/-- Explicit impulsive fractional Gronwall constant `H^*` (Section 4, line 635) governing the
state perturbation estimate `‖z_δ(t) - z(t)‖ ≤ H^* E_δ` on `[0, T]`. -/
def perturbationGronwallConst (g : ImpulseGrid m)
    (κ M₁ m_A c_J m_g : ℝ) (d : Fin m → ℝ) (N : Z₂ →L[ℝ] Y) : ℝ :=
  let gap := m_A - c_J * ‖N‖ ^ 2
  let C₁ := g.T ^ κ * M₁ / (κ * Real.Gamma κ * gap)
  let k₂ := (M₁ / Real.Gamma κ) * (m_g / gap + 1)
  let Dstar := ∑ j : Fin m, d j
  let mlT := Real.mittagLefflerOne κ (k₂ * Real.Gamma κ * g.T ^ κ)
  C₁ * (1 + Dstar * mlT) ^ m * mlT

/-- Nonnegativity of `perturbationGronwallConst` under the standing parameter bounds. -/
theorem perturbationGronwallConst_nonneg (g : ImpulseGrid m)
    {κ M₁ m_A c_J m_g : ℝ} {d : Fin m → ℝ} {N : Z₂ →L[ℝ] Y}
    (hκ : 0 < κ) (hM₁ : 0 ≤ M₁) (hmg : 0 ≤ m_g)
    (hsmall : c_J * ‖N‖ ^ 2 < m_A) (hd : ∀ j : Fin m, 0 ≤ d j) :
    0 ≤ perturbationGronwallConst g κ M₁ m_A c_J m_g d N := by
  dsimp only [perturbationGronwallConst]
  have hgap : 0 < m_A - c_J * ‖N‖ ^ 2 := sub_pos.mpr hsmall
  have hG : 0 < Real.Gamma κ := Real.Gamma_pos_of_pos hκ
  have hT_nn : 0 ≤ g.T := g.pos_T.le
  have hDstar : 0 ≤ ∑ j : Fin m, d j := Finset.sum_nonneg fun j _ ↦ hd j
  have hk₂ : 0 ≤ (M₁ / Real.Gamma κ) * (m_g / (m_A - c_J * ‖N‖ ^ 2) + 1) := by positivity
  have hmlT : 0 ≤ Real.mittagLefflerOne κ
      (((M₁ / Real.Gamma κ) * (m_g / (m_A - c_J * ‖N‖ ^ 2) + 1)) * Real.Gamma κ * g.T ^ κ) :=
    (Real.mittagLefflerOne_pos hκ (by positivity)).le
  positivity

private lemma perturbed_state_gronwall_bound_of_lip
    {κ p M₁ m_A m_J c_J m_g E_δ : ℝ} {φ : ℝ → ℝ} {d : Fin m → ℝ}
    {Θ : Fin m → Z₁ → Z₁} {z₀ : Z₁}
    {f : ℝ → Z₁ → Z₂ → Z₁} {A : ℝ → Z₂ → StrongDual ℝ Z₂}
    {N : Z₂ →L[ℝ] Y} {J J_tδ : ℝ → Y → ℝ} {gOp : ℝ → Z₁ → StrongDual ℝ Z₂}
    {z z_δ : ImpulsiveCont g Z₁} {y y_δ : ImpulsiveCont g Z₂}
    (hA : HypA g m_A A) (hf : Hypf g κ p M₁ φ f) (hI : HypI d Θ)
    (hJ : HypJ g m_J c_J J)
    (hm_g : 0 < m_g)
    (hg_lip : ∀ t ∈ Icc 0 g.T, ∀ z₁ z₂ : Z₁, ‖gOp t z₁ - gOp t z₂‖ ≤ m_g * ‖z₁ - z₂‖)
    (hsmall : c_J * ‖N‖ ^ 2 < m_A) (hE : 0 ≤ E_δ)
    (hsol : IsFIDHVIMildSolution κ z₀ Θ f A N J gOp z y)
    (hsol_δ : IsFIDHVIMildSolution κ z₀ Θ f A N J_tδ gOp z_δ y_δ)
    (hpert : ∀ t ∈ Icc 0 g.T,
      ∀ θ ∈ clarkeSubdiff (J t) (N (y_δ t)), ∀ θ_δ ∈ clarkeSubdiff (J_tδ t) (N (y_δ t)),
        ‖ContinuousLinearMap.precomp ℝ N θ - ContinuousLinearMap.precomp ℝ N θ_δ‖ ≤ E_δ) :
    ∀ t ∈ Icc 0 g.T,
      ‖z_δ t - z t‖ ≤ perturbationGronwallConst g κ M₁ m_A c_J m_g d N * E_δ := by
  obtain ⟨hp, hpκ, _, hm1, _, hf_lip, _, _, _⟩ := (hypf_iff g).mp hf
  rw [hypI_iff] at hI
  rw [isFIDHVIMildSolution_iff] at hsol hsol_δ
  obtain ⟨hsol_int, hsol_incl⟩ := hsol
  obtain ⟨hsol_δ_int, hsol_δ_incl⟩ := hsol_δ
  have hκ : 0 < κ := hp.trans hpκ
  have hgap : 0 < m_A - c_J * ‖N‖ ^ 2 := sub_pos.mpr hsmall
  have hG : 0 < Real.Gamma κ := Real.Gamma_pos_of_pos hκ
  have hT_nn : 0 ≤ g.T := g.pos_T.le
  let C₁ : ℝ := g.T ^ κ * M₁ / (κ * Real.Gamma κ * (m_A - c_J * ‖N‖ ^ 2))
  have hC₁_nn : 0 ≤ C₁ := by positivity
  let k₁ : ℝ := C₁ * E_δ
  have hk₁ : 0 ≤ k₁ := mul_nonneg hC₁_nn hE
  let k₂ : ℝ := (M₁ / Real.Gamma κ) * (m_g / (m_A - c_J * ‖N‖ ^ 2) + 1)
  have hk₂ : 0 ≤ k₂ := by positivity
  let Dstar : ℝ := ∑ j : Fin m, d j
  have hDstar : 0 ≤ Dstar := Finset.sum_nonneg fun j _ ↦ (hI j).1.le
  let mlT : ℝ := Real.mittagLefflerOne κ (k₂ * Real.Gamma κ * g.T ^ κ)
  let w : ImpulsiveCont g Z₁ := z_δ - z
  have hstep : ∀ t ∈ Icc 0 g.T,
      ‖w t‖ ≤ k₁ + k₂ * (∫ s in (0 : ℝ)..t, (t - s) ^ (κ - 1) * ‖w s‖) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < t), d i * ‖w (g.node i)‖ := by
    intro t ht
    have hint_δ := riemannLiouvilleIntegrable_comp_impulsive hf z_δ y_δ ht
    have hint_0 := riemannLiouvilleIntegrable_comp_impulsive hf z y ht
    have hdiff_t :
        w t = (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < t),
            (Θ i (z_δ (g.node i)) - Θ i (z (g.node i)))) +
          riemannLiouvilleIntegral κ 0 (fun s ↦ f s (z_δ s) (y_δ s) - f s (z s) (y s)) t := by
      have hsub_rl := riemannLiouvilleIntegral_sub hint_δ hint_0
      change riemannLiouvilleIntegral κ 0 (fun s ↦ f s (z_δ s) (y_δ s) - f s (z s) (y s)) t =
        riemannLiouvilleIntegral κ 0 (fun s ↦ f s (z_δ s) (y_δ s)) t -
          riemannLiouvilleIntegral κ 0 (fun s ↦ f s (z s) (y s)) t at hsub_rl
      rw [ImpulsiveCont.sub_apply, hsol_δ_int t ht, hsol_int t ht, hsub_rl, Finset.sum_sub_distrib]
      abel
    have himp_le :
        ‖∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < t),
            (Θ i (z_δ (g.node i)) - Θ i (z (g.node i)))‖ ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < t), d i * ‖w (g.node i)‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [ImpulsiveCont.sub_apply]
      exact (hI i).2.2 (z_δ (g.node i)) (z (g.node i))
    have hpow_int : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (κ - 1)) volume 0 t := by
      have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (κ - 1)) volume 0 t :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      simpa [sub_self] using (h0.comp_sub_left t).symm
    have hpow_oo : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (κ - 1)) (Ioo 0 t) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mp hpow_int
    let B : ℝ := (M₁ / (m_A - c_J * ‖N‖ ^ 2)) * E_δ
    have hB_nn : 0 ≤ B := by positivity
    have hvar_dom :
        IntegrableOn (fun s : ℝ ↦ k₂ * ((t - s) ^ (κ - 1) * ‖w s‖)) (Ioo 0 t) volume := by
      have hw_meas : AEStronglyMeasurable (fun s ↦ ‖w s‖) (volume.restrict (Ioo 0 t)) :=
        (w.aestronglyMeasurable (μ := volume.restrict (Ioo 0 t))).norm
      have hker_meas : Measurable (fun s : ℝ ↦ (t - s) ^ (κ - 1)) :=
        ((measurable_const (a := t)).sub measurable_id).pow_const (κ - 1)
      refine ((hpow_oo.const_mul ‖w‖).const_mul k₂).mono'
        ((hker_meas.aestronglyMeasurable.mul hw_meas).const_mul k₂) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hts : 0 < t - s := sub_pos.mpr hs.2
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hk₂
        (mul_nonneg (Real.rpow_pos_of_pos hts _).le (norm_nonneg _)))]
      calc k₂ * ((t - s) ^ (κ - 1) * ‖w s‖)
          ≤ k₂ * ((t - s) ^ (κ - 1) * ‖w‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (w.norm_eval_le s) (Real.rpow_pos_of_pos hts _).le) hk₂
        _ = k₂ * (‖w‖ * (t - s) ^ (κ - 1)) := by ring
    have hdom_rhs :
        IntegrableOn
          (fun s : ℝ ↦ (B / Real.Gamma κ) * (t - s) ^ (κ - 1) +
            k₂ * ((t - s) ^ (κ - 1) * ‖w s‖)) (Ioo 0 t) volume :=
      (hpow_oo.const_mul _).add hvar_dom
    have hrl_le :
        ‖riemannLiouvilleIntegral κ 0 (fun s ↦ f s (z_δ s) (y_δ s) - f s (z s) (y s)) t‖ ≤
          k₁ + k₂ * (∫ s in (0 : ℝ)..t, (t - s) ^ (κ - 1) * ‖w s‖) := by
      have hint_split :
          (∫ s in Ioo 0 t, ((B / Real.Gamma κ) * (t - s) ^ (κ - 1) +
            k₂ * ((t - s) ^ (κ - 1) * ‖w s‖))) =
          (∫ s in Ioo 0 t, (B / Real.Gamma κ) * (t - s) ^ (κ - 1)) +
            ∫ s in Ioo 0 t, k₂ * ((t - s) ^ (κ - 1) * ‖w s‖) :=
        integral_add (hpow_oo.const_mul _) hvar_dom
      have hconst_int :
          (∫ s in Ioo 0 t, (B / Real.Gamma κ) * (t - s) ^ (κ - 1)) ≤ k₁ := by
        have hrl_c :
            (∫ s in Ioo 0 t, (B / Real.Gamma κ) * (t - s) ^ (κ - 1)) =
              riemannLiouvilleIntegral κ 0 (fun _ : ℝ ↦ B) t := by
          rw [riemannLiouvilleIntegral_def]
          refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
          rw [smul_eq_mul]; ring
        rw [hrl_c]
        have hbd := norm_riemannLiouvilleIntegral_le_of_bound hκ ht.1
          (h := fun _ : ℝ ↦ B) (M := B) (fun _ _ ↦ by rw [Real.norm_of_nonneg hB_nn])
        rw [Real.norm_of_nonneg (riemannLiouvilleIntegral_nonneg hκ fun _ _ ↦ hB_nn)] at hbd
        calc riemannLiouvilleIntegral κ 0 (fun _ : ℝ ↦ B) t
            ≤ (t ^ κ / (κ * Real.Gamma κ)) * B := hbd
          _ ≤ (g.T ^ κ / (κ * Real.Gamma κ)) * B := by
              gcongr
              · exact ht.1
              · exact ht.2
          _ = k₁ := by
              dsimp only [k₁, C₁, B]
              field_simp [hκ.ne', hG.ne', hgap.ne']
      have hvar_int :
          (∫ s in Ioo 0 t, k₂ * ((t - s) ^ (κ - 1) * ‖w s‖)) =
            k₂ * (∫ s in (0 : ℝ)..t, (t - s) ^ (κ - 1) * ‖w s‖) := by
        rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo,
          integral_const_mul]
      calc ‖riemannLiouvilleIntegral κ 0 (fun s ↦ f s (z_δ s) (y_δ s) - f s (z s) (y s)) t‖
          ≤ ∫ s in Ioo 0 t, ((B / Real.Gamma κ) * (t - s) ^ (κ - 1) +
              k₂ * ((t - s) ^ (κ - 1) * ‖w s‖)) := by
            rw [riemannLiouvilleIntegral_def]
            refine norm_integral_le_of_norm_le hdom_rhs ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
            have hts : 0 < t - s := sub_pos.mpr hs.2
            have hs_Icc : s ∈ Icc 0 g.T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
            rw [norm_smul, Real.norm_eq_abs, abs_div,
              abs_of_pos (Real.rpow_pos_of_pos hts _), abs_of_pos hG]
            have hy_err := perturbed_inclusion_error_pointwise_of_lip hA hJ hm_g hg_lip hsmall hE
              hs_Icc (hsol_incl s hs_Icc) (hsol_δ_incl s hs_Icc) (hpert s hs_Icc)
            have hy_rev : ‖y_δ s - y s‖ ≤
                E_δ / (m_A - c_J * ‖N‖ ^ 2) + (m_g / (m_A - c_J * ‖N‖ ^ 2)) * ‖w s‖ := by
              simpa [w, norm_sub_rev] using hy_err
            have hflip : ‖f s (z_δ s) (y_δ s) - f s (z s) (y s)‖ ≤
                M₁ * (‖w s‖ + ‖y_δ s - y s‖) := by
              simpa [w] using hf_lip s hs_Icc (z_δ s) (z s) (y_δ s) (y s)
            have hf_comb : ‖f s (z_δ s) (y_δ s) - f s (z s) (y s)‖ ≤
                B + M₁ * (m_g / (m_A - c_J * ‖N‖ ^ 2) + 1) * ‖w s‖ := by
              have hmul := mul_le_mul_of_nonneg_left (add_le_add_left hy_rev ‖w s‖) hm1.le
              have heq_alg : M₁ * (‖w s‖ + (E_δ / (m_A - c_J * ‖N‖ ^ 2) +
                  (m_g / (m_A - c_J * ‖N‖ ^ 2)) * ‖w s‖)) =
                  B + M₁ * (m_g / (m_A - c_J * ‖N‖ ^ 2) + 1) * ‖w s‖ := by
                dsimp only [B]; ring
              linarith
            have hker_nn : 0 ≤ (t - s) ^ (κ - 1) / Real.Gamma κ :=
              div_nonneg (Real.rpow_nonneg hts.le _) hG.le
            calc (t - s) ^ (κ - 1) / Real.Gamma κ * ‖f s (z_δ s) (y_δ s) - f s (z s) (y s)‖
                ≤ (t - s) ^ (κ - 1) / Real.Gamma κ *
                    (B + M₁ * (m_g / (m_A - c_J * ‖N‖ ^ 2) + 1) * ‖w s‖) :=
                  mul_le_mul_of_nonneg_left hf_comb hker_nn
              _ = (B / Real.Gamma κ) * (t - s) ^ (κ - 1) +
                    k₂ * ((t - s) ^ (κ - 1) * ‖w s‖) := by
                  dsimp only [k₂]; ring
        _ = (∫ s in Ioo 0 t, (B / Real.Gamma κ) * (t - s) ^ (κ - 1)) +
              ∫ s in Ioo 0 t, k₂ * ((t - s) ^ (κ - 1) * ‖w s‖) := hint_split
        _ ≤ k₁ + k₂ * (∫ s in (0 : ℝ)..t, (t - s) ^ (κ - 1) * ‖w s‖) := by
            linarith [hconst_int, hvar_int]
    rw [hdiff_t]
    have htri := norm_add_le
      (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < t),
        (Θ i (z_δ (g.node i)) - Θ i (z (g.node i))))
      (riemannLiouvilleIntegral κ 0 (fun s ↦ f s (z_δ s) (y_δ s) - f s (z s) (y s)) t)
    linarith
  have hgron := impulsive_fractional_gronwall_uniform (z := w) hκ hk₁ hk₂
    (fun j ↦ (hI j).1.le) hDstar
    (fun j ↦ Finset.single_le_sum (fun i _ ↦ (hI i).1.le) (Finset.mem_univ j))
    hstep
  intro t ht
  have hwt := hgron t ht
  have hfac : k₁ * (1 + Dstar * mlT) ^ m * mlT =
      perturbationGronwallConst g κ M₁ m_A c_J m_g d N * E_δ := by
    dsimp only [perturbationGronwallConst, k₁, C₁, k₂, Dstar, mlT]; ring
  rw [← ImpulsiveCont.sub_apply]
  exact hwt.trans_eq hfac

/-- **Impulsive fractional Gronwall state error bound (Section 4, lines 622–639)**:
given mild solutions `(z, y)` for `J` and `(z_δ, y_δ)` for `J_tδ` and a uniform-in-time Clarke
subdifferential perturbation bound `E_δ ≥ 0` along `(t, y_δ(t))`,
`‖z_δ(t) - z(t)‖ ≤ perturbationGronwallConst g κ M₁ m_A c_J m_g d N * E_δ` for all `t ∈ [0, T]`. -/
theorem perturbed_state_gronwall_bound
    {κ p M₁ m_A m_J c_J m_g E_δ : ℝ} {φ : ℝ → ℝ} {d : Fin m → ℝ}
    {Θ : Fin m → Z₁ → Z₁} {z₀ : Z₁}
    {f : ℝ → Z₁ → Z₂ → Z₁} {A : ℝ → Z₂ → StrongDual ℝ Z₂}
    {N : Z₂ →L[ℝ] Y} {J J_tδ : ℝ → Y → ℝ} {gOp : ℝ → Z₁ → StrongDual ℝ Z₂}
    {z z_δ : ImpulsiveCont g Z₁} {y y_δ : ImpulsiveCont g Z₂}
    (hA : HypA g m_A A) (hf : Hypf g κ p M₁ φ f) (hI : HypI d Θ)
    (hJ : HypJ g m_J c_J J) (hg : Hypg g m_g gOp)
    (hsmall : c_J * ‖N‖ ^ 2 < m_A) (hE : 0 ≤ E_δ)
    (hsol : IsFIDHVIMildSolution κ z₀ Θ f A N J gOp z y)
    (hsol_δ : IsFIDHVIMildSolution κ z₀ Θ f A N J_tδ gOp z_δ y_δ)
    (hpert : ∀ t ∈ Icc 0 g.T,
      ∀ θ ∈ clarkeSubdiff (J t) (N (y_δ t)), ∀ θ_δ ∈ clarkeSubdiff (J_tδ t) (N (y_δ t)),
        ‖ContinuousLinearMap.precomp ℝ N θ - ContinuousLinearMap.precomp ℝ N θ_δ‖ ≤ E_δ) :
    ∀ t ∈ Icc 0 g.T,
      ‖z_δ t - z t‖ ≤ perturbationGronwallConst g κ M₁ m_A c_J m_g d N * E_δ :=
  perturbed_state_gronwall_bound_of_lip hA hf hI hJ ((hypg_iff g).mp hg).1
    ((hypg_iff g).mp hg).2.2 hsmall hE hsol hsol_δ hpert

end PerturbationBounds

/-! ### 3. Theorem 4.1: Perturbed Well-Posedness and Convergence (`\label{hvpre5dl,e4900}`) -/

section Theorem41

variable {m : ℕ} {g : ImpulseGrid m}
variable {Z₁ Z₂ Y : Type*}
variable [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁]
variable [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **Specialization of `(HO^*)` to `(HO)` at each perturbation level `δ > 0`**:
for every `δ > 0`, `(HO^*)` yields both coercive dominance `c_{Jδ}(δ) ‖N‖² < m_A` and the
fractional smallness condition `(HO)` for the perturbed potential `J_δ`. -/
theorem hypOStar_to_hypO
    {κ M₁ m_A m_g : ℝ} {c_Jδ : ℝ → ℝ} {N : Z₂ →L[ℝ] Y}
    (hOStar : HypOStar g κ M₁ m_A m_g c_Jδ N) {δ : ℝ} (hδ : 0 < δ) :
    HypO g κ M₁ m_A (c_Jδ δ) m_g N := by
  obtain ⟨m_A0, _, hmA0_lt, hδ_cond⟩ := (hypOStar_iff g).mp hOStar
  obtain ⟨hc_lt, hsmall_frac⟩ := hδ_cond δ hδ
  exact (hypO_iff g).mpr ⟨hc_lt.trans hmA0_lt, hsmall_frac⟩

/-- **Theorem 4.1(i) (`\label{hvpre5dl}`, line 560 of `main.tex`, mild formulation)**:
under `(HA)`, `(Hf)`, `(HN)`, perturbed potential hypotheses `(HJ)` for `J_δ`, `(Hg)`, and
`(HO^*)`, for every `δ > 0` the perturbed FIDHVI (`\label{e4.05}`) admits a unique mild solution
`(z_δ, y_δ) : ImpulsiveCont g Z₁ × ImpulsiveCont g Z₂`. -/
theorem existsUnique_perturbed_fidhvi
    [CompleteSpace Z₁] [TopologicalSpace.SeparableSpace Z₂]
    (hrefl₂ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z₂))
    (hreflY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {κ p M₁ m_A m_g : ℝ} {φ : ℝ → ℝ} {m_Jδ c_Jδ : ℝ → ℝ}
    {f : ℝ → Z₁ → Z₂ → Z₁} {A : ℝ → Z₂ → StrongDual ℝ Z₂}
    {N : Z₂ →L[ℝ] Y} {Jδ : ℝ → ℝ → Y → ℝ} {gOp : ℝ → Z₁ → StrongDual ℝ Z₂}
    (hA : HypA g m_A A) (hf : Hypf g κ p M₁ φ f) (hN : HypN N)
    (hJδ : ∀ δ > 0, HypJ g (m_Jδ δ) (c_Jδ δ) (Jδ δ))
    (hg : Hypg g m_g gOp) (hOStar : HypOStar g κ M₁ m_A m_g c_Jδ N)
    (Θ : Fin m → Z₁ → Z₁) (z₀ : Z₁) {δ : ℝ} (hδ : 0 < δ) :
    ∃! sol : ImpulsiveCont g Z₁ × ImpulsiveCont g Z₂,
      IsFIDHVIMildSolution κ z₀ Θ f A N (Jδ δ) gOp sol.1 sol.2 :=
  existsUnique_fidhvi hrefl₂ hreflY hA hf hN (hJδ δ hδ) hg (hypOStar_to_hypO hOStar hδ) Θ z₀

/-- **Theorem 4.1(i) (`\label{hvpre5dl}`, line 560 of `main.tex`, regularized Caputo differential
formulation)**: under `(HA)`, `(Hf)`, `(HN)`, perturbed potential hypotheses `(HJ)` for `J_δ`,
`(Hg)`, and `(HO^*)`, for every `δ > 0` the perturbed FIDHVI (`\label{e4.05}`) admits a unique
regularized Caputo differential solution `(z_δ, y_δ)`. -/
theorem existsUnique_perturbed_fidhvi_diff
    [CompleteSpace Z₁] [TopologicalSpace.SeparableSpace Z₂]
    (hrefl₂ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z₂))
    (hreflY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {κ p M₁ m_A m_g : ℝ} {φ : ℝ → ℝ} {m_Jδ c_Jδ : ℝ → ℝ}
    {f : ℝ → Z₁ → Z₂ → Z₁} {A : ℝ → Z₂ → StrongDual ℝ Z₂}
    {N : Z₂ →L[ℝ] Y} {Jδ : ℝ → ℝ → Y → ℝ} {gOp : ℝ → Z₁ → StrongDual ℝ Z₂}
    (hA : HypA g m_A A) (hf : Hypf g κ p M₁ φ f) (hN : HypN N)
    (hJδ : ∀ δ > 0, HypJ g (m_Jδ δ) (c_Jδ δ) (Jδ δ))
    (hg : Hypg g m_g gOp) (hOStar : HypOStar g κ M₁ m_A m_g c_Jδ N)
    (Θ : Fin m → Z₁ → Z₁) (z₀ : Z₁) {δ : ℝ} (hδ : 0 < δ) :
    ∃! sol : ImpulsiveCont g Z₁ × ImpulsiveCont g Z₂,
      IsFIDHVIDiffSolution κ z₀ Θ f A N (Jδ δ) gOp sol.1 sol.2 :=
  existsUnique_fidhvi_diff hrefl₂ hreflY hA hf hN (hJδ δ hδ) hg (hypOStar_to_hypO hOStar hδ) Θ z₀

private lemma uniform_bound_perturbed_fidhvi_of_impulsiveLoad
    {κ p M₁ m_A m_g m_J_sup : ℝ} {φ : ℝ → ℝ} {d : Fin m → ℝ} {m_Jδ c_Jδ : ℝ → ℝ}
    {Θ : Fin m → Z₁ → Z₁} {z₀ : Z₁}
    {f : ℝ → Z₁ → Z₂ → Z₁} {A : ℝ → Z₂ → StrongDual ℝ Z₂}
    {N : Z₂ →L[ℝ] Y} {Jδ : ℝ → ℝ → Y → ℝ} {gOp : ℝ → Z₁ → StrongDual ℝ Z₂}
    (hA : HypA g m_A A) (hf : Hypf g κ p M₁ φ f) (hI : HypI d Θ)
    (hJδ : ∀ δ > 0, HypJ g (m_Jδ δ) (c_Jδ δ) (Jδ δ))
    (hm_sup_nn : 0 ≤ m_J_sup) (hm_sup : ∀ δ > 0, m_Jδ δ ≤ m_J_sup)
    (hm_g : 0 < m_g) (hg_ic0 : IsImpulsiveCont g (fun t ↦ gOp t 0))
    (hg_lip : ∀ t ∈ Icc 0 g.T, ∀ z₁ z₂ : Z₁, ‖gOp t z₁ - gOp t z₂‖ ≤ m_g * ‖z₁ - z₂‖)
    (hOStar : HypOStar g κ M₁ m_A m_g c_Jδ N)
    {z_δ : ℝ → ImpulsiveCont g Z₁} {y_δ : ℝ → ImpulsiveCont g Z₂}
    (hsol_δ : ∀ δ > 0, IsFIDHVIMildSolution κ z₀ Θ f A N (Jδ δ) gOp (z_δ δ) (y_δ δ)) :
    ∃ M_sol : ℝ, 0 ≤ M_sol ∧
      ∀ δ > 0, ∀ t ∈ Icc 0 g.T, ‖z_δ δ t‖ ≤ M_sol ∧ ‖y_δ δ t‖ ≤ M_sol := by
  obtain ⟨hp, hpκ, hκ1, _, _, _, hφ_lp, hφ_nn, hf_dom⟩ := (hypf_iff g).mp hf
  rw [hypI_iff] at hI
  obtain ⟨_, hA_t, hA_all⟩ := (hypA_iff g).mp hA
  obtain ⟨m_A0, _, hmA0_lt, hδ_cond⟩ := (hypOStar_iff g).mp hOStar
  have hκ : 0 < κ := hp.trans hpκ
  have hrl_φ_cont : ContinuousOn (riemannLiouvilleIntegral κ 0 φ) (Icc 0 g.T) :=
    continuousOn_riemannLiouvilleIntegral_of_memLp hp hpκ hκ1 g.pos_T
      hφ_lp hφ_nn hφ_lp.aestronglyMeasurable
      (fun s hs ↦ by rw [Real.norm_of_nonneg (hφ_nn s hs)])
  obtain ⟨C_φ, hC_φ⟩ := isCompact_Icc.exists_bound_of_continuousOn hrl_φ_cont
  have hC_φ_nn : 0 ≤ C_φ := (norm_nonneg _).trans (hC_φ 0 ⟨le_rfl, g.pos_T.le⟩)
  let k₁_z : ℝ := ‖z₀‖ + (∑ i : Fin m, ‖Θ i 0‖) + C_φ
  have hk₁_z : 0 ≤ k₁_z := by positivity
  let Dstar : ℝ := ∑ j : Fin m, d j
  have hDstar : 0 ≤ Dstar := Finset.sum_nonneg fun j _ ↦ (hI j).1.le
  let M_z : ℝ := k₁_z * (1 + Dstar) ^ m
  have hM_z_nn : 0 ≤ M_z := by positivity
  have hz_bound : ∀ δ > 0, ∀ t ∈ Icc 0 g.T, ‖z_δ δ t‖ ≤ M_z := by
    intro δ hδ
    have hstep_z : ∀ t ∈ Icc 0 g.T,
        ‖z_δ δ t‖ ≤ k₁_z + 0 * (∫ s in (0 : ℝ)..t, (t - s) ^ (κ - 1) * ‖z_δ δ s‖) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < t), d i * ‖z_δ δ (g.node i)‖ := by
      intro t ht
      have hsol_cur := hsol_δ δ hδ
      rw [isFIDHVIMildSolution_iff] at hsol_cur
      have heq := hsol_cur.1 t ht
      have himp :
          ‖∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < t),
              Θ i (z_δ δ (g.node i))‖ ≤
            (∑ i : Fin m, ‖Θ i 0‖) +
              ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < t),
                d i * ‖z_δ δ (g.node i)‖ := by
        calc ‖∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < t),
                Θ i (z_δ δ (g.node i))‖
            ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < t),
                ‖Θ i (z_δ δ (g.node i))‖ := norm_sum_le _ _
          _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < t),
                (‖Θ i 0‖ + d i * ‖z_δ δ (g.node i)‖) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hlip := (hI i).2.2 (z_δ δ (g.node i)) 0
              rw [sub_zero] at hlip
              have htri := norm_add_le (Θ i (z_δ δ (g.node i)) - Θ i 0) (Θ i 0)
              rw [sub_add_cancel] at htri
              linarith
          _ = (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < t), ‖Θ i 0‖) +
                ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < t),
                  d i * ‖z_δ δ (g.node i)‖ := Finset.sum_add_distrib
          _ ≤ (∑ i : Fin m, ‖Θ i 0‖) +
                ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < t),
                  d i * ‖z_δ δ (g.node i)‖ :=
              add_le_add
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun _ _ _ ↦ norm_nonneg _) le_rfl
      have hrl_le :
          ‖riemannLiouvilleIntegral κ 0 (fun s ↦ f s (z_δ δ s) (y_δ δ s)) t‖ ≤ C_φ := by
        have hG : 0 < Real.Gamma κ := Real.Gamma_pos_of_pos hκ
        have hint_φ := riemannLiouvilleIntegrable_of_memLp hp hpκ hκ1
          hφ_lp hφ_nn hφ_lp.aestronglyMeasurable
          (fun s hs ↦ by rw [Real.norm_of_nonneg (hφ_nn s hs)]) ht
        have hdom_norm :
            ‖riemannLiouvilleIntegral κ 0 (fun s ↦ f s (z_δ δ s) (y_δ δ s)) t‖ ≤
              riemannLiouvilleIntegral κ 0 φ t := by
          rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
          refine norm_integral_le_of_norm_le (riemannLiouvilleIntegrable_iff.mp hint_φ) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hts : 0 < t - s := sub_pos.mpr hs.2
          have hs_Icc : s ∈ Icc 0 g.T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
          rw [norm_smul, smul_eq_mul, Real.norm_eq_abs, abs_div,
            abs_of_pos (Real.rpow_pos_of_pos hts _), abs_of_pos hG]
          exact mul_le_mul_of_nonneg_left (hf_dom s hs_Icc _ _) (by positivity)
        have hφ_nonneg : 0 ≤ riemannLiouvilleIntegral κ 0 φ t :=
          riemannLiouvilleIntegral_nonneg hκ fun s hs ↦
            hφ_nn s ⟨hs.1.le, hs.2.le.trans ht.2⟩
        rw [← Real.norm_of_nonneg hφ_nonneg] at hdom_norm
        exact hdom_norm.trans (hC_φ t ht)
      rw [heq, zero_mul, add_zero]
      have htri1 := norm_add_le
        (z₀ + ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < t), Θ i (z_δ δ (g.node i)))
        (riemannLiouvilleIntegral κ 0 (fun s ↦ f s (z_δ δ s) (y_δ δ s)) t)
      have htri2 := norm_add_le z₀
        (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < t), Θ i (z_δ δ (g.node i)))
      dsimp only [k₁_z]
      linarith
    have hgron := impulsive_fractional_gronwall_uniform (z := z_δ δ) hκ hk₁_z le_rfl
      (fun j ↦ (hI j).1.le) hDstar
      (fun j ↦ Finset.single_le_sum (fun i _ ↦ (hI i).1.le) (Finset.mem_univ j))
      hstep_z
    intro t ht
    have hml0 : Real.mittagLefflerOne κ (0 * Real.Gamma κ * g.T ^ κ) = 1 := by
      simp [Real.mittagLefflerOne_zero]
    simpa [M_z, hml0] using hgron t ht
  obtain ⟨C_A0, hC_A0⟩ := isCompact_Icc.exists_bound_of_continuousOn (hA_t 0)
  let g0_ic : ImpulsiveCont g (StrongDual ℝ Z₂) := ImpulsiveCont.ofRaw hg_ic0
  let C_g0 : ℝ := ‖g0_ic‖
  have hC_g0 : ∀ t ∈ Icc 0 g.T, ‖gOp t 0‖ ≤ C_g0 := fun t ht ↦ by
    rw [← ImpulsiveCont.ofRaw_apply hg_ic0 ht]
    exact g0_ic.norm_eval_le t
  have hmargin : 0 < m_A - m_A0 := sub_pos.mpr hmA0_lt
  let M_y : ℝ := (C_g0 + m_g * M_z + C_A0 + m_J_sup * ‖N‖) / (m_A - m_A0)
  have hM_y_nn : 0 ≤ M_y := div_nonneg (by
    have := (norm_nonneg (A 0 0)).trans (hC_A0 0 ⟨le_rfl, g.pos_T.le⟩)
    have : 0 ≤ C_g0 := norm_nonneg g0_ic
    positivity) hmargin.le
  refine ⟨max M_z M_y, le_max_of_le_left hM_z_nn, fun δ hδ t ht ↦ ?_⟩
  refine ⟨(hz_bound δ hδ t ht).trans (le_max_left _ _), ?_⟩
  have hsol_cur := hsol_δ δ hδ
  rw [isFIDHVIMildSolution_iff] at hsol_cur
  rcases hsol_cur.2 t ht with ⟨_, ⟨θ_δ, hθ_δ, rfl⟩, heq⟩
  obtain ⟨_, hcJ_δ, _, hJ_δ_lip, hJ_δ_growth, hJ_δ_relax⟩ := (hypJ_iff g).mp (hJδ δ hδ)
  obtain ⟨θ₀, hθ₀⟩ := nonempty_clarkeSubdiff isOpen_univ (hJ_δ_lip t ht) (mem_univ (0 : Y))
  have hc_lt : c_Jδ δ * ‖N‖ ^ 2 < m_A0 := (hδ_cond δ hδ).1
  have hrelax := hJ_δ_relax t ht (N (y_δ δ t)) 0 θ_δ hθ_δ θ₀ hθ₀
  rw [sub_zero] at hrelax
  have hN_sq : ‖N (y_δ δ t)‖ ^ 2 ≤ ‖N‖ ^ 2 * ‖y_δ δ t‖ ^ 2 := by
    calc ‖N (y_δ δ t)‖ ^ 2 ≤ (‖N‖ * ‖y_δ δ t‖) ^ 2 := by gcongr; exact N.le_opNorm _
      _ = ‖N‖ ^ 2 * ‖y_δ δ t‖ ^ 2 := by ring
  have hlow_J : -c_Jδ δ * ‖N‖ ^ 2 * ‖y_δ δ t‖ ^ 2 ≤ (θ_δ - θ₀) (N (y_δ δ t)) := by nlinarith
  have hlow_A : m_A * ‖y_δ δ t‖ ^ 2 ≤ (A t (y_δ δ t) - A t 0) (y_δ δ t) := by
    simpa [sub_zero] using (hA_all t ht).2.2.2 (y_δ δ t) 0
  have hpair_y :
      (A t (y_δ δ t) - A t 0) (y_δ δ t) + (θ_δ - θ₀) (N (y_δ δ t)) =
        (gOp t (z_δ δ t) - A t 0 - ContinuousLinearMap.precomp ℝ N θ₀) (y_δ δ t) := by
    have h1 := DFunLike.congr_fun heq (y_δ δ t)
    simp only [add_apply, sub_apply, ContinuousLinearMap.precomp_apply,
      ContinuousLinearMap.comp_apply] at h1 ⊢
    linarith
  have hθ₀_bd : ‖ContinuousLinearMap.precomp ℝ N θ₀‖ ≤ m_J_sup * ‖N‖ := by
    calc ‖ContinuousLinearMap.precomp ℝ N θ₀‖ = ‖θ₀.comp N‖ := rfl
      _ ≤ ‖θ₀‖ * ‖N‖ := θ₀.opNorm_comp_le N
      _ ≤ (m_Jδ δ * (‖(0 : Y)‖ + 1)) * ‖N‖ :=
          mul_le_mul_of_nonneg_right (hJ_δ_growth t ht 0 θ₀ hθ₀) (norm_nonneg N)
      _ = m_Jδ δ * ‖N‖ := by simp
      _ ≤ m_J_sup * ‖N‖ := mul_le_mul_of_nonneg_right (hm_sup δ hδ) (norm_nonneg N)
  have hg_bd : ‖gOp t (z_δ δ t)‖ ≤ C_g0 + m_g * M_z := by
    have h1 := hg_lip t ht (z_δ δ t) 0; rw [sub_zero] at h1
    have htri := norm_add_le (gOp t (z_δ δ t) - gOp t 0) (gOp t 0); rw [sub_add_cancel] at htri
    have h2 : m_g * ‖z_δ δ t‖ ≤ m_g * M_z := mul_le_mul_of_nonneg_left (hz_bound δ hδ t ht) hm_g.le
    linarith [hC_g0 t ht]
  have hnorm : ‖gOp t (z_δ δ t) - A t 0 - ContinuousLinearMap.precomp ℝ N θ₀‖ ≤
      C_g0 + m_g * M_z + C_A0 + m_J_sup * ‖N‖ := by
    linarith [norm_sub_le (gOp t (z_δ δ t) - A t 0) (ContinuousLinearMap.precomp ℝ N θ₀),
      norm_sub_le (gOp t (z_δ δ t)) (A t 0), hg_bd, hC_A0 t ht, hθ₀_bd]
  have hrhs_y :
      (gOp t (z_δ δ t) - A t 0 - ContinuousLinearMap.precomp ℝ N θ₀) (y_δ δ t) ≤
        (C_g0 + m_g * M_z + C_A0 + m_J_sup * ‖N‖) * ‖y_δ δ t‖ :=
    (Real.le_norm_self _).trans
      (((gOp t (z_δ δ t) - A t 0 - ContinuousLinearMap.precomp ℝ N θ₀).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)))
  have hy_le : ‖y_δ δ t‖ ≤ M_y := by
    rcases (norm_nonneg (y_δ δ t)).eq_or_lt with hy0 | hypos
    · rw [← hy0]; exact hM_y_nn
    · have hlin :
          (m_A - m_A0) * ‖y_δ δ t‖ ≤ C_g0 + m_g * M_z + C_A0 + m_J_sup * ‖N‖ := by nlinarith
      dsimp only [M_y]; rw [le_div_iff₀' hmargin]; exact hlin
  exact hy_le.trans (le_max_right _ _)

/-- **Uniform a priori trajectory bound for perturbed FIDHVI solutions**:
when `m_Jδ δ ≤ m_J_sup` for all `δ > 0` and `(HO^*)` holds, any family `(z_δ, y_δ)` of mild
solutions to the perturbed problems (`\label{e4.05}`) is uniformly bounded on `[0, T]`
independently of `δ > 0`. -/
theorem uniform_bound_perturbed_fidhvi
    {κ p M₁ m_A m_g m_J_sup : ℝ} {φ : ℝ → ℝ} {d : Fin m → ℝ} {m_Jδ c_Jδ : ℝ → ℝ}
    {Θ : Fin m → Z₁ → Z₁} {z₀ : Z₁}
    {f : ℝ → Z₁ → Z₂ → Z₁} {A : ℝ → Z₂ → StrongDual ℝ Z₂}
    {N : Z₂ →L[ℝ] Y} {Jδ : ℝ → ℝ → Y → ℝ} {gOp : ℝ → Z₁ → StrongDual ℝ Z₂}
    (hA : HypA g m_A A) (hf : Hypf g κ p M₁ φ f) (hI : HypI d Θ)
    (hJδ : ∀ δ > 0, HypJ g (m_Jδ δ) (c_Jδ δ) (Jδ δ))
    (hm_sup_nn : 0 ≤ m_J_sup) (hm_sup : ∀ δ > 0, m_Jδ δ ≤ m_J_sup)
    (hg : Hypg g m_g gOp) (hOStar : HypOStar g κ M₁ m_A m_g c_Jδ N)
    {z_δ : ℝ → ImpulsiveCont g Z₁} {y_δ : ℝ → ImpulsiveCont g Z₂}
    (hsol_δ : ∀ δ > 0, IsFIDHVIMildSolution κ z₀ Θ f A N (Jδ δ) gOp (z_δ δ) (y_δ δ)) :
    ∃ M_sol : ℝ, 0 ≤ M_sol ∧
      ∀ δ > 0, ∀ t ∈ Icc 0 g.T, ‖z_δ δ t‖ ≤ M_sol ∧ ‖y_δ δ t‖ ≤ M_sol :=
  uniform_bound_perturbed_fidhvi_of_impulsiveLoad hA hf hI hJδ hm_sup_nn hm_sup
    ((hypg_iff g).mp hg).1 (isImpulsiveCont_of_continuousOn_Icc (((hypg_iff g).mp hg).2.1 0))
    ((hypg_iff g).mp hg).2.2 hOStar hsol_δ

private lemma converges_perturbed_fidhvi_of_trajectory_bound_lip
    {κ p M₁ m_A m_J c_J m_g C_traj : ℝ} {φ : ℝ → ℝ} {d : Fin m → ℝ}
    {Θ : Fin m → Z₁ → Z₁} {z₀ : Z₁}
    {f : ℝ → Z₁ → Z₂ → Z₁} {A : ℝ → Z₂ → StrongDual ℝ Z₂}
    {N : Z₂ →L[ℝ] Y} {J : ℝ → Y → ℝ} {Jδ : ℝ → ℝ → Y → ℝ}
    {gOp : ℝ → Z₁ → StrongDual ℝ Z₂} {V_bar : ℝ → ℝ}
    (hA : HypA g m_A A) (hf : Hypf g κ p M₁ φ f) (hI : HypI d Θ)
    (hJ : HypJ g m_J c_J J)
    (hm_g : 0 < m_g)
    (hg_lip : ∀ t ∈ Icc 0 g.T, ∀ z₁ z₂ : Z₁, ‖gOp t z₁ - gOp t z₂‖ ≤ m_g * ‖z₁ - z₂‖)
    (hO : HypO g κ M₁ m_A c_J m_g N)
    (hC_traj : 0 ≤ C_traj) (hV_nn : ∀ δ > 0, 0 ≤ V_bar δ)
    (hV_tendsto : Tendsto V_bar (𝓝[>] 0) (𝓝 0))
    {z : ImpulsiveCont g Z₁} {y : ImpulsiveCont g Z₂}
    {z_δ : ℝ → ImpulsiveCont g Z₁} {y_δ : ℝ → ImpulsiveCont g Z₂}
    (hpert : ∀ δ > 0, ∀ t ∈ Icc 0 g.T,
      ∀ θ ∈ clarkeSubdiff (J t) (N (y_δ δ t)), ∀ θ_δ ∈ clarkeSubdiff (Jδ δ t) (N (y_δ δ t)),
        ‖ContinuousLinearMap.precomp ℝ N θ - ContinuousLinearMap.precomp ℝ N θ_δ‖ ≤
          C_traj * V_bar δ)
    (hsol : IsFIDHVIMildSolution κ z₀ Θ f A N J gOp z y)
    (hsol_δ : ∀ δ > 0, IsFIDHVIMildSolution κ z₀ Θ f A N (Jδ δ) gOp (z_δ δ) (y_δ δ)) :
    (Tendsto (fun δ ↦ ‖z_δ δ - z‖) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun δ ↦ ‖y_δ δ - y‖) (𝓝[>] 0) (𝓝 0)) ∧
    ∀ t ∈ Icc 0 g.T,
      Tendsto (fun δ ↦ z_δ δ t) (𝓝[>] 0) (𝓝 (z t)) ∧
      Tendsto (fun δ ↦ y_δ δ t) (𝓝[>] 0) (𝓝 (y t)) := by
  obtain ⟨hp, hpκ, _, hm1, _, _, _, _, _⟩ := (hypf_iff g).mp hf
  have hI_raw := (hypI_iff).mp hI
  obtain ⟨hsmall, _⟩ := (hypO_iff g).mp hO
  obtain ⟨_, hsol_incl⟩ := (isFIDHVIMildSolution_iff _ _ _ _ _ _ _ _ _ _).mp hsol
  let H_star : ℝ := perturbationGronwallConst g κ M₁ m_A c_J m_g d N
  have hH_nn : 0 ≤ H_star :=
    perturbationGronwallConst_nonneg g (hp.trans hpκ) hm1.le hm_g.le hsmall
      (fun j ↦ (hI_raw j).1.le)
  have hgap : 0 < m_A - c_J * ‖N‖ ^ 2 := sub_pos.mpr hsmall
  let K_z : ℝ := H_star * C_traj
  have hK_z : 0 ≤ K_z := mul_nonneg hH_nn hC_traj
  let K_y : ℝ := (1 / (m_A - c_J * ‖N‖ ^ 2) + (m_g / (m_A - c_J * ‖N‖ ^ 2)) * H_star) * C_traj
  have hK_y : 0 ≤ K_y := by positivity
  have hz_pt : ∀ δ > 0, ∀ t ∈ Icc 0 g.T, ‖z_δ δ t - z t‖ ≤ K_z * V_bar δ := by
    intro δ hδ t ht
    have hb := perturbed_state_gronwall_bound_of_lip hA hf hI hJ hm_g hg_lip hsmall
      (mul_nonneg hC_traj (hV_nn δ hδ)) hsol (hsol_δ δ hδ) (hpert δ hδ) t ht
    dsimp only [K_z, H_star]
    linarith
  have hz_norm : ∀ δ > 0, ‖z_δ δ - z‖ ≤ K_z * V_bar δ := fun δ hδ ↦
    norm_impulsiveCont_le_of_forall_Icc fun t ht ↦ by
      rw [ImpulsiveCont.sub_apply]; exact hz_pt δ hδ t ht
  have hy_norm : ∀ δ > 0, ‖y_δ δ - y‖ ≤ K_y * V_bar δ := by
    intro δ hδ
    refine norm_impulsiveCont_le_of_forall_Icc fun t ht ↦ ?_
    have hsol_δ_cur := (isFIDHVIMildSolution_iff _ _ _ _ _ _ _ _ _ _).mp (hsol_δ δ hδ)
    have hy_err := perturbed_inclusion_error_pointwise_of_lip hA hJ hm_g hg_lip hsmall
      (mul_nonneg hC_traj (hV_nn δ hδ)) ht (hsol_incl t ht) (hsol_δ_cur.2 t ht) (hpert δ hδ t ht)
    have hy_rev : ‖(y_δ δ - y) t‖ ≤
        (C_traj * V_bar δ) / (m_A - c_J * ‖N‖ ^ 2) +
          (m_g / (m_A - c_J * ‖N‖ ^ 2)) * ‖z_δ δ t - z t‖ := by
      rw [ImpulsiveCont.sub_apply]
      simpa [norm_sub_rev] using hy_err
    have hzt := hz_pt δ hδ t ht
    have hmul : (m_g / (m_A - c_J * ‖N‖ ^ 2)) * ‖z_δ δ t - z t‖ ≤
        (m_g / (m_A - c_J * ‖N‖ ^ 2)) * (K_z * V_bar δ) :=
      mul_le_mul_of_nonneg_left hzt (div_nonneg hm_g.le hgap.le)
    have h_alg : (C_traj * V_bar δ) / (m_A - c_J * ‖N‖ ^ 2) +
        (m_g / (m_A - c_J * ‖N‖ ^ 2)) * (K_z * V_bar δ) = K_y * V_bar δ := by
      dsimp only [K_y, K_z]; ring
    linarith
  have hKz_tendsto : Tendsto (fun δ ↦ K_z * V_bar δ) (𝓝[>] 0) (𝓝 0) := by
    simpa using hV_tendsto.const_mul K_z
  have hKy_tendsto : Tendsto (fun δ ↦ K_y * V_bar δ) (𝓝[>] 0) (𝓝 0) := by
    simpa using hV_tendsto.const_mul K_y
  have hz_conv : Tendsto (fun δ ↦ ‖z_δ δ - z‖) (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hKz_tendsto
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_mem_nhdsWithin.mono fun δ hδ ↦ hz_norm δ hδ)
  have hy_conv : Tendsto (fun δ ↦ ‖y_δ δ - y‖) (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hKy_tendsto
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_mem_nhdsWithin.mono fun δ hδ ↦ hy_norm δ hδ)
  refine ⟨⟨hz_conv, hy_conv⟩, fun t _ ↦ ⟨?_, ?_⟩⟩
  · refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz_conv
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun δ ↦ by
          rw [← ImpulsiveCont.sub_apply]; exact (z_δ δ - z).norm_eval_le t)
  · refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hy_conv
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun δ ↦ by
          rw [← ImpulsiveCont.sub_apply]; exact (y_δ δ - y).norm_eval_le t)

/-- **Trajectory-localized perturbation convergence for FIDHVI**:
whenever the Clarke subdifferential mismatch `‖N^* θ - N^* θ_δ‖` along the perturbed trajectory
`(t, y_δ(t))` is bounded by `C_traj * V_bar(δ)` with `C_traj ≥ 0` and `V_bar(δ) → 0` as `δ → 0⁺`,
the perturbed mild solutions `(z_δ, y_δ)` converge to `(z, y)` both uniformly in `ImpulsiveCont`
norm and pointwise at every `t ∈ [0, T]`. -/
theorem converges_perturbed_fidhvi_of_trajectory_bound
    {κ p M₁ m_A m_J c_J m_g C_traj : ℝ} {φ : ℝ → ℝ} {d : Fin m → ℝ}
    {Θ : Fin m → Z₁ → Z₁} {z₀ : Z₁}
    {f : ℝ → Z₁ → Z₂ → Z₁} {A : ℝ → Z₂ → StrongDual ℝ Z₂}
    {N : Z₂ →L[ℝ] Y} {J : ℝ → Y → ℝ} {Jδ : ℝ → ℝ → Y → ℝ}
    {gOp : ℝ → Z₁ → StrongDual ℝ Z₂} {V_bar : ℝ → ℝ}
    (hA : HypA g m_A A) (hf : Hypf g κ p M₁ φ f) (hI : HypI d Θ)
    (hJ : HypJ g m_J c_J J) (hg : Hypg g m_g gOp) (hO : HypO g κ M₁ m_A c_J m_g N)
    (hC_traj : 0 ≤ C_traj) (hV_nn : ∀ δ > 0, 0 ≤ V_bar δ)
    (hV_tendsto : Tendsto V_bar (𝓝[>] 0) (𝓝 0))
    {z : ImpulsiveCont g Z₁} {y : ImpulsiveCont g Z₂}
    {z_δ : ℝ → ImpulsiveCont g Z₁} {y_δ : ℝ → ImpulsiveCont g Z₂}
    (hpert : ∀ δ > 0, ∀ t ∈ Icc 0 g.T,
      ∀ θ ∈ clarkeSubdiff (J t) (N (y_δ δ t)), ∀ θ_δ ∈ clarkeSubdiff (Jδ δ t) (N (y_δ δ t)),
        ‖ContinuousLinearMap.precomp ℝ N θ - ContinuousLinearMap.precomp ℝ N θ_δ‖ ≤
          C_traj * V_bar δ)
    (hsol : IsFIDHVIMildSolution κ z₀ Θ f A N J gOp z y)
    (hsol_δ : ∀ δ > 0, IsFIDHVIMildSolution κ z₀ Θ f A N (Jδ δ) gOp (z_δ δ) (y_δ δ)) :
    (Tendsto (fun δ ↦ ‖z_δ δ - z‖) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun δ ↦ ‖y_δ δ - y‖) (𝓝[>] 0) (𝓝 0)) ∧
    ∀ t ∈ Icc 0 g.T,
      Tendsto (fun δ ↦ z_δ δ t) (𝓝[>] 0) (𝓝 (z t)) ∧
      Tendsto (fun δ ↦ y_δ δ t) (𝓝[>] 0) (𝓝 (y t)) :=
  converges_perturbed_fidhvi_of_trajectory_bound_lip hA hf hI hJ ((hypg_iff g).mp hg).1
    ((hypg_iff g).mp hg).2.2 hO hC_traj hV_nn hV_tendsto hpert hsol hsol_δ

/-- **Linear-in-state trajectory perturbation convergence for impulsive-load FIDHVIs
(Section 5 bridge with `f₀ ∈ ℐ𝒞`)**: extends `converges_perturbed_fidhvi_of_linear_trajectory_bound`
when `t ↦ gOp t 0` is piecewise continuous (`IsImpulsiveCont g`). -/
theorem converges_perturbed_fidhvi_of_linear_trajectory_bound_impulsive
    {κ p M₁ m_A m_J c_J m_g m_J_sup C_lin : ℝ} {φ : ℝ → ℝ} {d : Fin m → ℝ}
    {m_Jδ c_Jδ : ℝ → ℝ} {Θ : Fin m → Z₁ → Z₁} {z₀ : Z₁}
    {f : ℝ → Z₁ → Z₂ → Z₁} {A : ℝ → Z₂ → StrongDual ℝ Z₂}
    {N : Z₂ →L[ℝ] Y} {J : ℝ → Y → ℝ} {Jδ : ℝ → ℝ → Y → ℝ}
    {gOp : ℝ → Z₁ → StrongDual ℝ Z₂} {V_bar : ℝ → ℝ}
    (hA : HypA g m_A A) (hf : Hypf g κ p M₁ φ f) (hI : HypI d Θ)
    (hJ : HypJ g m_J c_J J) (hJδ : ∀ δ > 0, HypJ g (m_Jδ δ) (c_Jδ δ) (Jδ δ))
    (hm_sup_nn : 0 ≤ m_J_sup) (hm_sup : ∀ δ > 0, m_Jδ δ ≤ m_J_sup)
    (hm_g : 0 < m_g) (hg_ic0 : IsImpulsiveCont g (fun t ↦ gOp t 0))
    (hg_lip : ∀ t ∈ Icc 0 g.T, ∀ z₁ z₂ : Z₁, ‖gOp t z₁ - gOp t z₂‖ ≤ m_g * ‖z₁ - z₂‖)
    (hO : HypO g κ M₁ m_A c_J m_g N)
    (hOStar : HypOStar g κ M₁ m_A m_g c_Jδ N)
    (hC_lin : 0 ≤ C_lin) (hV_nn : ∀ δ > 0, 0 ≤ V_bar δ)
    (hV_tendsto : Tendsto V_bar (𝓝[>] 0) (𝓝 0))
    {z : ImpulsiveCont g Z₁} {y : ImpulsiveCont g Z₂}
    {z_δ : ℝ → ImpulsiveCont g Z₁} {y_δ : ℝ → ImpulsiveCont g Z₂}
    (hpert : ∀ δ > 0, ∀ t ∈ Icc 0 g.T,
      ∀ θ ∈ clarkeSubdiff (J t) (N (y_δ δ t)), ∀ θ_δ ∈ clarkeSubdiff (Jδ δ t) (N (y_δ δ t)),
        ‖ContinuousLinearMap.precomp ℝ N θ - ContinuousLinearMap.precomp ℝ N θ_δ‖ ≤
          C_lin * ‖y_δ δ t‖ * V_bar δ)
    (hsol : IsFIDHVIMildSolution κ z₀ Θ f A N J gOp z y)
    (hsol_δ : ∀ δ > 0, IsFIDHVIMildSolution κ z₀ Θ f A N (Jδ δ) gOp (z_δ δ) (y_δ δ)) :
    (Tendsto (fun δ ↦ ‖z_δ δ - z‖) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun δ ↦ ‖y_δ δ - y‖) (𝓝[>] 0) (𝓝 0)) ∧
    ∀ t ∈ Icc 0 g.T,
      Tendsto (fun δ ↦ z_δ δ t) (𝓝[>] 0) (𝓝 (z t)) ∧
      Tendsto (fun δ ↦ y_δ δ t) (𝓝[>] 0) (𝓝 (y t)) := by
  obtain ⟨M_sol, hM_nn, hbound⟩ :=
    uniform_bound_perturbed_fidhvi_of_impulsiveLoad hA hf hI hJδ hm_sup_nn hm_sup hm_g hg_ic0
      hg_lip hOStar hsol_δ
  refine converges_perturbed_fidhvi_of_trajectory_bound_lip hA hf hI hJ hm_g hg_lip hO
    (mul_nonneg hC_lin hM_nn) hV_nn hV_tendsto (fun δ hδ t ht θ hθ θ_δ hθ_δ ↦ ?_) hsol hsol_δ
  exact (hpert δ hδ t ht θ hθ θ_δ hθ_δ).trans <|
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hbound δ hδ t ht).2 hC_lin) (hV_nn δ hδ)

/-- **Linear-in-state trajectory perturbation convergence for FIDHVI (Section 5 bridge)**:
when the Clarke subdifferential mismatch along `(t, y_δ(t))` satisfies
`‖N^* θ - N^* θ_δ‖ ≤ C_lin * ‖y_δ(t)‖ * V_bar(δ)` with `C_lin ≥ 0`, `V_bar(δ) → 0` as `δ → 0⁺`,
and `m_Jδ δ ≤ m_J_sup` for all `δ > 0`, uniform boundedness of `y_δ` yields both uniform and
pointwise convergence `(z_δ, y_δ) → (z, y)`. -/
theorem converges_perturbed_fidhvi_of_linear_trajectory_bound
    {κ p M₁ m_A m_J c_J m_g m_J_sup C_lin : ℝ} {φ : ℝ → ℝ} {d : Fin m → ℝ}
    {m_Jδ c_Jδ : ℝ → ℝ} {Θ : Fin m → Z₁ → Z₁} {z₀ : Z₁}
    {f : ℝ → Z₁ → Z₂ → Z₁} {A : ℝ → Z₂ → StrongDual ℝ Z₂}
    {N : Z₂ →L[ℝ] Y} {J : ℝ → Y → ℝ} {Jδ : ℝ → ℝ → Y → ℝ}
    {gOp : ℝ → Z₁ → StrongDual ℝ Z₂} {V_bar : ℝ → ℝ}
    (hA : HypA g m_A A) (hf : Hypf g κ p M₁ φ f) (hI : HypI d Θ)
    (hJ : HypJ g m_J c_J J) (hJδ : ∀ δ > 0, HypJ g (m_Jδ δ) (c_Jδ δ) (Jδ δ))
    (hm_sup_nn : 0 ≤ m_J_sup) (hm_sup : ∀ δ > 0, m_Jδ δ ≤ m_J_sup)
    (hg : Hypg g m_g gOp) (hO : HypO g κ M₁ m_A c_J m_g N)
    (hOStar : HypOStar g κ M₁ m_A m_g c_Jδ N)
    (hC_lin : 0 ≤ C_lin) (hV_nn : ∀ δ > 0, 0 ≤ V_bar δ)
    (hV_tendsto : Tendsto V_bar (𝓝[>] 0) (𝓝 0))
    {z : ImpulsiveCont g Z₁} {y : ImpulsiveCont g Z₂}
    {z_δ : ℝ → ImpulsiveCont g Z₁} {y_δ : ℝ → ImpulsiveCont g Z₂}
    (hpert : ∀ δ > 0, ∀ t ∈ Icc 0 g.T,
      ∀ θ ∈ clarkeSubdiff (J t) (N (y_δ δ t)), ∀ θ_δ ∈ clarkeSubdiff (Jδ δ t) (N (y_δ δ t)),
        ‖ContinuousLinearMap.precomp ℝ N θ - ContinuousLinearMap.precomp ℝ N θ_δ‖ ≤
          C_lin * ‖y_δ δ t‖ * V_bar δ)
    (hsol : IsFIDHVIMildSolution κ z₀ Θ f A N J gOp z y)
    (hsol_δ : ∀ δ > 0, IsFIDHVIMildSolution κ z₀ Θ f A N (Jδ δ) gOp (z_δ δ) (y_δ δ)) :
    (Tendsto (fun δ ↦ ‖z_δ δ - z‖) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun δ ↦ ‖y_δ δ - y‖) (𝓝[>] 0) (𝓝 0)) ∧
    ∀ t ∈ Icc 0 g.T,
      Tendsto (fun δ ↦ z_δ δ t) (𝓝[>] 0) (𝓝 (z t)) ∧
      Tendsto (fun δ ↦ y_δ δ t) (𝓝[>] 0) (𝓝 (y t)) :=
  converges_perturbed_fidhvi_of_linear_trajectory_bound_impulsive hA hf hI hJ hJδ hm_sup_nn hm_sup
    ((hypg_iff g).mp hg).1 (isImpulsiveCont_of_continuousOn_Icc (((hypg_iff g).mp hg).2.1 0))
    ((hypg_iff g).mp hg).2.2 hO hOStar hC_lin hV_nn hV_tendsto hpert hsol hsol_δ

/-- **Theorem 4.1(ii) (`\label{hvpre5dl,e4900}`)**: under `(HA)`, `(Hf)`, `(HI)`, `(HJ)`, `(Hg)`,
`(HO)`, and `(HJ^*)`, any family `(z_δ, y_δ)` of mild solutions to the perturbed FIDHVIs
(`\label{e4.05}`) for `δ > 0` converges as `δ → 0⁺` to the mild solution `(z, y)` of Problem 2.1
both uniformly in `ImpulsiveCont` norm and pointwise at every `t ∈ [0, T]` (`\label{e4900}`). -/
theorem converges_perturbed_fidhvi
    {κ p M₁ m_A m_J c_J m_g : ℝ} {φ : ℝ → ℝ} {d : Fin m → ℝ}
    {Θ : Fin m → Z₁ → Z₁} {z₀ : Z₁}
    {f : ℝ → Z₁ → Z₂ → Z₁} {A : ℝ → Z₂ → StrongDual ℝ Z₂}
    {N : Z₂ →L[ℝ] Y} {J : ℝ → Y → ℝ} {Jδ : ℝ → ℝ → Y → ℝ}
    {gOp : ℝ → Z₁ → StrongDual ℝ Z₂}
    (hA : HypA g m_A A) (hf : Hypf g κ p M₁ φ f) (hI : HypI d Θ)
    (hJ : HypJ g m_J c_J J) (hg : Hypg g m_g gOp) (hO : HypO g κ M₁ m_A c_J m_g N)
    (hJStar : HypJStar g N J Jδ)
    {z : ImpulsiveCont g Z₁} {y : ImpulsiveCont g Z₂}
    {z_δ : ℝ → ImpulsiveCont g Z₁} {y_δ : ℝ → ImpulsiveCont g Z₂}
    (hsol : IsFIDHVIMildSolution κ z₀ Θ f A N J gOp z y)
    (hsol_δ : ∀ δ > 0, IsFIDHVIMildSolution κ z₀ Θ f A N (Jδ δ) gOp (z_δ δ) (y_δ δ)) :
    (Tendsto (fun δ ↦ ‖z_δ δ - z‖) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun δ ↦ ‖y_δ δ - y‖) (𝓝[>] 0) (𝓝 0)) ∧
    ∀ t ∈ Icc 0 g.T,
      Tendsto (fun δ ↦ z_δ δ t) (𝓝[>] 0) (𝓝 (z t)) ∧
      Tendsto (fun δ ↦ y_δ δ t) (𝓝[>] 0) (𝓝 (y t)) := by
  obtain ⟨V, hV_nn, hV_bound, hV_tendsto⟩ := (hypJStar_iff g).mp hJStar
  refine converges_perturbed_fidhvi_of_trajectory_bound hA hf hI hJ hg hO zero_le_one hV_nn
    hV_tendsto (fun δ hδ t ht θ hθ θ_δ hθ_δ ↦ ?_) hsol hsol_δ
  simpa [one_mul] using hV_bound δ hδ t ht (y_δ δ t) θ hθ θ_δ hθ_δ

end Theorem41

end Papers.arxiv_2011_07789
