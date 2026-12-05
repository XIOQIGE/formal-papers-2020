module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Hong Dai, Jiani Wang, Liwei Zhang,
   "Majorized Semi-proximal Alternating Coordinate Method for Nonsmooth Convex-Concave Minimax
   Optimization", arXiv:2012.11502 (v1), https://arxiv.org/abs/2012.11502. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_11502.Algorithm
public import Papers.arxiv_2012_11502.LyapunovDescent
public import Papers.arxiv_2012_11502.ProblemFormulation
public import Papers.arxiv_2012_11502.ProximalQuadratic
public import Papers.arxiv_2012_11502.SaddleResidual

/-!
# Remainder Estimates and Cluster-Point Saddle Optimality

Continuity and algebraic identities for the `mspACM` Lyapunov remainder functional, effective-domain
closedness along convergent subsequences, summable step-difference convergence (`\label{a10}`),
and cluster-point saddle optimality (`\label{eq:b5}`–`\label{eq:b6}`) under tight majorization at
saddle points in `arXiv:2012.11502v1`
(`Majorized-spADM-minmax-Dec22.tex`, Section 3) under standard Lean
axioms.

## Main declarations

* `tendsto_norm_mspACMIter_succ_sub_half`: convergence of `‖z^{k+1} - z^{k+1/2}‖` to `0`.
* `tendsto_norm_mspACMHalfIter_sub`: convergence of `‖z^{k+1/2} - z^k‖` to `0`.
* `tendsto_norm_mspACMIter_succ_sub`: convergence of successive iterate steps `‖z^{k+1} - z^k‖` to
  `0` (`\label{a10}`).
* `mem_saddlePointSet_of_tendsto_subseq`: cluster-point optimality in `saddlePointSet f g K`
  (`\label{eq:b5}`, `\label{eq:b6}`).

## Source correspondence

Anchored to `Majorized-spADM-minmax-Dec22.tex`
(`arXiv:2012.11502v1`):

* `\label{a10}` (auxiliary tight-majorization counterpart using `G(σ) = Θ`,
  `N(σ) = Θ + σ Σ̂ - σ η̂₀ I`, `H(σ) = Θ - σ η̂₀ I`):
  `tendsto_norm_mspACMIter_succ_sub`, `tendsto_norm_mspACMIter_succ_sub_half`,
  `tendsto_norm_mspACMHalfIter_sub`.
* `\label{eq:b5}`, `\label{eq:b6}`: `mem_saddlePointSet_of_tendsto_subseq`.

## Formalization notes

* Using the curvature-matched Lyapunov operators `G(\sigma) = \Theta`,
  `N(\sigma) = \Theta + \sigma \widehat{\Sigma} - \sigma \widehat{\eta}_0 I`, and
  `H(\sigma) = \Theta - \sigma \widehat{\eta}_0 I` from
  `Papers.«arxiv-2012.11502».LyapunovDescent`, step-difference convergence (`\label{a10}`) and
  cluster-point saddle optimality (`\label{eq:b5}`–`\label{eq:b6}`) hold whenever
  `H(\sigma) \succ 0` (`IsGlobalConvergenceParam`) and `K` is tightly majorized at a saddle point
  `z^*` (`0 \le -\widehat{\Phi}_L(z^*, z; z)`). Note that literal Theorem 3.1 (`\label{gconv}`)
  omits tight majorization and is refuted under all its stated hypotheses in
  `Papers/arxiv-2012.11502/TheoremRefutations.lean` (`not_theorem_3_1_gconv`).
-/

public section

noncomputable section

open Filter InnerProductSpace Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2012_11502

/-! ### Cluster-Point Saddle Optimality and Global Convergence (`\label{gconv}`) -/

section RemainderHelpers
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

private lemma lowerSemicontinuous_toReal_le_of_bddAbove {E : Type*} [TopologicalSpace E]
    {φ : E → EReal} (hφ_ne_bot : ∀ x, φ x ≠ ⊥) (hφ_lsc : LowerSemicontinuous φ)
    {u : ℕ → E} {xBar : E} (hu_lim : Tendsto u atTop (nhds xBar))
    (hu_top : ∀ n, φ (u n) ≠ ⊤) {B : ℝ} (hu_le : ∀ n, (φ (u n)).toReal ≤ B) :
    φ xBar ≠ ⊤ ∧ ∀ r : ℝ, (∀ᶠ n in atTop, (φ (u n)).toReal ≤ r) → (φ xBar).toReal ≤ r := by
  have hclosed (C : ℝ) : IsClosed {x : E | φ x ≤ (C : EReal)} :=
    (lowerSemicontinuous_iff_isClosed_preimage.mp hφ_lsc) (C : EReal)
  have hmem_B : φ xBar ≤ (B : EReal) :=
    (hclosed B).mem_of_tendsto hu_lim (Eventually.of_forall fun n ↦ by
      simp only [Set.mem_ofPred_eq]
      rw [← EReal.coe_toReal (hu_top n) (hφ_ne_bot (u n)), EReal.coe_le_coe_iff]; exact hu_le n)
  have hxBar_top : φ xBar ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top B) hmem_B
  refine ⟨hxBar_top, fun r hr ↦ ?_⟩
  have hmem_r : φ xBar ≤ (r : EReal) :=
    (hclosed r).mem_of_tendsto hu_lim (hr.mono fun n hn ↦ by
      simp only [Set.mem_ofPred_eq]
      rw [← EReal.coe_toReal (hu_top n) (hφ_ne_bot (u n)), EReal.coe_le_coe_iff]; exact hn)
  rwa [← EReal.coe_toReal hxBar_top (hφ_ne_bot xBar), EReal.coe_le_coe_iff] at hmem_r

private lemma continuous_opQuadForm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : E →L[ℝ] E) : Continuous (opQuadForm M) :=
  M.continuous.inner continuous_id

@[irreducible] private def mspACMRemainder (Sf : X →L[ℝ] X) (Sg : Y →L[ℝ] Y) (S : X →L[ℝ] X)
    (T : Y →L[ℝ] Y) (σ : ℝ) (z zk zh gK : WithLp 2 (X × Y)) : ℝ :=
  (1 / 2 : ℝ) * opQuadForm (MonotoneOperator.prodMetricOp S T) (z - zk) -
    (1 / 2 : ℝ) * opQuadForm (MonotoneOperator.prodMetricOp S T) (zh - zk) -
    (1 / 2 : ℝ) * opQuadForm
      (MonotoneOperator.prodMetricOp S T + σ • MonotoneOperator.prodMetricOp Sf Sg) (z - zh) +
    σ * (⟪gK, inlL2 X Y (z.ofLp.1 - zk.ofLp.1)⟫_ℝ -
      ⟪gK, inrL2 X Y (z.ofLp.2 - zk.ofLp.2)⟫_ℝ +
      (1 / 2 : ℝ) * opQuadForm Sf (z.ofLp.1 - zk.ofLp.1) +
      (1 / 2 : ℝ) * opQuadForm Sg (z.ofLp.2 - zk.ofLp.2) -
      ⟪gK, inlL2 X Y (zh.ofLp.1 - zk.ofLp.1)⟫_ℝ +
      ⟪gK, inrL2 X Y (zh.ofLp.2 - zk.ofLp.2)⟫_ℝ -
      (1 / 2 : ℝ) * opQuadForm Sf (zh.ofLp.1 - zk.ofLp.1) -
      (1 / 2 : ℝ) * opQuadForm Sg (zh.ofLp.2 - zk.ofLp.2))

private lemma continuous_mspACMRemainder (Sf : X →L[ℝ] X) (Sg : Y →L[ℝ] Y)
    (S : X →L[ℝ] X) (T : Y →L[ℝ] Y) (σ : ℝ) (z : WithLp 2 (X × Y)) :
    Continuous (fun p : (WithLp 2 (X × Y) × WithLp 2 (X × Y)) × WithLp 2 (X × Y) ↦
      mspACMRemainder Sf Sg S T σ z p.1.1 p.1.2 p.2) := by
  unfold mspACMRemainder
  have hq1 : Continuous (fun p : (WithLp 2 (X × Y) × WithLp 2 (X × Y)) × WithLp 2 (X × Y) ↦
      opQuadForm (MonotoneOperator.prodMetricOp S T) (z - p.1.1)) :=
    (continuous_opQuadForm _).comp (continuous_const.sub (continuous_fst.comp continuous_fst))
  have hq2 : Continuous (fun p : (WithLp 2 (X × Y) × WithLp 2 (X × Y)) × WithLp 2 (X × Y) ↦
      opQuadForm (MonotoneOperator.prodMetricOp S T) (p.1.2 - p.1.1)) :=
    (continuous_opQuadForm _).comp
      ((continuous_snd.comp continuous_fst).sub (continuous_fst.comp continuous_fst))
  have hq3 : Continuous (fun p : (WithLp 2 (X × Y) × WithLp 2 (X × Y)) × WithLp 2 (X × Y) ↦
      opQuadForm (MonotoneOperator.prodMetricOp S T + σ • MonotoneOperator.prodMetricOp Sf Sg)
        (z - p.1.2)) :=
    (continuous_opQuadForm _).comp (continuous_const.sub (continuous_snd.comp continuous_fst))
  have hx1 : Continuous (fun p : (WithLp 2 (X × Y) × WithLp 2 (X × Y)) × WithLp 2 (X × Y) ↦
      z.ofLp.1 - p.1.1.ofLp.1) :=
    continuous_const.sub
      ((WithLp.fstL 2 ℝ X Y).continuous.comp (continuous_fst.comp continuous_fst))
  have hy1 : Continuous (fun p : (WithLp 2 (X × Y) × WithLp 2 (X × Y)) × WithLp 2 (X × Y) ↦
      z.ofLp.2 - p.1.1.ofLp.2) :=
    continuous_const.sub
      ((WithLp.sndL 2 ℝ X Y).continuous.comp (continuous_fst.comp continuous_fst))
  have hx2 : Continuous (fun p : (WithLp 2 (X × Y) × WithLp 2 (X × Y)) × WithLp 2 (X × Y) ↦
      p.1.2.ofLp.1 - p.1.1.ofLp.1) :=
    ((WithLp.fstL 2 ℝ X Y).continuous.comp (continuous_snd.comp continuous_fst)).sub
      ((WithLp.fstL 2 ℝ X Y).continuous.comp (continuous_fst.comp continuous_fst))
  have hy2 : Continuous (fun p : (WithLp 2 (X × Y) × WithLp 2 (X × Y)) × WithLp 2 (X × Y) ↦
      p.1.2.ofLp.2 - p.1.1.ofLp.2) :=
    ((WithLp.sndL 2 ℝ X Y).continuous.comp (continuous_snd.comp continuous_fst)).sub
      ((WithLp.sndL 2 ℝ X Y).continuous.comp (continuous_fst.comp continuous_fst))
  have hl1 : Continuous (fun p : (WithLp 2 (X × Y) × WithLp 2 (X × Y)) × WithLp 2 (X × Y) ↦
      ⟪p.2, inlL2 X Y (z.ofLp.1 - p.1.1.ofLp.1)⟫_ℝ) :=
    continuous_snd.inner ((inlL2 X Y).continuous.comp hx1)
  have hl2 : Continuous (fun p : (WithLp 2 (X × Y) × WithLp 2 (X × Y)) × WithLp 2 (X × Y) ↦
      ⟪p.2, inrL2 X Y (z.ofLp.2 - p.1.1.ofLp.2)⟫_ℝ) :=
    continuous_snd.inner ((inrL2 X Y).continuous.comp hy1)
  have hl3 : Continuous (fun p : (WithLp 2 (X × Y) × WithLp 2 (X × Y)) × WithLp 2 (X × Y) ↦
      ⟪p.2, inlL2 X Y (p.1.2.ofLp.1 - p.1.1.ofLp.1)⟫_ℝ) :=
    continuous_snd.inner ((inlL2 X Y).continuous.comp hx2)
  have hl4 : Continuous (fun p : (WithLp 2 (X × Y) × WithLp 2 (X × Y)) × WithLp 2 (X × Y) ↦
      ⟪p.2, inrL2 X Y (p.1.2.ofLp.2 - p.1.1.ofLp.2)⟫_ℝ) :=
    continuous_snd.inner ((inrL2 X Y).continuous.comp hy2)
  exact (((continuous_const.mul hq1).sub (continuous_const.mul hq2)).sub
    (continuous_const.mul hq3)).add
    (continuous_const.mul
      (((((((hl1.sub hl2).add (continuous_const.mul ((continuous_opQuadForm Sf).comp hx1))).add
        (continuous_const.mul ((continuous_opQuadForm Sg).comp hy1))).sub hl3).add hl4).sub
        (continuous_const.mul ((continuous_opQuadForm Sf).comp hx2))).sub
        (continuous_const.mul ((continuous_opQuadForm Sg).comp hy2))))

private lemma subseq_effDomProd_of_bddSum {f : X → EReal} {g : Y → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    {u : ℕ → WithLp 2 (X × Y)} {zBar : WithLp 2 (X × Y)}
    (hu_lim : Tendsto u atTop (nhds zBar))
    (hu_dom : ∀ i, u i ∈ effDomProd f g)
    {M : ℝ} (hM : ∀ i, (f (u i).ofLp.1).toReal + (g (u i).ofLp.2).toReal ≤ M) :
    zBar ∈ effDomProd f g := by
  have hfx_lsc_lb : ∃ rx : ℝ, ∀ᶠ i in atTop, rx ≤ (f (u i).ofLp.1).toReal := by
    have hlt : (⊥ : EReal) < f zBar.ofLp.1 := lt_of_le_of_ne bot_le (hf.ne_bot _).symm
    obtain ⟨rx, _, hrx⟩ := EReal.exists_between_coe_real hlt
    have hop : IsOpen {x : X | (rx : EReal) < f x} :=
      (lowerSemicontinuous_iff_isOpen_preimage.mp hf.lowerSemicontinuous) rx
    have hev := (((WithLp.fstL 2 ℝ X Y).continuous.tendsto zBar).comp hu_lim).eventually
      (hop.mem_nhds hrx)
    refine ⟨rx, hev.mono fun i hi ↦ ?_⟩
    change (rx : EReal) < f (u i).ofLp.1 at hi
    rw [← EReal.coe_toReal (hu_dom i).1 (hf.ne_bot _), EReal.coe_lt_coe_iff] at hi
    exact hi.le
  have hgy_lsc_lb : ∃ ry : ℝ, ∀ᶠ i in atTop, ry ≤ (g (u i).ofLp.2).toReal := by
    have hlt : (⊥ : EReal) < g zBar.ofLp.2 := lt_of_le_of_ne bot_le (hg.ne_bot _).symm
    obtain ⟨ry, _, hry⟩ := EReal.exists_between_coe_real hlt
    have hop : IsOpen {y : Y | (ry : EReal) < g y} :=
      (lowerSemicontinuous_iff_isOpen_preimage.mp hg.lowerSemicontinuous) ry
    have hev := (((WithLp.sndL 2 ℝ X Y).continuous.tendsto zBar).comp hu_lim).eventually
      (hop.mem_nhds hry)
    refine ⟨ry, hev.mono fun i hi ↦ ?_⟩
    change (ry : EReal) < g (u i).ofLp.2 at hi
    rw [← EReal.coe_toReal (hu_dom i).2 (hg.ne_bot _), EReal.coe_lt_coe_iff] at hi
    exact hi.le
  obtain ⟨rx, hrx_ev⟩ := hfx_lsc_lb
  obtain ⟨ry, hry_ev⟩ := hgy_lsc_lb
  have hzBar_x_top : f zBar.ofLp.1 ≠ ⊤ := by
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hry_ev
    have hB_le : ∀ i, (f (u i).ofLp.1).toReal ≤
        max (M - ry) (Finset.sup' (Finset.range (N₁ + 1))
          ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
          (fun j ↦ (f (u j).ofLp.1).toReal)) := by
      intro i
      by_cases hi : i < N₁
      · exact (Finset.le_sup' (fun j ↦ (f (u j).ofLp.1).toReal)
          (Finset.mem_range.mpr (Nat.lt_succ_of_lt hi))).trans (le_max_right _ _)
      · have hle_i : (f (u i).ofLp.1).toReal ≤ M - ry := by
          linarith only [hM i, hN₁ i (not_lt.mp hi)]
        exact hle_i.trans (le_max_left _ _)
    exact (lowerSemicontinuous_toReal_le_of_bddAbove hf.ne_bot hf.lowerSemicontinuous
      (((WithLp.fstL 2 ℝ X Y).continuous.tendsto zBar).comp hu_lim)
      (fun i ↦ (hu_dom i).1) hB_le).1
  have hzBar_y_top : g zBar.ofLp.2 ≠ ⊤ := by
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hrx_ev
    have hB_le : ∀ i, (g (u i).ofLp.2).toReal ≤
        max (M - rx) (Finset.sup' (Finset.range (N₁ + 1))
          ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
          (fun j ↦ (g (u j).ofLp.2).toReal)) := by
      intro i
      by_cases hi : i < N₁
      · exact (Finset.le_sup' (fun j ↦ (g (u j).ofLp.2).toReal)
          (Finset.mem_range.mpr (Nat.lt_succ_of_lt hi))).trans (le_max_right _ _)
      · have hle_i : (g (u i).ofLp.2).toReal ≤ M - rx := by
          linarith only [hM i, hN₁ i (not_lt.mp hi)]
        exact hle_i.trans (le_max_left _ _)
    exact (lowerSemicontinuous_toReal_le_of_bddAbove hg.ne_bot hg.lowerSemicontinuous
      (((WithLp.sndL 2 ℝ X Y).continuous.tendsto zBar).comp hu_lim)
      (fun i ↦ (hu_dom i).2) hB_le).1
  exact ⟨hzBar_x_top, hzBar_y_top⟩

private lemma bddAbove_of_tendsto_remainder {f : X → EReal} {g : Y → EReal}
    {Sf : X →L[ℝ] X} {Sg : Y →L[ℝ] Y} {S : X →L[ℝ] X} {T : Y →L[ℝ] Y} {σ : ℝ}
    (hσ : 0 < σ) {u v gK : ℕ → WithLp 2 (X × Y)}
    {zStar : WithLp 2 (X × Y)} {R₀ : ℝ}
    (hR_lim : Tendsto (fun i ↦ mspACMRemainder Sf Sg S T σ zStar (u i) (v i) (gK i))
      atTop (nhds R₀))
    (hstep : ∀ i, σ * ((f (v i).ofLp.1).toReal + (g (v i).ofLp.2).toReal) ≤
      σ * ((f zStar.ofLp.1).toReal + (g zStar.ofLp.2).toReal) +
        mspACMRemainder Sf Sg S T σ zStar (u i) (v i) (gK i)) :
    ∃ M : ℝ, ∀ i : ℕ, (f (v i).ofLp.1).toReal + (g (v i).ofLp.2).toReal ≤ M := by
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hR_lim 1 zero_lt_one
  set B₀ : ℝ := max (|R₀| + 1)
    (Finset.sup' (Finset.range (N₀ + 1)) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
      (fun j ↦ |mspACMRemainder Sf Sg S T σ zStar (u j) (v j) (gK j)|))
  refine ⟨((f zStar.ofLp.1).toReal + (g zStar.ofLp.2).toReal) + B₀ / σ, fun i ↦ ?_⟩
  have hR_i : mspACMRemainder Sf Sg S T σ zStar (u i) (v i) (gK i) ≤ B₀ := by
    by_cases hi : i ≤ N₀
    · exact (le_abs_self _).trans <|
        (Finset.le_sup' (fun j ↦ |mspACMRemainder Sf Sg S T σ zStar (u j) (v j) (gK j)|)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans (le_max_right _ _)
    · have hd := hN₀ i (le_of_not_ge hi)
      rw [Real.dist_eq] at hd
      have h1 : |mspACMRemainder Sf Sg S T σ zStar (u i) (v i) (gK i)| ≤ |R₀| + 1 := by
        linarith only [(abs_sub_abs_le_abs_sub _ _).trans hd.le]
      exact (le_abs_self _).trans (h1.trans (le_max_left _ _))
  have hle := hstep i
  rw [← mul_le_mul_iff_of_pos_left hσ]
  calc σ * ((f (v i).ofLp.1).toReal + (g (v i).ofLp.2).toReal)
      ≤ σ * ((f zStar.ofLp.1).toReal + (g zStar.ofLp.2).toReal) + B₀ := by
        linarith only [hle, hR_i]
    _ = σ * (((f zStar.ofLp.1).toReal + (g zStar.ofLp.2).toReal) + B₀ / σ) := by
        field_simp [hσ.ne']

end RemainderHelpers

section FiniteDimDescent
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

private lemma isProper_of_inGamma0 {E : Type*} [AddCommMonoid E] [SMul ℝ E] [TopologicalSpace E]
    {φ : E → EReal} (hφ : VariationalAnalysis.InGamma0 φ) : TauCeti.IsProper φ :=
  TauCeti.isProper_iff.mpr ⟨hφ.ne_bot, hφ.exists_ne_top⟩

private lemma mspACMRemainder_eq_majorizedDiffK (K : WithLp 2 (X × Y) → ℝ)
    (Sf : X →L[ℝ] X) (Sg : Y →L[ℝ] Y) (S : X →L[ℝ] X) (T : Y →L[ℝ] Y)
    (σ : ℝ) (z zk zh : WithLp 2 (X × Y)) :
    mspACMRemainder Sf Sg S T σ z zk zh
        ((InnerProductSpace.toDual ℝ (WithLp 2 (X × Y))).symm (fderiv ℝ K zk)) =
      (1 / 2 : ℝ) * opQuadForm (MonotoneOperator.prodMetricOp S T) (z - zk) -
      (1 / 2 : ℝ) * opQuadForm (MonotoneOperator.prodMetricOp S T) (zh - zk) -
      (1 / 2 : ℝ) * opQuadForm
        (MonotoneOperator.prodMetricOp S T + σ • MonotoneOperator.prodMetricOp Sf Sg) (z - zh) +
      σ * (majorizedDiffK K Sf Sg z zk zk - majorizedDiffK K Sf Sg zh zk zk) := by
  have hdual (v : WithLp 2 (X × Y)) :
      ⟪(InnerProductSpace.toDual ℝ (WithLp 2 (X × Y))).symm (fderiv ℝ K zk), v⟫_ℝ =
        fderiv ℝ K zk v := by
    rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (E := WithLp 2 (X × Y)),
      LinearIsometryEquiv.apply_symm_apply]
  unfold mspACMRemainder
  simp only [hdual, majorizedDiffK_def, majorizedK_def, pderivX_apply,
    pderivY_apply, opQuadForm_apply, inlL2_apply, inrL2_apply]
  ring

private lemma mspACMRemainder_self_eq (K : WithLp 2 (X × Y) → ℝ)
    (Sf : X →L[ℝ] X) (Sg : Y →L[ℝ] Y) (S : X →L[ℝ] X) (T : Y →L[ℝ] Y)
    (σ : ℝ) (z zBar : WithLp 2 (X × Y)) :
    mspACMRemainder Sf Sg S T σ z zBar zBar
        ((InnerProductSpace.toDual ℝ (WithLp 2 (X × Y))).symm (fderiv ℝ K zBar)) =
      σ * (pderivX K zBar (z.ofLp.1 - zBar.ofLp.1) -
        pderivY K zBar (z.ofLp.2 - zBar.ofLp.2)) := by
  have hdual (v : WithLp 2 (X × Y)) :
      ⟪(InnerProductSpace.toDual ℝ (WithLp 2 (X × Y))).symm (fderiv ℝ K zBar), v⟫_ℝ =
        fderiv ℝ K zBar v := by
    rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (E := WithLp 2 (X × Y)),
      LinearIsometryEquiv.apply_symm_apply]
  unfold mspACMRemainder
  simp only [hdual, pderivX_apply, pderivY_apply, opQuadForm_apply,
    MonotoneOperator.prodMetricOp_apply, WithLp.prod_inner_apply, WithLp.ofLp_sub, Prod.fst_sub,
    Prod.snd_sub, smul_apply, WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, real_inner_smul_left,
    inlL2_apply, inrL2_apply, add_apply, inner_add_left, sub_self, map_zero, inner_zero_right]
  ring

private lemma subseq_saddle_obj_le {f : X → EReal} {g : Y → EReal}
    {K : WithLp 2 (X × Y) → ℝ} {Sf : X →L[ℝ] X} {Sg : Y →L[ℝ] Y}
    {S : X →L[ℝ] X} {T : Y →L[ℝ] Y} {σ : ℝ}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (hσ : 0 < σ)
    {u v gK : ℕ → WithLp 2 (X × Y)}
    {z zBar : WithLp 2 (X × Y)}
    (hv_lim : Tendsto v atTop (nhds zBar))
    (hv_dom : ∀ i, v i ∈ effDomProd f g)
    (hzBar_dom : zBar ∈ effDomProd f g)
    (hRz_lim : Tendsto (fun i ↦ mspACMRemainder Sf Sg S T σ z (u i) (v i) (gK i))
      atTop (nhds (mspACMRemainder Sf Sg S T σ z zBar zBar
        ((InnerProductSpace.toDual ℝ (WithLp 2 (X × Y))).symm (fderiv ℝ K zBar)))))
    (hstep : ∀ i, σ * ((f (v i).ofLp.1).toReal + (g (v i).ofLp.2).toReal) ≤
      σ * ((f z.ofLp.1).toReal + (g z.ofLp.2).toReal) +
        mspACMRemainder Sf Sg S T σ z (u i) (v i) (gK i)) :
    (f zBar.ofLp.1).toReal + (g zBar.ofLp.2).toReal ≤
      (f z.ofLp.1).toReal + (g z.ofLp.2).toReal +
        pderivX K zBar (z.ofLp.1 - zBar.ofLp.1) - pderivY K zBar (z.ofLp.2 - zBar.ofLp.2) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev_R := hRz_lim.eventually (Metric.ball_mem_nhds _ (mul_pos hσ (half_pos hε)))
  have hev_fx : ∀ᶠ i in atTop, (f zBar.ofLp.1).toReal - ε / 4 < (f (v i).ofLp.1).toReal := by
    have hlt : (((f zBar.ofLp.1).toReal - ε / 4 : ℝ) : EReal) < f zBar.ofLp.1 := by
      conv_rhs => rw [← EReal.coe_toReal hzBar_dom.1 (hf.ne_bot _)]
      rw [EReal.coe_lt_coe_iff]; linarith only [hε]
    have hop : IsOpen {x : X | (((f zBar.ofLp.1).toReal - ε / 4 : ℝ) : EReal) < f x} :=
      (lowerSemicontinuous_iff_isOpen_preimage.mp hf.lowerSemicontinuous) _
    refine ((((WithLp.fstL 2 ℝ X Y).continuous.tendsto zBar).comp hv_lim).eventually
      (hop.mem_nhds hlt)).mono fun i hi ↦ ?_
    change (((f zBar.ofLp.1).toReal - ε / 4 : ℝ) : EReal) < f (v i).ofLp.1 at hi
    rw [← EReal.coe_toReal (hv_dom i).1 (hf.ne_bot _), EReal.coe_lt_coe_iff] at hi
    exact hi
  have hev_gy : ∀ᶠ i in atTop, (g zBar.ofLp.2).toReal - ε / 4 < (g (v i).ofLp.2).toReal := by
    have hlt : (((g zBar.ofLp.2).toReal - ε / 4 : ℝ) : EReal) < g zBar.ofLp.2 := by
      conv_rhs => rw [← EReal.coe_toReal hzBar_dom.2 (hg.ne_bot _)]
      rw [EReal.coe_lt_coe_iff]; linarith only [hε]
    have hop : IsOpen {y : Y | (((g zBar.ofLp.2).toReal - ε / 4 : ℝ) : EReal) < g y} :=
      (lowerSemicontinuous_iff_isOpen_preimage.mp hg.lowerSemicontinuous) _
    refine ((((WithLp.sndL 2 ℝ X Y).continuous.tendsto zBar).comp hv_lim).eventually
      (hop.mem_nhds hlt)).mono fun i hi ↦ ?_
    change (((g zBar.ofLp.2).toReal - ε / 4 : ℝ) : EReal) < g (v i).ofLp.2 at hi
    rw [← EReal.coe_toReal (hv_dom i).2 (hg.ne_bot _), EReal.coe_lt_coe_iff] at hi
    exact hi
  obtain ⟨i, hi_R, hi_fx, hi_gy⟩ := (hev_R.and (hev_fx.and hev_gy)).exists
  have hle := hstep i
  rw [Real.dist_eq] at hi_R
  have hR_le : mspACMRemainder Sf Sg S T σ z (u i) (v i) (gK i) ≤
      mspACMRemainder Sf Sg S T σ z zBar zBar
        ((InnerProductSpace.toDual ℝ (WithLp 2 (X × Y))).symm (fderiv ℝ K zBar)) +
        σ * (ε / 2) := by
    linarith only [(le_abs_self _).trans hi_R.le]
  rw [mspACMRemainder_self_eq] at hR_le
  have hmul_le : σ * ((f zBar.ofLp.1).toReal + (g zBar.ofLp.2).toReal) ≤
      σ * ((f z.ofLp.1).toReal + (g z.ofLp.2).toReal +
        pderivX K zBar (z.ofLp.1 - zBar.ofLp.1) - pderivY K zBar (z.ofLp.2 - zBar.ofLp.2) + ε) := by
    have h1 : σ * ((f zBar.ofLp.1).toReal + (g zBar.ofLp.2).toReal - ε / 2) ≤
        σ * ((f (v i).ofLp.1).toReal + (g (v i).ofLp.2).toReal) :=
      mul_le_mul_of_nonneg_left (by linarith only [hi_fx, hi_gy]) hσ.le
    linarith only [h1, hle, hR_le]
  exact (mul_le_mul_iff_of_pos_left hσ).mp hmul_le

private lemma halfStep_obj_le_remainder {f : X → EReal} {g : Y → EReal}
    {K : WithLp 2 (X × Y) → ℝ} {Sf : X →L[ℝ] X} {Sg : Y →L[ℝ] Y}
    {S : X →L[ℝ] X} {T : Y →L[ℝ] Y} {σ : ℝ}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (hSf : Sf.IsPositive) (hSg : Sg.IsPositive)
    (hST : IsSemiProximalPair Sf Sg S T) (hσ : 0 < σ)
    (z0 : WithLp 2 (X × Y)) (k : ℕ) {z : WithLp 2 (X × Y)} (hz : z ∈ effDomProd f g) :
    σ * ((f (mspACMHalfIter f g K Sf Sg σ S T z0 k).ofLp.1).toReal +
        (g (mspACMHalfIter f g K Sf Sg σ S T z0 k).ofLp.2).toReal) ≤
      σ * ((f z.ofLp.1).toReal + (g z.ofLp.2).toReal) +
        mspACMRemainder Sf Sg S T σ z (mspACMIter f g K Sf Sg σ S T z0 k)
          (mspACMHalfIter f g K Sf Sg σ S T z0 k)
          ((InnerProductSpace.toDual ℝ (WithLp 2 (X × Y))).symm
            (fderiv ℝ K (mspACMIter f g K Sf Sg σ S T z0 k))) := by
  have hd := mspACM_halfStep_descent hf hg hSf hSg (K := K) hST hσ z0 k hz
  dsimp only at hd
  rw [majorizedDiffL_eq_majorizedDiffK_add, majorizedDiffL_eq_majorizedDiffK_add] at hd
  rw [mspACMRemainder_eq_majorizedDiffK]
  linarith only [hd]

private lemma mem_effDomProd_of_tendsto_subseq {f : X → EReal} {g : Y → EReal}
    {O : Set (WithLp 2 (X × Y))} {K : WithLp 2 (X × Y) → ℝ} {Sf : X →L[ℝ] X} {Sg : Y →L[ℝ] Y}
    {S : X →L[ℝ] X} {T : Y →L[ℝ] Y} {η₀ σ : ℝ}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (hK : IsMajorizedConvexConcaveOn f g O K Sf Sg) (hLip : HasLipschitzFDerivOn f g O K η₀)
    (hσ : 0 < σ) (hST : IsSemiProximalPair Sf Sg S T)
    {zStar z0 zBar : WithLp 2 (X × Y)} (hzStar : zStar ∈ saddlePointSet f g K)
    (hz0 : z0 ∈ effDomProd f g) {φ : ℕ → ℕ}
    (hφ_lim : Tendsto (fun i ↦ mspACMIter f g K Sf Sg σ S T z0 (φ i)) atTop (nhds zBar))
    (hzh_lim : Tendsto (fun i ↦ mspACMHalfIter f g K Sf Sg σ S T z0 (φ i)) atTop (nhds zBar)) :
    zBar ∈ effDomProd f g := by
  let toDual := InnerProductSpace.toDual ℝ (WithLp 2 (X × Y))
  have hcauchy_g : CauchySeq
      (fun i ↦ toDual.symm (fderiv ℝ K (mspACMIter f g K Sf Sg σ S T z0 (φ i)))) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp hφ_lim.cauchySeq) (ε / η₀) (div_pos hε hLip.pos)
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    rw [dist_eq_norm, ← map_sub, LinearIsometryEquiv.norm_map]
    have hzi := hLip.effDomProd_subset
      (mspACMIter_mem_effDomProd hf hg hK.isPositive_left hK.isPositive_right
        (K := K) hST hσ hz0 (φ i))
    have hzj := hLip.effDomProd_subset
      (mspACMIter_mem_effDomProd hf hg hK.isPositive_left hK.isPositive_right
        (K := K) hST hσ hz0 (φ j))
    have hdist : ‖mspACMIter f g K Sf Sg σ S T z0 (φ i) -
        mspACMIter f g K Sf Sg σ S T z0 (φ j)‖ < ε / η₀ := by
      rw [← dist_eq_norm]; exact hN i hi j hj
    exact (hLip.norm_fderiv_sub_le hzi hzj).trans_lt
      ((mul_lt_mul_of_pos_left hdist hLip.pos).trans_eq (mul_div_cancel₀ _ hLip.pos.ne'))
  obtain ⟨g₀, hg₀⟩ := cauchySeq_tendsto_of_complete hcauchy_g
  have hzStar_dom := mem_effDomProd_of_mem_saddlePointSet
    (isProper_of_inGamma0 hf) (isProper_of_inGamma0 hg) hzStar
  have hR_tendsto : Tendsto (fun i ↦ mspACMRemainder Sf Sg S T σ zStar
      (mspACMIter f g K Sf Sg σ S T z0 (φ i)) (mspACMHalfIter f g K Sf Sg σ S T z0 (φ i))
      (toDual.symm (fderiv ℝ K (mspACMIter f g K Sf Sg σ S T z0 (φ i))))) atTop
      (nhds (mspACMRemainder Sf Sg S T σ zStar zBar zBar g₀)) :=
    ((continuous_mspACMRemainder Sf Sg S T σ zStar).tendsto ((zBar, zBar), g₀)).comp
      ((hφ_lim.prodMk_nhds hzh_lim).prodMk_nhds hg₀)
  obtain ⟨M, hM⟩ := bddAbove_of_tendsto_remainder hσ hR_tendsto
    (fun i ↦ halfStep_obj_le_remainder hf hg hK.isPositive_left hK.isPositive_right
      hST hσ z0 (φ i) hzStar_dom)
  exact subseq_effDomProd_of_bddSum hf hg hzh_lim
    (fun i ↦ mspACMHalfIter_mem_effDomProd hf hg hK.isPositive_left hK.isPositive_right
      (K := K) hST hσ z0 (φ i)) hM

private lemma tendsto_norm_zero_of_summable_opQuadForm {M : WithLp 2 (X × Y) →L[ℝ] WithLp 2 (X × Y)}
    (hM : IsPosDefOp M) {u : ℕ → WithLp 2 (X × Y)}
    (hsum : Summable (fun k ↦ opQuadForm M (u k))) :
    Tendsto (fun k ↦ ‖u k‖) atTop (nhds 0) := by
  obtain ⟨c, hc, hle⟩ := (isPosDefOp_iff_exists_pos_le.mp hM).2
  have h0 : Tendsto (fun k ↦ opQuadForm M (u k)) atTop (nhds 0) := hsum.tendsto_atTop_zero
  have hsq0 : Tendsto (fun k ↦ ‖u k‖ ^ 2) atTop (nhds 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _)
      (fun k ↦ (le_div_iff₀' hc).mpr (hle (u k)))
      (by simpa using h0.div_const c)
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq0
  simp only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at hsqrt
  exact hsqrt

/-- Corrector-predictor difference `‖z^{k+1} - z^{k+1/2}‖` converges to `0`. -/
theorem tendsto_norm_mspACMIter_succ_sub_half {f : X → EReal} {g : Y → EReal}
    {O : Set (WithLp 2 (X × Y))} {K : WithLp 2 (X × Y) → ℝ} {Sf : X →L[ℝ] X} {Sg : Y →L[ℝ] Y}
    {S : X →L[ℝ] X} {T : Y →L[ℝ] Y} {η₀ σ : ℝ}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (hK : IsMajorizedConvexConcaveOn f g O K Sf Sg) (hLip : HasLipschitzFDerivOn f g O K η₀)
    (hσ : 0 < σ) (hparam : IsGlobalConvergenceParam Sf Sg S T η₀ σ)
    {zStar z0 : WithLp 2 (X × Y)} (hzStar : zStar ∈ saddlePointSet f g K)
    (htight : ∀ z ∈ effDomProd f g, 0 ≤ -majorizedDiffL f g K Sf Sg zStar z z)
    (hz0 : z0 ∈ effDomProd f g) :
    Tendsto (fun k ↦ ‖mspACMIter f g K Sf Sg σ S T z0 (k + 1) -
      mspACMHalfIter f g K Sf Sg σ S T z0 k‖) atTop (nhds 0) := by
  have hG := hparam.isPosDefOp_lyapunovG hLip.pos hσ
  have hN := hparam.isPosDefOp_lyapunovN hK.isPositive_left hK.isPositive_right hσ
  have hH := hparam.isPosDefOp_lyapunovH
  refine tendsto_norm_zero_of_summable_opQuadForm hN
    (summable_of_sum_range_le (c := opQuadForm (lyapunovG Sf Sg S T σ) (z0 - zStar))
      (fun k ↦ hN.opQuadForm_nonneg _) fun N ↦ ?_)
  have hsum := opQuadForm_lyapunovG_sum_le hf hg hK hLip hσ hparam hzStar htight hz0 N
  calc ∑ k ∈ Finset.range N, opQuadForm (lyapunovN Sf Sg S T η₀ σ)
        (mspACMIter f g K Sf Sg σ S T z0 (k + 1) - mspACMHalfIter f g K Sf Sg σ S T z0 k)
      ≤ ∑ k ∈ Finset.range N,
          (opQuadForm (lyapunovN Sf Sg S T η₀ σ)
              (mspACMIter f g K Sf Sg σ S T z0 (k + 1) -
                mspACMHalfIter f g K Sf Sg σ S T z0 k) +
            opQuadForm (lyapunovH Sf Sg S T η₀ σ)
              (mspACMHalfIter f g K Sf Sg σ S T z0 k -
                mspACMIter f g K Sf Sg σ S T z0 k)) :=
        Finset.sum_le_sum fun k _ ↦ le_add_of_nonneg_right (hH.opQuadForm_nonneg _)
    _ ≤ opQuadForm (lyapunovG Sf Sg S T σ) (z0 - zStar) := by
        linarith [hG.opQuadForm_nonneg (mspACMIter f g K Sf Sg σ S T z0 N - zStar)]

/-- Predictor-iterate difference `‖z^{k+1/2} - z^k‖` converges to `0`. -/
theorem tendsto_norm_mspACMHalfIter_sub {f : X → EReal} {g : Y → EReal}
    {O : Set (WithLp 2 (X × Y))} {K : WithLp 2 (X × Y) → ℝ} {Sf : X →L[ℝ] X} {Sg : Y →L[ℝ] Y}
    {S : X →L[ℝ] X} {T : Y →L[ℝ] Y} {η₀ σ : ℝ}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (hK : IsMajorizedConvexConcaveOn f g O K Sf Sg) (hLip : HasLipschitzFDerivOn f g O K η₀)
    (hσ : 0 < σ) (hparam : IsGlobalConvergenceParam Sf Sg S T η₀ σ)
    {zStar z0 : WithLp 2 (X × Y)} (hzStar : zStar ∈ saddlePointSet f g K)
    (htight : ∀ z ∈ effDomProd f g, 0 ≤ -majorizedDiffL f g K Sf Sg zStar z z)
    (hz0 : z0 ∈ effDomProd f g) :
    Tendsto (fun k ↦ ‖mspACMHalfIter f g K Sf Sg σ S T z0 k -
      mspACMIter f g K Sf Sg σ S T z0 k‖) atTop (nhds 0) := by
  have hG := hparam.isPosDefOp_lyapunovG hLip.pos hσ
  have hN := hparam.isPosDefOp_lyapunovN hK.isPositive_left hK.isPositive_right hσ
  have hH := hparam.isPosDefOp_lyapunovH
  refine tendsto_norm_zero_of_summable_opQuadForm hH
    (summable_of_sum_range_le (c := opQuadForm (lyapunovG Sf Sg S T σ) (z0 - zStar))
      (fun k ↦ hH.opQuadForm_nonneg _) fun N ↦ ?_)
  have hsum := opQuadForm_lyapunovG_sum_le hf hg hK hLip hσ hparam hzStar htight hz0 N
  calc ∑ k ∈ Finset.range N, opQuadForm (lyapunovH Sf Sg S T η₀ σ)
        (mspACMHalfIter f g K Sf Sg σ S T z0 k - mspACMIter f g K Sf Sg σ S T z0 k)
      ≤ ∑ k ∈ Finset.range N,
          (opQuadForm (lyapunovN Sf Sg S T η₀ σ)
              (mspACMIter f g K Sf Sg σ S T z0 (k + 1) -
                mspACMHalfIter f g K Sf Sg σ S T z0 k) +
            opQuadForm (lyapunovH Sf Sg S T η₀ σ)
              (mspACMHalfIter f g K Sf Sg σ S T z0 k -
                mspACMIter f g K Sf Sg σ S T z0 k)) :=
        Finset.sum_le_sum fun k _ ↦ le_add_of_nonneg_left (hN.opQuadForm_nonneg _)
    _ ≤ opQuadForm (lyapunovG Sf Sg S T σ) (z0 - zStar) := by
        linarith [hG.opQuadForm_nonneg (mspACMIter f g K Sf Sg σ S T z0 N - zStar)]

/-- Successive iterate difference `‖z^{k+1} - z^k‖` converges to `0` (`\label{a10}`). -/
theorem tendsto_norm_mspACMIter_succ_sub {f : X → EReal} {g : Y → EReal}
    {O : Set (WithLp 2 (X × Y))} {K : WithLp 2 (X × Y) → ℝ} {Sf : X →L[ℝ] X} {Sg : Y →L[ℝ] Y}
    {S : X →L[ℝ] X} {T : Y →L[ℝ] Y} {η₀ σ : ℝ}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (hK : IsMajorizedConvexConcaveOn f g O K Sf Sg) (hLip : HasLipschitzFDerivOn f g O K η₀)
    (hσ : 0 < σ) (hparam : IsGlobalConvergenceParam Sf Sg S T η₀ σ)
    {zStar z0 : WithLp 2 (X × Y)} (hzStar : zStar ∈ saddlePointSet f g K)
    (htight : ∀ z ∈ effDomProd f g, 0 ≤ -majorizedDiffL f g K Sf Sg zStar z z)
    (hz0 : z0 ∈ effDomProd f g) :
    Tendsto (fun k ↦ ‖mspACMIter f g K Sf Sg σ S T z0 (k + 1) -
      mspACMIter f g K Sf Sg σ S T z0 k‖) atTop (nhds 0) := by
  have h1 := tendsto_norm_mspACMIter_succ_sub_half hf hg hK hLip hσ hparam hzStar htight hz0
  have h2 := tendsto_norm_mspACMHalfIter_sub hf hg hK hLip hσ hparam hzStar htight hz0
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (by simpa using h1.add h2)
  calc ‖mspACMIter f g K Sf Sg σ S T z0 (k + 1) - mspACMIter f g K Sf Sg σ S T z0 k‖
      = ‖(mspACMIter f g K Sf Sg σ S T z0 (k + 1) - mspACMHalfIter f g K Sf Sg σ S T z0 k) +
          (mspACMHalfIter f g K Sf Sg σ S T z0 k - mspACMIter f g K Sf Sg σ S T z0 k)‖ := by
        abel_nf
    _ ≤ _ := norm_add_le _ _

/-- Every cluster point of `mspACMIter` belongs to `saddlePointSet f g K` (`\label{eq:b5}`,
`\label{eq:b6}`) under tight majorization. -/
theorem mem_saddlePointSet_of_tendsto_subseq {f : X → EReal} {g : Y → EReal}
    {O : Set (WithLp 2 (X × Y))} {K : WithLp 2 (X × Y) → ℝ} {Sf : X →L[ℝ] X} {Sg : Y →L[ℝ] Y}
    {S : X →L[ℝ] X} {T : Y →L[ℝ] Y} {η₀ σ : ℝ}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (hK : IsMajorizedConvexConcaveOn f g O K Sf Sg) (hLip : HasLipschitzFDerivOn f g O K η₀)
    (hσ : 0 < σ) (hparam : IsGlobalConvergenceParam Sf Sg S T η₀ σ)
    {zStar z0 zBar : WithLp 2 (X × Y)} (hzStar : zStar ∈ saddlePointSet f g K)
    (htight : ∀ z ∈ effDomProd f g, 0 ≤ -majorizedDiffL f g K Sf Sg zStar z z)
    (hz0 : z0 ∈ effDomProd f g) {φ : ℕ → ℕ} (hφ_top : Tendsto φ atTop atTop)
    (hφ_lim : Tendsto (fun i ↦ mspACMIter f g K Sf Sg σ S T z0 (φ i)) atTop (nhds zBar)) :
    zBar ∈ saddlePointSet f g K := by
  have hST := hparam.isSemiProximalPair hK.isPositive_left hK.isPositive_right hLip.pos hσ
  have hdiff_sub : Tendsto (fun i ↦ mspACMHalfIter f g K Sf Sg σ S T z0 (φ i) -
      mspACMIter f g K Sf Sg σ S T z0 (φ i)) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      ((tendsto_norm_mspACMHalfIter_sub hf hg hK hLip hσ hparam hzStar htight hz0).comp hφ_top)
  have hzh_lim : Tendsto (fun i ↦ mspACMHalfIter f g K Sf Sg σ S T z0 (φ i)) atTop (nhds zBar) := by
    have hsum := hφ_lim.add hdiff_sub
    rw [add_zero] at hsum
    exact hsum.congr fun i ↦ add_sub_cancel _ _
  have hzBar_dom : zBar ∈ effDomProd f g :=
    mem_effDomProd_of_tendsto_subseq hf hg hK hLip hσ hST hzStar hz0 hφ_lim hzh_lim
  let toDual := InnerProductSpace.toDual ℝ (WithLp 2 (X × Y))
  have hfd_zBar : Tendsto
      (fun i ↦ toDual.symm (fderiv ℝ K (mspACMIter f g K Sf Sg σ S T z0 (φ i)))) atTop
      (nhds (toDual.symm (fderiv ℝ K zBar))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hφ_lim (ε / η₀) (div_pos hε hLip.pos)
    refine ⟨N₂, fun i hi ↦ ?_⟩
    rw [dist_eq_norm, ← map_sub, LinearIsometryEquiv.norm_map]
    have hzi := hLip.effDomProd_subset
      (mspACMIter_mem_effDomProd hf hg hK.isPositive_left hK.isPositive_right
        (K := K) hST hσ hz0 (φ i))
    have hdist : ‖mspACMIter f g K Sf Sg σ S T z0 (φ i) - zBar‖ < ε / η₀ := by
      rw [← dist_eq_norm]; exact hN₂ i hi
    exact (hLip.norm_fderiv_sub_le hzi (hLip.effDomProd_subset hzBar_dom)).trans_lt
      ((mul_lt_mul_of_pos_left hdist hLip.pos).trans_eq (mul_div_cancel₀ _ hLip.pos.ne'))
  rw [mem_saddlePointSet_iff_couplingDiffL_nonneg
    (isProper_of_inGamma0 hf) (isProper_of_inGamma0 hg)]
  refine ⟨hzBar_dom, fun z hz ↦ ?_⟩
  have hRz_lim : Tendsto (fun i ↦ mspACMRemainder Sf Sg S T σ z
      (mspACMIter f g K Sf Sg σ S T z0 (φ i)) (mspACMHalfIter f g K Sf Sg σ S T z0 (φ i))
      (toDual.symm (fderiv ℝ K (mspACMIter f g K Sf Sg σ S T z0 (φ i))))) atTop
      (nhds (mspACMRemainder Sf Sg S T σ z zBar zBar (toDual.symm (fderiv ℝ K zBar)))) :=
    ((continuous_mspACMRemainder Sf Sg S T σ z).tendsto
      ((zBar, zBar), toDual.symm (fderiv ℝ K zBar))).comp
        ((hφ_lim.prodMk_nhds hzh_lim).prodMk_nhds hfd_zBar)
  have hb6 := subseq_saddle_obj_le hf hg hσ hzh_lim
    (fun i ↦ mspACMHalfIter_mem_effDomProd hf hg hK.isPositive_left hK.isPositive_right
      (K := K) hST hσ z0 (φ i)) hzBar_dom hRz_lim
    (fun i ↦ halfStep_obj_le_remainder hf hg hK.isPositive_left hK.isPositive_right
      hST hσ z0 (φ i) hz)
  have htan := sub_le_twistedFDeriv_of_isMajorizedConvexConcaveOn
    hK hf.convex_epigraph hg.convex_epigraph hzBar_dom hz
  rw [twistedFDeriv_apply] at htan
  simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub] at htan
  have hdx : pderivX K zBar (zBar.ofLp.1 - z.ofLp.1) =
      -pderivX K zBar (z.ofLp.1 - zBar.ofLp.1) := by
    rw [← map_neg, neg_sub]
  have hdy : pderivY K zBar (zBar.ofLp.2 - z.ofLp.2) =
      -pderivY K zBar (z.ofLp.2 - zBar.ofLp.2) := by
    rw [← map_neg, neg_sub]
  rw [hdx, hdy] at htan
  calc (0 : ℝ)
      ≤ ((f z.ofLp.1).toReal + (g z.ofLp.2).toReal +
          pderivX K zBar (z.ofLp.1 - zBar.ofLp.1) - pderivY K zBar (z.ofLp.2 - zBar.ofLp.2) -
          ((f zBar.ofLp.1).toReal + (g zBar.ofLp.2).toReal)) +
        ((-pderivX K zBar (z.ofLp.1 - zBar.ofLp.1) - -pderivY K zBar (z.ofLp.2 - zBar.ofLp.2)) -
          (K (WithLp.toLp 2 (zBar.ofLp.1, z.ofLp.2)) -
            K (WithLp.toLp 2 (z.ofLp.1, zBar.ofLp.2)))) :=
        add_nonneg (sub_nonneg.mpr hb6) (sub_nonneg.mpr htan)
    _ = couplingDiffL f g K z zBar := by simp only [couplingDiffL_def]; ring

end FiniteDimDescent

end Papers.arxiv_2012_11502

end
