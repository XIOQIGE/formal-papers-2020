module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Richardson, Joseph Y Halpern,
   "Probabilistic Dependency Graphs", arXiv:2012.10800 (v1), https://arxiv.org/abs/2012.10800v1.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_10800.FactorGraphDefs

import PaperLib.InformationTheory.Entropy.Shannon
import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Semantic Equivalence Between PDGs and Weighted Factor Graphs

This module formalizes the score decomposition for proportional edge weights and the semantic
equivalence theorems (Theorems 4.2, 4.3, 4.4, Corollary 4.4.1, and Theorem 4.5) relating
Probabilistic Dependency Graphs (PDGs) and (weighted) factor graphs under standard Lean axioms,
corresponding to Subsections 4.2 and 4.3 and the Appendix proofs of Oliver Richardson and Joseph Y.
Halpern, *Probabilistic Dependency Graphs* (`arXiv:2012.10800v1`).

## Main declarations

- `Papers.arxiv_2012_10800.pdgToWFG_score_eq_mul_gibbsFreeEnergy`,
  `pdgToWFG_optimalDists_eq_singleton`: Theorem 4.5, showing that for $\beta = \gamma\mathbf{v}$,
  $[\![(\mathcal{N}, \mathbf{v}, \gamma\mathbf{v})]\!]_\gamma(\mu) =
  \gamma\,\mathrm{GFE}_{(\Phi_{\mathcal{N}}, \mathbf{v})}(\mu)$ and
  $[\![(\mathcal{N}, \mathbf{v}, \gamma\mathbf{v})]\!]_\gamma^* =
  \{\Pr_{(\Phi_{\mathcal{N}}, \mathbf{v})}\}$.
- `pdgToFG_optimalDists_one_eq_singleton`: Theorem 4.3, showing $[\![\mathcal{N}]\!]_1^* =
  \{\Pr_{\Phi_{\mathcal{N}}}\}$.
- `Papers.arxiv_2012_10800.wfgLiftWorld`, `Papers.arxiv_2012_10800.wfgRestrictWorld`,
  `Papers.arxiv_2012_10800.wfgLiftPMF`: deterministic world lift and restriction between
  variables $\mathcal{X}$ and the factor-junction space
  $\mathcal{X} \oplus \{1\} \oplus \mathcal{J}$.
- `Papers.arxiv_2012_10800.wfgToNonnegPDG_score_eq_top_of_not_deterministic`,
  `Papers.arxiv_2012_10800.wfgToNonnegPDG_gibbsFreeEnergy_eq`,
  `wfgToNonnegPDG_optimalDists_eq_singleton`: Theorem 4.4, proving the free-energy identity
  $\mathrm{GFE}_\Psi(\mu) = \frac{1}{\gamma}[\![\mathcal{M}_{\Psi,\gamma}]\!]_\gamma
  (\mu_{\mathrm{lift}}) - \sum_J \theta_J \log Z_J$ and
  $[\![\mathcal{M}_{\Psi, \gamma}]\!]_\gamma^* = \{\mathrm{lift}(\Pr_\Psi)\}$.
- `Papers.arxiv_2012_10800.wfgToNonnegPDG_one_optimalDists_eq_singleton`,
  `Papers.arxiv_2012_10800.wfgToPDG_one_optimalDists_eq_singleton`,
  `Papers.arxiv_2012_10800.fgToUnweightedPDG_optimalDists_one_eq_singleton`: Corollary 4.4.1
  and Theorem 4.2.

## Source correspondence

In `pdg-arXiv-stripped.tex` (`arXiv:2012.10800v1`):
- Subsection 4.2 (, lines 1266–1308) and Appendix (lines 2163–2205):
  `fgToUnweightedPDG_optimalDists_one_eq_singleton` (Theorem 4.2, ),
  `pdgToFG_optimalDists_one_eq_singleton` (Theorem 4.3, ).
- Subsection 4.3 (, lines 1390–1458) and Appendix (lines 2207–2271):
  `wfgToNonnegPDG_gibbsFreeEnergy_eq` and `wfgToNonnegPDG_optimalDists_eq_singleton` (Theorem 4.4,
  ), `wfgToNonnegPDG_one_optimalDists_eq_singleton` and
  `wfgToPDG_one_optimalDists_eq_singleton` (Corollary 4.4.1), and
  `pdgToWFG_score_eq_mul_gibbsFreeEnergy` / `pdgToWFG_optimalDists_eq_singleton` (Theorem 4.5,
  ).

## Formalization notes

See `## Formalization Notes` in `Papers/arxiv_2012_10800/README.md` for positivity hypotheses
$Z_\Phi > 0$, $Z_\Psi > 0$, and $Z_J > 0$ required for normalized factor-graph distributions.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2012_10800

open scoped Papers.arxiv_2012_10800

/-! ### 1. Score Decomposition for Proportional Edge Weights ($\beta_e = \gamma \alpha_e$) -/

section ScoreProportional

private lemma map_worldCoord_apply {N : Type*} {val : N → Type*} [Fintype (World val)]
    (μ : PMF (World val)) (X : N) [DecidableEq (val X)] (x : val X) :
    μ.map (worldCoord val X) x = ∑ w : World val, if x = w X then μ w else 0 := by
  rw [PMF.map_apply, tsum_fintype]
  exact Finset.sum_congr rfl fun w _ ↦ by by_cases h : x = w X <;> simp [h]

private lemma map_edgeProj_apply {N E : Type*} {val : N → Type*} [Fintype (World val)]
    (G : PDGMultigraph N E val) (μ : PMF (World val)) (e : E)
    [DecidableEq (val (G.src e))] [DecidableEq (val (G.tgt e))]
    (x : val (G.src e)) (y : val (G.tgt e)) :
    μ.map (G.edgeProj e) (x, y) =
      ∑ w : World val, if (x, y) = (w (G.src e), w (G.tgt e)) then μ w else 0 := by
  rw [PMF.map_apply, tsum_fintype]
  exact Finset.sum_congr rfl fun w _ ↦ by
    by_cases h : (x, y) = (w (G.src e), w (G.tgt e)) <;> simp [h]

private lemma edgeCondPMF_apply_mul {N E : Type*} {val : N → Type*} [Finite (World val)]
    (G : PDGMultigraph N E val) (μ : PMF (World val)) (e : E) (x : val (G.src e))
    (hx : μ.map (worldCoord val (G.src e)) x ≠ 0) (y : val (G.tgt e)) :
    μ.map (worldCoord val (G.src e)) x * edgeCondPMF G μ e x hx y =
      μ.map (G.edgeProj e) (x, y) := by
  classical
  let _ := Fintype.ofFinite (World val)
  rw [edgeCondPMF_def, PMF.map_apply (worldCoord val (G.tgt e)), tsum_fintype,
    map_edgeProj_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [PMF.fiberCond_apply, Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff]
  simp only [worldCoord_apply]
  by_cases hwx : w (G.src e) = x <;> by_cases hwy : w (G.tgt e) = y
  · simp only [hwx, hwy, ite_true]
    rw [mul_left_comm,
      ENNReal.mul_inv_cancel hx ((μ.map (worldCoord val (G.src e))).apply_ne_top x), mul_one]
  · simp only [hwx, Ne.symm hwy, ite_true, ite_false, Prod.mk.injEq, and_false, mul_zero]
  · simp only [hwx, Ne.symm hwx, hwy, ite_true, ite_false, Prod.mk.injEq, false_and, zero_mul,
      mul_zero]
  · simp only [hwx, Ne.symm hwx, Ne.symm hwy, ite_false, Prod.mk.injEq, false_and, zero_mul,
      mul_zero]

private lemma edgeCondEntropy_eq_sum {N E : Type*} {val : N → Type*}
    [∀ X, Fintype (val X)] [Finite (World val)] (G : PDGMultigraph N E val)
    (μ : PMF (World val)) (e : E) :
    edgeCondEntropy G μ e =
      ∑ x : val (G.src e),
        if hx : μ.map (worldCoord val (G.src e)) x ≠ 0 then
          (μ.map (worldCoord val (G.src e)) x).toReal *
            pmfShannonEntropyReal (edgeCondPMF G μ e x hx)
        else 0 := by
  classical
  let _ := Fintype.ofFinite (World val)
  let _ : MeasurableSpace (World val) := ⊤
  let _ : MeasurableSpace (val (G.src e)) := ⊤
  let _ : MeasurableSpace (val (G.tgt e)) := ⊤
  have _ : MeasurableSingletonClass (World val) := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass (val (G.src e)) := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass (val (G.tgt e)) := ⟨fun _ ↦ trivial⟩
  let P : Measure (World val) := @PMF.toMeasure (World val) ⊤ μ
  let ρ : Measure (val (G.tgt e) × val (G.src e)) :=
    P.map fun w ↦ (worldCoord val (G.tgt e) w, worldCoord val (G.src e) w)
  have hsnd : ∀ x : val (G.src e), ρ.snd.real {x} = (μ.map (worldCoord val (G.src e)) x).toReal :=
    fun x ↦ by
      rw [Measure.snd_map_prodMk₀ Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aemeasurable, Measure.real,
        Measure.map_apply Measurable.of_discrete (measurableSet_singleton x),
        PMF.toMeasure_apply μ (measurableSet_preimage Measurable.of_discrete
          (measurableSet_singleton x)),
        map_worldCoord_apply, tsum_fintype]
      congr 1; refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hwx : x = w (G.src e)
      · simp [hwx]
      · simp [hwx, Ne.symm hwx]
  have hsing : ∀ (y : val (G.tgt e)) (x : val (G.src e)),
      ρ.real {(y, x)} = (μ.map (G.edgeProj e) (x, y)).toReal := fun y x ↦ by
    rw [Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton (y, x)),
      PMF.toMeasure_apply μ (measurableSet_preimage Measurable.of_discrete
        (measurableSet_singleton (y, x))),
      map_edgeProj_apply, tsum_fintype]
    congr 1; refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hxy : (x, y) = (w (G.src e), w (G.tgt e))
    · obtain ⟨hxw, hyw⟩ := Prod.mk.inj hxy; simp [← hxw, ← hyw]
    · have hne : (w (G.tgt e), w (G.src e)) ≠ (y, x) := fun h ↦ by
        obtain ⟨hyw, hxw⟩ := Prod.mk.inj h; exact hxy (Prod.ext hxw.symm hyw.symm)
      rw [Set.indicator_of_notMem (by simp [hne]), ite_eq_right_iff.mpr fun h ↦ absurd h hxy]
  rw [edgeCondEntropy_def, condEntropyRVReal_def]
  change condEntropyReal ρ = _
  rw [condEntropyReal_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : μ.map (worldCoord val (G.src e)) x = 0
  · rw [dite_eq_right (not_not.mpr hx)]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    have hsnd0 : ρ.snd.real {x} = 0 := by rw [hsnd, hx, ENNReal.toReal_zero]
    rw [hsnd0, zero_div, Real.log_zero, mul_zero]
  · rw [dite_eq_left hx, pmfShannonEntropyReal_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hsnd, hsing, Real.negMulLog]
    have hmul := congrArg ENNReal.toReal (edgeCondPMF_apply_mul G μ e x hx y)
    rw [ENNReal.toReal_mul] at hmul
    have hx_pos : 0 < (μ.map (worldCoord val (G.src e)) x).toReal :=
      ENNReal.toReal_pos hx ((μ.map (worldCoord val (G.src e))).apply_ne_top x)
    have hp_eq : (edgeCondPMF G μ e x hx y).toReal =
        (μ.map (G.edgeProj e) (x, y)).toReal / (μ.map (worldCoord val (G.src e)) x).toReal :=
      (eq_div_iff hx_pos.ne').2 (by linarith)
    rw [hp_eq]
    by_cases hxy0 : (μ.map (G.edgeProj e) (x, y)).toReal = 0
    · rw [hxy0]; simp
    · rw [Real.log_div hx_pos.ne' hxy0, Real.log_div hxy0 hx_pos.ne']
      have := hx_pos.ne'; field_simp; ring

private lemma edgeIncompatibility_eq_top_iff {N E : Type*} {val : N → Type*}
    [∀ X, Fintype (val X)] [Finite (World val)] (U : UnweightedPDG N E val)
    (μ : PMF (World val)) (e : E) :
    edgeIncompatibility U μ e = ⊤ ↔
      ∃ w : World val, μ w ≠ 0 ∧ U.cpd e (w (U.src e)) (w (U.tgt e)) = 0 := by
  classical
  let _ := Fintype.ofFinite (World val)
  let _ : MeasurableSpace (val (U.tgt e)) := ⊤
  have _ : MeasurableSingletonClass (val (U.tgt e)) := ⟨fun _ ↦ trivial⟩
  rw [edgeIncompatibility_def, ENNReal.sum_eq_top]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hxtop⟩
    by_cases hx : μ.map (worldCoord val (U.src e)) x = 0
    · rw [dite_eq_right (not_not.mpr hx)] at hxtop; exact absurd hxtop ENNReal.zero_ne_top
    · rw [dite_eq_left hx, ENNReal.mul_eq_top] at hxtop
      have hne_top := (μ.map (worldCoord val (U.src e))).apply_ne_top x
      rcases hxtop with ⟨_, hkl⟩ | ⟨htop, _⟩
      · have hnsub :
            ¬ ((edgeCondPMF U.toPDGMultigraph μ e x hx).support ⊆ (U.cpd e x).support) := by
          intro hsub
          have hac : (edgeCondPMF U.toPDGMultigraph μ e x hx).toMeasure ≪ (U.cpd e x).toMeasure :=
            Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ by
              rw [PMF.toMeasure_apply _ hs] at hs0 ⊢
              rw [tsum_eq_zero_iff] at hs0 ⊢
              intro y
              by_cases hys : y ∈ s
              · have hqy : U.cpd e x y = 0 := by simpa [hys] using hs0 y
                have hpy : edgeCondPMF U.toPDGMultigraph μ e x hx y = 0 := by
                  by_contra hne
                  exact hsub
                    (((edgeCondPMF U.toPDGMultigraph μ e x hx).mem_support_iff y).2 hne) hqy
                simp [hys, hpy]
              · simp [hys]
          rw [pmfRelEntropy_def] at hkl
          exact klDiv_ne_top hac Integrable.of_finite hkl
        obtain ⟨y, hyp, hyq⟩ := Set.not_subset.1 hnsub
        rw [PMF.mem_support_iff] at hyp
        have hxy : μ.map (U.edgeProj e) (x, y) ≠ 0 := by
          rw [← edgeCondPMF_apply_mul U.toPDGMultigraph μ e x hx y]; exact mul_ne_zero hx hyp
        rw [map_edgeProj_apply] at hxy
        obtain ⟨w, hw⟩ : ∃ w : World val,
            (if (x, y) = (w (U.src e), w (U.tgt e)) then μ w else 0) ≠ 0 := by
          by_contra hall; push Not at hall
          exact hxy (Finset.sum_eq_zero fun w _ ↦ hall w)
        split_ifs at hw with hpair
        · obtain ⟨hxw, hyw⟩ := Prod.mk.inj hpair
          exact ⟨w, hw, by simpa [← hxw, ← hyw] using hyq⟩
        · exact absurd rfl hw
      · exact absurd htop hne_top
  · rintro ⟨w, hμw, hcpd0⟩
    refine ⟨w (U.src e), ?_⟩
    have hxy : μ.map (U.edgeProj e) (w (U.src e), w (U.tgt e)) ≠ 0 := fun h0 ↦ by
      rw [map_edgeProj_apply, Finset.sum_eq_zero_iff] at h0
      exact hμw (by simpa using h0 w (Finset.mem_univ w))
    have hx : μ.map (worldCoord val (U.src e)) (w (U.src e)) ≠ 0 := fun hx0 ↦ by
      rw [map_worldCoord_apply, Finset.sum_eq_zero_iff] at hx0
      exact hμw (by simpa using hx0 w (Finset.mem_univ w))
    have hyp : edgeCondPMF U.toPDGMultigraph μ e (w (U.src e)) hx (w (U.tgt e)) ≠ 0 :=
      fun hp0 ↦ by
        have hmul := edgeCondPMF_apply_mul U.toPDGMultigraph μ e (w (U.src e)) hx (w (U.tgt e))
        rw [hp0, mul_zero] at hmul; exact hxy hmul.symm
    have hce := pmfCrossEntropy_eq_pmfShannonEntropy_add_klDiv_top
      (edgeCondPMF U.toPDGMultigraph μ e (w (U.src e)) hx) (U.cpd e (w (U.src e)))
    rw [← pmfRelEntropy_def] at hce
    have hkl_top : pmfRelEntropy
        (edgeCondPMF U.toPDGMultigraph μ e (w (U.src e)) hx) (U.cpd e (w (U.src e))) = ⊤ := by
      by_contra hfin
      have hce_fin : pmfCrossEntropy
          (edgeCondPMF U.toPDGMultigraph μ e (w (U.src e)) hx) (U.cpd e (w (U.src e))) ≠ ⊤ := by
        rw [hce, pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal]
        exact ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hfin⟩
      rw [pmfCrossEntropy_def] at hce_fin
      have hterm : edgeCondPMF U.toPDGMultigraph μ e (w (U.src e)) hx (w (U.tgt e)) *
          (-ENNReal.log (U.cpd e (w (U.src e)) (w (U.tgt e)))).toENNReal = ⊤ := by
        rw [hcpd0, ENNReal.log_zero, EReal.neg_bot, EReal.toENNReal_top, ENNReal.mul_top hyp]
      exact hce_fin (top_unique (hterm ▸ le_tsum
        (fun y ↦ edgeCondPMF U.toPDGMultigraph μ e (w (U.src e)) hx y *
          (-ENNReal.log (U.cpd e (w (U.src e)) y)).toENNReal)
        (w (U.tgt e))))
    rw [dite_eq_left hx, hkl_top, ENNReal.mul_top hx]

private lemma toReal_edgeIncompatibility_of_ne_top {N E : Type*} {val : N → Type*}
    [∀ X, Fintype (val X)] [Fintype (World val)] (U : UnweightedPDG N E val)
    (μ : PMF (World val)) (e : E) (hne : edgeIncompatibility U μ e ≠ ⊤) :
    (edgeIncompatibility U μ e).toReal =
      (∑ w : World val, (μ w).toReal * (-Real.log (U.cpd e (w (U.src e)) (w (U.tgt e))).toReal)) -
        edgeCondEntropy U.toPDGMultigraph μ e := by
  classical
  have hzero : ∀ w : World val, μ w ≠ 0 → U.cpd e (w (U.src e)) (w (U.tgt e)) ≠ 0 :=
    fun w hw h0 ↦ hne ((edgeIncompatibility_eq_top_iff U μ e).2 ⟨w, hw, h0⟩)
  rw [edgeIncompatibility_def] at hne ⊢
  rw [ENNReal.toReal_sum (fun x _ ↦ by
    by_cases hx : μ.map (worldCoord val (U.src e)) x = 0
    · rw [dite_eq_right (not_not.mpr hx)]; exact ENNReal.zero_ne_top
    · rw [dite_eq_left hx]
      exact ENNReal.mul_ne_top ((μ.map (worldCoord val (U.src e))).apply_ne_top x) fun htop ↦
        hne (ENNReal.sum_eq_top.2 ⟨x, Finset.mem_univ x, by
          rw [dite_eq_left hx, htop, ENNReal.mul_top hx]⟩))]
  have hterm : ∀ x : val (U.src e),
      (if hx : μ.map (worldCoord val (U.src e)) x ≠ 0 then
        μ.map (worldCoord val (U.src e)) x *
          pmfRelEntropy (edgeCondPMF U.toPDGMultigraph μ e x hx) (U.cpd e x)
      else 0).toReal =
      (∑ y : val (U.tgt e), -(μ.map (U.edgeProj e) (x, y)).toReal *
        Real.log (U.cpd e x y).toReal) -
      (if hx : μ.map (worldCoord val (U.src e)) x ≠ 0 then
        (μ.map (worldCoord val (U.src e)) x).toReal *
          pmfShannonEntropyReal (edgeCondPMF U.toPDGMultigraph μ e x hx)
      else 0) := fun x ↦ by
    by_cases hx : μ.map (worldCoord val (U.src e)) x = 0
    · rw [dite_eq_right (not_not.mpr hx), dite_eq_right (not_not.mpr hx),
        ENNReal.toReal_zero, sub_zero]
      symm; refine Finset.sum_eq_zero fun y _ ↦ ?_
      have hxy0 : μ.map (U.edgeProj e) (x, y) = 0 := by
        rw [map_edgeProj_apply, Finset.sum_eq_zero_iff]
        intro w _
        by_cases hpair : (x, y) = (w (U.src e), w (U.tgt e))
        · obtain ⟨hxw, _⟩ := Prod.mk.inj hpair
          rw [map_worldCoord_apply, Finset.sum_eq_zero_iff] at hx
          have hμw : μ w = 0 := by simpa [hxw] using hx w (Finset.mem_univ w)
          simp [hpair, hμw]
        · simp [hpair]
      simp [hxy0]
    · rw [dite_eq_left hx, dite_eq_left hx, ENNReal.toReal_mul]
      have hkl_fin : pmfRelEntropy (edgeCondPMF U.toPDGMultigraph μ e x hx) (U.cpd e x) ≠ ⊤ :=
        fun htop ↦ hne (ENNReal.sum_eq_top.2 ⟨x, Finset.mem_univ x, by
          rw [dite_eq_left hx, htop, ENNReal.mul_top hx]⟩)
      have hsub : (edgeCondPMF U.toPDGMultigraph μ e x hx).support ⊆ (U.cpd e x).support := by
        intro y hyp
        rw [PMF.mem_support_iff] at hyp ⊢
        have hxy : μ.map (U.edgeProj e) (x, y) ≠ 0 := by
          rw [← edgeCondPMF_apply_mul U.toPDGMultigraph μ e x hx y]; exact mul_ne_zero hx hyp
        rw [map_edgeProj_apply] at hxy
        obtain ⟨w, hw⟩ : ∃ w : World val,
            (if (x, y) = (w (U.src e), w (U.tgt e)) then μ w else 0) ≠ 0 := by
          by_contra hall; push Not at hall
          exact hxy (Finset.sum_eq_zero fun w _ ↦ hall w)
        split_ifs at hw with hpair
        · obtain ⟨hxw, hyw⟩ := Prod.mk.inj hpair; simpa [← hxw, ← hyw] using hzero w hw
        · exact absurd rfl hw
      have hce := pmfCrossEntropy_eq_pmfShannonEntropy_add_klDiv_top
        (edgeCondPMF U.toPDGMultigraph μ e x hx) (U.cpd e x)
      rw [← pmfRelEntropy_def, pmfCrossEntropy_fintype hsub,
        pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal] at hce
      have hce_tr := congrArg ENNReal.toReal hce
      rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun y _ ↦ by
          by_cases hpy : edgeCondPMF U.toPDGMultigraph μ e x hx y = 0
          · simp [hpy]
          · have hqy := ((U.cpd e x).mem_support_iff y).1
              (hsub (((edgeCondPMF U.toPDGMultigraph μ e x hx).mem_support_iff y).2 hpy))
            nlinarith [ENNReal.toReal_nonneg (a := edgeCondPMF U.toPDGMultigraph μ e x hx y),
              Real.log_nonpos (ENNReal.toReal_pos hqy ((U.cpd e x).apply_ne_top y)).le
                (ENNReal.toReal_mono ENNReal.one_ne_top ((U.cpd e x).coe_le_one y))]),
        ENNReal.toReal_add ENNReal.ofReal_ne_top hkl_fin,
        ENNReal.toReal_ofReal (pmfShannonEntropyReal_nonneg _)] at hce_tr
      have hmul_eq : (μ.map (worldCoord val (U.src e)) x).toReal *
          (pmfRelEntropy (edgeCondPMF U.toPDGMultigraph μ e x hx) (U.cpd e x)).toReal =
          (μ.map (worldCoord val (U.src e)) x).toReal *
            (∑ y : val (U.tgt e), -(edgeCondPMF U.toPDGMultigraph μ e x hx y).toReal *
              Real.log (U.cpd e x y).toReal) -
          (μ.map (worldCoord val (U.src e)) x).toReal *
            pmfShannonEntropyReal (edgeCondPMF U.toPDGMultigraph μ e x hx) := by
        linear_combination (μ.map (worldCoord val (U.src e)) x).toReal * hce_tr.symm
      rw [hmul_eq]; congr 1; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hm := congrArg ENNReal.toReal (edgeCondPMF_apply_mul U.toPDGMultigraph μ e x hx y)
      rw [ENNReal.toReal_mul] at hm
      calc (μ.map (worldCoord val (U.src e)) x).toReal *
            (-(edgeCondPMF U.toPDGMultigraph μ e x hx y).toReal * Real.log (U.cpd e x y).toReal)
          = -((μ.map (worldCoord val (U.src e)) x).toReal *
              (edgeCondPMF U.toPDGMultigraph μ e x hx y).toReal) *
              Real.log (U.cpd e x y).toReal :=
            by ring
        _ = -(μ.map (U.edgeProj e) (x, y)).toReal * Real.log (U.cpd e x y).toReal := by rw [hm]
  simp_rw [hterm, Finset.sum_sub_distrib, ← edgeCondEntropy_eq_sum]
  congr 1
  have hpair_sum : ∀ (x : val (U.src e)) (y : val (U.tgt e)),
      -(μ.map (U.edgeProj e) (x, y)).toReal * Real.log (U.cpd e x y).toReal =
      ∑ w : World val, if (x, y) = (w (U.src e), w (U.tgt e)) then
        (μ w).toReal * (-Real.log (U.cpd e (w (U.src e)) (w (U.tgt e))).toReal) else 0 :=
    fun x y ↦ by
      rw [map_edgeProj_apply, ENNReal.toReal_sum (fun w _ ↦ by
        split_ifs <;> [exact μ.apply_ne_top w; exact ENNReal.zero_ne_top]),
        neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hpair : (x, y) = (w (U.src e), w (U.tgt e))
      · obtain ⟨hxw, hyw⟩ := Prod.mk.inj hpair; simp [hpair, ← hxw, ← hyw]
      · simp [hpair]
  simp_rw [hpair_sum]
  conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Finset.sum_eq_single (w (U.src e))
      (fun x _ hxne ↦ Finset.sum_eq_zero fun y _ ↦
        ite_eq_right fun h ↦ hxne (Prod.mk.inj h).1)
      (fun h ↦ absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single (w (U.tgt e))
      (fun y _ hyne ↦ ite_eq_right fun h ↦ hyne (Prod.mk.inj h).2)
      (fun h ↦ absurd (Finset.mem_univ _) h),
    ite_eq_left rfl]

private lemma NonnegPDG.score_eq_of_beta_eq_mul_alpha {N E : Type*} [Fintype E] {val : N → Type*}
    [∀ X, Fintype (val X)] [Fintype (World val)] (M : NonnegPDG N E val) {γ : ℝ}
    (hβ : ∀ e, M.beta e = γ * M.alpha e) (μ : PMF (World val)) :
    M.score γ μ = (by
      classical
      exact if ∃ (w : World val) (e : E), μ w ≠ 0 ∧ 0 < M.beta e ∧
          M.cpd e (w (M.src e)) (w (M.tgt e)) = 0 then
        ⊤
      else
        (((∑ w : World val, (μ w).toReal *
            ∑ e : E, M.beta e * (-Real.log (M.cpd e (w (M.src e)) (w (M.tgt e))).toReal)) -
            γ * worldEntropy μ : ℝ) : EReal)) := by
  classical
  rw [NonnegPDG.score_def, NonnegPDG.incompatibility_def, NonnegPDG.incompatibilityENNReal_def]
  split_ifs with hzero
  · obtain ⟨w, e, hμw, hβe, hcpd0⟩ := hzero
    have htop :
        ∑ e : E, ENNReal.ofReal (M.beta e) * edgeIncompatibility M.toUnweightedPDG μ e = ⊤ :=
      ENNReal.sum_eq_top.2 ⟨e, Finset.mem_univ e, ENNReal.mul_eq_top.2 <| Or.inl
        ⟨(ENNReal.ofReal_pos.2 hβe).ne',
          (edgeIncompatibility_eq_top_iff M.toUnweightedPDG μ e).2 ⟨w, hμw, hcpd0⟩⟩⟩
    rw [htop, EReal.coe_ennreal_top, EReal.top_add_coe]
  · push Not at hzero
    have hterm_ne : ∀ e ∈ (Finset.univ : Finset E),
        ENNReal.ofReal (M.beta e) * edgeIncompatibility M.toUnweightedPDG μ e ≠ ⊤ := fun e _ ↦ by
      by_cases hβ0 : M.beta e = 0
      · simp [hβ0]
      · refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top fun htop ↦ ?_
        obtain ⟨w, hμw, hcpd0⟩ := (edgeIncompatibility_eq_top_iff M.toUnweightedPDG μ e).1 htop
        exact hzero w e hμw (lt_of_le_of_ne (M.beta_nonneg e) (Ne.symm hβ0)) hcpd0
    have hfin := ENNReal.sum_ne_top.2 hterm_ne
    rw [← EReal.coe_ennreal_toReal hfin, ← EReal.coe_add]
    congr 1
    rw [ENNReal.toReal_sum hterm_ne]
    have hedge : ∀ e : E,
        (ENNReal.ofReal (M.beta e) * edgeIncompatibility M.toUnweightedPDG μ e).toReal =
        M.beta e * (∑ w : World val, (μ w).toReal *
          (-Real.log (M.cpd e (w (M.src e)) (w (M.tgt e))).toReal)) -
        γ * (M.alpha e * edgeCondEntropy M.toPDGMultigraph μ e) := fun e ↦ by
      by_cases hβ0 : M.beta e = 0
      · have hγα0 : γ * M.alpha e = 0 := by linarith [hβ e]
        rw [hβ0, ENNReal.ofReal_zero, zero_mul, ENNReal.toReal_zero, zero_mul,
          show γ * (M.alpha e * edgeCondEntropy M.toPDGMultigraph μ e) =
            (γ * M.alpha e) * edgeCondEntropy M.toPDGMultigraph μ e by ring,
          hγα0, zero_mul, sub_self]
      · have hne_e : edgeIncompatibility M.toUnweightedPDG μ e ≠ ⊤ := fun htop ↦ by
          obtain ⟨w, hμw, hcpd0⟩ := (edgeIncompatibility_eq_top_iff M.toUnweightedPDG μ e).1 htop
          exact hzero w e hμw (lt_of_le_of_ne (M.beta_nonneg e) (Ne.symm hβ0)) hcpd0
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (M.beta_nonneg e),
          toReal_edgeIncompatibility_of_ne_top M.toUnweightedPDG μ e hne_e, mul_sub, hβ e]
        ring
    simp_rw [hedge, Finset.sum_sub_distrib, ← Finset.mul_sum, NonnegPDG.infoDeficiency_def,
      mul_sub, Finset.mul_sum]
    have hswap : (∑ e : E, ∑ w : World val, M.beta e *
        ((μ w).toReal * (-Real.log (M.cpd e (w (M.src e)) (w (M.tgt e))).toReal))) =
        ∑ w : World val, (μ w).toReal * ∑ e : E,
          M.beta e * (-Real.log (M.cpd e (w (M.src e)) (w (M.tgt e))).toReal) := by
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun e _ ↦ by ring
    rw [hswap]
    simp_rw [Finset.mul_sum]
    ring

end ScoreProportional

/-! ### 2. Semantic Equivalence Theorems (Theorems 4.2–4.5 and Corollary 4.4.1) -/

/-- Theorem 4.5 (, score identity): for any unweighted PDG $\mathcal{N}$,
nonnegative edge weight vector $\mathbf{v} \ge 0$, and $\gamma > 0$,
$[\![(\mathcal{N}, \mathbf{v}, \gamma\mathbf{v})]\!]_\gamma(\mu) =
\gamma\,\mathrm{GFE}_{(\Phi_{\mathcal{N}}, \mathbf{v})}(\mu)$. -/
theorem pdgToWFG_score_eq_mul_gibbsFreeEnergy {N E : Type*} [Fintype E] {val : N → Type*}
    [DecidableEq N] [∀ X, Fintype (val X)] [Fintype (World val)]
    (U : UnweightedPDG N E val) (v : E → ℝ) (hv : ∀ e, 0 ≤ v e) {γ : ℝ} (hγ : 0 < γ)
    (μ : PMF (World val)) :
    (U.withWeights v (fun e ↦ γ * v e) hv (fun e ↦ mul_nonneg hγ.le (hv e))).score γ μ =
      ((γ : ℝ) : EReal) * (pdgToWFG U v hv).gibbsFreeEnergy μ := by
  classical
  let M := U.withWeights v (fun e ↦ γ * v e) hv (fun e ↦ mul_nonneg hγ.le (hv e))
  rw [M.score_eq_of_beta_eq_mul_alpha (fun _ ↦ rfl) μ, WeightedFactorGraph.gibbsFreeEnergy_def]
  simp only [pdgToWFG_toFactorGraph, pdgToWFG_weight]
  have hcond : (∃ (w : World val) (e : E), μ w ≠ 0 ∧ 0 < M.beta e ∧
      M.cpd e (w (M.src e)) (w (M.tgt e)) = 0) ↔
      ∃ (w : World val) (e : E), μ w ≠ 0 ∧ 0 < v e ∧
        (pdgToFG U).evalFactor e w = 0 := by
    refine exists₂_congr fun w e ↦ and_congr_right fun _ ↦ ?_
    have hβ : M.beta e = γ * v e := rfl
    have heval : (pdgToFG U).evalFactor e w =
        (U.cpd e (w (U.src e)) (w (U.tgt e))).toReal := rfl
    have hcpd : M.cpd e (w (M.src e)) (w (M.tgt e)) = U.cpd e (w (U.src e)) (w (U.tgt e)) := rfl
    rw [hβ, hcpd, heval, mul_pos_iff_of_pos_left hγ, ENNReal.toReal_eq_zero_iff,
      or_iff_left ((U.cpd e (w (U.src e))).apply_ne_top (w (U.tgt e)))]
  by_cases h : ∃ (w : World val) (e : E), μ w ≠ 0 ∧ 0 < M.beta e ∧
      M.cpd e (w (M.src e)) (w (M.tgt e)) = 0
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h hc,
      ite_eq_left_iff.mpr fun hc ↦ absurd (hcond.mp h) hc, EReal.coe_mul_top_of_pos hγ]
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h,
      ite_eq_right_iff.mpr fun hc ↦ absurd (hcond.mpr hc) h, ← EReal.coe_mul]
    congr 1
    have hsum : (∑ w : World val, (μ w).toReal * ∑ e : E,
        M.beta e * (-Real.log (M.cpd e (w (M.src e)) (w (M.tgt e))).toReal)) =
        γ * ∑ w : World val, (μ w).toReal * ∑ j : E,
          v j * (-Real.log ((pdgToFG U).evalFactor j w)) := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
      change (μ w).toReal *
          ((γ * v e) * (-Real.log (U.cpd e (w (U.src e)) (w (U.tgt e))).toReal)) =
        γ * ((μ w).toReal * (v e * (-Real.log (U.cpd e (w (U.src e)) (w (U.tgt e))).toReal)))
      ring
    rw [hsum]; ring

/-- Theorem 4.5 (, optimal distributions): for any unweighted PDG
$\mathcal{N}$, $\mathbf{v} \ge 0$, and $\gamma > 0$, whenever
$Z_{(\Phi_{\mathcal{N}}, \mathbf{v})} > 0$,
$[\![(\mathcal{N}, \mathbf{v}, \gamma\mathbf{v})]\!]_\gamma^* =
\{\Pr_{(\Phi_{\mathcal{N}}, \mathbf{v})}\}$. -/
theorem pdgToWFG_optimalDists_eq_singleton {N E : Type*} [Fintype E] {val : N → Type*}
    [DecidableEq N] [∀ X, Fintype (val X)] [Fintype (World val)]
    (U : UnweightedPDG N E val) (v : E → ℝ) (hv : ∀ e, 0 ≤ v e) {γ : ℝ} (hγ : 0 < γ)
    (hZ : 0 < (pdgToWFG U v hv).partitionFunction) :
    (U.withWeights v (fun e ↦ γ * v e) hv
      (fun e ↦ mul_nonneg hγ.le (hv e))).optimalDists γ = {(pdgToWFG U v hv).toPMF hZ} := by
  ext μ
  rw [NonnegPDG.mem_optimalDists_iff, Set.mem_singleton_iff]
  simp_rw [pdgToWFG_score_eq_mul_gibbsFreeEnergy U v hv hγ,
    WeightedFactorGraph.ereal_coe_mul_le_iff hγ]
  obtain ⟨hmin, huniq⟩ := (pdgToWFG U v hv).unique_minimizer_gibbsFreeEnergy hZ μ
  exact ⟨fun h ↦ huniq.mp (le_antisymm (h _) hmin),
    fun h ν ↦ h ▸ ((pdgToWFG U v hv).unique_minimizer_gibbsFreeEnergy hZ ν).1⟩

/-- Theorem 4.3: for every unweighted PDG $\mathcal{N}$ with
$Z_{\Phi_{\mathcal{N}}} > 0$, $[\![\mathcal{N}]\!]_1^* = \{\Pr_{\Phi_{\mathcal{N}}}\}$. -/
theorem pdgToFG_optimalDists_one_eq_singleton {N E : Type*} [Fintype E] {val : N → Type*}
    [DecidableEq N] [∀ X, Fintype (val X)] [Fintype (World val)]
    (U : UnweightedPDG N E val) (hZ : 0 < (pdgToFG U).partitionFunction) :
    U.optimalDists 1 = {(pdgToFG U).toPMF hZ} := by
  have h1 := pdgToWFG_optimalDists_eq_singleton U (fun _ ↦ 1) (fun _ ↦ zero_le_one) zero_lt_one
    (by change 0 < (pdgToFG U).toWeightedFactorGraph.partitionFunction; simpa using hZ)
  have hM : U.toPDG.toNonnegPDG =
      U.withWeights (fun _ ↦ 1) (fun _ ↦ 1 * 1) (fun _ ↦ zero_le_one)
        (fun _ ↦ mul_nonneg zero_le_one zero_le_one) := by
    ext e
    · rfl
    · rfl
    · rfl
    · simp
    · simp
  rw [UnweightedPDG.optimalDists_def, PDG.optimalDists_def, hM, h1]
  congr 1; exact WeightedFactorGraph.toWeightedFactorGraph_toPMF (pdgToFG U) hZ

universe u₁ u₂ u₃

/-- Canonical deterministic lift of a base world `w : World val` to a world of
`fgToUnweightedPDG`. -/
@[expose]
def wfgLiftWorld {V : Type u₁} {J : Type u₂} {val : V → Type u₃} (Φ : FactorGraph V J val)
    (w : World val) : World (fgPDGVal Φ)
  | .inl () => ⟨()⟩
  | .inr (.inl v) => ⟨w v⟩
  | .inr (.inr j) => fun v : Φ.scope j ↦ w v.1

/-- Restriction of a `fgToUnweightedPDG` world `W : World (fgPDGVal Φ)` to the original variables
`V`. -/
@[expose]
def wfgRestrictWorld {V : Type u₁} {J : Type u₂} {val : V → Type u₃} (Φ : FactorGraph V J val)
    (W : World (fgPDGVal Φ)) : World val :=
  fun v ↦ (W (.inr (.inl v))).down

/-- Restricting `wfgLiftWorld Φ w` recovers `w`. -/
@[simp, grind =]
lemma wfgRestrictWorld_wfgLiftWorld {V : Type u₁} {J : Type u₂} {val : V → Type u₃}
    (Φ : FactorGraph V J val) (w : World val) :
    wfgRestrictWorld Φ (wfgLiftWorld Φ w) = w := (rfl)

/-- `wfgLiftWorld Φ` is injective. -/
lemma wfgLiftWorld_injective {V : Type u₁} {J : Type u₂} {val : V → Type u₃}
    (Φ : FactorGraph V J val) : Function.Injective (wfgLiftWorld Φ) :=
  fun _ _ h ↦ congrArg (wfgRestrictWorld Φ) h

/-- Deterministic lift of the exponential-family distribution `Ψ.toPMF hZΨ` to
`World (fgPDGVal Ψ.toFactorGraph)`. -/
def wfgLiftPMF {V : Type u₁} {J : Type u₂} [Fintype J] {val : V → Type u₃} [Fintype (World val)]
    (Ψ : WeightedFactorGraph V J val) (hZΨ : 0 < Ψ.partitionFunction) :
    PMF (World (fgPDGVal Ψ.toFactorGraph)) :=
  (Ψ.toPMF hZΨ).map (wfgLiftWorld Ψ.toFactorGraph)

private lemma wfgLiftWorld_eq_iff {V : Type u₁} {J : Type u₂} {val : V → Type u₃}
    (Φ : FactorGraph V J val) (W : World (fgPDGVal Φ)) :
    W = wfgLiftWorld Φ (wfgRestrictWorld Φ W) ↔
      ∀ (j : J) (v : Φ.scope j), W (.inr (.inr j)) v = (W (.inr (.inl v.1))).down := by
  refine ⟨fun h j v ↦ by rw [h]; rfl, fun h ↦ ?_⟩
  funext x; rcases x with ⟨⟩ | v | j
  · rfl
  · rfl
  · funext v; exact h j v

private lemma eq_map_lift_of_det {V : Type u₁} {J : Type u₂} {val : V → Type u₃}
    [Finite (World val)] (Φ : FactorGraph V J val) [Finite (World (fgPDGVal Φ))]
    (μ' : PMF (World (fgPDGVal Φ)))
    (hdet : ∀ W, μ' W ≠ 0 → W = wfgLiftWorld Φ (wfgRestrictWorld Φ W)) :
    μ' = (μ'.map (wfgRestrictWorld Φ)).map (wfgLiftWorld Φ) := by
  classical
  have _ := Fintype.ofFinite (World val)
  have _ := Fintype.ofFinite (World (fgPDGVal Φ))
  ext W
  by_cases hW0 : μ' W = 0
  · rw [hW0, PMF.map_apply, tsum_fintype]
    symm; refine Finset.sum_eq_zero fun w _ ↦ ?_
    by_cases hEq : W = wfgLiftWorld Φ w
    · subst hEq
      rw [ite_eq_left rfl, PMF.map_apply, tsum_fintype]
      refine Finset.sum_eq_zero fun W' _ ↦ ?_
      by_cases hres : w = wfgRestrictWorld Φ W'
      · by_cases hW'0 : μ' W' = 0
        · simp [hW'0]
        · have hW'eq : W' = wfgLiftWorld Φ w := by rw [hdet W' hW'0, ← hres]
          subst hW'eq; simp [hW0]
      · simp [hres]
    · simp [hEq]
  · have hWeq := hdet W hW0
    rw [PMF.map_apply, tsum_fintype,
      Finset.sum_eq_single (wfgRestrictWorld Φ W)
        (fun w' _ hne ↦ ite_eq_right fun h ↦
          hne ((wfgLiftWorld_injective Φ (hWeq.symm.trans h)).symm))
        (fun h ↦ absurd (Finset.mem_univ _) h),
      ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hWeq),
      PMF.map_apply, tsum_fintype,
      Finset.sum_eq_single W
        (fun W' _ hne ↦ by
          by_cases hW'0 : μ' W' = 0
          · simp [hW'0]
          · exact ite_eq_right fun hres ↦ absurd ((hdet W' hW'0).trans
              ((congrArg (wfgLiftWorld Φ) hres.symm).trans hWeq.symm)) hne)
        (fun h ↦ absurd (Finset.mem_univ _) h),
      ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot rfl)]

/-- Any world distribution `μ` on `fgPDGVal Ψ.toFactorGraph` placing positive mass on a world
violating a deterministic projection edge $X_J \twoheadrightarrow X_v$ has score `⊤` in
`wfgToNonnegPDG Ψ γ hZ hγ.le`. -/
theorem wfgToNonnegPDG_score_eq_top_of_not_deterministic {V : Type u₁} {J : Type u₂} [Fintype J]
    {val : V → Type u₃} [DecidableEq V] [∀ v, Fintype (val v)]
    (Ψ : WeightedFactorGraph V J val) [Fintype (World (fgPDGVal Ψ.toFactorGraph))]
    (hZ : ∀ j, 0 < Ψ.toFactorGraph.factorPartition j) {γ : ℝ} (hγ : 0 < γ)
    (μ : PMF (World (fgPDGVal Ψ.toFactorGraph)))
    (hviol : ∃ W, μ W ≠ 0 ∧
      W ≠ wfgLiftWorld Ψ.toFactorGraph (wfgRestrictWorld Ψ.toFactorGraph W)) :
    (wfgToNonnegPDG Ψ γ hZ hγ.le).score γ μ = ⊤ := by
  classical
  let M := wfgToNonnegPDG Ψ γ hZ hγ.le
  rw [M.score_eq_of_beta_eq_mul_alpha (fun e ↦ by cases e <;> simp [M]) μ]
  have hex : ∃ (W : World (fgPDGVal Ψ.toFactorGraph)) (e : FGPDGEdge Ψ.toFactorGraph),
      μ W ≠ 0 ∧ 0 < M.beta e ∧ M.cpd e (W (M.src e)) (W (M.tgt e)) = 0 := by
    obtain ⟨W, hμW, hWne⟩ := hviol
    rw [ne_eq, wfgLiftWorld_eq_iff] at hWne; push Not at hWne
    obtain ⟨j, v, hne⟩ := hWne
    refine ⟨W, .projEdge j v, hμW, hγ, ?_⟩
    have hne' : (⟨W (.inr (.inr j)) v⟩ : ULift.{u₁} (val v.1)) ≠ W (.inr (.inl v.1)) :=
      fun h ↦ hne (congrArg ULift.down h)
    simp only [M]
    exact PMF.pure_apply_of_ne _ _ hne'.symm
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd hex hnot

/-- Theorem 4.4 (, variational free-energy identity): for every weighted
factor graph $\Psi = (\Phi, \theta)$ with positive local factor partition functions $Z_J > 0$,
every $\gamma > 0$, and every $\mu \in \Delta\mathcal{V}(\Psi)$, $\mathrm{GFE}_\Psi(\mu) =
\frac{1}{\gamma}[\![\mathcal{M}_{\Psi,\gamma}]\!]_\gamma(\mu_{\mathrm{lift}})
- \sum_{J \in \mathcal{J}} \theta_J \log Z_J$. -/
theorem wfgToNonnegPDG_gibbsFreeEnergy_eq {V : Type u₁} {J : Type u₂} [Fintype J]
    {val : V → Type u₃} [DecidableEq V] [∀ v, Fintype (val v)] [Fintype (World val)]
    (Ψ : WeightedFactorGraph V J val) [Fintype (World (fgPDGVal Ψ.toFactorGraph))]
    (hZ : ∀ j, 0 < Ψ.toFactorGraph.factorPartition j) {γ : ℝ} (hγ : 0 < γ)
    (μ : PMF (World val)) :
    Ψ.gibbsFreeEnergy μ =
      ((1 / γ : ℝ) : EReal) *
          (wfgToNonnegPDG Ψ γ hZ hγ.le).score γ (μ.map (wfgLiftWorld Ψ.toFactorGraph)) +
        ((- ∑ j : J, Ψ.weight j * Real.log (Ψ.toFactorGraph.factorPartition j) : ℝ) : EReal) := by
  classical
  let Φ := Ψ.toFactorGraph
  let M := wfgToNonnegPDG Ψ γ hZ hγ.le
  let μ' := μ.map (wfgLiftWorld Φ)
  have hlift_apply : ∀ w : World val, μ' (wfgLiftWorld Φ w) = μ w := fun w ↦ by
    rw [PMF.map_apply, tsum_fintype,
      Finset.sum_eq_single w
        (fun w' _ hne ↦ ite_eq_right fun h ↦ hne ((wfgLiftWorld_injective Φ h).symm))
        (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left rfl]
  have hsupp_lift : ∀ W : World (fgPDGVal Φ), μ' W ≠ 0 → ∃ w : World val, W = wfgLiftWorld Φ w :=
    fun W hW ↦ by
      rw [PMF.map_apply, tsum_fintype] at hW
      obtain ⟨w, hw⟩ : ∃ w : World val, (if W = wfgLiftWorld Φ w then μ w else 0) ≠ 0 := by
        by_contra hall; push Not at hall
        exact hW (Finset.sum_eq_zero fun w _ ↦ hall w)
      by_cases hEq : W = wfgLiftWorld Φ w
      · exact ⟨w, hEq⟩
      · simp [hEq] at hw
  rw [M.score_eq_of_beta_eq_mul_alpha (fun e ↦ by cases e <;> simp [M]) μ',
    WeightedFactorGraph.gibbsFreeEnergy_def]
  have hcond : (∃ (w : World val) (j : J), μ w ≠ 0 ∧ 0 < Ψ.weight j ∧ Ψ.evalFactor j w = 0) ↔
      ∃ (W : World (fgPDGVal Φ)) (e : FGPDGEdge Φ), μ' W ≠ 0 ∧ 0 < M.beta e ∧
        M.cpd e (W (M.src e)) (W (M.tgt e)) = 0 := by
    constructor
    · rintro ⟨w, j, hμw, hwj, hfj⟩
      refine ⟨wfgLiftWorld Φ w, .factorEdge j, by rwa [hlift_apply], mul_pos hγ hwj, ?_⟩
      change Φ.factorPMF hZ j (fun v : Φ.scope j ↦ w v.1) = 0
      have h0 : (Φ.factorPMF hZ j (fun v : Φ.scope j ↦ w v.1)).toReal = 0 := by
        rw [Φ.toReal_factorPMF_apply hZ j, div_eq_zero_iff]; exact Or.inl hfj
      exact ((ENNReal.toReal_eq_zero_iff _).1 h0).resolve_right
        (PMF.apply_ne_top (Φ.factorPMF hZ j) (fun v : Φ.scope j ↦ w v.1))
    · rintro ⟨W, e, hμ'W, hβe, hcpd0⟩
      obtain ⟨w, rfl⟩ := hsupp_lift W hμ'W; rw [hlift_apply] at hμ'W
      cases e with
      | projEdge j v =>
        simp only [M, wfgLiftWorld] at hcpd0
        exact False.elim (one_ne_zero ((PMF.pure_apply_self _).symm.trans hcpd0))
      | factorEdge j =>
        have hwj : 0 < Ψ.weight j := (mul_pos_iff_of_pos_left hγ).1 hβe
        change Φ.factorPMF hZ j (fun v : Φ.scope j ↦ w v.1) = 0 at hcpd0
        have htr : (Φ.factorPMF hZ j (fun v : Φ.scope j ↦ w v.1)).toReal = 0 := by
          rw [hcpd0, ENNReal.toReal_zero]
        rw [Φ.toReal_factorPMF_apply hZ j, div_eq_zero_iff, or_iff_left (hZ j).ne'] at htr
        exact ⟨w, j, hμ'W, hwj, htr⟩
  by_cases h1 : ∃ (w : World val) (j : J), μ w ≠ 0 ∧ 0 < Ψ.weight j ∧ Ψ.evalFactor j w = 0
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h1 hc,
      ite_eq_left_iff.mpr fun hc ↦ absurd (hcond.mp h1) hc,
      EReal.coe_mul_top_of_pos (one_div_pos.2 hγ), EReal.top_add_coe]
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h1,
      ite_eq_right_iff.mpr fun hc ↦ absurd (hcond.mpr hc) h1]
    push Not at h1; rw [← EReal.coe_mul, ← EReal.coe_add]; congr 1
    have hent : worldEntropy μ' = worldEntropy μ := by
      rw [worldEntropy_def, worldEntropy_def]
      exact pmfShannonEntropyReal_map_of_injective μ (wfgLiftWorld_injective Φ)
    have hsum_W : (∑ W : World (fgPDGVal Φ), (μ' W).toReal * ∑ e : FGPDGEdge Φ,
        M.beta e * (-Real.log (M.cpd e (W (M.src e)) (W (M.tgt e))).toReal)) =
        ∑ w : World val, (μ w).toReal * ∑ e : FGPDGEdge Φ,
          M.beta e * (-Real.log (M.cpd e (wfgLiftWorld Φ w (M.src e))
            (wfgLiftWorld Φ w (M.tgt e))).toReal) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (wfgLiftWorld Φ)))
        (fun W _ hnot ↦ by
          have hμ'0 : μ' W = 0 := by
            by_contra hne; obtain ⟨w, rfl⟩ := hsupp_lift W hne
            exact hnot (Finset.mem_image_of_mem _ (Finset.mem_univ w))
          simp [hμ'0]),
        Finset.sum_image (fun w₁ _ w₂ _ h ↦ wfgLiftWorld_injective Φ h)]
      exact Finset.sum_congr rfl fun w _ ↦ by rw [hlift_apply]
    let eEquiv : (J ⊕ Σ j : J, Φ.scope j) ≃ FGPDGEdge Φ :=
      { toFun := fun | Sum.inl j => .factorEdge j | Sum.inr ⟨j, v⟩ => .projEdge j v
        invFun := fun | .factorEdge j => Sum.inl j | .projEdge j v => .inr ⟨j, v⟩
        left_inv := fun x ↦ by cases x <;> rfl
        right_inv := fun x ↦ by cases x <;> rfl }
    have hsum_e : ∀ w : World val, μ w ≠ 0 →
        (∑ e : FGPDGEdge Φ, M.beta e *
          (-Real.log (M.cpd e (wfgLiftWorld Φ w (M.src e))
            (wfgLiftWorld Φ w (M.tgt e))).toReal)) =
        γ * (∑ j : J, Ψ.weight j * (-Real.log (Ψ.evalFactor j w))) +
          γ * ∑ j : J, Ψ.weight j * Real.log (Φ.factorPartition j) := fun w hμw ↦ by
      rw [← Equiv.sum_comp eEquiv, Fintype.sum_sum_type]; simp only [eEquiv, Equiv.coe_fn_mk]
      have hproj : (∑ p : Σ j : J, Φ.scope j, M.beta (.projEdge p.1 p.2) *
          (-Real.log (M.cpd (.projEdge p.1 p.2)
            (wfgLiftWorld Φ w (M.src (.projEdge p.1 p.2)))
            (wfgLiftWorld Φ w (M.tgt (.projEdge p.1 p.2)))).toReal)) = 0 :=
        Finset.sum_eq_zero fun p _ ↦ by
          simp only [M, wfgLiftWorld]
          have hlog0 :
              -Real.log ((PMF.pure (⟨w p.2.1⟩ : ULift.{u₁} (val p.2.1))) ⟨w p.2.1⟩).toReal = 0 := by
            rw [PMF.pure_apply_self, ENNReal.toReal_one, Real.log_one, neg_zero]
          exact mul_eq_zero_of_right _ hlog0
      rw [hproj, add_zero, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change (γ * Ψ.weight j) * (-Real.log (Φ.factorPMF hZ j (fun v ↦ w v.1)).toReal) = _
      rw [Φ.toReal_factorPMF_apply hZ j]
      by_cases hwj : Ψ.weight j = 0
      · simp [hwj]
      · have hwj_pos : 0 < Ψ.weight j := lt_of_le_of_ne (Ψ.weight_nonneg j) (Ne.symm hwj)
        have hfj_pos : 0 < Φ.evalFactor j w :=
          lt_of_le_of_ne (Φ.evalFactor_nonneg j w) (Ne.symm (h1 w j hμw hwj_pos))
        change (γ * Ψ.weight j) * (-Real.log (Φ.evalFactor j w / Φ.factorPartition j)) = _
        rw [Real.log_div hfj_pos.ne' (hZ j).ne']
        change _ = γ * (Ψ.weight j * (-Real.log (Φ.evalFactor j w))) +
          γ * (Ψ.weight j * Real.log (Φ.factorPartition j))
        ring
    have htotal : (∑ W : World (fgPDGVal Φ), (μ' W).toReal * ∑ e : FGPDGEdge Φ,
        M.beta e * (-Real.log (M.cpd e (W (M.src e)) (W (M.tgt e))).toReal)) =
        γ * (∑ w : World val, (μ w).toReal *
            ∑ j : J, Ψ.weight j * (-Real.log (Ψ.evalFactor j w))) +
          γ * ∑ j : J, Ψ.weight j * Real.log (Φ.factorPartition j) := by
      rw [hsum_W]
      have hterm_w : ∀ w : World val, (μ w).toReal * ∑ e : FGPDGEdge Φ,
          M.beta e * (-Real.log (M.cpd e (wfgLiftWorld Φ w (M.src e))
            (wfgLiftWorld Φ w (M.tgt e))).toReal) =
          (μ w).toReal * (γ * ∑ j : J, Ψ.weight j * (-Real.log (Ψ.evalFactor j w))) +
            (μ w).toReal * (γ * ∑ j : J, Ψ.weight j * Real.log (Φ.factorPartition j)) := fun w ↦ by
        by_cases hμw : μ w = 0
        · simp [hμw]
        · rw [hsum_e w hμw]; ring
      simp_rw [hterm_w, Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one μ, one_mul]
      congr 1; conv_rhs => rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ ↦ by ring
    rw [htotal, hent]; have hγ' : γ ≠ 0 := hγ.ne'; field_simp [hγ']; ring

/-- Theorem 4.4 (, unique optimal distribution): for every weighted
factor graph $\Psi$ with $Z_J > 0$ and $Z_\Psi > 0$, and every $\gamma > 0$,
$[\![\mathcal{M}_{\Psi, \gamma}]\!]_\gamma^* = \{\mathrm{lift}(\Pr_\Psi)\}$. -/
theorem wfgToNonnegPDG_optimalDists_eq_singleton {V : Type u₁} {J : Type u₂} [Fintype J]
    {val : V → Type u₃} [DecidableEq V] [∀ v, Fintype (val v)] [Fintype (World val)]
    (Ψ : WeightedFactorGraph V J val) [Fintype (World (fgPDGVal Ψ.toFactorGraph))]
    (hZ : ∀ j, 0 < Ψ.toFactorGraph.factorPartition j) (hZΨ : 0 < Ψ.partitionFunction)
    {γ : ℝ} (hγ : 0 < γ) :
    (wfgToNonnegPDG Ψ γ hZ hγ.le).optimalDists γ = {wfgLiftPMF Ψ hZΨ} := by
  let Φ := Ψ.toFactorGraph
  let M := wfgToNonnegPDG Ψ γ hZ hγ.le
  let c : ℝ := - ∑ j : J, Ψ.weight j * Real.log (Φ.factorPartition j)
  have hscore_to_gfe : ∀ ν : PMF (World val),
      M.score γ (ν.map (wfgLiftWorld Φ)) =
        ((γ : ℝ) : EReal) * (Ψ.gibbsFreeEnergy ν + ((-c : ℝ) : EReal)) := fun ν ↦ by
    rw [wfgToNonnegPDG_gibbsFreeEnergy_eq Ψ hZ hγ ν, add_assoc, ← EReal.coe_add, add_neg_cancel,
      EReal.coe_zero, add_zero, ← mul_assoc, ← EReal.coe_mul, mul_one_div_cancel hγ.ne',
      EReal.coe_one, one_mul]
  have hfin_opt : M.score γ (wfgLiftPMF Ψ hZΨ) ≠ ⊤ := by
    rw [wfgLiftPMF, hscore_to_gfe, Ψ.gibbsFreeEnergy_toPMF hZΨ, ← EReal.coe_add, ← EReal.coe_mul]
    exact EReal.coe_ne_top _
  ext μ'
  rw [NonnegPDG.mem_optimalDists_iff, Set.mem_singleton_iff]
  constructor
  · intro hopt
    have hle_opt := hopt (wfgLiftPMF Ψ hZΨ)
    have hμ'_ne_top : M.score γ μ' ≠ ⊤ := fun htop ↦ by
      rw [htop] at hle_opt; exact hfin_opt (top_le_iff.mp hle_opt)
    have hdet : ∀ W, μ' W ≠ 0 → W = wfgLiftWorld Φ (wfgRestrictWorld Φ W) := by
      by_contra hnot; push Not at hnot
      exact hμ'_ne_top (wfgToNonnegPDG_score_eq_top_of_not_deterministic Ψ hZ hγ μ' hnot)
    have hμ'_eq := eq_map_lift_of_det Φ μ' hdet
    rw [hμ'_eq, wfgLiftPMF, hscore_to_gfe, hscore_to_gfe,
      WeightedFactorGraph.ereal_coe_mul_le_iff hγ,
      WeightedFactorGraph.ereal_add_coe_le_iff] at hle_opt
    obtain ⟨hmin, huniq⟩ := Ψ.unique_minimizer_gibbsFreeEnergy hZΨ (μ'.map (wfgRestrictWorld Φ))
    rw [hμ'_eq, wfgLiftPMF, huniq.mp (le_antisymm hle_opt hmin)]
  · rintro rfl μ''
    by_cases hdet : ∀ W, μ'' W ≠ 0 → W = wfgLiftWorld Φ (wfgRestrictWorld Φ W)
    · have hμ''_eq := eq_map_lift_of_det Φ μ'' hdet
      rw [hμ''_eq, wfgLiftPMF, hscore_to_gfe, hscore_to_gfe,
        WeightedFactorGraph.ereal_coe_mul_le_iff hγ,
        WeightedFactorGraph.ereal_add_coe_le_iff]
      exact (Ψ.unique_minimizer_gibbsFreeEnergy hZΨ (μ''.map (wfgRestrictWorld Φ))).1
    · push Not at hdet
      rw [wfgToNonnegPDG_score_eq_top_of_not_deterministic Ψ hZ hγ μ'' hdet]; exact le_top

/-- Corollary 4.4.1 (general nonnegative factor weights $\theta_J \ge 0$): for $k = 1$,
$[\![\mathcal{M}_{\Psi, 1}]\!]_1^* = \{\mathrm{lift}(\Pr_{(\Phi, \theta)})\}$. -/
theorem wfgToNonnegPDG_one_optimalDists_eq_singleton {V : Type u₁} {J : Type u₂} [Fintype J]
    {val : V → Type u₃} [DecidableEq V] [∀ v, Fintype (val v)] [Fintype (World val)]
    (Ψ : WeightedFactorGraph V J val) [Fintype (World (fgPDGVal Ψ.toFactorGraph))]
    (hZ : ∀ j, 0 < Ψ.toFactorGraph.factorPartition j) (hZΨ : 0 < Ψ.partitionFunction) :
    (wfgToNonnegPDG Ψ 1 hZ zero_le_one).optimalDists 1 = {wfgLiftPMF Ψ hZΨ} :=
  wfgToNonnegPDG_optimalDists_eq_singleton Ψ hZ hZΨ zero_lt_one

/-- Corollary 4.4.1 (strictly positive factor weights): for $k = 1$ and $\theta_J > 0$,
$[\![(\mathcal{N}_\Phi, \theta, \theta)]\!]_1^* = \{\mathrm{lift}(\Pr_{(\Phi, \theta)})\}$. -/
theorem wfgToPDG_one_optimalDists_eq_singleton {V : Type u₁} {J : Type u₂} [Fintype J]
    {val : V → Type u₃} [DecidableEq V] [∀ v, Fintype (val v)] [Fintype (World val)]
    (Ψ : WeightedFactorGraph V J val) [Fintype (World (fgPDGVal Ψ.toFactorGraph))]
    (hZ : ∀ j, 0 < Ψ.toFactorGraph.factorPartition j) (hZΨ : 0 < Ψ.partitionFunction)
    (hθ : ∀ j, 0 < Ψ.weight j) :
    (wfgToPDG Ψ 1 hZ zero_lt_one hθ).optimalDists 1 = {wfgLiftPMF Ψ hZΨ} := by
  rw [PDG.optimalDists_def, wfgToPDG_toNonnegPDG]
  exact wfgToNonnegPDG_optimalDists_eq_singleton Ψ hZ hZΨ zero_lt_one

/-- Theorem 4.2: for every factor graph $\Phi$ with $Z_J > 0$ for all
$J$ and $Z_\Phi > 0$, $[\![\mathcal{N}_\Phi]\!]_1^* = \{\mathrm{lift}(\Pr_\Phi)\}$. -/
theorem fgToUnweightedPDG_optimalDists_one_eq_singleton {V : Type u₁} {J : Type u₂} [Fintype J]
    {val : V → Type u₃} [DecidableEq V] [∀ v, Fintype (val v)] [Fintype (World val)]
    (Φ : FactorGraph V J val) [Fintype (World (fgPDGVal Φ))]
    (hZ : ∀ j, 0 < Φ.factorPartition j) (hZΦ : 0 < Φ.partitionFunction) :
    (fgToUnweightedPDG Φ hZ).optimalDists 1 =
      {(Φ.toPMF hZΦ).map (wfgLiftWorld Φ)} := by
  let _ : Fintype (World (fgPDGVal Φ.toWeightedFactorGraph.toFactorGraph)) :=
    ‹Fintype (World (fgPDGVal Φ))›
  have hZ' : ∀ j, 0 < Φ.toWeightedFactorGraph.factorPartition j := hZ
  have h1 :
      (wfgToPDG Φ.toWeightedFactorGraph 1 hZ' zero_lt_one (fun _ ↦ zero_lt_one)).optimalDists 1 =
      {(Φ.toWeightedFactorGraph.toPMF (by simpa using hZΦ)).map (wfgLiftWorld Φ)} :=
    wfgToPDG_one_optimalDists_eq_singleton Φ.toWeightedFactorGraph hZ'
      (by simpa using hZΦ) (fun _ ↦ zero_lt_one)
  rw [WeightedFactorGraph.toWeightedFactorGraph_toPMF Φ hZΦ] at h1
  have heq : (fgToUnweightedPDG Φ hZ).toPDG =
      wfgToPDG Φ.toWeightedFactorGraph 1 hZ' zero_lt_one (fun _ ↦ zero_lt_one) :=
    (wfgToPDG_toWeightedFactorGraph_one_eq_toPDG Φ hZ).symm
  rw [UnweightedPDG.optimalDists_def, heq]; exact h1

end Papers.arxiv_2012_10800

end
