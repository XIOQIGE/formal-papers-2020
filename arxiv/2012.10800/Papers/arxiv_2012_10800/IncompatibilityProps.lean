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

public import Papers.arxiv_2012_10800.ScoringDefs
public import PaperLib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Probabilistic Dependency Graphs: Incompatibility, Proposition 3.1, Lemma A.1, and Proposition 4.6

This module establishes the analytical properties of discrete relative entropy on `PMF`,
per-edge and global PDG incompatibility, Proposition 3.1 identifying set semantics with the
zero set of the $\gamma = 0$ score, Lemma A.1 proving convexity of incompatibility, and
Proposition 4.6 expanding the score into log-likelihood, local regularization, and global entropy
terms under standard Lean axioms, following Oliver Richardson and Joseph Y. Halpern,
*Probabilistic Dependency Graphs* (`arXiv:2012.10800v1`).

## Main declarations

- `Papers.arxiv_2012_10800.pmfRelEntropy_eq_zero_iff`,
  `Papers.arxiv_2012_10800.pmfRelEntropy_ne_top_iff`,
  `Papers.arxiv_2012_10800.toReal_pmfRelEntropy_of_support_subset`,
  `Papers.arxiv_2012_10800.pmfRelEntropy_smul_add_smul_le`: Gibbs' inequality, finiteness,
  real-sum formula, and joint convexity of discrete relative entropy on `PMF`.
- `Papers.arxiv_2012_10800.edgeIncompatibility_eq_zero_iff`,
  `Papers.arxiv_2012_10800.edgeIncompatibility_ne_top_iff`,
  `Papers.arxiv_2012_10800.toReal_edgeIncompatibility_of_ne_top`,
  `Papers.arxiv_2012_10800.edgeIncompatibility_eq_pmfRelEntropy`: finiteness, zero-set, real-sum,
  and joint-vs-reference relative-entropy characterizations of edge incompatibility.
- `Papers.arxiv_2012_10800.NonnegPDG.setSemantics_eq_score_zero_zero_set`,
  `Papers.arxiv_2012_10800.PDG.setSemantics_eq_score_zero_zero_set`: Proposition 3.1
  identifying $[\![\mathcal{M}]\!]_{\mathrm{sd}}$ with the zero set of $[\![\mathcal{M}]\!]_0$.
- `Papers.arxiv_2012_10800.NonnegPDG.incompatibility_mix_le`,
  `Papers.arxiv_2012_10800.PDG.incompatibility_mix_le`: Lemma A.1 proving convexity of
  $\mathrm{Inc}_{\mathcal{M}}(\mu)$ in $\mu$.
- `Papers.arxiv_2012_10800.NonnegPDG.toReal_score_eq_expectation_breakdown`,
  `Papers.arxiv_2012_10800.PDG.toReal_score_eq_expectation_breakdown`: Proposition 4.6 expanding
  $[\![\mathcal{M}]\!]_\gamma(\mu)$ into log-likelihood, local regularization, and global entropy
  terms.

## Source correspondence

In `pdg-arXiv-stripped.tex` (`arXiv:2012.10800v1`):
- Proposition 3.1 (, lines 1044–1047, 1640–1661):
  `NonnegPDG.setSemantics_eq_score_zero_zero_set`, `PDG.setSemantics_eq_score_zero_zero_set`.
- Proposition 4.6 (, , lines 1428–1450,
  1708–1751): `NonnegPDG.toReal_score_eq_expectation_breakdown`,
  `PDG.toReal_score_eq_expectation_breakdown`.
- Lemma A.1 (, lines 1667–1705):
  `NonnegPDG.incompatibility_mix_le`, `PDG.incompatibility_mix_le`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory InformationTheory Filter Set

namespace Papers.arxiv_2012_10800

/-! ### 1. Basic Properties of `pmfRelEntropy` and `edgeIncompatibility` -/

section RelEntropyAndEdge

/-- Discrete relative entropy $D(p \Vert p)$ vanishes. -/
@[simp, grind =]
theorem pmfRelEntropy_self {α : Type*} (p : PMF α) : pmfRelEntropy p p = 0 := by
  let _ : MeasurableSpace α := ⊤
  rw [pmfRelEntropy_def, klDiv_self]

/-- Discrete relative entropy $D(p \Vert q) = 0$ if and only if $p = q$. -/
@[simp, grind =]
theorem pmfRelEntropy_eq_zero_iff {α : Type*} (p q : PMF α) :
    pmfRelEntropy p q = 0 ↔ p = q := by
  let _ : MeasurableSpace α := ⊤
  rw [pmfRelEntropy_def, klDiv_eq_zero_iff, PMF.toMeasure_inj]

private lemma pmf_toMeasure_ac_iff_support_subset {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (p q : PMF α) :
    p.toMeasure ≪ q.toMeasure ↔ p.support ⊆ q.support := by
  refine ⟨fun hac x hx ↦ ?_, fun hsub ↦ Measure.AbsolutelyContinuous.mk fun s hs hqs ↦ ?_⟩
  · rw [PMF.mem_support_iff] at hx ⊢
    intro hqx; apply hx
    have hq0 : q.toMeasure {x} = 0 := by
      rw [q.toMeasure_apply_singleton x (measurableSet_singleton x), hqx]
    have hp0 := hac hq0
    rwa [p.toMeasure_apply_singleton x (measurableSet_singleton x)] at hp0
  · rw [p.toMeasure_apply hs]
    rw [q.toMeasure_apply hs, tsum_eq_zero_iff] at hqs
    refine tsum_eq_zero_iff.mpr fun x ↦ ?_
    by_cases hxs : x ∈ s
    · have hqx : q x = 0 := by simpa [hxs] using hqs x
      have hpx : p x = 0 := by by_contra hne; exact hsub ((p.mem_support_iff x).2 hne) hqx
      simp [hxs, hpx]
    · simp [hxs]

/-- On a finite type, `pmfRelEntropy p q ≠ ⊤` if and only if `p.support ⊆ q.support`. -/
theorem pmfRelEntropy_ne_top_iff {α : Type*} [Finite α] (p q : PMF α) :
    pmfRelEntropy p q ≠ ⊤ ↔ p.support ⊆ q.support := by
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  rw [pmfRelEntropy_def, klDiv_ne_top_iff, pmf_toMeasure_ac_iff_support_subset]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Integrable.of_finite⟩⟩

/-- Real-valued formula for `pmfRelEntropy p q` on a finite type when `p.support ⊆ q.support`. -/
theorem toReal_pmfRelEntropy_of_support_subset {α : Type*} [Fintype α] {p q : PMF α}
    (hsub : p.support ⊆ q.support) :
    (pmfRelEntropy p q).toReal =
      ∑ x : α, (p x).toReal * Real.log ((p x).toReal / (q x).toReal) := by
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  rw [pmfRelEntropy_def,
    toReal_klDiv_of_measure_eq ((pmf_toMeasure_ac_iff_support_subset p q).2 hsub) (by simp),
    PMF.integral_eq_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [smul_eq_mul]
  by_cases hpx : p x = 0
  · simp [hpx]
  · have hqx : q x ≠ 0 := hsub ((p.mem_support_iff x).2 hpx)
    have hq_meas : q.toMeasure {x} ≠ 0 := by
      rwa [q.toMeasure_apply_singleton x (measurableSet_singleton x)]
    rw [Measure.llr_eq_log_real_div_real_singleton _ _ x hq_meas (measure_ne_top _ _),
      measureReal_def, measureReal_def,
      p.toMeasure_apply_singleton x (measurableSet_singleton x),
      q.toMeasure_apply_singleton x (measurableSet_singleton x)]

/-- `ENNReal.ofReal` formula for `pmfRelEntropy p q` on a finite type when
`p.support ⊆ q.support`. -/
theorem pmfRelEntropy_of_support_subset {α : Type*} [Fintype α] {p q : PMF α}
    (hsub : p.support ⊆ q.support) :
    pmfRelEntropy p q =
      ENNReal.ofReal (∑ x : α, (p x).toReal * Real.log ((p x).toReal / (q x).toReal)) := by
  rw [← toReal_pmfRelEntropy_of_support_subset hsub,
    ENNReal.ofReal_toReal ((pmfRelEntropy_ne_top_iff p q).2 hsub)]

/-- **Joint convexity of discrete relative entropy** on `PMF` mixtures. -/
theorem pmfRelEntropy_smul_add_smul_le {α : Type*} {a b : ℝ≥0} (hab : a + b = 1)
    (p₁ p₂ q₁ q₂ : PMF α) :
    pmfRelEntropy (p₁.mix hab p₂) (q₁.mix hab q₂) ≤
      (a : ℝ≥0∞) * pmfRelEntropy p₁ q₁ + (b : ℝ≥0∞) * pmfRelEntropy p₂ q₂ := by
  let _ : MeasurableSpace α := ⊤
  rw [pmfRelEntropy_def, pmfRelEntropy_def, pmfRelEntropy_def,
    PMF.toMeasure_mix hab p₁ p₂, PMF.toMeasure_mix hab q₁ q₂]
  exact InformationTheory.klDiv_smul_add_smul_le_add hab

private lemma map_edgeProj_eq_zero_of_map_src_eq_zero {N E : Type*} {val : N → Type*}
    (G : PDGMultigraph N E val) (μ : PMF (World val)) (e : E) (x : val (G.src e))
    (hx : μ.map (worldCoord val (G.src e)) x = 0) (y : val (G.tgt e)) :
    μ.map (G.edgeProj e) (x, y) = 0 := by
  classical
  rw [PMF.map_apply, tsum_eq_zero_iff]
  intro w
  by_cases hpair : (x, y) = G.edgeProj e w
  · have hxw : x = worldCoord val (G.src e) w :=
      (congrArg Prod.fst hpair).trans (by simp [PDGMultigraph.edgeProj_apply])
    rw [PMF.map_apply] at hx
    have hle : μ w ≤ ∑' w', if x = worldCoord val (G.src e) w' then μ w' else 0 := by
      have heq : (if x = worldCoord val (G.src e) w then μ w else 0) = μ w := by
        split_ifs
        rfl
      exact heq ▸ le_tsum (fun w' ↦ if x = worldCoord val (G.src e) w' then μ w' else 0) w
    have hw0 : μ w = 0 := le_zero_iff.mp (hle.trans_eq hx)
    split_ifs; simp [hw0]
  · split_ifs
    rfl

/-- **Chain-rule factorization of edge pair marginals**:
$\mu(X = x, Y = y) = \mu(X = x)\,\mu(Y = y \mid X = x)$ whenever $\mu(X = x) \ne 0$. -/
theorem map_edgeProj_eq_mul_edgeCondPMF {N E : Type*} {val : N → Type*}
    (G : PDGMultigraph N E val) (μ : PMF (World val)) (e : E) (x : val (G.src e))
    (hx : μ.map (worldCoord val (G.src e)) x ≠ 0) (y : val (G.tgt e)) :
    μ.map (G.edgeProj e) (x, y) =
      μ.map (worldCoord val (G.src e)) x * edgeCondPMF G μ e x hx y := by
  classical
  rw [edgeCondPMF_def, PMF.map_apply (G.edgeProj e),
    PMF.map_apply (worldCoord val (G.tgt e)), ← ENNReal.tsum_mul_left]
  refine tsum_congr fun w ↦ ?_
  rw [PMF.fiberCond_apply]
  by_cases hyw : y = worldCoord val (G.tgt e) w
  · by_cases hxw : x = worldCoord val (G.src e) w
    · have hpair : (x, y) = G.edgeProj e w := Prod.ext hxw hyw
      have hmem : w ∈ worldCoord val (G.src e) ⁻¹' {x} := hxw.symm
      split_ifs
      rw [Set.indicator_of_mem hmem, mul_comm (μ w), ← mul_assoc,
        ENNReal.mul_inv_cancel hx ((μ.map (worldCoord val (G.src e))).apply_ne_top x), one_mul]
    · have hpair : (x, y) ≠ G.edgeProj e w := fun h ↦ hxw (congrArg Prod.fst h)
      have hmem : w ∉ worldCoord val (G.src e) ⁻¹' {x} := fun h ↦ hxw h.symm
      split_ifs <;> simp_all
  · have hpair : (x, y) ≠ G.edgeProj e w := fun h ↦ hyw (congrArg Prod.snd h)
    split_ifs <;> simp_all

/-- Real-valued chain-rule factorization along an edge $e : X \to Y$. -/
theorem toReal_map_edgeProj_eq_mul_edgeCondPMF {N E : Type*} {val : N → Type*}
    (G : PDGMultigraph N E val) (μ : PMF (World val)) (e : E) (x : val (G.src e))
    (hx : μ.map (worldCoord val (G.src e)) x ≠ 0) (y : val (G.tgt e)) :
    (μ.map (G.edgeProj e) (x, y)).toReal =
      (μ.map (worldCoord val (G.src e)) x).toReal * (edgeCondPMF G μ e x hx y).toReal := by
  rw [map_edgeProj_eq_mul_edgeCondPMF G μ e x hx y, ENNReal.toReal_mul]

/-- Edge incompatibility vanishes if and only if $\mu$ matches the edge CPD $\mathbf{p}_e$. -/
@[simp, grind =]
theorem edgeIncompatibility_eq_zero_iff {N E : Type*} {val : N → Type*} [∀ X, Fintype (val X)]
    (U : UnweightedPDG N E val) (μ : PMF (World val)) (e : E) :
    edgeIncompatibility U μ e = 0 ↔ MatchesEdgeCPD U μ e := by
  classical
  rw [edgeIncompatibility_def, Finset.sum_eq_zero_iff, matchesEdgeCPD_iff]
  refine ⟨fun h x hx ↦ ?_, fun h x _ ↦ ?_⟩
  · have h0 := h x (Finset.mem_univ x)
    rw [dite_eq_left hx, mul_eq_zero, or_iff_right hx, pmfRelEntropy_eq_zero_iff] at h0
    exact h0
  · split_ifs with hx
    · rw [(pmfRelEntropy_eq_zero_iff _ _).2 (h x hx), mul_zero]
    · rfl

/-- Finiteness characterization of `edgeIncompatibility` in terms of edge pair marginals. -/
theorem edgeIncompatibility_ne_top_iff {N E : Type*} {val : N → Type*} [∀ X, Fintype (val X)]
    (U : UnweightedPDG N E val) (μ : PMF (World val)) (e : E) :
    edgeIncompatibility U μ e ≠ ⊤ ↔
      ∀ (x : val (U.src e)) (y : val (U.tgt e)),
        μ.map (U.edgeProj e) (x, y) ≠ 0 → U.cpd e x y ≠ 0 := by
  classical
  rw [edgeIncompatibility_def, ENNReal.sum_ne_top]
  refine ⟨fun h x y hxy ↦ ?_, fun h x _ ↦ ?_⟩
  · have hx : μ.map (worldCoord val (U.src e)) x ≠ 0 := fun hx0 ↦
      hxy (map_edgeProj_eq_zero_of_map_src_eq_zero U.toPDGMultigraph μ e x hx0 y)
    have hterm := h x (Finset.mem_univ x)
    rw [dite_eq_left hx] at hterm
    have hkl : pmfRelEntropy (edgeCondPMF U.toPDGMultigraph μ e x hx) (U.cpd e x) ≠ ⊤ :=
      (ENNReal.lt_top_of_mul_ne_top_right hterm hx).ne
    have hsub := (pmfRelEntropy_ne_top_iff _ _).1 hkl
    refine hsub (?_ : y ∈ (edgeCondPMF U.toPDGMultigraph μ e x hx).support)
    rw [PMF.mem_support_iff]; intro hy0
    apply hxy; rw [map_edgeProj_eq_mul_edgeCondPMF U.toPDGMultigraph μ e x hx y, hy0, mul_zero]
  · split_ifs with hx
    · refine ENNReal.mul_ne_top ((μ.map (worldCoord val (U.src e))).apply_ne_top x) ?_
      rw [pmfRelEntropy_ne_top_iff]
      intro y hy; rw [PMF.mem_support_iff] at hy ⊢
      refine h x y ?_
      rw [map_edgeProj_eq_mul_edgeCondPMF U.toPDGMultigraph μ e x hx y]
      exact mul_ne_zero hx hy
    · exact ENNReal.zero_ne_top

/-- Real-valued sum formula for `edgeIncompatibility U μ e` when it is finite (`≠ ⊤`). -/
theorem toReal_edgeIncompatibility_of_ne_top {N E : Type*} {val : N → Type*}
    [∀ X, Fintype (val X)] (U : UnweightedPDG N E val) (μ : PMF (World val)) (e : E)
    (hfin : edgeIncompatibility U μ e ≠ ⊤) :
    (edgeIncompatibility U μ e).toReal =
      ∑ x : val (U.src e), ∑ y : val (U.tgt e),
        if hx : μ.map (worldCoord val (U.src e)) x ≠ 0 then
          (μ.map (U.edgeProj e) (x, y)).toReal *
            Real.log ((edgeCondPMF U.toPDGMultigraph μ e x hx y).toReal / (U.cpd e x y).toReal)
        else 0 := by
  classical
  have hsupp := (edgeIncompatibility_ne_top_iff U μ e).1 hfin
  rw [edgeIncompatibility_def, ENNReal.sum_ne_top] at hfin
  rw [edgeIncompatibility_def, ENNReal.toReal_sum fun x hx_mem ↦ hfin x hx_mem]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : μ.map (worldCoord val (U.src e)) x ≠ 0
  · rw [dite_eq_left hx, ENNReal.toReal_mul, toReal_pmfRelEntropy_of_support_subset,
      Finset.mul_sum]
    · refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [dite_eq_left hx, toReal_map_edgeProj_eq_mul_edgeCondPMF U.toPDGMultigraph μ e x hx y,
        mul_assoc]
    · intro y hy; rw [PMF.mem_support_iff] at hy ⊢
      refine hsupp x y ?_
      rw [map_edgeProj_eq_mul_edgeCondPMF U.toPDGMultigraph μ e x hx y]
      exact mul_ne_zero hx hy
  · rw [dite_eq_right hx, ENNReal.toReal_zero]
    exact (Finset.sum_eq_zero fun y _ ↦ dite_eq_right hx).symm

/-- Reference pair distribution $\mu_X \otimes \mathbf{p}_e$ along an edge $e : X \to Y$. -/
@[expose]
def edgeRefPMF {N E : Type*} {val : N → Type*} (U : UnweightedPDG N E val)
    (μ : PMF (World val)) (e : E) : PMF (val (U.src e) × val (U.tgt e)) :=
  (μ.map (worldCoord val (U.src e))).bind fun x ↦ (U.cpd e x).map fun y ↦ (x, y)

/-- Pointwise evaluation of `edgeRefPMF` as $\mu(X = x)\,\mathbf{p}_e(y \mid x)$. -/
@[simp, grind =]
theorem edgeRefPMF_apply {N E : Type*} {val : N → Type*} (U : UnweightedPDG N E val)
    (μ : PMF (World val)) (e : E) (x : val (U.src e)) (y : val (U.tgt e)) :
    edgeRefPMF U μ e (x, y) = μ.map (worldCoord val (U.src e)) x * U.cpd e x y := by
  classical
  rw [edgeRefPMF, PMF.bind_apply, tsum_eq_single x]
  · rw [PMF.map_apply (fun y' ↦ (x, y')), tsum_eq_single y]
    · simp
    · intro y' hy'; simp [hy'.symm]
  · intro x' hx'
    have h0 : (U.cpd e x').map (fun y' ↦ (x', y')) (x, y) = 0 := by
      rw [PMF.map_apply, tsum_eq_zero_iff]; intro y'; simp [hx'.symm]
    rw [h0, mul_zero]

/-- Characterization of `edgeIncompatibility` as the joint-vs-reference relative entropy
$D(\mu_{X,Y} \Vert \mu_X \otimes \mathbf{p}_e)$. -/
theorem edgeIncompatibility_eq_pmfRelEntropy {N E : Type*} {val : N → Type*}
    [∀ X, Fintype (val X)] (U : UnweightedPDG N E val) (μ : PMF (World val)) (e : E) :
    edgeIncompatibility U μ e =
      pmfRelEntropy (μ.map (U.edgeProj e)) (edgeRefPMF U μ e) := by
  classical
  have hfin_iff : edgeIncompatibility U μ e ≠ ⊤ ↔
      pmfRelEntropy (μ.map (U.edgeProj e)) (edgeRefPMF U μ e) ≠ ⊤ := by
    rw [edgeIncompatibility_ne_top_iff, pmfRelEntropy_ne_top_iff]
    refine ⟨fun h ⟨x, y⟩ hxy ↦ ?_, fun h x y hxy hcpd ↦ ?_⟩
    · rw [PMF.mem_support_iff] at hxy ⊢
      rw [edgeRefPMF_apply]
      have hx : μ.map (worldCoord val (U.src e)) x ≠ 0 := fun hx0 ↦
        hxy (map_edgeProj_eq_zero_of_map_src_eq_zero U.toPDGMultigraph μ e x hx0 y)
      exact mul_ne_zero hx (h x y hxy)
    · have hmem : (x, y) ∈ (edgeRefPMF U μ e).support := h hxy
      rw [PMF.mem_support_iff, edgeRefPMF_apply, hcpd, mul_zero] at hmem
      exact hmem rfl
  by_cases hfin : edgeIncompatibility U μ e = ⊤
  · rw [hfin]; symm; by_contra hne; exact (hfin_iff.2 hne) hfin
  · have hfin2 := hfin_iff.1 hfin
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_toReal hfin2]
    congr 1
    rw [toReal_edgeIncompatibility_of_ne_top U μ e hfin,
      toReal_pmfRelEntropy_of_support_subset ((pmfRelEntropy_ne_top_iff _ _).1 hfin2),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hx : μ.map (worldCoord val (U.src e)) x ≠ 0
    · rw [dite_eq_left hx, edgeRefPMF_apply, ENNReal.toReal_mul,
        toReal_map_edgeProj_eq_mul_edgeCondPMF U.toPDGMultigraph μ e x hx y]
      have hx_pos : 0 < (μ.map (worldCoord val (U.src e)) x).toReal :=
        ENNReal.toReal_pos hx ((μ.map (worldCoord val (U.src e))).apply_ne_top x)
      rw [mul_div_mul_left _ _ hx_pos.ne']
    · have hxy0 := map_edgeProj_eq_zero_of_map_src_eq_zero U.toPDGMultigraph μ e x (not_not.1 hx) y
      rw [dite_eq_right hx]; simp [hxy0]

end RelEntropyAndEdge

/-! ### 2. Basic Properties of `incompatibility`, `score`, and Proposition 3.1 -/

section IncompatibilityAndProp31

/-- `NonnegPDG.incompatibility` never takes the value `⊥`. -/
@[simp]
theorem NonnegPDG.incompatibility_ne_bot {N E : Type*} [Fintype E] {val : N → Type*}
    [∀ X, Fintype (val X)] (M : NonnegPDG N E val) (μ : PMF (World val)) :
    M.incompatibility μ ≠ ⊥ := by
  rw [NonnegPDG.incompatibility_def]
  exact EReal.coe_ennreal_ne_bot _

/-- `PDG.incompatibility` never takes the value `⊥`. -/
theorem PDG.incompatibility_ne_bot {N E : Type*} [Fintype E] {val : N → Type*}
    [∀ X, Fintype (val X)] (M : PDG N E val) (μ : PMF (World val)) :
    M.incompatibility μ ≠ ⊥ := by
  rw [PDG.incompatibility_def]
  exact M.toNonnegPDG.incompatibility_ne_bot μ

/-- `NonnegPDG.incompatibility` is always nonnegative (`0 ≤ M.incompatibility μ`). -/
theorem NonnegPDG.incompatibility_nonneg {N E : Type*} [Fintype E] {val : N → Type*}
    [∀ X, Fintype (val X)] (M : NonnegPDG N E val) (μ : PMF (World val)) :
    0 ≤ M.incompatibility μ := by
  rw [NonnegPDG.incompatibility_def]
  exact EReal.coe_ennreal_nonneg _

/-- `PDG.incompatibility` is always nonnegative (`0 ≤ M.incompatibility μ`). -/
theorem PDG.incompatibility_nonneg {N E : Type*} [Fintype E] {val : N → Type*}
    [∀ X, Fintype (val X)] (M : PDG N E val) (μ : PMF (World val)) :
    0 ≤ M.incompatibility μ := by
  rw [PDG.incompatibility_def]
  exact M.toNonnegPDG.incompatibility_nonneg μ

/-- `NonnegPDG.score` never takes the value `⊥`. -/
theorem NonnegPDG.score_ne_bot {N E : Type*} [Fintype E] {val : N → Type*}
    [∀ X, Fintype (val X)] [Fintype (World val)] (M : NonnegPDG N E val) (γ : ℝ)
    (μ : PMF (World val)) :
    M.score γ μ ≠ ⊥ := by
  rw [NonnegPDG.score_def]
  exact EReal.add_ne_bot_iff.2 ⟨M.incompatibility_ne_bot μ, EReal.coe_ne_bot _⟩

/-- `PDG.score` never takes the value `⊥`. -/
theorem PDG.score_ne_bot {N E : Type*} [Fintype E] {val : N → Type*}
    [∀ X, Fintype (val X)] [Fintype (World val)] (M : PDG N E val) (γ : ℝ)
    (μ : PMF (World val)) :
    M.score γ μ ≠ ⊥ := by
  rw [PDG.score_def]
  exact M.toNonnegPDG.score_ne_bot γ μ

/-- `NonnegPDG.incompatibility` vanishes iff $\mu \in [\![\mathcal{M}]\!]_{\mathrm{sd}}$ when
every edge reliability weight satisfies $\beta_e > 0$. -/
theorem NonnegPDG.incompatibility_eq_zero_iff {N E : Type*} [Fintype E] {val : N → Type*}
    [∀ X, Fintype (val X)] (M : NonnegPDG N E val) (hβ : ∀ e, 0 < M.beta e)
    (μ : PMF (World val)) :
    M.incompatibility μ = 0 ↔ μ ∈ M.setSemantics := by
  rw [NonnegPDG.incompatibility_def, EReal.coe_ennreal_eq_zero,
    NonnegPDG.incompatibilityENNReal_def, Finset.sum_eq_zero_iff, NonnegPDG.mem_setSemantics_iff]
  refine ⟨fun h e ↦ ?_, fun h e _ ↦ ?_⟩
  · have h0 := h e (Finset.mem_univ e)
    rw [mul_eq_zero, or_iff_right (ENNReal.ofReal_ne_zero_iff.2 (hβ e)),
      edgeIncompatibility_eq_zero_iff] at h0
    exact h0
  · rw [(edgeIncompatibility_eq_zero_iff M.toUnweightedPDG μ e).2 (h e), mul_zero]

/-- `PDG.incompatibility` vanishes iff $\mu \in [\![\mathcal{M}]\!]_{\mathrm{sd}}$. -/
@[grind =]
theorem PDG.incompatibility_eq_zero_iff {N E : Type*} [Fintype E] {val : N → Type*}
    [∀ X, Fintype (val X)] (M : PDG N E val) (μ : PMF (World val)) :
    M.incompatibility μ = 0 ↔ μ ∈ M.setSemantics := by
  rw [PDG.incompatibility_def, PDG.mem_setSemantics_iff,
    M.toNonnegPDG.incompatibility_eq_zero_iff M.beta_pos μ, NonnegPDG.mem_setSemantics_iff,
    PDG.toNonnegPDG_toUnweightedPDG]

/-- At $\gamma = 0$, `NonnegPDG.score 0 μ` reduces to `M.incompatibility μ`. -/
@[grind =]
theorem NonnegPDG.score_zero {N E : Type*} [Fintype E] {val : N → Type*}
    [∀ X, Fintype (val X)] [Fintype (World val)] (M : NonnegPDG N E val)
    (μ : PMF (World val)) :
    M.score 0 μ = M.incompatibility μ := by
  rw [NonnegPDG.score_def, zero_mul, EReal.coe_zero, add_zero]

/-- At $\gamma = 0$, `PDG.score 0 μ` reduces to `M.incompatibility μ`. -/
@[grind =]
theorem PDG.score_zero {N E : Type*} [Fintype E] {val : N → Type*}
    [∀ X, Fintype (val X)] [Fintype (World val)] (M : PDG N E val) (μ : PMF (World val)) :
    M.score 0 μ = M.incompatibility μ := by
  rw [PDG.score_def, PDG.incompatibility_def]
  exact M.toNonnegPDG.score_zero μ

/-- **Proposition 3.1 for `NonnegPDG`**: when $\beta_L > 0$ for all
edges, $[\![\mathcal{M}]\!]_{\mathrm{sd}} = \{\mu \mid [\![\mathcal{M}]\!]_0(\mu) = 0\}$. -/
theorem NonnegPDG.setSemantics_eq_score_zero_zero_set {N E : Type*} [Fintype E]
    {val : N → Type*} [∀ X, Fintype (val X)] [Fintype (World val)] (M : NonnegPDG N E val)
    (hβ : ∀ e, 0 < M.beta e) :
    M.setSemantics = {μ : PMF (World val) | M.score 0 μ = 0} := by
  ext μ; simp [M.incompatibility_eq_zero_iff hβ]

/-- **Proposition 3.1**:
$[\![\mathcal{M}]\!]_{\mathrm{sd}} = \{\mu \mid [\![\mathcal{M}]\!]_0(\mu) = 0\}$. -/
theorem PDG.setSemantics_eq_score_zero_zero_set {N E : Type*} [Fintype E] {val : N → Type*}
    [∀ X, Fintype (val X)] [Fintype (World val)] (M : PDG N E val) :
    M.setSemantics = {μ : PMF (World val) | M.score 0 μ = 0} := by
  ext μ; simp only [Set.mem_ofPred_eq, PDG.score_zero, PDG.incompatibility_eq_zero_iff]

end IncompatibilityAndProp31

/-! ### 3. Convexity of Incompatibility (Lemma A.1) -/

section ConvexityOfIncompatibility

private lemma pmf_map_mix {α β : Type*} {a b : ℝ≥0} (hab : a + b = 1) (p₁ p₂ : PMF α)
    (f : α → β) :
    (p₁.mix hab p₂).map f = (p₁.map f).mix hab (p₂.map f) := by
  ext z
  simp only [PMF.map_apply, PMF.mix_apply, ← ENNReal.tsum_mul_left, ← tsum_add]
  exact tsum_congr fun w ↦ by split_ifs <;> simp

private lemma edgeRefPMF_mix {N E : Type*} {val : N → Type*} (U : UnweightedPDG N E val)
    {a b : ℝ≥0} (hab : a + b = 1) (μ₁ μ₂ : PMF (World val)) (e : E) :
    edgeRefPMF U (μ₁.mix hab μ₂) e =
      (edgeRefPMF U μ₁ e).mix hab (edgeRefPMF U μ₂ e) := by
  ext ⟨x, y⟩
  have hmarg : (μ₁.mix hab μ₂).map (worldCoord val (U.src e)) x =
      (a : ℝ≥0∞) * μ₁.map (worldCoord val (U.src e)) x +
        (b : ℝ≥0∞) * μ₂.map (worldCoord val (U.src e)) x := by
    simp only [PMF.map_apply, PMF.mix_apply, ← ENNReal.tsum_mul_left, ← tsum_add]
    exact tsum_congr fun w ↦ by split_ifs <;> simp
  simp only [edgeRefPMF_apply, PMF.mix_apply, hmarg, add_mul, mul_assoc]

/-- Convexity of per-edge incompatibility with respect to convex mixtures of joint
distributions. -/
theorem edgeIncompatibility_mix_le {N E : Type*} {val : N → Type*} [∀ X, Fintype (val X)]
    (U : UnweightedPDG N E val) {a b : ℝ≥0} (hab : a + b = 1) (μ₁ μ₂ : PMF (World val)) (e : E) :
    edgeIncompatibility U (μ₁.mix hab μ₂) e ≤
      (a : ℝ≥0∞) * edgeIncompatibility U μ₁ e + (b : ℝ≥0∞) * edgeIncompatibility U μ₂ e := by
  rw [edgeIncompatibility_eq_pmfRelEntropy, edgeIncompatibility_eq_pmfRelEntropy,
    edgeIncompatibility_eq_pmfRelEntropy, pmf_map_mix, edgeRefPMF_mix]
  exact pmfRelEntropy_smul_add_smul_le hab _ _ _ _

/-- **Lemma A.1 in `ℝ≥0∞`**:
$\mathrm{Inc}_{\mathcal{M}}(a \mu_1 + b \mu_2) \le
a\,\mathrm{Inc}_{\mathcal{M}}(\mu_1) + b\,\mathrm{Inc}_{\mathcal{M}}(\mu_2)$. -/
theorem NonnegPDG.incompatibilityENNReal_mix_le {N E : Type*} [Fintype E] {val : N → Type*}
    [∀ X, Fintype (val X)] (M : NonnegPDG N E val) {a b : ℝ≥0} (hab : a + b = 1)
    (μ₁ μ₂ : PMF (World val)) :
    M.incompatibilityENNReal (μ₁.mix hab μ₂) ≤
      (a : ℝ≥0∞) * M.incompatibilityENNReal μ₁ + (b : ℝ≥0∞) * M.incompatibilityENNReal μ₂ := by
  simp only [NonnegPDG.incompatibilityENNReal_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  calc ENNReal.ofReal (M.beta e) * edgeIncompatibility M.toUnweightedPDG (μ₁.mix hab μ₂) e
      ≤ ENNReal.ofReal (M.beta e) *
          ((a : ℝ≥0∞) * edgeIncompatibility M.toUnweightedPDG μ₁ e +
            (b : ℝ≥0∞) * edgeIncompatibility M.toUnweightedPDG μ₂ e) :=
        mul_le_mul_right (edgeIncompatibility_mix_le M.toUnweightedPDG hab μ₁ μ₂ e) _
    _ = (a : ℝ≥0∞) * (ENNReal.ofReal (M.beta e) * edgeIncompatibility M.toUnweightedPDG μ₁ e) +
          (b : ℝ≥0∞) *
            (ENNReal.ofReal (M.beta e) * edgeIncompatibility M.toUnweightedPDG μ₂ e) := by
        ring

/-- **Lemma A.1 for `NonnegPDG`**. -/
theorem NonnegPDG.incompatibility_mix_le {N E : Type*} [Fintype E] {val : N → Type*}
    [∀ X, Fintype (val X)] (M : NonnegPDG N E val) {a b : ℝ≥0} (hab : a + b = 1)
    (μ₁ μ₂ : PMF (World val)) :
    M.incompatibility (μ₁.mix hab μ₂) ≤
      ((a : ℝ) : EReal) * M.incompatibility μ₁ + ((b : ℝ) : EReal) * M.incompatibility μ₂ := by
  have h := EReal.coe_ennreal_le_coe_ennreal_iff.2 (M.incompatibilityENNReal_mix_le hab μ₁ μ₂)
  rw [EReal.coe_ennreal_add, EReal.coe_ennreal_mul, EReal.coe_ennreal_mul,
    ENNReal.coe_nnreal_eq, EReal.coe_ennreal_ofReal, max_eq_left a.coe_nonneg,
    ENNReal.coe_nnreal_eq, EReal.coe_ennreal_ofReal, max_eq_left b.coe_nonneg] at h
  simp only [NonnegPDG.incompatibility_def]
  exact h

/-- **Lemma A.1**: incompatibility $\mathrm{Inc}_{\mathcal{M}}(\mu)$ is a
convex function of $\mu$. -/
theorem PDG.incompatibility_mix_le {N E : Type*} [Fintype E] {val : N → Type*}
    [∀ X, Fintype (val X)] (M : PDG N E val) {a b : ℝ≥0} (hab : a + b = 1)
    (μ₁ μ₂ : PMF (World val)) :
    M.incompatibility (μ₁.mix hab μ₂) ≤
      ((a : ℝ) : EReal) * M.incompatibility μ₁ + ((b : ℝ) : EReal) * M.incompatibility μ₂ := by
  simp only [PDG.incompatibility_def]
  exact M.toNonnegPDG.incompatibility_mix_le hab μ₁ μ₂

end ConvexityOfIncompatibility

/-! ### 4. Score Expectation Breakdown (Proposition 4.6) -/

section ExpectationBreakdown

/-- Pointwise real-valued formula for `PMF.map` on a finite type. -/
theorem toReal_pmf_map_eq_sum {α β : Type*} [Fintype α] [DecidableEq β] (p : PMF α) (f : α → β)
    (y : β) :
    (p.map f y).toReal = ∑ x : α, if y = f x then (p x).toReal else 0 := by
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun x _ ↦ by
    split_ifs <;> [exact p.apply_ne_top x; exact ENNReal.zero_ne_top]]
  exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> rfl

/-- Real measure of a singleton under `(p.toMeasure).map f` on finite types. -/
theorem toReal_pmf_toMeasure_map_singleton {α β : Type*} [Finite α]
    [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α]
    [DiscreteMeasurableSpace β] (p : PMF α) (f : α → β) (y : β) :
    (p.toMeasure.map f).real {y} = (p.map f y).toReal := by
  classical
  have _ : Fintype α := Fintype.ofFinite α
  rw [measureReal_def, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    p.toMeasure_apply (s := f ⁻¹' {y}) MeasurableSet.of_discrete, tsum_fintype,
    ENNReal.toReal_sum fun x _ ↦ by
      by_cases h : x ∈ f ⁻¹' {y}
      · rw [Set.indicator_of_mem h]; exact p.apply_ne_top x
      · rw [Set.indicator_of_notMem h]; exact ENNReal.zero_ne_top,
    toReal_pmf_map_eq_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h : y = f x
  · have hm : x ∈ f ⁻¹' {y} := h.symm
    rw [Set.indicator_of_mem hm, ite_eq_left_iff.mpr fun hne ↦ absurd h hne]
  · have hm : x ∉ f ⁻¹' {y} := fun hx ↦ h hx.symm
    rw [Set.indicator_of_notMem hm, ENNReal.toReal_zero,
      ite_eq_right_iff.mpr fun heq ↦ absurd heq h]

private lemma sum_edgeProj_mul_eq_sum_world {N E : Type*} {val : N → Type*}
    [∀ X, Fintype (val X)] [Fintype (World val)] (G : PDGMultigraph N E val)
    (μ : PMF (World val)) (e : E) (f : val (G.src e) → val (G.tgt e) → ℝ) :
    (∑ x : val (G.src e), ∑ y : val (G.tgt e),
      (μ.map (G.edgeProj e) (x, y)).toReal * f x y) =
    ∑ w : World val, (μ w).toReal * f (w (G.src e)) (w (G.tgt e)) := by
  classical
  rw [← Fintype.sum_prod_type (f := fun z : val (G.src e) × val (G.tgt e) ↦
    (μ.map (G.edgeProj e) z).toReal * f z.1 z.2)]
  simp_rw [toReal_pmf_map_eq_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Finset.sum_eq_single_of_mem (G.edgeProj e w) (Finset.mem_univ _)]
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, PDGMultigraph.edgeProj_apply]
  · intro z _ hz
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz, zero_mul]

private lemma edgeCondEntropy_eq_sum_world {N E : Type*} {val : N → Type*}
    [∀ X, Fintype (val X)] [Fintype (World val)] (G : PDGMultigraph N E val)
    (μ : PMF (World val)) (e : E) :
    edgeCondEntropy G μ e =
      ∑ w : World val, (μ w).toReal *
        if hx : μ.map (worldCoord val (G.src e)) (w (G.src e)) ≠ 0 then
          -Real.log (edgeCondPMF G μ e (w (G.src e)) hx (w (G.tgt e))).toReal
        else 0 := by
  classical
  let _ : MeasurableSpace (World val) := ⊤
  let _ : MeasurableSpace (val (G.tgt e)) := ⊤
  let _ : MeasurableSpace (val (G.src e)) := ⊤
  rw [← sum_edgeProj_mul_eq_sum_world G μ e (fun x y ↦
    if hx : μ.map (worldCoord val (G.src e)) x ≠ 0 then
      -Real.log (edgeCondPMF G μ e x hx y).toReal
    else 0)]
  rw [edgeCondEntropy_def, condEntropyRVReal_def, condEntropyReal_def]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  set P : Measure (val (G.tgt e) × val (G.src e)) :=
    (μ.toMeasure).map (fun w ↦ (worldCoord val (G.tgt e) w, worldCoord val (G.src e) w))
  have hP_yx : P.real {(y, x)} = (μ.map (G.edgeProj e) (x, y)).toReal := by
    rw [toReal_pmf_toMeasure_map_singleton μ
      (fun w ↦ (worldCoord val (G.tgt e) w, worldCoord val (G.src e) w)) (y, x),
      toReal_pmf_map_eq_sum]
    conv_rhs => rw [toReal_pmf_map_eq_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hiff : (y, x) = (worldCoord val (G.tgt e) w, worldCoord val (G.src e) w) ↔
        (x, y) = G.edgeProj e w := by simp [PDGMultigraph.edgeProj_apply, and_comm]
    by_cases h : (x, y) = G.edgeProj e w
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd (hiff.2 h) hn,
        ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
    · rw [ite_eq_right_iff.mpr fun hp ↦ absurd (hiff.1 hp) h,
        ite_eq_right_iff.mpr fun hp ↦ absurd hp h]
  have hP_x : P.snd.real {x} = (μ.map (worldCoord val (G.src e)) x).toReal := by
    rw [Measure.snd, Measure.map_map Measurable.of_discrete Measurable.of_discrete,
      toReal_pmf_toMeasure_map_singleton μ _ x]; rfl
  rw [hP_yx, hP_x]
  by_cases hx : μ.map (worldCoord val (G.src e)) x ≠ 0
  · rw [dite_eq_left hx, toReal_map_edgeProj_eq_mul_edgeCondPMF G μ e x hx y]
    set px := (μ.map (worldCoord val (G.src e)) x).toReal
    set qyx := (edgeCondPMF G μ e x hx y).toReal
    have hpx_pos : 0 < px :=
      ENNReal.toReal_pos hx ((μ.map (worldCoord val (G.src e))).apply_ne_top x)
    by_cases hq0 : qyx = 0
    · simp [hq0]
    · rw [div_mul_cancel_left₀ hpx_pos.ne', Real.log_inv, mul_neg]
  · have hx0 : (μ.map (worldCoord val (G.src e)) x).toReal = 0 := by simp [not_not.1 hx]
    rw [dite_eq_right hx, hx0, zero_div, Real.log_zero, mul_zero]

/-- **Proposition 4.6 for
`NonnegPDG`**: when $\mathrm{Inc}_{\mathcal{M}}(\mu) < \infty$, the real score decomposes into the
$\mu$-expectation of log-likelihood, local edge regularization, and global world entropy. -/
theorem NonnegPDG.toReal_score_eq_expectation_breakdown {N E : Type*} [Fintype E]
    {val : N → Type*} [∀ X, Fintype (val X)] [Fintype (World val)] (M : NonnegPDG N E val)
    (γ : ℝ) {μ : PMF (World val)} (hfin : M.incompatibility μ ≠ ⊤) :
    (M.score γ μ).toReal =
      ∑ w : World val, (μ w).toReal *
        ((∑ e : E,
          (M.beta e * (-Real.log (M.cpd e (w (M.src e)) (w (M.tgt e))).toReal) +
            if hx : μ.map (worldCoord val (M.src e)) (w (M.src e)) ≠ 0 then
              (M.alpha e * γ - M.beta e) *
                (-Real.log (edgeCondPMF M.toPDGMultigraph μ e (w (M.src e)) hx
                  (w (M.tgt e))).toReal)
            else 0)) -
          γ * (-Real.log (μ w).toReal)) := by
  classical
  have hfin_enn : M.incompatibilityENNReal μ ≠ ⊤ := by
    rw [NonnegPDG.incompatibility_def] at hfin; simpa using hfin
  rw [NonnegPDG.score_def, EReal.toReal_add hfin (M.incompatibility_ne_bot μ)
    (EReal.coe_ne_top _) (EReal.coe_ne_bot _), EReal.toReal_coe,
    NonnegPDG.incompatibility_def, EReal.toReal_coe_ennreal]
  rw [NonnegPDG.incompatibilityENNReal_def, ENNReal.sum_ne_top] at hfin_enn
  rw [NonnegPDG.incompatibilityENNReal_def, ENNReal.toReal_sum fun e he ↦ hfin_enn e he,
    NonnegPDG.infoDeficiency_def, worldEntropy_def, pmfShannonEntropyReal_def]
  have hedge : ∀ e : E,
      (ENNReal.ofReal (M.beta e) * edgeIncompatibility M.toUnweightedPDG μ e).toReal +
        γ * (M.alpha e * edgeCondEntropy M.toPDGMultigraph μ e) =
      ∑ w : World val, (μ w).toReal *
        (M.beta e * (-Real.log (M.cpd e (w (M.src e)) (w (M.tgt e))).toReal) +
          if hx : μ.map (worldCoord val (M.src e)) (w (M.src e)) ≠ 0 then
            (M.alpha e * γ - M.beta e) *
              (-Real.log (edgeCondPMF M.toPDGMultigraph μ e (w (M.src e)) hx
                (w (M.tgt e))).toReal)
          else 0) := fun e ↦ by
    rw [edgeCondEntropy_eq_sum_world M.toPDGMultigraph μ e]
    rcases (M.beta_nonneg e).eq_or_lt with hβ0 | hβ_pos
    · simp only [← hβ0, ENNReal.ofReal_zero, zero_mul, ENNReal.toReal_zero, zero_add]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      split_ifs <;> ring
    · have hterm := hfin_enn e (Finset.mem_univ e)
      have he_fin : edgeIncompatibility M.toUnweightedPDG μ e ≠ ⊤ :=
        (ENNReal.lt_top_of_mul_ne_top_right hterm (ENNReal.ofReal_ne_zero_iff.2 hβ_pos)).ne
      have hce :
          γ * (M.alpha e * ∑ w : World val, (μ w).toReal *
            if hx : μ.map (worldCoord val (M.src e)) (w (M.src e)) ≠ 0 then
              -Real.log (edgeCondPMF M.toPDGMultigraph μ e (w (M.src e)) hx
                (w (M.tgt e))).toReal
            else 0) =
          ∑ x : val (M.src e), ∑ y : val (M.tgt e),
            (μ.map (M.edgeProj e) (x, y)).toReal *
              (γ * (M.alpha e * if hx : μ.map (worldCoord val (M.src e)) x ≠ 0 then
                -Real.log (edgeCondPMF M.toPDGMultigraph μ e x hx y).toReal
              else 0)) := by
        rw [sum_edgeProj_mul_eq_sum_world M.toPDGMultigraph μ e, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ ↦ by ring
      conv_rhs => enter [2, w]; rw [mul_add]
      rw [hce, Finset.sum_add_distrib,
        ← sum_edgeProj_mul_eq_sum_world M.toPDGMultigraph μ e (fun x y ↦
          M.beta e * (-Real.log (M.cpd e x y).toReal)),
        ← sum_edgeProj_mul_eq_sum_world M.toPDGMultigraph μ e (fun x y ↦
          if hx : μ.map (worldCoord val (M.src e)) x ≠ 0 then
            (M.alpha e * γ - M.beta e) *
              (-Real.log (edgeCondPMF M.toPDGMultigraph μ e x hx y).toReal)
          else 0),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (M.beta_nonneg e),
        toReal_edgeIncompatibility_of_ne_top M.toUnweightedPDG μ e he_fin]
      simp only [Finset.mul_sum]
      rw [← Finset.sum_add_distrib (s := Finset.univ), ← Finset.sum_add_distrib (s := Finset.univ)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_add_distrib (s := Finset.univ), ← Finset.sum_add_distrib (s := Finset.univ)]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hx : μ.map (worldCoord val (M.src e)) x ≠ 0
      · rw [dite_eq_left hx, dite_eq_left hx, dite_eq_left hx,
          toReal_map_edgeProj_eq_mul_edgeCondPMF M.toPDGMultigraph μ e x hx y]
        set qyx := (edgeCondPMF M.toPDGMultigraph μ e x hx y).toReal
        set rxy := (M.cpd e x y).toReal
        by_cases hq0 : qyx = 0
        · simp [hq0]
        · have hr_ne : rxy ≠ 0 := by
            have hsupp := (edgeIncompatibility_ne_top_iff M.toUnweightedPDG μ e).1 he_fin x y
            have hxy_ne : μ.map (M.edgeProj e) (x, y) ≠ 0 := by
              rw [map_edgeProj_eq_mul_edgeCondPMF M.toPDGMultigraph μ e x hx y]
              exact mul_ne_zero hx fun h0 ↦ hq0 (by simp [qyx, h0])
            exact (ENNReal.toReal_pos (hsupp hxy_ne) ((M.cpd e x).apply_ne_top y)).ne'
          rw [Real.log_div hq0 hr_ne]; ring
      · have hxy0 :=
          map_edgeProj_eq_zero_of_map_src_eq_zero M.toPDGMultigraph μ e x (not_not.1 hx) y
        rw [dite_eq_right hx, dite_eq_right hx]; simp [hxy0]
  rw [mul_sub, Finset.mul_sum, ← add_sub_assoc, ← Finset.sum_add_distrib]
  simp_rw [hedge]
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [← Finset.mul_sum, Real.negMulLog, mul_sub]
  ring

/-- **Proposition 4.6**:
expectation breakdown of `PDG.score`. -/
theorem PDG.toReal_score_eq_expectation_breakdown {N E : Type*} [Fintype E] {val : N → Type*}
    [∀ X, Fintype (val X)] [Fintype (World val)] (M : PDG N E val) (γ : ℝ)
    {μ : PMF (World val)} (hfin : M.incompatibility μ ≠ ⊤) :
    (M.score γ μ).toReal =
      ∑ w : World val, (μ w).toReal *
        ((∑ e : E,
          (M.beta e * (-Real.log (M.cpd e (w (M.src e)) (w (M.tgt e))).toReal) +
            if hx : μ.map (worldCoord val (M.src e)) (w (M.src e)) ≠ 0 then
              (M.alpha e * γ - M.beta e) *
                (-Real.log (edgeCondPMF M.toPDGMultigraph μ e (w (M.src e)) hx
                  (w (M.tgt e))).toReal)
            else 0)) -
          γ * (-Real.log (μ w).toReal)) := by
  rw [PDG.incompatibility_def] at hfin; rw [PDG.score_def]
  exact M.toNonnegPDG.toReal_score_eq_expectation_breakdown γ hfin

end ExpectationBreakdown

end Papers.arxiv_2012_10800

end
