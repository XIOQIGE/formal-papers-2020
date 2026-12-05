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

public import Papers.arxiv_2012_10800.Defs
public import Mathlib.Data.EReal.Operations

import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Probabilistic Dependency Graphs: Scoring and Optimal-Distribution Semantics Definitions

This module formalizes the scoring semantics and optimal-distribution semantics definitions for
Probabilistic Dependency Graphs (PDGs) under standard Lean axioms, corresponding to Subsections 3.2
and 3.3 (together with the $\alpha$-weighted information deficiency in Section 4.3) of
Oliver Richardson and Joseph Y. Halpern, *Probabilistic Dependency Graphs* (`arXiv:2012.10800v1`).

## Main declarations

- `Papers.arxiv_2012_10800.pmfRelEntropy`,
  `Papers.arxiv_2012_10800.edgeIncompatibility`,
  `Papers.arxiv_2012_10800.NonnegPDG.incompatibility`,
  `Papers.arxiv_2012_10800.PDG.incompatibility`,
  `Papers.arxiv_2012_10800.PDG.inconsistency`: extended-real edge and global incompatibility
  $\mathrm{Inc}_{\mathcal{M}}(\mu) \in \overline{\mathbb{R}}$ and degree of inconsistency.
- `Papers.arxiv_2012_10800.PDGMultigraph.infoDeficiency`,
  `Papers.arxiv_2012_10800.NonnegPDG.infoDeficiency`,
  `Papers.arxiv_2012_10800.PDG.infoDeficiency`,
  `Papers.arxiv_2012_10800.NonnegPDG.score`, `Papers.arxiv_2012_10800.PDG.score`:
  unweighted and $\alpha$-weighted information deficiency $\mathrm{IDef}_{\mathcal{M}}(\mu)$ and
  scoring function $[\![\mathcal{M}]\!]_\gamma(\mu) = \mathrm{Inc}_{\mathcal{M}}(\mu) +
  \gamma\,\mathrm{IDef}_{\mathcal{M}}(\mu)$.
- `Papers.arxiv_2012_10800.NonnegPDG.optimalDists`,
  `Papers.arxiv_2012_10800.PDG.optimalDists`, `Papers.arxiv_2012_10800.TendstoPMF`,
  `Papers.arxiv_2012_10800.seqZeroLimit`, `Papers.arxiv_2012_10800.PDG.limitOptimalDists`:
  $\arg\min$ set $[\![\mathcal{M}]\!]_\gamma^*$ and sequential $\gamma \to 0^+$ limit set
  $\lim_{\gamma \to 0} [\![\mathcal{M}]\!]_\gamma^*$ with respect to pointwise convergence of
  finite probability mass functions.

## Source correspondence

In `pdg-arXiv-stripped.tex` (`arXiv:2012.10800v1`):
- Definition 3.2 (, lines 879–887) and degree of inconsistency (lines 1540,
  1832, 1935): `pmfRelEntropy`, `pmfRelEntropyEReal`, `edgeIncompatibility`,
  `NonnegPDG.incompatibility`, `PDG.incompatibility`, `PDG.inconsistency`.
- Definition 3.3 (, , lines 985–1000) and
  Equation (5) (, lines 1339–1342): `worldEntropy`, `edgeCondEntropy`,
  `PDGMultigraph.infoDeficiency`, `NonnegPDG.infoDeficiency`, `PDG.infoDeficiency`.
- Equation (2) (, lines 1037–1040) and Subsection 3.3 (lines 1056–1095):
  `NonnegPDG.score`, `PDG.score`, `NonnegPDG.optimalDists`, `PDG.optimalDists`, `TendstoPMF`,
  `seqZeroLimit`, `PDG.limitOptimalDists`.

## Formalization notes

See `## Formalization Notes` in `Papers/arxiv_2012_10800/README.md` for formalization notes on
positive sequences $\gamma_i > 0$ in `seqZeroLimit`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory InformationTheory Filter Set

namespace Papers.arxiv_2012_10800

/-! ### 1. Scoring Semantics: Incompatibility and Information Deficiency (Section 3.2) -/

/-- Extended-real relative entropy $D(p \Vert q) \in [0, \infty]$ between discrete probability mass
functions `p, q : PMF α`, defined via `InformationTheory.klDiv` on the discrete measurable space
`⊤`. When `p.support ⊆ q.support` on a finite type, this equals
$\sum_{w \in \mathrm{supp}(p)} p(w) \log(p(w)/q(w))$; otherwise it equals `⊤`. -/
def pmfRelEntropy {α : Type*} (p q : PMF α) : ℝ≥0∞ :=
  @InformationTheory.klDiv α ⊤ (@PMF.toMeasure α ⊤ p) (@PMF.toMeasure α ⊤ q)

/-- Definitional unfolding of `pmfRelEntropy`. -/
lemma pmfRelEntropy_def {α : Type*} (p q : PMF α) :
    pmfRelEntropy p q =
      @InformationTheory.klDiv α ⊤ (@PMF.toMeasure α ⊤ p) (@PMF.toMeasure α ⊤ q) := (rfl)

/-- Extended-real (`EReal`) relative entropy `(pmfRelEntropy p q : EReal)`. -/
def pmfRelEntropyEReal {α : Type*} (p q : PMF α) : EReal :=
  (pmfRelEntropy p q : EReal)

/-- Definitional unfolding of `pmfRelEntropyEReal`. -/
lemma pmfRelEntropyEReal_def {α : Type*} (p q : PMF α) :
    pmfRelEntropyEReal p q = (pmfRelEntropy p q : EReal) := (rfl)

/-- Expected conditional relative entropy
$\mathbb{E}_{x \sim \mu_X}\bigl[D(\mu(Y \mid X = x) \Vert \mathbf{p}_e(x))\bigr] \in [0, \infty]$
along an edge $e : X \to Y$ of an unweighted PDG. -/
def edgeIncompatibility {N E : Type*} {val : N → Type*} [∀ X, Fintype (val X)]
    (U : UnweightedPDG N E val) (μ : PMF (World val)) (e : E) : ℝ≥0∞ := by
  classical
  exact ∑ x : val (U.src e),
    if hx : μ.map (worldCoord val (U.src e)) x ≠ 0 then
      (μ.map (worldCoord val (U.src e)) x) *
        pmfRelEntropy (edgeCondPMF U.toPDGMultigraph μ e x hx) (U.cpd e x)
    else 0

/-- Definitional unfolding of `edgeIncompatibility`. -/
lemma edgeIncompatibility_def {N E : Type*} {val : N → Type*} [∀ X, Fintype (val X)]
    (U : UnweightedPDG N E val) (μ : PMF (World val)) (e : E) :
    edgeIncompatibility U μ e = (by
      classical
      exact ∑ x : val (U.src e),
        if hx : μ.map (worldCoord val (U.src e)) x ≠ 0 then
          (μ.map (worldCoord val (U.src e)) x) *
            pmfRelEntropy (edgeCondPMF U.toPDGMultigraph μ e x hx) (U.cpd e x)
        else 0) := (rfl)

/-- Definition 3.2: incompatibility
$\mathrm{Inc}_{\mathcal{M}}(\mu) \in [0, \infty]$ of a joint distribution $\mu$ with a `NonnegPDG`
$\mathcal{M}$, summing edge incompatibilities weighted by $\beta_L$ over all edges
$L \in \mathcal{E}$. -/
def NonnegPDG.incompatibilityENNReal {N E : Type*} [Fintype E] {val : N → Type*}
    [∀ X, Fintype (val X)] (M : NonnegPDG N E val) (μ : PMF (World val)) : ℝ≥0∞ :=
  ∑ e : E, ENNReal.ofReal (M.beta e) * edgeIncompatibility M.toUnweightedPDG μ e

/-- Definitional unfolding of `NonnegPDG.incompatibilityENNReal`. -/
lemma NonnegPDG.incompatibilityENNReal_def {N E : Type*} [Fintype E] {val : N → Type*}
    [∀ X, Fintype (val X)] (M : NonnegPDG N E val) (μ : PMF (World val)) :
    M.incompatibilityENNReal μ =
      ∑ e : E, ENNReal.ofReal (M.beta e) * edgeIncompatibility M.toUnweightedPDG μ e := (rfl)

/-- Definition 3.2: `EReal`-valued incompatibility
$\mathrm{Inc}_{\mathcal{M}}(\mu) \in \overline{\mathbb{R}}$ of a joint distribution $\mu$ with a
`NonnegPDG` $\mathcal{M}$. -/
def NonnegPDG.incompatibility {N E : Type*} [Fintype E] {val : N → Type*} [∀ X, Fintype (val X)]
    (M : NonnegPDG N E val) (μ : PMF (World val)) : EReal :=
  (M.incompatibilityENNReal μ : EReal)

/-- Definitional unfolding of `NonnegPDG.incompatibility`. -/
lemma NonnegPDG.incompatibility_def {N E : Type*} [Fintype E] {val : N → Type*}
    [∀ X, Fintype (val X)] (M : NonnegPDG N E val) (μ : PMF (World val)) :
    M.incompatibility μ = (M.incompatibilityENNReal μ : EReal) := (rfl)

/-- Definition 3.2: incompatibility
$\mathrm{Inc}_{\mathcal{M}}(\mu) \in \overline{\mathbb{R}}$ of a joint distribution $\mu$ with a
weighted PDG $\mathcal{M}$. -/
def PDG.incompatibility {N E : Type*} [Fintype E] {val : N → Type*} [∀ X, Fintype (val X)]
    (M : PDG N E val) (μ : PMF (World val)) : EReal :=
  M.toNonnegPDG.incompatibility μ

/-- Definitional unfolding of `PDG.incompatibility`. -/
lemma PDG.incompatibility_def {N E : Type*} [Fintype E] {val : N → Type*} [∀ X, Fintype (val X)]
    (M : PDG N E val) (μ : PMF (World val)) :
    M.incompatibility μ = M.toNonnegPDG.incompatibility μ := (rfl)

/-- Pointwise evaluation of `PDG.incompatibility`. -/
@[simp, grind =]
lemma PDG.incompatibility_apply {N E : Type*} [Fintype E] {val : N → Type*}
    [∀ X, Fintype (val X)] (M : PDG N E val) (μ : PMF (World val)) :
    M.incompatibility μ =
      ((∑ e : E, ENNReal.ofReal (M.beta e) * edgeIncompatibility M.toUnweightedPDG μ e : ℝ≥0∞) :
        EReal) := by
  rw [PDG.incompatibility_def, NonnegPDG.incompatibility_def,
    NonnegPDG.incompatibilityENNReal_def]; rfl

/-- Minimum possible incompatibility
$\mathrm{Inc}(\mathcal{M}) = \inf_\mu \mathrm{Inc}_{\mathcal{M}}(\mu)$ of a PDG $\mathcal{M}$ over
all joint distributions $\mu \in \Delta\mathcal{V}(\mathcal{M})$. -/
def PDG.inconsistency {N E : Type*} [Fintype E] {val : N → Type*} [∀ X, Fintype (val X)]
    (M : PDG N E val) : EReal :=
  ⨅ μ : PMF (World val), M.incompatibility μ

/-- Definitional unfolding of `PDG.inconsistency`. -/
lemma PDG.inconsistency_def {N E : Type*} [Fintype E] {val : N → Type*} [∀ X, Fintype (val X)]
    (M : PDG N E val) :
    M.inconsistency = ⨅ μ : PMF (World val), M.incompatibility μ := (rfl)

/-- Joint discrete Shannon entropy $\mathrm{H}(\mu) \in \mathbb{R}$ of a world distribution
$\mu \in \Delta\mathcal{V}(\mathcal{G})$, reusing `InformationTheory.pmfShannonEntropyReal`. -/
def worldEntropy {N : Type*} {val : N → Type*} [Fintype (World val)] (μ : PMF (World val)) : ℝ :=
  pmfShannonEntropyReal μ

/-- Definitional unfolding of `worldEntropy`. -/
lemma worldEntropy_def {N : Type*} {val : N → Type*} [Fintype (World val)]
    (μ : PMF (World val)) : worldEntropy μ = pmfShannonEntropyReal μ := (rfl)

/-- Pointwise evaluation of `worldEntropy`. -/
@[simp, grind =]
lemma worldEntropy_apply {N : Type*} {val : N → Type*} [Fintype (World val)]
    (μ : PMF (World val)) : worldEntropy μ = pmfShannonEntropyReal μ := (rfl)

/-- Conditional Shannon entropy $\mathrm{H}_\mu(Y \mid X) \in \mathbb{R}$ along a directed edge
$e : X \to Y$ of a multigraph $G$, defined via `InformationTheory.condEntropyRVReal` on the
discrete measurable space `⊤`. -/
def edgeCondEntropy {N E : Type*} {val : N → Type*} [∀ X, Fintype (val X)]
    (G : PDGMultigraph N E val) (μ : PMF (World val)) (e : E) : ℝ :=
  @InformationTheory.condEntropyRVReal (World val) (val (G.tgt e)) (val (G.src e)) ⊤ _ _ ⊤ ⊤
    (worldCoord val (G.tgt e)) (worldCoord val (G.src e)) (@PMF.toMeasure (World val) ⊤ μ)

/-- Definitional unfolding of `edgeCondEntropy`. -/
lemma edgeCondEntropy_def {N E : Type*} {val : N → Type*} [∀ X, Fintype (val X)]
    (G : PDGMultigraph N E val) (μ : PMF (World val)) (e : E) :
    edgeCondEntropy G μ e =
      @InformationTheory.condEntropyRVReal (World val) (val (G.tgt e)) (val (G.src e)) ⊤ _ _ ⊤ ⊤
        (worldCoord val (G.tgt e)) (worldCoord val (G.src e))
        (@PMF.toMeasure (World val) ⊤ μ) := (rfl)

/-- Definition 3.3: unweighted
$G$-information deficiency
$\mathrm{IDef}_G(\mu) := \sum_{(X, Y) \in \mathcal{E}} \mathrm{H}_\mu(Y \mid X) -
\mathrm{H}(\mu)$. -/
def PDGMultigraph.infoDeficiency {N E : Type*} [Fintype E] {val : N → Type*}
    [∀ X, Fintype (val X)] [Fintype (World val)] (G : PDGMultigraph N E val)
    (μ : PMF (World val)) : ℝ :=
  (∑ e : E, edgeCondEntropy G μ e) - worldEntropy μ

/-- Definitional unfolding of `PDGMultigraph.infoDeficiency`. -/
lemma PDGMultigraph.infoDeficiency_def {N E : Type*} [Fintype E] {val : N → Type*}
    [∀ X, Fintype (val X)] [Fintype (World val)] (G : PDGMultigraph N E val)
    (μ : PMF (World val)) :
    G.infoDeficiency μ = (∑ e : E, edgeCondEntropy G μ e) - worldEntropy μ := (rfl)

/-- Pointwise evaluation of `PDGMultigraph.infoDeficiency`. -/
@[simp, grind =]
lemma PDGMultigraph.infoDeficiency_apply {N E : Type*} [Fintype E] {val : N → Type*}
    [∀ X, Fintype (val X)] [Fintype (World val)] (G : PDGMultigraph N E val)
    (μ : PMF (World val)) :
    G.infoDeficiency μ = (∑ e : E, edgeCondEntropy G μ e) - worldEntropy μ := (rfl)

/-- Equation (5): $\alpha$-weighted information deficiency
$\mathrm{IDef}_{\mathcal{M}}(\mu) := \sum_{L : X \to Y} \alpha_L\,\mathrm{H}_\mu(Y \mid X) -
\mathrm{H}(\mu)$ of a `NonnegPDG` $\mathcal{M}$. When $\alpha = \mathbf{1}$, this coincides with
`M.toPDGMultigraph.infoDeficiency μ`. -/
def NonnegPDG.infoDeficiency {N E : Type*} [Fintype E] {val : N → Type*}
    [∀ X, Fintype (val X)] [Fintype (World val)] (M : NonnegPDG N E val)
    (μ : PMF (World val)) : ℝ :=
  (∑ e : E, M.alpha e * edgeCondEntropy M.toPDGMultigraph μ e) - worldEntropy μ

/-- Definitional unfolding of `NonnegPDG.infoDeficiency`. -/
lemma NonnegPDG.infoDeficiency_def {N E : Type*} [Fintype E] {val : N → Type*}
    [∀ X, Fintype (val X)] [Fintype (World val)] (M : NonnegPDG N E val)
    (μ : PMF (World val)) :
    M.infoDeficiency μ =
      (∑ e : E, M.alpha e * edgeCondEntropy M.toPDGMultigraph μ e) - worldEntropy μ := (rfl)

/-- Pointwise evaluation of `NonnegPDG.infoDeficiency`. -/
@[simp, grind =]
lemma NonnegPDG.infoDeficiency_apply {N E : Type*} [Fintype E] {val : N → Type*}
    [∀ X, Fintype (val X)] [Fintype (World val)] (M : NonnegPDG N E val)
    (μ : PMF (World val)) :
    M.infoDeficiency μ =
      (∑ e : E, M.alpha e * edgeCondEntropy M.toPDGMultigraph μ e) - worldEntropy μ := (rfl)

/-- $\alpha$-weighted information deficiency $\mathrm{IDef}_{\mathcal{M}}(\mu)$ of a weighted PDG
$\mathcal{M}$. -/
def PDG.infoDeficiency {N E : Type*} [Fintype E] {val : N → Type*} [∀ X, Fintype (val X)]
    [Fintype (World val)] (M : PDG N E val) (μ : PMF (World val)) : ℝ :=
  M.toNonnegPDG.infoDeficiency μ

/-- Definitional unfolding of `PDG.infoDeficiency`. -/
lemma PDG.infoDeficiency_def {N E : Type*} [Fintype E] {val : N → Type*} [∀ X, Fintype (val X)]
    [Fintype (World val)] (M : PDG N E val) (μ : PMF (World val)) :
    M.infoDeficiency μ = M.toNonnegPDG.infoDeficiency μ := (rfl)

/-- Pointwise evaluation of `PDG.infoDeficiency`. -/
@[simp, grind =]
lemma PDG.infoDeficiency_apply {N E : Type*} [Fintype E] {val : N → Type*}
    [∀ X, Fintype (val X)] [Fintype (World val)] (M : PDG N E val) (μ : PMF (World val)) :
    M.infoDeficiency μ =
      (∑ e : E, M.alpha e * edgeCondEntropy M.toPDGMultigraph μ e) - worldEntropy μ := by
  rw [PDG.infoDeficiency_def, NonnegPDG.infoDeficiency_def]; rfl

/-- When $\alpha = \mathbf{1}$ (as in `PDG.ofBeta` and `UnweightedPDG.toPDG`),
$\mathrm{IDef}_{\mathcal{M}}(\mu)$ equals the multigraph information deficiency
$\mathrm{IDef}_{\mathcal{G}^{\mathcal{M}}}(\mu)$. -/
theorem PDG.infoDeficiency_of_alpha_eq_one {N E : Type*} [Fintype E] {val : N → Type*}
    [∀ X, Fintype (val X)] [Fintype (World val)] (M : PDG N E val)
    (hα : ∀ e, M.alpha e = 1) (μ : PMF (World val)) :
    M.infoDeficiency μ = M.toPDGMultigraph.infoDeficiency μ := by
  simp [hα]

/-- Equation (2): scoring function
$[\![\mathcal{M}]\!]_\gamma(\mu) := \mathrm{Inc}_{\mathcal{M}}(\mu) +
\gamma\,\mathrm{IDef}_{\mathcal{M}}(\mu) \in \overline{\mathbb{R}}$ of a `NonnegPDG` at parameter
$\gamma \in \mathbb{R}$. -/
def NonnegPDG.score {N E : Type*} [Fintype E] {val : N → Type*} [∀ X, Fintype (val X)]
    [Fintype (World val)] (M : NonnegPDG N E val) (γ : ℝ) (μ : PMF (World val)) : EReal :=
  M.incompatibility μ + ((γ * M.infoDeficiency μ : ℝ) : EReal)

/-- Definitional unfolding of `NonnegPDG.score`. -/
lemma NonnegPDG.score_def {N E : Type*} [Fintype E] {val : N → Type*} [∀ X, Fintype (val X)]
    [Fintype (World val)] (M : NonnegPDG N E val) (γ : ℝ) (μ : PMF (World val)) :
    M.score γ μ = M.incompatibility μ + ((γ * M.infoDeficiency μ : ℝ) : EReal) := (rfl)

/-- Pointwise evaluation of `NonnegPDG.score`. -/
@[simp, grind =]
lemma NonnegPDG.score_apply {N E : Type*} [Fintype E] {val : N → Type*} [∀ X, Fintype (val X)]
    [Fintype (World val)] (M : NonnegPDG N E val) (γ : ℝ) (μ : PMF (World val)) :
    M.score γ μ = M.incompatibility μ + ((γ * M.infoDeficiency μ : ℝ) : EReal) := (rfl)

/-- Equation (2): scoring function
$[\![\mathcal{M}]\!]_\gamma(\mu) := \mathrm{Inc}_{\mathcal{M}}(\mu) +
\gamma\,\mathrm{IDef}_{\mathcal{M}}(\mu) \in \overline{\mathbb{R}}$ of a weighted PDG. -/
def PDG.score {N E : Type*} [Fintype E] {val : N → Type*} [∀ X, Fintype (val X)]
    [Fintype (World val)] (M : PDG N E val) (γ : ℝ) (μ : PMF (World val)) : EReal :=
  M.toNonnegPDG.score γ μ

/-- Definitional unfolding of `PDG.score`. -/
lemma PDG.score_def {N E : Type*} [Fintype E] {val : N → Type*} [∀ X, Fintype (val X)]
    [Fintype (World val)] (M : PDG N E val) (γ : ℝ) (μ : PMF (World val)) :
    M.score γ μ = M.toNonnegPDG.score γ μ := (rfl)

/-- Pointwise evaluation of `PDG.score`. -/
@[simp, grind =]
lemma PDG.score_apply {N E : Type*} [Fintype E] {val : N → Type*} [∀ X, Fintype (val X)]
    [Fintype (World val)] (M : PDG N E val) (γ : ℝ) (μ : PMF (World val)) :
    M.score γ μ = M.incompatibility μ + ((γ * M.infoDeficiency μ : ℝ) : EReal) := by
  rw [PDG.score_def, NonnegPDG.score_def, PDG.incompatibility_def, PDG.infoDeficiency_def]

/-! ### 2. Optimal-Distribution Semantics and Small-$\gamma$ Limit (Section 3.3) -/

/-- Equation (3) (Subsection 3.3): optimal-score distribution set
$[\![\mathcal{M}]\!]_\gamma^* = \arg\min_{\mu \in \Delta\mathcal{V}(\mathcal{M})}
[\![\mathcal{M}]\!]_\gamma(\mu)$ of a `NonnegPDG`. -/
def NonnegPDG.optimalDists {N E : Type*} [Fintype E] {val : N → Type*} [∀ X, Fintype (val X)]
    [Fintype (World val)] (M : NonnegPDG N E val) (γ : ℝ) : Set (PMF (World val)) :=
  {μ : PMF (World val) | ∀ ν : PMF (World val), M.score γ μ ≤ M.score γ ν}

/-- Definitional unfolding of `NonnegPDG.optimalDists`. -/
lemma NonnegPDG.optimalDists_def {N E : Type*} [Fintype E] {val : N → Type*}
    [∀ X, Fintype (val X)] [Fintype (World val)] (M : NonnegPDG N E val) (γ : ℝ) :
    M.optimalDists γ =
      {μ : PMF (World val) | ∀ ν : PMF (World val), M.score γ μ ≤ M.score γ ν} := (rfl)

/-- Membership characterization for `NonnegPDG.optimalDists`. -/
@[simp, grind =]
lemma NonnegPDG.mem_optimalDists_iff {N E : Type*} [Fintype E] {val : N → Type*}
    [∀ X, Fintype (val X)] [Fintype (World val)] {M : NonnegPDG N E val} {γ : ℝ}
    {μ : PMF (World val)} :
    μ ∈ M.optimalDists γ ↔ ∀ ν : PMF (World val), M.score γ μ ≤ M.score γ ν := Iff.rfl

/-- Equation (3) (Subsection 3.3): optimal-score distribution set
$[\![\mathcal{M}]\!]_\gamma^* = \arg\min_{\mu \in \Delta\mathcal{V}(\mathcal{M})}
[\![\mathcal{M}]\!]_\gamma(\mu)$ of a weighted PDG $\mathcal{M}$. -/
def PDG.optimalDists {N E : Type*} [Fintype E] {val : N → Type*} [∀ X, Fintype (val X)]
    [Fintype (World val)] (M : PDG N E val) (γ : ℝ) : Set (PMF (World val)) :=
  M.toNonnegPDG.optimalDists γ

/-- Definitional unfolding of `PDG.optimalDists`. -/
lemma PDG.optimalDists_def {N E : Type*} [Fintype E] {val : N → Type*} [∀ X, Fintype (val X)]
    [Fintype (World val)] (M : PDG N E val) (γ : ℝ) :
    M.optimalDists γ = M.toNonnegPDG.optimalDists γ := (rfl)

/-- Membership characterization for `PDG.optimalDists`. -/
@[simp, grind =]
lemma PDG.mem_optimalDists_iff {N E : Type*} [Fintype E] {val : N → Type*} [∀ X, Fintype (val X)]
    [Fintype (World val)] {M : PDG N E val} {γ : ℝ} {μ : PMF (World val)} :
    μ ∈ M.optimalDists γ ↔ ∀ ν : PMF (World val), M.score γ μ ≤ M.score γ ν := by
  rw [PDG.optimalDists_def, NonnegPDG.mem_optimalDists_iff]
  simp only [PDG.score_def]

/-- Optimal-score distributions of an unweighted PDG $\mathcal{N}$ via its canonical unit-weight
representation $(\mathcal{G}, \mathbf{p}, \mathbf{1}, \mathbf{1})$. -/
def UnweightedPDG.optimalDists {N E : Type*} [Fintype E] {val : N → Type*} [∀ X, Fintype (val X)]
    [Fintype (World val)] (U : UnweightedPDG N E val) (γ : ℝ) : Set (PMF (World val)) :=
  U.toPDG.optimalDists γ

/-- Definitional unfolding of `UnweightedPDG.optimalDists`. -/
lemma UnweightedPDG.optimalDists_def {N E : Type*} [Fintype E] {val : N → Type*}
    [∀ X, Fintype (val X)] [Fintype (World val)] (U : UnweightedPDG N E val) (γ : ℝ) :
    U.optimalDists γ = U.toPDG.optimalDists γ := (rfl)

/-- Membership characterization for `UnweightedPDG.optimalDists`. -/
@[simp, grind =]
lemma UnweightedPDG.mem_optimalDists_iff {N E : Type*} [Fintype E] {val : N → Type*}
    [∀ X, Fintype (val X)] [Fintype (World val)] {U : UnweightedPDG N E val} {γ : ℝ}
    {μ : PMF (World val)} :
    μ ∈ U.optimalDists γ ↔ ∀ ν : PMF (World val), U.toPDG.score γ μ ≤ U.toPDG.score γ ν := by
  rw [UnweightedPDG.optimalDists_def, PDG.mem_optimalDists_iff]

/-- Convergence $\mu_i \to \mu$ of probability mass functions on a space $\Omega$, defined as
pointwise convergence of their real probability vectors `fun ω ↦ (μs i ω).toReal` in the product
topology on `Ω → ℝ`. -/
def TendstoPMF {Ω : Type*} (μs : ℕ → PMF Ω) (μ : PMF Ω) : Prop :=
  Tendsto (fun i (ω : Ω) ↦ (μs i ω).toReal) atTop (𝓝 (fun ω : Ω ↦ (μ ω).toReal))

/-- Definitional unfolding of `TendstoPMF`. -/
lemma tendstoPMF_def {Ω : Type*} (μs : ℕ → PMF Ω) (μ : PMF Ω) :
    TendstoPMF μs μ =
      Tendsto (fun i (ω : Ω) ↦ (μs i ω).toReal) atTop (𝓝 (fun ω : Ω ↦ (μ ω).toReal)) := (rfl)

/-- Coordinatewise characterization of `TendstoPMF`: $\mu_i \to \mu$ iff
$(\mu_i(\omega)).\mathrm{toReal} \to (\mu(\omega)).\mathrm{toReal}$ for all $\omega \in \Omega$. -/
@[simp, grind =]
theorem tendstoPMF_iff {Ω : Type*} {μs : ℕ → PMF Ω} {μ : PMF Ω} :
    TendstoPMF μs μ ↔ ∀ ω : Ω, Tendsto (fun i ↦ (μs i ω).toReal) atTop (𝓝 (μ ω).toReal) := by
  rw [tendstoPMF_def, tendsto_pi_nhds]

/-- Sequential limit $\lim_{\gamma \to 0^+} S_\gamma$ of a family `S : ℝ → Set (PMF Ω)` of sets of
probability distributions as $\gamma \to 0$ from above ($0 < \gamma_i \le 1$, $\gamma_i \to 0$,
$\mu_i \in S_{\gamma_i}$, $\mu_i \to \mu$; see `## Formalization Notes` in
`Papers/arxiv_2012_10800/README.md` for why $\gamma_i > 0$ is required). -/
def seqZeroLimit {Ω : Type*} (S : ℝ → Set (PMF Ω)) : Set (PMF Ω) :=
  {μ : PMF Ω | ∃ (γs : ℕ → ℝ) (μs : ℕ → PMF Ω),
    (∀ i, 0 < γs i ∧ γs i ≤ 1) ∧ Tendsto γs atTop (𝓝 0) ∧
    (∀ i, μs i ∈ S (γs i)) ∧ TendstoPMF μs μ}

/-- Definitional unfolding of `seqZeroLimit`. -/
lemma seqZeroLimit_def {Ω : Type*} (S : ℝ → Set (PMF Ω)) :
    seqZeroLimit S =
      {μ : PMF Ω | ∃ (γs : ℕ → ℝ) (μs : ℕ → PMF Ω),
        (∀ i, 0 < γs i ∧ γs i ≤ 1) ∧ Tendsto γs atTop (𝓝 0) ∧
        (∀ i, μs i ∈ S (γs i)) ∧ TendstoPMF μs μ} := (rfl)

/-- Membership characterization for `seqZeroLimit`. -/
@[simp, grind =]
lemma mem_seqZeroLimit_iff {Ω : Type*} {S : ℝ → Set (PMF Ω)} {μ : PMF Ω} :
    μ ∈ seqZeroLimit S ↔ ∃ (γs : ℕ → ℝ) (μs : ℕ → PMF Ω),
      (∀ i, 0 < γs i ∧ γs i ≤ 1) ∧ Tendsto γs atTop (𝓝 0) ∧
      (∀ i, μs i ∈ S (γs i)) ∧ TendstoPMF μs μ := Iff.rfl

/-- Subsection 3.3: small-$\gamma$ limit set $\lim_{\gamma \to 0} [\![\mathcal{M}]\!]_\gamma^*$ of a
weighted PDG $\mathcal{M}$. -/
def PDG.limitOptimalDists {N E : Type*} [Fintype E] {val : N → Type*} [∀ X, Fintype (val X)]
    [Fintype (World val)] (M : PDG N E val) : Set (PMF (World val)) :=
  seqZeroLimit M.optimalDists

/-- Definitional unfolding of `PDG.limitOptimalDists`. -/
lemma PDG.limitOptimalDists_def {N E : Type*} [Fintype E] {val : N → Type*}
    [∀ X, Fintype (val X)] [Fintype (World val)] (M : PDG N E val) :
    M.limitOptimalDists = seqZeroLimit M.optimalDists := (rfl)

/-- Membership characterization for `PDG.limitOptimalDists`. -/
@[simp, grind =]
lemma PDG.mem_limitOptimalDists_iff {N E : Type*} [Fintype E] {val : N → Type*}
    [∀ X, Fintype (val X)] [Fintype (World val)] {M : PDG N E val} {μ : PMF (World val)} :
    μ ∈ M.limitOptimalDists ↔ μ ∈ seqZeroLimit M.optimalDists := Iff.rfl

end Papers.arxiv_2012_10800

end
