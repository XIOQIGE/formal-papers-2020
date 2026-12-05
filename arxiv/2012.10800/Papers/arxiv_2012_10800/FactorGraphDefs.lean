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

import PaperLib.InformationTheory.Entropy.Shannon
import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Factor Graphs, Weighted Factor Graphs, Gibbs Free Energy, and PDG Translations

This module formalizes Factor Graphs (FGs), Weighted Factor Graphs (WFGs), variational Gibbs
free energy, and structure-preserving translations between Probabilistic Dependency Graphs (PDGs)
and (weighted) factor graphs under standard Lean axioms, corresponding to Definitions 4.1–4.5 and
the variational Gibbs free-energy identity of Oliver Richardson and Joseph Y. Halpern,
*Probabilistic Dependency Graphs* (`arXiv:2012.10800v1`).

## Main declarations

- `Papers.arxiv_2012_10800.FactorGraph`, `Papers.arxiv_2012_10800.WeightedFactorGraph`,
  `Papers.arxiv_2012_10800.FactorGraph.partitionFunction`,
  `Papers.arxiv_2012_10800.FactorGraph.factorPartition`,
  `Papers.arxiv_2012_10800.WeightedFactorGraph.partitionFunction`,
  `Papers.arxiv_2012_10800.FactorGraph.toPMF`,
  `Papers.arxiv_2012_10800.WeightedFactorGraph.toPMF`: factor graphs (Definition 4.1),
  weighted factor graphs, partition functions $Z_\Phi, Z_J, Z_\Psi$, and Gibbs distributions
  $\Pr_\Phi, \Pr_\Psi$.
- `Papers.arxiv_2012_10800.WeightedFactorGraph.gibbsFreeEnergy`,
  `Papers.arxiv_2012_10800.WeightedFactorGraph.gibbsFreeEnergy_eq_klDiv_sub_log`,
  `Papers.arxiv_2012_10800.WeightedFactorGraph.gibbsFreeEnergy_toPMF`,
  `Papers.arxiv_2012_10800.WeightedFactorGraph.unique_minimizer_gibbsFreeEnergy`: variational
  Gibbs free energy $\mathrm{GFE}_\Psi(\mu) \in \overline{\mathbb{R}}$, identity
  $\mathrm{GFE}_\Psi(\mu) = D(\mu \Vert \Pr_\Psi) - \log Z_\Psi$, and unique minimization at
  $\Pr_\Psi$.
- `Papers.arxiv_2012_10800.pdgToFG`, `Papers.arxiv_2012_10800.FGPDGNode`,
  `Papers.arxiv_2012_10800.FGPDGEdge`, `Papers.arxiv_2012_10800.fgPDGVal`,
  `Papers.arxiv_2012_10800.fgToUnweightedPDG`, `Papers.arxiv_2012_10800.wfgToNonnegPDG`,
  `Papers.arxiv_2012_10800.wfgToPDG`, `Papers.arxiv_2012_10800.NonnegPDG.toWFG`,
  `Papers.arxiv_2012_10800.PDG.toWFG`, `Papers.arxiv_2012_10800.pdgToWFG`: translations
  between (weighted) PDGs and (weighted) factor graphs (Definitions 4.2, 4.3, 4.4, and 4.5).

## Source correspondence

In `pdg-arXiv-stripped.tex` (`arXiv:2012.10800v1`):
- Subsection 4.2 (, lines 1136–1265): `FactorGraph` (Definition 4.1),
  `FactorGraph.partitionFunction`, `FactorGraph.factorPartition`, `FactorGraph.toPMF`,
  `pdgToFG` (Definition 4.2, ), `fgToUnweightedPDG` (Definition 4.3,
  ).
- Subsection 4.3 (, lines 1310–1420): `WeightedFactorGraph`,
  `WeightedFactorGraph.partitionFunction`, `WeightedFactorGraph.toPMF`,
  `WeightedFactorGraph.gibbsFreeEnergy` (, Equation (4)),
  `WeightedFactorGraph.gibbsFreeEnergy_eq_klDiv_sub_log`,
  `WeightedFactorGraph.unique_minimizer_gibbsFreeEnergy`, `wfgToNonnegPDG` and `wfgToPDG`
  (Definition 4.4, ), `NonnegPDG.toWFG` / `PDG.toWFG` / `pdgToWFG`
  (Definition 4.5).

## Formalization notes

See `## Formalization Notes` in `Papers/arxiv_2012_10800/README.md` for positivity hypotheses
$Z_\Phi > 0$, $Z_\Psi > 0$, and $Z_J > 0$ required for normalized factor-graph distributions.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2012_10800

/-! ### 1. Factor Graphs, Weighted Factor Graphs, and Variational Gibbs Free Energy -/

/-- A factor graph $\Phi = (\mathcal{X}, \{\phi_J\}_{J \in \mathcal{J}})$ over variables `V`
with state spaces `val : V → Type*` and factor index type `J`, assigning to each
$J \in \mathcal{J}$ a finite scope $X_J \subseteq \mathcal{X}$ and a nonnegative potential
$\phi_J : \mathcal{V}(X_J) \to \mathbb{R}_{\ge 0}$. -/
@[ext]
structure FactorGraph (V J : Type*) (val : V → Type*) where
  /-- Variable scope $X_J \subseteq \mathcal{X}$ of each factor $J \in \mathcal{J}$. -/
  scope : J → Finset V
  /-- Nonnegative factor potential $\phi_J : \mathcal{V}(X_J) \to \mathbb{R}_{\ge 0}$. -/
  factor : ∀ j : J, (∀ v : scope j, val v.1) → ℝ
  /-- Every factor value $\phi_J(\vec{x}_J)$ is nonnegative. -/
  factor_nonneg : ∀ j u, 0 ≤ factor j u

namespace FactorGraph

variable {V J : Type*} {val : V → Type*}

/-- Evaluation $\phi_J(\vec{w}_J)$ of factor `j` on the restriction of world `w` to
`Φ.scope j`. -/
@[expose]
def evalFactor (Φ : FactorGraph V J val) (j : J) (w : World val) : ℝ :=
  Φ.factor j (fun v ↦ w v.1)

/-- Definitional unfolding of `FactorGraph.evalFactor`. -/
lemma evalFactor_def (Φ : FactorGraph V J val) (j : J) (w : World val) :
    Φ.evalFactor j w = Φ.factor j (fun v ↦ w v.1) := (rfl)

/-- Pointwise evaluation of `FactorGraph.evalFactor`. -/
@[simp, grind =]
lemma evalFactor_apply (Φ : FactorGraph V J val) (j : J) (w : World val) :
    Φ.evalFactor j w = Φ.factor j (fun v ↦ w v.1) := (rfl)

/-- Every factor evaluation on a world is nonnegative. -/
lemma evalFactor_nonneg (Φ : FactorGraph V J val) (j : J) (w : World val) :
    0 ≤ Φ.evalFactor j w :=
  Φ.factor_nonneg j _

/-- Partition function $Z_\Phi = \sum_{\vec{x}} \prod_{J \in \mathcal{J}} \phi_J(\vec{x}_J)$
of a factor graph $\Phi$. -/
def partitionFunction [Fintype J] [Fintype (World val)] (Φ : FactorGraph V J val) : ℝ :=
  ∑ w : World val, ∏ j : J, Φ.evalFactor j w

/-- Definitional unfolding of `FactorGraph.partitionFunction`. -/
lemma partitionFunction_def [Fintype J] [Fintype (World val)] (Φ : FactorGraph V J val) :
    Φ.partitionFunction = ∑ w : World val, ∏ j : J, Φ.evalFactor j w := (rfl)

/-- The partition function $Z_\Phi$ of a factor graph is nonnegative. -/
lemma partitionFunction_nonneg [Fintype J] [Fintype (World val)] (Φ : FactorGraph V J val) :
    0 ≤ Φ.partitionFunction :=
  Finset.sum_nonneg fun w _ ↦ Finset.prod_nonneg fun j _ ↦ Φ.evalFactor_nonneg j w

/-- Local partition function $Z_J = \sum_{x_J \in \mathcal{V}(X_J)} \phi_J(x_J)$ normalizing an
individual factor $\phi_J$. -/
@[expose]
def factorPartition [DecidableEq V] [∀ v, Fintype (val v)] (Φ : FactorGraph V J val)
    (j : J) : ℝ :=
  ∑ u : (∀ v : Φ.scope j, val v.1), Φ.factor j u

/-- Definitional unfolding of `FactorGraph.factorPartition`. -/
lemma factorPartition_def [DecidableEq V] [∀ v, Fintype (val v)] (Φ : FactorGraph V J val)
    (j : J) : Φ.factorPartition j = ∑ u : (∀ v : Φ.scope j, val v.1), Φ.factor j u := (rfl)

/-- Each local factor partition function $Z_J$ is nonnegative. -/
lemma factorPartition_nonneg [DecidableEq V] [∀ v, Fintype (val v)] (Φ : FactorGraph V J val)
    (j : J) : 0 ≤ Φ.factorPartition j :=
  Finset.sum_nonneg fun u _ ↦ Φ.factor_nonneg j u

private lemma isProbDist_unnorm [Fintype J] [Fintype (World val)] (Φ : FactorGraph V J val)
    (hZ : 0 < Φ.partitionFunction) :
    IsProbDist (fun w : World val ↦ (∏ j : J, Φ.evalFactor j w) / Φ.partitionFunction) := by
  refine ⟨fun w ↦ div_nonneg (Finset.prod_nonneg fun j _ ↦ Φ.evalFactor_nonneg j w) hZ.le, ?_⟩
  rw [← Finset.sum_div, ← partitionFunction_def, div_self hZ.ne']

/-- Normalized Gibbs distribution $\Pr_\Phi(\vec{x}) = \frac{1}{Z_\Phi}
\prod_{J \in \mathcal{J}} \phi_J(\vec{x}_J)$ defined whenever $Z_\Phi > 0$. -/
def toPMF [Fintype J] [Fintype (World val)] (Φ : FactorGraph V J val)
    (hZ : 0 < Φ.partitionFunction) : PMF (World val) :=
  (isProbDist_unnorm Φ hZ).toPMF

/-- Definitional unfolding of `FactorGraph.toPMF`. -/
lemma toPMF_def [Fintype J] [Fintype (World val)] (Φ : FactorGraph V J val)
    (hZ : 0 < Φ.partitionFunction) :
    Φ.toPMF hZ = PMF.ofFintype
      (fun w : World val ↦ ENNReal.ofReal ((∏ j : J, Φ.evalFactor j w) / Φ.partitionFunction))
      (by
        rw [← ENNReal.ofReal_sum_of_nonneg fun w _ ↦ div_nonneg
          (Finset.prod_nonneg fun j _ ↦ Φ.evalFactor_nonneg j w) hZ.le,
          ← Finset.sum_div, ← partitionFunction_def, div_self hZ.ne', ENNReal.ofReal_one]) :=
  (rfl)

/-- Pointwise mass of `Φ.toPMF hZ` at world `w`. -/
@[simp, grind =]
lemma toPMF_apply [Fintype J] [Fintype (World val)] (Φ : FactorGraph V J val)
    (hZ : 0 < Φ.partitionFunction) (w : World val) :
    Φ.toPMF hZ w = ENNReal.ofReal ((∏ j : J, Φ.evalFactor j w) / Φ.partitionFunction) := (rfl)

/-- Real-valued probability `(Φ.toPMF hZ w).toReal` of world `w`. -/
lemma toReal_toPMF_apply [Fintype J] [Fintype (World val)] (Φ : FactorGraph V J val)
    (hZ : 0 < Φ.partitionFunction) (w : World val) :
    (Φ.toPMF hZ w).toReal = (∏ j : J, Φ.evalFactor j w) / Φ.partitionFunction :=
  (isProbDist_unnorm Φ hZ).toReal_toPMF_apply w

end FactorGraph

/-- Subsection 4.3: a weighted factor graph (WFG) $\Psi = (\Phi, \theta)$ consisting of a factor
graph $\Phi$ together with nonnegative factor weights $\{\theta_J\}_{J \in \mathcal{J}}$. -/
@[ext]
structure WeightedFactorGraph (V J : Type*) (val : V → Type*) extends FactorGraph V J val where
  /-- Nonnegative weight $\theta_J \ge 0$ of each factor $J \in \mathcal{J}$. -/
  weight : J → ℝ
  /-- Every factor weight $\theta_J$ is nonnegative. -/
  weight_nonneg : ∀ j : J, 0 ≤ weight j

/-- View an unweighted factor graph $\Phi$ as a weighted factor graph $(\Phi, \mathbf{1})$ with
unit factor weights $\theta_J = 1$. -/
@[expose]
def FactorGraph.toWeightedFactorGraph {V J : Type*} {val : V → Type*}
    (Φ : FactorGraph V J val) : WeightedFactorGraph V J val where
  toFactorGraph := Φ
  weight := fun _ ↦ 1
  weight_nonneg := fun _ ↦ zero_le_one

/-- Underlying factor graph of `Φ.toWeightedFactorGraph`. -/
@[simp, grind =]
lemma FactorGraph.toWeightedFactorGraph_toFactorGraph {V J : Type*} {val : V → Type*}
    (Φ : FactorGraph V J val) : Φ.toWeightedFactorGraph.toFactorGraph = Φ := (rfl)

/-- Weights of `Φ.toWeightedFactorGraph` are identically `1`. -/
@[simp, grind =]
lemma FactorGraph.toWeightedFactorGraph_weight {V J : Type*} {val : V → Type*}
    (Φ : FactorGraph V J val) (j : J) : Φ.toWeightedFactorGraph.weight j = 1 := (rfl)

namespace WeightedFactorGraph

variable {V J : Type*} {val : V → Type*}

/-- Partition function $Z_\Psi = \sum_{\vec{x}} \prod_{J \in \mathcal{J}}
\phi_J(\vec{x}_J)^{\theta_J}$ of a weighted factor graph $\Psi$. -/
def partitionFunction [Fintype J] [Fintype (World val)] (Ψ : WeightedFactorGraph V J val) : ℝ :=
  ∑ w : World val, ∏ j : J, (Ψ.evalFactor j w) ^ (Ψ.weight j)

/-- Definitional unfolding of `WeightedFactorGraph.partitionFunction`. -/
lemma partitionFunction_def [Fintype J] [Fintype (World val)] (Ψ : WeightedFactorGraph V J val) :
    Ψ.partitionFunction = ∑ w : World val, ∏ j : J, (Ψ.evalFactor j w) ^ (Ψ.weight j) := (rfl)

/-- The partition function $Z_\Psi$ of a weighted factor graph is nonnegative. -/
lemma partitionFunction_nonneg [Fintype J] [Fintype (World val)]
    (Ψ : WeightedFactorGraph V J val) : 0 ≤ Ψ.partitionFunction :=
  Finset.sum_nonneg fun w _ ↦ Finset.prod_nonneg fun j _ ↦
    Real.rpow_nonneg (Ψ.evalFactor_nonneg j w) _

/-- For unit weights $\theta = \mathbf{1}$, `Φ.toWeightedFactorGraph.partitionFunction` equals
`Φ.partitionFunction`. -/
@[simp]
lemma toWeightedFactorGraph_partitionFunction [Fintype J] [Fintype (World val)]
    (Φ : FactorGraph V J val) :
    Φ.toWeightedFactorGraph.partitionFunction = Φ.partitionFunction := by
  simp [partitionFunction_def, FactorGraph.partitionFunction_def]

private lemma isProbDist_unnorm [Fintype J] [Fintype (World val)]
    (Ψ : WeightedFactorGraph V J val) (hZ : 0 < Ψ.partitionFunction) :
    IsProbDist (fun w : World val ↦
      (∏ j : J, (Ψ.evalFactor j w) ^ (Ψ.weight j)) / Ψ.partitionFunction) := by
  refine ⟨fun w ↦ div_nonneg (Finset.prod_nonneg fun j _ ↦
    Real.rpow_nonneg (Ψ.evalFactor_nonneg j w) _) hZ.le, ?_⟩
  rw [← Finset.sum_div, ← partitionFunction_def, div_self hZ.ne']

/-- Exponential-family distribution $\Pr_\Psi(\vec{x}) = \frac{1}{Z_\Psi}
\prod_{J \in \mathcal{J}} \phi_J(\vec{x}_J)^{\theta_J}$ defined whenever $Z_\Psi > 0$. -/
def toPMF [Fintype J] [Fintype (World val)] (Ψ : WeightedFactorGraph V J val)
    (hZ : 0 < Ψ.partitionFunction) : PMF (World val) :=
  (isProbDist_unnorm Ψ hZ).toPMF

/-- Definitional unfolding of `WeightedFactorGraph.toPMF`. -/
lemma toPMF_def [Fintype J] [Fintype (World val)] (Ψ : WeightedFactorGraph V J val)
    (hZ : 0 < Ψ.partitionFunction) :
    Ψ.toPMF hZ = PMF.ofFintype
      (fun w : World val ↦
        ENNReal.ofReal ((∏ j : J, (Ψ.evalFactor j w) ^ (Ψ.weight j)) / Ψ.partitionFunction))
      (by
        rw [← ENNReal.ofReal_sum_of_nonneg fun w _ ↦ div_nonneg
          (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (Ψ.evalFactor_nonneg j w) _) hZ.le,
          ← Finset.sum_div, ← partitionFunction_def, div_self hZ.ne', ENNReal.ofReal_one]) :=
  (rfl)

/-- Pointwise mass of `Ψ.toPMF hZ` at world `w`. -/
@[simp, grind =]
lemma toPMF_apply [Fintype J] [Fintype (World val)] (Ψ : WeightedFactorGraph V J val)
    (hZ : 0 < Ψ.partitionFunction) (w : World val) :
    Ψ.toPMF hZ w =
      ENNReal.ofReal ((∏ j : J, (Ψ.evalFactor j w) ^ (Ψ.weight j)) / Ψ.partitionFunction) := (rfl)

/-- Real-valued probability `(Ψ.toPMF hZ w).toReal` of world `w`. -/
lemma toReal_toPMF_apply [Fintype J] [Fintype (World val)] (Ψ : WeightedFactorGraph V J val)
    (hZ : 0 < Ψ.partitionFunction) (w : World val) :
    (Ψ.toPMF hZ w).toReal =
      (∏ j : J, (Ψ.evalFactor j w) ^ (Ψ.weight j)) / Ψ.partitionFunction :=
  (isProbDist_unnorm Ψ hZ).toReal_toPMF_apply w

/-- For unit weights $\theta = \mathbf{1}$, `Φ.toWeightedFactorGraph.toPMF` coincides with
`Φ.toPMF`. -/
@[simp]
lemma toWeightedFactorGraph_toPMF [Fintype J] [Fintype (World val)]
    (Φ : FactorGraph V J val) (hZ : 0 < Φ.partitionFunction) :
    Φ.toWeightedFactorGraph.toPMF (by simpa using hZ) = Φ.toPMF hZ := by
  ext w; simp

/-- Equation (4): variational Gibbs free energy
$\mathrm{GFE}_\Psi(\mu) := \mathbb{E}_{\vec{x} \sim \mu}[\sum_{J \in \mathcal{J}} \theta_J
\log(1/\phi_J(\vec{x}_J))] - \mathrm{H}(\mu) \in \overline{\mathbb{R}}$, taking value `⊤`
when $\mu$ puts positive mass on a world where some positively weighted factor vanishes. -/
def gibbsFreeEnergy [Fintype J] [Fintype (World val)] (Ψ : WeightedFactorGraph V J val)
    (μ : PMF (World val)) : EReal := by
  classical
  exact if ∃ (w : World val) (j : J), μ w ≠ 0 ∧ 0 < Ψ.weight j ∧ Ψ.evalFactor j w = 0 then
    ⊤
  else
    (((∑ w : World val, (μ w).toReal *
        ∑ j : J, Ψ.weight j * (-Real.log (Ψ.evalFactor j w))) - worldEntropy μ : ℝ) : EReal)

/-- Definitional unfolding of `WeightedFactorGraph.gibbsFreeEnergy`. -/
lemma gibbsFreeEnergy_def [Fintype J] [Fintype (World val)] (Ψ : WeightedFactorGraph V J val)
    (μ : PMF (World val)) :
    Ψ.gibbsFreeEnergy μ = (by
      classical
      exact if ∃ (w : World val) (j : J), μ w ≠ 0 ∧ 0 < Ψ.weight j ∧ Ψ.evalFactor j w = 0 then
        ⊤
      else
        (((∑ w : World val, (μ w).toReal *
            ∑ j : J, Ψ.weight j * (-Real.log (Ψ.evalFactor j w))) -
            worldEntropy μ : ℝ) : EReal)) :=
  (rfl)

private lemma toPMF_apply_eq_zero_iff [Fintype J] [Fintype (World val)]
    (Ψ : WeightedFactorGraph V J val) (hZ : 0 < Ψ.partitionFunction) (w : World val) :
    Ψ.toPMF hZ w = 0 ↔ ∃ j : J, 0 < Ψ.weight j ∧ Ψ.evalFactor j w = 0 := by
  have hprod_nn : 0 ≤ ∏ j : J, (Ψ.evalFactor j w) ^ (Ψ.weight j) :=
    Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (Ψ.evalFactor_nonneg j w) _
  rw [toPMF_apply, ENNReal.ofReal_eq_zero, div_le_iff₀ hZ, zero_mul,
    ← le_antisymm_iff.trans (and_iff_left hprod_nn), Finset.prod_eq_zero_iff]
  refine ⟨fun ⟨j, _, hj⟩ ↦ ?_, fun ⟨j, hw, hfj⟩ ↦ ⟨j, Finset.mem_univ j, by
    rw [hfj, Real.zero_rpow hw.ne']⟩⟩
  by_cases hw : Ψ.weight j = 0
  · simp [hw] at hj
  · have hw_pos : 0 < Ψ.weight j := lt_of_le_of_ne (Ψ.weight_nonneg j) (Ne.symm hw)
    refine ⟨j, hw_pos, ?_⟩
    by_contra hne
    exact (Real.rpow_pos_of_pos
      (lt_of_le_of_ne (Ψ.evalFactor_nonneg j w) (Ne.symm hne)) _).ne' hj

/-- Variational free-energy identity: for $Z_\Psi > 0$ and any $\mu \in \Delta\mathcal{V}(\Psi)$,
$\mathrm{GFE}_\Psi(\mu) = D(\mu \Vert \Pr_\Psi) - \log Z_\Psi$ in $\overline{\mathbb{R}}$. -/
theorem gibbsFreeEnergy_eq_klDiv_sub_log [Fintype J] [Fintype (World val)]
    (Ψ : WeightedFactorGraph V J val) (hZ : 0 < Ψ.partitionFunction) (μ : PMF (World val)) :
    Ψ.gibbsFreeEnergy μ =
      (pmfRelEntropy μ (Ψ.toPMF hZ) : EReal) - ((Real.log Ψ.partitionFunction : ℝ) : EReal) := by
  classical
  rw [gibbsFreeEnergy_def]
  split_ifs with hzero
  · obtain ⟨w, j, hμw, hwj, hfj⟩ := hzero
    have hkl : pmfRelEntropy μ (Ψ.toPMF hZ) = ⊤ := by
      have hce := pmfCrossEntropy_eq_pmfShannonEntropy_add_klDiv_top μ (Ψ.toPMF hZ)
      rw [← pmfRelEntropy_def] at hce
      by_contra hfin
      have hce_fin : pmfCrossEntropy μ (Ψ.toPMF hZ) ≠ ⊤ := by
        rw [hce, pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal]
        exact ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hfin⟩
      have hterm : μ w * (-ENNReal.log ((Ψ.toPMF hZ) w)).toENNReal = ⊤ := by
        rw [(toPMF_apply_eq_zero_iff Ψ hZ w).2 ⟨j, hwj, hfj⟩, ENNReal.log_zero,
          EReal.neg_bot, EReal.toENNReal_top, ENNReal.mul_top hμw]
      rw [pmfCrossEntropy_def] at hce_fin
      exact hce_fin (top_unique (hterm ▸
        le_tsum (fun x ↦ μ x * (-ENNReal.log ((Ψ.toPMF hZ) x)).toENNReal) w))
    rw [hkl, EReal.coe_ennreal_top, EReal.top_sub_coe]
  · push Not at hzero
    have hsub : μ.support ⊆ (Ψ.toPMF hZ).support := fun w hw ↦ by
      rw [PMF.mem_support_iff] at hw ⊢
      intro hp0
      obtain ⟨j, hwj, hfj⟩ := (toPMF_apply_eq_zero_iff Ψ hZ w).1 hp0
      exact hzero w j hw hwj hfj
    have hce := pmfCrossEntropy_eq_pmfShannonEntropy_add_klDiv_top μ (Ψ.toPMF hZ)
    rw [← pmfRelEntropy_def, pmfCrossEntropy_fintype hsub,
      pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal] at hce
    have hkl_ne_top : pmfRelEntropy μ (Ψ.toPMF hZ) ≠ ⊤ := fun htop ↦ by
      rw [htop, add_top] at hce; exact ENNReal.ofReal_ne_top hce
    have hce_tr := congrArg ENNReal.toReal hce
    rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun w _ ↦ by
        by_cases hμw : μ w = 0
        · simp [hμw]
        · have hpw := ((Ψ.toPMF hZ).mem_support_iff w).1 (hsub ((μ.mem_support_iff w).2 hμw))
          nlinarith [ENNReal.toReal_nonneg (a := μ w),
            Real.log_nonpos (ENNReal.toReal_pos hpw ((Ψ.toPMF hZ).apply_ne_top w)).le
              (ENNReal.toReal_mono ENNReal.one_ne_top ((Ψ.toPMF hZ).coe_le_one w))]),
      ENNReal.toReal_add ENNReal.ofReal_ne_top hkl_ne_top,
      ENNReal.toReal_ofReal (pmfShannonEntropyReal_nonneg μ), ← worldEntropy_def] at hce_tr
    have hlog_sum : (∑ w : World val, -(μ w).toReal * Real.log ((Ψ.toPMF hZ) w).toReal) =
        Real.log Ψ.partitionFunction +
          ∑ w : World val, (μ w).toReal *
            ∑ j : J, Ψ.weight j * (-Real.log (Ψ.evalFactor j w)) := by
      have hterm : ∀ w : World val, -(μ w).toReal * Real.log ((Ψ.toPMF hZ) w).toReal =
          (μ w).toReal * Real.log Ψ.partitionFunction +
            (μ w).toReal * ∑ j : J, Ψ.weight j * (-Real.log (Ψ.evalFactor j w)) := fun w ↦ by
        by_cases hμw : μ w = 0
        · simp [hμw]
        · rw [toReal_toPMF_apply]
          have hfac_pos : ∀ j : J, 0 < (Ψ.evalFactor j w) ^ (Ψ.weight j) := fun j ↦ by
            by_cases hwj : Ψ.weight j = 0
            · simp [hwj]
            · exact Real.rpow_pos_of_pos (lt_of_le_of_ne (Ψ.evalFactor_nonneg j w)
                (Ne.symm (hzero w j hμw (lt_of_le_of_ne (Ψ.weight_nonneg j) (Ne.symm hwj))))) _
          rw [Real.log_div (Finset.prod_pos fun j _ ↦ hfac_pos j).ne' hZ.ne',
            Real.log_prod fun j _ ↦ (hfac_pos j).ne']
          have hsum_j : ∑ j : J, Real.log ((Ψ.evalFactor j w) ^ (Ψ.weight j)) =
              ∑ j : J, Ψ.weight j * Real.log (Ψ.evalFactor j w) :=
            Finset.sum_congr rfl fun j _ ↦ by
              by_cases hwj : Ψ.weight j = 0
              · simp [hwj]
              · exact Real.log_rpow (lt_of_le_of_ne (Ψ.evalFactor_nonneg j w)
                  (Ne.symm (hzero w j hμw (lt_of_le_of_ne (Ψ.weight_nonneg j) (Ne.symm hwj))))) _
          rw [hsum_j]; simp_rw [mul_neg, Finset.sum_neg_distrib]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one μ, one_mul]
    rw [← EReal.coe_ennreal_toReal hkl_ne_top, ← EReal.coe_sub]
    congr 1; linarith

/-- At $\mu = \Pr_\Psi$, the variational Gibbs free energy equals $-\log Z_\Psi$. -/
@[simp]
theorem gibbsFreeEnergy_toPMF [Fintype J] [Fintype (World val)]
    (Ψ : WeightedFactorGraph V J val) (hZ : 0 < Ψ.partitionFunction) :
    Ψ.gibbsFreeEnergy (Ψ.toPMF hZ) = ((-Real.log Ψ.partitionFunction : ℝ) : EReal) := by
  rw [gibbsFreeEnergy_eq_klDiv_sub_log Ψ hZ, pmfRelEntropy_def, klDiv_self,
    EReal.coe_ennreal_zero, zero_sub, EReal.coe_neg]

/-- Right-translation order cancellation by a finite real constant in `EReal`. -/
lemma ereal_add_coe_le_iff (r : ℝ) (a b : EReal) :
    a + (r : EReal) ≤ b + (r : EReal) ↔ a ≤ b := by
  refine ⟨fun h ↦ ?_, fun h ↦ add_le_add_left h _⟩
  have h' := add_le_add_left h ((-r : ℝ) : EReal)
  rwa [add_assoc, add_assoc, ← EReal.coe_add, add_neg_cancel,
    EReal.coe_zero, add_zero, add_zero] at h'

/-- Left-multiplication order cancellation by a positive real scalar in `EReal`. -/
lemma ereal_coe_mul_le_iff {c : ℝ} (hc : 0 < c) (a b : EReal) :
    ((c : ℝ) : EReal) * a ≤ ((c : ℝ) : EReal) * b ↔ a ≤ b := by
  refine ⟨fun h ↦ ?_, fun h ↦ mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.2 hc.le)⟩
  have h' := mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.2 (one_div_nonneg.2 hc.le))
  rwa [← mul_assoc, ← mul_assoc, ← EReal.coe_mul, one_div_mul_cancel hc.ne',
    EReal.coe_one, one_mul, one_mul] at h'

/-- Unique minimization of Gibbs free energy (Subsection 4.3): $\mathrm{GFE}_\Psi$ is minimized
at $\Pr_\Psi$, and $\mathrm{GFE}_\Psi(\mu) = \mathrm{GFE}_\Psi(\Pr_\Psi)$ iff $\mu = \Pr_\Psi$. -/
theorem unique_minimizer_gibbsFreeEnergy [Fintype J] [Fintype (World val)]
    (Ψ : WeightedFactorGraph V J val) (hZ : 0 < Ψ.partitionFunction) (μ : PMF (World val)) :
    Ψ.gibbsFreeEnergy (Ψ.toPMF hZ) ≤ Ψ.gibbsFreeEnergy μ ∧
      (Ψ.gibbsFreeEnergy μ = Ψ.gibbsFreeEnergy (Ψ.toPMF hZ) ↔ μ = Ψ.toPMF hZ) := by
  let _ : MeasurableSpace (World val) := ⊤
  have _ : MeasurableSingletonClass (World val) := ⟨fun _ ↦ trivial⟩
  rw [gibbsFreeEnergy_eq_klDiv_sub_log Ψ hZ μ, gibbsFreeEnergy_toPMF Ψ hZ,
    sub_eq_add_neg, ← EReal.coe_neg]
  have hge : ((-Real.log Ψ.partitionFunction : ℝ) : EReal) ≤
      (pmfRelEntropy μ (Ψ.toPMF hZ) : EReal) +
        ((-Real.log Ψ.partitionFunction : ℝ) : EReal) := by
    calc ((-Real.log Ψ.partitionFunction : ℝ) : EReal)
        = ((0 : ℝ≥0∞) : EReal) + ((-Real.log Ψ.partitionFunction : ℝ) : EReal) := by simp
      _ ≤ (pmfRelEntropy μ (Ψ.toPMF hZ) : EReal) +
            ((-Real.log Ψ.partitionFunction : ℝ) : EReal) :=
          add_le_add_left (EReal.coe_ennreal_nonneg _) _
  refine ⟨hge, ?_⟩
  have hle : (pmfRelEntropy μ (Ψ.toPMF hZ) : EReal) +
        ((-Real.log Ψ.partitionFunction : ℝ) : EReal) ≤
      ((-Real.log Ψ.partitionFunction : ℝ) : EReal) ↔
      pmfRelEntropy μ (Ψ.toPMF hZ) = 0 := by
    have h0 : ((-Real.log Ψ.partitionFunction : ℝ) : EReal) =
        ((0 : ℝ≥0∞) : EReal) + ((-Real.log Ψ.partitionFunction : ℝ) : EReal) := by simp
    calc (pmfRelEntropy μ (Ψ.toPMF hZ) : EReal) +
            ((-Real.log Ψ.partitionFunction : ℝ) : EReal) ≤
          ((-Real.log Ψ.partitionFunction : ℝ) : EReal)
        ↔ (pmfRelEntropy μ (Ψ.toPMF hZ) : EReal) +
            ((-Real.log Ψ.partitionFunction : ℝ) : EReal) ≤
          ((0 : ℝ≥0∞) : EReal) + ((-Real.log Ψ.partitionFunction : ℝ) : EReal) := by
            nth_rw 2 [h0]
      _ ↔ (pmfRelEntropy μ (Ψ.toPMF hZ) : EReal) ≤ ((0 : ℝ≥0∞) : EReal) :=
          ereal_add_coe_le_iff _ _ _
      _ ↔ pmfRelEntropy μ (Ψ.toPMF hZ) = 0 := by
          rw [EReal.coe_ennreal_le_coe_ennreal_iff, nonpos_iff_eq_zero]
  rw [le_antisymm_iff, and_iff_left hge, hle, pmfRelEntropy_def, klDiv_eq_zero_iff,
    PMF.toMeasure_inj]

end WeightedFactorGraph

/-! ### 2. Translations Between PDGs and (Weighted) Factor Graphs (Definitions 4.2–4.5) -/

/-- Definition 4.2: factor graph $\Phi_{\mathcal{N}}$ associated to an
unweighted PDG $\mathcal{N} = (\mathcal{G}, \mathbf{p})$, with factor index type `E`, scope
$X_L = \{\mathrm{src}(L), \mathrm{tgt}(L)\}$, and factor potential
$\phi_L(z, y) = \mathbf{p}_L(y \mid z)$. -/
@[expose]
def pdgToFG {N E : Type*} {val : N → Type*} [DecidableEq N] (U : UnweightedPDG N E val) :
    FactorGraph N E val where
  scope e := {U.src e, U.tgt e}
  factor e u := (U.cpd e (u ⟨U.src e, by simp⟩) (u ⟨U.tgt e, by simp⟩)).toReal
  factor_nonneg _ _ := ENNReal.toReal_nonneg

/-- Factor scope of `pdgToFG U` on edge `e`. -/
@[simp, grind =]
lemma pdgToFG_scope {N E : Type*} {val : N → Type*} [DecidableEq N]
    (U : UnweightedPDG N E val) (e : E) :
    (pdgToFG U).scope e = {U.src e, U.tgt e} := (rfl)

/-- Factor potential of `pdgToFG U` on edge `e` and scope assignment `u`. -/
@[simp, grind =]
lemma pdgToFG_factor {N E : Type*} {val : N → Type*} [DecidableEq N]
    (U : UnweightedPDG N E val) (e : E) (u : ∀ v : (pdgToFG U).scope e, val v.1) :
    (pdgToFG U).factor e u =
      (U.cpd e (u ⟨U.src e, by simp⟩) (u ⟨U.tgt e, by simp⟩)).toReal := (rfl)

/-- World evaluation of `pdgToFG U` on edge `e` and world `w`. -/
lemma evalFactor_pdgToFG {N E : Type*} {val : N → Type*} [DecidableEq N]
    (U : UnweightedPDG N E val) (e : E) (w : World val) :
    (pdgToFG U).evalFactor e w = (U.cpd e (w (U.src e)) (w (U.tgt e))).toReal := (rfl)

/-- Variable node type $\mathcal{X} \oplus \{1\} \oplus \mathcal{J}$ for Definition 4.3
(`fgToUnweightedPDG`): `inl ()` is the unit node $1$, `inr (inl v)` is the original variable
$X_v$, and `inr (inr j)` is the factor junction variable $X_J$. -/
abbrev FGPDGNode (V J : Type*) : Type _ := Unit ⊕ (V ⊕ J)

/-- Edge label type for Definition 4.3 (`fgToUnweightedPDG`): one prior edge $1 \to X_J$ per
factor $J \in \mathcal{J}$ and one deterministic projection edge $X_J \twoheadrightarrow X_v$ for
each $v \in X_J$. -/
inductive FGPDGEdge {V J : Type*} {val : V → Type*} (Φ : FactorGraph V J val) : Type _
  /-- Prior edge $1 \to X_J$ carrying the normalized factor distribution. -/
  | factorEdge (j : J) : FGPDGEdge Φ
  /-- Deterministic projection edge $X_J \twoheadrightarrow X_v$ for $v \in X_J$. -/
  | projEdge (j : J) (v : Φ.scope j) : FGPDGEdge Φ

/-- Finite-type instance for `FGPDGEdge Φ` when `J` is finite. -/
scoped instance instFintypeFGPDGEdge {V J : Type*} {val : V → Type*} (Φ : FactorGraph V J val)
    [Fintype J] : Fintype (FGPDGEdge Φ) :=
  Fintype.ofEquiv (J ⊕ Σ j : J, Φ.scope j)
    { toFun := fun
        | .inl j => .factorEdge j
        | .inr ⟨j, v⟩ => .projEdge j v
      invFun := fun
        | .factorEdge j => .inl j
        | .projEdge j v => .inr ⟨j, v⟩
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }

universe u₁ u₂ u₃

/-- Variable state spaces for Definition 4.3 (`fgToUnweightedPDG`). -/
@[expose]
def fgPDGVal {V : Type u₁} {J : Type u₂} {val : V → Type u₃} (Φ : FactorGraph V J val) :
    FGPDGNode V J → Type (max u₁ u₃)
  | .inl () => ULift.{max u₁ u₃} Unit
  | .inr (.inl v) => ULift.{u₁} (val v)
  | .inr (.inr j) => ∀ v : Φ.scope j, val v.1

/-- Finite instance for `fgPDGVal Φ X` on a finite decidable factor graph. -/
scoped instance instFintypeFGPDGVal {V : Type u₁} {J : Type u₂} {val : V → Type u₃}
    [∀ v, Fintype (val v)] (Φ : FactorGraph V J val) :
    ∀ X : FGPDGNode V J, Fintype (fgPDGVal Φ X)
  | .inl () => inferInstanceAs (Fintype (ULift.{max u₁ u₃} Unit))
  | .inr (.inl v) => inferInstanceAs (Fintype (ULift.{u₁} (val v)))
  | .inr (.inr j) => by classical exact Pi.instFintype

private lemma isProbDist_factorUnnorm {V J : Type*} {val : V → Type*} [DecidableEq V]
    [∀ v, Fintype (val v)] (Φ : FactorGraph V J val) (hZ : ∀ j, 0 < Φ.factorPartition j) (j : J) :
    IsProbDist (fun u : (∀ v : Φ.scope j, val v.1) ↦ Φ.factor j u / Φ.factorPartition j) := by
  refine ⟨fun u ↦ div_nonneg (Φ.factor_nonneg j u) (hZ j).le, ?_⟩
  rw [← Finset.sum_div, ← FactorGraph.factorPartition_def, div_self (hZ j).ne']

/-- Normalized local factor distribution $\mathbf{p}_J = \frac{1}{Z_J}\phi_J$ on
$\mathcal{V}(X_J)$ when $Z_J > 0$. -/
def FactorGraph.factorPMF {V J : Type*} {val : V → Type*} [DecidableEq V]
    [∀ v, Fintype (val v)] (Φ : FactorGraph V J val) (hZ : ∀ j, 0 < Φ.factorPartition j)
    (j : J) : PMF (∀ v : Φ.scope j, val v.1) :=
  (isProbDist_factorUnnorm Φ hZ j).toPMF

/-- Real-valued mass `(Φ.factorPMF hZ j u).toReal` equals `Φ.factor j u / Φ.factorPartition j`. -/
lemma FactorGraph.toReal_factorPMF_apply {V J : Type*} {val : V → Type*} [DecidableEq V]
    [∀ v, Fintype (val v)] (Φ : FactorGraph V J val) (hZ : ∀ j, 0 < Φ.factorPartition j)
    (j : J) (u : ∀ v : Φ.scope j, val v.1) :
    (Φ.factorPMF hZ j u).toReal = Φ.factor j u / Φ.factorPartition j :=
  (isProbDist_factorUnnorm Φ hZ j).toReal_toPMF_apply u

/-- Definition 4.3: unweighted PDG $\mathcal{N}_\Phi$ associated to a
factor graph $\Phi$ with positive local partition functions $Z_J > 0$, having prior edges
$1 \to X_J$ with normalized factor distribution $\frac{1}{Z_J}\phi_J$ and deterministic projection
edges $X_J \twoheadrightarrow X_v$ for $v \in X_J$. -/
@[expose]
def fgToUnweightedPDG {V : Type u₁} {J : Type u₂} {val : V → Type u₃} [DecidableEq V]
    [∀ v, Fintype (val v)] (Φ : FactorGraph V J val) (hZ : ∀ j, 0 < Φ.factorPartition j) :
    UnweightedPDG (FGPDGNode V J) (FGPDGEdge Φ) (fgPDGVal Φ) where
  src
    | .factorEdge _ => .inl ()
    | .projEdge j _ => .inr (.inr j)
  tgt
    | .factorEdge j => .inr (.inr j)
    | .projEdge _ v => .inr (.inl v.1)
  cpd
    | .factorEdge j => fun _ ↦ Φ.factorPMF hZ j
    | .projEdge _ v => fun u ↦ PMF.pure ⟨u v⟩

/-- Source node of `fgToUnweightedPDG Φ hZ` on a prior edge `factorEdge j`. -/
@[simp, grind =]
lemma fgToUnweightedPDG_src_factorEdge {V : Type u₁} {J : Type u₂} {val : V → Type u₃}
    [DecidableEq V] [∀ v, Fintype (val v)] (Φ : FactorGraph V J val)
    (hZ : ∀ j, 0 < Φ.factorPartition j) (j : J) :
    (fgToUnweightedPDG Φ hZ).src (.factorEdge j) = .inl () := (rfl)

/-- Source node of `fgToUnweightedPDG Φ hZ` on a projection edge `projEdge j v`. -/
@[simp, grind =]
lemma fgToUnweightedPDG_src_projEdge {V : Type u₁} {J : Type u₂} {val : V → Type u₃}
    [DecidableEq V] [∀ v, Fintype (val v)] (Φ : FactorGraph V J val)
    (hZ : ∀ j, 0 < Φ.factorPartition j) (j : J) (v : Φ.scope j) :
    (fgToUnweightedPDG Φ hZ).src (.projEdge j v) = .inr (.inr j) := (rfl)

/-- Target node of `fgToUnweightedPDG Φ hZ` on a prior edge `factorEdge j`. -/
@[simp, grind =]
lemma fgToUnweightedPDG_tgt_factorEdge {V : Type u₁} {J : Type u₂} {val : V → Type u₃}
    [DecidableEq V] [∀ v, Fintype (val v)] (Φ : FactorGraph V J val)
    (hZ : ∀ j, 0 < Φ.factorPartition j) (j : J) :
    (fgToUnweightedPDG Φ hZ).tgt (.factorEdge j) = .inr (.inr j) := (rfl)

/-- Target node of `fgToUnweightedPDG Φ hZ` on a projection edge `projEdge j v`. -/
@[simp, grind =]
lemma fgToUnweightedPDG_tgt_projEdge {V : Type u₁} {J : Type u₂} {val : V → Type u₃}
    [DecidableEq V] [∀ v, Fintype (val v)] (Φ : FactorGraph V J val)
    (hZ : ∀ j, 0 < Φ.factorPartition j) (j : J) (v : Φ.scope j) :
    (fgToUnweightedPDG Φ hZ).tgt (.projEdge j v) = .inr (.inl v.1) := (rfl)

/-- Conditional distribution of `fgToUnweightedPDG Φ hZ` on a prior edge `factorEdge j`. -/
@[simp, grind =]
lemma fgToUnweightedPDG_cpd_factorEdge {V : Type u₁} {J : Type u₂} {val : V → Type u₃}
    [DecidableEq V] [∀ v, Fintype (val v)] (Φ : FactorGraph V J val)
    (hZ : ∀ j, 0 < Φ.factorPartition j) (j : J) (u : ULift.{max u₁ u₃} Unit) :
    (fgToUnweightedPDG Φ hZ).cpd (.factorEdge j) u = Φ.factorPMF hZ j := (rfl)

/-- Conditional distribution of `fgToUnweightedPDG Φ hZ` on a projection edge `projEdge j v`. -/
@[simp, grind =]
lemma fgToUnweightedPDG_cpd_projEdge {V : Type u₁} {J : Type u₂} {val : V → Type u₃}
    [DecidableEq V] [∀ v, Fintype (val v)] (Φ : FactorGraph V J val)
    (hZ : ∀ j, 0 < Φ.factorPartition j) (j : J) (v : Φ.scope j)
    (u : ∀ v : Φ.scope j, val v.1) :
    (fgToUnweightedPDG Φ hZ).cpd (.projEdge j v) u = PMF.pure ⟨u v⟩ := (rfl)

/-- Every projection edge $X_J \twoheadrightarrow X_v$ in `fgToUnweightedPDG` is deterministic. -/
theorem isDeterministicEdge_fgToUnweightedPDG_projEdge {V : Type u₁} {J : Type u₂}
    {val : V → Type u₃} [DecidableEq V] [∀ v, Fintype (val v)] (Φ : FactorGraph V J val)
    (hZ : ∀ j, 0 < Φ.factorPartition j) (j : J) (v : Φ.scope j) :
    (fgToUnweightedPDG Φ hZ).IsDeterministicEdge (.projEdge j v) :=
  (UnweightedPDG.isDeterministicEdge_iff).2 ⟨fun u ↦ ⟨u v⟩, fun _ ↦ rfl⟩

/-- Definition 4.4: `NonnegPDG` $\mathcal{M}_{\Psi, k} =
(\mathcal{N}_\Phi, \alpha_\theta, \beta_\theta)$ associated to a weighted factor graph
$\Psi = (\Phi, \theta)$ and $k \ge 0$, setting $\beta_J = k\theta_J, \alpha_J = \theta_J$ on
$1 \to X_J$ and $\beta_L = k, \alpha_L = 1$ on $X_J \twoheadrightarrow X_v$. -/
@[expose]
def wfgToNonnegPDG {V : Type u₁} {J : Type u₂} {val : V → Type u₃} [DecidableEq V]
    [∀ v, Fintype (val v)] (Ψ : WeightedFactorGraph V J val) (k : ℝ)
    (hZ : ∀ j, 0 < Ψ.toFactorGraph.factorPartition j) (hk : 0 ≤ k) :
    NonnegPDG (FGPDGNode V J) (FGPDGEdge Ψ.toFactorGraph) (fgPDGVal Ψ.toFactorGraph) where
  toUnweightedPDG := fgToUnweightedPDG Ψ.toFactorGraph hZ
  alpha
    | .factorEdge j => Ψ.weight j
    | .projEdge _ _ => 1
  beta
    | .factorEdge j => k * Ψ.weight j
    | .projEdge _ _ => k
  alpha_nonneg
    | .factorEdge j => Ψ.weight_nonneg j
    | .projEdge _ _ => zero_le_one
  beta_nonneg
    | .factorEdge j => mul_nonneg hk (Ψ.weight_nonneg j)
    | .projEdge _ _ => hk

/-- Underlying unweighted PDG of `wfgToNonnegPDG Ψ k hZ hk`. -/
@[simp, grind =]
lemma wfgToNonnegPDG_toUnweightedPDG {V : Type u₁} {J : Type u₂} {val : V → Type u₃}
    [DecidableEq V] [∀ v, Fintype (val v)] (Ψ : WeightedFactorGraph V J val) (k : ℝ)
    (hZ : ∀ j, 0 < Ψ.toFactorGraph.factorPartition j) (hk : 0 ≤ k) :
    (wfgToNonnegPDG Ψ k hZ hk).toUnweightedPDG = fgToUnweightedPDG Ψ.toFactorGraph hZ := (rfl)

/-- Weight $\alpha$ of `wfgToNonnegPDG Ψ k hZ hk` on a prior edge `factorEdge j`. -/
@[simp, grind =]
lemma wfgToNonnegPDG_alpha_factorEdge {V : Type u₁} {J : Type u₂} {val : V → Type u₃}
    [DecidableEq V] [∀ v, Fintype (val v)] (Ψ : WeightedFactorGraph V J val) (k : ℝ)
    (hZ : ∀ j, 0 < Ψ.toFactorGraph.factorPartition j) (hk : 0 ≤ k) (j : J) :
    (wfgToNonnegPDG Ψ k hZ hk).alpha (.factorEdge j) = Ψ.weight j := (rfl)

/-- Weight $\alpha$ of `wfgToNonnegPDG Ψ k hZ hk` on a projection edge `projEdge j v`. -/
@[simp, grind =]
lemma wfgToNonnegPDG_alpha_projEdge {V : Type u₁} {J : Type u₂} {val : V → Type u₃}
    [DecidableEq V] [∀ v, Fintype (val v)] (Ψ : WeightedFactorGraph V J val) (k : ℝ)
    (hZ : ∀ j, 0 < Ψ.toFactorGraph.factorPartition j) (hk : 0 ≤ k)
    (j : J) (v : Ψ.toFactorGraph.scope j) :
    (wfgToNonnegPDG Ψ k hZ hk).alpha (.projEdge j v) = 1 := (rfl)

/-- Weight $\beta$ of `wfgToNonnegPDG Ψ k hZ hk` on a prior edge `factorEdge j`. -/
@[simp, grind =]
lemma wfgToNonnegPDG_beta_factorEdge {V : Type u₁} {J : Type u₂} {val : V → Type u₃}
    [DecidableEq V] [∀ v, Fintype (val v)] (Ψ : WeightedFactorGraph V J val) (k : ℝ)
    (hZ : ∀ j, 0 < Ψ.toFactorGraph.factorPartition j) (hk : 0 ≤ k) (j : J) :
    (wfgToNonnegPDG Ψ k hZ hk).beta (.factorEdge j) = k * Ψ.weight j := (rfl)

/-- Weight $\beta$ of `wfgToNonnegPDG Ψ k hZ hk` on a projection edge `projEdge j v`. -/
@[simp, grind =]
lemma wfgToNonnegPDG_beta_projEdge {V : Type u₁} {J : Type u₂} {val : V → Type u₃}
    [DecidableEq V] [∀ v, Fintype (val v)] (Ψ : WeightedFactorGraph V J val) (k : ℝ)
    (hZ : ∀ j, 0 < Ψ.toFactorGraph.factorPartition j) (hk : 0 ≤ k)
    (j : J) (v : Ψ.toFactorGraph.scope j) :
    (wfgToNonnegPDG Ψ k hZ hk).beta (.projEdge j v) = k := (rfl)

/-- Strict-positivity version of Definition 4.4: when $k > 0$ and
$\theta_J > 0$ for all $J$, $\mathcal{M}_{\Psi, k}$ is a `PDG` with $\beta_L > 0$ on all edges. -/
@[expose]
def wfgToPDG {V : Type u₁} {J : Type u₂} {val : V → Type u₃} [DecidableEq V]
    [∀ v, Fintype (val v)] (Ψ : WeightedFactorGraph V J val) (k : ℝ)
    (hZ : ∀ j, 0 < Ψ.toFactorGraph.factorPartition j) (hk : 0 < k)
    (hθ : ∀ j, 0 < Ψ.weight j) :
    PDG (FGPDGNode V J) (FGPDGEdge Ψ.toFactorGraph) (fgPDGVal Ψ.toFactorGraph) where
  toUnweightedPDG := fgToUnweightedPDG Ψ.toFactorGraph hZ
  alpha
    | .factorEdge j => Ψ.weight j
    | .projEdge _ _ => 1
  beta
    | .factorEdge j => k * Ψ.weight j
    | .projEdge _ _ => k
  alpha_nonneg
    | .factorEdge j => Ψ.weight_nonneg j
    | .projEdge _ _ => zero_le_one
  beta_pos
    | .factorEdge j => mul_pos hk (hθ j)
    | .projEdge _ _ => hk

/-- Underlying `NonnegPDG` of `wfgToPDG` coincides with `wfgToNonnegPDG`. -/
@[simp, grind =]
lemma wfgToPDG_toNonnegPDG {V : Type u₁} {J : Type u₂} {val : V → Type u₃} [DecidableEq V]
    [∀ v, Fintype (val v)] (Ψ : WeightedFactorGraph V J val) (k : ℝ)
    (hZ : ∀ j, 0 < Ψ.toFactorGraph.factorPartition j) (hk : 0 < k)
    (hθ : ∀ j, 0 < Ψ.weight j) :
    (wfgToPDG Ψ k hZ hk hθ).toNonnegPDG = wfgToNonnegPDG Ψ k hZ hk.le := (rfl)

/-- For $\Phi.\mathrm{toWeightedFactorGraph}$ and $k = 1$, `wfgToPDG` coincides with
`(fgToUnweightedPDG Φ hZ).toPDG`. -/
lemma wfgToPDG_toWeightedFactorGraph_one_eq_toPDG {V : Type u₁} {J : Type u₂}
    {val : V → Type u₃} [DecidableEq V] [∀ v, Fintype (val v)] (Φ : FactorGraph V J val)
    (hZ : ∀ j, 0 < Φ.factorPartition j) :
    wfgToPDG Φ.toWeightedFactorGraph 1 hZ zero_lt_one (fun _ ↦ zero_lt_one) =
      (fgToUnweightedPDG Φ hZ).toPDG := by
  ext
  · rfl
  · rfl
  · rfl
  · rename_i e; cases e <;> rfl
  · rename_i e; cases e <;> [exact mul_one 1; rfl]

/-- Definition 4.5: weighted factor graph $\Psi_{\mathcal{M}} = (\Phi_{\mathcal{N}}, \beta)$
associated to a `NonnegPDG` $\mathcal{M} = (\mathcal{N}, \alpha, \beta)$. -/
@[expose]
def NonnegPDG.toWFG {N E : Type*} {val : N → Type*} [DecidableEq N]
    (M : NonnegPDG N E val) : WeightedFactorGraph N E val where
  toFactorGraph := pdgToFG M.toUnweightedPDG
  weight := M.beta
  weight_nonneg := M.beta_nonneg

/-- Underlying factor graph of `M.toWFG` is `pdgToFG M.toUnweightedPDG`. -/
@[simp, grind =]
lemma NonnegPDG.toWFG_toFactorGraph {N E : Type*} {val : N → Type*} [DecidableEq N]
    (M : NonnegPDG N E val) : M.toWFG.toFactorGraph = pdgToFG M.toUnweightedPDG := (rfl)

/-- Weights of `M.toWFG` are `M.beta`. -/
@[simp, grind =]
lemma NonnegPDG.toWFG_weight {N E : Type*} {val : N → Type*} [DecidableEq N]
    (M : NonnegPDG N E val) (e : E) : M.toWFG.weight e = M.beta e := (rfl)

/-- Definition 4.5: weighted factor graph $\Psi_{\mathcal{M}} = (\Phi_{\mathcal{N}}, \beta)$
associated to a `PDG` $\mathcal{M} = (\mathcal{N}, \alpha, \beta)$. -/
@[expose]
def PDG.toWFG {N E : Type*} {val : N → Type*} [DecidableEq N]
    (M : PDG N E val) : WeightedFactorGraph N E val :=
  M.toNonnegPDG.toWFG

/-- Weighted factor graph $(\Phi_{\mathcal{N}}, \mathbf{v})$ associated to an unweighted PDG
$\mathcal{N}$ and nonnegative edge weights $\mathbf{v} \ge 0$. -/
@[expose]
def pdgToWFG {N E : Type*} {val : N → Type*} [DecidableEq N]
    (U : UnweightedPDG N E val) (v : E → ℝ) (hv : ∀ e, 0 ≤ v e) :
    WeightedFactorGraph N E val where
  toFactorGraph := pdgToFG U
  weight := v
  weight_nonneg := hv

/-- Underlying factor graph of `pdgToWFG U v hv` is `pdgToFG U`. -/
@[simp, grind =]
lemma pdgToWFG_toFactorGraph {N E : Type*} {val : N → Type*} [DecidableEq N]
    (U : UnweightedPDG N E val) (v : E → ℝ) (hv : ∀ e, 0 ≤ v e) :
    (pdgToWFG U v hv).toFactorGraph = pdgToFG U := (rfl)

/-- Weights of `pdgToWFG U v hv` are `v`. -/
@[simp, grind =]
lemma pdgToWFG_weight {N E : Type*} {val : N → Type*} [DecidableEq N]
    (U : UnweightedPDG N E val) (v : E → ℝ) (hv : ∀ e, 0 ≤ v e) (e : E) :
    (pdgToWFG U v hv).weight e = v e := (rfl)

end Papers.arxiv_2012_10800

end
