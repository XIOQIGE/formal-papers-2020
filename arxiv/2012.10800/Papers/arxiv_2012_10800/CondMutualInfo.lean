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

import PaperLib.InformationTheory.Entropy.Conditional
import PaperLib.InformationTheory.Entropy.Shannon
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Probability.Independence.Conditional
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Conditional Independence, Chain Rule, and Conditional Mutual Information

This module formalizes Appendix A (Definition A.1, Definition A.2, Fact A.3, and Fact A.4) of
Oliver Richardson and Joseph Y. Halpern, *Probabilistic Dependency Graphs* (`arXiv:2012.10800v1`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2012_10800.CondIndepPMF`: discrete conditional independence
  $X \perp_\mu Y \mid Z$ (Definition A.1).
- `Papers.arxiv_2012_10800.condEntropyPMF`,
  `Papers.arxiv_2012_10800.edgeCondEntropy_eq_condEntropyPMF`:
  discrete conditional Shannon entropy $\mathrm{H}_\mu(X \mid Y)$ and its identification with
  `edgeCondEntropy`.
- `Papers.arxiv_2012_10800.condEntropyPMF_comp_self`: vanishing conditional entropy of a
  deterministic function `g ∘ Y` given `Y`.
- `Papers.arxiv_2012_10800.entropy_chain_rule_pair`,
  `Papers.arxiv_2012_10800.entropy_chain_rule_fin`:
  binary and $n$-variable chain rules for Shannon entropy (Fact A.3).
- `Papers.arxiv_2012_10800.condMutualInfoPMF`,
  `Papers.arxiv_2012_10800.condMutualInfoPMF_eq_sum`,
  `Papers.arxiv_2012_10800.condMutualInfoPMF_eq_cond_sub`,
  `Papers.arxiv_2012_10800.condMutualInfoPMF_nonneg`,
  `Papers.arxiv_2012_10800.condMutualInfoPMF_eq_zero_iff`:
  discrete conditional mutual information $\mathrm{I}_\mu(X ; Y \mid Z)$, its explicit finite-sum
  formula (Definition A.2), difference identity, non-negativity, and zero characterization
  (Fact A.4).

## Source correspondence

In `pdg-arXiv-stripped.tex` (`arXiv:2012.10800v1`):
- Definition A.1 (, lines 1955–1964): `CondIndepPMF`.
- Fact A.3 (, lines 1966–1973): `entropy_chain_rule_pair`,
  `entropy_chain_rule_fin`.
- Definition A.2 (, lines 1974–1979): `condMutualInfoPMF`,
  `condMutualInfoPMF_eq_sum`.
- Fact A.4 (, lines 1982–1993): `condMutualInfoPMF_eq_cond_sub`,
  `condMutualInfoPMF_nonneg`, `condMutualInfoPMF_eq_zero_iff`.

## Formalization notes

See `## Formalization Notes` (Section 6) in `Papers/arxiv_2012_10800/README.md` and
`Papers/arxiv_2012_10800/ErrataCounterexamples.lean` for the repaired $Y \leftrightarrow Z$ swap in
Fact A.4(1) (`\mathrm{H}_\mu(X \mid Z)` vs. literal `\mathrm{H}_\mu(X \mid Y)`) and Fact A.4(3)
($X \perp_\mu Y \mid Z$ vs. literal $X \perp_\mu Z \mid Y$).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory InformationTheory Filter Set

namespace Papers.arxiv_2012_10800

/-! ### Appendix A.2: Conditional Independence, Chain Rule, and Conditional Mutual Information -/

/-- Definition A.1: random variables `X` and `Y` are conditionally
independent given `Z` under `μ : PMF Ω` (`X ⟂_μ Y | Z`) when
$\mu(X=x, Y=y, Z=z)\,\mu(Z=z) = \mu(X=x, Z=z)\,\mu(Y=y, Z=z)$ for all $(x, y, z)$. -/
def CondIndepPMF {Ω α β γ : Type*} (μ : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) : Prop :=
  ∀ (x : α) (y : β) (z : γ),
    (μ.map (fun ω ↦ (X ω, Y ω, Z ω)) (x, y, z)).toReal * (μ.map Z z).toReal =
      (μ.map (fun ω ↦ (X ω, Z ω)) (x, z)).toReal *
        (μ.map (fun ω ↦ (Y ω, Z ω)) (y, z)).toReal

/-- Definitional unfolding of `CondIndepPMF`. -/
lemma condIndepPMF_def {Ω α β γ : Type*} (μ : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    CondIndepPMF μ X Y Z =
      ∀ (x : α) (y : β) (z : γ),
        (μ.map (fun ω ↦ (X ω, Y ω, Z ω)) (x, y, z)).toReal * (μ.map Z z).toReal =
          (μ.map (fun ω ↦ (X ω, Z ω)) (x, z)).toReal *
            (μ.map (fun ω ↦ (Y ω, Z ω)) (y, z)).toReal := (rfl)

/-- Pointwise characterization of `CondIndepPMF`. -/
@[simp, grind =]
lemma condIndepPMF_iff {Ω α β γ : Type*} {μ : PMF Ω} {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} :
    CondIndepPMF μ X Y Z ↔
      ∀ (x : α) (y : β) (z : γ),
        (μ.map (fun ω ↦ (X ω, Y ω, Z ω)) (x, y, z)).toReal * (μ.map Z z).toReal =
          (μ.map (fun ω ↦ (X ω, Z ω)) (x, z)).toReal *
            (μ.map (fun ω ↦ (Y ω, Z ω)) (y, z)).toReal := Iff.rfl

/-- Conditional Shannon entropy $\mathrm{H}_\mu(X \mid Y) \in \mathbb{R}$ of discrete random
variables `X` and `Y` under `μ : PMF Ω`. -/
def condEntropyPMF {Ω α β : Type*} [Fintype α] [Fintype β]
    (μ : PMF Ω) (X : Ω → α) (Y : Ω → β) : ℝ :=
  @InformationTheory.condEntropyRVReal Ω α β ⊤ _ _ ⊤ ⊤ X Y (@PMF.toMeasure Ω ⊤ μ)

/-- Definitional unfolding of `condEntropyPMF`. -/
lemma condEntropyPMF_def {Ω α β : Type*} [Fintype α] [Fintype β]
    (μ : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    condEntropyPMF μ X Y =
      @InformationTheory.condEntropyRVReal Ω α β ⊤ _ _ ⊤ ⊤ X Y (@PMF.toMeasure Ω ⊤ μ) := (rfl)

/-- `edgeCondEntropy G μ e` coincides with `condEntropyPMF` of target given source. -/
@[simp, grind =]
lemma edgeCondEntropy_eq_condEntropyPMF {N E : Type*} {val : N → Type*} [∀ X, Fintype (val X)]
    (G : PDGMultigraph N E val) (μ : PMF (World val)) (e : E) :
    edgeCondEntropy G μ e =
      condEntropyPMF μ (worldCoord val (G.tgt e)) (worldCoord val (G.src e)) := by
  rw [edgeCondEntropy_def, condEntropyPMF_def]

private lemma finite_discreteMeasurableSpace {X : Type*} [Finite X]
    [MeasurableSpace X] [MeasurableSingletonClass X] :
    DiscreteMeasurableSpace X :=
  ⟨fun s ↦ s.toFinite.measurableSet⟩

private lemma measurableSpace_eq_top_of_discrete {X : Type*}
    (m : MeasurableSpace X) (hd : @DiscreteMeasurableSpace X m) : m = ⊤ :=
  @eq_top_iff (MeasurableSpace X) _ _ m |>.mpr fun s _ ↦
    @DiscreteMeasurableSpace.forall_measurableSet X m hd s

private lemma condEntropyPMF_eq_rv {Ω α β : Type*} [Fintype α] [Fintype β]
    [mΩ : MeasurableSpace Ω] [hdΩ : DiscreteMeasurableSpace Ω]
    [mα : MeasurableSpace α] [MeasurableSingletonClass α]
    [mβ : MeasurableSpace β] [MeasurableSingletonClass β]
    (μ : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    condEntropyPMF μ X Y = condEntropyRVReal X Y μ.toMeasure := by
  have hmΩ : mΩ = ⊤ := measurableSpace_eq_top_of_discrete mΩ hdΩ
  have hmα : mα = ⊤ := measurableSpace_eq_top_of_discrete mα finite_discreteMeasurableSpace
  have hmβ : mβ = ⊤ := measurableSpace_eq_top_of_discrete mβ finite_discreteMeasurableSpace
  clear hdΩ
  subst hmΩ hmα hmβ
  rw [condEntropyPMF_def]

/-- Conditional entropy of a deterministic function `g ∘ Y` given `Y` vanishes. -/
theorem condEntropyPMF_comp_self {Ω α β : Type*} [Fintype α] [Fintype β]
    (μ : PMF Ω) (g : β → α) (Y : Ω → β) :
    condEntropyPMF μ (g ∘ Y) Y = 0 := by
  let _ : MeasurableSpace Ω := ⊤
  let _ : DiscreteMeasurableSpace Ω := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤
  have _ : IsProbabilityMeasure (@PMF.toMeasure Ω ⊤ μ) := PMF.toMeasure.isProbabilityMeasure μ
  rw [condEntropyPMF_def]
  exact condEntropyRVReal_comp_self (g := g) Measurable.of_discrete
    Measurable.of_discrete.aemeasurable

/-- Definition A.2: conditional mutual information
$\mathrm{I}_\mu(X ; Y \mid Z) \in \mathbb{R}$ between discrete random variables `X` and `Y`
given `Z` under `μ : PMF Ω`. -/
def condMutualInfoPMF {Ω α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (μ : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) : ℝ :=
  @InformationTheory.condMutualInfoRVReal Ω α β γ ⊤ _ _ _ ⊤ ⊤ ⊤ X Y Z (@PMF.toMeasure Ω ⊤ μ)

/-- Definitional unfolding of `condMutualInfoPMF`. -/
lemma condMutualInfoPMF_def {Ω α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (μ : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    condMutualInfoPMF μ X Y Z =
      @InformationTheory.condMutualInfoRVReal Ω α β γ ⊤ _ _ _ ⊤ ⊤ ⊤ X Y Z
        (@PMF.toMeasure Ω ⊤ μ) := (rfl)

private lemma condMutualInfoPMF_eq_rv {Ω α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [mΩ : MeasurableSpace Ω] [hdΩ : DiscreteMeasurableSpace Ω]
    [mα : MeasurableSpace α] [MeasurableSingletonClass α]
    [mβ : MeasurableSpace β] [MeasurableSingletonClass β]
    [mγ : MeasurableSpace γ] [MeasurableSingletonClass γ]
    (μ : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    condMutualInfoPMF μ X Y Z = condMutualInfoRVReal X Y Z μ.toMeasure := by
  have hmΩ : mΩ = ⊤ := measurableSpace_eq_top_of_discrete mΩ hdΩ
  have hmα : mα = ⊤ := measurableSpace_eq_top_of_discrete mα finite_discreteMeasurableSpace
  have hmβ : mβ = ⊤ := measurableSpace_eq_top_of_discrete mβ finite_discreteMeasurableSpace
  have hmγ : mγ = ⊤ := measurableSpace_eq_top_of_discrete mγ finite_discreteMeasurableSpace
  clear hdΩ
  subst hmΩ hmα hmβ hmγ
  rw [condMutualInfoPMF_def]

private lemma withTopDiscrete4 {Ω : Type*} (α β γ : Type*) {P : Prop} (μ : PMF Ω)
    (h : ∀ [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
           [MeasurableSpace α] [DiscreteMeasurableSpace α]
           [MeasurableSpace β] [DiscreteMeasurableSpace β]
           [MeasurableSpace γ] [DiscreteMeasurableSpace γ],
      IsProbabilityMeasure μ.toMeasure → P) : P := by
  let _ : MeasurableSpace Ω := ⊤
  let _ : DiscreteMeasurableSpace Ω := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace α := ⊤
  let _ : DiscreteMeasurableSpace α := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace β := ⊤
  let _ : DiscreteMeasurableSpace β := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace γ := ⊤
  let _ : DiscreteMeasurableSpace γ := ⟨fun _ ↦ trivial⟩
  exact h (PMF.toMeasure.isProbabilityMeasure μ)

private lemma toMeasure_top_map_apply_real {Ω α : Type*}
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : PMF Ω) (f : Ω → α) (a : α) :
    (Measure.map f μ.toMeasure).real {a} = (μ.map f a).toReal := by
  rw [PMF.toMeasure_map (f := f) μ Measurable.of_discrete, Measure.real,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)]

private lemma toMeasure_top_shannonEntropyRVReal {Ω α : Type*} [Fintype α]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : PMF Ω) (f : Ω → α) :
    shannonEntropyRVReal f μ.toMeasure = pmfShannonEntropyReal (μ.map f) := by
  rw [shannonEntropyRVReal_def, PMF.toMeasure_map (f := f) μ Measurable.of_discrete,
    shannonEntropyReal_toMeasure]

private lemma pmf_map_fst_real_eq_sum {Ω A B : Type*} [Fintype B]
    (μ : PMF Ω) (f : Ω → A) (g : Ω → B) (a : A) :
    (μ.map f a).toReal = ∑ b : B, (μ.map (fun ω ↦ (f ω, g ω)) (a, b)).toReal := by
  have hfst : μ.map f = (μ.map (fun ω ↦ (f ω, g ω))).map Prod.fst :=
    (PMF.map_comp (fun ω ↦ (f ω, g ω)) μ Prod.fst).symm
  rw [hfst, PMF.map_fst_apply_fintype,
    ENNReal.toReal_sum fun b _ ↦ (μ.map _).apply_ne_top (a, b)]

/-- Fact A.3 (, binary form):
$\mathrm{H}_\mu(X, Y) = \mathrm{H}_\mu(Y \mid X) + \mathrm{H}_\mu(X)$. -/
theorem entropy_chain_rule_pair {Ω α β : Type*} [Fintype α] [Fintype β]
    (μ : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    pmfShannonEntropyReal (μ.map (fun ω ↦ (X ω, Y ω))) =
      condEntropyPMF μ Y X + pmfShannonEntropyReal (μ.map X) := by
  let _ : MeasurableSpace Ω := ⊤
  let _ : DiscreteMeasurableSpace Ω := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace α := ⊤
  let _ : DiscreteMeasurableSpace α := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace β := ⊤
  let _ : DiscreteMeasurableSpace β := ⟨fun _ ↦ trivial⟩
  have _ : IsProbabilityMeasure μ.toMeasure := PMF.toMeasure.isProbabilityMeasure μ
  rw [← toMeasure_top_shannonEntropyRVReal, ← toMeasure_top_shannonEntropyRVReal,
    condEntropyPMF_eq_rv, shannonEntropyRVReal_prod_eq_left
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable, add_comm]

/-- Fact A.3 (, $n$-variable form):
$\mathrm{H}(\mu) = \sum_{i : \mathrm{Fin}\,n} \mathrm{H}_\mu(X_i \mid X_{< i})$. -/
theorem entropy_chain_rule_fin {n : ℕ} {α : Fin n → Type*} [∀ i, Fintype (α i)]
    (μ : PMF (∀ i : Fin n, α i)) :
    pmfShannonEntropyReal μ = ∑ i : Fin n,
      condEntropyPMF μ (fun x ↦ x i)
        (fun x (j : Fin i.val) ↦ x ⟨j.val, j.isLt.trans i.isLt⟩) := by
  let _ : ∀ i, MeasurableSpace (α i) := fun _ ↦ ⊤
  let _ : ∀ i, DiscreteMeasurableSpace (α i) := fun _ ↦ ⟨fun _ ↦ trivial⟩
  let _ : DiscreteMeasurableSpace (∀ i : Fin n, α i) := finite_discreteMeasurableSpace
  have _ : IsProbabilityMeasure μ.toMeasure := PMF.toMeasure.isProbabilityMeasure μ
  have hid : μ.map (fun x (i : Fin n) ↦ x i) = μ := PMF.map_id μ
  rw [← hid, ← toMeasure_top_shannonEntropyRVReal,
    shannonEntropyRVReal_pi_fin (P := μ.toMeasure)
      (U := fun i x ↦ x i) fun _ ↦ Measurable.of_discrete.aemeasurable]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [condEntropyPMF_eq_rv, hid]

/-- Fact A.4(1) (, difference identity):
$\mathrm{I}_\mu(X ; Y \mid Z) = \mathrm{H}_\mu(X \mid Z) - \mathrm{H}_\mu(X \mid Y, Z)$. -/
theorem condMutualInfoPMF_eq_cond_sub {Ω α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (μ : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    condMutualInfoPMF μ X Y Z =
      condEntropyPMF μ X Z - condEntropyPMF μ X (fun ω ↦ (Y ω, Z ω)) := by
  refine withTopDiscrete4 α β γ μ fun _ ↦ ?_
  rw [condMutualInfoPMF_eq_rv, condEntropyPMF_eq_rv, condEntropyPMF_eq_rv]
  exact condMutualInfoRVReal_eq_cond_sub
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable

/-- Fact A.4(2) (, non-negativity): $\mathrm{I}_\mu(X ; Y \mid Z) \ge 0$. -/
theorem condMutualInfoPMF_nonneg {Ω α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (μ : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    0 ≤ condMutualInfoPMF μ X Y Z := by
  refine withTopDiscrete4 α β γ μ fun _ ↦ ?_
  rw [condMutualInfoPMF_eq_rv]
  exact condMutualInfoRVReal_nonneg
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable

/-- Fact A.4(3) (, relation to conditional independence):
$\mathrm{I}_\mu(X ; Y \mid Z) = 0 \iff X \perp_\mu Y \mid Z$. -/
theorem condMutualInfoPMF_eq_zero_iff {Ω α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (μ : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    condMutualInfoPMF μ X Y Z = 0 ↔ CondIndepPMF μ X Y Z := by
  refine withTopDiscrete4 α β γ μ fun _ ↦ ?_
  let P := μ.toMeasure
  rw [condMutualInfoPMF_eq_rv, condMutualInfoRVReal_eq_zero_iff
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable, condIndepPMF_iff]
  refine forall₃_congr fun x y z ↦ ?_
  have h1 : P.real (X ⁻¹' {x} ∩ (Y ⁻¹' {y} ∩ Z ⁻¹' {z})) =
      (μ.map (fun ω ↦ (X ω, Y ω, Z ω)) (x, y, z)).toReal := by
    rw [← toMeasure_top_map_apply_real]
    simp only [Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
    congr 2; ext ω; simp
  have h2 : P.real (Z ⁻¹' {z}) = (μ.map Z z).toReal := by
    rw [← toMeasure_top_map_apply_real]
    simp only [Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
    rfl
  have h3 : P.real (X ⁻¹' {x} ∩ Z ⁻¹' {z}) = (μ.map (fun ω ↦ (X ω, Z ω)) (x, z)).toReal := by
    rw [← toMeasure_top_map_apply_real]
    simp only [Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
    congr 2; ext ω; simp
  have h4 : P.real (Y ⁻¹' {y} ∩ Z ⁻¹' {z}) = (μ.map (fun ω ↦ (Y ω, Z ω)) (y, z)).toReal := by
    rw [← toMeasure_top_map_apply_real]
    simp only [Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
    congr 2; ext ω; simp
  rw [h1, h2, h3, h4]

/-- Definition A.2: explicit finite-sum representation
$\mathrm{I}_\mu(X ; Y \mid Z) = \sum_{x, y, z} \mu(x, y, z)
\log \frac{\mu(z)\,\mu(x, y, z)}{\mu(x, z)\,\mu(y, z)}$. -/
theorem condMutualInfoPMF_eq_sum {Ω α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (μ : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    condMutualInfoPMF μ X Y Z =
      ∑ x : α, ∑ y : β, ∑ z : γ,
        (μ.map (fun ω ↦ (X ω, Y ω, Z ω)) (x, y, z)).toReal *
          Real.log
            (((μ.map Z z).toReal * (μ.map (fun ω ↦ (X ω, Y ω, Z ω)) (x, y, z)).toReal) /
              ((μ.map (fun ω ↦ (X ω, Z ω)) (x, z)).toReal *
                (μ.map (fun ω ↦ (Y ω, Z ω)) (y, z)).toReal)) := by
  refine withTopDiscrete4 α β γ μ fun _ ↦ ?_
  let P := μ.toMeasure
  rw [condMutualInfoPMF_eq_rv, condMutualInfoRVReal_eq_joint
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable]
  let p3 : α × β × γ → ℝ := fun t ↦ (μ.map (fun ω ↦ (X ω, Y ω, Z ω)) t).toReal
  let pXZ : α × γ → ℝ := fun t ↦ (μ.map (fun ω ↦ (X ω, Z ω)) t).toReal
  let pYZ : β × γ → ℝ := fun t ↦ (μ.map (fun ω ↦ (Y ω, Z ω)) t).toReal
  let pZ : γ → ℝ := fun z ↦ (μ.map Z z).toReal
  have hmXZ : ∀ x z, pXZ (x, z) = ∑ y : β, p3 (x, y, z) := fun x z ↦ by
    dsimp only [pXZ, p3]
    rw [pmf_map_fst_real_eq_sum μ (fun ω ↦ (X ω, Z ω)) Y (x, z)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    congr 1; rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun ω ↦ ?_
    by_cases hx : x = X ω <;> by_cases hy : y = Y ω <;> by_cases hz : z = Z ω <;> simp [hx, hy, hz]
  have hmYZ : ∀ y z, pYZ (y, z) = ∑ x : α, p3 (x, y, z) := fun y z ↦ by
    dsimp only [pYZ, p3]
    rw [pmf_map_fst_real_eq_sum μ (fun ω ↦ (Y ω, Z ω)) X (y, z)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    congr 1; rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun ω ↦ ?_
    by_cases hx : x = X ω <;> by_cases hy : y = Y ω <;> by_cases hz : z = Z ω <;> simp [hx, hy, hz]
  have hmZ : ∀ z, pZ z = ∑ x : α, ∑ y : β, p3 (x, y, z) := fun z ↦ by
    dsimp only [pZ]
    rw [pmf_map_fst_real_eq_sum μ Z X z]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hswap : (μ.map (fun ω ↦ (Z ω, X ω)) (z, x)).toReal = pXZ (x, z) := by
      dsimp only [pXZ]
      congr 1; rw [PMF.map_apply, PMF.map_apply]
      refine tsum_congr fun ω ↦ ?_
      by_cases hx : x = X ω <;> by_cases hz : z = Z ω <;> simp [hx, hz]
    rw [hswap, hmXZ]
  have hterm : ∀ x y z,
      p3 (x, y, z) * Real.log ((pZ z * p3 (x, y, z)) / (pXZ (x, z) * pYZ (y, z))) =
        p3 (x, y, z) * (-Real.log (pXZ (x, z))) + p3 (x, y, z) * (-Real.log (pYZ (y, z))) -
          Real.negMulLog (p3 (x, y, z)) - p3 (x, y, z) * (-Real.log (pZ z)) := fun x y z ↦ by
    rcases eq_or_lt_of_le (show 0 ≤ p3 (x, y, z) from ENNReal.toReal_nonneg) with h0 | hpos
    · rw [← h0]; simp
    · have hXZ_pos : 0 < pXZ (x, z) := lt_of_lt_of_le hpos <| by
        rw [hmXZ]
        exact Finset.single_le_sum (f := fun y ↦ p3 (x, y, z))
          (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ y)
      have hYZ_pos : 0 < pYZ (y, z) := lt_of_lt_of_le hpos <| by
        rw [hmYZ]
        exact Finset.single_le_sum (f := fun x ↦ p3 (x, y, z))
          (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ x)
      have hZ_pos : 0 < pZ z := lt_of_lt_of_le hXZ_pos <| by
        rw [hmZ]; refine le_trans ?_ (Finset.single_le_sum
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ x))
        rw [hmXZ]
      rw [Real.log_div (mul_pos hZ_pos hpos).ne' (mul_pos hXZ_pos hYZ_pos).ne',
        Real.log_mul hZ_pos.ne' hpos.ne', Real.log_mul hXZ_pos.ne' hYZ_pos.ne',
        Real.negMulLog]; ring
  change shannonEntropyRVReal (fun ω ↦ (X ω, Z ω)) P +
      shannonEntropyRVReal (fun ω ↦ (Y ω, Z ω)) P -
      shannonEntropyRVReal (fun ω ↦ ((X ω, Y ω), Z ω)) P - shannonEntropyRVReal Z P =
    ∑ x : α, ∑ y : β, ∑ z : γ,
      p3 (x, y, z) * Real.log ((pZ z * p3 (x, y, z)) / (pXZ (x, z) * pYZ (y, z)))
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : shannonEntropyRVReal (fun ω ↦ (X ω, Z ω)) P =
      ∑ x : α, ∑ y : β, ∑ z : γ, p3 (x, y, z) * (-Real.log (pXZ (x, z))) := by
    rw [toMeasure_top_shannonEntropyRVReal, pmfShannonEntropyReal_def, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← Finset.sum_mul, ← hmXZ x z, Real.negMulLog]; ring
  have h2 : shannonEntropyRVReal (fun ω ↦ (Y ω, Z ω)) P =
      ∑ x : α, ∑ y : β, ∑ z : γ, p3 (x, y, z) * (-Real.log (pYZ (y, z))) := by
    rw [toMeasure_top_shannonEntropyRVReal, pmfShannonEntropyReal_def, Fintype.sum_prod_type]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← Finset.sum_mul, ← hmYZ y z, Real.negMulLog]; ring
  have h3 : shannonEntropyRVReal (fun ω ↦ ((X ω, Y ω), Z ω)) P =
      ∑ x : α, ∑ y : β, ∑ z : γ, Real.negMulLog (p3 (x, y, z)) := by
    rw [← shannonEntropyRVReal_comp_equiv
        (MeasurableEquiv.prodAssoc : (α × β) × γ ≃ᵐ α × β × γ)
        Measurable.of_discrete.aemeasurable,
      toMeasure_top_shannonEntropyRVReal, pmfShannonEntropyReal_def, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _
  have h4 : shannonEntropyRVReal Z P =
      ∑ x : α, ∑ y : β, ∑ z : γ, p3 (x, y, z) * (-Real.log (pZ z)) := by
    rw [toMeasure_top_shannonEntropyRVReal, pmfShannonEntropyReal_def]
    conv_rhs =>
      rw [Finset.sum_comm]
      enter [2, y]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hsum : (∑ y : β, ∑ x : α, p3 (x, y, z) * (-Real.log (pZ z))) =
        (∑ x : α, ∑ y : β, p3 (x, y, z)) * (-Real.log (pZ z)) := by
      rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul]
    change Real.negMulLog (pZ z) = _
    rw [hsum, ← hmZ z, Real.negMulLog]; ring
  rw [h1, h2, h3, h4]

end Papers.arxiv_2012_10800

end
