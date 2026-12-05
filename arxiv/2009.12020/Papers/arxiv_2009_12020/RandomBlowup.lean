module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Wigderson, "An improved lower bound
   on multicolor Ramsey numbers", arXiv:2009.12020 (v2), https://arxiv.org/abs/2009.12020.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.DiagonalBounds
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2009_12020.ConlonFerberGraph

import PaperLib.Combinatorics.ExtremalGraphTheory.RamseyAlteration
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Wigderson's Random Blowup Coloring and Multicolor Ramsey Lower Bounds

Probabilistic construction of Wigderson's random $(m + 2)$-edge-labeling $\chi$ of $K_N$ obtained by
overlaying $m$ independent uniform random blowups of the binary Conlon–Ferber graph $G_0$ and
uniformly $2$-coloring all remaining edges, proving the exponential lower bound
$r(t; \ell) \ge (2^{3 \ell / 8 - 1 / 4})^{t - o(t)}$ for all $\ell \ge 2$.

## Main declarations

- **Sample space and uniform probability law**:
  - `Papers.arxiv_2009_12020.WigdersonSample`, `Papers.arxiv_2009_12020.wigdersonSample_def`,
    `Papers.arxiv_2009_12020.card_wigdersonSample`: finite sample space of $m$ blowup maps
    $\mathrm{Fin}\,N \to V$ paired with a fallback $2$-labeling $E(K_N) \to \mathrm{Fin}\,2$.
  - `Papers.arxiv_2009_12020.wigdersonMeasure`, `Papers.arxiv_2009_12020.wigdersonMeasure_def`,
    `Papers.arxiv_2009_12020.instIsProbabilityMeasureWigdersonMeasure`,
    `Papers.arxiv_2009_12020.wigdersonMeasure_eq_prod`,
    `Papers.arxiv_2009_12020.wigdersonMeasure_apply_finset`,
    `Papers.arxiv_2009_12020.wigdersonMeasure_setOf_eq`: uniform probability measure on
    `Papers.arxiv_2009_12020.WigdersonSample` and its finite-counting formulas.
  - `Papers.arxiv_2009_12020.indepFun_wigdersonSample_fst_snd`,
    `Papers.arxiv_2009_12020.map_wigdersonSample_blowup`,
    `Papers.arxiv_2009_12020.iIndepFun_wigdersonSample_blowup`,
    `Papers.arxiv_2009_12020.map_wigdersonSample_fallback`,
    `Papers.arxiv_2009_12020.iIndepFun_wigdersonSample_fallback`: mutual independence and uniform
    marginals of the $m$ blowup maps and fallback edge choices.
- **Wigderson's $(m + 2)$-coloring $\chi$**:
  - `Papers.arxiv_2009_12020.wigdersonColoring`, `Papers.arxiv_2009_12020.wigdersonColoring_def`,
    `Papers.arxiv_2009_12020.wigdersonColoring_get_eq_castAdd_iff`,
    `Papers.arxiv_2009_12020.ne_of_wigdersonColoring_get_eq_castAdd`,
    `Papers.arxiv_2009_12020.wigdersonColoring_get_eq_natAdd_iff`,
    `Papers.arxiv_2009_12020.wigdersonColoring_labelGraph_castAdd_adj`,
    `Papers.arxiv_2009_12020.wigdersonColoring_labelGraph_natAdd_adj`: minimum-index blowup
    $(m + 2)$-coloring with random $2$-color fallback and edge/color-class characterizations.
- **Clique-freeness, quantitative union bound, and main theorems**:
  - `Papers.arxiv_2009_12020.wigdersonColoring_labelGraph_castAdd_cliqueFree`: deterministic
    $K_t$-freeness of each of the first $m$ blowup color classes for positive even $t$.
  - `Papers.arxiv_2009_12020.wigdersonMeasure_not_cliqueFree_le`,
    `Papers.arxiv_2009_12020.wigdersonMeasure_cliqueFree_pos_of_lt`,
    `Papers.arxiv_2009_12020.lt_multicolorCliqueRamsey_of_wigdersonMeasure_pos`: explicit
    non-asymptotic finite union bound and Ramsey lower-bound criterion.
  - `Papers.arxiv_2009_12020.exists_isLittleO_wigdersonColoring_cliqueFree_prob_pos`,
    `Papers.arxiv_2009_12020.exists_isLittleO_wigderson_main`,
    `Papers.arxiv_2009_12020.exists_isLittleO_wigdersonMeasure_not_cliqueFree_tendsto_zero`:
    sub-threshold positivity, exact $N(t) = 2^{3 m t / 8 + t / 2 - o(t)}$ realization with
    $r(t; m + 2) \ge 2^{3 m t / 8 + t / 2 - o(t)}$, and $o(1)$ bad-event decay along even $t$.
  - `Papers.arxiv_2009_12020.wigderson_exponent_sub_two`,
    `Papers.arxiv_2009_12020.exists_isLittleO_multicolorCliqueRamsey_wigderson`,
    `Papers.arxiv_2009_12020.exists_isLittleO_eventually_multicolorCliqueRamsey_wigderson`,
    `Papers.arxiv_2009_12020.exists_isLittleO_multicolorCliqueRamsey_three`,
    `Papers.arxiv_2009_12020.exists_isLittleO_multicolorCliqueRamsey_four`: $m = \ell - 2$
    exponent identity, general $\ell \ge 2$ multicolor Ramsey bound, and $\ell = 3, 4$
    specializations.
  - `Papers.arxiv_2009_12020.exists_wigderson_four_color_nonvacuous_witness`: concrete joint
    non-vacuity witness at $(t, m, \ell, N) = (4, 2, 4, 6)$.

## Source correspondence

Corresponds to Sections 1–2 of Yuval Wigderson, *An improved lower bound on multicolor Ramsey
numbers* (`arXiv:2009.12020v2`, `main.tex`, lines 51–56 and 79–118):
- Theorem 1 (lines 51–56):
  `Papers.arxiv_2009_12020.exists_isLittleO_multicolorCliqueRamsey_wigderson`,
  `Papers.arxiv_2009_12020.exists_isLittleO_eventually_multicolorCliqueRamsey_wigderson`.
- Construction of $\chi$ (lines 79–81): `Papers.arxiv_2009_12020.WigdersonSample`,
  `Papers.arxiv_2009_12020.wigdersonMeasure`,
  `Papers.arxiv_2009_12020.iIndepFun_wigdersonSample_blowup`,
  `Papers.arxiv_2009_12020.map_wigdersonSample_blowup`,
  `Papers.arxiv_2009_12020.iIndepFun_wigdersonSample_fallback`,
  `Papers.arxiv_2009_12020.map_wigdersonSample_fallback`,
  `Papers.arxiv_2009_12020.indepFun_wigdersonSample_fst_snd`,
  `Papers.arxiv_2009_12020.wigdersonColoring`,
  `Papers.arxiv_2009_12020.ne_of_wigdersonColoring_get_eq_castAdd`.
- Theorem 4 and proof (lines 83–85 and 89–112):
  `Papers.arxiv_2009_12020.wigdersonColoring_labelGraph_castAdd_cliqueFree`,
  `Papers.arxiv_2009_12020.wigdersonMeasure_not_cliqueFree_le`,
  `Papers.arxiv_2009_12020.exists_isLittleO_wigdersonColoring_cliqueFree_prob_pos`,
  `Papers.arxiv_2009_12020.exists_isLittleO_wigderson_main`,
  `Papers.arxiv_2009_12020.exists_isLittleO_wigdersonMeasure_not_cliqueFree_tendsto_zero`.
- Remark ($m = \ell - 2$, lines 86–88): `Papers.arxiv_2009_12020.wigderson_exponent_sub_two`.
- Specializations $m = 1$ ($\ell = 3$) and $m = 2$ ($\ell = 4$) (lines 114–117):
  `Papers.arxiv_2009_12020.exists_isLittleO_multicolorCliqueRamsey_three`,
  `Papers.arxiv_2009_12020.exists_isLittleO_multicolorCliqueRamsey_four`,
  `Papers.arxiv_2009_12020.exists_wigderson_four_color_nonvacuous_witness`.

## Implementation notes

In Theorem 4 (line 84), the construction of $V \subset \mathbb{F}_2^t$ and $G_0$ in Section 2 is
set up under "Let $t$ be even" (line 63, with $t \ge 1$ from line 38): the probabilistic statement
for $\chi$ holds for all positive even $t$, while the Ramsey lower bound
$r(t; m + 2) \ge 2^{3 m t / 8 + t / 2 - o(t)}$ holds unconditionally for every $t > 0$ via
monotonicity from $t - 1$ for odd $t \ge 3$ (shifting $o(t)$ by $O(1)$). Both are formalized in
`Papers.arxiv_2009_12020.exists_isLittleO_wigderson_main`.
-/

public section

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory SimpleGraph Topology
open scoped ENNReal NNReal Nat

namespace Papers.arxiv_2009_12020

/-! ### 1. Finite sample space and uniform probability measure -/

/-- Sample space for Wigderson's random `(m + 2)`-coloring of `⊤ : SimpleGraph (Fin N)`, consisting
of `m` blowup maps `Fin N → evenWeightSubmodule t` paired with a fallback `2`-labeling of the edge
set of `⊤ : SimpleGraph (Fin N)`. -/
abbrev WigdersonSample (t m N : ℕ) : Type :=
  (Fin m → Fin N → evenWeightSubmodule t) × ((⊤ : SimpleGraph (Fin N)).edgeSet → Fin 2)

/-- Definitional expansion of `Papers.arxiv_2009_12020.WigdersonSample`. -/
theorem wigdersonSample_def (t m N : ℕ) :
    WigdersonSample t m N =
      ((Fin m → Fin N → evenWeightSubmodule t) × ((⊤ : SimpleGraph (Fin N)).edgeSet → Fin 2)) := by
  rfl

/-- Exact cardinality of `Papers.arxiv_2009_12020.WigdersonSample`: for all `t, m, N : ℕ`,
`|WigdersonSample t m N| = |evenWeightSubmodule t| ^ (m * N) * 2 ^ N.choose 2`. -/
theorem card_wigdersonSample (t m N : ℕ) :
    Fintype.card (WigdersonSample t m N) =
      (Fintype.card (evenWeightSubmodule t)) ^ (m * N) * 2 ^ (N.choose 2) := by
  have hedge : Fintype.card (⊤ : SimpleGraph (Fin N)).edgeSet = N.choose 2 := by
    rw [← edgeFinset_card, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    ← pow_mul, mul_comm N m, Fintype.card_fun, Fintype.card_fin, hedge]

/-- Uniform probability measure on `Papers.arxiv_2009_12020.WigdersonSample`, defined via
`ProbabilityTheory.uniformOn Set.univ`. -/
noncomputable def wigdersonMeasure (t m N : ℕ) : Measure (WigdersonSample t m N) :=
  uniformOn Set.univ

/-- Definitional expansion of `Papers.arxiv_2009_12020.wigdersonMeasure`. -/
theorem wigdersonMeasure_def (t m N : ℕ) :
    wigdersonMeasure t m N = uniformOn (Set.univ : Set (WigdersonSample t m N)) := by
  rfl

/-- `Papers.arxiv_2009_12020.wigdersonMeasure` is a probability measure for every `t, m, N : ℕ`. -/
instance instIsProbabilityMeasureWigdersonMeasure (t m N : ℕ) :
    IsProbabilityMeasure (wigdersonMeasure t m N) := by
  rw [wigdersonMeasure_def]
  infer_instance

private lemma uniformOn_univ_prod_eq {α β : Type*} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] :
    uniformOn (Set.univ : Set (α × β)) =
      (uniformOn (Set.univ : Set α)).prod (uniformOn (Set.univ : Set β)) := by
  cases nonempty_fintype α
  cases nonempty_fintype β
  refine Measure.ext_of_singleton fun ⟨a, b⟩ ↦ ?_
  have hsing : ({(a, b)} : Set (α × β)) = ({a} : Set α) ×ˢ ({b} : Set β) := by
    ext ⟨x, y⟩; simp [Prod.ext_iff]
  rw [hsing, Measure.prod_prod, ← hsing]
  simp [uniformOn_univ, ENNReal.mul_inv]

/-- Product decomposition of `Papers.arxiv_2009_12020.wigdersonMeasure` as the product of the
uniform measure on blowup tuples and the uniform measure on fallback `2`-labelings. -/
theorem wigdersonMeasure_eq_prod (t m N : ℕ) :
    wigdersonMeasure t m N =
      (uniformOn (Set.univ : Set (Fin m → Fin N → evenWeightSubmodule t))).prod
        (uniformOn (Set.univ : Set ((⊤ : SimpleGraph (Fin N)).edgeSet → Fin 2))) := by
  rw [wigdersonMeasure_def]
  exact uniformOn_univ_prod_eq

/-- Evaluation of `Papers.arxiv_2009_12020.wigdersonMeasure` on a finite subset `A` of the sample
space. -/
theorem wigdersonMeasure_apply_finset (t m N : ℕ) (A : Finset (WigdersonSample t m N)) :
    wigdersonMeasure t m N (A : Set (WigdersonSample t m N)) =
      (#A : ℝ≥0∞) / (Fintype.card (WigdersonSample t m N) : ℝ≥0∞) := by
  classical
  rw [wigdersonMeasure_def, ← Finset.coe_univ, uniformOn_apply_finset, Finset.univ_inter,
    Finset.card_univ]

/-- Evaluation of `Papers.arxiv_2009_12020.wigdersonMeasure` on a decidable event `{ω | P ω}` as
the ratio of favorable samples to total samples. -/
theorem wigdersonMeasure_setOf_eq (t m N : ℕ) (P : WigdersonSample t m N → Prop)
    [DecidablePred P] :
    wigdersonMeasure t m N {ω | P ω} =
      (#(Finset.univ.filter P) : ℝ≥0∞) / (Fintype.card (WigdersonSample t m N) : ℝ≥0∞) := by
  have hcoe : {ω : WigdersonSample t m N | P ω} =
      ((Finset.univ.filter P : Finset (WigdersonSample t m N)) : Set (WigdersonSample t m N)) := by
    ext ω; simp
  rw [hcoe, wigdersonMeasure_apply_finset]

/-- Under `Papers.arxiv_2009_12020.wigdersonMeasure`, the tuple of `m` blowup maps and the
fallback `2`-labeling are independent. -/
theorem indepFun_wigdersonSample_fst_snd (t m N : ℕ) :
    IndepFun Prod.fst Prod.snd (wigdersonMeasure t m N) := by
  rw [wigdersonMeasure_eq_prod]
  exact indepFun_prod (X := id) (Y := id) measurable_id measurable_id

private lemma map_fst_wigdersonMeasure (t m N : ℕ) :
    (wigdersonMeasure t m N).map Prod.fst =
      uniformOn (Set.univ : Set (Fin m → Fin N → evenWeightSubmodule t)) := by
  rw [wigdersonMeasure_eq_prod, Measure.map_fst_prod, measure_univ, one_smul]

private lemma map_snd_wigdersonMeasure (t m N : ℕ) :
    (wigdersonMeasure t m N).map Prod.snd =
      uniformOn (Set.univ : Set ((⊤ : SimpleGraph (Fin N)).edgeSet → Fin 2)) := by
  rw [wigdersonMeasure_eq_prod, Measure.map_snd_prod, measure_univ, one_smul]

private lemma map_eval_uniformOn_univ {ι α : Type*} [Finite ι] [Finite α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (i : ι) :
    (uniformOn (Set.univ : Set (ι → α))).map (fun f : ι → α ↦ f i) =
      uniformOn (Set.univ : Set α) := by
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype α
  refine Measure.ext_of_singleton fun a ↦ ?_
  rw [Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton a)]
  have hpre : (fun f : ι → α ↦ f i) ⁻¹' {a} =
      ((Finset.univ.filter fun f : ι → α ↦ f i = a : Finset (ι → α)) : Set (ι → α)) := by
    ext f; simp
  rw [hpre, ← Finset.coe_singleton a, ← Finset.coe_univ, uniformOn_apply_finset,
    Finset.univ_inter, Finset.card_univ, ← Finset.coe_univ, uniformOn_apply_finset,
    Finset.univ_inter, Finset.card_singleton, Finset.card_univ, Nat.cast_one]
  let e : ({f : ι → α // f ∈ Finset.univ.filter fun f : ι → α ↦ f i = a} × α) ≃ (ι → α) :=
    { toFun := fun p j ↦ if j = i then p.2 else p.1.1 j
      invFun := fun f ↦
        (⟨fun j ↦ if j = i then a else f j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩,
          f i)
      left_inv := fun ⟨⟨f, hf⟩, b⟩ ↦ by
        have hfi : f i = a := (Finset.mem_filter.mp hf).2
        refine Prod.ext (Subtype.ext (funext fun j ↦ ?_)) (by simp)
        by_cases h : j = i <;> simp [h, hfi]
      right_inv := fun f ↦ funext fun j ↦ by by_cases h : j = i <;> simp [h] }
  have hcard :
      #(Finset.univ.filter fun f : ι → α ↦ f i = a) * Fintype.card α = Fintype.card (ι → α) := by
    rw [← Fintype.card_coe, ← Fintype.card_prod]
    exact Fintype.card_congr e
  have hα_ne : (Fintype.card α : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hfun_ne : (Fintype.card (ι → α) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hnn :
      (#(Finset.univ.filter fun f : ι → α ↦ f i = a) : ℝ≥0) / (Fintype.card (ι → α) : ℝ≥0) =
        (1 : ℝ≥0) / (Fintype.card α : ℝ≥0) := by
    rw [div_eq_div_iff hfun_ne hα_ne, one_mul]
    exact_mod_cast hcard
  simpa [ENNReal.coe_div, hfun_ne, hα_ne] using congrArg ((↑) : ℝ≥0 → ℝ≥0∞) hnn

/-- Each blowup coordinate `ω ↦ ω.1 i` has uniform marginal law on `Fin N → evenWeightSubmodule t`
under `Papers.arxiv_2009_12020.wigdersonMeasure`. -/
theorem map_wigdersonSample_blowup (t m N : ℕ) (i : Fin m) :
    (wigdersonMeasure t m N).map (fun ω ↦ ω.1 i) =
      uniformOn (Set.univ : Set (Fin N → evenWeightSubmodule t)) := by
  have hcomp : (fun ω : WigdersonSample t m N ↦ ω.1 i) =
      (fun F : Fin m → Fin N → evenWeightSubmodule t ↦ F i) ∘ Prod.fst := rfl
  rw [hcomp, ← Measure.map_map (measurable_pi_apply i) measurable_fst, map_fst_wigdersonMeasure]
  exact map_eval_uniformOn_univ i

/-- The `m` random blowup maps `ω ↦ ω.1 i` are mutually independent under
`Papers.arxiv_2009_12020.wigdersonMeasure`. -/
theorem iIndepFun_wigdersonSample_blowup (t m N : ℕ) :
    iIndepFun (fun (i : Fin m) (ω : WigdersonSample t m N) ↦ ω.1 i) (wigdersonMeasure t m N) := by
  refine (iIndepFun_iff_map_fun_eq_pi_map
    (f := fun (i : Fin m) (ω : WigdersonSample t m N) ↦ ω.1 i)
    (fun i ↦ ((measurable_pi_apply i).comp measurable_fst).aemeasurable)).mpr ?_
  have hfst : (fun (ω : WigdersonSample t m N) (i : Fin m) ↦ ω.1 i) = Prod.fst := rfl
  have hpi : (Set.univ : Set (Fin m → Fin N → evenWeightSubmodule t)) =
      Set.univ.pi (fun _ : Fin m ↦ (Set.univ : Set (Fin N → evenWeightSubmodule t))) := by
    ext F; simp
  rw [hfst, map_fst_wigdersonMeasure, hpi, uniformOn_pi]
  exact congrArg Measure.pi (funext fun i ↦ (map_wigdersonSample_blowup t m N i).symm)

/-- Each fallback edge coordinate `ω ↦ ω.2 e` has uniform marginal law on `Fin 2` under
`Papers.arxiv_2009_12020.wigdersonMeasure`. -/
theorem map_wigdersonSample_fallback (t m N : ℕ) (e : (⊤ : SimpleGraph (Fin N)).edgeSet) :
    (wigdersonMeasure t m N).map (fun ω ↦ ω.2 e) = uniformOn (Set.univ : Set (Fin 2)) := by
  have hcomp : (fun ω : WigdersonSample t m N ↦ ω.2 e) =
      (fun g : (⊤ : SimpleGraph (Fin N)).edgeSet → Fin 2 ↦ g e) ∘ Prod.snd := rfl
  rw [hcomp, ← Measure.map_map (measurable_pi_apply e) measurable_snd, map_snd_wigdersonMeasure]
  exact map_eval_uniformOn_univ e

/-- The fallback edge colors `ω ↦ ω.2 e` are mutually independent across all edges of `K_N` under
`Papers.arxiv_2009_12020.wigdersonMeasure`. -/
theorem iIndepFun_wigdersonSample_fallback (t m N : ℕ) :
    iIndepFun
      (fun (e : (⊤ : SimpleGraph (Fin N)).edgeSet) (ω : WigdersonSample t m N) ↦ ω.2 e)
      (wigdersonMeasure t m N) := by
  refine (iIndepFun_iff_map_fun_eq_pi_map
    (f := fun (e : (⊤ : SimpleGraph (Fin N)).edgeSet) (ω : WigdersonSample t m N) ↦ ω.2 e)
    (fun e ↦ ((measurable_pi_apply e).comp measurable_snd).aemeasurable)).mpr ?_
  have hsnd : (fun (ω : WigdersonSample t m N) (e : (⊤ : SimpleGraph (Fin N)).edgeSet) ↦ ω.2 e) =
      Prod.snd := rfl
  have hpi : (Set.univ : Set ((⊤ : SimpleGraph (Fin N)).edgeSet → Fin 2)) =
      Set.univ.pi (fun _ : (⊤ : SimpleGraph (Fin N)).edgeSet ↦ (Set.univ : Set (Fin 2))) := by
    ext g; simp
  rw [hsnd, map_snd_wigdersonMeasure, hpi, uniformOn_pi]
  exact congrArg Measure.pi (funext fun e ↦ (map_wigdersonSample_fallback t m N e).symm)

/-! ### 2. Wigderson's $(m + 2)$-coloring $\chi$ -/

/-- Wigderson's `(m + 2)`-edge-labeling `χ` of `⊤ : SimpleGraph (Fin N)` associated to a sample
`ω : WigdersonSample t m N`: an edge `x ≠ y` receives `Fin.castAdd 2 i` for the minimum index
`i : Fin m` with `(conlonFerberGraph t).Adj (ω.1 i x) (ω.1 i y)` if such an index exists, and
receives the fallback color `Fin.natAdd m (ω.2 ⟨s(x, y), hxy⟩)` otherwise. -/
def wigdersonColoring {t m N : ℕ} (ω : WigdersonSample t m N) :
    TopEdgeLabeling (Fin N) (Fin (m + 2)) :=
  EdgeLabeling.mk
    (fun x y hxy ↦
      if h : (Finset.univ.filter
          fun i : Fin m ↦ (conlonFerberGraph t).Adj (ω.1 i x) (ω.1 i y)).Nonempty then
        Fin.castAdd 2 ((Finset.univ.filter
          fun i : Fin m ↦ (conlonFerberGraph t).Adj (ω.1 i x) (ω.1 i y)).min' h)
      else
        Fin.natAdd m (ω.2 ⟨s(x, y), hxy⟩))
    (fun x y hxy ↦ by
      have hset :
          (Finset.univ.filter fun i : Fin m ↦ (conlonFerberGraph t).Adj (ω.1 i y) (ω.1 i x)) =
            (Finset.univ.filter fun i : Fin m ↦ (conlonFerberGraph t).Adj (ω.1 i x) (ω.1 i y)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, (conlonFerberGraph t).adj_comm]
      have hedge :
          (⟨s(y, x), hxy.symm⟩ : (⊤ : SimpleGraph (Fin N)).edgeSet) = ⟨s(x, y), hxy⟩ :=
        Subtype.ext Sym2.eq_swap
      simp only [hset, hedge])

/-- Definitional expansion of `(wigdersonColoring ω).get x y hxy`. -/
theorem wigdersonColoring_def {t m N : ℕ} (ω : WigdersonSample t m N) (x y : Fin N)
    (hxy : (⊤ : SimpleGraph (Fin N)).Adj x y) :
    (wigdersonColoring ω).get x y hxy =
      if h : (Finset.univ.filter
          fun i : Fin m ↦ (conlonFerberGraph t).Adj (ω.1 i x) (ω.1 i y)).Nonempty then
        Fin.castAdd 2 ((Finset.univ.filter
          fun i : Fin m ↦ (conlonFerberGraph t).Adj (ω.1 i x) (ω.1 i y)).min' h)
      else
        Fin.natAdd m (ω.2 ⟨s(x, y), hxy⟩) := by
  rfl

private lemma fin_castAdd_ne_natAdd {m : ℕ} (i : Fin m) (c : Fin 2) :
    Fin.castAdd 2 i ≠ Fin.natAdd m c := by
  intro h
  have hval := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
  omega

@[simp, grind =]
theorem wigdersonColoring_get_eq_castAdd_iff {t m N : ℕ} {ω : WigdersonSample t m N}
    {x y : Fin N} (hxy : (⊤ : SimpleGraph (Fin N)).Adj x y) {i : Fin m} :
    (wigdersonColoring ω).get x y hxy = Fin.castAdd 2 i ↔
      (conlonFerberGraph t).Adj (ω.1 i x) (ω.1 i y) ∧
        ∀ j < i, ¬ (conlonFerberGraph t).Adj (ω.1 j x) (ω.1 j y) := by
  rw [wigdersonColoring_def]
  set A : Finset (Fin m) :=
    Finset.univ.filter fun j : Fin m ↦ (conlonFerberGraph t).Adj (ω.1 j x) (ω.1 j y)
  by_cases hA : A.Nonempty
  · rw [dite_eq_left hA, (Fin.castAdd_injective m 2).eq_iff]
    constructor
    · intro hmin
      have hiA : i ∈ A := hmin ▸ Finset.min'_mem A hA
      refine ⟨(Finset.mem_filter.mp hiA).2, fun j hji hjadj ↦ ?_⟩
      have hjA : j ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjadj⟩
      exact not_lt_of_ge (hmin ▸ Finset.min'_le A j hjA) hji
    · rintro ⟨hiadj, hlt⟩
      have hiA : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiadj⟩
      refine le_antisymm (Finset.min'_le A i hiA) (Finset.le_min' A hA i fun j hjA ↦ ?_)
      by_contra! hji
      exact hlt j hji (Finset.mem_filter.mp hjA).2
  · rw [dite_eq_right hA]
    exact ⟨fun h ↦ (fin_castAdd_ne_natAdd i _ h.symm).elim,
      fun ⟨hiadj, _⟩ ↦ (hA ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiadj⟩⟩).elim⟩

/-- If edge `{x, y}` receives blowup color `Fin.castAdd 2 i` under
`Papers.arxiv_2009_12020.wigdersonColoring`, then `ω.1 i x ≠ ω.1 i y`. -/
theorem ne_of_wigdersonColoring_get_eq_castAdd {t m N : ℕ} {ω : WigdersonSample t m N}
    {x y : Fin N} {hxy : (⊤ : SimpleGraph (Fin N)).Adj x y} {i : Fin m}
    (h : (wigdersonColoring ω).get x y hxy = Fin.castAdd 2 i) :
    ω.1 i x ≠ ω.1 i y :=
  ((wigdersonColoring_get_eq_castAdd_iff hxy).mp h).1.ne

@[simp, grind =]
theorem wigdersonColoring_get_eq_natAdd_iff {t m N : ℕ} {ω : WigdersonSample t m N}
    {x y : Fin N} (hxy : (⊤ : SimpleGraph (Fin N)).Adj x y) {c : Fin 2} :
    (wigdersonColoring ω).get x y hxy = Fin.natAdd m c ↔
      (∀ i : Fin m, ¬ (conlonFerberGraph t).Adj (ω.1 i x) (ω.1 i y)) ∧
        ω.2 ⟨s(x, y), hxy⟩ = c := by
  rw [wigdersonColoring_def]
  set A : Finset (Fin m) :=
    Finset.univ.filter fun j : Fin m ↦ (conlonFerberGraph t).Adj (ω.1 j x) (ω.1 j y)
  by_cases hA : A.Nonempty
  · rw [dite_eq_left hA]
    refine ⟨fun h ↦ (fin_castAdd_ne_natAdd _ c h).elim, fun ⟨hnone, _⟩ ↦ ?_⟩
    obtain ⟨j, hj⟩ := hA
    exact (hnone j (Finset.mem_filter.mp hj).2).elim
  · rw [dite_eq_right hA]
    have hnone : ∀ i : Fin m, ¬ (conlonFerberGraph t).Adj (ω.1 i x) (ω.1 i y) := fun i hi ↦
      hA ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    have hinj : Function.Injective (Fin.natAdd m : Fin 2 → Fin (m + 2)) := fun a b hab ↦ by
      have hv := congrArg Fin.val hab
      simp only [Fin.val_natAdd] at hv
      exact Fin.ext (by omega)
    exact ⟨fun h ↦ ⟨hnone, hinj h⟩, fun ⟨_, hc⟩ ↦ congrArg (Fin.natAdd m) hc⟩

/-- Adjacency characterization of the `i`-th blowup color class in
`Papers.arxiv_2009_12020.wigdersonColoring`. -/
theorem wigdersonColoring_labelGraph_castAdd_adj {t m N : ℕ} {ω : WigdersonSample t m N}
    {i : Fin m} {x y : Fin N} :
    ((wigdersonColoring ω).labelGraph (Fin.castAdd 2 i)).Adj x y ↔
      (conlonFerberGraph t).Adj (ω.1 i x) (ω.1 i y) ∧
        ∀ j < i, ¬ (conlonFerberGraph t).Adj (ω.1 j x) (ω.1 j y) := by
  rw [TopEdgeLabeling.labelGraph_adj]
  exact ⟨fun ⟨hxy, hget⟩ ↦ (wigdersonColoring_get_eq_castAdd_iff hxy).mp hget,
    fun ⟨hadj, hlt⟩ ↦ ⟨fun h ↦ hadj.ne (congrArg (ω.1 i) h),
      (wigdersonColoring_get_eq_castAdd_iff _).mpr ⟨hadj, hlt⟩⟩⟩

/-- Adjacency characterization of the `c`-th fallback color class in
`Papers.arxiv_2009_12020.wigdersonColoring`. -/
theorem wigdersonColoring_labelGraph_natAdd_adj {t m N : ℕ} {ω : WigdersonSample t m N}
    {c : Fin 2} {x y : Fin N} :
    ((wigdersonColoring ω).labelGraph (Fin.natAdd m c)).Adj x y ↔
      ∃ hxy : x ≠ y,
        (∀ i : Fin m, ¬ (conlonFerberGraph t).Adj (ω.1 i x) (ω.1 i y)) ∧
          ω.2 ⟨s(x, y), hxy⟩ = c := by
  rw [TopEdgeLabeling.labelGraph_adj]
  exact exists_congr fun hxy ↦ wigdersonColoring_get_eq_natAdd_iff hxy

/-! ### 3. Deterministic blowup clique-freeness and quantitative union bound -/

/-- For every positive even integer `t`, every sample `ω : WigdersonSample t m N`, and every index
`i : Fin m`, the `i`-th blowup color class of `Papers.arxiv_2009_12020.wigdersonColoring` contains
no clique of order `t`. -/
theorem wigdersonColoring_labelGraph_castAdd_cliqueFree {t m N : ℕ}
    (ht_pos : 0 < t) (ht_even : Even t) (ω : WigdersonSample t m N) (i : Fin m) :
    ((wigdersonColoring ω).labelGraph (Fin.castAdd 2 i)).CliqueFree t := by
  intro S hS
  have hinj : Set.InjOn (ω.1 i) (S : Set (Fin N)) := fun x hx y hy hfeq ↦ by
    by_contra hxy
    exact (wigdersonColoring_labelGraph_castAdd_adj.mp (hS.isClique hx hy hxy)).1.ne hfeq
  refine conlonFerberGraph_cliqueFree ht_pos ht_even (S.image (ω.1 i)) ⟨?_, ?_⟩
  · intro u hu v hv huv
    rw [Finset.coe_image] at hu hv
    obtain ⟨x, hx, rfl⟩ := hu
    obtain ⟨y, hy, rfl⟩ := hv
    exact (wigdersonColoring_labelGraph_castAdd_adj.mp
      (hS.isClique hx hy (fun h ↦ huv (congrArg (ω.1 i) h)))).1
  · rw [Finset.card_image_of_injOn hinj, hS.card_eq]

section QuantitativeUnionBound

private lemma card_maps_into_finset {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] (S : Finset α) (T : Finset β) {P : (α → β) → Prop} [DecidablePred P]
    (hP : ∀ f, P f ↔ ∀ x ∈ S, f x ∈ T) :
    #(Finset.univ.filter P) = (#T) ^ (#S) * (Fintype.card β) ^ (Fintype.card α - #S) := by
  classical
  rw [← Fintype.card_coe]
  let e : {f : α → β // f ∈ Finset.univ.filter P} ≃ (S → T) × ({x : α // x ∉ S} → β) :=
    { toFun := fun f ↦
        (fun x ↦ ⟨f.1 x.1, ((hP f.1).mp (Finset.mem_filter.mp f.2).2) x.1 x.2⟩, fun x ↦ f.1 x.1)
      invFun := fun p ↦
        ⟨fun x ↦ if hx : x ∈ S then (p.1 ⟨x, hx⟩).1 else p.2 ⟨x, hx⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hP _).mpr fun x hx ↦ by simp [hx]⟩⟩
      left_inv := fun f ↦ Subtype.ext (funext fun x ↦ by by_cases hx : x ∈ S <;> simp [hx])
      right_inv := fun ⟨p₁, p₂⟩ ↦ Prod.ext
        (funext fun ⟨x, hx⟩ ↦ Subtype.ext (by simp [hx])) (funext fun ⟨x, hx⟩ ↦ by simp [hx]) }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe,
    Fintype.card_fun, ← Finset.card_compl, ← Fintype.card_coe Sᶜ]
  congr 2
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl.symm)

private lemma card_singleBlowup_no_adj_mul_le {t N : ℕ} {S : Finset (Fin N)} (hScard : #S = t) :
    #(Finset.univ.filter fun f : Fin N → evenWeightSubmodule t ↦
        ∀ x ∈ S, ∀ y ∈ S, ¬ (conlonFerberGraph t).Adj (f x) (f y)) *
      (Fintype.card (evenWeightSubmodule t)) ^ t ≤
      ((t + 1) ^ 2 * t ^ t * 2 ^ ((5 * t ^ 2 + 6 * t) / 8)) *
        Fintype.card (Fin N → evenWeightSubmodule t) := by
  let V := evenWeightSubmodule t
  let Ind : Finset (Finset V) := Finset.univ.filter fun I : Finset V ↦
    (conlonFerberGraph t).IsIndepSet (I : Set V) ∧ #I ≤ t
  let fib (I : Finset V) : Finset (Fin N → V) :=
    Finset.univ.filter fun f : Fin N → V ↦ ∀ x ∈ S, f x ∈ I
  have hsub :
      (Finset.univ.filter fun f : Fin N → V ↦
        ∀ x ∈ S, ∀ y ∈ S, ¬ (conlonFerberGraph t).Adj (f x) (f y)) ⊆ Ind.biUnion fib := by
    intro f hf
    have hf' := (Finset.mem_filter.mp hf).2
    refine Finset.mem_biUnion.mpr ⟨S.image f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx ↦ Finset.mem_image_of_mem f hx⟩⟩
    · intro u hu v hv _
      rw [Finset.coe_image] at hu hv
      obtain ⟨x, hx, rfl⟩ := hu; obtain ⟨y, hy, rfl⟩ := hv
      exact hf' x hx y hy
    · exact Finset.card_image_le.trans hScard.le
  have hS_le_N : t ≤ N := hScard.symm.trans_le ((Finset.card_le_univ S).trans_eq (by simp))
  have hfib_le : ∀ I ∈ Ind, #(fib I) ≤ t ^ t * (Fintype.card V) ^ (N - t) := fun I hI ↦ by
    rw [card_maps_into_finset S I (fun _ ↦ Iff.rfl), hScard, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Finset.mem_filter.mp hI).2.2 t)
  have hcount_le :
      #(Finset.univ.filter fun f : Fin N → V ↦
          ∀ x ∈ S, ∀ y ∈ S, ¬ (conlonFerberGraph t).Adj (f x) (f y)) ≤
        #Ind * (t ^ t * (Fintype.card V) ^ (N - t)) :=
    (Finset.card_le_card hsub).trans
      (Finset.card_biUnion_le.trans ((Finset.sum_le_sum hfib_le).trans_eq (by simp)))
  have hcard_fun :
      (Fintype.card V) ^ (N - t) * (Fintype.card V) ^ t = Fintype.card (Fin N → V) := by
    rw [← pow_add, Nat.sub_add_cancel hS_le_N, Fintype.card_fun, Fintype.card_fin]
  calc
    #(Finset.univ.filter fun f : Fin N → V ↦
        ∀ x ∈ S, ∀ y ∈ S, ¬ (conlonFerberGraph t).Adj (f x) (f y)) * (Fintype.card V) ^ t
      ≤ (#Ind * (t ^ t * (Fintype.card V) ^ (N - t))) * (Fintype.card V) ^ t :=
        Nat.mul_le_mul_right _ hcount_le
    _ = (#Ind * t ^ t) * ((Fintype.card V) ^ (N - t) * (Fintype.card V) ^ t) := by ring
    _ = (#Ind * t ^ t) * Fintype.card (Fin N → V) := by rw [hcard_fun]
    _ ≤ ((t + 1) ^ 2 * 2 ^ ((5 * t ^ 2 + 6 * t) / 8) * t ^ t) * Fintype.card (Fin N → V) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (card_indepSet_conlonFerberGraph_le t))
    _ = ((t + 1) ^ 2 * t ^ t * 2 ^ ((5 * t ^ 2 + 6 * t) / 8)) * Fintype.card (Fin N → V) := by ring

private lemma card_allBlowups_no_adj_mul_le {t m N : ℕ} {S : Finset (Fin N)} (hScard : #S = t) :
    #(Finset.univ.filter fun F : Fin m → Fin N → evenWeightSubmodule t ↦
        ∀ i : Fin m, ∀ x ∈ S, ∀ y ∈ S, ¬ (conlonFerberGraph t).Adj (F i x) (F i y)) *
      (Fintype.card (evenWeightSubmodule t)) ^ (m * t) ≤
      ((t + 1) ^ 2 * t ^ t * 2 ^ ((5 * t ^ 2 + 6 * t) / 8)) ^ m *
        Fintype.card (Fin m → Fin N → evenWeightSubmodule t) := by
  let B₁ : Finset (Fin N → evenWeightSubmodule t) :=
    Finset.univ.filter fun f : Fin N → evenWeightSubmodule t ↦
      ∀ x ∈ S, ∀ y ∈ S, ¬ (conlonFerberGraph t).Adj (f x) (f y)
  have hpi :
      (Finset.univ.filter fun F : Fin m → Fin N → evenWeightSubmodule t ↦
        ∀ i : Fin m, ∀ x ∈ S, ∀ y ∈ S, ¬ (conlonFerberGraph t).Adj (F i x) (F i y)) =
        Fintype.piFinset (fun _ : Fin m ↦ B₁) := by ext F; simp [B₁]
  have hcard_pi : #(Fintype.piFinset (fun _ : Fin m ↦ B₁)) = (#B₁) ^ m := by simp
  have hpow_V :
      (Fintype.card (evenWeightSubmodule t)) ^ (m * t) =
        ((Fintype.card (evenWeightSubmodule t)) ^ t) ^ m := by rw [← pow_mul, mul_comm]
  rw [hpi, hcard_pi, hpow_V, ← mul_pow]
  calc
    (#B₁ * (Fintype.card (evenWeightSubmodule t)) ^ t) ^ m
      ≤ (((t + 1) ^ 2 * t ^ t * 2 ^ ((5 * t ^ 2 + 6 * t) / 8)) *
          Fintype.card (Fin N → evenWeightSubmodule t)) ^ m :=
        Nat.pow_le_pow_left (card_singleBlowup_no_adj_mul_le hScard) m
    _ = ((t + 1) ^ 2 * t ^ t * 2 ^ ((5 * t ^ 2 + 6 * t) / 8)) ^ m *
          Fintype.card (Fin m → Fin N → evenWeightSubmodule t) := by
        rw [mul_pow, Fintype.card_fun (α := Fin m), Fintype.card_fin]

private lemma card_fallback_const_on_subset {N : ℕ} (S : Finset (Fin N)) (c : Fin 2) :
    #(Finset.univ.filter fun g : (⊤ : SimpleGraph (Fin N)).edgeSet → Fin 2 ↦
        ∀ x ∈ S, ∀ y ∈ S, (hxy : x ≠ y) → g ⟨s(x, y), hxy⟩ = c) *
      2 ^ ((#S).choose 2) =
      Fintype.card ((⊤ : SimpleGraph (Fin N)).edgeSet → Fin 2) := by
  classical
  let P : (⊤ : SimpleGraph (Fin N)).edgeSet → Prop := fun e ↦ ∀ z ∈ e.1, z ∈ S
  have hP_iff : ∀ g : (⊤ : SimpleGraph (Fin N)).edgeSet → Fin 2,
      (∀ x ∈ S, ∀ y ∈ S, (hxy : x ≠ y) → g ⟨s(x, y), hxy⟩ = c) ↔
        ∀ e : (⊤ : SimpleGraph (Fin N)).edgeSet, P e → g e = c := fun g ↦
    ⟨fun hg ⟨e, he⟩ hPe ↦ by
      induction e using Sym2.inductionOn with
      | hf x y => exact hg x (hPe x (Sym2.mem_mk_left x y)) y (hPe y (Sym2.mem_mk_right x y)) he,
     fun hg x hx y hy hxy ↦ hg ⟨s(x, y), hxy⟩ fun z hz ↦ by
      rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption⟩
  have hcard_P : Fintype.card {e : (⊤ : SimpleGraph (Fin N)).edgeSet // P e} = (#S).choose 2 := by
    rw [← Fintype.card_coe S, ← card_edgeFinset_top_eq_card_choose_two, edgeFinset_card]
    exact Fintype.card_congr
      { toFun := fun ⟨⟨e, he⟩, hPe⟩ ↦ ⟨Sym2.pmap (fun x hx ↦ (⟨x, hx⟩ : S)) e hPe, by
          induction e using Sym2.inductionOn with | hf x y => exact Subtype.coe_ne_coe.mp he⟩
        invFun := fun ⟨e, he⟩ ↦
          ⟨⟨e.map Subtype.val, by
            induction e using Sym2.inductionOn with
            | hf x y => exact Subtype.coe_injective.ne he⟩, by
            induction e using Sym2.inductionOn with
            | hf x y => intro z hz; rcases Sym2.mem_iff.mp hz with rfl | rfl; exacts [x.2, y.2]⟩
        left_inv := fun ⟨⟨e, _⟩, _⟩ ↦ by induction e using Sym2.inductionOn with | hf x y => rfl
        right_inv := fun ⟨e, _⟩ ↦ by induction e using Sym2.inductionOn with | hf x y => rfl }
  have hcard_compl :
      Fintype.card {e : (⊤ : SimpleGraph (Fin N)).edgeSet // P e} +
        Fintype.card {e : (⊤ : SimpleGraph (Fin N)).edgeSet // ¬ P e} =
        Fintype.card (⊤ : SimpleGraph (Fin N)).edgeSet := by
    rw [Fintype.card_subtype_compl]; have := Fintype.card_subtype_le P; omega
  have hcard_filt :
      #(Finset.univ.filter fun g : (⊤ : SimpleGraph (Fin N)).edgeSet → Fin 2 ↦
          ∀ x ∈ S, ∀ y ∈ S, (hxy : x ≠ y) → g ⟨s(x, y), hxy⟩ = c) =
        2 ^ Fintype.card {e : (⊤ : SimpleGraph (Fin N)).edgeSet // ¬ P e} := by
    rw [← Fintype.card_coe]
    let build (h : {e : (⊤ : SimpleGraph (Fin N)).edgeSet // ¬ P e} → Fin 2) :
        (⊤ : SimpleGraph (Fin N)).edgeSet → Fin 2 :=
      fun e ↦ if hPe : P e then c else h ⟨e, hPe⟩
    let eEquiv :
        {g : (⊤ : SimpleGraph (Fin N)).edgeSet → Fin 2 //
          g ∈ Finset.univ.filter fun g : (⊤ : SimpleGraph (Fin N)).edgeSet → Fin 2 ↦
            ∀ x ∈ S, ∀ y ∈ S, (hxy : x ≠ y) → g ⟨s(x, y), hxy⟩ = c} ≃
          ({e : (⊤ : SimpleGraph (Fin N)).edgeSet // ¬ P e} → Fin 2) :=
      { toFun := fun g e ↦ g.1 e.1
        invFun := fun h ↦
          ⟨build h, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hP_iff (build h)).mpr fun e hPe ↦ dite_eq_left hPe⟩⟩
        left_inv := fun ⟨g, hg⟩ ↦ by
          have hg' := (hP_iff g).mp (Finset.mem_filter.mp hg).2
          apply Subtype.ext; funext e
          by_cases hPe : P e <;> simp [build, hPe, hg']
        right_inv := fun h ↦ funext fun ⟨e, hneP⟩ ↦ by simp [build, hneP] }
    rw [Fintype.card_congr eEquiv, Fintype.card_fun, Fintype.card_fin]
  rw [hcard_filt, ← pow_add, ← hcard_P, add_comm, hcard_compl, Fintype.card_fun, Fintype.card_fin]

private lemma card_bad_wigdersonSamples_mul_le {t m N : ℕ} (ht_pos : 0 < t) (ht_even : Even t)
    {P : WigdersonSample t m N → Prop} [DecidablePred P]
    (hP : ∀ ω, P ω ↔ ∃ c : Fin (m + 2), ¬ ((wigdersonColoring ω).labelGraph c).CliqueFree t) :
    #(Finset.univ.filter P) * 2 ^ (m * t * (t - 1) + t.choose 2) ≤
      (2 * N.choose t * ((t + 1) ^ 2 * t ^ t * 2 ^ ((5 * t ^ 2 + 6 * t) / 8)) ^ m) *
        Fintype.card (WigdersonSample t m N) := by
  classical
  let 𝒜 : Finset (Finset (Fin N)) := (Finset.univ : Finset (Fin N)).powersetCard t
  let badBlowup (S : Finset (Fin N)) : Finset (Fin m → Fin N → evenWeightSubmodule t) :=
    Finset.univ.filter fun F ↦
      ∀ i : Fin m, ∀ x ∈ S, ∀ y ∈ S, ¬ (conlonFerberGraph t).Adj (F i x) (F i y)
  let badFallback (c : Fin 2) (S : Finset (Fin N)) :
      Finset ((⊤ : SimpleGraph (Fin N)).edgeSet → Fin 2) :=
    Finset.univ.filter fun g ↦ ∀ x ∈ S, ∀ y ∈ S, (hxy : x ≠ y) → g ⟨s(x, y), hxy⟩ = c
  let badPair (c : Fin 2) (S : Finset (Fin N)) : Finset (WigdersonSample t m N) :=
    badBlowup S ×ˢ badFallback c S
  have hcov : Finset.univ.filter P ⊆ 𝒜.biUnion (badPair 0) ∪ 𝒜.biUnion (badPair 1) := by
    intro ω hω
    obtain ⟨c, hncf⟩ := (hP ω).mp (Finset.mem_filter.mp hω).2
    refine Fin.addCases
      (fun i hi ↦ (hi (wigdersonColoring_labelGraph_castAdd_cliqueFree ht_pos ht_even ω i)).elim)
      (fun b hb ↦ ?_) c hncf
    rw [CliqueFree] at hb; push Not at hb; obtain ⟨S, hS⟩ := hb
    have hS_mem : S ∈ 𝒜 := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS.card_eq⟩
    have hω_mem : ω ∈ badPair b S := by
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx y hy hxy ↦
          (wigdersonColoring_labelGraph_natAdd_adj.mp (hS.isClique hx hy hxy)).2.2⟩⟩
      intro i x hx y hy
      by_cases hxy : x = y
      · subst hxy; exact fun h ↦ h.ne rfl
      · exact (wigdersonColoring_labelGraph_natAdd_adj.mp (hS.isClique hx hy hxy)).2.1 i
    fin_cases b
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨S, hS_mem, hω_mem⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨S, hS_mem, hω_mem⟩)
  have hexp_V : (Fintype.card (evenWeightSubmodule t)) ^ (m * t) = 2 ^ (m * t * (t - 1)) := by
    rw [card_evenWeightSubmodule ht_pos, ← pow_mul, mul_comm]
  have hpair_le : ∀ (b : Fin 2) (S : Finset (Fin N)), S ∈ 𝒜 →
      #(badPair b S) * 2 ^ (m * t * (t - 1) + t.choose 2) ≤
        ((t + 1) ^ 2 * t ^ t * 2 ^ ((5 * t ^ 2 + 6 * t) / 8)) ^ m *
          Fintype.card (WigdersonSample t m N) := fun b S hS ↦ by
    have hScard : #S = t := (Finset.mem_powersetCard.mp hS).2
    have hfb := card_fallback_const_on_subset S b; rw [hScard] at hfb
    calc
      #(badPair b S) * 2 ^ (m * t * (t - 1) + t.choose 2)
        = (#(badBlowup S) * 2 ^ (m * t * (t - 1))) * (#(badFallback b S) * 2 ^ (t.choose 2)) := by
          rw [Finset.card_product, pow_add]; ring
      _ = (#(badBlowup S) * (Fintype.card (evenWeightSubmodule t)) ^ (m * t)) *
            Fintype.card ((⊤ : SimpleGraph (Fin N)).edgeSet → Fin 2) := by rw [← hexp_V, hfb]
      _ ≤ (((t + 1) ^ 2 * t ^ t * 2 ^ ((5 * t ^ 2 + 6 * t) / 8)) ^ m *
            Fintype.card (Fin m → Fin N → evenWeightSubmodule t)) *
            Fintype.card ((⊤ : SimpleGraph (Fin N)).edgeSet → Fin 2) :=
          Nat.mul_le_mul_right _ (card_allBlowups_no_adj_mul_le hScard)
      _ = ((t + 1) ^ 2 * t ^ t * 2 ^ ((5 * t ^ 2 + 6 * t) / 8)) ^ m *
            Fintype.card (WigdersonSample t m N) := by rw [Fintype.card_prod]; ring
  have hbi_le : ∀ b : Fin 2,
      #(𝒜.biUnion (badPair b)) * 2 ^ (m * t * (t - 1) + t.choose 2) ≤
        N.choose t * (((t + 1) ^ 2 * t ^ t * 2 ^ ((5 * t ^ 2 + 6 * t) / 8)) ^ m *
          Fintype.card (WigdersonSample t m N)) := fun b ↦ by
    calc
      #(𝒜.biUnion (badPair b)) * 2 ^ (m * t * (t - 1) + t.choose 2)
        ≤ (∑ S ∈ 𝒜, #(badPair b S)) * 2 ^ (m * t * (t - 1) + t.choose 2) :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ S ∈ 𝒜, #(badPair b S) * 2 ^ (m * t * (t - 1) + t.choose 2) := Finset.sum_mul _ _ _
      _ ≤ ∑ _S ∈ 𝒜, ((t + 1) ^ 2 * t ^ t * 2 ^ ((5 * t ^ 2 + 6 * t) / 8)) ^ m *
            Fintype.card (WigdersonSample t m N) := Finset.sum_le_sum (hpair_le b)
      _ = N.choose t * (((t + 1) ^ 2 * t ^ t * 2 ^ ((5 * t ^ 2 + 6 * t) / 8)) ^ m *
            Fintype.card (WigdersonSample t m N)) := by simp [𝒜, Finset.card_powersetCard]
  calc
    #(Finset.univ.filter P) * 2 ^ (m * t * (t - 1) + t.choose 2)
      ≤ #(𝒜.biUnion (badPair 0) ∪ 𝒜.biUnion (badPair 1)) * 2 ^ (m * t * (t - 1) + t.choose 2) :=
        Nat.mul_le_mul_right _ (Finset.card_le_card hcov)
    _ ≤ (#(𝒜.biUnion (badPair 0)) + #(𝒜.biUnion (badPair 1))) *
          2 ^ (m * t * (t - 1) + t.choose 2) := Nat.mul_le_mul_right _ (Finset.card_union_le _ _)
    _ = #(𝒜.biUnion (badPair 0)) * 2 ^ (m * t * (t - 1) + t.choose 2) +
          #(𝒜.biUnion (badPair 1)) * 2 ^ (m * t * (t - 1) + t.choose 2) := add_mul _ _ _
    _ ≤ N.choose t * (((t + 1) ^ 2 * t ^ t * 2 ^ ((5 * t ^ 2 + 6 * t) / 8)) ^ m *
          Fintype.card (WigdersonSample t m N)) +
        N.choose t * (((t + 1) ^ 2 * t ^ t * 2 ^ ((5 * t ^ 2 + 6 * t) / 8)) ^ m *
          Fintype.card (WigdersonSample t m N)) := add_le_add (hbi_le 0) (hbi_le 1)
    _ = (2 * N.choose t * ((t + 1) ^ 2 * t ^ t * 2 ^ ((5 * t ^ 2 + 6 * t) / 8)) ^ m) *
          Fintype.card (WigdersonSample t m N) := by ring

end QuantitativeUnionBound

/-- Explicit non-asymptotic union bound on the probability under
`Papers.arxiv_2009_12020.wigdersonMeasure` that `Papers.arxiv_2009_12020.wigdersonColoring`
contains a monochromatic `t`-clique, valid for all positive even `t` and all `m, N : ℕ`. -/
theorem wigdersonMeasure_not_cliqueFree_le {t m N : ℕ} (ht_pos : 0 < t) (ht_even : Even t) :
    wigdersonMeasure t m N
        {ω | ∃ c : Fin (m + 2), ¬ ((wigdersonColoring ω).labelGraph c).CliqueFree t} ≤
      ((2 * N.choose t * ((t + 1) ^ 2 * t ^ t * 2 ^ ((5 * t ^ 2 + 6 * t) / 8)) ^ m : ℕ) : ℝ≥0∞) /
        ((2 ^ (m * t * (t - 1) + t.choose 2) : ℕ) : ℝ≥0∞) := by
  classical
  rw [wigdersonMeasure_setOf_eq]
  set A : ℕ := #(Finset.univ.filter fun ω : WigdersonSample t m N ↦
    ∃ c : Fin (m + 2), ¬ ((wigdersonColoring ω).labelGraph c).CliqueFree t)
  set B : ℕ := Fintype.card (WigdersonSample t m N)
  set C : ℕ := 2 * N.choose t * ((t + 1) ^ 2 * t ^ t * 2 ^ ((5 * t ^ 2 + 6 * t) / 8)) ^ m
  set D : ℕ := 2 ^ (m * t * (t - 1) + t.choose 2)
  have hB : 0 < (B : ℝ≥0) := Nat.cast_pos.mpr Fintype.card_pos
  have hD : 0 < (D : ℝ≥0) := Nat.cast_pos.mpr (by positivity)
  have hnn : (A : ℝ≥0) / (B : ℝ≥0) ≤ (C : ℝ≥0) / (D : ℝ≥0) := by
    rw [div_le_div_iff₀ hB hD]
    exact_mod_cast card_bad_wigdersonSamples_mul_le ht_pos ht_even (fun _ ↦ Iff.rfl)
  simpa [ENNReal.coe_div, hB.ne', hD.ne'] using ENNReal.coe_le_coe.mpr hnn

/-- Quantitative arithmetic criterion ensuring that `Papers.arxiv_2009_12020.wigdersonColoring`
avoids all monochromatic `t`-cliques with strictly positive probability under
`Papers.arxiv_2009_12020.wigdersonMeasure`. -/
theorem wigdersonMeasure_cliqueFree_pos_of_lt {t m N : ℕ} (ht_pos : 0 < t) (ht_even : Even t)
    (hlt : 2 * N.choose t * ((t + 1) ^ 2 * t ^ t * 2 ^ ((5 * t ^ 2 + 6 * t) / 8)) ^ m <
      2 ^ (m * t * (t - 1) + t.choose 2)) :
    0 < wigdersonMeasure t m N
      {ω | ∀ c : Fin (m + 2), ((wigdersonColoring ω).labelGraph c).CliqueFree t} := by
  classical
  have hcard_pos : 0 < Fintype.card (WigdersonSample t m N) := Fintype.card_pos
  have hbad_lt :
      #(Finset.univ.filter fun ω : WigdersonSample t m N ↦
        ∃ c : Fin (m + 2), ¬ ((wigdersonColoring ω).labelGraph c).CliqueFree t) <
        Fintype.card (WigdersonSample t m N) := by
    have hmul_le := card_bad_wigdersonSamples_mul_le (m := m) (N := N) ht_pos ht_even
      (fun _ ↦ Iff.rfl)
    have hlt' := lt_of_le_of_lt hmul_le (Nat.mul_lt_mul_of_pos_right hlt hcard_pos)
    rw [mul_comm (2 ^ _)] at hlt'
    exact lt_of_mul_lt_mul_right hlt' (Nat.zero_le _)
  have hpart :
      #(Finset.univ.filter fun ω : WigdersonSample t m N ↦
          ∀ c : Fin (m + 2), ((wigdersonColoring ω).labelGraph c).CliqueFree t) +
        #(Finset.univ.filter fun ω : WigdersonSample t m N ↦
          ∃ c : Fin (m + 2), ¬ ((wigdersonColoring ω).labelGraph c).CliqueFree t) =
        Fintype.card (WigdersonSample t m N) := by
    have hnot :
        (Finset.univ.filter fun ω : WigdersonSample t m N ↦
          ∃ c : Fin (m + 2), ¬ ((wigdersonColoring ω).labelGraph c).CliqueFree t) =
          Finset.univ.filter fun ω : WigdersonSample t m N ↦
            ¬ ∀ c : Fin (m + 2), ((wigdersonColoring ω).labelGraph c).CliqueFree t := by
      ext ω; simp
    rw [hnot, Finset.card_filter_add_card_filter_not, Finset.card_univ]
  rw [wigdersonMeasure_setOf_eq]
  exact ENNReal.div_pos (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top _)

/-- If `Papers.arxiv_2009_12020.wigdersonMeasure` assigns positive probability to `t`-clique-free
`(m + 2)`-edge labelings of `K_N`, then
`N < multicolorCliqueRamsey (κ := Fin (m + 2)) (fun _ ↦ t)`. -/
theorem lt_multicolorCliqueRamsey_of_wigdersonMeasure_pos {t m N : ℕ}
    (hpos : 0 < wigdersonMeasure t m N
      {ω | ∀ c : Fin (m + 2), ((wigdersonColoring ω).labelGraph c).CliqueFree t}) :
    N < multicolorCliqueRamsey (κ := Fin (m + 2)) (fun _ ↦ t) := by
  obtain ⟨ω, hω⟩ := nonempty_of_measure_ne_zero hpos.ne'
  simpa using lt_multicolorCliqueRamsey_of_cliqueFree (wigdersonColoring ω) hω

/-! ### 4. Asymptotic probability bounds and Wigderson's main theorems -/

section AsymptoticAnalysis

private def wigdersonSubexpTerm (m t : ℕ) : ℝ :=
  (4 * (m : ℝ) + 2) * (Nat.sqrt t : ℝ) + (2 * (m : ℝ) + 2)

private lemma wigdersonSubexpTerm_mono {m t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    wigdersonSubexpTerm m t₁ ≤ wigdersonSubexpTerm m t₂ := by
  unfold wigdersonSubexpTerm
  have hsq : (Nat.sqrt t₁ : ℝ) ≤ (Nat.sqrt t₂ : ℝ) := by exact_mod_cast Nat.sqrt_le_sqrt h
  have hm : (0 : ℝ) ≤ 4 * (m : ℝ) + 2 := by positivity
  nlinarith

private lemma wigdersonSubexpTerm_nonneg (m t : ℕ) : 0 ≤ wigdersonSubexpTerm m t := by
  unfold wigdersonSubexpTerm; positivity

private lemma wigdersonSubexpTerm_isLittleO (m : ℕ) :
    wigdersonSubexpTerm m =o[atTop] (fun t : ℕ ↦ (t : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  set C : ℝ := 4 * (m : ℝ) + 2
  set D : ℝ := 2 * (m : ℝ) + 2
  obtain ⟨K, hK⟩ := exists_nat_ge ((2 * C / ε) ^ 2 + 2 * D / ε + 1)
  refine Filter.eventually_atTop.mpr ⟨max K 1, fun t ht ↦ ?_⟩
  have htK : (K : ℝ) ≤ (t : ℝ) := by exact_mod_cast (le_max_left K 1).trans ht
  have hs_sq : (Nat.sqrt t : ℝ) ^ 2 ≤ (t : ℝ) := by
    have hcast : ((Nat.sqrt t * Nat.sqrt t : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.sqrt_le t
    rw [Nat.cast_mul, ← sq] at hcast
    exact hcast
  have hK1 : (2 * C / ε) ^ 2 ≤ (t : ℝ) := by
    have : (0 : ℝ) ≤ 2 * D / ε + 1 := by positivity
    linarith
  have hK2 : 2 * D / ε ≤ (t : ℝ) := by
    have : (0 : ℝ) ≤ (2 * C / ε) ^ 2 + 1 := by positivity
    linarith
  have hterm1 : C * (Nat.sqrt t : ℝ) ≤ (ε / 2) * (t : ℝ) := by
    have hmul : (2 * C / ε) ^ 2 * (ε / 2) ^ 2 = C ^ 2 := by field_simp [hε.ne']
    have h1 : C ^ 2 * (t : ℝ) ≤ ((ε / 2) * (t : ℝ)) ^ 2 := by
      calc
        C ^ 2 * (t : ℝ) = ((2 * C / ε) ^ 2 * (ε / 2) ^ 2) * (t : ℝ) := by rw [hmul]
        _ ≤ ((t : ℝ) * (ε / 2) ^ 2) * (t : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK1 (by positivity))
              (Nat.cast_nonneg t)
        _ = ((ε / 2) * (t : ℝ)) ^ 2 := by ring
    have hsq_le : (C * (Nat.sqrt t : ℝ)) ^ 2 ≤ ((ε / 2) * (t : ℝ)) ^ 2 := by
      have h2 : (C * (Nat.sqrt t : ℝ)) ^ 2 ≤ C ^ 2 * (t : ℝ) := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left hs_sq (by positivity)
      exact h2.trans h1
    have hnn1 : 0 ≤ C * (Nat.sqrt t : ℝ) := by positivity
    have hnn2 : 0 ≤ (ε / 2) * (t : ℝ) := by positivity
    nlinarith
  have hterm2 : D ≤ (ε / 2) * (t : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hK2 (by positivity : 0 ≤ ε / 2)
    have hsimp : (ε / 2) * (2 * D / ε) = D := by field_simp [hε.ne']
    linarith
  have hnorm1 : ‖wigdersonSubexpTerm m t‖ = C * (Nat.sqrt t : ℝ) + D := by
    rw [Real.norm_eq_abs, abs_of_nonneg (wigdersonSubexpTerm_nonneg m t)]; rfl
  rw [hnorm1, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg t)]
  linarith

private lemma succ_le_two_pow_two_mul_sqrt (t : ℕ) : t + 1 ≤ 2 ^ (2 * Nat.sqrt t) := by
  have hlt : t + 1 ≤ (Nat.sqrt t + 1) ^ 2 := by
    have h := Nat.lt_succ_sqrt t
    nlinarith
  calc
    t + 1 ≤ (Nat.sqrt t + 1) ^ 2 := hlt
    _ ≤ (2 ^ Nat.sqrt t) ^ 2 := Nat.pow_le_pow_left Nat.lt_two_pow_self 2
    _ = 2 ^ (2 * Nat.sqrt t) := by rw [← pow_mul, mul_comm]

private lemma blowup_factor_cast_le_rpow (t : ℕ) :
    (((t + 1) ^ 2 * t ^ t * 2 ^ ((5 * t ^ 2 + 6 * t) / 8) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (5 * (t : ℝ) ^ 2 / 8 + 3 * (t : ℝ) / 4 +
        2 * (Nat.sqrt t : ℝ) * (t : ℝ) + 4 * (Nat.sqrt t : ℝ)) := by
  set s : ℕ := Nat.sqrt t
  have hs1 : t + 1 ≤ 2 ^ (2 * s) := succ_le_two_pow_two_mul_sqrt t
  have hs0 : t ≤ 2 ^ (2 * s) := (Nat.le_succ t).trans hs1
  have hnat :
      (t + 1) ^ 2 * t ^ t * 2 ^ ((5 * t ^ 2 + 6 * t) / 8) ≤
        2 ^ (4 * s + 2 * s * t + (5 * t ^ 2 + 6 * t) / 8) := by
    have hp1 : (t + 1) ^ 2 ≤ 2 ^ (4 * s) := by
      calc (t + 1) ^ 2 ≤ (2 ^ (2 * s)) ^ 2 := Nat.pow_le_pow_left hs1 2
        _ = 2 ^ (4 * s) := by rw [← pow_mul]; ring_nf
    have hp2 : t ^ t ≤ 2 ^ (2 * s * t) := by
      calc t ^ t ≤ (2 ^ (2 * s)) ^ t := Nat.pow_le_pow_left hs0 t
        _ = 2 ^ (2 * s * t) := (pow_mul 2 (2 * s) t).symm
    calc
      (t + 1) ^ 2 * t ^ t * 2 ^ ((5 * t ^ 2 + 6 * t) / 8)
        ≤ 2 ^ (4 * s) * 2 ^ (2 * s * t) * 2 ^ ((5 * t ^ 2 + 6 * t) / 8) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hp1 hp2)
      _ = 2 ^ (4 * s + 2 * s * t + (5 * t ^ 2 + 6 * t) / 8) := by rw [← pow_add, ← pow_add]
  have hcast :
      (((t + 1) ^ 2 * t ^ t * 2 ^ ((5 * t ^ 2 + 6 * t) / 8) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ (4 * s + 2 * s * t + (5 * t ^ 2 + 6 * t) / 8 : ℕ) := by exact_mod_cast hnat
  rw [← Real.rpow_natCast] at hcast
  refine hcast.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  have hdiv_r : (((5 * t ^ 2 + 6 * t) / 8 : ℕ) : ℝ) * 8 ≤ 5 * (t : ℝ) ^ 2 + 6 * (t : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (5 * t ^ 2 + 6 * t) 8
  push_cast
  linarith

private lemma two_mul_choose_le_pow {N t : ℕ} (ht : 2 ≤ t) : 2 * N.choose t ≤ N ^ t := by
  have hfac : 2 ≤ t ! := (by decide : 2 ≤ 2 !).trans (Nat.factorial_le ht)
  calc
    2 * N.choose t ≤ t ! * N.choose t := Nat.mul_le_mul_right _ hfac
    _ = N.descFactorial t := (Nat.descFactorial_eq_factorial_mul_choose N t).symm
    _ ≤ N ^ t := Nat.descFactorial_le_pow N t

private lemma wigdersonMeasure_not_cliqueFree_le_inv_two_pow {t m N : ℕ}
    (ht_pos : 0 < t) (ht_even : Even t)
    (hN : (N : ℝ) ≤
      (2 : ℝ) ^ (3 * (m : ℝ) * (t : ℝ) / 8 + (t : ℝ) / 2 - wigdersonSubexpTerm m t)) :
    wigdersonMeasure t m N
        {ω | ∃ c : Fin (m + 2), ¬ ((wigdersonColoring ω).labelGraph c).CliqueFree t} ≤
      (2⁻¹ : ℝ≥0∞) ^ t := by
  have ht2 : 2 ≤ t := by rcases ht_even with ⟨k, rfl⟩; omega
  by_cases hNt : N < t
  · refine (wigdersonMeasure_not_cliqueFree_le ht_pos ht_even).trans ?_
    simp [Nat.choose_eq_zero_of_lt hNt]
  · push Not at hNt
    have hs1 : (1 : ℝ) ≤ (Nat.sqrt t : ℝ) := by exact_mod_cast Nat.sqrt_pos.mpr ht_pos
    have hch_le : ((2 * N.choose t : ℕ) : ℝ) ≤ (N : ℝ) ^ t := by
      exact_mod_cast two_mul_choose_le_pow ht2
    have hNt_rpow :
        (N : ℝ) ^ t ≤
          (2 : ℝ) ^ ((t : ℝ) *
            (3 * (m : ℝ) * (t : ℝ) / 8 + (t : ℝ) / 2 - wigdersonSubexpTerm m t)) := by
      calc
        (N : ℝ) ^ t
          ≤ ((2 : ℝ) ^
              (3 * (m : ℝ) * (t : ℝ) / 8 + (t : ℝ) / 2 - wigdersonSubexpTerm m t)) ^ t :=
            pow_le_pow_left₀ (Nat.cast_nonneg N) hN t
        _ = (2 : ℝ) ^ ((t : ℝ) *
              (3 * (m : ℝ) * (t : ℝ) / 8 + (t : ℝ) / 2 - wigdersonSubexpTerm m t)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
    have hbf_m :
        ((((t + 1) ^ 2 * t ^ t * 2 ^ ((5 * t ^ 2 + 6 * t) / 8)) ^ m : ℕ) : ℝ) ≤
          (2 : ℝ) ^ ((m : ℝ) * (5 * (t : ℝ) ^ 2 / 8 + 3 * (t : ℝ) / 4 +
            2 * (Nat.sqrt t : ℝ) * (t : ℝ) + 4 * (Nat.sqrt t : ℝ))) := by
      rw [Nat.cast_pow]
      calc
        (((t + 1) ^ 2 * t ^ t * 2 ^ ((5 * t ^ 2 + 6 * t) / 8) : ℕ) : ℝ) ^ m
          ≤ ((2 : ℝ) ^ (5 * (t : ℝ) ^ 2 / 8 + 3 * (t : ℝ) / 4 +
              2 * (Nat.sqrt t : ℝ) * (t : ℝ) + 4 * (Nat.sqrt t : ℝ))) ^ m :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (blowup_factor_cast_le_rpow t) m
        _ = (2 : ℝ) ^ ((m : ℝ) * (5 * (t : ℝ) ^ 2 / 8 + 3 * (t : ℝ) / 4 +
              2 * (Nat.sqrt t : ℝ) * (t : ℝ) + 4 * (Nat.sqrt t : ℝ))) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
    have hchoose2 : (t.choose 2 : ℝ) = (t : ℝ) * ((t : ℝ) - 1) / 2 := by
      rw [Nat.choose_two_right]
      have hev : 2 ∣ t * (t - 1) := (Nat.even_mul_pred_self t).two_dvd
      rw [Nat.cast_div hev (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ t)]
      simp only [Nat.cast_one, Nat.cast_ofNat]
    have hexp_sum_le :
        (t : ℝ) * (3 * (m : ℝ) * (t : ℝ) / 8 + (t : ℝ) / 2 - wigdersonSubexpTerm m t) +
          (m : ℝ) * (5 * (t : ℝ) ^ 2 / 8 + 3 * (t : ℝ) / 4 +
            2 * (Nat.sqrt t : ℝ) * (t : ℝ) + 4 * (Nat.sqrt t : ℝ)) + (t : ℝ) ≤
          ((m * t * (t - 1) + t.choose 2 : ℕ) : ℝ) := by
      have hcast_rhs :
          ((m * t * (t - 1) + t.choose 2 : ℕ) : ℝ) =
            (m : ℝ) * (t : ℝ) * ((t : ℝ) - 1) + (t : ℝ) * ((t : ℝ) - 1) / 2 := by
        rw [Nat.cast_add, hchoose2, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ t)]
        simp only [Nat.cast_one]
      rw [hcast_rhs]; unfold wigdersonSubexpTerm
      have ht2_r : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
      have hprod_nn : 0 ≤ (m : ℝ) * (Nat.sqrt t : ℝ) * ((t : ℝ) - 2) := by positivity
      nlinarith
    have hreal_bound :
        ((2 * N.choose t *
            ((t + 1) ^ 2 * t ^ t * 2 ^ ((5 * t ^ 2 + 6 * t) / 8)) ^ m : ℕ) : ℝ) *
          ((2 ^ t : ℕ) : ℝ) ≤ ((2 ^ (m * t * (t - 1) + t.choose 2) : ℕ) : ℝ) := by
      have hp2t : ((2 ^ t : ℕ) : ℝ) = (2 : ℝ) ^ (t : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
      have hp2d : ((2 ^ (m * t * (t - 1) + t.choose 2) : ℕ) : ℝ) =
          (2 : ℝ) ^ ((m * t * (t - 1) + t.choose 2 : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
      rw [Nat.cast_mul (2 * N.choose t), hp2t, hp2d]
      calc
        ((2 * N.choose t : ℕ) : ℝ) *
            ((((t + 1) ^ 2 * t ^ t * 2 ^ ((5 * t ^ 2 + 6 * t) / 8)) ^ m : ℕ) : ℝ) *
            (2 : ℝ) ^ (t : ℝ)
          ≤ (2 : ℝ) ^ ((t : ℝ) *
              (3 * (m : ℝ) * (t : ℝ) / 8 + (t : ℝ) / 2 - wigdersonSubexpTerm m t)) *
            (2 : ℝ) ^ ((m : ℝ) * (5 * (t : ℝ) ^ 2 / 8 + 3 * (t : ℝ) / 4 +
              2 * (Nat.sqrt t : ℝ) * (t : ℝ) + 4 * (Nat.sqrt t : ℝ))) *
            (2 : ℝ) ^ (t : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (hch_le.trans hNt_rpow) hbf_m (Nat.cast_nonneg _) (by positivity))
              (by positivity)
        _ = (2 : ℝ) ^
              ((t : ℝ) * (3 * (m : ℝ) * (t : ℝ) / 8 + (t : ℝ) / 2 - wigdersonSubexpTerm m t) +
                (m : ℝ) * (5 * (t : ℝ) ^ 2 / 8 + 3 * (t : ℝ) / 4 +
                  2 * (Nat.sqrt t : ℝ) * (t : ℝ) + 4 * (Nat.sqrt t : ℝ)) + (t : ℝ)) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
              ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        _ ≤ (2 : ℝ) ^ ((m * t * (t - 1) + t.choose 2 : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_sum_le
    have hnat_bound :
        (2 * N.choose t *
            ((t + 1) ^ 2 * t ^ t * 2 ^ ((5 * t ^ 2 + 6 * t) / 8)) ^ m) * 2 ^ t ≤
          2 ^ (m * t * (t - 1) + t.choose 2) := by exact_mod_cast hreal_bound
    refine (wigdersonMeasure_not_cliqueFree_le ht_pos ht_even).trans ?_
    set C : ℕ := 2 * N.choose t * ((t + 1) ^ 2 * t ^ t * 2 ^ ((5 * t ^ 2 + 6 * t) / 8)) ^ m
    set D : ℕ := 2 ^ (m * t * (t - 1) + t.choose 2)
    have hD : 0 < (D : ℝ≥0) := Nat.cast_pos.mpr (by positivity)
    have hnn : (C : ℝ≥0) / (D : ℝ≥0) ≤ (2⁻¹ : ℝ≥0) ^ t := by
      have h2t : (2⁻¹ : ℝ≥0) ^ t = 1 / ((2 ^ t : ℕ) : ℝ≥0) := by
        rw [inv_pow, Nat.cast_pow, Nat.cast_ofNat, one_div]
      rw [h2t, div_le_div_iff₀ hD (Nat.cast_pos.mpr (by positivity)), one_mul]
      exact_mod_cast hnat_bound
    have hcoe1 : (C : ℝ≥0∞) / (D : ℝ≥0∞) = (((C : ℝ≥0) / (D : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_div hD.ne', ENNReal.coe_natCast, ENNReal.coe_natCast]
    have hcoe2 : (2⁻¹ : ℝ≥0∞) ^ t = (((2⁻¹ : ℝ≥0) ^ t : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_pow, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat]
    rw [hcoe1, hcoe2]
    exact ENNReal.coe_le_coe.mpr hnn

private lemma wigdersonMeasure_cliqueFree_pos_of_bad_le_inv_two_pow {t m N : ℕ}
    (ht_pos : 0 < t)
    (hbad : wigdersonMeasure t m N
        {ω | ∃ c : Fin (m + 2), ¬ ((wigdersonColoring ω).labelGraph c).CliqueFree t} ≤
      (2⁻¹ : ℝ≥0∞) ^ t) :
    0 < wigdersonMeasure t m N
      {ω | ∀ c : Fin (m + 2), ((wigdersonColoring ω).labelGraph c).CliqueFree t} := by
  have hcompl :
      {ω : WigdersonSample t m N |
        ∀ c : Fin (m + 2), ((wigdersonColoring ω).labelGraph c).CliqueFree t} =
        {ω : WigdersonSample t m N |
          ∃ c : Fin (m + 2), ¬ ((wigdersonColoring ω).labelGraph c).CliqueFree t}ᶜ := by
    ext ω; simp
  have hlt1 : (2⁻¹ : ℝ≥0∞) ^ t < 1 := by
    have hnn : (2⁻¹ : ℝ≥0) ^ t < 1 := pow_lt_one₀ (by positivity) (by norm_num) ht_pos.ne'
    have hcoe : (2⁻¹ : ℝ≥0∞) ^ t = (((2⁻¹ : ℝ≥0) ^ t : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_pow, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat]
    rw [hcoe, ← ENNReal.coe_one]
    exact ENNReal.coe_lt_coe.mpr hnn
  rw [hcompl, prob_compl_eq_one_sub (Set.toFinite _).measurableSet]
  exact tsub_pos_of_lt (hbad.trans_lt hlt1)

private noncomputable def wigdersonExactOrder (m t : ℕ) : ℕ :=
  if t = 0 then 1
  else if t = 1 then 1
  else if Even t then
    max 1 ⌊(2 : ℝ) ^ (3 * (m : ℝ) * (t : ℝ) / 8 + (t : ℝ) / 2 - wigdersonSubexpTerm m t)⌋₊
  else
    max 1 ⌊(2 : ℝ) ^
      (3 * (m : ℝ) * ((t - 1 : ℕ) : ℝ) / 8 + ((t - 1 : ℕ) : ℝ) / 2 -
        wigdersonSubexpTerm m (t - 1))⌋₊

private noncomputable def wigdersonExactShift (m t : ℕ) : ℝ :=
  if t = 0 then 0
  else if t = 1 then 3 * (m : ℝ) / 8 + 1 / 2
  else if Even t then
    3 * (m : ℝ) * (t : ℝ) / 8 + (t : ℝ) / 2 - Real.logb 2 (wigdersonExactOrder m t : ℝ)
  else
    (3 * (m : ℝ) * ((t - 1 : ℕ) : ℝ) / 8 + ((t - 1 : ℕ) : ℝ) / 2 -
      Real.logb 2 (wigdersonExactOrder m (t - 1) : ℝ)) +
      (3 * (m : ℝ) / 8 + 1 / 2)

private lemma one_le_wigdersonExactOrder (m t : ℕ) : 1 ≤ wigdersonExactOrder m t := by
  unfold wigdersonExactOrder; split_ifs <;> simp

private lemma wigdersonExactOrder_even_bad_le {m t : ℕ} (ht_pos : 0 < t) (ht_even : Even t) :
    wigdersonMeasure t m (wigdersonExactOrder m t)
        {ω | ∃ c : Fin (m + 2), ¬ ((wigdersonColoring ω).labelGraph c).CliqueFree t} ≤
      (2⁻¹ : ℝ≥0∞) ^ t := by
  have ht2 : 2 ≤ t := by rcases ht_even with ⟨k, rfl⟩; omega
  have ht0 : t ≠ 0 := by omega
  have ht1 : t ≠ 1 := by omega
  have hord :
      wigdersonExactOrder m t =
        max 1 ⌊(2 : ℝ) ^ (3 * (m : ℝ) * (t : ℝ) / 8 + (t : ℝ) / 2 - wigdersonSubexpTerm m t)⌋₊ := by
    simp [wigdersonExactOrder, ht0, ht1, ht_even]
  rw [hord]
  set A : ℝ := (2 : ℝ) ^ (3 * (m : ℝ) * (t : ℝ) / 8 + (t : ℝ) / 2 - wigdersonSubexpTerm m t)
  by_cases hfl : 1 ≤ ⌊A⌋₊
  · rw [max_eq_right hfl]
    exact wigdersonMeasure_not_cliqueFree_le_inv_two_pow ht_pos ht_even
      (Nat.floor_le (by positivity))
  · have hfl0 : ⌊A⌋₊ = 0 := by omega
    rw [hfl0, max_eq_left (Nat.zero_le 1)]
    refine (wigdersonMeasure_not_cliqueFree_le ht_pos ht_even).trans ?_
    simp [Nat.choose_eq_zero_of_lt ht2]

private lemma wigdersonExactOrder_even_eq_rpow {m t : ℕ} (ht_pos : 0 < t) (ht_even : Even t) :
    (wigdersonExactOrder m t : ℝ) =
      (2 : ℝ) ^ (3 * (m : ℝ) * (t : ℝ) / 8 + (t : ℝ) / 2 - wigdersonExactShift m t) := by
  have ht2 : 2 ≤ t := by rcases ht_even with ⟨k, rfl⟩; omega
  have ht0 : t ≠ 0 := by omega
  have ht1 : t ≠ 1 := by omega
  have hshift :
      wigdersonExactShift m t =
        3 * (m : ℝ) * (t : ℝ) / 8 + (t : ℝ) / 2 - Real.logb 2 (wigdersonExactOrder m t : ℝ) := by
    simp [wigdersonExactShift, ht0, ht1, ht_even]
  have hpos : (0 : ℝ) < (wigdersonExactOrder m t : ℝ) := by
    exact_mod_cast one_le_wigdersonExactOrder m t
  rw [hshift, sub_sub_cancel]
  exact (Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hpos).symm

private lemma wigdersonExactShift_even_bounds_of_large {m t : ℕ}
    (ht4 : 4 ≤ t) (ht_even : Even t) (hsub : wigdersonSubexpTerm m t ≤ (t : ℝ) / 4) :
    wigdersonSubexpTerm m t ≤ wigdersonExactShift m t ∧
      wigdersonExactShift m t ≤ wigdersonSubexpTerm m t + 1 := by
  have ht0 : t ≠ 0 := by omega
  have ht1 : t ≠ 1 := by omega
  set u : ℝ := 3 * (m : ℝ) * (t : ℝ) / 8 + (t : ℝ) / 2 - wigdersonSubexpTerm m t
  have hu1 : 1 ≤ u := by
    have ht4_r : (4 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht4
    dsimp [u]; nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have h2u_ge_2 : (2 : ℝ) ≤ (2 : ℝ) ^ u := by
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ) ^ u := Real.rpow_le_rpow_of_exponent_le (by norm_num) hu1
  have hfl_ge_2 : 2 ≤ ⌊(2 : ℝ) ^ u⌋₊ :=
    (Nat.le_floor_iff (by positivity)).mpr (by exact_mod_cast h2u_ge_2)
  have hfl_ge_1 : 1 ≤ ⌊(2 : ℝ) ^ u⌋₊ := le_trans (by decide : 1 ≤ 2) hfl_ge_2
  have hord : wigdersonExactOrder m t = ⌊(2 : ℝ) ^ u⌋₊ := by
    have hdef : wigdersonExactOrder m t = max 1 ⌊(2 : ℝ) ^ u⌋₊ := by
      simp [wigdersonExactOrder, ht0, ht1, ht_even, u]
    rw [hdef, max_eq_right hfl_ge_1]
  have hN_le : (wigdersonExactOrder m t : ℝ) ≤ (2 : ℝ) ^ u := by
    rw [hord]; exact Nat.floor_le (by positivity)
  have hN_ge : (2 : ℝ) ^ (u - 1) ≤ (wigdersonExactOrder m t : ℝ) := by
    have hgt : (2 : ℝ) ^ u - 1 < (wigdersonExactOrder m t : ℝ) := by
      rw [hord]; exact Nat.sub_one_lt_floor _
    have hhalf : (2 : ℝ) ^ (u - 1) = (2 : ℝ) ^ u / 2 := by
      rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_neg_one,
        div_eq_mul_inv]
    linarith
  have hN_pos : (0 : ℝ) < (wigdersonExactOrder m t : ℝ) := by
    exact_mod_cast one_le_wigdersonExactOrder m t
  have hlog_le : Real.logb 2 (wigdersonExactOrder m t : ℝ) ≤ u :=
    (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hN_pos hN_le).trans_eq
      (Real.logb_rpow (by norm_num) (by norm_num))
  have hlog_ge : u - 1 ≤ Real.logb 2 (wigdersonExactOrder m t : ℝ) :=
    (Real.logb_rpow (b := 2) (x := u - 1) (by norm_num) (by norm_num)).symm.trans_le
      (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hN_ge)
  have hshift :
      wigdersonExactShift m t =
        3 * (m : ℝ) * (t : ℝ) / 8 + (t : ℝ) / 2 - Real.logb 2 (wigdersonExactOrder m t : ℝ) := by
    simp [wigdersonExactShift, ht0, ht1, ht_even]
  rw [hshift]; constructor <;> dsimp [u] at hlog_le hlog_ge <;> linarith

private lemma wigdersonExactShift_isLittleO (m : ℕ) :
    wigdersonExactShift m =o[atTop] (fun t : ℕ ↦ (t : ℝ)) := by
  have hsub_o := wigdersonSubexpTerm_isLittleO m
  have hsub_quarter : ∀ᶠ t : ℕ in atTop, wigdersonSubexpTerm m t ≤ (t : ℝ) / 4 := by
    filter_upwards [hsub_o.bound (by norm_num : (0 : ℝ) < 1 / 4)] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (wigdersonSubexpTerm_nonneg m t),
      Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg t)] at ht
    linarith
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp hsub_quarter
  set M : ℝ := 3 * (m : ℝ) / 8 + 3 / 2
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hconst_o : (fun _ : ℕ ↦ M) =o[atTop] (fun t : ℕ ↦ (t : ℝ)) := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_ge (M / ε + 1)
    refine Filter.eventually_atTop.mpr ⟨K, fun t ht ↦ ?_⟩
    have htK : (K : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have hmul := mul_le_mul_of_nonneg_left (hK.trans htK) hε.le
    have hsimp : ε * (M / ε + 1) = M + ε := by field_simp [hε.ne']
    rw [Real.norm_eq_abs, abs_of_nonneg hM_pos.le, Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg t)]
    linarith
  refine Asymptotics.IsBigO.trans_isLittleO ?_ (hsub_o.add hconst_o)
  refine Asymptotics.isBigO_iff.mpr ⟨1, Filter.eventually_atTop.mpr ⟨max (T₀ + 1) 5, fun t ht ↦ ?_⟩⟩
  have ht5 : 5 ≤ t := (le_max_right (T₀ + 1) 5).trans ht
  have htT₀ : T₀ + 1 ≤ t := (le_max_left (T₀ + 1) 5).trans ht
  have hnn_rhs : 0 ≤ wigdersonSubexpTerm m t + M :=
    add_nonneg (wigdersonSubexpTerm_nonneg m t) hM_pos.le
  by_cases hev : Even t
  · obtain ⟨hge, hle⟩ := wigdersonExactShift_even_bounds_of_large (by omega) hev (hT₀ t (by omega))
    have hnn : 0 ≤ wigdersonExactShift m t := (wigdersonSubexpTerm_nonneg m t).trans hge
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, Real.norm_eq_abs, abs_of_nonneg hnn_rhs, one_mul]
    dsimp [M]; linarith [Nat.cast_nonneg (α := ℝ) m]
  · have hev_pred : Even (t - 1) := by
      rw [Nat.not_even_iff_odd] at hev; rcases hev with ⟨k, hk⟩; exact ⟨k, by omega⟩
    obtain ⟨hge, hle⟩ := wigdersonExactShift_even_bounds_of_large (by omega : 4 ≤ t - 1) hev_pred
      (hT₀ (t - 1) (by omega))
    have hod_eq :
        wigdersonExactShift m t =
          wigdersonExactShift m (t - 1) + (3 * (m : ℝ) / 8 + 1 / 2) := by
      have ht0 : t ≠ 0 := by omega
      have ht1 : t ≠ 1 := by omega
      have hp0 : t - 1 ≠ 0 := by omega
      have hp1 : t - 1 ≠ 1 := by omega
      simp [wigdersonExactShift, ht0, ht1, hev, hp0, hp1, hev_pred]
    have hmono := wigdersonSubexpTerm_mono (m := m) (Nat.sub_le t 1)
    have hnn : 0 ≤ wigdersonExactShift m t := by
      have := wigdersonSubexpTerm_nonneg m (t - 1)
      linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, Real.norm_eq_abs, abs_of_nonneg hnn_rhs, one_mul]
    dsimp [M]; linarith [Nat.cast_nonneg (α := ℝ) m]

end AsymptoticAnalysis

/-- Universal sub-threshold form of Wigderson's random blowup theorem: for every `m : ℕ`, there
exists `h : ℕ → ℝ` with `h(t) = o(t)` as `t → ∞` such that for all positive even `t` and all `N : ℕ`
satisfying `N ≤ 2 ^ (3 * m * t / 8 + t / 2 - h t)`, `Papers.arxiv_2009_12020.wigdersonColoring` has
no monochromatic `t`-clique with strictly positive probability under
`Papers.arxiv_2009_12020.wigdersonMeasure`. -/
theorem exists_isLittleO_wigdersonColoring_cliqueFree_prob_pos (m : ℕ) :
    ∃ h : ℕ → ℝ, h =o[atTop] (fun t : ℕ ↦ (t : ℝ)) ∧
      ∀ t : ℕ, 0 < t → Even t → ∀ N : ℕ,
        (N : ℝ) ≤ (2 : ℝ) ^ (3 * (m : ℝ) * (t : ℝ) / 8 + (t : ℝ) / 2 - h t) →
          0 < wigdersonMeasure t m N
            {ω | ∀ c : Fin (m + 2), ((wigdersonColoring ω).labelGraph c).CliqueFree t} :=
  ⟨wigdersonSubexpTerm m, wigdersonSubexpTerm_isLittleO m, fun _t ht_pos ht_even _N hN ↦
    wigdersonMeasure_cliqueFree_pos_of_bad_le_inv_two_pow ht_pos
      (wigdersonMeasure_not_cliqueFree_le_inv_two_pow ht_pos ht_even hN)⟩

/-- Exact-order form of Wigderson's random blowup theorem and multicolor Ramsey lower bound: for
every `m : ℕ`, there exist `g : ℕ → ℝ` with `g(t) = o(t)` and `N : ℕ → ℕ` such that for every
positive even `t`, `N t = 2 ^ (3 * m * t / 8 + t / 2 - g t)` and
`Papers.arxiv_2009_12020.wigdersonColoring` on `N t` vertices avoids monochromatic `t`-cliques with
positive probability, and for every `t > 0`,
`2 ^ (3 * m * t / 8 + t / 2 - g t) ≤ multicolorCliqueRamsey (κ := Fin (m + 2)) (fun _ ↦ t)`. -/
theorem exists_isLittleO_wigderson_main (m : ℕ) :
    ∃ (g : ℕ → ℝ) (N : ℕ → ℕ),
      g =o[atTop] (fun t : ℕ ↦ (t : ℝ)) ∧
      (∀ t : ℕ, 0 < t → Even t →
        (N t : ℝ) = (2 : ℝ) ^ (3 * (m : ℝ) * (t : ℝ) / 8 + (t : ℝ) / 2 - g t) ∧
        0 < wigdersonMeasure t m (N t)
          {ω | ∀ c : Fin (m + 2), ((wigdersonColoring ω).labelGraph c).CliqueFree t}) ∧
      (∀ t : ℕ, 0 < t →
        (2 : ℝ) ^ (3 * (m : ℝ) * (t : ℝ) / 8 + (t : ℝ) / 2 - g t) ≤
          (multicolorCliqueRamsey (κ := Fin (m + 2)) (fun _ ↦ t) : ℝ)) := by
  have heven_step : ∀ t : ℕ, 0 < t → Even t →
      (wigdersonExactOrder m t : ℝ) =
        (2 : ℝ) ^ (3 * (m : ℝ) * (t : ℝ) / 8 + (t : ℝ) / 2 - wigdersonExactShift m t) ∧
      0 < wigdersonMeasure t m (wigdersonExactOrder m t)
        {ω | ∀ c : Fin (m + 2), ((wigdersonColoring ω).labelGraph c).CliqueFree t} :=
    fun t ht_pos ht_even ↦ ⟨wigdersonExactOrder_even_eq_rpow ht_pos ht_even,
      wigdersonMeasure_cliqueFree_pos_of_bad_le_inv_two_pow ht_pos
        (wigdersonExactOrder_even_bad_le ht_pos ht_even)⟩
  refine ⟨wigdersonExactShift m, wigdersonExactOrder m, wigdersonExactShift_isLittleO m,
    heven_step, fun t ht_pos ↦ ?_⟩
  by_cases ht1 : t = 1
  · subst ht1
    have hg1 : wigdersonExactShift m 1 = 3 * (m : ℝ) / 8 + 1 / 2 := by simp [wigdersonExactShift]
    have hR1 : multicolorCliqueRamsey (fun _ : Fin (m + 2) ↦ 1) = 1 :=
      multicolorCliqueRamsey_eq_one_of_exists_eq_one (fun _ ↦ le_rfl) ⟨0, rfl⟩
    have hexp0 : 3 * (m : ℝ) * ((1 : ℕ) : ℝ) / 8 + ((1 : ℕ) : ℝ) / 2 - wigdersonExactShift m 1 =
        0 := by rw [hg1]; ring
    rw [hexp0, Real.rpow_zero, hR1, Nat.cast_one]
  · by_cases hev : Even t
    · obtain ⟨hNeq, hprob⟩ := heven_step t ht_pos hev
      rw [← hNeq]
      exact_mod_cast (lt_multicolorCliqueRamsey_of_wigdersonMeasure_pos hprob).le
    · have ht3 : 3 ≤ t := by
        rw [Nat.not_even_iff_odd] at hev; rcases hev with ⟨k, hk⟩; omega
      have hpred_ev : Even (t - 1) := by
        rw [Nat.not_even_iff_odd] at hev; rcases hev with ⟨k, hk⟩; exact ⟨k, by omega⟩
      obtain ⟨hNeq, hprob⟩ := heven_step (t - 1) (by omega) hpred_ev
      have hlt := lt_multicolorCliqueRamsey_of_wigdersonMeasure_pos hprob
      have hmono :
          multicolorCliqueRamsey (fun _ : Fin (m + 2) ↦ t - 1) ≤
            multicolorCliqueRamsey (fun _ : Fin (m + 2) ↦ t) :=
        multicolorCliqueRamsey_mono fun _ ↦ Nat.sub_le t 1
      have hshift_odd :
          wigdersonExactShift m t =
            wigdersonExactShift m (t - 1) + (3 * (m : ℝ) / 8 + 1 / 2) := by
        have ht0 : t ≠ 0 := by omega
        have hp0 : t - 1 ≠ 0 := by omega
        have hp1 : t - 1 ≠ 1 := by omega
        simp [wigdersonExactShift, ht0, ht1, hev, hp0, hp1, hpred_ev]
      have hexp_eq :
          3 * (m : ℝ) * (t : ℝ) / 8 + (t : ℝ) / 2 - wigdersonExactShift m t =
            3 * (m : ℝ) * ((t - 1 : ℕ) : ℝ) / 8 + ((t - 1 : ℕ) : ℝ) / 2 -
              wigdersonExactShift m (t - 1) := by
        rw [hshift_odd, Nat.cast_sub (by omega : 1 ≤ t)]; push_cast; ring
      rw [hexp_eq, ← hNeq]
      exact_mod_cast hlt.le.trans hmono

/-- Along positive even clique orders `t = 2 * (k + 1)` as `k → ∞`, for the exact vertex-count
choice `N(t) = 2 ^ (3 * m * t / 8 + t / 2 - o(t))`, the probability that
`Papers.arxiv_2009_12020.wigdersonColoring` contains a monochromatic `K_t` converges to `0`. -/
theorem exists_isLittleO_wigdersonMeasure_not_cliqueFree_tendsto_zero (m : ℕ) :
    ∃ (g : ℕ → ℝ) (N : ℕ → ℕ),
      g =o[atTop] (fun t : ℕ ↦ (t : ℝ)) ∧
      (∀ t : ℕ, 0 < t → Even t →
        (N t : ℝ) = (2 : ℝ) ^ (3 * (m : ℝ) * (t : ℝ) / 8 + (t : ℝ) / 2 - g t)) ∧
      Tendsto
        (fun k : ℕ ↦ wigdersonMeasure (2 * (k + 1)) m (N (2 * (k + 1)))
          {ω | ∃ c : Fin (m + 2),
            ¬ ((wigdersonColoring ω).labelGraph c).CliqueFree (2 * (k + 1))})
        atTop (nhds 0) := by
  refine ⟨wigdersonExactShift m, wigdersonExactOrder m, wigdersonExactShift_isLittleO m,
    fun _t ht_pos ht_even ↦ wigdersonExactOrder_even_eq_rpow ht_pos ht_even, ?_⟩
  have hlim_pow : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ n) atTop (nhds 0) := by
    have hnn : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ≥0) ^ n) atTop (nhds 0) :=
      NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    have hcoe : (fun n : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ n) = fun n : ℕ ↦ (((2⁻¹ : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞) :=
      funext fun n ↦ by rw [ENNReal.coe_pow, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat]
    rw [hcoe, ← ENNReal.coe_zero]
    exact ENNReal.tendsto_coe.mpr hnn
  have hmono_idx : Tendsto (fun k : ℕ ↦ 2 * (k + 1)) atTop atTop :=
    Filter.tendsto_atTop_mono (fun k : ℕ ↦ show k ≤ 2 * (k + 1) by omega) tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hlim_pow.comp hmono_idx)
    (fun _ ↦ bot_le) (fun k ↦ ?_)
  exact wigdersonExactOrder_even_bad_le (by omega) ⟨k + 1, by ring⟩

/-! ### 5. Substitution $m = \ell - 2$, general $\ell$-color bound, and $\ell = 3, 4$ corollaries -/

/-- Algebraic exponent identity substituting `m = ℓ - 2` for `ℓ ≥ 2`:
`3 * (ℓ - 2) * t / 8 + t / 2 = (3 * ℓ / 8 - 1 / 4) * t`. -/
theorem wigderson_exponent_sub_two {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (t : ℝ) :
    3 * ((ℓ - 2 : ℕ) : ℝ) * t / 8 + t / 2 = (3 * (ℓ : ℝ) / 8 - 1 / 4) * t := by
  rw [Nat.cast_sub hℓ]; push_cast; ring

/-- Wigderson's exponential lower bound on multicolor diagonal clique Ramsey numbers: for every
`ℓ ≥ 2`, there exists `g : ℕ → ℝ` with `g(t) = o(t)` as `t → ∞` such that
`(2 ^ (3 * ℓ / 8 - 1 / 4)) ^ (t - g t) ≤ multicolorCliqueRamsey (κ := Fin ℓ) (fun _ ↦ t)` for all
`t > 0`. -/
theorem exists_isLittleO_multicolorCliqueRamsey_wigderson {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ∃ g : ℕ → ℝ, g =o[atTop] (fun t : ℕ ↦ (t : ℝ)) ∧
      ∀ t : ℕ, 0 < t →
        ((2 : ℝ) ^ (3 * (ℓ : ℝ) / 8 - 1 / 4)) ^ ((t : ℝ) - g t) ≤
          (multicolorCliqueRamsey (κ := Fin ℓ) (fun _ ↦ t) : ℝ) := by
  obtain ⟨g₀, _, hg₀_o, -, hg₀_le⟩ := exists_isLittleO_wigderson_main (ℓ - 2)
  set c : ℝ := 3 * (ℓ : ℝ) / 8 - 1 / 4
  have hc_pos : 0 < c := by
    have hℓ_r : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    dsimp [c]; linarith
  refine ⟨fun t ↦ g₀ t / c, ?_, fun t ht ↦ ?_⟩
  · have hdiv : (fun t : ℕ ↦ g₀ t / c) = fun t : ℕ ↦ c⁻¹ * g₀ t := funext fun _ ↦ by ring
    rw [hdiv]; exact hg₀_o.const_mul_left c⁻¹
  · have hR_eq :
        multicolorCliqueRamsey (κ := Fin ((ℓ - 2) + 2)) (fun _ ↦ t) =
          multicolorCliqueRamsey (κ := Fin ℓ) (fun _ ↦ t) :=
      multicolorCliqueRamsey_comp_equiv (finCongr (by omega : (ℓ - 2) + 2 = ℓ))
        (fun _ : Fin ℓ ↦ t)
    have hexp :
        c * ((t : ℝ) - g₀ t / c) =
          3 * ((ℓ - 2 : ℕ) : ℝ) * (t : ℝ) / 8 + (t : ℝ) / 2 - g₀ t := by
      have h1 : c * ((t : ℝ) - g₀ t / c) = c * (t : ℝ) - g₀ t := by field_simp [hc_pos.ne']
      rw [h1, ← wigderson_exponent_sub_two hℓ (t : ℝ)]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), hexp, ← hR_eq]
    exact hg₀_le t ht

/-- Eventual asymptotic form of Wigderson's multicolor Ramsey lower bound for `ℓ ≥ 2`. -/
theorem exists_isLittleO_eventually_multicolorCliqueRamsey_wigderson {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ∃ g : ℕ → ℝ, g =o[atTop] (fun t : ℕ ↦ (t : ℝ)) ∧
      ∀ᶠ t : ℕ in atTop,
        ((2 : ℝ) ^ (3 * (ℓ : ℝ) / 8 - 1 / 4)) ^ ((t : ℝ) - g t) ≤
          (multicolorCliqueRamsey (κ := Fin ℓ) (fun _ ↦ t) : ℝ) := by
  obtain ⟨g, hg_o, hg_le⟩ := exists_isLittleO_multicolorCliqueRamsey_wigderson hℓ
  exact ⟨g, hg_o, Filter.eventually_atTop.mpr ⟨1, fun t ht ↦ hg_le t ht⟩⟩

/-- Three-color specialization (`m = 1`, `ℓ = 3`) of Wigderson's Ramsey lower bound:
`r(t; 3) ≥ 2 ^ (7 * t / 8 - o(t))`. -/
theorem exists_isLittleO_multicolorCliqueRamsey_three :
    ∃ g : ℕ → ℝ, g =o[atTop] (fun t : ℕ ↦ (t : ℝ)) ∧
      ∀ t : ℕ, 0 < t →
        (2 : ℝ) ^ (7 * (t : ℝ) / 8 - g t) ≤
          (multicolorCliqueRamsey (κ := Fin 3) (fun _ ↦ t) : ℝ) := by
  obtain ⟨g, _, hg_o, -, hg_le⟩ := exists_isLittleO_wigderson_main 1
  refine ⟨g, hg_o, fun t ht ↦ ?_⟩
  have hexp : 7 * (t : ℝ) / 8 - g t = 3 * ((1 : ℕ) : ℝ) * (t : ℝ) / 8 + (t : ℝ) / 2 - g t := by
    push_cast; ring
  rw [hexp]; exact hg_le t ht

/-- Four-color specialization (`m = 2`, `ℓ = 4`) of Wigderson's Ramsey lower bound:
`r(t; 4) ≥ 2 ^ (5 * t / 4 - o(t))`. -/
theorem exists_isLittleO_multicolorCliqueRamsey_four :
    ∃ g : ℕ → ℝ, g =o[atTop] (fun t : ℕ ↦ (t : ℝ)) ∧
      ∀ t : ℕ, 0 < t →
        (2 : ℝ) ^ (5 * (t : ℝ) / 4 - g t) ≤
          (multicolorCliqueRamsey (κ := Fin 4) (fun _ ↦ t) : ℝ) := by
  obtain ⟨g, _, hg_o, -, hg_le⟩ := exists_isLittleO_wigderson_main 2
  refine ⟨g, hg_o, fun t ht ↦ ?_⟩
  have hexp : 5 * (t : ℝ) / 4 - g t = 3 * ((2 : ℕ) : ℝ) * (t : ℝ) / 8 + (t : ℝ) / 2 - g t := by
    push_cast; ring
  rw [hexp]; exact hg_le t ht

/-! ### 6. Intended-domain joint non-vacuity witness at $(t, m, \ell, N) = (4, 2, 4, 6)$ -/

/-- Joint intended-domain non-vacuity witness at `t = 4`, `m = 2` (`4` colors), and `N = 6`:
`K_6` contains `4`-cliques, yet there exists a concrete sample `ω₀ : WigdersonSample 4 2 6` using
both blowup and fallback colors such that every color class of `wigdersonColoring ω₀` is
`4`-clique-free, the `4`-clique-free event has positive probability under `wigdersonMeasure 4 2 6`,
and `6 < multicolorCliqueRamsey (κ := Fin 4) (fun _ ↦ 4)`. -/
theorem exists_wigderson_four_color_nonvacuous_witness :
    ¬ (⊤ : SimpleGraph (Fin 6)).CliqueFree 4 ∧
      (∃ ω₀ : WigdersonSample 4 2 6,
        (∃ x y : Fin 6, ∃ hxy : (⊤ : SimpleGraph (Fin 6)).Adj x y,
          (wigdersonColoring ω₀).get x y hxy = Fin.castAdd 2 0) ∧
        (∃ x y : Fin 6, ∃ hxy : (⊤ : SimpleGraph (Fin 6)).Adj x y, ∃ c : Fin 2,
          (wigdersonColoring ω₀).get x y hxy = Fin.natAdd 2 c) ∧
        ∀ c : Fin 4, ((wigdersonColoring ω₀).labelGraph c).CliqueFree 4) ∧
      0 < wigdersonMeasure 4 2 6
        {ω | ∀ c : Fin 4, ((wigdersonColoring ω).labelGraph c).CliqueFree 4} ∧
      6 < multicolorCliqueRamsey (κ := Fin 4) (fun _ ↦ 4) := by
  classical
  have htop_not_cf : ¬ (⊤ : SimpleGraph (Fin 6)).CliqueFree 4 := fun hcf ↦
    hcf {0, 1, 2, 3} (by decide)
  let raw : Fin 6 → (Fin 4 → ZMod 2) :=
    ![![1, 1, 0, 0], ![0, 0, 1, 1], ![1, 0, 1, 0], ![0, 1, 0, 1], ![1, 0, 0, 1], ![0, 1, 1, 0]]
  have hraw_sum : ∀ x : Fin 6, ∑ j : Fin 4, raw x j = 0 := by decide
  let f₀ : Fin 6 → evenWeightSubmodule 4 :=
    fun x ↦ ⟨raw x, mem_evenWeightSubmodule_iff_sum_eq_zero.mpr (hraw_sum x)⟩
  let ω₀ : WigdersonSample 4 2 6 := (![f₀, fun _ ↦ 0], fun _ ↦ 0)
  have hblowup_edge :
      (wigdersonColoring ω₀).get 0 2 (by decide) = Fin.castAdd 2 (0 : Fin 2) := by
    rw [wigdersonColoring_get_eq_castAdd_iff]
    refine ⟨?_, fun j hj ↦ (Nat.not_lt_zero j.val hj).elim⟩
    change (conlonFerberGraph 4).Adj (f₀ 0) (f₀ 2)
    rw [conlonFerberGraph_adj]
    change dotProduct (raw 0) (raw 2) = 1
    decide
  have hfallback_edge :
      (wigdersonColoring ω₀).get 0 1 (by decide) = Fin.natAdd 2 (0 : Fin 2) := by
    rw [wigdersonColoring_get_eq_natAdd_iff]
    refine ⟨fun i ↦ ?_, rfl⟩
    fin_cases i
    · change ¬ (conlonFerberGraph 4).Adj (f₀ 0) (f₀ 1)
      rw [conlonFerberGraph_adj]
      change ¬ dotProduct (raw 0) (raw 1) = 1
      decide
    · change ¬ (conlonFerberGraph 4).Adj (0 : evenWeightSubmodule 4) 0
      exact fun h ↦ h.ne rfl
  have hno_wedge : ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z →
      ¬ (¬ dotProduct (raw x) (raw y) = 1 ∧ ¬ dotProduct (raw x) (raw z) = 1) := by
    decide
  have hfree : ∀ c : Fin 4, ((wigdersonColoring ω₀).labelGraph c).CliqueFree 4 := fun c ↦ by
    refine @Fin.addCases 2 2 (fun c : Fin 4 ↦ ((wigdersonColoring ω₀).labelGraph c).CliqueFree 4)
      (fun i ↦ wigdersonColoring_labelGraph_castAdd_cliqueFree (by decide) (by decide) ω₀ i)
      (fun b ↦ ?_) c
    fin_cases b
    · intro S hS
      have hcard4 : #S = 4 := hS.card_eq
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < #S)
      have hcard_er1 : #(S.erase x) = 3 := by rw [Finset.card_erase_of_mem hx, hcard4]
      obtain ⟨y, hy_er⟩ := Finset.card_pos.mp (by omega : 0 < #(S.erase x))
      have hcard_er2 : #((S.erase x).erase y) = 2 := by
        rw [Finset.card_erase_of_mem hy_er, hcard_er1]
      obtain ⟨z, hz_er⟩ := Finset.card_pos.mp (by omega : 0 < #((S.erase x).erase y))
      have hy : y ∈ S := Finset.mem_of_mem_erase hy_er
      have hxy : x ≠ y := (Finset.ne_of_mem_erase hy_er).symm
      have hz1 : z ∈ S.erase x := Finset.mem_of_mem_erase hz_er
      have hz : z ∈ S := Finset.mem_of_mem_erase hz1
      have hxz : x ≠ z := (Finset.ne_of_mem_erase hz1).symm
      have hyz : y ≠ z := (Finset.ne_of_mem_erase hz_er).symm
      have hno_xy := (wigdersonColoring_labelGraph_natAdd_adj.mp (hS.isClique hx hy hxy)).2.1 0
      have hno_xz := (wigdersonColoring_labelGraph_natAdd_adj.mp (hS.isClique hx hz hxz)).2.1 0
      change ¬ (conlonFerberGraph 4).Adj (f₀ x) (f₀ y) at hno_xy
      change ¬ (conlonFerberGraph 4).Adj (f₀ x) (f₀ z) at hno_xz
      rw [conlonFerberGraph_adj] at hno_xy hno_xz
      exact hno_wedge x y z hxy hxz hyz ⟨hno_xy, hno_xz⟩
    · intro S hS
      have hcard4 : #S = 4 := hS.card_eq
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < #S)
      have hcard_er1 : #(S.erase x) = 3 := by rw [Finset.card_erase_of_mem hx, hcard4]
      obtain ⟨y, hy_er⟩ := Finset.card_pos.mp (by omega : 0 < #(S.erase x))
      have hy : y ∈ S := Finset.mem_of_mem_erase hy_er
      have hxy : x ≠ y := (Finset.ne_of_mem_erase hy_er).symm
      have ⟨_, _, hval⟩ := wigdersonColoring_labelGraph_natAdd_adj.mp (hS.isClique hx hy hxy)
      change (0 : Fin 2) = 1 at hval
      exact absurd hval (by decide)
  have hprob_pos :
      0 < wigdersonMeasure 4 2 6
        {ω | ∀ c : Fin 4, ((wigdersonColoring ω).labelGraph c).CliqueFree 4} := by
    have hsing_pos : 0 < wigdersonMeasure 4 2 6 ({ω₀} : Set (WigdersonSample 4 2 6)) := by
      rw [← Finset.coe_singleton, wigdersonMeasure_apply_finset, Finset.card_singleton]
      exact ENNReal.div_pos (Nat.cast_ne_zero.mpr one_ne_zero) (ENNReal.natCast_ne_top _)
    exact hsing_pos.trans_le (measure_mono (Set.singleton_subset_iff.mpr hfree))
  exact ⟨htop_not_cf,
    ⟨ω₀, ⟨0, 2, by decide, hblowup_edge⟩, ⟨0, 1, by decide, 0, hfallback_edge⟩, hfree⟩,
    hprob_pos, lt_multicolorCliqueRamsey_of_wigdersonMeasure_pos hprob_pos⟩

end Papers.arxiv_2009_12020
end
