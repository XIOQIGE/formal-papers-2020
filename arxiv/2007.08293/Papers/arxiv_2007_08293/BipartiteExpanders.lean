module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Friedrich, Andreas Göbel, Martin S.
   Krejca, Marcus Pappik, "Polymer Dynamics via Cliques: New Conditions for Approximations",
   arXiv:2007.08293, https://arxiv.org/abs/2007.08293, DOI:
   https://doi.org/10.1016/j.tcs.2022.11.035. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RootedConnectedRaney
public import PaperLib.Computability.Complexity.Probabilistic
public import PaperLib.Probability.Independence.DependencyGraph
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2007_08293.Algorithmic
public import Papers.arxiv_2007_08293.Defs
public import Papers.arxiv_2007_08293.ExpanderConditions
public import Papers.arxiv_2007_08293.ExpanderPolymers

import all Papers.arxiv_2007_08293.Algorithmic
import all Papers.arxiv_2007_08293.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Pairing
import Mathlib.Probability.ProductMeasure

/-!
# FPRAS for the Hard-Core Model on Bipartite Expanders

Formalization of `thm:hc_appx` (`appendix.tex:792-868`) of *Polymer Dynamics via Cliques: New
Conditions for Approximations* (`arXiv:2007.08293`), re-exporting
`Papers.arxiv_2007_08293.ExpanderPolymers` (`hc_alpha`, `count_vertex`, `enum_vertex`) and
`Papers.arxiv_2007_08293.ExpanderConditions` (`hcCliqueCover`, `hcSizeFunction`,
`hcPolymerModel_satisfiesSPMC`, `hcPolymerModel_satisfiesCTC`), together with a concrete
non-vacuity witness on `K_{2,2}`:

1. **FPRAS (`hc_appx_of_one_le_deg`, `hc_appx`, `thm:hc_appx`)**: combines `sampling_trunc`
   (`truncApproxPartitionAlg`), `18`-trial median amplification (`med18`), `hc_alpha`, and exact
   independent-set enumeration for `ε < 4 * exp (-n)` to obtain a randomized `ε`-approximation
   running in time `(n / ε) ^ (C * log Δ)` (`2 ≤ Δ`), plus the `1 + log Δ` variant for `1 ≤ Δ`.
2. **Non-vacuity (`bipartiteExpander_witness_k22`)**: jointly verifies all hypotheses of `hc_alpha`,
   `hcPolymerModel_satisfiesSPMC`, `hcPolymerModel_satisfiesCTC`, and `hc_appx` on `K_{2,2}`.

## Main declarations

- Re-exported from `ExpanderPolymers`: `hc_alpha`, `count_vertex`, `enumRootedConnected`,
  `enum_vertex`.
- Re-exported from `ExpanderConditions`: `hcCliqueCover`, `hcSizeFunction`,
  `hcPolymerModel_satisfiesSPMC`, `hcPolymerModel_satisfiesCTC`.
- `Papers.arxiv_2007_08293.hcApproxAlg`,
  `Papers.arxiv_2007_08293.hc_appx_of_one_le_deg`,
  `Papers.arxiv_2007_08293.hc_appx`,
  `Papers.arxiv_2007_08293.bipartiteExpander_witness_k22`

## Source correspondence

- `content/appendix.tex`: lines 792–868 (`thm:hc_appx`).

## Source notes

- `thm:hc_appx` inherits the `G.edgeSet.Nonempty` repair of `lemma:hc_alpha` and states
  `O(log Δ)`, which requires `2 ≤ Δ`; `hc_appx_of_one_le_deg` supplies the `1 + log Δ` bound for
  `1 ≤ Δ`.
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Finset

namespace Papers.arxiv_2007_08293

/-! ### 1. Median Amplification, Polynomial-Time Enumeration, and FPRAS (`thm:hc_appx`) -/

section ApproxFPRAS

private lemma infinitePi_map_precomp_inj {ι κ Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {e : ι → κ} (he : Function.Injective e) :
    (Measure.infinitePi fun _ : κ ↦ μ).map (fun x i ↦ x (e i)) =
      Measure.infinitePi fun _ : ι ↦ μ := by
  classical
  refine Measure.eq_infinitePi (fun _ : ι ↦ μ) fun s t ht ↦ ?_
  have hmeas : Measurable (fun (x : κ → Ω) (i : ι) ↦ x (e i)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (e i)
  rw [Measure.map_apply hmeas (MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i)]
  let t' : κ → Set Ω := fun j ↦ if h : ∃ i, e i = j then t h.choose else Set.univ
  have ht'_eq (i : ι) : t' (e i) = t i := by
    dsimp only [t']
    split_ifs with h
    · exact congrArg t (he h.choose_spec)
    · exact absurd ⟨i, rfl⟩ h
  have hmt' : ∀ j ∈ s.image e, MeasurableSet (t' j) := fun j _ ↦ by
    dsimp only [t']
    split_ifs with h
    · exact ht h.choose
    · exact MeasurableSet.univ
  have hpre : (fun (x : κ → Ω) (i : ι) ↦ x (e i)) ⁻¹' ((s : Set ι).pi t) =
      ((s.image e : Finset κ) : Set κ).pi t' := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_image]
    constructor
    · intro hx j ⟨i, hi, hij⟩
      subst hij
      rw [ht'_eq i]
      exact hx i hi
    · intro hx i hi
      have hmem := hx (e i) ⟨i, hi, rfl⟩
      rwa [ht'_eq i] at hmem
  rw [hpre, Measure.infinitePi_pi _ hmt', Finset.prod_image (fun a _ b _ hab ↦ he hab)]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [ht'_eq i]

/-- Injective index encoding splitting the infinite random tape by side `b`, trial `t`,
clique-index/step pair `p`, and inner sample index `k`. -/
def eSide (b m : ℕ) : (ℕ × ((Fin m × ℕ) × ℕ)) → ℕ
  | ⟨t, ⟨⟨i, _⟩, j⟩, k⟩ => Nat.pair b (Nat.pair t (Nat.pair (Nat.pair i j) k))

private lemma eSide_injective (b m : ℕ) : Function.Injective (eSide b m) := by
  rintro ⟨t₁, ⟨⟨i₁, hi₁⟩, j₁⟩, k₁⟩ ⟨t₂, ⟨⟨i₂, hi₂⟩, j₂⟩, k₂⟩ h
  simp only [eSide, Nat.pair_eq_pair] at h
  rcases h with ⟨_, rfl, ⟨rfl, rfl⟩, rfl⟩
  rfl

/-- Extracts an independent sub-stream of pairs of uniform `[0, 1)` samples for side `b` from a
single infinite tape `ω`. -/
noncomputable def extractSide (b m : ℕ)
    (ω : ℕ → Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1)
    (t : ℕ) (p : Fin m × ℕ) (k : ℕ) : Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 :=
  ω (eSide b m (t, p, k))

private lemma measurable_extractSide (b m : ℕ) : Measurable (extractSide b m) :=
  measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦
    measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _

private lemma extractSide_map (b m : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ uniformIcoMeasure.prod uniformIcoMeasure)).map
        (extractSide b m) =
      Measure.infinitePi (fun _ : ℕ ↦
        Measure.infinitePi (fun _ : Fin m × ℕ ↦
          Measure.infinitePi (fun _ : ℕ ↦ uniformIcoMeasure.prod uniformIcoMeasure))) := by
  let Ω₀ := Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1
  let μ₀ : Measure Ω₀ := uniformIcoMeasure.prod uniformIcoMeasure
  let f₁ : (ℕ → Ω₀) → ((ℕ × ((Fin m × ℕ) × ℕ)) → Ω₀) := fun ω q ↦ ω (eSide b m q)
  let f₂ := ⇑(MeasurableEquiv.curry ℕ ((Fin m × ℕ) × ℕ) Ω₀)
  let f₃ : (ℕ → ((Fin m × ℕ) × ℕ → Ω₀)) → (ℕ → (Fin m × ℕ → ℕ → Ω₀)) :=
    fun x t ↦ MeasurableEquiv.curry (Fin m × ℕ) ℕ Ω₀ (x t)
  have hf₁ : Measurable f₁ := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have hf₂ : Measurable f₂ := (MeasurableEquiv.curry ℕ ((Fin m × ℕ) × ℕ) Ω₀).measurable
  have hf₃ : Measurable f₃ := measurable_pi_iff.mpr fun t ↦
    (MeasurableEquiv.curry (Fin m × ℕ) ℕ Ω₀).measurable.comp (measurable_pi_apply t)
  have hcomp : extractSide b m = f₃ ∘ (f₂ ∘ f₁) := rfl
  rw [hcomp, ← Measure.map_map hf₃ (hf₂.comp hf₁), ← Measure.map_map hf₂ hf₁,
    infinitePi_map_precomp_inj μ₀ (eSide_injective b m),
    Measure.infinitePi_map_curry (fun _ _ ↦ μ₀), Measure.infinitePi_map_pi _ (fun _ ↦
      (MeasurableEquiv.curry (Fin m × ℕ) ℕ Ω₀).measurable)]
  congr 1
  funext _
  exact Measure.infinitePi_map_curry (fun _ _ ↦ μ₀)

/-- Collection of all `9`-element subsets of `Fin 18`, used to define the lower median of `18`
real trials. -/
noncomputable def P18 : Finset (Finset (Fin 18)) :=
  (Finset.univ : Finset (Fin 18)).powersetCard 9

private lemma P18_nonempty : P18.Nonempty :=
  ⟨(Finset.univ : Finset (Fin 18)).filter (fun i ↦ i.1 < 9),
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by decide⟩⟩

/-- Lower median (`9`-th order statistic) of the first `18` values `f 0, …, f 17`. -/
noncomputable def med18 (f : ℕ → ℝ) : ℝ :=
  P18.inf' P18_nonempty fun S ↦ if h : S.Nonempty then S.sup' h (fun i ↦ f i.1) else 0

private lemma measurable_finset_sup' {Ω α : Type*} [MeasurableSpace Ω] {s : Finset α}
    (hs : s.Nonempty) {f : α → Ω → ℝ} (hf : ∀ a ∈ s, Measurable (f a)) :
    Measurable fun ω ↦ s.sup' hs (fun a ↦ f a ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s _ ih =>
    by_cases hsne : s.Nonempty
    · simp_rw [Finset.sup'_insert hsne]
      exact (hf a (Finset.mem_insert_self a s)).sup
        (ih hsne fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
    · have hse : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hsne
      subst hse
      simpa using hf a (Finset.mem_singleton_self a)

private lemma measurable_finset_inf' {Ω α : Type*} [MeasurableSpace Ω] {s : Finset α}
    (hs : s.Nonempty) {f : α → Ω → ℝ} (hf : ∀ a ∈ s, Measurable (f a)) :
    Measurable fun ω ↦ s.inf' hs (fun a ↦ f a ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s _ ih =>
    by_cases hsne : s.Nonempty
    · simp_rw [Finset.inf'_insert hsne]
      exact (hf a (Finset.mem_insert_self a s)).inf
        (ih hsne fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
    · have hse : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hsne
      subst hse
      simpa using hf a (Finset.mem_singleton_self a)

private lemma measurable_med18 {Ω : Type*} [MeasurableSpace Ω] {g : ℕ → Ω → ℝ}
    (hg : ∀ t < 18, Measurable (g t)) :
    Measurable fun ω ↦ med18 (fun t ↦ g t ω) := by
  refine measurable_finset_inf' P18_nonempty fun S hS ↦ ?_
  have hS9 : S.card = 9 := (Finset.mem_powersetCard.mp hS).2
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  simp only [hSne, ↓reduceDIte]
  exact measurable_finset_sup' hSne fun i _ ↦ hg i.1 i.2

private lemma med18_mem_Icc_of_bad_card_lt {x : ℕ → ℝ} {a b : ℝ}
    (hbad : ((Finset.univ : Finset (Fin 18)).filter (fun i ↦ ¬ (a ≤ x i.1 ∧ x i.1 ≤ b))).card <
      9) :
    a ≤ med18 x ∧ med18 x ≤ b := by
  set bad := (Finset.univ : Finset (Fin 18)).filter (fun i ↦ ¬ (a ≤ x i.1 ∧ x i.1 ≤ b))
  set good := (Finset.univ : Finset (Fin 18)).filter (fun i ↦ a ≤ x i.1 ∧ x i.1 ≤ b)
  have hbad_lt : bad.card < 9 := hbad
  have hsum : good.card + bad.card = 18 := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 18)))
      (p := fun i ↦ a ≤ x i.1 ∧ x i.1 ≤ b)
    simpa [good, bad] using h
  have hgood9 : 9 ≤ good.card := by omega
  refine ⟨Finset.le_inf' P18_nonempty _ fun S hS ↦ ?_, ?_⟩
  · have hS9 : S.card = 9 := (Finset.mem_powersetCard.mp hS).2
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    simp only [hSne, ↓reduceDIte]
    have hnot : ¬ S ⊆ bad := fun hsub ↦ by
      have := Finset.card_le_card hsub
      omega
    obtain ⟨i, hiS, hibad⟩ := Finset.not_subset.mp hnot
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hibad
    exact hibad.1.trans (Finset.le_sup' (fun j : Fin 18 ↦ x j.1) hiS)
  · obtain ⟨S₀, hS₀_sub, hS₀_card⟩ := Finset.exists_subset_card_eq hgood9
    have hS₀_mem : S₀ ∈ P18 := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS₀_card⟩
    have hS₀_ne : S₀.Nonempty := Finset.card_pos.mp (by omega)
    refine (Finset.inf'_le (fun S : Finset (Fin 18) ↦
      if h : S.Nonempty then S.sup' h (fun i ↦ x i.1) else 0) hS₀_mem).trans ?_
    simp only [hS₀_ne, ↓reduceDIte]
    exact Finset.sup'_le hS₀_ne (fun i : Fin 18 ↦ x i.1) fun i hi ↦
      (Finset.mem_filter.mp (hS₀_sub hi)).2.2

private lemma exp_neg_nine_div_four_le_one_div_eight : Real.exp (-9 / 4 : ℝ) ≤ 1 / 8 := by
  have hexp1 : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hpow : (8 : ℝ) ^ 4 ≤ (Real.exp (9 / 4 : ℝ)) ^ 4 := by
    calc (8 : ℝ) ^ 4 ≤ (2.71 : ℝ) ^ 9 := by norm_num
      _ ≤ (Real.exp 1) ^ 9 := pow_le_pow_left₀ (by norm_num) hexp1.le 9
      _ = Real.exp 9 := by rw [← Real.exp_nat_mul]; norm_num
      _ = (Real.exp (9 / 4 : ℝ)) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  have h8 : (8 : ℝ) ≤ Real.exp (9 / 4 : ℝ) :=
    (pow_le_pow_iff_left₀ (by norm_num) (Real.exp_pos _).le (by norm_num : 4 ≠ 0)).mp hpow
  rw [show (-9 / 4 : ℝ) = -(9 / 4 : ℝ) by ring, Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) h8

private lemma med18_error_le_one_div_eight {ΩStep : Type*} [MeasurableSpace ΩStep]
    (μStep : Measure ΩStep) [IsProbabilityMeasure μStep] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {proj : Ω → ℕ → ΩStep}
    (hproj_meas : Measurable proj)
    (hproj_map : μ.map proj = Measure.infinitePi fun _ : ℕ ↦ μStep)
    {out : ΩStep → ℝ} (hout_meas : Measurable out) {a b : ℝ}
    (hprob : μStep {x | ¬ (a ≤ out x ∧ out x ≤ b)} ≤ ENNReal.ofReal (1 / 4)) :
    μ {ω | ¬ (a ≤ med18 (fun t ↦ out (proj ω t)) ∧ med18 (fun t ↦ out (proj ω t)) ≤ b)} ≤
      ENNReal.ofReal (1 / 8) := by
  classical
  let S : Set ΩStep := {x | ¬ (a ≤ out x ∧ out x ≤ b)}
  have hS_meas : MeasurableSet S :=
    ((measurableSet_Ici.preimage hout_meas).inter (measurableSet_Iic.preimage hout_meas)).compl
  have hchern := Computability.measure_infinitePi_binomial_ge_le μStep hS_meas
    (δ := 1 / 4) (by norm_num) (by norm_num) hprob (m := 9) (by norm_num)
  have hchern8 :
      Measure.infinitePi (fun _ : ℕ ↦ μStep)
          {x : ℕ → ΩStep | 9 ≤ ((Finset.range 18).filter (fun t ↦ x t ∈ S)).card} ≤
        ENNReal.ofReal (1 / 8) := by
    refine hchern.trans (ENNReal.ofReal_le_ofReal ?_)
    have heq : -(1 - 2 * (1 / 4 : ℝ)) ^ 2 * ((9 : ℕ) : ℝ) = (-9 / 4 : ℝ) := by norm_num
    rw [heq]
    exact exp_neg_nine_div_four_le_one_div_eight
  let B : Set (ℕ → ΩStep) :=
    {x : ℕ → ΩStep | 9 ≤ ((Finset.range 18).filter (fun t ↦ x t ∈ S)).card}
  have hB_meas : MeasurableSet B := by
    have hcard : Measurable fun x : ℕ → ΩStep ↦
        ((Finset.range 18).filter (fun t ↦ x t ∈ S)).card := by
      have heq : (fun x : ℕ → ΩStep ↦ ((Finset.range 18).filter (fun t ↦ x t ∈ S)).card) =
          fun x ↦ ∑ t ∈ Finset.range 18, if x t ∈ S then (1 : ℕ) else 0 := by
        ext x
        simp [Finset.sum_boole]
      rw [heq]
      exact Finset.measurable_sum _ fun t _ ↦
        Measurable.ite ((measurable_pi_apply t) hS_meas) measurable_const measurable_const
    exact hcard (measurableSet_Ici (a := 9))
  have hsub :
      {ω | ¬ (a ≤ med18 (fun t ↦ out (proj ω t)) ∧ med18 (fun t ↦ out (proj ω t)) ≤ b)} ⊆
        proj ⁻¹' B := by
    intro ω hω
    change 9 ≤ ((Finset.range 18).filter (fun t ↦ proj ω t ∈ S)).card
    by_contra hlt
    have hlt9 : ((Finset.range 18).filter (fun t ↦ proj ω t ∈ S)).card < 9 := not_le.mp hlt
    have hfin : ((Finset.univ : Finset (Fin 18)).filter
        (fun i ↦ ¬ (a ≤ out (proj ω i.1) ∧ out (proj ω i.1) ≤ b))).card =
        ((Finset.range 18).filter (fun t ↦ proj ω t ∈ S)).card := by
      refine Finset.card_bij (fun i _ ↦ i.1) ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.2, (Finset.mem_filter.mp hi).2⟩
      · intro i₁ _ i₂ _ h
        exact Fin.ext h
      · intro t ht
        have hmem := Finset.mem_filter.mp ht
        exact ⟨⟨t, Finset.mem_range.mp hmem.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem.2⟩, rfl⟩
    exact hω (med18_mem_Icc_of_bad_card_lt (hfin ▸ hlt9))
  calc μ {ω | ¬ (a ≤ med18 (fun t ↦ out (proj ω t)) ∧
          med18 (fun t ↦ out (proj ω t)) ≤ b)}
      ≤ μ (proj ⁻¹' B) := measure_mono hsub
    _ = (μ.map proj) B := (Measure.map_apply hproj_meas hB_meas).symm
    _ = Measure.infinitePi (fun _ : ℕ ↦ μStep) B := by rw [hproj_map]
    _ ≤ ENNReal.ofReal (1 / 8) := hchern8

/-- Converts a vertex subset `W` to a hard-core polymer on `side` when it satisfies the polymer
predicates, falling back to a default polymer otherwise. -/
noncomputable def toHcPolymer {V : Type*} [Fintype V]
    (G : SimpleGraph V) (side : Finset V) (hs : 2 ≤ side.card) (W : Finset V) :
    hcPolymer G side := by
  classical
  exact if h : W.Nonempty ∧ W ⊆ side ∧ (W.card : ℝ) ≤ (side.card : ℝ) / 2 ∧
      ((G.graphPower 2).induce (W : Set V)).Connected
    then ⟨W, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
    else (nonempty_hcPolymer_of_two_le_card G hs).some

/-- Enumerates the truncated hard-core polymers of size at most `k` containing the `i`-th vertex
of `side`, via rooted connected subgraphs of `G²`. -/
noncomputable def hcEnumClique {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (side : Finset V) (hs : 2 ≤ side.card)
    (Δ : ℕ) (i : Fin side.card) (k : ℝ) : Finset (hcPolymer G side) := by
  classical
  let u : V := (side.equivFin.symm i).1
  exact ((enumRootedConnected (G.graphPower 2) u (Δ ^ 2) (Nat.floor k)).image
    (toHcPolymer G side hs)).filter fun γ ↦ u ∈ γ.val ∧ (γ.val.card : ℝ) ≤ k

/-- Correctness of `hcEnumClique`: it enumerates exactly the truncated `i`-th clique of
`hcCliqueCover G side hs hlam_pos` at threshold `k`. -/
lemma mem_hcEnumClique_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (side : Finset V) (hs : 2 ≤ side.card)
    {lam : ℝ} (hlam_pos : 0 < lam) {Δ : ℕ} (hdeg : ∀ v, G.degree v ≤ Δ)
    (i : Fin side.card) (k : ℝ) (γ : hcPolymer G side) :
    γ ∈ hcEnumClique G side hs Δ i k ↔
      γ ∈ truncSet (hcSizeFunction G side) ((hcCliqueCover G side hs hlam_pos).clique i) k := by
  classical
  let u : V := (side.equivFin.symm i).1
  rw [mem_truncSet_iff, mem_hcCliqueCover_clique, hcSizeFunction_apply]
  change γ ∈ ((enumRootedConnected (G.graphPower 2) u (Δ ^ 2) (Nat.floor k)).image
    (toHcPolymer G side hs)).filter (fun γ ↦ u ∈ γ.val ∧ (γ.val.card : ℝ) ≤ k) ↔
    u ∈ γ.val ∧ (γ.val.card : ℝ) ≤ k
  rw [Finset.mem_filter]
  refine ⟨fun h ↦ h.2, fun ⟨hu, hcard⟩ ↦ ⟨Finset.mem_image.mpr ⟨γ.val, ?_, ?_⟩, hu, hcard⟩⟩
  · have hdeg2 : ∀ v, (G.graphPower 2).degree v ≤ Δ ^ 2 := degree_graphPower_two_le hdeg
    rw [mem_enumRootedConnected_iff u (fun v ↦ by convert hdeg2 v)]
    exact ⟨hu, Finset.card_pos.mpr γ.nonempty, Nat.le_floor hcard, γ.connected⟩
  · have hcond : γ.val.Nonempty ∧ γ.val ⊆ side ∧ (γ.val.card : ℝ) ≤ (side.card : ℝ) / 2 ∧
        ((G.graphPower 2).induce (γ.val : Set V)).Connected :=
      ⟨γ.nonempty, γ.subset, γ.small, γ.connected⟩
    dsimp only [toHcPolymer]
    split_ifs <;> [rfl; contradiction]

/-- Step-count budget for enumerating truncated hard-core polymers of size at most `k` on an
`n`-vertex graph of maximum degree at most `Δ`. -/
noncomputable def hcEnumTime (n Δ : ℕ) (k : ℝ) : ℕ :=
  enumRootedConnectedRuntime (Δ ^ 2) (Nat.floor k) * (n + 1) + 1

private lemma nat_le_pow_of_le_two_pow {a b : ℕ} {Y : ℝ} (hY : 2 ≤ Y) (h2 : b ≤ 2 ^ a) :
    (b : ℝ) ≤ Y ^ a :=
  (by exact_mod_cast h2 : (b : ℝ) ≤ (2 : ℝ) ^ a).trans (pow_le_pow_left₀ (by norm_num) hY a)

private lemma hcEnumTime_le {n m Δ : ℕ} {ε : ℝ} (hn : 2 ≤ n) (hm2 : 2 ≤ m) (hmn : m ≤ n)
    (hΔ : 1 ≤ Δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let Y : ℝ := (n : ℝ) / ε
    let L : ℝ := 1 + Real.log (Δ : ℝ)
    (hcEnumTime n Δ (5 * Real.log (2 * 1 * (m : ℝ) / (ε / 4))) : ℝ) ≤ Y ^ (363 * L) := by
  intro Y L
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hmn_real : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  have hinv_ge : 1 ≤ 1 / ε := (one_le_div hε0).mpr hε1
  have hY2 : 2 ≤ Y := by
    calc (2 : ℝ) ≤ (n : ℝ) * 1 := by linarith
      _ ≤ (n : ℝ) * (1 / ε) := mul_le_mul_of_nonneg_left hinv_ge (by positivity)
      _ = Y := by rw [mul_one_div]
  have hY_pos : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hlogΔ_nn : 0 ≤ Real.log (Δ : ℝ) := Real.log_nonneg (by exact_mod_cast hΔ)
  have hL1 : 1 ≤ L := by dsimp only [L]; linarith
  have harg_ge1 : 1 ≤ 2 * 1 * (m : ℝ) / (ε / 4) := by
    rw [one_le_div (by positivity)]
    nlinarith
  have harg_le : 2 * 1 * (m : ℝ) / (ε / 4) ≤ Y ^ 4 := by
    have h8 : (8 : ℝ) ≤ Y ^ 3 := nat_le_pow_of_le_two_pow hY2 (by norm_num)
    calc 2 * 1 * (m : ℝ) / (ε / 4) = 8 * ((m : ℝ) / ε) := by ring
      _ ≤ Y ^ 3 * Y := mul_le_mul h8 (div_le_div_of_nonneg_right hmn_real hε0.le)
          (by positivity) (by positivity)
      _ = Y ^ 4 := by ring
  have hk_le : 5 * Real.log (2 * 1 * (m : ℝ) / (ε / 4)) ≤ 20 * Real.log Y := by
    calc 5 * Real.log (2 * 1 * (m : ℝ) / (ε / 4))
        ≤ 5 * Real.log (Y ^ 4) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) harg_le) (by norm_num)
      _ = 20 * Real.log Y := by rw [Real.log_pow]; ring
  have hk_nn : 0 ≤ 5 * Real.log (2 * 1 * (m : ℝ) / (ε / 4)) :=
    mul_nonneg (by norm_num) (Real.log_nonneg harg_ge1)
  have hfloor_le : (Nat.floor (5 * Real.log (2 * 1 * (m : ℝ) / (ε / 4))) : ℝ) ≤ 20 * Real.log Y :=
    (Nat.floor_le hk_nn).trans hk_le
  have hΔ2 : 1 ≤ Δ ^ 2 := Nat.one_le_pow 2 Δ hΔ
  have hrt := enumRootedConnectedRuntime_le_exp_one_add_log hΔ2
    (k := Nat.floor (5 * Real.log (2 * 1 * (m : ℝ) / (ε / 4))))
  have hlogΔ2 : 1 + Real.log ((Δ ^ 2 : ℕ) : ℝ) ≤ 2 * L := by
    push_cast
    rw [Real.log_pow]
    norm_cast
    dsimp only [L]
    linarith
  have hexp_le :
      Real.exp (9 * (Nat.floor (5 * Real.log (2 * 1 * (m : ℝ) / (ε / 4))) : ℝ) *
          (1 + Real.log ((Δ ^ 2 : ℕ) : ℝ))) ≤
        Y ^ (360 * L) := by
    have hmul :
        9 * (Nat.floor (5 * Real.log (2 * 1 * (m : ℝ) / (ε / 4))) : ℝ) *
            (1 + Real.log ((Δ ^ 2 : ℕ) : ℝ)) ≤
          Real.log Y * (360 * L) := by
      have hlogY_nn : 0 ≤ Real.log Y := Real.log_nonneg hY1
      calc 9 * (Nat.floor (5 * Real.log (2 * 1 * (m : ℝ) / (ε / 4))) : ℝ) *
              (1 + Real.log ((Δ ^ 2 : ℕ) : ℝ))
          ≤ 9 * (20 * Real.log Y) * (2 * L) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hfloor_le (by norm_num)) hlogΔ2
              (by positivity) (by positivity)
        _ = Real.log Y * (360 * L) := by ring
    rw [Real.rpow_def_of_pos hY_pos]
    exact Real.exp_le_exp.mpr hmul
  have hn1_le : (n : ℝ) + 1 ≤ Y ^ 2 := by
    have hnY : (n : ℝ) ≤ Y := by
      calc (n : ℝ) = (n : ℝ) * 1 := (mul_one _).symm
        _ ≤ (n : ℝ) * (1 / ε) := mul_le_mul_of_nonneg_left hinv_ge (by positivity)
        _ = Y := by rw [mul_one_div]
    nlinarith
  have hpow_ge1 : 1 ≤ Y ^ (360 * L) := Real.one_le_rpow hY1 (by positivity)
  have hrt_le : (enumRootedConnectedRuntime (Δ ^ 2)
      (Nat.floor (5 * Real.log (2 * 1 * (m : ℝ) / (ε / 4)))) : ℝ) ≤ Y ^ (360 * L) :=
    hrt.trans hexp_le
  have hsum_le :
      (hcEnumTime n Δ (5 * Real.log (2 * 1 * (m : ℝ) / (ε / 4))) : ℝ) ≤
        2 * (Y ^ (360 * L) * Y ^ 2) := by
    dsimp only [hcEnumTime]
    push_cast
    have hmul : (enumRootedConnectedRuntime (Δ ^ 2)
        (Nat.floor (5 * Real.log (2 * 1 * (m : ℝ) / (ε / 4)))) : ℝ) * ((n : ℝ) + 1) ≤
        Y ^ (360 * L) * Y ^ 2 :=
      mul_le_mul hrt_le hn1_le (by positivity) (by positivity)
    have hprod_ge1 : 1 ≤ Y ^ (360 * L) * Y ^ 2 := by nlinarith [one_le_pow₀ hY1 (n := 2)]
    linarith
  refine hsum_le.trans ?_
  calc 2 * (Y ^ (360 * L) * Y ^ 2)
      ≤ Y * (Y ^ (360 * L) * Y ^ 2) :=
        mul_le_mul_of_nonneg_right hY2 (by positivity)
    _ = Y ^ (360 * L) * Y ^ ((3 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast Y 3]; ring
    _ = Y ^ (360 * L + 3) := by
        rw [← Real.rpow_add hY_pos]; norm_num
    _ ≤ Y ^ (363 * L) := Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)

/-- Truncated polymer-dynamics partition-function approximation algorithm on one bipartition side
`side` with `2 ≤ side.card`. -/
noncomputable def hcSideAlg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (side : Finset V) (hs : 2 ≤ side.card)
    {lam : ℝ} (hlam_pos : 0 < lam) {Δ : ℕ} (hdeg : ∀ v, G.degree v ≤ Δ) :
    Computability.ProbAlg {ε : ℝ // 0 < ε ∧ ε ≤ 1}
      ((Fin side.card × ℕ) → (ℕ → Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1)) ℝ :=
  let n := Fintype.card V
  let P := hcPolymerModel G side hs hlam_pos
  let Λ := hcCliqueCover G side hs hlam_pos
  let ops := uniformIcoPolymerOracleAlg P Λ ((n + 1) ^ 2) ⟨Polynomial.C ((n + 1) ^ 2), by simp⟩
  truncApproxPartitionAlg P Λ ops (hcSizeFunction G side) (fun y ↦ 5 * Real.log y) 1
    (hcEnumClique G side hs Δ) (mem_hcEnumClique_iff G side hs hlam_pos hdeg)
    (hcEnumTime n Δ) 2 side.card

private lemma hcSideAlg_out_meas {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (side : Finset V) (hs : 2 ≤ side.card)
    {lam : ℝ} (hlam_pos : 0 < lam) {Δ : ℕ} (hdeg : ∀ v, G.degree v ≤ Δ)
    (ε : {ε : ℝ // 0 < ε ∧ ε ≤ 1}) :
    Measurable ((hcSideAlg G side hs hlam_pos hdeg).out ε) := by
  dsimp only [hcSideAlg]
  exact measurable_truncApproxPartitionAlg_out _ _ _ _ _ _ _ _ _ _ _ ε

private lemma hcSideAlg_time_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (side : Finset V) (hs : 2 ≤ side.card)
    {lam : ℝ} (hlam_pos : 0 < lam) {Δ : ℕ} (hdeg : ∀ v, G.degree v ≤ Δ)
    (ε : {ε : ℝ // 0 < ε ∧ ε ≤ 1})
    (ω : (Fin side.card × ℕ) → (ℕ → Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1)) :
    (hcSideAlg G side hs hlam_pos hdeg).time ε ω =
      let n := Fintype.card V
      let k : ℝ := 5 * Real.log (2 * 1 * (side.card : ℝ) / ε.1)
      let s0 := Nat.ceil (1 + 125 * max (1 : ℝ) 2 * (side.card : ℝ) / (ε.1 / 2) ^ 2)
      let t0 := cliqueDynamicsStepCount side.card (max (1 : ℝ) 2) side.card
        ((ε.1 / 2) / (5 * max (1 : ℝ) 2 * (side.card : ℝ)))
      let enumT := hcEnumTime n Δ k
      let primT := (n + 1) ^ 2
      let stepT : ℕ := enumT + (1 + enumT) * primT + (side.card + 3) * primT
      side.card * s0 * (t0 * stepT + (side.card + 2) * primT) + 1 := by rfl

private lemma hcSideAlg_time_core_le {m n : ℕ} {ε L : ℝ}
    (hn2 : 2 ≤ n) (hm2 : 2 ≤ m) (hmn : m ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hL1 : 1 ≤ L)
    {enumT primT : ℕ}
    (henum : (enumT : ℝ) ≤ ((n : ℝ) / ε) ^ (363 * L))
    (hprim : (primT : ℝ) ≤ ((n : ℝ) / ε) ^ 4) :
    let Y : ℝ := (n : ℝ) / ε
    let ε4 : ℝ := ε / 4
    let s0 := Nat.ceil (1 + 125 * max (1 : ℝ) 2 * (m : ℝ) / (ε4 / 2) ^ 2)
    let t0 := cliqueDynamicsStepCount m (max (1 : ℝ) 2) m
      ((ε4 / 2) / (5 * max (1 : ℝ) 2 * (m : ℝ)))
    let stepT : ℕ := enumT + (1 + enumT) * primT + (m + 3) * primT
    ((m * s0 * (t0 * stepT + (m + 2) * primT) + 1 : ℕ) : ℝ) ≤ Y ^ (421 * L) := by
  intro Y ε4 s0 t0 stepT
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hmn_real : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  have hinv_ge : 1 ≤ 1 / ε := (one_le_div hε0).mpr hε1
  have hY2 : 2 ≤ Y := by
    calc (2 : ℝ) ≤ (n : ℝ) * 1 := by linarith
      _ ≤ (n : ℝ) * (1 / ε) := mul_le_mul_of_nonneg_left hinv_ge (by positivity)
      _ = Y := by rw [mul_one_div]
  have hY_pos : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hm_le_Y : (m : ℝ) ≤ Y := by
    calc (m : ℝ) ≤ (n : ℝ) := hmn_real
      _ ≤ (n : ℝ) * (1 / ε) := by nlinarith
      _ = Y := by rw [mul_one_div]
  have hinv_le_Y : 1 / ε ≤ Y := by
    calc 1 / ε = 1 * (1 / ε) := (one_mul _).symm
      _ ≤ (n : ℝ) * (1 / ε) := by gcongr; linarith
      _ = Y := by rw [mul_one_div]
  have hs0_le : (s0 : ℝ) ≤ Y ^ 17 := by
    have harg : 1 + 125 * max (1 : ℝ) 2 * (m : ℝ) / (ε4 / 2) ^ 2 ≤ 16001 * Y ^ 3 := by
      have hmax2 : max (1 : ℝ) 2 = 2 := by norm_num
      have hdiv : 125 * 2 * (m : ℝ) / (ε4 / 2) ^ 2 = 16000 * ((m : ℝ) * (1 / ε) ^ 2) := by
        dsimp only [ε4]; ring
      rw [hmax2, hdiv]
      have hY3 : 1 ≤ Y ^ 3 := one_le_pow₀ hY1
      have hprod : (m : ℝ) * (1 / ε) ^ 2 ≤ Y ^ 3 := by
        calc (m : ℝ) * (1 / ε) ^ 2 ≤ Y * Y ^ 2 := by gcongr
          _ = Y ^ 3 := by ring
      nlinarith
    have hceil := (Nat.ceil_lt_add_one (by positivity :
      0 ≤ 1 + 125 * max (1 : ℝ) 2 * (m : ℝ) / (ε4 / 2) ^ 2)).le
    have h16002 : (16002 : ℝ) ≤ Y ^ 14 := nat_le_pow_of_le_two_pow hY2 (by norm_num)
    have hY3 : 1 ≤ Y ^ 3 := one_le_pow₀ hY1
    calc (s0 : ℝ) ≤ 1 + 125 * max (1 : ℝ) 2 * (m : ℝ) / (ε4 / 2) ^ 2 + 1 := hceil
      _ ≤ 16002 * Y ^ 3 := by linarith
      _ ≤ Y ^ 14 * Y ^ 3 := by gcongr
      _ = Y ^ 17 := by ring
  have ht0_le : (t0 : ℝ) ≤ Y ^ 29 := by
    have hmax2 : max (1 : ℝ) (max (1 : ℝ) 2) = 2 := by norm_num
    have hceil2 : Nat.ceil (max (1 : ℝ) (max (1 : ℝ) 2)) = 2 := by
      rw [hmax2]; exact Nat.ceil_natCast 2
    have ht0_eq : (t0 : ℝ) =
        54 * (m : ℝ) ^ 3 * (2 * (m : ℝ) ^ 2 * 4 + 2 * (m : ℝ) + 2) ^ 2 *
          (Nat.ceil (1 / ((ε4 / 2) / (5 * max (1 : ℝ) 2 * (m : ℝ)))) : ℝ) := by
      dsimp only [t0]
      rw [cliqueDynamicsStepCount_def, hceil2]
      push_cast
      ring
    have hceil_eps :
        (Nat.ceil (1 / ((ε4 / 2) / (5 * max (1 : ℝ) 2 * (m : ℝ)))) : ℝ) ≤ 81 * Y ^ 2 := by
      have harg_nn : 0 ≤ 1 / ((ε4 / 2) / (5 * max (1 : ℝ) 2 * (m : ℝ))) := by positivity
      have harg_eq : 1 / ((ε4 / 2) / (5 * max (1 : ℝ) 2 * (m : ℝ))) = 80 * ((m : ℝ) * (1 / ε)) := by
        rw [show max (1 : ℝ) 2 = 2 by norm_num]
        dsimp only [ε4]
        field_simp
        ring
      have hY2_ge1 : 1 ≤ Y ^ 2 := one_le_pow₀ hY1
      have hprod : (m : ℝ) * (1 / ε) ≤ Y ^ 2 := by
        calc (m : ℝ) * (1 / ε) ≤ Y * Y := by gcongr
          _ = Y ^ 2 := by ring
      calc (Nat.ceil (1 / ((ε4 / 2) / (5 * max (1 : ℝ) 2 * (m : ℝ)))) : ℝ)
          ≤ 1 / ((ε4 / 2) / (5 * max (1 : ℝ) 2 * (m : ℝ))) + 1 := (Nat.ceil_lt_add_one harg_nn).le
        _ ≤ 80 * Y ^ 2 + 1 := by rw [harg_eq]; nlinarith
        _ ≤ 81 * Y ^ 2 := by linarith
    have hmid : (2 * (m : ℝ) ^ 2 * 4 + 2 * (m : ℝ) + 2 : ℝ) ≤ 12 * Y ^ 2 := by
      have hm_sq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
      have h1_sq : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
      calc (2 * (m : ℝ) ^ 2 * 4 + 2 * (m : ℝ) + 2 : ℝ) ≤ 12 * (m : ℝ) ^ 2 := by linarith
        _ ≤ 12 * Y ^ 2 := by gcongr
    have h629856 : (629856 : ℝ) ≤ Y ^ 20 := nat_le_pow_of_le_two_pow hY2 (by norm_num)
    rw [ht0_eq]
    calc 54 * (m : ℝ) ^ 3 * (2 * (m : ℝ) ^ 2 * 4 + 2 * (m : ℝ) + 2) ^ 2 *
          (Nat.ceil (1 / ((ε4 / 2) / (5 * max (1 : ℝ) 2 * (m : ℝ)))) : ℝ)
        ≤ 54 * Y ^ 3 * (12 * Y ^ 2) ^ 2 * (81 * Y ^ 2) := by gcongr
      _ = 629856 * Y ^ 9 := by ring
      _ ≤ Y ^ 20 * Y ^ 9 := by gcongr
      _ = Y ^ 29 := by ring
  have hm3_le : (m : ℝ) + 3 ≤ Y ^ 3 := by
    have h4 : (4 : ℝ) ≤ Y ^ 2 := nat_le_pow_of_le_two_pow hY2 (by norm_num)
    calc (m : ℝ) + 3 ≤ 4 * Y := by linarith
      _ ≤ Y ^ 2 * Y := by gcongr
      _ = Y ^ 3 := by ring
  have hm2_le : (m : ℝ) + 2 ≤ Y ^ 2 := by nlinarith
  have hY363_ge1 : 1 ≤ Y ^ (363 * L) := Real.one_le_rpow hY1 (by positivity)
  have hstep_le : (stepT : ℝ) ≤ Y ^ (372 * L) := by
    dsimp only [stepT]
    push_cast
    have h7 : 1 ≤ Y ^ 7 := one_le_pow₀ hY1
    have h4_7 : Y ^ 4 ≤ Y ^ 7 := pow_le_pow_right₀ hY1 (by norm_num)
    have h1 : (enumT : ℝ) ≤ Y ^ (363 * L) * Y ^ 7 := by nlinarith
    have h2 : (1 + (enumT : ℝ)) * (primT : ℝ) ≤ 2 * (Y ^ (363 * L) * Y ^ 7) := by
      calc (1 + (enumT : ℝ)) * (primT : ℝ) ≤ (2 * Y ^ (363 * L)) * Y ^ 4 := by gcongr; linarith
        _ ≤ (2 * Y ^ (363 * L)) * Y ^ 7 := by gcongr
        _ = 2 * (Y ^ (363 * L) * Y ^ 7) := by ring
    have h3 : ((m : ℝ) + 3) * (primT : ℝ) ≤ Y ^ (363 * L) * Y ^ 7 := by
      calc ((m : ℝ) + 3) * (primT : ℝ) ≤ Y ^ 3 * Y ^ 4 := by gcongr
        _ = 1 * Y ^ 7 := by ring
        _ ≤ Y ^ (363 * L) * Y ^ 7 := by gcongr
    have h4_Y2 : (4 : ℝ) ≤ Y ^ 2 := nat_le_pow_of_le_two_pow hY2 (by norm_num)
    have h4_sum : 4 * (Y ^ (363 * L) * Y ^ 7) ≤ Y ^ (372 * L) := by
      calc 4 * (Y ^ (363 * L) * Y ^ 7) ≤ Y ^ 2 * (Y ^ (363 * L) * Y ^ 7) := by gcongr
        _ = Y ^ (363 * L) * (Y ^ ((2 : ℕ) : ℝ) * Y ^ ((7 : ℕ) : ℝ)) := by
            rw [Real.rpow_natCast Y 2, Real.rpow_natCast Y 7]; ring
        _ = Y ^ (363 * L + 9) := by
            rw [← Real.rpow_add hY_pos, ← Real.rpow_add hY_pos]; norm_num
        _ ≤ Y ^ (372 * L) := Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
    linarith
  have hY372_ge1 : 1 ≤ Y ^ (372 * L) := Real.one_le_rpow hY1 (by positivity)
  have hY29_ge1 : 1 ≤ Y ^ 29 := one_le_pow₀ hY1
  have hbody_le : (t0 : ℝ) * (stepT : ℝ) + ((m : ℝ) + 2) * (primT : ℝ) ≤
      2 * (Y ^ 29 * Y ^ (372 * L)) := by
    have ht_step : (t0 : ℝ) * (stepT : ℝ) ≤ Y ^ 29 * Y ^ (372 * L) := by gcongr
    have hm2_p : ((m : ℝ) + 2) * (primT : ℝ) ≤ Y ^ 29 * Y ^ (372 * L) := by
      have h6_29 : Y ^ 6 ≤ Y ^ 29 := pow_le_pow_right₀ hY1 (by norm_num)
      calc ((m : ℝ) + 2) * (primT : ℝ) ≤ Y ^ 2 * Y ^ 4 := by gcongr
        _ = Y ^ 6 * 1 := by ring
        _ ≤ Y ^ 29 * Y ^ (372 * L) := by gcongr
    linarith
  have hY47_ge1 : 1 ≤ Y ^ 47 := one_le_pow₀ hY1
  have hprod_ge1 : 1 ≤ 2 * (Y ^ 47 * Y ^ (372 * L)) := by nlinarith
  have h4_Y2 : (4 : ℝ) ≤ Y ^ 2 := nat_le_pow_of_le_two_pow hY2 (by norm_num)
  push_cast
  calc (m : ℝ) * (s0 : ℝ) * ((t0 : ℝ) * (stepT : ℝ) + ((m : ℝ) + 2) * (primT : ℝ)) + 1
      ≤ Y * Y ^ 17 * (2 * (Y ^ 29 * Y ^ (372 * L))) + 1 := by gcongr
    _ = 2 * (Y ^ 47 * Y ^ (372 * L)) + 1 := by ring
    _ ≤ 4 * (Y ^ 47 * Y ^ (372 * L)) := by linarith
    _ ≤ Y ^ 2 * (Y ^ 47 * Y ^ (372 * L)) := by gcongr
    _ = Y ^ (372 * L) * Y ^ ((49 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast Y 49]; ring
    _ = Y ^ (372 * L + 49) := by
        rw [← Real.rpow_add hY_pos]; norm_num
    _ ≤ Y ^ (421 * L) := Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)

private lemma hcSideAlg_time_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (side : Finset V) (hs : 2 ≤ side.card)
    {lam : ℝ} (hlam_pos : 0 < lam) {Δ : ℕ} (hΔ : 1 ≤ Δ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (hn2 : 2 ≤ Fintype.card V) (ε : {ε : ℝ // 0 < ε ∧ ε ≤ 1})
    (ω : (Fin side.card × ℕ) → (ℕ → Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1)) :
    let n : ℕ := Fintype.card V
    let ε4 : {δ : ℝ // 0 < δ ∧ δ ≤ 1} := ⟨ε.1 / 4, div_pos ε.2.1 (by norm_num),
      by linarith [ε.2.2]⟩
    let Y : ℝ := (n : ℝ) / ε.1
    let L : ℝ := 1 + Real.log (Δ : ℝ)
    ((hcSideAlg G side hs hlam_pos hdeg).time ε4 ω : ℝ) ≤ Y ^ (421 * L) := by
  intro n ε4 Y L
  rw [hcSideAlg_time_eq]
  have hmn : side.card ≤ n := Finset.card_le_univ side
  have hlogΔ_nn : 0 ≤ Real.log (Δ : ℝ) := Real.log_nonneg (by exact_mod_cast hΔ)
  have hL1 : 1 ≤ L := by dsimp only [L]; linarith
  have henum_le :
      (hcEnumTime n Δ (5 * Real.log (2 * 1 * (side.card : ℝ) / ε4.1)) : ℝ) ≤ Y ^ (363 * L) :=
    hcEnumTime_le hn2 hs hmn hΔ ε.2.1 ε.2.2
  have hprim_le : (((n + 1) ^ 2 : ℕ) : ℝ) ≤ Y ^ 4 := by
    have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hinv_ge : 1 ≤ 1 / ε.1 := (one_le_div ε.2.1).mpr ε.2.2
    have hn_le_Y : (n : ℝ) ≤ Y := by
      calc (n : ℝ) = (n : ℝ) * 1 := (mul_one _).symm
        _ ≤ (n : ℝ) * (1 / ε.1) := mul_le_mul_of_nonneg_left hinv_ge (by positivity)
        _ = Y := by rw [mul_one_div]
    have hY1 : 1 ≤ Y := by linarith
    have hn1 : (n : ℝ) + 1 ≤ Y ^ 2 := by nlinarith
    push_cast
    nlinarith
  exact hcSideAlg_time_core_le hn2 hs hmn ε.2.1 ε.2.2 hL1 henum_le hprim_le

/-- `18`-trial median-amplified partition-function estimator on one bipartition side `side`
(returning `1` when `side.card < 2`). -/
noncomputable def hcSideEst {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (side : Finset V) {lam : ℝ}
    (hlam_pos : 0 < lam) {Δ : ℕ} (hdeg : ∀ v, G.degree v ≤ Δ)
    (b : ℕ) (ε4 : {ε : ℝ // 0 < ε ∧ ε ≤ 1})
    (ω : ℕ → Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1) : ℝ :=
  if hs : 2 ≤ side.card then
    med18 fun t ↦ (hcSideAlg G side hs hlam_pos hdeg).out ε4
      (extractSide b side.card ω t)
  else 1

/-- Running-time budget for the `18`-trial median-amplified side estimator `hcSideEst`. -/
noncomputable def hcSideTime {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (side : Finset V) {lam : ℝ}
    (hlam_pos : 0 < lam) {Δ : ℕ} (hdeg : ∀ v, G.degree v ≤ Δ)
    (b : ℕ) (ε4 : {ε : ℝ // 0 < ε ∧ ε ≤ 1})
    (ω : ℕ → Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1) : ℕ :=
  if hs : 2 ≤ side.card then
    18 * (hcSideAlg G side hs hlam_pos hdeg).time ε4 (extractSide b side.card ω 0)
  else 1

private lemma measurable_hcSideEst {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (side : Finset V) {lam : ℝ}
    (hlam_pos : 0 < lam) {Δ : ℕ} (hdeg : ∀ v, G.degree v ≤ Δ)
    (b : ℕ) (ε4 : {ε : ℝ // 0 < ε ∧ ε ≤ 1}) :
    Measurable (hcSideEst G side hlam_pos hdeg b ε4) := by
  by_cases hs : 2 ≤ side.card
  · have heq : hcSideEst G side hlam_pos hdeg b ε4 = fun ω ↦
        med18 fun t ↦ (hcSideAlg G side hs hlam_pos hdeg).out ε4
          (extractSide b side.card ω t) := by
      funext ω
      simp only [hcSideEst, hs, ↓reduceDIte]
    rw [heq]
    refine measurable_med18 fun t _ ↦ ?_
    exact (hcSideAlg_out_meas G side hs hlam_pos hdeg ε4).comp
      ((measurable_pi_apply t).comp (measurable_extractSide b side.card))
  · have heq : hcSideEst G side hlam_pos hdeg b ε4 = fun _ ↦ 1 := by
      funext ω
      simp only [hcSideEst, hs, ↓reduceDIte]
    rw [heq]
    exact measurable_const

private lemma hcSideEst_error_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (side : Finset V) {α lam : ℝ}
    (hα : 0 < α) (hlam_pos : 0 < lam) {Δ : ℕ} (hΔ : 1 ≤ Δ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (hexpS : ∀ S : Finset V, S ⊆ side → (S.card : ℝ) ≤ (side.card : ℝ) / 2 →
      (1 + α) * (S.card : ℝ) ≤ ((graphNeighbors G S).card : ℝ))
    (hlam : max ((Real.exp 1 * (Δ : ℝ) ^ 2 / 0.8) ^ (1 / α)) (Real.exp (11 / α)) ≤ lam)
    (b : ℕ) (ε4 : {ε : ℝ // 0 < ε ∧ ε ≤ 1}) :
    let μ := Measure.infinitePi (fun _ : ℕ ↦ uniformIcoMeasure.prod uniformIcoMeasure)
    μ {ω | ¬ ((1 - ε4.1) * hcSidePartition G side lam ≤
        hcSideEst G side hlam_pos hdeg b ε4 ω ∧
        hcSideEst G side hlam_pos hdeg b ε4 ω ≤
        (1 + ε4.1) * hcSidePartition G side lam)} ≤ ENNReal.ofReal (1 / 8) := by
  intro μ
  by_cases hs : 2 ≤ side.card
  · have heq : hcSideEst G side hlam_pos hdeg b ε4 = fun ω ↦
        med18 fun t ↦ (hcSideAlg G side hs hlam_pos hdeg).out ε4
          (extractSide b side.card ω t) := by
      funext ω
      simp only [hcSideEst, hs, ↓reduceDIte]
    rw [heq]
    let μSide := Measure.infinitePi (fun _ : Fin side.card × ℕ ↦
      Measure.infinitePi (fun _ : ℕ ↦ uniformIcoMeasure.prod uniformIcoMeasure))
    have hspmc : SatisfiesSPMC (hcPolymerModel G side hs hlam_pos) (hcSizeFunction G side) :=
      hcPolymerModel_satisfiesSPMC hs hα hlam_pos hΔ hdeg hexpS hlam
    have hpmc : SatisfiesPMC (hcPolymerModel G side hs hlam_pos) (hcSizeFunction G side) :=
      satisfiesSPMC_implies_satisfiesPMC _ hspmc
    have hz : zMax (hcPolymerModel G side hs hlam_pos) (hcCliqueCover G side hs hlam_pos) ≤ 2 :=
      spmc_implies_zMax_le_two _ _ hspmc
    have hf_bnd : ∀ γ : hcPolymer G side,
        Real.exp (-((side.card : ℕ) : ℝ)) ≤ hcSizeFunction G side γ ∧
          hcSizeFunction G side γ ≤ Real.exp ((side.card : ℕ) : ℝ) := fun γ ↦ by
      rw [hcSizeFunction_apply]
      have h1 : (1 : ℝ) ≤ (γ.val.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr γ.nonempty
      have hle : (γ.val.card : ℝ) ≤ (side.card : ℝ) := by
        exact_mod_cast Finset.card_le_card γ.subset
      have hexp_le1 : Real.exp (-((side.card : ℕ) : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) side.card])
      have hexp_ge : (γ.val.card : ℝ) ≤ Real.exp ((side.card : ℕ) : ℝ) :=
        hle.trans (by linarith [Real.add_one_le_exp (side.card : ℝ)])
      exact ⟨hexp_le1.trans h1, hexp_ge⟩
    have hctc : ∀ i : Fin side.card,
        SatisfiesCTC (hcPolymerModel G side hs hlam_pos)
          ((hcCliqueCover G side hs hlam_pos).clique i) (hcSizeFunction G side)
          (fun x ↦ Real.exp (0.2 * x)) (fun y ↦ 5 * Real.log y) 1 :=
      hcPolymerModel_satisfiesCTC hs hα hlam_pos hΔ hdeg hexpS hlam
    have hrand : IsRandEpsApprox μSide
        ((hcSideAlg G side hs hlam_pos hdeg).out ε4)
        (hcSidePartition G side lam) ε4.1 := by
      rw [hcSidePartition_eq_partitionFunction G hs hlam_pos]
      exact truncApproxPartitionAlg_isRandEpsApprox (hcPolymerModel G side hs hlam_pos)
        (hcCliqueCover G side hs hlam_pos) hpmc
        (uniformIcoPolymerOracleAlg (hcPolymerModel G side hs hlam_pos)
          (hcCliqueCover G side hs hlam_pos) ((Fintype.card V + 1) ^ 2)
          ⟨Polynomial.C ((Fintype.card V + 1) ^ 2), by simp⟩)
        (hcSizeFunction G side) hctc (hcEnumClique G side hs Δ)
        (mem_hcEnumClique_iff G side hs hlam_pos hdeg) (hcEnumTime (Fintype.card V) Δ)
        hz hf_bnd ε4
    rw [isRandEpsApprox_iff] at hrand
    have hout_meas : Measurable ((hcSideAlg G side hs hlam_pos hdeg).out ε4) :=
      hcSideAlg_out_meas G side hs hlam_pos hdeg ε4
    let A : Set ((Fin side.card × ℕ) → (ℕ → Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1)) :=
      {x | (1 - ε4.1) * hcSidePartition G side lam ≤
          (hcSideAlg G side hs hlam_pos hdeg).out ε4 x ∧
        (hcSideAlg G side hs hlam_pos hdeg).out ε4 x ≤
          (1 + ε4.1) * hcSidePartition G side lam}
    have hA_meas : MeasurableSet A :=
      (measurableSet_Ici.preimage hout_meas).inter (measurableSet_Iic.preimage hout_meas)
    have hcomp_le : μSide Aᶜ ≤ ENNReal.ofReal (1 / 4) := by
      have hreal_compl : μSide.real Aᶜ ≤ 1 / 4 := by
        rw [probReal_compl_eq_one_sub₀ hA_meas.nullMeasurableSet]
        linarith
      rw [← ENNReal.ofReal_toReal (measure_ne_top μSide Aᶜ)]
      exact ENNReal.ofReal_le_ofReal hreal_compl
    exact med18_error_le_one_div_eight μSide μ (measurable_extractSide b side.card)
      (extractSide_map b side.card) hout_meas hcomp_le
  · have hs1 : side.card ≤ 1 := by omega
    have heq : hcSideEst G side hlam_pos hdeg b ε4 = fun _ ↦ 1 := by
      funext ω
      simp only [hcSideEst, hs, ↓reduceDIte]
    rw [heq, hcSidePartition_eq_one_of_card_le_one G hs1 lam]
    have hemp :
        {ω : ℕ → Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 |
          ¬ ((1 - ε4.1) * 1 ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ (1 + ε4.1) * 1)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not, mul_one]
      exact ⟨by linarith [ε4.2.1], by linarith [ε4.2.1]⟩
    rw [hemp, measure_empty]
    exact zero_le

private lemma hcSideTime_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (side : Finset V) {lam : ℝ}
    (hlam_pos : 0 < lam) {Δ : ℕ} (hΔ : 1 ≤ Δ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (hn2 : 2 ≤ Fintype.card V) (b : ℕ) (ε : {ε : ℝ // 0 < ε ∧ ε ≤ 1})
    (ω : ℕ → Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1) :
    let n : ℕ := Fintype.card V
    let ε4 : {δ : ℝ // 0 < δ ∧ δ ≤ 1} := ⟨ε.1 / 4, div_pos ε.2.1 (by norm_num),
      by linarith [ε.2.2]⟩
    let Y : ℝ := (n : ℝ) / ε.1
    let L : ℝ := 1 + Real.log (Δ : ℝ)
    (hcSideTime G side hlam_pos hdeg b ε4 ω : ℝ) ≤ 18 * Y ^ (421 * L) := by
  intro n ε4 Y L
  by_cases hs : 2 ≤ side.card
  · simp only [hcSideTime, hs, ↓reduceDIte]
    push_cast
    exact mul_le_mul_of_nonneg_left
      (hcSideAlg_time_le G side hs hlam_pos hΔ hdeg hn2 ε
        (extractSide b side.card ω 0))
      (by norm_num)
  · simp only [hcSideTime, hs, ↓reduceDIte, Nat.cast_one]
    have hY1 : 1 ≤ Y := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hinv : 1 ≤ 1 / ε.1 := (one_le_div ε.2.1).mpr ε.2.2
      calc (1 : ℝ) ≤ (n : ℝ) * 1 := by linarith
        _ ≤ (n : ℝ) * (1 / ε.1) := mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = Y := by rw [mul_one_div]
    have hL0 : 0 ≤ 421 * L := by
      have hlog0 : 0 ≤ Real.log (Δ : ℝ) := Real.log_nonneg (by exact_mod_cast hΔ)
      dsimp only [L]; linarith
    have hrpow : 1 ≤ Y ^ (421 * L) := Real.one_le_rpow hY1 hL0
    linarith

/-- Randomized approximation algorithm for the hard-core partition function on a bipartite graph
with bipartition `(V_L, V_R)`, combining `18`-trial median-amplified polymer-dynamics estimates on
each side for `4 * exp (-n) ≤ ε` with exact independent-set enumeration for smaller `ε`. -/
noncomputable def hcApproxAlg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (V_L V_R : Finset V) (lam : ℝ)
    (hlam_pos : 0 < lam) {Δ : ℕ} (hdeg : ∀ v, G.degree v ≤ Δ) :
    Computability.ProbAlg {ε : ℝ // 0 < ε ∧ ε ≤ 1}
      (ℕ → Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1) ℝ where
  out ε ω :=
    let n := Fintype.card V
    if _hε : 4 * Real.exp (-(n : ℝ)) ≤ ε.1 then
      let ε4 : {δ : ℝ // 0 < δ ∧ δ ≤ 1} := ⟨ε.1 / 4, div_pos ε.2.1 (by norm_num),
        by linarith [ε.2.2]⟩
      (1 + lam) ^ V_R.card * hcSideEst G V_L hlam_pos hdeg 0 ε4 ω +
        (1 + lam) ^ V_L.card * hcSideEst G V_R hlam_pos hdeg 1 ε4 ω
    else
      ∑ s ∈ Finset.univ.filter (fun s : Finset V ↦ G.IsIndepSet (s : Set V)), lam ^ s.card
  time ε ω :=
    let n := Fintype.card V
    if _hε : 4 * Real.exp (-(n : ℝ)) ≤ ε.1 then
      let ε4 : {δ : ℝ // 0 < δ ∧ δ ≤ 1} := ⟨ε.1 / 4, div_pos ε.2.1 (by norm_num),
        by linarith [ε.2.2]⟩
      hcSideTime G V_L hlam_pos hdeg 0 ε4 ω +
        hcSideTime G V_R hlam_pos hdeg 1 ε4 ω + (n + 1)
    else
      2 ^ n * (n ^ 2 + 1) + 1

private lemma measurable_hcApproxAlg_out {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (V_L V_R : Finset V) (lam : ℝ)
    (hlam_pos : 0 < lam) {Δ : ℕ} (hdeg : ∀ v, G.degree v ≤ Δ)
    (ε : {ε : ℝ // 0 < ε ∧ ε ≤ 1}) :
    Measurable ((hcApproxAlg G V_L V_R lam hlam_pos hdeg).out ε) := by
  dsimp only [hcApproxAlg]
  split_ifs
  · exact (measurable_const.mul (measurable_hcSideEst G V_L hlam_pos hdeg 0 _)).add
      (measurable_const.mul (measurable_hcSideEst G V_R hlam_pos hdeg 1 _))
  · exact measurable_const

private lemma hcApproxAlg_isRandEpsApprox {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (V_L V_R : Finset V) {α lam : ℝ}
    (hexp : IsBipartiteAlphaExpander G V_L V_R α) (hedge : G.edgeSet.Nonempty)
    {Δ : ℕ} (hΔ : 1 ≤ Δ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (hlam : max ((Real.exp 1 * (Δ : ℝ) ^ 2 / 0.8) ^ (1 / α)) (Real.exp (11 / α)) ≤ lam)
    (ε : {ε : ℝ // 0 < ε ∧ ε ≤ 1}) :
    let μ := Measure.infinitePi (fun _ : ℕ ↦ uniformIcoMeasure.prod uniformIcoMeasure)
    let hlam_pos : 0 < lam :=
      lt_of_lt_of_le (Real.exp_pos _) ((le_max_right _ _).trans hlam)
    IsRandEpsApprox μ ((hcApproxAlg G V_L V_R lam hlam_pos hdeg).out ε)
      (hcPartitionFunction G lam) ε.1 := by
  intro μ hlam_pos
  have hexp' := hexp
  rw [isBipartiteAlphaExpander_def] at hexp'
  rcases hexp' with ⟨hα0, _, _, _, _, hexpL, hexpR⟩
  have hZ_nn : 0 ≤ hcPartitionFunction G lam := by
    classical
    rw [hcPartitionFunction_eq_sum G hlam_pos.le]
    exact Finset.sum_nonneg fun _ _ ↦ pow_nonneg hlam_pos.le _
  rw [isRandEpsApprox_iff]
  by_cases hε : 4 * Real.exp (-(Fintype.card V : ℝ)) ≤ ε.1
  · let ε4 : {δ : ℝ // 0 < δ ∧ δ ≤ 1} := ⟨ε.1 / 4, div_pos ε.2.1 (by norm_num),
      by linarith [ε.2.2]⟩
    have hα_bounds := hc_alpha G V_L V_R hexp hedge ((le_max_right _ _).trans hlam)
    let estL := hcSideEst G V_L hlam_pos hdeg 0 ε4
    let estR := hcSideEst G V_R hlam_pos hdeg 1 ε4
    let badL : Set (ℕ → Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1) :=
      {ω | ¬ ((1 - ε4.1) * hcSidePartition G V_L lam ≤ estL ω ∧
        estL ω ≤ (1 + ε4.1) * hcSidePartition G V_L lam)}
    let badR : Set (ℕ → Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1) :=
      {ω | ¬ ((1 - ε4.1) * hcSidePartition G V_R lam ≤ estR ω ∧
        estR ω ≤ (1 + ε4.1) * hcSidePartition G V_R lam)}
    have hbadL_le : μ badL ≤ ENNReal.ofReal (1 / 8) :=
      hcSideEst_error_le G V_L hα0 hlam_pos hΔ hdeg hexpL hlam 0 ε4
    have hbadR_le : μ badR ≤ ENNReal.ofReal (1 / 8) :=
      hcSideEst_error_le G V_R hα0 hlam_pos hΔ hdeg hexpR hlam 1 ε4
    let good : Set (ℕ → Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1) :=
      {ω | (1 - ε.1) * hcPartitionFunction G lam ≤
          (hcApproxAlg G V_L V_R lam hlam_pos hdeg).out ε ω ∧
        (hcApproxAlg G V_L V_R lam hlam_pos hdeg).out ε ω ≤
          (1 + ε.1) * hcPartitionFunction G lam}
    have hgood_meas : MeasurableSet good := by
      have hm := measurable_hcApproxAlg_out G V_L V_R lam hlam_pos hdeg ε
      exact (measurableSet_Ici.preimage hm).inter (measurableSet_Iic.preimage hm)
    have hsub_bad : goodᶜ ⊆ badL ∪ badR := by
      intro ω hω
      by_contra hnot
      rw [Set.mem_union, not_or] at hnot
      rcases hnot with ⟨hL_ok, hR_ok⟩
      simp only [badL, badR, Set.mem_ofPred_eq, not_not] at hL_ok hR_ok
      have h1L : 0 ≤ (1 + lam) ^ V_R.card := by positivity
      have h1R : 0 ≤ (1 + lam) ^ V_L.card := by positivity
      have hout_eq : (hcApproxAlg G V_L V_R lam hlam_pos hdeg).out ε ω =
          (1 + lam) ^ V_R.card * estL ω + (1 + lam) ^ V_L.card * estR ω := by
        dsimp only [hcApproxAlg]; simp only [hε, ↓reduceDIte]; rfl
      let S := (1 + lam) ^ V_R.card * hcSidePartition G V_L lam +
        (1 + lam) ^ V_L.card * hcSidePartition G V_R lam
      have hS_lo : (1 - ε4.1) * S ≤
          (hcApproxAlg G V_L V_R lam hlam_pos hdeg).out ε ω := by
        rw [hout_eq]
        nlinarith [hL_ok.1, hR_ok.1]
      have hS_hi : (hcApproxAlg G V_L V_R lam hlam_pos hdeg).out ε ω ≤
          (1 + ε4.1) * S := by
        rw [hout_eq]
        nlinarith [hL_ok.2, hR_ok.2]
      have hexp_le : Real.exp (-(Fintype.card V : ℝ)) ≤ ε4.1 := by
        change Real.exp (-(Fintype.card V : ℝ)) ≤ ε.1 / 4; linarith
      have hprod_lo : 1 - ε.1 ≤ (1 - ε4.1) * (1 - Real.exp (-(Fintype.card V : ℝ))) := by
        have h1 : 0 ≤ 1 - ε4.1 := by change 0 ≤ 1 - ε.1 / 4; linarith [ε.2.2]
        have h2 :
            (1 - ε4.1) * (1 - ε4.1) ≤ (1 - ε4.1) * (1 - Real.exp (-(Fintype.card V : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith) h1
        have h3 : 1 - ε.1 ≤ (1 - ε4.1) * (1 - ε4.1) := by
          change 1 - ε.1 ≤ (1 - ε.1 / 4) * (1 - ε.1 / 4)
          nlinarith [ε.2.1, sq_nonneg ε.1]
        exact h3.trans h2
      have hprod_hi : (1 + ε4.1) * (1 + Real.exp (-(Fintype.card V : ℝ))) ≤ 1 + ε.1 := by
        have h1 : 0 ≤ 1 + ε4.1 := by change 0 ≤ 1 + ε.1 / 4; linarith [ε.2.1]
        have h2 :
            (1 + ε4.1) * (1 + Real.exp (-(Fintype.card V : ℝ))) ≤ (1 + ε4.1) * (1 + ε4.1) :=
          mul_le_mul_of_nonneg_left (by linarith) h1
        have h3 : (1 + ε4.1) * (1 + ε4.1) ≤ 1 + ε.1 := by
          change (1 + ε.1 / 4) * (1 + ε.1 / 4) ≤ 1 + ε.1
          nlinarith [ε.2.1, ε.2.2]
        exact h2.trans h3
      have hlo : (1 - ε.1) * hcPartitionFunction G lam ≤
          (hcApproxAlg G V_L V_R lam hlam_pos hdeg).out ε ω := by
        have h1 : (1 - ε4.1) * ((1 - Real.exp (-(Fintype.card V : ℝ))) *
            hcPartitionFunction G lam) ≤ (1 - ε4.1) * S :=
          mul_le_mul_of_nonneg_left hα_bounds.1 (by change 0 ≤ 1 - ε.1 / 4; linarith [ε.2.2])
        have h2 : (1 - ε.1) * hcPartitionFunction G lam ≤
            (1 - ε4.1) * (1 - Real.exp (-(Fintype.card V : ℝ))) * hcPartitionFunction G lam :=
          mul_le_mul_of_nonneg_right hprod_lo hZ_nn
        linarith
      have hhi : (hcApproxAlg G V_L V_R lam hlam_pos hdeg).out ε ω ≤
          (1 + ε.1) * hcPartitionFunction G lam := by
        have h1 : (1 + ε4.1) * S ≤
            (1 + ε4.1) * ((1 + Real.exp (-(Fintype.card V : ℝ))) * hcPartitionFunction G lam) :=
          mul_le_mul_of_nonneg_left hα_bounds.2 (by change 0 ≤ 1 + ε.1 / 4; linarith [ε.2.1])
        have h2 : (1 + ε4.1) * (1 + Real.exp (-(Fintype.card V : ℝ))) * hcPartitionFunction G lam ≤
            (1 + ε.1) * hcPartitionFunction G lam :=
          mul_le_mul_of_nonneg_right hprod_hi hZ_nn
        linarith
      exact hω ⟨hlo, hhi⟩
    have hbad_le : μ goodᶜ ≤ ENNReal.ofReal (1 / 4) := by
      calc μ goodᶜ ≤ μ (badL ∪ badR) := measure_mono hsub_bad
        _ ≤ μ badL + μ badR := measure_union_le _ _
        _ ≤ ENNReal.ofReal (1 / 8) + ENNReal.ofReal (1 / 8) := add_le_add hbadL_le hbadR_le
        _ = ENNReal.ofReal (1 / 4) := by
            rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
            norm_num
    have hbad_real : μ.real goodᶜ ≤ 1 / 4 := by
      rw [measureReal_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad_le).trans_eq
        (ENNReal.toReal_ofReal (by norm_num))
    have hgood_real : (3 / 4 : ℝ) ≤ μ.real good := by
      have hc := probReal_compl_eq_one_sub₀ hgood_meas.nullMeasurableSet (μ := μ)
      linarith
    exact hgood_real
  · have hout_eq : ∀ ω, (hcApproxAlg G V_L V_R lam hlam_pos hdeg).out ε ω =
        hcPartitionFunction G lam := by
      intro ω
      dsimp only [hcApproxAlg]
      split_ifs with hε'
      · exact absurd hε' hε
      · rw [hcPartitionFunction_eq_sum G hlam_pos.le]
        refine Finset.sum_bij (fun s hs ↦ (⟨s, (Finset.mem_filter.mp hs).2⟩ :
            {s : Finset V // G.IsIndepSet (s : Set V)})) ?_ ?_ ?_ ?_
        · intro s _; exact Finset.mem_univ _
        · intro s₁ _ s₂ _ h; exact congrArg Subtype.val h
        · intro ⟨s, hs⟩ _; exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, rfl⟩
        · intro s _; rfl
    have hset : {ω | (1 - ε.1) * hcPartitionFunction G lam ≤
          (hcApproxAlg G V_L V_R lam hlam_pos hdeg).out ε ω ∧
        (hcApproxAlg G V_L V_R lam hlam_pos hdeg).out ε ω ≤
          (1 + ε.1) * hcPartitionFunction G lam} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, hout_eq ω, Set.mem_univ, iff_true]
      exact ⟨by nlinarith [ε.2.1], by nlinarith [ε.2.1]⟩
    rw [hset, probReal_univ]
    norm_num

private lemma hcApproxAlg_time_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (V_L V_R : Finset V) (lam : ℝ)
    (hlam_pos : 0 < lam) {Δ : ℕ} (hΔ : 1 ≤ Δ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (hn2 : 2 ≤ Fintype.card V)
    (ε : {ε : ℝ // 0 < ε ∧ ε ≤ 1})
    (ω : ℕ → Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1) :
    ((hcApproxAlg G V_L V_R lam hlam_pos hdeg).time ε ω : ℝ) ≤
      ((Fintype.card V : ℝ) / ε.1) ^ (430 * (1 + Real.log (Δ : ℝ))) := by
  let n : ℕ := Fintype.card V
  let Y : ℝ := (n : ℝ) / ε.1
  let L : ℝ := 1 + Real.log (Δ : ℝ)
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hinv_ge : 1 ≤ 1 / ε.1 := (one_le_div ε.2.1).mpr ε.2.2
  have hY2 : 2 ≤ Y := by
    calc (2 : ℝ) ≤ (n : ℝ) * 1 := by linarith
      _ ≤ (n : ℝ) * (1 / ε.1) := mul_le_mul_of_nonneg_left hinv_ge (by positivity)
      _ = Y := by rw [mul_one_div]
  have hY_pos : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hlogΔ_nn : 0 ≤ Real.log (Δ : ℝ) := Real.log_nonneg (by exact_mod_cast hΔ)
  have hL1 : 1 ≤ L := by dsimp only [L]; linarith
  have hn_le_Y : (n : ℝ) ≤ Y := by
    calc (n : ℝ) ≤ (n : ℝ) * (1 / ε.1) := by nlinarith
      _ = Y := by rw [mul_one_div]
  have hinv_le_Y : 1 / ε.1 ≤ Y := by
    calc 1 / ε.1 = 1 * (1 / ε.1) := (one_mul _).symm
      _ ≤ (n : ℝ) * (1 / ε.1) := by gcongr; linarith
      _ = Y := by rw [mul_one_div]
  by_cases hε : 4 * Real.exp (-(n : ℝ)) ≤ ε.1
  · dsimp only [hcApproxAlg]
    split_ifs with hε'
    · let ε4 : {δ : ℝ // 0 < δ ∧ δ ≤ 1} := ⟨ε.1 / 4, div_pos ε.2.1 (by norm_num),
        by linarith [ε.2.2]⟩
      have htL := hcSideTime_le G V_L hlam_pos hΔ hdeg hn2 0 ε ω
      have htR := hcSideTime_le G V_R hlam_pos hΔ hdeg hn2 1 ε ω
      have hn1_le : (n : ℝ) + 1 ≤ Y ^ 2 := by nlinarith
      have hY421_ge1 : 1 ≤ Y ^ (421 * L) := Real.one_le_rpow hY1 (by positivity)
      have hn1_pow : (n : ℝ) + 1 ≤ Y ^ (421 * L) :=
        hn1_le.trans ((by rw [← Real.rpow_natCast Y 2]; norm_cast :
          Y ^ 2 ≤ Y ^ (2 : ℝ)).trans (Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)))
      have h64 : (37 : ℝ) ≤ Y ^ 6 := nat_le_pow_of_le_two_pow hY2 (by norm_num)
      push_cast
      calc (hcSideTime G V_L hlam_pos hdeg 0 ε4 ω : ℝ) +
              (hcSideTime G V_R hlam_pos hdeg 1 ε4 ω : ℝ) + ((n : ℝ) + 1)
          ≤ 18 * Y ^ (421 * L) + 18 * Y ^ (421 * L) + Y ^ (421 * L) := by linarith
        _ = 37 * Y ^ (421 * L) := by ring
        _ ≤ Y ^ 6 * Y ^ (421 * L) := by gcongr
        _ = Y ^ (421 * L) * Y ^ ((6 : ℕ) : ℝ) := by
            rw [Real.rpow_natCast Y 6, mul_comm]
        _ = Y ^ (421 * L + 6) := by
            rw [← Real.rpow_add hY_pos]; norm_num
        _ ≤ Y ^ (430 * L) := Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
    · exact absurd hε hε'
  · dsimp only [hcApproxAlg]
    split_ifs with hε'
    · exact absurd hε' hε
    · have hexp_lt : ε.1 < 4 * Real.exp (-(n : ℝ)) := lt_of_not_ge hε
      have hexp_n : Real.exp (n : ℝ) < 4 / ε.1 := by
        rw [Real.exp_neg] at hexp_lt
        have h1 : ε.1 * Real.exp (n : ℝ) < 4 := by
          calc ε.1 * Real.exp (n : ℝ) < (4 * (Real.exp (n : ℝ))⁻¹) * Real.exp (n : ℝ) :=
                mul_lt_mul_of_pos_right hexp_lt (Real.exp_pos _)
            _ = 4 := by field_simp [(Real.exp_pos _).ne']
        exact (lt_div_iff₀ ε.2.1).mpr (by linarith)
      have h2n_exp : (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc (2 : ℝ) ^ n ≤ (Real.exp 1) ^ n := pow_le_pow_left₀ (by norm_num) h2e n
          _ = Real.exp (n : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
      have h2n_le_Y2 : (2 : ℝ) ^ n ≤ Y ^ 2 := by
        have h4_le_2Y : 4 / ε.1 ≤ 2 * Y := by
          calc 4 / ε.1 = 4 * (1 / ε.1) := by ring
            _ ≤ 2 * (n : ℝ) * (1 / ε.1) := by gcongr; linarith
            _ = 2 * Y := by rw [mul_assoc, mul_one_div]
        have h2Y_le : 2 * Y ≤ Y ^ 2 := by nlinarith
        exact h2n_exp.trans (hexp_n.le.trans (h4_le_2Y.trans h2Y_le))
      have hn21_le : (n : ℝ) ^ 2 + 1 ≤ Y ^ 3 := by
        have h1 : (n : ℝ) ^ 2 + 1 ≤ 2 * Y ^ 2 := by nlinarith [one_le_pow₀ hY1 (n := 2)]
        nlinarith
      have hY5_ge1 : 1 ≤ Y ^ 5 := one_le_pow₀ hY1
      have h6_le : Y ^ 6 ≤ Y ^ (430 * L) := by
        rw [← Real.rpow_natCast Y 6]
        exact Real.rpow_le_rpow_of_exponent_le hY1 (by norm_cast; linarith)
      push_cast
      calc (2 : ℝ) ^ n * ((n : ℝ) ^ 2 + 1) + 1
          ≤ Y ^ 2 * Y ^ 3 + 1 := by gcongr
        _ = Y ^ 5 + 1 := by ring
        _ ≤ 2 * Y ^ 5 := by linarith
        _ ≤ Y * Y ^ 5 := by gcongr
        _ = Y ^ 6 := by ring
        _ ≤ Y ^ (430 * L) := h6_le

/-- **`thm:hc_appx`** (`appendix.tex:792-796`, general `1 ≤ Δ` variant with `1 + log Δ`):
for every bipartite `α`-expander `G` with `G.edgeSet.Nonempty`, `1 ≤ Δ`, `∀ v, G.degree v ≤ Δ`, and
`λ ≥ max ((exp 1 * Δ^2 / 0.8)^(1/α)) (exp (11/α))`, `hcApproxAlg` is a randomized
`ε`-approximation for `hcPartitionFunction G λ` running in time `(n / ε) ^ (C * (1 + log Δ))` for
a uniform constant `C > 0`. -/
theorem hc_appx_of_one_le_deg :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (V_L V_R : Finset V) {α : ℝ} {Δ : ℕ} {lam : ℝ},
      IsBipartiteAlphaExpander G V_L V_R α → G.edgeSet.Nonempty →
      1 ≤ Δ → (hdeg : ∀ v, G.degree v ≤ Δ) →
      (hlam : max ((Real.exp 1 * (Δ : ℝ) ^ 2 / 0.8) ^ (1 / α)) (Real.exp (11 / α)) ≤ lam) →
      let μ := Measure.infinitePi (fun _ : ℕ ↦ uniformIcoMeasure.prod uniformIcoMeasure)
      let hlam_pos : 0 < lam := lt_of_lt_of_le (Real.exp_pos _) ((le_max_right _ _).trans hlam)
      let alg := hcApproxAlg G V_L V_R lam hlam_pos hdeg
      (∀ ε : {ε : ℝ // 0 < ε ∧ ε ≤ 1}, Measurable (alg.out ε)) ∧
      (∀ ε : {ε : ℝ // 0 < ε ∧ ε ≤ 1},
        IsRandEpsApprox μ (alg.out ε) (hcPartitionFunction G lam) ε.1) ∧
      (∀ (ε : {ε : ℝ // 0 < ε ∧ ε ≤ 1})
        (ω : ℕ → Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1),
        (alg.time ε ω : ℝ) ≤
          ((Fintype.card V : ℝ) / ε.1) ^ (C * (1 + Real.log (Δ : ℝ)))) ∧
      (∀ (ε : {ε : ℝ // 0 < ε ∧ ε ≤ 1})
        (ω : ℕ → Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1),
        Fintype.card V + 1 ≤ alg.time ε ω) := by
  refine ⟨430, by norm_num, fun {V} [Fintype V] [DecidableEq V] G [DecidableRel G.Adj]
      V_L V_R {α Δ lam} hexp hedge hΔ hdeg hlam ↦ ?_⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le (Real.exp_pos _) ((le_max_right _ _).trans hlam)
  have hn2 : 2 ≤ Fintype.card V := by
    obtain ⟨⟨u, v⟩, he⟩ := hedge
    have huv : u ≠ v := G.ne_of_adj he
    have hcard : ({u, v} : Finset V).card = 2 := Finset.card_pair huv
    exact hcard ▸ Finset.card_le_univ {u, v}
  refine ⟨measurable_hcApproxAlg_out G V_L V_R lam hlam_pos hdeg,
    hcApproxAlg_isRandEpsApprox G V_L V_R hexp hedge hΔ hdeg hlam,
    hcApproxAlg_time_le G V_L V_R lam hlam_pos hΔ hdeg hn2, fun ε ω ↦ by
      dsimp only [hcApproxAlg]
      split_ifs
      · exact Nat.le_add_left _ _
      · have h2 : Fintype.card V ≤ 2 ^ Fintype.card V * (Fintype.card V ^ 2 + 1) :=
          Nat.le_trans Nat.lt_two_pow_self.le (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
        exact Nat.succ_le_succ h2⟩

/-- **Proposition `thm:hc_appx`** (`appendix.tex:792-868`):
for every bipartite `α`-expander `G` with `G.edgeSet.Nonempty`, `2 ≤ Δ`, `∀ v, G.degree v ≤ Δ`, and
`λ ≥ max ((exp 1 * Δ^2 / 0.8)^(1/α)) (exp (11/α))`, `hcApproxAlg` is a randomized
`ε`-approximation for `hcPartitionFunction G λ` running in time `(n / ε) ^ (C * log Δ)` for a
uniform constant `C > 0`. -/
theorem hc_appx :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (V_L V_R : Finset V) {α : ℝ} {Δ : ℕ} {lam : ℝ},
      IsBipartiteAlphaExpander G V_L V_R α → G.edgeSet.Nonempty →
      2 ≤ Δ → (hdeg : ∀ v, G.degree v ≤ Δ) →
      (hlam : max ((Real.exp 1 * (Δ : ℝ) ^ 2 / 0.8) ^ (1 / α)) (Real.exp (11 / α)) ≤ lam) →
      let μ := Measure.infinitePi (fun _ : ℕ ↦ uniformIcoMeasure.prod uniformIcoMeasure)
      let hlam_pos : 0 < lam := lt_of_lt_of_le (Real.exp_pos _) ((le_max_right _ _).trans hlam)
      let alg := hcApproxAlg G V_L V_R lam hlam_pos hdeg
      (∀ ε : {ε : ℝ // 0 < ε ∧ ε ≤ 1}, Measurable (alg.out ε)) ∧
      (∀ ε : {ε : ℝ // 0 < ε ∧ ε ≤ 1},
        IsRandEpsApprox μ (alg.out ε) (hcPartitionFunction G lam) ε.1) ∧
      (∀ (ε : {ε : ℝ // 0 < ε ∧ ε ≤ 1})
        (ω : ℕ → Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1),
        (alg.time ε ω : ℝ) ≤ ((Fintype.card V : ℝ) / ε.1) ^ (C * Real.log (Δ : ℝ))) := by
  obtain ⟨C₁, hC₁, hmain⟩ := hc_appx_of_one_le_deg
  refine ⟨3 * C₁, by positivity, fun {V} [Fintype V] [DecidableEq V] G [DecidableRel G.Adj]
      V_L V_R {α Δ lam} hexp hedge hΔ hdeg hlam ↦ ?_⟩
  obtain ⟨hmeas, hrand, htime, _⟩ :=
    hmain G V_L V_R hexp hedge (by omega : 1 ≤ Δ) hdeg hlam
  refine ⟨hmeas, hrand, fun ε ω ↦ (htime ε ω).trans ?_⟩
  have hn2 : 2 ≤ Fintype.card V := by
    obtain ⟨⟨u, v⟩, he⟩ := hedge
    exact (Finset.card_pair (G.ne_of_adj he)) ▸ Finset.card_le_univ {u, v}
  have hbase_ge1 : 1 ≤ (Fintype.card V : ℝ) / ε.1 := by
    rw [one_le_div ε.2.1]
    exact le_trans ε.2.2 (by exact_mod_cast (by omega : 1 ≤ Fintype.card V))
  have hlog_ge : (1 : ℝ) / 2 < Real.log (Δ : ℝ) :=
    half_lt_log_two.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hΔ))
  have hexp_le : C₁ * (1 + Real.log (Δ : ℝ)) ≤ (3 * C₁) * Real.log (Δ : ℝ) := by
    nlinarith
  exact Real.rpow_le_rpow_of_exponent_le hbase_ge1 hexp_le

end ApproxFPRAS

/-! ### 2. Non-Vacuity Witness on `K_{2,2}` -/

section NonVacuityWitness

/-- Joint non-vacuity witness on `K_{2,2}` (`completeBipartiteGraph (Fin 2) (Fin 2)` with
`α = 1 / 2`, `Δ = 2`, `λ = exp 22`): verifies `IsBipartiteAlphaExpander`, `G.edgeSet.Nonempty`,
`2 ≤ Δ`, `∀ v, G.degree v ≤ Δ`, fugacity threshold, `hc_alpha`, `hcPolymerModel_satisfiesSPMC`,
`hcPolymerModel_satisfiesCTC`, and `hc_appx`. -/
theorem bipartiteExpander_witness_k22 :
    let G : SimpleGraph (Fin 2 ⊕ Fin 2) := completeBipartiteGraph (Fin 2) (Fin 2)
    let V_L : Finset (Fin 2 ⊕ Fin 2) := Finset.univ.image Sum.inl
    let V_R : Finset (Fin 2 ⊕ Fin 2) := Finset.univ.image Sum.inr
    let α : ℝ := 1 / 2
    let Δ : ℕ := 2
    let lam : ℝ := Real.exp 22
    ∃ (inst : DecidableRel G.Adj),
      let _ := inst
      ∃ (hsL : 2 ≤ V_L.card) (hsR : 2 ≤ V_R.card) (hlam_pos : 0 < lam),
        IsBipartiteAlphaExpander G V_L V_R α ∧
        G.edgeSet.Nonempty ∧
        2 ≤ Δ ∧ (∀ v, G.degree v ≤ Δ) ∧
        max ((Real.exp 1 * (Δ : ℝ) ^ 2 / 0.8) ^ (1 / α)) (Real.exp (11 / α)) ≤ lam ∧
        SatisfiesSPMC (hcPolymerModel G V_L hsL hlam_pos) (hcSizeFunction G V_L) ∧
        (∀ i, SatisfiesCTC (hcPolymerModel G V_L hsL hlam_pos)
          ((hcCliqueCover G V_L hsL hlam_pos).clique i) (hcSizeFunction G V_L)
          (fun x ↦ Real.exp (0.2 * x)) (fun y ↦ 5 * Real.log y) 1) ∧
        SatisfiesSPMC (hcPolymerModel G V_R hsR hlam_pos) (hcSizeFunction G V_R) ∧
        (∀ i, SatisfiesCTC (hcPolymerModel G V_R hsR hlam_pos)
          ((hcCliqueCover G V_R hsR hlam_pos).clique i) (hcSizeFunction G V_R)
          (fun x ↦ Real.exp (0.2 * x)) (fun y ↦ 5 * Real.log y) 1) ∧
        ((1 - Real.exp (-4 : ℝ)) * hcPartitionFunction G lam ≤
            (1 + lam) ^ V_R.card * hcSidePartition G V_L lam +
              (1 + lam) ^ V_L.card * hcSidePartition G V_R lam ∧
          (1 + lam) ^ V_R.card * hcSidePartition G V_L lam +
              (1 + lam) ^ V_L.card * hcSidePartition G V_R lam ≤
            (1 + Real.exp (-4 : ℝ)) * hcPartitionFunction G lam) := by
  intro G V_L V_R α Δ lam
  let inst : DecidableRel G.Adj := fun u v ↦
    decidable_of_iff' _ (iff_of_eq (completeBipartiteGraph_adj (Fin 2) (Fin 2) u v))
  let _ := inst
  have hL_card : V_L.card = 2 := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
  have hR_card : V_R.card = 2 := by
    rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
  have hsL : 2 ≤ V_L.card := by omega
  have hsR : 2 ≤ V_R.card := by omega
  have hlam_pos : 0 < lam := Real.exp_pos 22
  have hbip : G.IsBipartiteWith (V_L : Set (Fin 2 ⊕ Fin 2)) (V_R : Set (Fin 2 ⊕ Fin 2)) := by
    refine ⟨?_, fun u v huv ↦ ?_⟩
    · rw [Set.disjoint_left]
      rintro x hxL hxR
      simp only [Finset.mem_coe, V_L, V_R, Finset.mem_image, Finset.mem_univ, true_and] at hxL hxR
      rcases hxL with ⟨a, rfl⟩
      rcases hxR with ⟨b, h⟩
      exact Sum.inr_ne_inl h
    · rcases u with a | a <;> rcases v with b | b
      · simp [G, completeBipartiteGraph_adj] at huv
      · exact Or.inl ⟨Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩,
          Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩⟩
      · exact Or.inr ⟨Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩,
          Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩⟩
      · simp [G, completeBipartiteGraph_adj] at huv
  have hdisj : Disjoint V_L V_R := Finset.disjoint_left.mpr fun x hxL hxR ↦
    Set.disjoint_left.mp hbip.disjoint (Finset.mem_coe.mpr hxL) (Finset.mem_coe.mpr hxR)
  have huniv : V_L ∪ V_R = Finset.univ := by
    ext x
    rcases x with a | b <;> simp [V_L, V_R]
  have hexpL : ∀ S : Finset (Fin 2 ⊕ Fin 2), S ⊆ V_L →
      (S.card : ℝ) ≤ (V_L.card : ℝ) / 2 →
      (1 + α) * (S.card : ℝ) ≤ ((graphNeighbors G S).card : ℝ) := by
    intro S hS hsmall
    rw [hL_card] at hsmall
    have hS_le : S.card ≤ 1 := by
      have : (S.card : ℝ) ≤ 1 := by linarith
      exact_mod_cast this
    rcases Nat.eq_zero_or_pos S.card with h0 | hpos
    · rw [h0]; simp only [Nat.cast_zero, mul_zero]; positivity
    · obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (hS hv)
      have hsub : V_R ⊆ graphNeighbors G S := fun w hw ↦ by
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hw
        exact mem_graphNeighbors.mpr ⟨Sum.inl a, hv, by
          dsimp only [G]; rw [completeBipartiteGraph_adj]; simp⟩
      have hcardN : 2 ≤ (graphNeighbors G S).card :=
        hR_card.symm.trans_le (Finset.card_le_card hsub)
      have hS1 : S.card = 1 := by omega
      rw [hS1]
      have hcardN_r : (2 : ℝ) ≤ ((graphNeighbors G S).card : ℝ) := by exact_mod_cast hcardN
      dsimp only [α]
      linarith
  have hexpR : ∀ S : Finset (Fin 2 ⊕ Fin 2), S ⊆ V_R →
      (S.card : ℝ) ≤ (V_R.card : ℝ) / 2 →
      (1 + α) * (S.card : ℝ) ≤ ((graphNeighbors G S).card : ℝ) := by
    intro S hS hsmall
    rw [hR_card] at hsmall
    have hS_le : S.card ≤ 1 := by
      have : (S.card : ℝ) ≤ 1 := by linarith
      exact_mod_cast this
    rcases Nat.eq_zero_or_pos S.card with h0 | hpos
    · rw [h0]; simp only [Nat.cast_zero, mul_zero]; positivity
    · obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (hS hv)
      have hsub : V_L ⊆ graphNeighbors G S := fun w hw ↦ by
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hw
        exact mem_graphNeighbors.mpr ⟨Sum.inr a, hv, by
          dsimp only [G]; rw [completeBipartiteGraph_adj]; simp⟩
      have hcardN : 2 ≤ (graphNeighbors G S).card :=
        hL_card.symm.trans_le (Finset.card_le_card hsub)
      have hS1 : S.card = 1 := by omega
      rw [hS1]
      have hcardN_r : (2 : ℝ) ≤ ((graphNeighbors G S).card : ℝ) := by exact_mod_cast hcardN
      dsimp only [α]
      linarith
  have hexp : IsBipartiteAlphaExpander G V_L V_R α := by
    rw [isBipartiteAlphaExpander_def]
    exact ⟨by norm_num, by norm_num, hbip, hdisj, huniv, hexpL, hexpR⟩
  have hedge : G.edgeSet.Nonempty :=
    ⟨s(Sum.inl 0, Sum.inr 0), by simp [G, completeBipartiteGraph_adj]⟩
  have hdeg : ∀ v, G.degree v ≤ Δ := fun v ↦ by
    rw [← G.card_neighborFinset_eq_degree]
    rcases v with a | b
    · have hsub : G.neighborFinset (Sum.inl a) ⊆ V_R := fun w hw ↦ by
        rcases w with c | d
        · simp [G, completeBipartiteGraph_adj] at hw
        · exact Finset.mem_image.mpr ⟨d, Finset.mem_univ _, rfl⟩
      exact (Finset.card_le_card hsub).trans (by omega)
    · have hsub : G.neighborFinset (Sum.inr b) ⊆ V_L := fun w hw ↦ by
        rcases w with c | d
        · exact Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩
        · simp [G, completeBipartiteGraph_adj] at hw
      exact (Finset.card_le_card hsub).trans (by omega)
  have hlam : max ((Real.exp 1 * (Δ : ℝ) ^ 2 / 0.8) ^ (1 / α)) (Real.exp (11 / α)) ≤ lam := by
    refine max_le ?_ ?_
    · have hexp1_lt : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h2_le_exp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hbase_le : Real.exp 1 * (Δ : ℝ) ^ 2 / 0.8 ≤ 14 := by
        dsimp only [Δ]; norm_num; linarith
      have hpow_eq : (1 / α : ℝ) = ((2 : ℕ) : ℝ) := by dsimp only [α]; norm_num
      rw [hpow_eq, Real.rpow_natCast]
      have h2_22 : (14 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 22 := by norm_num
      calc (Real.exp 1 * (Δ : ℝ) ^ 2 / 0.8) ^ 2
          ≤ (14 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hbase_le 2
        _ ≤ (2 : ℝ) ^ 22 := h2_22
        _ ≤ (Real.exp 1) ^ 22 := pow_le_pow_left₀ (by norm_num) h2_le_exp1 22
        _ = Real.exp 22 := by rw [← Real.exp_nat_mul]; norm_num
    · have heq : (11 / α : ℝ) = 22 := by dsimp only [α]; norm_num
      rw [heq]
  have hspmcL := hcPolymerModel_satisfiesSPMC hsL (by norm_num) hlam_pos
    (by norm_num : 1 ≤ Δ) hdeg hexpL hlam
  have hctcL := hcPolymerModel_satisfiesCTC hsL (by norm_num) hlam_pos
    (by norm_num : 1 ≤ Δ) hdeg hexpL hlam
  have hspmcR := hcPolymerModel_satisfiesSPMC hsR (by norm_num) hlam_pos
    (by norm_num : 1 ≤ Δ) hdeg hexpR hlam
  have hctcR := hcPolymerModel_satisfiesCTC hsR (by norm_num) hlam_pos
    (by norm_num : 1 ≤ Δ) hdeg hexpR hlam
  have hα_bd := hc_alpha G V_L V_R hexp hedge ((le_max_right _ _).trans hlam)
  have hcard4 : Fintype.card (Fin 2 ⊕ Fin 2) = 4 := by decide
  rw [hcard4] at hα_bd
  norm_num at hα_bd
  exact ⟨inst, hsL, hsR, hlam_pos, hexp, hedge, le_rfl, hdeg, hlam, hspmcL, hctcL, hspmcR,
    hctcR, hα_bd⟩

end NonVacuityWitness

end Papers.arxiv_2007_08293
