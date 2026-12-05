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

public import PaperLib.Computability.Complexity.Probabilistic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2007_08293.Sampling
public import Papers.arxiv_2007_08293.SelfReducibility
public import Papers.arxiv_2007_08293.Truncation
public import TauCeti.Probability.Kernel.CountableSampler

import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Truncated Sampling and Partition Function Approximation

Formalization of `thm:sampling_trunc` (`clique_truncation.tex:81-96`, `appendix.tex:687-725`) of
*Polymer Dynamics via Cliques: New Conditions for Approximations* (`arXiv:2007.08293`), proved
under standard Lean axioms and re-exporting `Sampling` (`thm:sampling`) and `SelfReducibility`
(`lemma:appx_algo`, `thm:appx_partition_function`).

## Main declarations

- Uniform `[0, 1)` oracle & truncated clique sampler: `uniformIcoMeasure`,
  `uniformIcoDrawClique`, `uniformIcoPolymerOracleAlg`, `truncCliqueEnum`, `truncCliqueSampler`,
  `measurable_truncCliqueSampler`, `truncCliqueSampler_law`.
- Truncated Gibbs sampling & counting (`thm:sampling_trunc`): `truncGibbsSamplerAlg`,
  `measurable_truncGibbsSamplerAlg_out`, `truncApproxPartitionAlg`,
  `measurable_truncApproxPartitionAlg_out`, `truncGibbsSamplerAlg_isEpsApproxDist`,
  `truncApproxPartitionAlg_isRandEpsApprox`, `sampling_trunc_of_enumBound`, `sampling_trunc`.

## Source correspondence

- `content/clique_truncation.tex`: lines 81–96
  (`thm:sampling_trunc`).
- `content/appendix.tex`: lines 687–725.

## Formalization Notes

None for the results in this module.
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2007_08293

/-! ### 4. Truncated Sampling and Partition Approximation (`thm:sampling_trunc`) -/

section TruncatedSamplingAndCounting

variable {C : Type*}

private lemma one_sub_le_one_sub_half_mul_exp_neg_half {ε : ℝ} (hε1 : ε ≤ 1) :
    1 - ε ≤ (1 - ε / 2) * Real.exp (-ε / 2) := by
  have h1 : 1 - ε / 2 ≤ Real.exp (-ε / 2) := by
    linarith [Real.add_one_le_exp (-ε / 2)]
  have h2 : 1 - ε ≤ (1 - ε / 2) * (1 - ε / 2) := by nlinarith [sq_nonneg ε]
  exact h2.trans (mul_le_mul_of_nonneg_left h1 (by linarith))

private lemma truncStepTime_le {m : ℕ} (hm : 0 < m) {po : Polynomial ℕ}
    {primTime enumT EB : ℕ} (hpo : primTime ≤ po.eval m) (hEB : enumT ≤ EB)
    {ε : {ε : ℝ // 0 < ε ∧ ε ≤ 1}} :
    let p_step : Polynomial ℕ := (Polynomial.C 4 + Polynomial.X) * (po + 1)
    enumT + (1 + enumT) * primTime + (m + 3) * primTime ≤
      p_step.eval (m * Nat.ceil (1 / ε.1)) * (1 + EB) := by
  intro p_step
  let K : ℕ := m * Nat.ceil (1 / ε.1)
  have hmK : m ≤ K := (le_mul_ceil_inv hm ε.2.1).1
  have hpoK : primTime ≤ po.eval K := hpo.trans (nat_poly_eval_mono po hmK)
  have h1 : enumT + (1 + enumT) * primTime + (m + 3) * primTime ≤
      EB + (1 + EB) * po.eval K + (K + 3) * po.eval K := by
    gcongr
  have h2 : EB + (1 + EB) * po.eval K + (K + 3) * po.eval K ≤
      (1 + EB) + (1 + EB) * po.eval K + (K + 3) * (po.eval K + 1) * (1 + EB) := by
    refine Nat.add_le_add (Nat.add_le_add (Nat.le_add_left EB 1) le_rfl) ?_
    exact (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans
      (Nat.le_mul_of_pos_right _ (Nat.add_pos_left zero_lt_one EB))
  have h3 : (1 + EB) + (1 + EB) * po.eval K + (K + 3) * (po.eval K + 1) * (1 + EB) =
      ((4 + K) * (po.eval K + 1)) * (1 + EB) := by
    ring
  have h4 : (4 + K) * (po.eval K + 1) = p_step.eval K := by
    simp only [p_step, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one]
  exact h1.trans (h2.trans (h3.trans (congrArg (· * (1 + EB)) h4)).le)

/-- Uniform probability measure on `Set.Ico (0 : ℝ) 1` induced by Lebesgue measure. -/
noncomputable def uniformIcoMeasure : Measure (Set.Ico (0 : ℝ) 1) :=
  (volume : Measure ℝ).comap (Subtype.val : Set.Ico (0 : ℝ) 1 → ℝ)

lemma uniformIcoMeasure_def :
    uniformIcoMeasure = (volume : Measure ℝ).comap (Subtype.val : Set.Ico (0 : ℝ) 1 → ℝ) := by
  rfl

/-- `uniformIcoMeasure` is a probability measure on `Set.Ico (0 : ℝ) 1`. -/
noncomputable instance instIsProbabilityMeasureUniformIcoMeasure :
    IsProbabilityMeasure uniformIcoMeasure := by
  refine ⟨?_⟩
  let ν : Measure ℕ := (PMF.pure (0 : ℕ)).toMeasure
  have hmap : uniformIcoMeasure.map ν.natSampler = ν := Measure.map_natSampler ν
  have h1 : (uniformIcoMeasure.map ν.natSampler) Set.univ = 1 := by
    rw [hmap, measure_univ]
  rwa [Measure.map_apply (Measure.measurable_natSampler ν) MeasurableSet.univ,
    Set.preimage_univ] at h1

/-- Explicit cumulative-weight uniform sampler for `Fin m` on `Set.Ico (0 : ℝ) 1`. -/
noncomputable def uniformIcoDrawClique (m : ℕ) (hm : 0 < m) : Set.Ico (0 : ℝ) 1 → Fin m :=
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  ((uniformFinPMF m hm).toMeasure).countableSampler ⟨Fin.val, Fin.val_injective⟩

lemma measurable_uniformIcoDrawClique (m : ℕ) (hm : 0 < m) :
    Measurable (uniformIcoDrawClique m hm) := by
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  dsimp only [uniformIcoDrawClique]
  exact Measure.measurable_countableSampler _ _

theorem uniformIcoDrawClique_law (m : ℕ) (hm : 0 < m) :
    Measure.map (uniformIcoDrawClique m hm) uniformIcoMeasure =
      (uniformFinPMF m hm).toMeasure := by
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [uniformIcoMeasure_def]
  dsimp only [uniformIcoDrawClique]
  exact Measure.map_countableSampler _ _

/-- `PolymerOracleAlg` on `Set.Ico (0 : ℝ) 1` using `uniformIcoMeasure` and
`uniformIcoDrawClique`. -/
noncomputable def uniformIcoPolymerOracleAlg (P : PolymerModel C) {m : ℕ}
    (Λ : CliqueCover P m) (primTime : ℕ) (hprim : ∃ p : Polynomial ℕ, primTime ≤ p.eval m) :
    PolymerOracleAlg P Λ (Set.Ico (0 : ℝ) 1) where
  stepMeasure := uniformIcoMeasure
  stepMeasure_prob := instIsProbabilityMeasureUniformIcoMeasure
  drawClique := uniformIcoDrawClique m Λ.pos
  drawClique_law := uniformIcoDrawClique_law m Λ.pos
  primTime := primTime
  primTime_poly := hprim

/-- Injective enumeration of
`RestrictedFamily (truncModel P s hne) ((truncCliqueCover P Λ s hne).clique i)` into `ℕ` sending
`∅` to `0` and `{γ}` to `1 + idx(γ)` inside `enumClique i k`. -/
noncomputable def truncCliqueEnum (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    (s : SizeFunction C) {k : ℝ} (hne : (truncSet s Set.univ k).Nonempty)
    (enumClique : Fin m → ℝ → Finset C)
    (henum_mem : ∀ i k γ, γ ∈ enumClique i k ↔ γ ∈ truncSet s (Λ.clique i) k) (i : Fin m) :
    RestrictedFamily (truncModel P s hne) ((truncCliqueCover P Λ s hne).clique i) ↪ ℕ where
  toFun Γ :=
    let _ := Classical.propDecidable (Γ.val.Nonempty)
    if h : Γ.val.Nonempty then
      1 + ((enumClique i k).equivFin ⟨h.choose.1, (henum_mem i k h.choose.1).mpr
        (mem_truncSet_iff.mpr
          ⟨(mem_truncCliqueCover_clique P Λ s hne i h.choose).mp (Γ.subset h.choose_spec),
            (mem_truncSet_iff.mp h.choose.2).2⟩)⟩).1
    else 0
  inj' := by
    classical
    intro Γ₁ Γ₂ heq
    by_cases h1 : Γ₁.val.Nonempty <;> by_cases h2 : Γ₂.val.Nonempty
    · simp only [h1, h2, ↓reduceDIte] at heq
      have hidx :
          ((enumClique i k).equivFin ⟨h1.choose.1, _⟩) =
            ((enumClique i k).equivFin ⟨h2.choose.1, _⟩) :=
        Fin.ext (Nat.add_left_cancel heq)
      have hval_eq : h1.choose.1 = h2.choose.1 :=
        congrArg (Subtype.val : ↥(enumClique i k) → C)
          ((enumClique i k).equivFin.injective hidx)
      have hch_eq : h1.choose = h2.choose := Subtype.ext hval_eq
      have hc1 : Γ₁.val.card ≤ 1 :=
        card_le_one_of_isPolymerClique ((truncCliqueCover P Λ s hne).isClique i) Γ₁
      have hc2 : Γ₂.val.card ≤ 1 :=
        card_le_one_of_isPolymerClique ((truncCliqueCover P Λ s hne).isClique i) Γ₂
      have hs1 : ({h1.choose} : Finset _) = Γ₁.val :=
        Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr h1.choose_spec)
          (by simpa [Finset.card_singleton] using hc1)
      have hs2 : ({h2.choose} : Finset _) = Γ₂.val :=
        Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr h2.choose_spec)
          (by simpa [Finset.card_singleton] using hc2)
      ext1
      rw [← hs1, ← hs2, hch_eq]
    · simp only [h1, h2, ↓reduceDIte] at heq
      omega
    · simp only [h1, h2, ↓reduceDIte] at heq
      omega
    · ext1
      rw [Finset.not_nonempty_iff_eq_empty.mp h1, Finset.not_nonempty_iff_eq_empty.mp h2]

/-- Explicit cumulative-weight sampler for `restrictedGibbsMeasure (truncModel P s hne)` on
clique `i` from `enumClique i k` (`appendix.tex:706-708`). -/
noncomputable def truncCliqueSampler (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    (s : SizeFunction C) {k : ℝ} (hne : (truncSet s Set.univ k).Nonempty)
    (enumClique : Fin m → ℝ → Finset C)
    (henum_mem : ∀ i k γ, γ ∈ enumClique i k ↔ γ ∈ truncSet s (Λ.clique i) k)
    (i : Fin m) (u : Set.Ico (0 : ℝ) 1) :
    RestrictedFamily (truncModel P s hne) ((truncCliqueCover P Λ s hne).clique i) :=
  (restrictedGibbsMeasure (truncModel P s hne)
    ((truncCliqueCover P Λ s hne).clique i)).countableSampler
    (truncCliqueEnum P Λ s hne enumClique henum_mem i) u

lemma measurable_truncCliqueSampler (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    (s : SizeFunction C) {k : ℝ} (hne : (truncSet s Set.univ k).Nonempty)
    (enumClique : Fin m → ℝ → Finset C)
    (henum_mem : ∀ i k γ, γ ∈ enumClique i k ↔ γ ∈ truncSet s (Λ.clique i) k) (i : Fin m) :
    Measurable (truncCliqueSampler P Λ s hne enumClique henum_mem i) := by
  let _ : Countable C := P.countable
  exact Measure.measurable_countableSampler _ _

theorem truncCliqueSampler_law (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    (s : SizeFunction C) {k : ℝ} (hne : (truncSet s Set.univ k).Nonempty)
    (enumClique : Fin m → ℝ → Finset C)
    (henum_mem : ∀ i k γ, γ ∈ enumClique i k ↔ γ ∈ truncSet s (Λ.clique i) k) (i : Fin m) :
    Measure.map (truncCliqueSampler P Λ s hne enumClique henum_mem i) uniformIcoMeasure =
      restrictedGibbsMeasure (truncModel P s hne) ((truncCliqueCover P Λ s hne).clique i) := by
  let _ : Countable C := P.countable
  exact Measure.map_countableSampler _ _

/-- Truncated Gibbs sampling algorithm (`thm:sampling_trunc`, `appendix.tex:689-712`) on
uniform `[0, 1)` tape space `ℕ → Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1`. -/
noncomputable def truncGibbsSamplerAlg (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    {ΩStep : Type*} [MeasurableSpace ΩStep] (ops : PolymerOracleAlg P Λ ΩStep)
    (s : SizeFunction C) (gInv : ℝ → ℝ) (B : ℝ)
    (enumClique : Fin m → ℝ → Finset C)
    (henum_mem : ∀ i k γ, γ ∈ enumClique i k ↔ γ ∈ truncSet s (Λ.clique i) k)
    (enumTime : ℝ → ℕ) (Z : ℝ) (A : ℕ) :
    Computability.ProbAlg {ε : ℝ // 0 < ε ∧ ε ≤ 1}
      (ℕ → Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1) (PolymerFamily P) where
  out ε ω :=
    let k : ℝ := gInv (2 * B * (m : ℝ) / ε.1)
    let _ := Classical.propDecidable ((truncSet s Set.univ k).Nonempty)
    if hne : (truncSet s Set.univ k).Nonempty then
      let opsT := uniformIcoPolymerOracleAlg (truncModel P s hne) (truncCliqueCover P Λ s hne)
        ops.primTime ops.primTime_poly
      let sampler := truncCliqueSampler P Λ s hne enumClique henum_mem
      truncToPolymerFamily ((cliqueDynamicsAlg (truncModel P s hne) (truncCliqueCover P Λ s hne)
        opsT sampler (fun d ↦ cliqueDynamicsStepCount m Z A (d.1 / 2)) 0).out ε ω)
    else ∅
  time ε _ :=
    let k : ℝ := gInv (2 * B * (m : ℝ) / ε.1)
    let stepT : ℕ := enumTime k + (1 + enumTime k) * ops.primTime + (m + 3) * ops.primTime
    cliqueDynamicsStepCount m Z A (ε.1 / 2) * stepT + 1

/-- Measurability of `(truncGibbsSamplerAlg ...).out ε`. -/
theorem measurable_truncGibbsSamplerAlg_out (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    {ΩStep : Type*} [MeasurableSpace ΩStep] (ops : PolymerOracleAlg P Λ ΩStep)
    (s : SizeFunction C) (gInv : ℝ → ℝ) (B : ℝ)
    (enumClique : Fin m → ℝ → Finset C)
    (henum_mem : ∀ i k γ, γ ∈ enumClique i k ↔ γ ∈ truncSet s (Λ.clique i) k)
    (enumTime : ℝ → ℕ) (Z : ℝ) (A : ℕ) (ε : {ε : ℝ // 0 < ε ∧ ε ≤ 1}) :
    Measurable
      ((truncGibbsSamplerAlg P Λ ops s gInv B enumClique henum_mem enumTime Z A).out ε) := by
  let _ : Countable C := P.countable
  dsimp only [truncGibbsSamplerAlg]
  split_ifs with hne
  · refine (measurable_of_countable _).comp ?_
    exact measurable_cliqueDynamicsAlg_out (truncModel P s hne) (truncCliqueCover P Λ s hne) _
      (measurable_uniformIcoDrawClique m Λ.pos)
      (measurable_truncCliqueSampler P Λ s hne enumClique henum_mem) _ _ ε
  · exact measurable_const

/-- Truncated partition-function approximation algorithm (`thm:sampling_trunc`,
`appendix.tex:714-724`) on uniform `[0, 1)` tape space
`(Fin m × ℕ) → (ℕ → Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1)`. -/
noncomputable def truncApproxPartitionAlg (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    {ΩStep : Type*} [MeasurableSpace ΩStep] (ops : PolymerOracleAlg P Λ ΩStep)
    (s : SizeFunction C) (gInv : ℝ → ℝ) (B : ℝ)
    (enumClique : Fin m → ℝ → Finset C)
    (henum_mem : ∀ i k γ, γ ∈ enumClique i k ↔ γ ∈ truncSet s (Λ.clique i) k)
    (enumTime : ℝ → ℕ) (Z : ℝ) (A : ℕ) :
    Computability.ProbAlg {ε : ℝ // 0 < ε ∧ ε ≤ 1}
      ((Fin m × ℕ) → (ℕ → Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1)) ℝ where
  out ε ω :=
    let k : ℝ := gInv (2 * B * (m : ℝ) / ε.1)
    let ε2 : {δ : ℝ // 0 < δ ∧ δ ≤ 1} := ⟨ε.1 / 2, div_pos ε.2.1 two_pos, by linarith [ε.2.2]⟩
    let _ := Classical.propDecidable ((truncSet s Set.univ k).Nonempty)
    if hne : (truncSet s Set.univ k).Nonempty then
      let opsT := uniformIcoPolymerOracleAlg (truncModel P s hne) (truncCliqueCover P Λ s hne)
        ops.primTime ops.primTime_poly
      let sampler := truncCliqueSampler P Λ s hne enumClique henum_mem
      (approxPartitionAlg (truncModel P s hne) (truncCliqueCover P Λ s hne) opsT sampler
        0 Z A).out ε2 ω
    else 1
  time ε _ :=
    let k : ℝ := gInv (2 * B * (m : ℝ) / ε.1)
    let s0 := Nat.ceil (1 + 125 * max 1 Z * (m : ℝ) / (ε.1 / 2) ^ 2)
    let t0 := cliqueDynamicsStepCount m (max 1 Z) A ((ε.1 / 2) / (5 * max 1 Z * (m : ℝ)))
    let stepT : ℕ := enumTime k + (1 + enumTime k) * ops.primTime + (m + 3) * ops.primTime
    m * s0 * (t0 * stepT + (m + 2) * ops.primTime) + 1

/-- Measurability of `(truncApproxPartitionAlg ...).out ε`. -/
theorem measurable_truncApproxPartitionAlg_out (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    {ΩStep : Type*} [MeasurableSpace ΩStep] (ops : PolymerOracleAlg P Λ ΩStep)
    (s : SizeFunction C) (gInv : ℝ → ℝ) (B : ℝ)
    (enumClique : Fin m → ℝ → Finset C)
    (henum_mem : ∀ i k γ, γ ∈ enumClique i k ↔ γ ∈ truncSet s (Λ.clique i) k)
    (enumTime : ℝ → ℕ) (Z : ℝ) (A : ℕ) (ε : {ε : ℝ // 0 < ε ∧ ε ≤ 1}) :
    Measurable
      ((truncApproxPartitionAlg P Λ ops s gInv B enumClique henum_mem enumTime Z A).out ε) := by
  dsimp only [truncApproxPartitionAlg]
  split_ifs with hne
  · exact measurable_approxPartitionAlg_out (truncModel P s hne) (truncCliqueCover P Λ s hne) _
      (measurable_uniformIcoDrawClique m Λ.pos)
      (measurable_truncCliqueSampler P Λ s hne enumClique henum_mem) _ _ _ _
  · exact measurable_const

/-- Correctness of `truncGibbsSamplerAlg` (`thm:sampling_trunc`). -/
theorem truncGibbsSamplerAlg_isEpsApproxDist (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    {f : C → ℝ} (hf : SatisfiesPMC P f) {ΩStep : Type*} [MeasurableSpace ΩStep]
    (ops : PolymerOracleAlg P Λ ΩStep) (s : SizeFunction C) {g gInv : ℝ → ℝ} {B : ℝ}
    (hctc : ∀ i : Fin m, SatisfiesCTC P (Λ.clique i) s g gInv B)
    (enumClique : Fin m → ℝ → Finset C)
    (henum_mem : ∀ i k γ, γ ∈ enumClique i k ↔ γ ∈ truncSet s (Λ.clique i) k)
    (enumTime : ℝ → ℕ) {Z : ℝ} {A : ℕ} (hz : zMax P Λ ≤ Z)
    (hf_bnd : ∀ γ, Real.exp (-(A : ℝ)) ≤ f γ ∧ f γ ≤ Real.exp (A : ℝ))
    (ε : {ε : ℝ // 0 < ε ∧ ε ≤ 1}) :
    let μ := Measure.infinitePi (fun _ : ℕ ↦ uniformIcoMeasure.prod uniformIcoMeasure)
    IsEpsApproxDist (gibbsMeasure P)
      (Measure.map
        ((truncGibbsSamplerAlg P Λ ops s gInv B enumClique henum_mem enumTime Z A).out ε) μ)
      ε.1 := by
  intro μ
  let _ : Countable C := P.countable
  let k : ℝ := gInv (2 * B * (m : ℝ) / ε.1)
  have hε2_pos : 0 < ε.1 / 2 := div_pos ε.2.1 two_pos
  have hk_eq : gInv (B * (m : ℝ) / (ε.1 / 2)) ≤ k := by
    rw [show B * (m : ℝ) / (ε.1 / 2) = 2 * B * (m : ℝ) / ε.1 by ring]
  have htrunc := model_truncation P Λ s k (ε.1 / 2) hε2_pos hctc hk_eq
  dsimp only [truncGibbsSamplerAlg]
  split_ifs with hne
  · let P' := truncModel P s hne
    let Λ' := truncCliqueCover P Λ s hne
    let opsT := uniformIcoPolymerOracleAlg P' Λ' ops.primTime ops.primTime_poly
    let sampler := truncCliqueSampler P Λ s hne enumClique henum_mem
    let algInner := cliqueDynamicsAlg P' Λ' opsT sampler
      (fun d ↦ cliqueDynamicsStepCount m Z A (d.1 / 2)) 0
    let alg2 := cliqueDynamicsAlg P' Λ' opsT sampler (fun d ↦ cliqueDynamicsStepCount m Z A d.1) 0
    let ε2 : {δ : ℝ // 0 < δ ∧ δ ≤ 1} := ⟨ε.1 / 2, hε2_pos, by linarith [ε.2.2]⟩
    have hout_eq : algInner.out ε = alg2.out ε2 := by
      funext ω
      rw [cliqueDynamicsAlg_out, cliqueDynamicsAlg_out]
    have hinner_meas : Measurable (algInner.out ε) :=
      measurable_cliqueDynamicsAlg_out P' Λ' opsT (measurable_uniformIcoDrawClique m Λ.pos)
        (measurable_truncCliqueSampler P Λ s hne enumClique henum_mem) _ 0 ε
    have htrunc_meas :
        Measurable (truncToPolymerFamily (P := P) (s := s) (k := k) (hne := hne)) :=
      measurable_of_countable _
    have hcomp_map :
        Measure.map (fun ω ↦ truncToPolymerFamily (algInner.out ε ω)) μ =
          (Measure.map (algInner.out ε) μ).map truncToPolymerFamily :=
      (Measure.map_map htrunc_meas hinner_meas).symm
    have hinner_eps : IsEpsApproxDist (gibbsMeasure P') (Measure.map (algInner.out ε) μ)
        (ε.1 / 2) := by
      rw [hout_eq]
      exact sampling_from_gibbs_explicit P' Λ' (truncModel_satisfiesPMC hf s hne) opsT sampler
        (truncCliqueSampler_law P Λ s hne enumClique henum_mem)
        ((zMax_truncModel_le P Λ s hne).trans hz) (fun γ ↦ hf_bnd γ.1)
        (fun d ↦ cliqueDynamicsStepCount m Z A d.1) (fun _ ↦ le_rfl) 0 ε2
    have h_prob_alg : IsProbabilityMeasure (Measure.map (algInner.out ε) μ) :=
      (Measure.isProbabilityMeasure_map_iff hinner_meas.aemeasurable).mpr inferInstance
    have h_prob_trunc :
        IsProbabilityMeasure ((gibbsMeasure P').map truncToPolymerFamily) :=
      (Measure.isProbabilityMeasure_map_iff htrunc_meas.aemeasurable).mpr inferInstance
    have htri := probTvDist_triangle (gibbsMeasure P)
      ((gibbsMeasure P').map truncToPolymerFamily)
      ((Measure.map (algInner.out ε) μ).map truncToPolymerFamily)
    have htv1 : probTvDist (gibbsMeasure P) ((gibbsMeasure P').map truncToPolymerFamily) ≤
        ε.1 / 2 := by
      rw [gibbsMeasure_truncModel_map P s hne]
      exact htrunc.2.2
    have htv2 : probTvDist ((gibbsMeasure P').map truncToPolymerFamily)
        ((Measure.map (algInner.out ε) μ).map truncToPolymerFamily) ≤ ε.1 / 2 :=
      (probTvDist_map_truncToPolymerFamily_le P s hne (gibbsMeasure P')
        (Measure.map (algInner.out ε) μ)).trans (isEpsApproxDist_iff.mp hinner_eps)
    rw [isEpsApproxDist_iff, hcomp_map]
    exact htri.trans (by linarith)
  · have hemp : truncSet s Set.univ k = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hmap : Measure.map (fun _ : ℕ → Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 ↦
        (∅ : PolymerFamily P)) μ = Measure.dirac (∅ : PolymerFamily P) := by
      simp
    rw [isEpsApproxDist_iff, hmap, ← restrictedGibbsMeasure_empty_map P, ← hemp]
    exact htrunc.2.2.trans (by linarith [ε.2.1])

/-- Correctness of `truncApproxPartitionAlg` (`thm:sampling_trunc`). -/
theorem truncApproxPartitionAlg_isRandEpsApprox (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    {f : C → ℝ} (hf : SatisfiesPMC P f) {ΩStep : Type*} [MeasurableSpace ΩStep]
    (ops : PolymerOracleAlg P Λ ΩStep) (s : SizeFunction C) {g gInv : ℝ → ℝ} {B : ℝ}
    (hctc : ∀ i : Fin m, SatisfiesCTC P (Λ.clique i) s g gInv B)
    (enumClique : Fin m → ℝ → Finset C)
    (henum_mem : ∀ i k γ, γ ∈ enumClique i k ↔ γ ∈ truncSet s (Λ.clique i) k)
    (enumTime : ℝ → ℕ) {Z : ℝ} {A : ℕ} (hz : zMax P Λ ≤ Z)
    (hf_bnd : ∀ γ, Real.exp (-(A : ℝ)) ≤ f γ ∧ f γ ≤ Real.exp (A : ℝ))
    (ε : {ε : ℝ // 0 < ε ∧ ε ≤ 1}) :
    let μ := Measure.infinitePi (fun _ : Fin m × ℕ ↦
      Measure.infinitePi (fun _ : ℕ ↦ uniformIcoMeasure.prod uniformIcoMeasure))
    IsRandEpsApprox μ
      ((truncApproxPartitionAlg P Λ ops s gInv B enumClique henum_mem enumTime Z A).out ε)
      (partitionFunction P) ε.1 := by
  intro μ
  let _ : Countable C := P.countable
  let k : ℝ := gInv (2 * B * (m : ℝ) / ε.1)
  have hε2_pos : 0 < ε.1 / 2 := div_pos ε.2.1 two_pos
  have hk_eq : gInv (B * (m : ℝ) / (ε.1 / 2)) ≤ k := by
    rw [show B * (m : ℝ) / (ε.1 / 2) = 2 * B * (m : ℝ) / ε.1 by ring]
  have htrunc := model_truncation P Λ s k (ε.1 / 2) hε2_pos hctc hk_eq
  have hZ_pos : 0 < partitionFunction P := partitionFunction_pos P
  have hZk_lo : Real.exp (-(ε.1 / 2)) * partitionFunction P ≤
      restrictedPartitionFunction P (truncSet s Set.univ k) :=
    (le_div_iff₀ hZ_pos).mp htrunc.1
  have hZk_hi : restrictedPartitionFunction P (truncSet s Set.univ k) ≤ partitionFunction P := by
    rw [← div_le_one hZ_pos]
    exact htrunc.2.1
  have h1_sub : 1 - ε.1 ≤ (1 - ε.1 / 2) * Real.exp (-(ε.1 / 2)) := by
    rw [show -(ε.1 / 2) = -ε.1 / 2 by ring]
    exact one_sub_le_one_sub_half_mul_exp_neg_half ε.2.2
  dsimp only [truncApproxPartitionAlg]
  split_ifs with hne
  · let P' := truncModel P s hne
    let Λ' := truncCliqueCover P Λ s hne
    let opsT := uniformIcoPolymerOracleAlg P' Λ' ops.primTime ops.primTime_poly
    let _ : IsProbabilityMeasure opsT.stepMeasure := opsT.stepMeasure_prob
    let sampler := truncCliqueSampler P Λ s hne enumClique henum_mem
    let ε2 : {δ : ℝ // 0 < δ ∧ δ ≤ 1} := ⟨ε.1 / 2, hε2_pos, by linarith [ε.2.2]⟩
    have hrand := appx_partition_function_explicit P' Λ' (truncModel_satisfiesPMC hf s hne)
      opsT sampler (truncCliqueSampler_law P Λ s hne enumClique henum_mem)
      ((zMax_truncModel_le P Λ s hne).trans hz) (fun γ ↦ hf_bnd γ.1) 0 ε2
    rw [isRandEpsApprox_iff] at hrand ⊢
    refine hrand.trans (measureReal_mono (h₂ := measure_ne_top _ _) fun ω hω ↦ ?_)
    rw [partitionFunction_truncModel_eq P s hne] at hω
    have hlo : (1 - ε.1) * partitionFunction P ≤
        (approxPartitionAlg P' Λ' opsT sampler 0 Z A).out ε2 ω := by
      calc (1 - ε.1) * partitionFunction P
          ≤ ((1 - ε.1 / 2) * Real.exp (-(ε.1 / 2))) * partitionFunction P :=
            mul_le_mul_of_nonneg_right h1_sub hZ_pos.le
        _ = (1 - ε.1 / 2) * (Real.exp (-(ε.1 / 2)) * partitionFunction P) := by ring
        _ ≤ (1 - ε.1 / 2) * restrictedPartitionFunction P (truncSet s Set.univ k) :=
            mul_le_mul_of_nonneg_left hZk_lo (by linarith [ε.2.2])
        _ ≤ (approxPartitionAlg P' Λ' opsT sampler 0 Z A).out ε2 ω := hω.1
    have hhi : (approxPartitionAlg P' Λ' opsT sampler 0 Z A).out ε2 ω ≤
        (1 + ε.1) * partitionFunction P := by
      calc (approxPartitionAlg P' Λ' opsT sampler 0 Z A).out ε2 ω
          ≤ (1 + ε.1 / 2) * restrictedPartitionFunction P (truncSet s Set.univ k) := hω.2
        _ ≤ (1 + ε.1 / 2) * partitionFunction P :=
            mul_le_mul_of_nonneg_left hZk_hi (by positivity)
        _ ≤ (1 + ε.1) * partitionFunction P :=
            mul_le_mul_of_nonneg_right (by linarith [ε.2.1]) hZ_pos.le
    exact ⟨hlo, hhi⟩
  · have hemp : truncSet s Set.univ k = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    rw [hemp, restrictedPartitionFunction_empty] at hZk_lo hZk_hi
    have hlo : (1 - ε.1) * partitionFunction P ≤ 1 := by
      calc (1 - ε.1) * partitionFunction P
          ≤ ((1 - ε.1 / 2) * Real.exp (-(ε.1 / 2))) * partitionFunction P :=
            mul_le_mul_of_nonneg_right h1_sub hZ_pos.le
        _ ≤ 1 * (Real.exp (-(ε.1 / 2)) * partitionFunction P) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_right (by linarith [ε.2.1]) (by positivity)
        _ ≤ 1 := by linarith
    have hhi : (1 : ℝ) ≤ (1 + ε.1) * partitionFunction P := by
      nlinarith [ε.2.1]
    rw [isRandEpsApprox_iff]
    have hset : {ω : (Fin m × ℕ) → (ℕ → Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1) |
        (1 - ε.1) * partitionFunction P ≤ 1 ∧ 1 ≤ (1 + ε.1) * partitionFunction P} =
        Set.univ := by
      ext ω
      simp [hlo, hhi]
    rw [hset, probReal_univ]
    norm_num

/-- Uniform truncated sampling and partition-function theorem parameterized by an arbitrary
enumeration-time bound `enumBound : ℝ → ℕ` (`thm:sampling_trunc`, `clique_truncation.tex:81-96`,
`appendix.tex:687-725`): given polynomial bounds `pf`, `pz`, `po`, there exist uniform polynomials
`pg`, `pa` such that the explicit truncated algorithms `truncGibbsSamplerAlg` and
`truncApproxPartitionAlg` are measurable, achieve the target approximation guarantees, and run in
time `≤ poly(m * ⌈1 / ε⌉) * (1 + enumBound (2 * B * m / ε))`. -/
theorem sampling_trunc_of_enumBound (pf pz po : Polynomial ℕ) :
    ∃ pg pa : Polynomial ℕ, ∀ {C : Type*} (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
      {f : C → ℝ},
      SatisfiesPMC P f →
      (∀ γ, Real.exp (-((pf.eval m : ℕ) : ℝ)) ≤ f γ ∧ f γ ≤ Real.exp ((pf.eval m : ℕ) : ℝ)) →
      zMax P Λ ≤ ((pz.eval m : ℕ) : ℝ) →
      ∀ {ΩStep : Type*} [MeasurableSpace ΩStep] (ops : PolymerOracleAlg P Λ ΩStep),
        ops.primTime ≤ po.eval m →
        ∀ (s : SizeFunction C) {g gInv : ℝ → ℝ} {B : ℝ},
          (∀ i : Fin m, SatisfiesCTC P (Λ.clique i) s g gInv B) →
          ∀ (enumClique : Fin m → ℝ → Finset C)
            (henum_mem : ∀ i k γ, γ ∈ enumClique i k ↔ γ ∈ truncSet s (Λ.clique i) k)
            (enumTime : ℝ → ℕ) (enumBound : ℝ → ℕ),
            (∀ x : ℝ, 0 < x → enumTime (gInv x) ≤ enumBound x) →
            let μG := Measure.infinitePi (fun _ : ℕ ↦ uniformIcoMeasure.prod uniformIcoMeasure)
            let μA := Measure.infinitePi (fun _ : Fin m × ℕ ↦ μG)
            let gibbsAlg := truncGibbsSamplerAlg P Λ ops s gInv B enumClique henum_mem enumTime
              ((pz.eval m : ℕ) : ℝ) (pf.eval m)
            let partAlg := truncApproxPartitionAlg P Λ ops s gInv B enumClique henum_mem enumTime
              ((pz.eval m : ℕ) : ℝ) (pf.eval m)
            (∀ ε, Measurable (gibbsAlg.out ε)) ∧
            (∀ ε, IsEpsApproxDist (gibbsMeasure P) (Measure.map (gibbsAlg.out ε) μG) ε.1) ∧
            (∀ ε ω, gibbsAlg.time ε ω ≤
              pg.eval (m * Nat.ceil (1 / ε.1)) * (1 + enumBound (2 * B * (m : ℝ) / ε.1))) ∧
            (∀ ε, Measurable (partAlg.out ε)) ∧
            (∀ ε, IsRandEpsApprox μA (partAlg.out ε) (partitionFunction P) ε.1) ∧
            (∀ ε ω, partAlg.time ε ω ≤
              pa.eval (m * Nat.ceil (1 / ε.1)) * (1 + enumBound (2 * B * (m : ℝ) / ε.1))) := by
  obtain ⟨p_steps, hp_steps⟩ := cliqueDynamicsStepCount_le_poly pz pf
  obtain ⟨p0, hp0⟩ := approxPartitionAlg_time_le_poly pz pf (Polynomial.C 1) po
  let p_step : Polynomial ℕ := (Polynomial.C 4 + Polynomial.X) * (po + 1)
  let pg : Polynomial ℕ := p_steps * Polynomial.C 2 * p_step + 1
  let pa : Polynomial ℕ := p0.comp (Polynomial.C 2 * Polynomial.X) * (p_step + 1) + 1
  refine ⟨pg, pa, fun {C} P {m} Λ {f} hf hpf hpz {ΩStep} _ ops hpo s {g gInv B} hctc enumClique
    henum_mem enumTime enumBound henum_bound ↦ ?_⟩
  intro μG μA gibbsAlg partAlg
  have hB_pos : 0 < B := (satisfiesCTC_iff.mp (hctc ⟨0, Λ.pos⟩)).2.2.2.2.1
  let Z : ℝ := ((pz.eval m : ℕ) : ℝ)
  refine ⟨
    measurable_truncGibbsSamplerAlg_out P Λ ops s gInv B enumClique henum_mem enumTime _ _,
    truncGibbsSamplerAlg_isEpsApproxDist P Λ hf ops s hctc enumClique henum_mem enumTime hpz hpf,
    fun ε ω ↦ ?_,
    measurable_truncApproxPartitionAlg_out P Λ ops s gInv B enumClique henum_mem enumTime _ _,
    truncApproxPartitionAlg_isRandEpsApprox P Λ hf ops s hctc enumClique henum_mem enumTime hpz hpf,
    fun ε ω ↦ ?_⟩
  · let K : ℕ := m * Nat.ceil (1 / ε.1)
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr Λ.pos
    have hx_pos : 0 < 2 * B * (m : ℝ) / ε.1 :=
      div_pos (mul_pos (mul_pos two_pos hB_pos) hm_pos) ε.2.1
    have henum_le : enumTime (gInv (2 * B * (m : ℝ) / ε.1)) ≤
        enumBound (2 * B * (m : ℝ) / ε.1) := henum_bound _ hx_pos
    let EB := enumBound (2 * B * (m : ℝ) / ε.1)
    have hstepT := truncStepTime_le Λ.pos hpo henum_le (ε := ε)
    have hsteps_half :
        cliqueDynamicsStepCount m Z (pf.eval m) (ε.1 / 2) ≤ p_steps.eval K * 2 := by
      have hceil_half : Nat.ceil (1 / (ε.1 / 2)) ≤ 2 * Nat.ceil (1 / ε.1) := by
        have h1 : 1 / (ε.1 / 2) ≤ ((2 * Nat.ceil (1 / ε.1) : ℕ) : ℝ) := by
          have hc := Nat.le_ceil (1 / ε.1)
          rw [show (1 / (ε.1 / 2) : ℝ) = 2 * (1 / ε.1) by ring]
          push_cast
          linarith
        exact Nat.ceil_le.mpr h1
      have hp_eps := hp_steps Λ.pos (Z := Z) le_rfl (A := pf.eval m) le_rfl ε
      have h2 := Nat.mul_le_mul_left
        (27 * m ^ 3 * Nat.ceil (max 1 Z) *
          (2 * m ^ 2 * Nat.ceil (max 1 Z) ^ 2 + 2 * pf.eval m + 2) ^ 2)
        hceil_half
      rw [← cliqueDynamicsStepCount_def] at h2
      have hswap :
          27 * m ^ 3 * Nat.ceil (max 1 Z) *
              (2 * m ^ 2 * Nat.ceil (max 1 Z) ^ 2 + 2 * pf.eval m + 2) ^ 2 *
              (2 * Nat.ceil (1 / ε.1)) =
            cliqueDynamicsStepCount m Z (pf.eval m) ε.1 * 2 := by
        rw [cliqueDynamicsStepCount_def]; ring
      rw [hswap] at h2
      exact h2.trans (Nat.mul_le_mul_right 2 hp_eps)
    change cliqueDynamicsStepCount m Z (pf.eval m) (ε.1 / 2) * _ + 1 ≤ pg.eval K * (1 + EB)
    have hmul :
        cliqueDynamicsStepCount m Z (pf.eval m) (ε.1 / 2) *
            (enumTime (gInv (2 * B * (m : ℝ) / ε.1)) +
              (1 + enumTime (gInv (2 * B * (m : ℝ) / ε.1))) * ops.primTime +
              (m + 3) * ops.primTime) ≤
          (p_steps.eval K * 2 * p_step.eval K) * (1 + EB) := by
      calc _ ≤ (p_steps.eval K * 2) * (p_step.eval K * (1 + EB)) :=
              Nat.mul_le_mul hsteps_half hstepT
        _ = (p_steps.eval K * 2 * p_step.eval K) * (1 + EB) := by ring
    have h1 : 1 ≤ 1 * (1 + EB) := Nat.le_mul_of_pos_right 1 (Nat.add_pos_left zero_lt_one EB)
    simp only [pg, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_one]
    linarith
  · let K : ℕ := m * Nat.ceil (1 / ε.1)
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr Λ.pos
    have hx_pos : 0 < 2 * B * (m : ℝ) / ε.1 :=
      div_pos (mul_pos (mul_pos two_pos hB_pos) hm_pos) ε.2.1
    have henum_le : enumTime (gInv (2 * B * (m : ℝ) / ε.1)) ≤
        enumBound (2 * B * (m : ℝ) / ε.1) := henum_bound _ hx_pos
    let EB := enumBound (2 * B * (m : ℝ) / ε.1)
    have hstepT := truncStepTime_le Λ.pos hpo henum_le (ε := ε)
    let ε2 : {δ : ℝ // 0 < δ ∧ δ ≤ 1} := ⟨ε.1 / 2, div_pos ε.2.1 two_pos, by linarith [ε.2.2]⟩
    have hceil_half : m * Nat.ceil (1 / ε2.1) ≤ 2 * K := by
      have h1 : 1 / ε2.1 ≤ ((2 * Nat.ceil (1 / ε.1) : ℕ) : ℝ) := by
        have hc := Nat.le_ceil (1 / ε.1)
        change 1 / (ε.1 / 2) ≤ _
        rw [show (1 / (ε.1 / 2) : ℝ) = 2 * (1 / ε.1) by ring]
        push_cast
        linarith
      calc m * Nat.ceil (1 / ε2.1) ≤ m * (2 * Nat.ceil (1 / ε.1)) :=
            Nat.mul_le_mul_left m (Nat.ceil_le.mpr h1)
        _ = 2 * K := by ring
    have hp0_le :
        m * Nat.ceil (1 / ε2.1) ≤ 2 * K →
          m * Nat.ceil (1 + 125 * max 1 Z * (m : ℝ) / ε2.1 ^ 2) *
              (cliqueDynamicsStepCount m (max 1 Z) (pf.eval m)
                  (ε2.1 / (5 * max 1 Z * (m : ℝ))) * 1 +
                (m + 2) * ops.primTime) ≤
            (p0.comp (Polynomial.C 2 * Polynomial.X)).eval K := fun hm2 ↦ by
      have hcomp : p0.eval (2 * K) = (p0.comp (Polynomial.C 2 * Polynomial.X)).eval K := by
        simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      exact (hp0 Λ.pos (Z := Z) le_rfl (A := pf.eval m) le_rfl (stepTime := 1) (by simp) hpo ε2)
        |>.trans ((nat_poly_eval_mono p0 hm2).trans_eq hcomp)
    let s0 := Nat.ceil (1 + 125 * max 1 Z * (m : ℝ) / (ε.1 / 2) ^ 2)
    let t0 := cliqueDynamicsStepCount m (max 1 Z) (pf.eval m) ((ε.1 / 2) / (5 * max 1 Z * (m : ℝ)))
    let stepT := enumTime (gInv (2 * B * (m : ℝ) / ε.1)) +
      (1 + enumTime (gInv (2 * B * (m : ℝ) / ε.1))) * ops.primTime + (m + 3) * ops.primTime
    have hinner_eb :
        t0 * stepT + (m + 2) * ops.primTime ≤
          (t0 * 1 + (m + 2) * ops.primTime) * (p_step.eval K + 1) * (1 + EB) := by
      have hprim_le :
          (m + 2) * ops.primTime ≤
            (m + 2) * ops.primTime * ((p_step.eval K + 1) * (1 + EB)) :=
        Nat.le_mul_of_pos_right _
          (Nat.mul_pos (Nat.add_pos_right _ zero_lt_one) (Nat.add_pos_left zero_lt_one EB))
      have ht_le :
          t0 * stepT ≤ t0 * ((p_step.eval K + 1) * (1 + EB)) :=
        Nat.mul_le_mul_left t0
          (hstepT.trans (Nat.mul_le_mul_right (1 + EB) (Nat.le_succ (p_step.eval K))))
      calc t0 * stepT + (m + 2) * ops.primTime
          ≤ t0 * ((p_step.eval K + 1) * (1 + EB)) +
              (m + 2) * ops.primTime * ((p_step.eval K + 1) * (1 + EB)) :=
            Nat.add_le_add ht_le hprim_le
        _ = (t0 * 1 + (m + 2) * ops.primTime) * (p_step.eval K + 1) * (1 + EB) := by ring
    have hbody :
        m * s0 * (t0 * stepT + (m + 2) * ops.primTime) ≤
          ((p0.comp (Polynomial.C 2 * Polynomial.X)).eval K * (p_step.eval K + 1)) * (1 + EB) := by
      calc m * s0 * (t0 * stepT + (m + 2) * ops.primTime)
          ≤ m * s0 * ((t0 * 1 + (m + 2) * ops.primTime) * (p_step.eval K + 1) * (1 + EB)) :=
            Nat.mul_le_mul_left (m * s0) hinner_eb
        _ = (m * s0 * (t0 * 1 + (m + 2) * ops.primTime)) * (p_step.eval K + 1) * (1 + EB) := by
            ring
        _ ≤ ((p0.comp (Polynomial.C 2 * Polynomial.X)).eval K * (p_step.eval K + 1)) *
              (1 + EB) := by
            exact Nat.mul_le_mul_right (1 + EB)
              (Nat.mul_le_mul_right (p_step.eval K + 1) (hp0_le hceil_half))
    have h1 : 1 ≤ 1 * (1 + EB) := Nat.le_mul_of_pos_right 1 (Nat.add_pos_left zero_lt_one EB)
    change m * s0 * (t0 * stepT + (m + 2) * ops.primTime) + 1 ≤ pa.eval K * (1 + EB)
    simp only [pa, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one]
    linarith

/-- Uniform truncated sampling and partition function approximation theorem (`thm:sampling_trunc`,
`clique_truncation.tex:81-96`, `appendix.tex:687-725`): given polynomial bounds `pf`, `pz`, `po`,
`pb`, `pt` on the PMC weights, clique partition functions, oracle primitives, CTC parameter `B`,
and clique enumeration time `enumTime (gInv x) ≤ pt.eval ⌈x⌉`, there exist uniform polynomials
`qg`, `qa` such that the explicit truncated algorithms `truncGibbsSamplerAlg` and
`truncApproxPartitionAlg` are measurable, achieve the target approximation guarantees, and run in
time `≤ qg.eval (m * ⌈1 / ε⌉)` and `≤ qa.eval (m * ⌈1 / ε⌉)`. -/
theorem sampling_trunc (pf pz po pb pt : Polynomial ℕ) :
    ∃ qg qa : Polynomial ℕ, ∀ {C : Type*} (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
      {f : C → ℝ},
      SatisfiesPMC P f →
      (∀ γ, Real.exp (-((pf.eval m : ℕ) : ℝ)) ≤ f γ ∧ f γ ≤ Real.exp ((pf.eval m : ℕ) : ℝ)) →
      zMax P Λ ≤ ((pz.eval m : ℕ) : ℝ) →
      ∀ {ΩStep : Type*} [MeasurableSpace ΩStep] (ops : PolymerOracleAlg P Λ ΩStep),
        ops.primTime ≤ po.eval m →
        ∀ (s : SizeFunction C) {g gInv : ℝ → ℝ} {B : ℝ},
          (∀ i : Fin m, SatisfiesCTC P (Λ.clique i) s g gInv B) →
          B ≤ ((pb.eval m : ℕ) : ℝ) →
          ∀ (enumClique : Fin m → ℝ → Finset C)
            (henum_mem : ∀ i k γ, γ ∈ enumClique i k ↔ γ ∈ truncSet s (Λ.clique i) k)
            (enumTime : ℝ → ℕ),
            (∀ x : ℝ, 0 < x → enumTime (gInv x) ≤ pt.eval (Nat.ceil x)) →
            let μG := Measure.infinitePi (fun _ : ℕ ↦ uniformIcoMeasure.prod uniformIcoMeasure)
            let μA := Measure.infinitePi (fun _ : Fin m × ℕ ↦ μG)
            let gibbsAlg := truncGibbsSamplerAlg P Λ ops s gInv B enumClique henum_mem enumTime
              ((pz.eval m : ℕ) : ℝ) (pf.eval m)
            let partAlg := truncApproxPartitionAlg P Λ ops s gInv B enumClique henum_mem enumTime
              ((pz.eval m : ℕ) : ℝ) (pf.eval m)
            (∀ ε, Measurable (gibbsAlg.out ε)) ∧
            (∀ ε, IsEpsApproxDist (gibbsMeasure P) (Measure.map (gibbsAlg.out ε) μG) ε.1) ∧
            (∀ ε ω, gibbsAlg.time ε ω ≤ qg.eval (m * Nat.ceil (1 / ε.1))) ∧
            (∀ ε, Measurable (partAlg.out ε)) ∧
            (∀ ε, IsRandEpsApprox μA (partAlg.out ε) (partitionFunction P) ε.1) ∧
            (∀ ε ω, partAlg.time ε ω ≤ qa.eval (m * Nat.ceil (1 / ε.1))) := by
  obtain ⟨pg, pa, hbound⟩ := sampling_trunc_of_enumBound pf pz po
  let p_arg : Polynomial ℕ := Polynomial.C 2 * pb * Polynomial.X ^ 2 + 1
  let p_eb : Polynomial ℕ := 1 + pt.comp p_arg
  refine ⟨pg * p_eb, pa * p_eb, fun {C} P {m} Λ {f} hf hpf hpz {ΩStep} _ ops hpo s {g gInv B} hctc
    hpb enumClique henum_mem enumTime hpt ↦ ?_⟩
  obtain ⟨hgibbs_meas, hgibbs_dist, hgibbs_time, hpart_meas, hpart_approx, hpart_time⟩ :=
    hbound P Λ hf hpf hpz ops hpo s hctc enumClique henum_mem enumTime
      (fun x ↦ pt.eval (Nat.ceil x)) hpt
  have heb_le : ∀ ε : {ε : ℝ // 0 < ε ∧ ε ≤ 1},
      1 + pt.eval (Nat.ceil (2 * B * (m : ℝ) / ε.1)) ≤ p_eb.eval (m * Nat.ceil (1 / ε.1)) := by
    intro ε
    let K : ℕ := m * Nat.ceil (1 / ε.1)
    have ⟨hmK, hεK⟩ := le_mul_ceil_inv Λ.pos ε.2.1
    have harg_le : Nat.ceil (2 * B * (m : ℝ) / ε.1) ≤ p_arg.eval K := by
      have h1 : 2 * B * (m : ℝ) / ε.1 ≤
          ((2 * pb.eval m * m * Nat.ceil (1 / ε.1) + 1 : ℕ) : ℝ) := by
        have hceil := Nat.le_ceil (1 / ε.1)
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
        have hB_nn : 0 ≤ B := (satisfiesCTC_iff.mp (hctc ⟨0, Λ.pos⟩)).2.2.2.2.1.le
        push_cast
        have hmul : 2 * B * (m : ℝ) / ε.1 ≤
            2 * ((pb.eval m : ℕ) : ℝ) * (m : ℝ) * (Nat.ceil (1 / ε.1) : ℝ) := by
          rw [div_eq_mul_one_div]
          exact mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpb (by norm_num)) hm0)
            hceil (one_div_nonneg.mpr ε.2.1.le) (by positivity)
        linarith
      refine (Nat.ceil_le.mpr h1).trans ?_
      simp only [p_arg, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      have hpbK : pb.eval m ≤ pb.eval K := nat_poly_eval_mono pb hmK
      have hpow : m * Nat.ceil (1 / ε.1) ≤ K ^ 2 := by
        calc m * Nat.ceil (1 / ε.1) ≤ K * K := Nat.mul_le_mul hmK hεK
          _ = K ^ 2 := by ring
      calc 2 * pb.eval m * m * Nat.ceil (1 / ε.1) + 1
          = 2 * pb.eval m * (m * Nat.ceil (1 / ε.1)) + 1 := by ring
        _ ≤ 2 * pb.eval K * K ^ 2 + 1 := by gcongr
    simp only [p_eb, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_comp]
    exact Nat.add_le_add_left (nat_poly_eval_mono pt harg_le) 1
  refine ⟨hgibbs_meas, hgibbs_dist, fun ε ω ↦ ?_, hpart_meas, hpart_approx, fun ε ω ↦ ?_⟩
  · rw [Polynomial.eval_mul]
    exact (hgibbs_time ε ω).trans (Nat.mul_le_mul_left _ (heb_le ε))
  · rw [Polynomial.eval_mul]
    exact (hpart_time ε ω).trans (Nat.mul_le_mul_left _ (heb_le ε))

end TruncatedSamplingAndCounting

end Papers.arxiv_2007_08293
