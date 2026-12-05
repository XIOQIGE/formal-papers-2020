module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Shalev, Amichai Painsky, Irad
   Ben-Gal, "Neural Joint Entropy Estimation", arXiv:2012.11197 (v1),
   https://arxiv.org/abs/2012.11197v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_11197.Consistency
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Neural Joint Entropy Estimation: Variational CE, Algorithmic Estimators, and Sequences

Formalization of Sections III.C, IV.E, V, V.A, and V.D of "Neural Joint Entropy Estimation"
(`arXiv:2012.11197v1`):

1. **Unconditional variational cross-entropy attainment and empirical convergence** (Section III.C):
   compactness characterization of `uncondCEBound = shannonEntropyRVReal` and strong/in-measure
   convergence of `empiricalUncondCEEst` over compact parameter spaces.
2. **Algorithmic MI, CMI, and TE consistency** (Section IV.E): empirical-infimum estimators
   `njeeMIAlgoEst`, `cnjeeCMIAlgoEst`, and `cnjeeTEAlgoEst` and their `IsStronglyConsistentApprox`
   guarantees.
3. **Radix (`b`-ary) large-alphabet encoding invariance** (Section V.A): exact entropy preservation
   and strong consistency of `NJEE` on binary (`b = 2`) and ternary (`b = 3`) digit encodings of
   `Fin (b ^ d)` and bounded alphabets `Fin K` (`K ≤ b ^ d`, in particular `10^5 ≤ 2^17` and
   `10^5 ≤ 3^11`), plus exact uniform alphabet entropy `log K`.
4. **Two-hidden-layer ReLU ANN, three-level financial return quantization, and 5-day lag LSTM/TE**
   (Sections V and V.D): depth-3 `50`-node ReLU `probOfANN` architecture, `Fin 3` return
   quantization, `lagWindow` 5-day sequences (`k = l = 4`), `transferEntropyRVReal` nonnegativity,
   `cnjeeTEAlgoEst` consistency, and a 5-day `LstmSoftmaxClassifier 1 50 50 3` witness.

## Main declarations

- Variational CE: `uncondCE_continuousOn`, `uncondCEBound_eq_shannonEntropyRVReal_iff`,
  `ae_tendsto_empiricalUncondCEEst_of_isCompact`,
  `tendstoInMeasure_empiricalUncondCEEst_of_isCompact`.
- Algorithmic estimators: `njeeMIAlgoEst`, `cnjeeCMIAlgoEst`, `cnjeeTEAlgoEst`,
  `njeeMIAlgoEst_plugIn_stronglyConsistentApprox`, `cnjeeCMIAlgoEst_stronglyConsistentApprox`,
  `cnjeeTEAlgoEst_stronglyConsistentApprox`.
- Radix representation & large alphabets: `radixEncode`, `shannonEntropyRVReal_radixEncode`,
  `radixEmbed`, `radixEmbed_injective`, `shannonEntropyRVReal_radixEmbed`,
  `njeeEstimator_radix_stronglyConsistentApprox`, `njeeAlgoEst_radix_stronglyConsistentApprox`,
  `njeeAlgoEst_radixEmbed_stronglyConsistentApprox`, `largeAlphabet_binary_card_le`,
  `largeAlphabet_ternary_card_le`, `shannonEntropyRVReal_uniform_fin`.
- Feedforward 2x50 ReLU, financial quantization & 5-day lag TE/LSTM:
  `exists_twoLayer50ReLU_probOfANN`, `priceReturnQuantize`, `measurable_priceReturnQuantize`,
  `transferEntropyRVReal_priceReturnQuantize_nonneg`,
  `cnjeeTEAlgoEst_priceReturnQuantize_stronglyConsistentApprox`,
  `exists_lstmSoftmaxClassifier_5day_witness`, `exists_variationalAndQuant_witness`.

## Source correspondence (`main.tex`)

- Section III.C:
  `uncondCEBound_eq_shannonEntropyRVReal_iff`, `ae_tendsto_empiricalUncondCEEst_of_isCompact`.
- Section IV.E:
  `njeeMIAlgoEst`, `cnjeeCMIAlgoEst`, `cnjeeTEAlgoEst`, and consistency theorems.
- Section V (`main.tex:522`, two 50-node ReLU hidden layers): `exists_twoLayer50ReLU_probOfANN`.
- Section V.A (binary/ternary `10^5` representation & uniform study): `radixEncode`,
  `radixEmbed`, `shannonEntropyRVReal_radixEmbed`,
  `njeeAlgoEst_radixEmbed_stronglyConsistentApprox`, `largeAlphabet_binary_card_le`,
  `largeAlphabet_ternary_card_le`, `shannonEntropyRVReal_uniform_fin`.
- Section V.D (three-level quantization, 5-day lag TE, and `LstmSoftmaxClassifier 1 50 50 3`):
  `priceReturnQuantize`, `transferEntropyRVReal_priceReturnQuantize_nonneg`,
  `cnjeeTEAlgoEst_priceReturnQuantize_stronglyConsistentApprox`,
  `exists_lstmSoftmaxClassifier_5day_witness`.

## Formalization Notes

None for the results in this module. (As noted in `README.md`, `main.tex:527` lists Zipf
parameters `\alpha = 1, 2` in prose whereas Figure 1 (`univariate_entropy.png`) plots
`Zipf(0.5)` and `Zipf(1)`.)
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter

namespace Papers.arxiv_2012_11197

/-! ### 1. Variational Cross-Entropy Attainment and Empirical Convergence -/

section UncondVariationalCE

private lemma sum_map_real_singleton_eq_one_app {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] :
    ∑ a : α, μ.real {a} = 1 := by
  rw [← probReal_univ (μ := μ), Measure.real, ← Finset.coe_univ, ← sum_measure_singleton,
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _]
  rfl

private lemma uncondCE_eq_crossEntropySimplex {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} (hX : AEMeasurable X P) (q : α → ℝ) :
    uncondCE P X q = crossEntropySimplex (fun a ↦ (P.map X).real {a}) q := by
  let f : α → ℝ := fun a ↦ -Real.log (q a)
  rw [uncondCE_def, crossEntropySimplex_def]
  change ∫ ω, f (X ω) ∂P = _
  rw [← integral_map hX Measurable.of_discrete.aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  dsimp only [f]
  rw [smul_eq_mul]
  ring

/-- Continuity of `θ ↦ uncondCE P X (T θ)` on `Θ` when `θ ↦ T θ a` is continuous and strictly
positive on `Θ`. -/
theorem uncondCE_continuousOn {Ω α P_param : Type*} [MeasurableSpace Ω] [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [TopologicalSpace P_param]
    {Θ : Set P_param} {T : P_param → α → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} (hX : AEMeasurable X P)
    (hcont : ∀ a : α, ContinuousOn (fun θ ↦ T θ a) Θ)
    (hpos : ∀ θ ∈ Θ, ∀ a : α, 0 < T θ a) :
    ContinuousOn (fun θ ↦ uncondCE P X (T θ)) Θ := by
  let _ : Fintype α := Fintype.ofFinite α
  have heq : (fun θ ↦ uncondCE P X (T θ)) =
      fun θ ↦ ∑ a : α, -(P.map X).real {a} * Real.log (T θ a) :=
    funext fun θ ↦ (uncondCE_eq_crossEntropySimplex hX (T θ)).trans (crossEntropySimplex_def _ _)
  rw [heq]
  refine continuousOn_finsetSum Finset.univ fun a _ ↦ continuousOn_const.mul ?_
  exact ContinuousOn.log (hcont a) fun θ hθ ↦ (hpos θ hθ a).ne'

/-- **Variational cross-entropy equality characterization**: on a nonempty compact parameter set `Θ`
with continuous positive-simplex parameterization `T`, `H_Θ(X) = H(X)` if and only if the true law
`P.map X` is realized by `T θ` for some `θ ∈ Θ`. -/
theorem uncondCEBound_eq_shannonEntropyRVReal_iff {Ω α P_param : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] [TopologicalSpace P_param]
    {Θ : Set P_param} (hΘ : IsCompact Θ) (hΘ_ne : Θ.Nonempty) {T : P_param → α → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} (hX : AEMeasurable X P)
    (hcont : ∀ a : α, ContinuousOn (fun θ ↦ T θ a) Θ)
    (hpos : ∀ θ ∈ Θ, ∀ a : α, 0 < T θ a) (hsum : ∀ θ ∈ Θ, ∑ a : α, T θ a = 1) :
    uncondCEBound Θ T P X = InformationTheory.shannonEntropyRVReal X P ↔
      ∃ θ ∈ Θ, ∀ a : α, (P.map X).real {a} = T θ a := by
  have hp_sum : ∑ a : α, (P.map X).real {a} = 1 := sum_map_real_singleton_eq_one_app (P.map X)
  have hce_eq : ∀ θ ∈ Θ, uncondCE P X (T θ) = InformationTheory.shannonEntropyRVReal X P ↔
      ∀ a : α, (P.map X).real {a} = T θ a := fun θ hθ ↦ by
    rw [uncondCE_eq_crossEntropySimplex hX (T θ), InformationTheory.shannonEntropyRVReal_def,
      InformationTheory.shannonEntropyReal_def, eq_comm,
      shannonEntropy_eq_crossEntropySimplex_iff (fun _ ↦ measureReal_nonneg) (hpos θ hθ)
        hp_sum (hsum θ hθ), funext_iff]
  constructor
  · intro heq
    have hcont_ce : ContinuousOn (fun θ ↦ uncondCE P X (T θ)) Θ :=
      uncondCE_continuousOn hX hcont hpos
    obtain ⟨θ₀, hθ₀, hmin⟩ := hΘ.exists_isMinOn hΘ_ne hcont_ce
    have hbdd : BddBelow ((fun θ ↦ uncondCE P X (T θ)) '' Θ) :=
      (hΘ.image_of_continuousOn hcont_ce).bddBelow
    have hinf_eq : uncondCEBound Θ T P X = uncondCE P X (T θ₀) := by
      rw [uncondCEBound_def]
      exact le_antisymm (csInf_le hbdd ⟨θ₀, hθ₀, rfl⟩)
        (le_csInf (hΘ_ne.image _) fun _ hmem ↦ by
          rcases hmem with ⟨θ, hθ, rfl⟩
          exact hmin hθ)
    refine ⟨θ₀, hθ₀, (hce_eq θ₀ hθ₀).mp ?_⟩
    linarith
  · rintro ⟨θ, hθ, hmatch⟩
    refine le_antisymm ?_ (shannonEntropyRVReal_le_uncondCEBound hΘ_ne hX hpos hsum)
    have hbdd : BddBelow ((fun θ' ↦ uncondCE P X (T θ')) '' Θ) :=
      (hΘ.image_of_continuousOn (uncondCE_continuousOn hX hcont hpos)).bddBelow
    have hle : uncondCEBound Θ T P X ≤ uncondCE P X (T θ) :=
      csInf_le hbdd ⟨θ, hθ, rfl⟩
    rw [(hce_eq θ hθ).mpr hmatch] at hle
    exact hle

/-- Almost-sure convergence of the empirical unconditional variational CE estimator
`empiricalUncondCEEst` to `uncondCEBound` over a nonempty compact parameter set `Θ`. -/
theorem ae_tendsto_empiricalUncondCEEst_of_isCompact {Ω α P_param : Type*} [MeasurableSpace Ω]
    [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α] [PseudoMetricSpace P_param]
    {Θ : Set P_param} (hΘ : IsCompact Θ) (hΘ_ne : Θ.Nonempty) {T : P_param → α → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → α}
    (hX_meas : ∀ k, Measurable (X k))
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (hcont : ∀ a : α, ContinuousOn (fun θ ↦ T θ a) Θ)
    (hpos : ∀ θ ∈ Θ, ∀ a : α, 0 < T θ a) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ empiricalUncondCEEst Θ T (fun i ↦ X i ω) n) atTop
      (𝓝 (uncondCEBound Θ T μ (X 0))) := by
  let _ : Fintype α := Fintype.ofFinite α
  have hlog_cont : ∀ a : α, ContinuousOn (fun θ ↦ -Real.log (T θ a)) Θ := fun a ↦
    (ContinuousOn.log (hcont a) fun θ hθ ↦ (hpos θ hθ a).ne').neg
  have hbd : ∃ η₀ : ℝ, ∀ θ ∈ Θ, ∀ a : α, |-Real.log (T θ a)| ≤ η₀ := by
    rcases Θ.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, fun _ h ↦ False.elim h⟩
    · have hmax : ∀ a : α, ∃ θ₀ ∈ Θ, IsMaxOn (fun θ ↦ |-Real.log (T θ a)|) Θ θ₀ := fun a ↦
        hΘ.exists_isMaxOn hne (hlog_cont a).abs
      choose θ_max hθ_max using hmax
      rcases isEmpty_or_nonempty α with hα | _
      · exact ⟨0, fun _ _ a ↦ hα.elim a⟩
      · refine ⟨Finset.univ.sup' Finset.univ_nonempty (fun a ↦ |-Real.log (T (θ_max a) a)|),
          fun θ hθ a ↦ ((hθ_max a).2 hθ).trans
            (Finset.le_sup' (fun a' ↦ |-Real.log (T (θ_max a') a')|) (Finset.mem_univ a))⟩
  obtain ⟨η₀, hη₀⟩ := hbd
  have hulln := ae_tendsto_sSup_empMean_sub_integral_of_isCompact hΘ hX_meas hindep hident
    (f := fun θ a ↦ -Real.log (T θ a)) hlog_cont (fun _ _ ↦ Measurable.of_discrete)
    hη₀ (integrable_const η₀)
  have hpop_cont : ContinuousOn (fun θ ↦ uncondCE μ (X 0) (T θ)) Θ :=
    uncondCE_continuousOn (hX_meas 0).aemeasurable hcont hpos
  filter_upwards [hulln] with ω hω
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) ?_ hω)
  intro n
  have hemp_cont : ContinuousOn (fun θ ↦ empiricalUncondCE (fun i ↦ X i ω) (T θ) n) Θ := by
    simp only [empiricalUncondCE_def]
    exact continuousOn_const.mul (continuousOn_finsetSum _ fun i _ ↦ hlog_cont (X i ω))
  simpa only [Real.norm_eq_abs, empiricalUncondCEEst_def, uncondCEBound_def,
    empiricalUncondCE_def, uncondCE_def] using
    abs_sInf_image_sub_sInf_image_le_sSup hΘ hΘ_ne hemp_cont hpop_cont

/-- Convergence in probability of `empiricalUncondCEEst` to `uncondCEBound` over a nonempty
compact parameter set `Θ`. -/
theorem tendstoInMeasure_empiricalUncondCEEst_of_isCompact {Ω α P_param : Type*}
    [MeasurableSpace Ω] [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [PseudoMetricSpace P_param] {Θ : Set P_param} (hΘ : IsCompact Θ) (hΘ_ne : Θ.Nonempty)
    {T : P_param → α → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → α}
    (hX_meas : ∀ k, Measurable (X k))
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (hcont : ∀ a : α, ContinuousOn (fun θ ↦ T θ a) Θ)
    (hpos : ∀ θ ∈ Θ, ∀ a : α, 0 < T θ a) :
    TendstoInMeasure μ (fun (n : ℕ) ω ↦ empiricalUncondCEEst Θ T (fun i ↦ X i ω) n) atTop
      (fun _ ↦ uncondCEBound Θ T μ (X 0)) := by
  let _ : Fintype α := Fintype.ofFinite α
  refine MeasureTheory.tendstoInMeasure_of_tendsto_ae (fun n ↦ ?_)
    (ae_tendsto_empiricalUncondCEEst_of_isCompact hΘ hΘ_ne hX_meas hindep hident hcont hpos)
  simpa only [empiricalUncondCEEst_def, empiricalUncondCE_def] using
    (measurable_sInf_empMean_of_isCompact hΘ hX_meas
      (f := fun θ a ↦ -Real.log (T θ a))
      (fun a ↦ (ContinuousOn.log (hcont a) fun θ hθ ↦ (hpos θ hθ a).ne').neg)
      (fun _ _ ↦ Measurable.of_discrete) n).aestronglyMeasurable

end UncondVariationalCE

/-! ### 2. Algorithmic MI, CMI, and Transfer Entropy Estimators -/

section AlgorithmicEstimators

/-- Algorithmic `NJEE`-based mutual information estimator minimizing empirical classifier
cross-entropies over parameter sets `Θ_marg` and `Θ_cond`. -/
def njeeMIAlgoEst {d_x d_y : ℕ} [NeZero d_x] {a : Fin d_x → ℕ}
    {P_marg P_cond : Fin d_x → Type*}
    (h1Est : (ℕ → Fin (a 0)) → ℕ → ℝ)
    (Θ_marg : ∀ m : Fin d_x, Set (P_marg m))
    (G_marg : ∀ m : Fin d_x, P_marg m → (Fin m.1 → ℝ) → Fin (a m) → ℝ)
    (Θ_cond : ∀ m : Fin d_x, Set (P_cond m))
    (G_cond : ∀ m : Fin d_x, P_cond m → (Fin (d_y + m.1) → ℝ) → Fin (a m) → ℝ)
    (X : ℕ → ∀ m : Fin d_x, Fin (a m)) (Y : ℕ → Fin d_y → ℝ) (n : ℕ) : ℝ :=
  njeeAlgoEst h1Est Θ_marg G_marg X n - cnjeeAlgoEst Θ_cond G_cond X Y n

lemma njeeMIAlgoEst_def {d_x d_y : ℕ} [NeZero d_x] {a : Fin d_x → ℕ}
    {P_marg P_cond : Fin d_x → Type*}
    (h1Est : (ℕ → Fin (a 0)) → ℕ → ℝ)
    (Θ_marg : ∀ m : Fin d_x, Set (P_marg m))
    (G_marg : ∀ m : Fin d_x, P_marg m → (Fin m.1 → ℝ) → Fin (a m) → ℝ)
    (Θ_cond : ∀ m : Fin d_x, Set (P_cond m))
    (G_cond : ∀ m : Fin d_x, P_cond m → (Fin (d_y + m.1) → ℝ) → Fin (a m) → ℝ)
    (X : ℕ → ∀ m : Fin d_x, Fin (a m)) (Y : ℕ → Fin d_y → ℝ) (n : ℕ) :
    njeeMIAlgoEst h1Est Θ_marg G_marg Θ_cond G_cond X Y n =
      njeeAlgoEst h1Est Θ_marg G_marg X n - cnjeeAlgoEst Θ_cond G_cond X Y n := rfl

/-- Algorithmic `C-NJEE` conditional mutual information estimator minimizing empirical classifier
cross-entropies over parameter sets `Θ_Z` and `Θ_ZY`. -/
def cnjeeCMIAlgoEst {d_x d_y d_z : ℕ} {a : Fin d_x → ℕ} {P_Z P_ZY : Fin d_x → Type*}
    (Θ_Z : ∀ m : Fin d_x, Set (P_Z m))
    (G_Z : ∀ m : Fin d_x, P_Z m → (Fin (d_z + m.1) → ℝ) → Fin (a m) → ℝ)
    (Θ_ZY : ∀ m : Fin d_x, Set (P_ZY m))
    (G_ZY : ∀ m : Fin d_x, P_ZY m → (Fin (d_z + (d_y + m.1)) → ℝ) → Fin (a m) → ℝ)
    (X : ℕ → ∀ m : Fin d_x, Fin (a m)) (Y : ℕ → Fin d_y → ℝ) (Z : ℕ → Fin d_z → ℝ)
    (n : ℕ) : ℝ :=
  cnjeeAlgoEst Θ_Z G_Z X Z n - ∑ m : Fin d_x, sInf ((fun θ ↦ empiricalClassifierCE
    (fun i ↦ condTwoPrefixFinReal m (Z i) (Y i) (X i)) (fun i ↦ X i m) (G_ZY m θ) n) '' Θ_ZY m)

lemma cnjeeCMIAlgoEst_def {d_x d_y d_z : ℕ} {a : Fin d_x → ℕ} {P_Z P_ZY : Fin d_x → Type*}
    (Θ_Z : ∀ m : Fin d_x, Set (P_Z m))
    (G_Z : ∀ m : Fin d_x, P_Z m → (Fin (d_z + m.1) → ℝ) → Fin (a m) → ℝ)
    (Θ_ZY : ∀ m : Fin d_x, Set (P_ZY m))
    (G_ZY : ∀ m : Fin d_x, P_ZY m → (Fin (d_z + (d_y + m.1)) → ℝ) → Fin (a m) → ℝ)
    (X : ℕ → ∀ m : Fin d_x, Fin (a m)) (Y : ℕ → Fin d_y → ℝ) (Z : ℕ → Fin d_z → ℝ)
    (n : ℕ) :
    cnjeeCMIAlgoEst Θ_Z G_Z Θ_ZY G_ZY X Y Z n =
      cnjeeAlgoEst Θ_Z G_Z X Z n - ∑ m : Fin d_x, sInf ((fun θ ↦ empiricalClassifierCE
        (fun i ↦ condTwoPrefixFinReal m (Z i) (Y i) (X i)) (fun i ↦ X i m) (G_ZY m θ) n) ''
          Θ_ZY m) := rfl

/-- Algorithmic `C-NJEE` transfer entropy estimator. -/
def cnjeeTEAlgoEst {d_y k l d_x d_y' : ℕ} {b : Fin d_y → ℕ}
    {P_Yp P_both : Fin d_y → Type*}
    (Θ_Yp : ∀ m : Fin d_y, Set (P_Yp m))
    (G_Yp : ∀ m : Fin d_y, P_Yp m → (Fin ((l + 1) * d_y' + m.1) → ℝ) → Fin (b m) → ℝ)
    (Θ_both : ∀ m : Fin d_y, Set (P_both m))
    (G_both : ∀ m : Fin d_y, P_both m →
      (Fin ((l + 1) * d_y' + ((k + 1) * d_x + m.1)) → ℝ) → Fin (b m) → ℝ)
    (Y_future : ℕ → ∀ m : Fin d_y, Fin (b m)) (X_past : ℕ → Fin (k + 1) → Fin d_x → ℝ)
    (Y_past : ℕ → Fin (l + 1) → Fin d_y' → ℝ) (n : ℕ) : ℝ :=
  cnjeeCMIAlgoEst Θ_Yp G_Yp Θ_both G_both Y_future
    (fun i ↦ flattenSeq (X_past i)) (fun i ↦ flattenSeq (Y_past i)) n

lemma cnjeeTEAlgoEst_def {d_y k l d_x d_y' : ℕ} {b : Fin d_y → ℕ}
    {P_Yp P_both : Fin d_y → Type*}
    (Θ_Yp : ∀ m : Fin d_y, Set (P_Yp m))
    (G_Yp : ∀ m : Fin d_y, P_Yp m → (Fin ((l + 1) * d_y' + m.1) → ℝ) → Fin (b m) → ℝ)
    (Θ_both : ∀ m : Fin d_y, Set (P_both m))
    (G_both : ∀ m : Fin d_y, P_both m →
      (Fin ((l + 1) * d_y' + ((k + 1) * d_x + m.1)) → ℝ) → Fin (b m) → ℝ)
    (Y_future : ℕ → ∀ m : Fin d_y, Fin (b m)) (X_past : ℕ → Fin (k + 1) → Fin d_x → ℝ)
    (Y_past : ℕ → Fin (l + 1) → Fin d_y' → ℝ) (n : ℕ) :
    cnjeeTEAlgoEst Θ_Yp G_Yp Θ_both G_both Y_future X_past Y_past n =
      cnjeeCMIAlgoEst Θ_Yp G_Yp Θ_both G_both Y_future
        (fun i ↦ flattenSeq (X_past i)) (fun i ↦ flattenSeq (Y_past i)) n := rfl

private lemma cnjeeAlgoEst_reassoc_append {d_x d_y d_z : ℕ} {a : Fin d_x → ℕ}
    (κ : ∀ _ : Fin d_x, ℕ × ℝ)
    (X : ℕ → ∀ m : Fin d_x, Fin (a m)) (Y : ℕ → Fin d_y → ℝ) (Z : ℕ → Fin d_z → ℝ) (n : ℕ) :
    (∑ m : Fin d_x, sInf ((fun θ ↦ empiricalClassifierCE
      (fun i ↦ condTwoPrefixFinReal m (Z i) (Y i) (X i)) (fun i ↦ X i m)
      (SoftmaxClassifierNet.paramProb (d_z + (d_y + m.1)) (κ m).1 (a m) Real.sigmoid θ) n) ''
        paramBox (SoftmaxClassifierNet.paramDim (d_z + (d_y + m.1)) (κ m).1 (a m)) (κ m).2)) =
      cnjeeAlgoEst
        (fun m ↦ paramBox (SoftmaxClassifierNet.paramDim ((d_z + d_y) + m.1) (κ m).1 (a m))
          (κ m).2)
        (fun m ↦ SoftmaxClassifierNet.paramProb ((d_z + d_y) + m.1) (κ m).1 (a m) Real.sigmoid)
        X (fun i ↦ Fin.append (Z i) (Y i)) n := by
  rw [cnjeeAlgoEst_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hcast : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂)
      (u : ℕ → Fin k₁ → ℝ) (v : ℕ → Fin k₂ → ℝ) (R : ℝ) (N_hid : ℕ),
      (∀ i j, u i (Fin.cast hk.symm j) = v i j) →
      sInf ((fun θ ↦ empiricalClassifierCE u (fun i ↦ X i m)
        (SoftmaxClassifierNet.paramProb k₁ N_hid (a m) Real.sigmoid θ) n) ''
          paramBox (SoftmaxClassifierNet.paramDim k₁ N_hid (a m)) R) =
      sInf ((fun θ ↦ empiricalClassifierCE v (fun i ↦ X i m)
        (SoftmaxClassifierNet.paramProb k₂ N_hid (a m) Real.sigmoid θ) n) ''
          paramBox (SoftmaxClassifierNet.paramDim k₂ N_hid (a m)) R) := by
    intro k₁ k₂ hk
    subst hk
    intro u v R N_hid huv
    have huv' : u = v := funext fun i ↦ funext fun j ↦ by simpa using huv i j
    rw [huv']
  refine hcast (d_z + (d_y + m.1)) ((d_z + d_y) + m.1) (add_assoc _ _ _).symm _ _ _ _
    fun i j ↦ ?_
  simpa [condTwoPrefixFinReal_def, condPrefixFinReal_def] using
    congrFun (Fin.append_assoc (Z i) (Y i) (prefixFinReal m (X i))).symm j

/-- **Algorithmic `NJEE` mutual-information approximation** using `plugInEntropyEst` and compact
`paramBox` empirical cross-entropy minimization. -/
theorem njeeMIAlgoEst_plugIn_stronglyConsistentApprox {Ω β : Type*} [MeasurableSpace Ω]
    [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {d_x d_y : ℕ} [NeZero d_x] {a : Fin d_x → ℕ} [∀ m, NeZero (a m)]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ∀ m : Fin d_x, Fin (a m)} {Y : ℕ → Ω → β}
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y k))
    (hindep : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X j ω, Y j ω)) μ)
    (hident : ∀ k, IdentDistrib (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) μ μ)
    (φY : β → Fin d_y → ℝ) (hφY : Function.Injective φY) :
    IsStronglyConsistentApprox μ
      (fun (κ : (∀ _ : Fin d_x, ℕ × ℝ) × (∀ _ : Fin d_x, ℕ × ℝ)) (n : ℕ) (ω : Ω) ↦
        njeeMIAlgoEst plugInEntropyEst
          (fun m ↦ paramBox (SoftmaxClassifierNet.paramDim m.1 (κ.1 m).1 (a m)) (κ.1 m).2)
          (fun m ↦ SoftmaxClassifierNet.paramProb m.1 (κ.1 m).1 (a m) Real.sigmoid)
          (fun m ↦ paramBox (SoftmaxClassifierNet.paramDim (d_y + m.1) (κ.2 m).1 (a m))
            (κ.2 m).2)
          (fun m ↦ SoftmaxClassifierNet.paramProb (d_y + m.1) (κ.2 m).1 (a m) Real.sigmoid)
          (fun i ↦ X i ω) (fun i ↦ φY (Y i ω)) n)
      (mutualInfoReal (X 0) (Y 0) μ) := by
  let _ : Fintype β := Fintype.ofFinite β
  have hX_indep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ :=
    fun _ _ hij ↦ (hindep hij).comp measurable_fst measurable_fst
  have hX_ident : ∀ k, IdentDistrib (X k) (X 0) μ μ :=
    fun k ↦ (hident k).comp measurable_fst
  have hX0 : AEMeasurable (X 0) μ := (hX_meas 0).aemeasurable
  have hY0 : AEMeasurable (Y 0) μ := (hY_meas 0).aemeasurable
  intro ε hε δ hδ C hC
  obtain ⟨κ₁, hκ₁⟩ := njeeAlgoEst_plugIn_stronglyConsistentApprox hX_meas hX_indep hX_ident
    (ε / 2) (half_pos hε) (δ / 2) (half_pos hδ) C hC
  obtain ⟨κ₂, hκ₂⟩ := cnjeeAlgoEst_stronglyConsistentApprox hX_meas hY_meas hindep hident
    φY hφY (ε / 2) (half_pos hε) (δ / 2) (half_pos hδ) C hC
  refine ⟨(κ₁, κ₂), ?_⟩
  filter_upwards [hκ₁, hκ₂] with ω ⟨N₁, hN₁⟩ ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have h1 := hN₁ n (le_trans (le_max_left _ _) hn)
  have h2 := hN₂ n (le_trans (le_max_right _ _) hn)
  rw [mutualInfoReal_eq_entropy_sub_condEntropy hX0 hY0, njeeMIAlgoEst_def]
  calc |InformationTheory.shannonEntropyRVReal (X 0) μ -
          InformationTheory.condEntropyRVReal (X 0) (Y 0) μ -
          (njeeAlgoEst plugInEntropyEst
            (fun m ↦ paramBox (SoftmaxClassifierNet.paramDim m.1 (κ₁ m).1 (a m)) (κ₁ m).2)
            (fun m ↦ SoftmaxClassifierNet.paramProb m.1 (κ₁ m).1 (a m) Real.sigmoid)
            (fun i ↦ X i ω) n -
           cnjeeAlgoEst
            (fun m ↦ paramBox (SoftmaxClassifierNet.paramDim (d_y + m.1) (κ₂ m).1 (a m))
              (κ₂ m).2)
            (fun m ↦ SoftmaxClassifierNet.paramProb (d_y + m.1) (κ₂ m).1 (a m) Real.sigmoid)
            (fun i ↦ X i ω) (fun i ↦ φY (Y i ω)) n)|
      ≤ |InformationTheory.shannonEntropyRVReal (X 0) μ -
            njeeAlgoEst plugInEntropyEst
              (fun m ↦ paramBox (SoftmaxClassifierNet.paramDim m.1 (κ₁ m).1 (a m)) (κ₁ m).2)
              (fun m ↦ SoftmaxClassifierNet.paramProb m.1 (κ₁ m).1 (a m) Real.sigmoid)
              (fun i ↦ X i ω) n| +
          |InformationTheory.condEntropyRVReal (X 0) (Y 0) μ -
            cnjeeAlgoEst
              (fun m ↦ paramBox (SoftmaxClassifierNet.paramDim (d_y + m.1) (κ₂ m).1 (a m))
                (κ₂ m).2)
              (fun m ↦ SoftmaxClassifierNet.paramProb (d_y + m.1) (κ₂ m).1 (a m) Real.sigmoid)
              (fun i ↦ X i ω) (fun i ↦ φY (Y i ω)) n| := by
        rw [show InformationTheory.shannonEntropyRVReal (X 0) μ -
              InformationTheory.condEntropyRVReal (X 0) (Y 0) μ -
              (njeeAlgoEst plugInEntropyEst
                (fun m ↦ paramBox (SoftmaxClassifierNet.paramDim m.1 (κ₁ m).1 (a m)) (κ₁ m).2)
                (fun m ↦ SoftmaxClassifierNet.paramProb m.1 (κ₁ m).1 (a m) Real.sigmoid)
                (fun i ↦ X i ω) n -
               cnjeeAlgoEst
                (fun m ↦ paramBox (SoftmaxClassifierNet.paramDim (d_y + m.1) (κ₂ m).1 (a m))
                  (κ₂ m).2)
                (fun m ↦ SoftmaxClassifierNet.paramProb (d_y + m.1) (κ₂ m).1 (a m) Real.sigmoid)
                (fun i ↦ X i ω) (fun i ↦ φY (Y i ω)) n) =
            (InformationTheory.shannonEntropyRVReal (X 0) μ -
              njeeAlgoEst plugInEntropyEst
                (fun m ↦ paramBox (SoftmaxClassifierNet.paramDim m.1 (κ₁ m).1 (a m)) (κ₁ m).2)
                (fun m ↦ SoftmaxClassifierNet.paramProb m.1 (κ₁ m).1 (a m) Real.sigmoid)
                (fun i ↦ X i ω) n) -
            (InformationTheory.condEntropyRVReal (X 0) (Y 0) μ -
              cnjeeAlgoEst
                (fun m ↦ paramBox (SoftmaxClassifierNet.paramDim (d_y + m.1) (κ₂ m).1 (a m))
                  (κ₂ m).2)
                (fun m ↦ SoftmaxClassifierNet.paramProb (d_y + m.1) (κ₂ m).1 (a m) Real.sigmoid)
                (fun i ↦ X i ω) (fun i ↦ φY (Y i ω)) n) by ring]
        exact abs_sub _ _
    _ ≤ (C * (ε / 2) + δ / 2) + (C * (ε / 2) + δ / 2) := add_le_add h1 h2
    _ = C * ε + δ := by ring

/-- **Algorithmic `C-NJEE` conditional mutual-information strong consistency** under compact
`paramBox` empirical cross-entropy minimization. -/
theorem cnjeeCMIAlgoEst_stronglyConsistentApprox {Ω β γ : Type*} [MeasurableSpace Ω]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {d_x d_y d_z : ℕ} {a : Fin d_x → ℕ} [∀ m, NeZero (a m)]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ∀ m : Fin d_x, Fin (a m)} {Y : ℕ → Ω → β} {Z : ℕ → Ω → γ}
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y k))
    (hZ_meas : ∀ k, Measurable (Z k))
    (hindep : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (X i ω, (Y i ω, Z i ω))) (fun ω ↦ (X j ω, (Y j ω, Z j ω))) μ)
    (hident : ∀ k,
      IdentDistrib (fun ω ↦ (X k ω, (Y k ω, Z k ω))) (fun ω ↦ (X 0 ω, (Y 0 ω, Z 0 ω))) μ μ)
    (φY : β → Fin d_y → ℝ) (hφY : Function.Injective φY)
    (φZ : γ → Fin d_z → ℝ) (hφZ : Function.Injective φZ) :
    IsStronglyConsistentApprox μ
      (fun (κ : (∀ _ : Fin d_x, ℕ × ℝ) × (∀ _ : Fin d_x, ℕ × ℝ)) (n : ℕ) (ω : Ω) ↦
        cnjeeCMIAlgoEst
          (fun m ↦ paramBox (SoftmaxClassifierNet.paramDim (d_z + m.1) (κ.1 m).1 (a m))
            (κ.1 m).2)
          (fun m ↦ SoftmaxClassifierNet.paramProb (d_z + m.1) (κ.1 m).1 (a m) Real.sigmoid)
          (fun m ↦ paramBox (SoftmaxClassifierNet.paramDim (d_z + (d_y + m.1)) (κ.2 m).1 (a m))
            (κ.2 m).2)
          (fun m ↦ SoftmaxClassifierNet.paramProb (d_z + (d_y + m.1)) (κ.2 m).1 (a m)
            Real.sigmoid)
          (fun i ↦ X i ω) (fun i ↦ φY (Y i ω)) (fun i ↦ φZ (Z i ω)) n)
      (InformationTheory.condMutualInfoRVReal (X 0) (Y 0) (Z 0) μ) := by
  let φZY : γ × β → Fin (d_z + d_y) → ℝ := fun p ↦ Fin.append (φZ p.1) (φY p.2)
  have hφZY : Function.Injective φZY := by
    rintro ⟨z₁, y₁⟩ ⟨z₂, y₂⟩ h
    refine Prod.ext (hφZ (funext fun i ↦ ?_)) (hφY (funext fun j ↦ ?_))
    · simpa [φZY] using congrFun h (Fin.castAdd d_y i)
    · simpa [φZY] using congrFun h (Fin.natAdd d_z j)
  have hindep_XZ : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (X i ω, Z i ω)) (fun ω ↦ (X j ω, Z j ω)) μ :=
    fun _ _ hij ↦ (hindep hij).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hident_XZ : ∀ k,
      IdentDistrib (fun ω ↦ (X k ω, Z k ω)) (fun ω ↦ (X 0 ω, Z 0 ω)) μ μ :=
    fun k ↦ (hident k).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hindep_XZY : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (X i ω, (Z i ω, Y i ω))) (fun ω ↦ (X j ω, (Z j ω, Y j ω))) μ :=
    fun _ _ hij ↦ (hindep hij).comp
      (measurable_fst.prodMk ((measurable_snd.comp measurable_snd).prodMk
        (measurable_fst.comp measurable_snd)))
      (measurable_fst.prodMk ((measurable_snd.comp measurable_snd).prodMk
        (measurable_fst.comp measurable_snd)))
  have hident_XZY : ∀ k, IdentDistrib (fun ω ↦ (X k ω, (Z k ω, Y k ω)))
      (fun ω ↦ (X 0 ω, (Z 0 ω, Y 0 ω))) μ μ :=
    fun k ↦ (hident k).comp
      (measurable_fst.prodMk ((measurable_snd.comp measurable_snd).prodMk
        (measurable_fst.comp measurable_snd)))
  intro ε hε δ hδ C hC
  obtain ⟨κ₁, hκ₁⟩ := cnjeeAlgoEst_stronglyConsistentApprox hX_meas hZ_meas hindep_XZ hident_XZ
    φZ hφZ (ε / 2) (half_pos hε) (δ / 2) (half_pos hδ) C hC
  obtain ⟨κ₂, hκ₂⟩ := cnjeeAlgoEst_stronglyConsistentApprox hX_meas
    (fun k ↦ (hZ_meas k).prodMk (hY_meas k)) hindep_XZY hident_XZY
    φZY hφZY (ε / 2) (half_pos hε) (δ / 2) (half_pos hδ) C hC
  refine ⟨(κ₁, κ₂), ?_⟩
  filter_upwards [hκ₁, hκ₂] with ω ⟨N₁, hN₁⟩ ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have h1 := hN₁ n (le_trans (le_max_left _ _) hn)
  have h2 := hN₂ n (le_trans (le_max_right _ _) hn)
  rw [condMutualInfoRVReal_eq_sub_left (hX_meas 0).aemeasurable (hY_meas 0).aemeasurable
    (hZ_meas 0).aemeasurable, cnjeeCMIAlgoEst_def,
    cnjeeAlgoEst_reassoc_append κ₂ (fun i ↦ X i ω) (fun i ↦ φY (Y i ω)) (fun i ↦ φZ (Z i ω)) n]
  have hfun_eq : (fun i ↦ Fin.append (φZ (Z i ω)) (φY (Y i ω))) = fun i ↦ φZY (Z i ω, Y i ω) :=
    rfl
  rw [hfun_eq]
  calc |InformationTheory.condEntropyRVReal (X 0) (Z 0) μ -
          InformationTheory.condEntropyRVReal (X 0) (fun ω' ↦ (Z 0 ω', Y 0 ω')) μ -
          (cnjeeAlgoEst
            (fun m ↦ paramBox (SoftmaxClassifierNet.paramDim (d_z + m.1) (κ₁ m).1 (a m))
              (κ₁ m).2)
            (fun m ↦ SoftmaxClassifierNet.paramProb (d_z + m.1) (κ₁ m).1 (a m) Real.sigmoid)
            (fun i ↦ X i ω) (fun i ↦ φZ (Z i ω)) n -
           cnjeeAlgoEst
            (fun m ↦ paramBox (SoftmaxClassifierNet.paramDim ((d_z + d_y) + m.1) (κ₂ m).1 (a m))
              (κ₂ m).2)
            (fun m ↦ SoftmaxClassifierNet.paramProb ((d_z + d_y) + m.1) (κ₂ m).1 (a m)
              Real.sigmoid)
            (fun i ↦ X i ω) (fun i ↦ φZY (Z i ω, Y i ω)) n)|
      ≤ |InformationTheory.condEntropyRVReal (X 0) (Z 0) μ -
            cnjeeAlgoEst
              (fun m ↦ paramBox (SoftmaxClassifierNet.paramDim (d_z + m.1) (κ₁ m).1 (a m))
                (κ₁ m).2)
              (fun m ↦ SoftmaxClassifierNet.paramProb (d_z + m.1) (κ₁ m).1 (a m) Real.sigmoid)
              (fun i ↦ X i ω) (fun i ↦ φZ (Z i ω)) n| +
          |InformationTheory.condEntropyRVReal (X 0) (fun ω' ↦ (Z 0 ω', Y 0 ω')) μ -
            cnjeeAlgoEst
              (fun m ↦ paramBox (SoftmaxClassifierNet.paramDim ((d_z + d_y) + m.1) (κ₂ m).1 (a m))
                (κ₂ m).2)
              (fun m ↦ SoftmaxClassifierNet.paramProb ((d_z + d_y) + m.1) (κ₂ m).1 (a m)
                Real.sigmoid)
              (fun i ↦ X i ω) (fun i ↦ φZY (Z i ω, Y i ω)) n| := by
        rw [show InformationTheory.condEntropyRVReal (X 0) (Z 0) μ -
              InformationTheory.condEntropyRVReal (X 0) (fun ω' ↦ (Z 0 ω', Y 0 ω')) μ -
              (cnjeeAlgoEst _ _ (fun i ↦ X i ω) (fun i ↦ φZ (Z i ω)) n -
               cnjeeAlgoEst _ _ (fun i ↦ X i ω) (fun i ↦ φZY (Z i ω, Y i ω)) n) =
            (InformationTheory.condEntropyRVReal (X 0) (Z 0) μ -
              cnjeeAlgoEst _ _ (fun i ↦ X i ω) (fun i ↦ φZ (Z i ω)) n) -
            (InformationTheory.condEntropyRVReal (X 0) (fun ω' ↦ (Z 0 ω', Y 0 ω')) μ -
              cnjeeAlgoEst _ _ (fun i ↦ X i ω) (fun i ↦ φZY (Z i ω, Y i ω)) n) by ring]
        exact abs_sub _ _
    _ ≤ (C * (ε / 2) + δ / 2) + (C * (ε / 2) + δ / 2) := add_le_add h1 h2
    _ = C * ε + δ := by ring

/-- **Algorithmic `C-NJEE` transfer entropy strong consistency** on i.i.d. time-lag episodes under
compact `paramBox` empirical cross-entropy minimization. -/
theorem cnjeeTEAlgoEst_stronglyConsistentApprox {Ω : Type*} [MeasurableSpace Ω]
    {d_y k l d_x : ℕ} {a : Fin d_x → ℕ} {b : Fin d_y → ℕ} [∀ m, NeZero (b m)]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X_ep : ℕ → ℤ → Ω → ∀ j : Fin d_x, Fin (a j)}
    {Y_ep : ℕ → ℤ → Ω → ∀ m : Fin d_y, Fin (b m)}
    (hX_meas : ∀ i s, Measurable (X_ep i s)) (hY_meas : ∀ i s, Measurable (Y_ep i s))
    (t : ℤ)
    (hindep : Pairwise fun i j ↦
      IndepFun
        (fun ω ↦ (Y_ep i (t + 1) ω, (lagWindow (X_ep i) t k ω, lagWindow (Y_ep i) t l ω)))
        (fun ω ↦ (Y_ep j (t + 1) ω, (lagWindow (X_ep j) t k ω, lagWindow (Y_ep j) t l ω))) μ)
    (hident : ∀ i,
      IdentDistrib
        (fun ω ↦ (Y_ep i (t + 1) ω, (lagWindow (X_ep i) t k ω, lagWindow (Y_ep i) t l ω)))
        (fun ω ↦ (Y_ep 0 (t + 1) ω, (lagWindow (X_ep 0) t k ω, lagWindow (Y_ep 0) t l ω))) μ μ) :
    IsStronglyConsistentApprox μ
      (fun (κ : (∀ _ : Fin d_y, ℕ × ℝ) × (∀ _ : Fin d_y, ℕ × ℝ)) (n : ℕ) (ω : Ω) ↦
        cnjeeTEAlgoEst
          (fun m ↦ paramBox (SoftmaxClassifierNet.paramDim ((l + 1) * d_y + m.1) (κ.1 m).1 (b m))
            (κ.1 m).2)
          (fun m ↦ SoftmaxClassifierNet.paramProb ((l + 1) * d_y + m.1) (κ.1 m).1 (b m)
            Real.sigmoid)
          (fun m ↦ paramBox (SoftmaxClassifierNet.paramDim
            ((l + 1) * d_y + ((k + 1) * d_x + m.1)) (κ.2 m).1 (b m)) (κ.2 m).2)
          (fun m ↦ SoftmaxClassifierNet.paramProb
            ((l + 1) * d_y + ((k + 1) * d_x + m.1)) (κ.2 m).1 (b m) Real.sigmoid)
          (fun i ↦ Y_ep i (t + 1) ω)
          (fun i s ↦ finVecToReal (lagWindow (X_ep i) t k ω s))
          (fun i s ↦ finVecToReal (lagWindow (Y_ep i) t l ω s)) n)
      (transferEntropyRVReal (X_ep 0) (Y_ep 0) t k l μ) := by
  let φX : (Fin (k + 1) → ∀ j : Fin d_x, Fin (a j)) → Fin ((k + 1) * d_x) → ℝ :=
    fun w ↦ flattenSeq fun s ↦ finVecToReal (w s)
  let φY : (Fin (l + 1) → ∀ m : Fin d_y, Fin (b m)) → Fin ((l + 1) * d_y) → ℝ :=
    fun w ↦ flattenSeq fun s ↦ finVecToReal (w s)
  have hφX : Function.Injective φX := fun w₁ w₂ h ↦ funext fun s ↦ finVecToReal_injective <|
    congrFun (flattenSeq_injective h) s
  have hφY : Function.Injective φY := fun w₁ w₂ h ↦ funext fun s ↦ finVecToReal_injective <|
    congrFun (flattenSeq_injective h) s
  have hindep' : Pairwise fun i j ↦
      IndepFun
        (fun ω ↦ (Y_ep i (t + 1) ω, (lagWindow (X_ep i) t k ω, lagWindow (Y_ep i) t l ω)))
        (fun ω ↦ (Y_ep j (t + 1) ω, (lagWindow (X_ep j) t k ω, lagWindow (Y_ep j) t l ω))) μ :=
    fun i j hij ↦ (hindep hij).comp measurable_id measurable_id
  have hident' : ∀ i,
      IdentDistrib
        (fun ω ↦ (Y_ep i (t + 1) ω, (lagWindow (X_ep i) t k ω, lagWindow (Y_ep i) t l ω)))
        (fun ω ↦ (Y_ep 0 (t + 1) ω, (lagWindow (X_ep 0) t k ω, lagWindow (Y_ep 0) t l ω))) μ μ :=
    fun i ↦ (hident i).comp measurable_id
  have hte_eq : transferEntropyRVReal (X_ep 0) (Y_ep 0) t k l μ =
      InformationTheory.condMutualInfoRVReal (Y_ep 0 (t + 1)) (lagWindow (X_ep 0) t k)
        (lagWindow (Y_ep 0) t l) μ := by
    rw [transferEntropyRVReal_def]
    exact InformationTheory.condMutualInfoRVReal_comm
      (AEMeasurable.of_eval fun s ↦ (hX_meas 0 (t - (k : ℤ) + (s.1 : ℤ))).aemeasurable)
      (hY_meas 0 (t + 1)).aemeasurable
      (AEMeasurable.of_eval fun s ↦ (hY_meas 0 (t - (l : ℤ) + (s.1 : ℤ))).aemeasurable)
  rw [hte_eq]
  simpa only [cnjeeTEAlgoEst_def] using cnjeeCMIAlgoEst_stronglyConsistentApprox
    (fun i ↦ hY_meas i (t + 1)) (fun i ↦ measurable_lagWindow (hX_meas i) t k)
    (fun i ↦ measurable_lagWindow (hY_meas i) t l) hindep' hident' φX hφX φY hφY

end AlgorithmicEstimators

/-! ### 3. Radix (`b`-ary) Large-Alphabet Representation Invariance -/

section RadixRepresentation

/-- Measurable equivalence identifying a large finite alphabet `Fin (b ^ d)` with its radix-`b`
`d`-digit vector representation `Fin d → Fin b`. -/
def radixEncode (b d : ℕ) : Fin (b ^ d) ≃ᵐ (Fin d → Fin b) where
  toEquiv := finFunctionFinEquiv.symm
  measurable_toFun := Measurable.of_discrete
  measurable_invFun := Measurable.of_discrete

lemma radixEncode_def (b d : ℕ) :
    (radixEncode b d : Fin (b ^ d) → Fin d → Fin b) = finFunctionFinEquiv.symm := rfl

/-- Shannon entropy is preserved identically under radix-`b` digit expansion (including binary
`b = 2` and ternary `b = 3`). -/
theorem shannonEntropyRVReal_radixEncode {Ω : Type*} [MeasurableSpace Ω] (b d : ℕ)
    {P : Measure Ω} {X : Ω → Fin (b ^ d)} (hX : AEMeasurable X P) :
    InformationTheory.shannonEntropyRVReal (radixEncode b d ∘ X) P =
      InformationTheory.shannonEntropyRVReal X P :=
  InformationTheory.shannonEntropyRVReal_comp_equiv (radixEncode b d) hX

/-- **Large-alphabet radix `NJEE` strong consistency**: applying `njeeEstimator` (with plug-in
first-digit entropy) to the radix-`b` digit representation of a `Fin (b ^ d)`-valued i.i.d.
process gives an `IsStronglyConsistentApprox` estimator of `H(X)` (covering binary `b = 2` and
ternary `b = 3` encodings). -/
theorem njeeEstimator_radix_stronglyConsistentApprox {Ω : Type*} [MeasurableSpace Ω]
    {b d : ℕ} [NeZero b] [NeZero d] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → Fin (b ^ d)} (hX_meas : ∀ k, Measurable (X k))
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ) :
    IsStronglyConsistentApprox μ
      (fun (κ : ∀ m : Fin d, Σ N : ℕ, SoftmaxClassifierNet m.1 N b) (n : ℕ) (ω : Ω) ↦
        njeeEstimator plugInEntropyEst (fun m ↦ (κ m).2.prob Real.sigmoid)
          (fun i ↦ radixEncode b d (X i ω)) n)
      (InformationTheory.shannonEntropyRVReal (X 0) μ) := by
  let Z : ℕ → Ω → Fin d → Fin b := fun k ω ↦ radixEncode b d (X k ω)
  have hZ_meas : ∀ k, Measurable (Z k) := fun k ↦ Measurable.of_discrete.comp (hX_meas k)
  have hZ_indep : Pairwise fun i j ↦ IndepFun (Z i) (Z j) μ :=
    fun _ _ hij ↦ (hindep hij).comp Measurable.of_discrete Measurable.of_discrete
  have hZ_ident : ∀ k, IdentDistrib (Z k) (Z 0) μ μ :=
    fun k ↦ (hident k).comp Measurable.of_discrete
  rw [← shannonEntropyRVReal_radixEncode b d (hX_meas 0).aemeasurable]
  exact njeeEstimator_plugIn_stronglyConsistentApprox hZ_meas hZ_indep hZ_ident

/-- Algorithmic `NJEE` strong consistency on `Fin (b ^ d)` represented in radix `b`. -/
theorem njeeAlgoEst_radix_stronglyConsistentApprox {Ω : Type*} [MeasurableSpace Ω]
    {b d : ℕ} [NeZero b] [NeZero d] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → Fin (b ^ d)} (hX_meas : ∀ k, Measurable (X k))
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ) :
    IsStronglyConsistentApprox μ
      (fun (κ : ∀ _ : Fin d, ℕ × ℝ) (n : ℕ) (ω : Ω) ↦
        njeeAlgoEst plugInEntropyEst
          (fun m ↦ paramBox (SoftmaxClassifierNet.paramDim m.1 (κ m).1 b) (κ m).2)
          (fun m ↦ SoftmaxClassifierNet.paramProb m.1 (κ m).1 b Real.sigmoid)
          (fun i ↦ radixEncode b d (X i ω)) n)
      (InformationTheory.shannonEntropyRVReal (X 0) μ) := by
  let Z : ℕ → Ω → Fin d → Fin b := fun k ω ↦ radixEncode b d (X k ω)
  have hZ_meas : ∀ k, Measurable (Z k) := fun k ↦ Measurable.of_discrete.comp (hX_meas k)
  have hZ_indep : Pairwise fun i j ↦ IndepFun (Z i) (Z j) μ :=
    fun _ _ hij ↦ (hindep hij).comp Measurable.of_discrete Measurable.of_discrete
  have hZ_ident : ∀ k, IdentDistrib (Z k) (Z 0) μ μ :=
    fun k ↦ (hident k).comp Measurable.of_discrete
  rw [← shannonEntropyRVReal_radixEncode b d (hX_meas 0).aemeasurable]
  exact njeeAlgoEst_plugIn_stronglyConsistentApprox hZ_meas hZ_indep hZ_ident

/-- Radix-`b` `d`-digit embedding of a finite alphabet `Fin K` whenever `K ≤ b ^ d`. -/
def radixEmbed (b d : ℕ) {K : ℕ} (hK : K ≤ b ^ d) (x : Fin K) : Fin d → Fin b :=
  radixEncode b d (Fin.castLE hK x)

lemma radixEmbed_def (b d : ℕ) {K : ℕ} (hK : K ≤ b ^ d) (x : Fin K) :
    radixEmbed b d hK x = radixEncode b d (Fin.castLE hK x) := rfl

/-- Injectivity of `radixEmbed b d hK`. -/
theorem radixEmbed_injective (b d : ℕ) {K : ℕ} (hK : K ≤ b ^ d) :
    Function.Injective (radixEmbed b d hK) :=
  (radixEncode b d).injective.comp (Fin.castLE_injective hK)

private lemma shannonEntropyRVReal_comp_injective {Ω X Y : Type*} [MeasurableSpace Ω]
    [Fintype X] [Fintype Y] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : Ω → X} (hU : AEMeasurable U P) {f : X → Y}
    (hf_inj : Function.Injective f) (hf_meas : Measurable f) :
    InformationTheory.shannonEntropyRVReal (f ∘ U) P =
      InformationTheory.shannonEntropyRVReal U P := by
  have hne : Nonempty X := by
    by_contra h
    have hX0 : IsEmpty X := not_nonempty_iff.mp h
    have huniv : P Set.univ = 0 := by
      have : Set.univ = U ⁻¹' (∅ : Set X) := by ext ω; exact (hX0.false (U ω)).elim
      rw [this]
      exact measure_empty
    simp [measure_univ] at huniv
  obtain ⟨g, hg⟩ := hf_inj.hasLeftInverse
  have hcomp : g ∘ (f ∘ U) = U := funext fun ω ↦ hg (U ω)
  refine le_antisymm (InformationTheory.shannonEntropyRVReal_comp_le hU hf_meas) ?_
  have hle := InformationTheory.shannonEntropyRVReal_comp_le
    (hf_meas.aemeasurable.comp_aemeasurable hU) (Measurable.of_discrete (f := g))
  rwa [hcomp] at hle

/-- Shannon entropy is preserved identically under `radixEmbed b d hK` for any `K ≤ b ^ d`. -/
theorem shannonEntropyRVReal_radixEmbed {Ω : Type*} [MeasurableSpace Ω] (b d : ℕ) {K : ℕ}
    (hK : K ≤ b ^ d) {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Fin K}
    (hX : AEMeasurable X P) :
    InformationTheory.shannonEntropyRVReal (radixEmbed b d hK ∘ X) P =
      InformationTheory.shannonEntropyRVReal X P :=
  shannonEntropyRVReal_comp_injective hX (radixEmbed_injective b d hK) Measurable.of_discrete

/-- Algorithmic `NJEE` strong consistency on `Fin K` embedded via `radixEmbed b d hK` (`K ≤ b ^ d`),
covering large alphabets such as `K = 10^5` in binary (`b = 2, d = 17`) and ternary
(`b = 3, d = 11`). -/
theorem njeeAlgoEst_radixEmbed_stronglyConsistentApprox {Ω : Type*} [MeasurableSpace Ω]
    {b d K : ℕ} [NeZero b] [NeZero d] (hK : K ≤ b ^ d) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → Fin K} (hX_meas : ∀ k, Measurable (X k))
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ) :
    IsStronglyConsistentApprox μ
      (fun (κ : ∀ _ : Fin d, ℕ × ℝ) (n : ℕ) (ω : Ω) ↦
        njeeAlgoEst plugInEntropyEst
          (fun m ↦ paramBox (SoftmaxClassifierNet.paramDim m.1 (κ m).1 b) (κ m).2)
          (fun m ↦ SoftmaxClassifierNet.paramProb m.1 (κ m).1 b Real.sigmoid)
          (fun i ↦ radixEmbed b d hK (X i ω)) n)
      (InformationTheory.shannonEntropyRVReal (X 0) μ) := by
  let Z : ℕ → Ω → Fin d → Fin b := fun k ω ↦ radixEmbed b d hK (X k ω)
  have hZ_meas : ∀ k, Measurable (Z k) := fun k ↦
    (Measurable.of_discrete (f := radixEmbed b d hK)).comp (hX_meas k)
  have hZ_indep : Pairwise fun i j ↦ IndepFun (Z i) (Z j) μ := fun _ _ hij ↦
    (hindep hij).comp (Measurable.of_discrete (f := radixEmbed b d hK))
      (Measurable.of_discrete (f := radixEmbed b d hK))
  have hZ_ident : ∀ k, IdentDistrib (Z k) (Z 0) μ μ := fun k ↦
    (hident k).comp (Measurable.of_discrete (f := radixEmbed b d hK))
  rw [← shannonEntropyRVReal_radixEmbed b d hK (hX_meas 0).aemeasurable]
  exact njeeAlgoEst_plugIn_stronglyConsistentApprox hZ_meas hZ_indep hZ_ident

/-- Binary bit-length sufficiency (`10^5 ≤ 2^17`) for the Section V.A large alphabet. -/
theorem largeAlphabet_binary_card_le : 100000 ≤ 2 ^ 17 := by norm_num

/-- Ternary trit-length sufficiency (`10^5 ≤ 3^11`) for the Section V.A large alphabet. -/
theorem largeAlphabet_ternary_card_le : 100000 ≤ 3 ^ 11 := by norm_num

/-- Exact Shannon entropy `log K` of the uniform distribution on `Fin K` (`K ≠ 0`). -/
theorem shannonEntropyRVReal_uniform_fin (K : ℕ) [NeZero K] :
    InformationTheory.shannonEntropyRVReal id (PMF.uniformFintype (Fin K)).toMeasure =
      Real.log (K : ℝ) := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (NeZero.pos K)
  rw [InformationTheory.shannonEntropyRVReal_def, Measure.map_id,
    InformationTheory.shannonEntropyReal_def]
  have hsing : ∀ a : Fin K, (PMF.uniformFintype (Fin K)).toMeasure.real {a} = (K : ℝ)⁻¹ := by
    intro a
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a),
      PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp_rw [hsing, Real.negMulLog, Real.log_inv]
  simp [Finset.sum_const, hK_pos.ne']

end RadixRepresentation

/-! ### 4. Feedforward 2×50 ReLU ANN, Financial Return Quantization, and 5-Day Lag LSTM/TE -/

section FinancialQuantization

/-- Section V feedforward baseline architecture: for every input dimension `d` and positive
class count `outDim`, there exists a `NeuralNetwork.ANN` with two hidden layers of width `50`
whose `probOfANN · NeuralNetwork.relu` outputs are strictly positive and sum to `1`. -/
theorem exists_twoLayer50ReLU_probOfANN (d outDim : ℕ) [NeZero outDim] :
    ∃ (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = outDim),
      Φ.length = 3 ∧ Φ.hiddenLength = 2 ∧ Φ.hiddenDim = [50, 50] ∧
      Φ.dimAt 1 = 50 ∧ Φ.dimAt 2 = 50 ∧
      (∀ x y, 0 < probOfANN Φ NeuralNetwork.relu hin hout x y) ∧
      (∀ x, ∑ y : Fin outDim, probOfANN Φ NeuralNetwork.relu hin hout x y = 1) := by
  let L₁ : NeuralNetwork.AffineLayer d 50 := ⟨Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0, 0⟩
  let L₂ : NeuralNetwork.AffineLayer 50 50 := ⟨1, 0⟩
  let L₃ : NeuralNetwork.AffineLayer 50 outDim :=
    ⟨Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0, 0⟩
  let Φ : NeuralNetwork.ANN := ⟨d, outDim, NeuralNetwork.ANNChain.cons L₁
    (NeuralNetwork.ANNChain.cons L₂ (NeuralNetwork.ANNChain.single L₃))⟩
  refine ⟨Φ, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fun x y ↦ probOfANN_pos Φ NeuralNetwork.relu rfl rfl x y,
    fun x ↦ sum_probOfANN_eq_one Φ NeuralNetwork.relu rfl rfl x⟩

/-- Three-level price-return quantizer into `Fin 3` (`0` for drop `< -δ`, `1` for flat
`[-δ, δ]`, and `2` for rise `> δ`, used in Section V.D with `δ = 0.008`). -/
def priceReturnQuantize (δ r : ℝ) : Fin 3 :=
  if r < -δ then 0 else if r ≤ δ then 1 else 2

lemma priceReturnQuantize_def (δ r : ℝ) :
    priceReturnQuantize δ r = if r < -δ then 0 else if r ≤ δ then 1 else 2 := rfl

lemma priceReturnQuantize_lt {δ r : ℝ} (hr : r < -δ) : priceReturnQuantize δ r = 0 := by
  rw [priceReturnQuantize_def, ite_eq_left hr]

lemma priceReturnQuantize_mid {δ r : ℝ} (hr₁ : -δ ≤ r) (hr₂ : r ≤ δ) :
    priceReturnQuantize δ r = 1 := by
  rw [priceReturnQuantize_def, ite_eq_right (not_lt.mpr hr₁), ite_eq_left hr₂]

lemma priceReturnQuantize_gt {δ r : ℝ} (hδ : 0 ≤ δ) (hr : δ < r) :
    priceReturnQuantize δ r = 2 := by
  rw [priceReturnQuantize_def, ite_eq_right (not_lt.mpr (by linarith)),
    ite_eq_right (not_le.mpr hr)]

/-- Measurability of `priceReturnQuantize δ : ℝ → Fin 3`. -/
theorem measurable_priceReturnQuantize (δ : ℝ) : Measurable (priceReturnQuantize δ) := by
  rw [funext (priceReturnQuantize_def δ)]
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
      measurable_const)

/-- Nonnegativity of the 5-day lag (`k = l = 4`) transfer entropy between three-level quantized
financial return series. -/
theorem transferEntropyRVReal_priceReturnQuantize_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (δ : ℝ) {R_X R_Y : ℤ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ s, Measurable (R_X s)) (hY : ∀ s, Measurable (R_Y s)) (t : ℤ) :
    0 ≤ transferEntropyRVReal (fun s ω ↦ priceReturnQuantize δ (R_X s ω))
      (fun s ω ↦ priceReturnQuantize δ (R_Y s ω)) t 4 4 P :=
  transferEntropyRVReal_nonneg
    (fun s ↦ ((measurable_priceReturnQuantize δ).comp (hX s)).aemeasurable)
    (fun s ↦ ((measurable_priceReturnQuantize δ).comp (hY s)).aemeasurable) t 4 4

/-- **5-day lag transfer entropy consistency on quantized financial returns**: for i.i.d. length-`5`
return episodes quantized by `priceReturnQuantize δ` (`δ = 0.008`), `cnjeeTEAlgoEst` is strongly
consistent (`IsStronglyConsistentApprox`) for `transferEntropyRVReal` at `k = l = 4`. -/
theorem cnjeeTEAlgoEst_priceReturnQuantize_stronglyConsistentApprox {Ω : Type*}
    [MeasurableSpace Ω] (δ : ℝ) {R_X R_Y : ℕ → ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hX : ∀ i s, Measurable (R_X i s))
    (hY : ∀ i s, Measurable (R_Y i s)) (t : ℤ)
    (hindep : Pairwise fun i j ↦
      IndepFun
        (fun ω ↦ (fun (_ : Fin 1) ↦ priceReturnQuantize δ (R_Y i (t + 1) ω),
          (lagWindow (fun s ω' (_ : Fin 1) ↦ priceReturnQuantize δ (R_X i s ω')) t 4 ω,
           lagWindow (fun s ω' (_ : Fin 1) ↦ priceReturnQuantize δ (R_Y i s ω')) t 4 ω)))
        (fun ω ↦ (fun (_ : Fin 1) ↦ priceReturnQuantize δ (R_Y j (t + 1) ω),
          (lagWindow (fun s ω' (_ : Fin 1) ↦ priceReturnQuantize δ (R_X j s ω')) t 4 ω,
           lagWindow (fun s ω' (_ : Fin 1) ↦ priceReturnQuantize δ (R_Y j s ω')) t 4 ω))) μ)
    (hident : ∀ i,
      IdentDistrib
        (fun ω ↦ (fun (_ : Fin 1) ↦ priceReturnQuantize δ (R_Y i (t + 1) ω),
          (lagWindow (fun s ω' (_ : Fin 1) ↦ priceReturnQuantize δ (R_X i s ω')) t 4 ω,
           lagWindow (fun s ω' (_ : Fin 1) ↦ priceReturnQuantize δ (R_Y i s ω')) t 4 ω)))
        (fun ω ↦ (fun (_ : Fin 1) ↦ priceReturnQuantize δ (R_Y 0 (t + 1) ω),
          (lagWindow (fun s ω' (_ : Fin 1) ↦ priceReturnQuantize δ (R_X 0 s ω')) t 4 ω,
           lagWindow (fun s ω' (_ : Fin 1) ↦ priceReturnQuantize δ (R_Y 0 s ω')) t 4 ω)))
        μ μ) :
    IsStronglyConsistentApprox μ
      (fun (κ : (∀ _ : Fin 1, ℕ × ℝ) × (∀ _ : Fin 1, ℕ × ℝ)) (n : ℕ) (ω : Ω) ↦
        cnjeeTEAlgoEst
          (fun m ↦ paramBox (SoftmaxClassifierNet.paramDim (5 * 1 + m.1) (κ.1 m).1 3) (κ.1 m).2)
          (fun m ↦ SoftmaxClassifierNet.paramProb (5 * 1 + m.1) (κ.1 m).1 3 Real.sigmoid)
          (fun m ↦ paramBox (SoftmaxClassifierNet.paramDim (5 * 1 + (5 * 1 + m.1))
            (κ.2 m).1 3) (κ.2 m).2)
          (fun m ↦ SoftmaxClassifierNet.paramProb (5 * 1 + (5 * 1 + m.1))
            (κ.2 m).1 3 Real.sigmoid)
          (fun i _ ↦ priceReturnQuantize δ (R_Y i (t + 1) ω))
          (fun i s _ ↦ (priceReturnQuantize δ (R_X i (t - 4 + (s.1 : ℤ)) ω) : ℝ))
          (fun i s _ ↦ (priceReturnQuantize δ (R_Y i (t - 4 + (s.1 : ℤ)) ω) : ℝ)) n)
      (transferEntropyRVReal (fun s ω (_ : Fin 1) ↦ priceReturnQuantize δ (R_X 0 s ω))
        (fun s ω (_ : Fin 1) ↦ priceReturnQuantize δ (R_Y 0 s ω)) t 4 4 μ) := by
  let X_ep : ℕ → ℤ → Ω → ∀ _ : Fin 1, Fin 3 := fun i s ω _ ↦
    priceReturnQuantize δ (R_X i s ω)
  let Y_ep : ℕ → ℤ → Ω → ∀ _ : Fin 1, Fin 3 := fun i s ω _ ↦
    priceReturnQuantize δ (R_Y i s ω)
  have hX_ep : ∀ i s, Measurable (X_ep i s) := fun i s ↦
    measurable_pi_iff.mpr fun _ ↦ (measurable_priceReturnQuantize δ).comp (hX i s)
  have hY_ep : ∀ i s, Measurable (Y_ep i s) := fun i s ↦
    measurable_pi_iff.mpr fun _ ↦ (measurable_priceReturnQuantize δ).comp (hY i s)
  simpa only [X_ep, Y_ep, finVecToReal_def, lagWindow_def, Nat.cast_ofNat] using
    cnjeeTEAlgoEst_stronglyConsistentApprox hX_ep hY_ep t hindep hident

private lemma tanh_pos_of_pos_app {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
  exact div_pos (div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))) two_pos)
    (Real.cosh_pos x)

/-- Section V.D 5-day quantized financial return witness on `LstmSoftmaxClassifier 1 50 50 3`:
nonzero input and recurrent weights, positive `Fin 3` softmax probabilities summing to `1`, and
distinct class distributions on 5-day drop (`-0.02`) vs rise (`+0.02`) return sequences. -/
theorem exists_lstmSoftmaxClassifier_5day_witness :
    let seqDrop : Fin 5 → Fin 1 → ℝ := fun _ _ ↦ (priceReturnQuantize 0.008 (-0.02) : ℝ)
    let seqRise : Fin 5 → Fin 1 → ℝ := fun _ _ ↦ (priceReturnQuantize 0.008 0.02 : ℝ)
    ∃ net : LstmSoftmaxClassifier 1 50 50 3,
      net.cell.inputGate.inWeight ≠ 0 ∧ net.cell.inputGate.recWeight ≠ 0 ∧
      (∀ y : Fin 3, 0 < net.prob seqDrop y) ∧ (∑ y : Fin 3, net.prob seqDrop y = 1) ∧
      net.prob seqDrop ≠ net.prob seqRise := by
  intro seqDrop seqRise
  let g : NeuralNetwork.LstmGate 1 50 :=
    ⟨Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then 1 else 0,
     Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then 1 else 0, 0⟩
  let net : LstmSoftmaxClassifier 1 50 50 3 :=
    ⟨⟨g, g, g, g⟩,
     ⟨Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then 1 else 0, 0⟩,
     ⟨Matrix.of fun y k ↦ if y.1 = 0 ∧ k.1 = 0 then 1 else 0, 0⟩⟩
  refine ⟨net,
    fun h ↦ by have := congrFun (congrFun h 0) 0; simp [net, g] at this,
    fun h ↦ by have := congrFun (congrFun h 0) 0; simp [net, g] at this,
    fun y ↦ net.prob_pos seqDrop y, net.sum_prob_eq_one seqDrop, fun hprob ↦ ?_⟩
  have hdrop0 : ∀ _s : Fin 5, seqDrop _s 0 = 0 := fun _ ↦ by
    dsimp only [seqDrop]
    rw [priceReturnQuantize_lt (by norm_num)]
    simp
  have hrise2 : ∀ _s : Fin 5, seqRise _s 0 = 2 := fun _ ↦ by
    dsimp only [seqRise]
    rw [priceReturnQuantize_gt (by norm_num) (by norm_num)]
    simp
  have hhid_drop_eq : ∀ k : Fin 6,
      (net.cell.evalForwardPairs (0, 0) seqDrop k).1 0 = 0 ∧
      (net.cell.evalForwardPairs (0, 0) seqDrop k).2 0 = 0 := by
    refine Fin.induction (motive := fun k ↦
      (net.cell.evalForwardPairs (0, 0) seqDrop k).1 0 = 0 ∧
      (net.cell.evalForwardPairs (0, 0) seqDrop k).2 0 = 0) ?_ ?_
    · simp [NeuralNetwork.LstmCell.evalForwardPairs_zero]
    · intro t ⟨ih1, ih2⟩
      rw [NeuralNetwork.LstmCell.evalForwardPairs_succ]
      have hg : g.preact (seqDrop t)
          (net.cell.evalForwardPairs (0, 0) seqDrop t.castSucc).1 0 = 0 := by
        simp [g, NeuralNetwork.LstmGate.preact_apply, Matrix.mulVec, dotProduct, hdrop0 t, ih1]
      have hin : net.cell.inputGate = g := rfl
      have hfg : net.cell.forgetGate = g := rfl
      have hcg : net.cell.cellGate = g := rfl
      have hog : net.cell.outputGate = g := rfl
      rw [NeuralNetwork.LstmCell.step_fst, NeuralNetwork.LstmCell.step_snd]
      simp only [NeuralNetwork.LstmCell.stepHidden_apply, NeuralNetwork.LstmCell.stepCell_apply,
        NeuralNetwork.LstmGate.eval_apply, hin, hfg, hcg, hog, hg, ih2, Real.tanh_zero, mul_zero,
        add_zero, and_self]
  have hhid_rise_pos : ∀ k : Fin 5,
      0 < (net.cell.evalForwardPairs (0, 0) seqRise k.succ).1 0 ∧
      0 ≤ (net.cell.evalForwardPairs (0, 0) seqRise k.succ).2 0 := by
    refine Fin.induction (motive := fun k ↦
      0 < (net.cell.evalForwardPairs (0, 0) seqRise k.succ).1 0 ∧
      0 ≤ (net.cell.evalForwardPairs (0, 0) seqRise k.succ).2 0) ?_ ?_
    · rw [NeuralNetwork.LstmCell.evalForwardPairs_succ, Fin.castSucc_zero,
        NeuralNetwork.LstmCell.evalForwardPairs_zero]
      have hg : g.preact (seqRise 0) 0 0 = 2 := by
        simp [g, NeuralNetwork.LstmGate.preact_apply, Matrix.mulVec, dotProduct, hrise2 0]
      have hc : 0 < net.cell.stepCell (seqRise 0) 0 0 0 := by
        simp only [NeuralNetwork.LstmCell.stepCell_apply, NeuralNetwork.LstmGate.eval_apply,
          net, hg, Pi.zero_apply, mul_zero, zero_add]
        exact mul_pos (Real.sigmoid_pos 2) (tanh_pos_of_pos_app two_pos)
      have hh : 0 < net.cell.stepHidden (seqRise 0) 0 0 0 := by
        simp only [NeuralNetwork.LstmCell.stepHidden_apply, NeuralNetwork.LstmGate.eval_apply,
          net, hg]
        exact mul_pos (Real.sigmoid_pos 2) (tanh_pos_of_pos_app hc)
      exact ⟨hh, hc.le⟩
    · intro k ⟨ih1, ih2⟩
      have hsucc : (Fin.succ k).castSucc = k.castSucc.succ := rfl
      rw [NeuralNetwork.LstmCell.evalForwardPairs_succ]
      have hpre : 0 < g.preact (seqRise k.succ)
          (net.cell.evalForwardPairs (0, 0) seqRise k.succ.castSucc).1 0 := by
        have hval : g.preact (seqRise k.succ)
            (net.cell.evalForwardPairs (0, 0) seqRise k.succ.castSucc).1 0 =
            2 + (net.cell.evalForwardPairs (0, 0) seqRise k.succ.castSucc).1 0 := by
          simp [g, NeuralNetwork.LstmGate.preact_apply, Matrix.mulVec, dotProduct,
            hrise2 k.succ, Fin.sum_univ_succ]
        rw [hval, hsucc]
        linarith
      have hc : 0 < net.cell.stepCell (seqRise k.succ)
          (net.cell.evalForwardPairs (0, 0) seqRise k.succ.castSucc).1
          (net.cell.evalForwardPairs (0, 0) seqRise k.succ.castSucc).2 0 := by
        simp only [NeuralNetwork.LstmCell.stepCell_apply, NeuralNetwork.LstmGate.eval_apply, net]
        refine add_pos_of_nonneg_of_pos (mul_nonneg (Real.sigmoid_nonneg _) ?_)
          (mul_pos (Real.sigmoid_pos _) (tanh_pos_of_pos_app hpre))
        simpa [hsucc] using ih2
      have hh : 0 < net.cell.stepHidden (seqRise k.succ)
          (net.cell.evalForwardPairs (0, 0) seqRise k.succ.castSucc).1
          (net.cell.evalForwardPairs (0, 0) seqRise k.succ.castSucc).2 0 := by
        simp only [NeuralNetwork.LstmCell.stepHidden_apply, NeuralNetwork.LstmGate.eval_apply, net]
        exact mul_pos (Real.sigmoid_pos _) (tanh_pos_of_pos_app hc)
      exact ⟨hh, hc.le⟩
  have hfin_drop : net.cell.evalForwardFinal seqDrop 0 = 0 := by
    rw [NeuralNetwork.LstmCell.evalForwardFinal_def]
    exact (hhid_drop_eq (Fin.last 5)).1
  have hfin_rise : 0 < net.cell.evalForwardFinal seqRise 0 := by
    rw [NeuralNetwork.LstmCell.evalForwardFinal_def,
      show Fin.last 5 = (4 : Fin 5).succ from rfl]
    exact (hhid_rise_pos 4).1
  have hl_drop0 : net.logits seqDrop 0 = 0 := by
    rw [LstmSoftmaxClassifier.logits_def, NeuralNetwork.AffineLayer.eval_apply]
    simp only [net, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_succ,
      Fin.sum_univ_zero, add_zero, NeuralNetwork.multidimAct_apply,
      NeuralNetwork.AffineLayer.eval_apply, Pi.zero_apply]
    have h0 : (NeuralNetwork.LstmCell.mk g g g g).evalForwardFinal seqDrop 0 = 0 := hfin_drop
    norm_num [NeuralNetwork.relu_def, h0]
  have hl_drop1 : net.logits seqDrop 1 = 0 := by
    simp [LstmSoftmaxClassifier.logits_def, net, NeuralNetwork.AffineLayer.eval_apply,
      Matrix.mulVec, dotProduct]
  have hl_rise0 : 0 < net.logits seqRise 0 := by
    rw [LstmSoftmaxClassifier.logits_def, NeuralNetwork.AffineLayer.eval_apply]
    simp only [net, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_succ,
      Fin.sum_univ_zero, add_zero, NeuralNetwork.multidimAct_apply,
      NeuralNetwork.AffineLayer.eval_apply, Pi.zero_apply]
    norm_num
    have h1 : 0 < (NeuralNetwork.LstmCell.mk g g g g).evalForwardFinal seqRise 0 := hfin_rise
    rw [NeuralNetwork.relu_eq_self_of_nonneg h1.le]
    exact h1
  have hl_rise1 : net.logits seqRise 1 = 0 := by
    simp [LstmSoftmaxClassifier.logits_def, net, NeuralNetwork.AffineLayer.eval_apply,
      Matrix.mulVec, dotProduct]
  have hratio : ∀ seq : Fin 5 → Fin 1 → ℝ, net.prob seq 0 / net.prob seq 1 =
      Real.exp (net.logits seq 0 - net.logits seq 1) := fun seq ↦ by
    simp only [LstmSoftmaxClassifier.prob_def, Finset.softmax_apply]
    rw [div_div_div_cancel_right₀ (Finset.sum_exp_pos Finset.univ_nonempty _).ne', Real.exp_sub]
  have hlog : net.logits seqDrop 0 - net.logits seqDrop 1 =
      net.logits seqRise 0 - net.logits seqRise 1 := Real.exp_injective (by
    rw [← hratio seqDrop, ← hratio seqRise, congrFun hprob 0, congrFun hprob 1])
  linarith

/-- Concrete non-vacuity witness for variational cross-entropy attainment on a non-degenerate
Bernoulli law (`1/3`, `2/3`), binary radix encoding (`2^3 = 8`), and 3-level `0.008` return
quantization. -/
theorem exists_variationalAndQuant_witness :
    let Θ : Set ℝ := Set.Icc (1 / 4 : ℝ) (3 / 4 : ℝ)
    let T : ℝ → Fin 2 → ℝ := fun θ a ↦ if a = 0 then θ else 1 - θ
    let p : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩
    let μ : Measure (Fin 2) := ProbabilityTheory.bernoulliMeasure (0 : Fin 2) 1 p
    uncondCEBound Θ T μ id = InformationTheory.shannonEntropyRVReal id μ ∧
      radixEncode 2 3 5 0 = 1 ∧
      radixEncode 2 3 5 1 = 0 ∧
      radixEncode 2 3 5 2 = 1 ∧
      priceReturnQuantize 0.008 (-0.02) = 0 ∧
      priceReturnQuantize 0.008 0 = 1 ∧
      priceReturnQuantize 0.008 0.02 = 2 := by
  intro Θ T p μ
  have hΘ_compact : IsCompact Θ := isCompact_Icc
  have hΘ_ne : Θ.Nonempty := ⟨1 / 3, by norm_num, by norm_num⟩
  have hcont : ∀ a : Fin 2, ContinuousOn (fun θ ↦ T θ a) Θ := fun a ↦ by
    dsimp only [T]
    split_ifs <;> fun_prop
  have hpos : ∀ θ ∈ Θ, ∀ a : Fin 2, 0 < T θ a := fun θ hθ a ↦ by
    rcases hθ with ⟨h1, h2⟩
    fin_cases a <;> simp [T] <;> linarith
  have hsum : ∀ θ ∈ Θ, ∑ a : Fin 2, T θ a = 1 := fun θ _ ↦ by
    rw [Fin.sum_univ_two]
    simp [T]
  have huncond : uncondCEBound Θ T μ id = InformationTheory.shannonEntropyRVReal id μ := by
    rw [uncondCEBound_eq_shannonEntropyRVReal_iff hΘ_compact hΘ_ne aemeasurable_id hcont hpos
      hsum]
    refine ⟨1 / 3, ⟨by norm_num, by norm_num⟩, fun a ↦ ?_⟩
    rw [Measure.map_id]
    fin_cases a
    · change (ProbabilityTheory.bernoulliMeasure (0 : Fin 2) 1 p {0}).toReal = T (1 / 3) 0
      rw [ProbabilityTheory.bernoulliMeasure_apply p (measurableSet_singleton (0 : Fin 2))]
      simp [T, p]
    · change (ProbabilityTheory.bernoulliMeasure (0 : Fin 2) 1 p {1}).toReal = T (1 / 3) 1
      rw [ProbabilityTheory.bernoulliMeasure_apply p (measurableSet_singleton (1 : Fin 2))]
      simp [T, p, unitInterval.coe_symm_eq]
  refine ⟨huncond, by decide, by decide, by decide,
    priceReturnQuantize_lt (by norm_num),
    priceReturnQuantize_mid (by norm_num) (by norm_num),
    priceReturnQuantize_gt (by norm_num) (by norm_num)⟩

end FinancialQuantization

end Papers.arxiv_2012_11197

end
