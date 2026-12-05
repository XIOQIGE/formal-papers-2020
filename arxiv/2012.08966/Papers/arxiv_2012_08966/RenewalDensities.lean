module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Tania Roa, Soledad Torres, and Ciprian Tudor, "Limit
distribution of the least square estimator with observations sampled at random
times driven by standard Brownian motion", arXiv:2012.08966v1 (2020-12-16),
https://arxiv.org/abs/2012.08966v1. Original paper copyright (c) 2020 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2012_08966.Defs
public import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Distributions.Gamma.Sum
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Joint Probability Densities under Renewal Sampling (`arXiv:2012.08966`)

Exact joint Lebesgue densities and `HasPDF` witnesses for tuples of renewal observation times
`τᵢ = renewalTime N i t` and exponential inter-arrival increments `t N i` under
`IsRenewalIncrements P t` at scale `N ≥ 1`:

1. `(τᵢ, t_{i+1})` for `1 ≤ i` (`renewalTimeIncrementPDF`,
   `map_renewalTime_increment_eq_withDensity`, `hasPDF_renewalTime_increment`);
2. `(τᵢ, τ_{i+1})` for `1 ≤ i` (`renewalTimePairPDF`,
   `map_renewalTime_pair_eq_withDensity`, `hasPDF_renewalTime_pair`);
3. `(τ_{i-1}, t_i, t_{i+1})` for `2 ≤ i` (`renewalTimeTwoIncrementsPDF`,
   `map_renewalTime_two_increments_eq_withDensity`, `hasPDF_renewalTime_two_increments`);
4. `(τ_{i-1}, τ_i, τ_{i+1})` for `2 ≤ i` (`renewalTimeTriplePDF`,
   `map_renewalTime_triple_eq_withDensity`, `hasPDF_renewalTime_triple`);
5. `(τ_j, τ_{j+1}, τ_i, τ_{i+1})` for `1 ≤ j` and `j + 2 ≤ i` (`renewalTimeFourPDF`,
   `map_renewalTime_four_eq_withDensity`, `hasPDF_renewalTime_four`).

## Source correspondence

`RandomTimes-ARXIV.tex`:
- Section 6.2, Table `\label{densities}` (lines 1109–1131): all five joint probability density
  functions and supports under renewal sampling.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal Nat NNReal Topology

namespace Papers.arxiv_2012_08966

/-! ### 1. Product densities and volume-preserving triangular shears -/

section Helpers

private lemma withDensity_prod_withDensity {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SigmaFinite μ] [SigmaFinite ν]
    (f : α → ℝ≥0∞) (g : β → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g)
    (hf_top : ∀ a, f a ≠ ⊤) (hg_top : ∀ b, g b ≠ ⊤) :
    (μ.withDensity f).prod (ν.withDensity g) =
      (μ.prod ν).withDensity fun p : α × β ↦ f p.1 * g p.2 := by
  have _ : SigmaFinite (μ.withDensity f) := SigmaFinite.withDensity_of_ne_top' hf_top
  have _ : SigmaFinite (ν.withDensity g) := SigmaFinite.withDensity_of_ne_top' hg_top
  ext s hs
  rw [Measure.prod_apply hs, withDensity_apply _ hs,
    lintegral_withDensity_eq_lintegral_mul _ hf]
  · simp only [Pi.mul_apply]
    have hinner : (fun a ↦ f a * (ν.withDensity g) (Prod.mk a ⁻¹' s)) =
        fun a ↦ ∫⁻ b, s.indicator (fun p : α × β ↦ f p.1 * g p.2) (a, b) ∂ν := by
      ext a
      rw [withDensity_apply _ (hs.preimage measurable_prodMk_left),
        ← lintegral_const_mul _ hg,
        ← lintegral_indicator (hs.preimage measurable_prodMk_left)]
      refine lintegral_congr fun b ↦ ?_
      by_cases hab : (a, b) ∈ s <;> simp [hab]
    have hfg : Measurable fun p : α × β ↦ s.indicator (fun q : α × β ↦ f q.1 * g q.2) p :=
      ((hf.comp measurable_fst).mul (hg.comp measurable_snd)).indicator hs
    rw [hinner, ← lintegral_prod _ hfg.aemeasurable]
    exact lintegral_indicator hs _
  · exact measurable_measure_prodMk_left hs

private lemma map_withDensity_of_inv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {e : α → β} {einv : β → α}
    (he : Measurable e) (heinv : Measurable einv) (heinve : ∀ x, einv (e x) = x)
    (hmap : μ.map e = ν) {f : α → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity f).map e = ν.withDensity (f ∘ einv) := by
  ext s hs
  rw [Measure.map_apply he hs, withDensity_apply _ (hs.preimage he),
    withDensity_apply _ hs, ← hmap, setLIntegral_map hs (hf.comp heinv) he]
  refine setLIntegral_congr_fun (hs.preimage he) fun x _ ↦ ?_
  simp [heinve]

private def shear₂ (p : ℝ × ℝ) : ℝ × ℝ := (p.1, p.1 + p.2)

private def invShear₂ (p : ℝ × ℝ) : ℝ × ℝ := (p.1, p.2 - p.1)

private lemma measurable_shear₂ : Measurable shear₂ := by unfold shear₂; fun_prop

private lemma measurable_invShear₂ : Measurable invShear₂ := by unfold invShear₂; fun_prop

private lemma invShear₂_shear₂ (p : ℝ × ℝ) : invShear₂ (shear₂ p) = p := by
  ext <;> simp [shear₂, invShear₂]

private lemma map_shear₂_volume :
    (volume.prod volume).map shear₂ = (volume.prod volume : Measure (ℝ × ℝ)) := by
  ext s hs
  rw [Measure.map_apply measurable_shear₂ hs,
    ← lintegral_indicator_one (hs.preimage measurable_shear₂),
    ← lintegral_indicator_one hs,
    lintegral_prod ((shear₂ ⁻¹' s).indicator (1 : ℝ × ℝ → ℝ≥0∞))
      (measurable_const.indicator (hs.preimage measurable_shear₂)).aemeasurable,
    lintegral_prod (s.indicator (1 : ℝ × ℝ → ℝ≥0∞))
      (measurable_const.indicator hs).aemeasurable]
  refine lintegral_congr fun a ↦ ?_
  have hshift : (fun u : ℝ ↦ (shear₂ ⁻¹' s).indicator (1 : ℝ × ℝ → ℝ≥0∞) (a, u)) =
      fun u : ℝ ↦ (fun b : ℝ ↦ s.indicator (1 : ℝ × ℝ → ℝ≥0∞) (a, b)) (a + u) := by
    ext u; by_cases hu : (a, a + u) ∈ s <;> simp [shear₂, hu]
  rw [hshift, lintegral_add_left_eq_self (fun b : ℝ ↦ s.indicator (1 : ℝ × ℝ → ℝ≥0∞) (a, b)) a]

private def shear₃ (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, p.1 + p.2.1, p.1 + p.2.1 + p.2.2)

private def invShear₃ (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, p.2.1 - p.1, p.2.2 - p.2.1)

private lemma measurable_shear₃ : Measurable shear₃ := by unfold shear₃; fun_prop

private lemma measurable_invShear₃ : Measurable invShear₃ := by unfold invShear₃; fun_prop

private lemma invShear₃_shear₃ (p : ℝ × ℝ × ℝ) : invShear₃ (shear₃ p) = p := by
  rcases p with ⟨a, u, v⟩; ext <;> simp [shear₃, invShear₃]

private lemma map_shear₃_volume :
    (volume.prod (volume.prod volume)).map shear₃ =
      (volume.prod (volume.prod volume) : Measure (ℝ × ℝ × ℝ)) := by
  ext s hs
  rw [Measure.map_apply measurable_shear₃ hs,
    ← lintegral_indicator_one (hs.preimage measurable_shear₃),
    ← lintegral_indicator_one hs,
    lintegral_prod ((shear₃ ⁻¹' s).indicator (1 : ℝ × ℝ × ℝ → ℝ≥0∞))
      (measurable_const.indicator (hs.preimage measurable_shear₃)).aemeasurable,
    lintegral_prod (s.indicator (1 : ℝ × ℝ × ℝ → ℝ≥0∞))
      (measurable_const.indicator hs).aemeasurable]
  refine lintegral_congr fun a ↦ ?_
  rw [lintegral_prod (fun q : ℝ × ℝ ↦ (shear₃ ⁻¹' s).indicator (1 : ℝ × ℝ × ℝ → ℝ≥0∞) (a, q))
      ((measurable_const.indicator (hs.preimage measurable_shear₃)).comp
        measurable_prodMk_left).aemeasurable,
    lintegral_prod (fun q : ℝ × ℝ ↦ s.indicator (1 : ℝ × ℝ × ℝ → ℝ≥0∞) (a, q))
      ((measurable_const.indicator hs).comp measurable_prodMk_left).aemeasurable]
  have houter : (fun u : ℝ ↦ ∫⁻ v : ℝ,
      (shear₃ ⁻¹' s).indicator (1 : ℝ × ℝ × ℝ → ℝ≥0∞) (a, u, v)) =
      fun u : ℝ ↦ (fun b : ℝ ↦ ∫⁻ c : ℝ,
        s.indicator (1 : ℝ × ℝ × ℝ → ℝ≥0∞) (a, b, c)) (a + u) := by
    ext u
    have hinner : (fun v : ℝ ↦
        (shear₃ ⁻¹' s).indicator (1 : ℝ × ℝ × ℝ → ℝ≥0∞) (a, u, v)) =
        fun v : ℝ ↦ (fun c : ℝ ↦
          s.indicator (1 : ℝ × ℝ × ℝ → ℝ≥0∞) (a, a + u, c)) ((a + u) + v) := by
      ext v; by_cases hv : (a, a + u, (a + u) + v) ∈ s <;> simp [shear₃, hv]
    rw [hinner, lintegral_add_left_eq_self
      (fun c : ℝ ↦ s.indicator (1 : ℝ × ℝ × ℝ → ℝ≥0∞) (a, a + u, c)) (a + u)]
  rw [houter, lintegral_add_left_eq_self
    (fun b : ℝ ↦ ∫⁻ c : ℝ, s.indicator (1 : ℝ × ℝ × ℝ → ℝ≥0∞) (a, b, c)) a]

private def shear₄ (p : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (p.1, p.1 + p.2.1, p.1 + p.2.1 + p.2.2.1, p.1 + p.2.1 + p.2.2.1 + p.2.2.2)

private def invShear₄ (p : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (p.1, p.2.1 - p.1, p.2.2.1 - p.2.1, p.2.2.2 - p.2.2.1)

private lemma measurable_shear₄ : Measurable shear₄ := by unfold shear₄; fun_prop

private lemma measurable_invShear₄ : Measurable invShear₄ := by unfold invShear₄; fun_prop

private lemma invShear₄_shear₄ (p : ℝ × ℝ × ℝ × ℝ) : invShear₄ (shear₄ p) = p := by
  rcases p with ⟨a, u, v, w⟩; ext <;> simp [shear₄, invShear₄]

private lemma map_shear₄_volume :
    (volume.prod (volume.prod (volume.prod volume))).map shear₄ =
      (volume.prod (volume.prod (volume.prod volume)) : Measure (ℝ × ℝ × ℝ × ℝ)) := by
  ext s hs
  rw [Measure.map_apply measurable_shear₄ hs,
    ← lintegral_indicator_one (hs.preimage measurable_shear₄),
    ← lintegral_indicator_one hs,
    lintegral_prod ((shear₄ ⁻¹' s).indicator (1 : ℝ × ℝ × ℝ × ℝ → ℝ≥0∞))
      (measurable_const.indicator (hs.preimage measurable_shear₄)).aemeasurable,
    lintegral_prod (s.indicator (1 : ℝ × ℝ × ℝ × ℝ → ℝ≥0∞))
      (measurable_const.indicator hs).aemeasurable]
  refine lintegral_congr fun a ↦ ?_
  rw [lintegral_prod
      (fun q : ℝ × ℝ × ℝ ↦ (shear₄ ⁻¹' s).indicator (1 : ℝ × ℝ × ℝ × ℝ → ℝ≥0∞) (a, q))
      ((measurable_const.indicator (hs.preimage measurable_shear₄)).comp
        measurable_prodMk_left).aemeasurable,
    lintegral_prod (fun q : ℝ × ℝ × ℝ ↦ s.indicator (1 : ℝ × ℝ × ℝ × ℝ → ℝ≥0∞) (a, q))
      ((measurable_const.indicator hs).comp measurable_prodMk_left).aemeasurable]
  have h1 : (fun u : ℝ ↦ ∫⁻ q : ℝ × ℝ,
      (shear₄ ⁻¹' s).indicator (1 : ℝ × ℝ × ℝ × ℝ → ℝ≥0∞) (a, u, q) ∂(volume.prod volume)) =
      fun u : ℝ ↦ (fun b : ℝ ↦ ∫⁻ q : ℝ × ℝ,
        s.indicator (1 : ℝ × ℝ × ℝ × ℝ → ℝ≥0∞) (a, b, q) ∂(volume.prod volume)) (a + u) := by
    ext u
    dsimp only
    rw [lintegral_prod
        (fun q : ℝ × ℝ ↦ (shear₄ ⁻¹' s).indicator (1 : ℝ × ℝ × ℝ × ℝ → ℝ≥0∞) (a, u, q))
        ((measurable_const.indicator (hs.preimage measurable_shear₄)).comp
          (measurable_prodMk_left.comp measurable_prodMk_left)).aemeasurable,
      lintegral_prod (fun q : ℝ × ℝ ↦ s.indicator (1 : ℝ × ℝ × ℝ × ℝ → ℝ≥0∞) (a, a + u, q))
        ((measurable_const.indicator hs).comp
          (measurable_prodMk_left.comp measurable_prodMk_left)).aemeasurable]
    have h2 : (fun v : ℝ ↦ ∫⁻ w : ℝ,
        (shear₄ ⁻¹' s).indicator (1 : ℝ × ℝ × ℝ × ℝ → ℝ≥0∞) (a, u, v, w)) =
        fun v : ℝ ↦ (fun c : ℝ ↦ ∫⁻ d : ℝ,
          s.indicator (1 : ℝ × ℝ × ℝ × ℝ → ℝ≥0∞) (a, a + u, c, d)) ((a + u) + v) := by
      ext v
      have h3 : (fun w : ℝ ↦
          (shear₄ ⁻¹' s).indicator (1 : ℝ × ℝ × ℝ × ℝ → ℝ≥0∞) (a, u, v, w)) =
          fun w : ℝ ↦ (fun d : ℝ ↦
            s.indicator (1 : ℝ × ℝ × ℝ × ℝ → ℝ≥0∞) (a, a + u, (a + u) + v, d))
              (((a + u) + v) + w) := by
        ext w; by_cases hw : (a, a + u, (a + u) + v, ((a + u) + v) + w) ∈ s <;>
          simp [shear₄, hw]
      rw [h3, lintegral_add_left_eq_self
        (fun d : ℝ ↦ s.indicator (1 : ℝ × ℝ × ℝ × ℝ → ℝ≥0∞) (a, a + u, (a + u) + v, d))
        ((a + u) + v)]
    rw [h2, lintegral_add_left_eq_self
      (fun c : ℝ ↦ ∫⁻ d : ℝ, s.indicator (1 : ℝ × ℝ × ℝ × ℝ → ℝ≥0∞) (a, a + u, c, d)) (a + u)]
  rw [h1, lintegral_add_left_eq_self
    (fun b : ℝ ↦ ∫⁻ q : ℝ × ℝ,
      s.indicator (1 : ℝ × ℝ × ℝ × ℝ → ℝ≥0∞) (a, b, q) ∂(volume.prod volume)) a]

private lemma ae_ne_zero_prod₂ :
    ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), p.1 ≠ 0 ∧ p.2 ≠ 0 := by
  have hs1 : {p : ℝ × ℝ | p.1 = 0} = ({(0 : ℝ)} ×ˢ univ) := by ext; simp
  have hs2 : {p : ℝ × ℝ | p.2 = 0} = (univ ×ˢ {(0 : ℝ)}) := by ext; simp
  rw [Filter.eventually_and, ae_iff, ae_iff]
  simp only [Classical.not_not, hs1, hs2, Measure.prod_prod, measure_singleton,
    zero_mul, mul_zero, and_self]

private lemma ae_ne_zero_prod₃ :
    ∀ᵐ p : ℝ × ℝ × ℝ ∂(volume.prod (volume.prod volume)),
      p.1 ≠ 0 ∧ p.2.1 ≠ 0 ∧ p.2.2 ≠ 0 := by
  have hs1 : {p : ℝ × ℝ × ℝ | p.1 = 0} = ({(0 : ℝ)} ×ˢ univ) := by ext; simp
  have hs2 : {p : ℝ × ℝ × ℝ | p.2.1 = 0} = (univ ×ˢ ({(0 : ℝ)} ×ˢ univ)) := by ext; simp
  have hs3 : {p : ℝ × ℝ × ℝ | p.2.2 = 0} = (univ ×ˢ (univ ×ˢ {(0 : ℝ)})) := by ext; simp
  rw [Filter.eventually_and, Filter.eventually_and, ae_iff, ae_iff, ae_iff]
  simp only [Classical.not_not, hs1, hs2, hs3, Measure.prod_prod, measure_singleton,
    zero_mul, mul_zero, and_self]

private lemma ae_ne_zero_prod₄ :
    ∀ᵐ p : ℝ × ℝ × ℝ × ℝ ∂(volume.prod (volume.prod (volume.prod volume))),
      p.1 ≠ 0 ∧ p.2.1 ≠ 0 ∧ p.2.2.1 ≠ 0 ∧ p.2.2.2 ≠ 0 := by
  have hs1 : {p : ℝ × ℝ × ℝ × ℝ | p.1 = 0} = ({(0 : ℝ)} ×ˢ univ) := by ext; simp
  have hs2 : {p : ℝ × ℝ × ℝ × ℝ | p.2.1 = 0} = (univ ×ˢ ({(0 : ℝ)} ×ˢ univ)) := by ext; simp
  have hs3 : {p : ℝ × ℝ × ℝ × ℝ | p.2.2.1 = 0} =
    (univ ×ˢ (univ ×ˢ ({(0 : ℝ)} ×ˢ univ))) := by ext; simp
  have hs4 : {p : ℝ × ℝ × ℝ × ℝ | p.2.2.2 = 0} =
    (univ ×ˢ (univ ×ˢ (univ ×ˢ {(0 : ℝ)}))) := by ext; simp
  rw [Filter.eventually_and, Filter.eventually_and, Filter.eventually_and,
    ae_iff, ae_iff, ae_iff, ae_iff]
  simp only [Classical.not_not, hs1, hs2, hs3, hs4, Measure.prod_prod, measure_singleton,
    zero_mul, mul_zero, and_self]

private lemma indepFun_finset_sum_of_notMem {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hm : ∀ m, AEMeasurable (X m) P)
    {s : Finset ℕ} {a : ℕ} (ha : a ∉ s) :
    IndepFun (fun ω ↦ ∑ m ∈ s, X m ω) (X a) P := by
  have hdisj : Disjoint s ({a} : Finset ℕ) := Finset.disjoint_singleton_right.mpr ha
  have hblocks := hind.indepFun_finset₀ s {a} hdisj hm
  let g₁ : (s → ℝ) → ℝ := fun f ↦ ∑ m : s, f m
  let g₂ : (({a} : Finset ℕ) → ℝ) → ℝ := fun f ↦ f ⟨a, Finset.mem_singleton_self a⟩
  have hg₁ : Measurable g₁ := Finset.measurable_sum Finset.univ fun m _ ↦ measurable_pi_apply m
  have hg₂ : Measurable g₂ :=
    measurable_pi_apply (⟨a, Finset.mem_singleton_self a⟩ : ({a} : Finset ℕ))
  have hcomp := hblocks.comp hg₁ hg₂
  have h1 : (g₁ ∘ fun ω (m : s) ↦ X m.1 ω) = fun ω ↦ ∑ m ∈ s, X m ω := by
    ext ω; exact Finset.sum_attach s fun m ↦ X m ω
  have h2 : (g₂ ∘ fun ω (m : ({a} : Finset ℕ)) ↦ X m.1 ω) = X a := rfl
  rwa [h1, h2] at hcomp

private lemma hasLaw_finset_sum_gammaMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {t : ℕ → ℕ → Ω → ℝ} (ht : IsRenewalIncrements P t) {N : ℕ} (hN : 1 ≤ N)
    {s : Finset ℕ} (hs : s.Nonempty) :
    HasLaw (fun ω ↦ ∑ m ∈ s, t N (m + 1) ω) (gammaMeasure (s.card : ℝ) (N : ℝ)) P := by
  have hlaw := (ht.iIndepFun hN).hasLaw_sum_gammaMeasure (Nat.cast_pos.mpr hN) hs
    (fun _ _ ↦ one_pos) fun m _ ↦ ht.hasLaw hN (Nat.succ_pos m)
  have hsum : (∑ _ ∈ s, (1 : ℝ)) = (s.card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  rwa [hsum] at hlaw

end Helpers

/-! ### 2. Joint density of `(τᵢ, t_{i+1})` -/

section Increment

/-- Joint probability density function of `(τᵢ, t_{i+1})` under renewal sampling of rate `N`:
`f(a, b) = (N^{i+1} / Γ(i)) a^{i-1} e^{-N(a + b)}` on `0 < a, 0 < b`. -/
@[expose] noncomputable def renewalTimeIncrementPDF (N i : ℕ) (p : ℝ × ℝ) : ℝ :=
  if 0 < p.1 ∧ 0 < p.2 then
    (N : ℝ) ^ (i + 1) / Real.Gamma (i : ℝ) * p.1 ^ ((i : ℝ) - 1) *
      Real.exp (-((N : ℝ) * (p.1 + p.2)))
  else 0

/-- Definitional expansion of `renewalTimeIncrementPDF`. -/
theorem renewalTimeIncrementPDF_def (N i : ℕ) (p : ℝ × ℝ) :
    renewalTimeIncrementPDF N i p =
      if 0 < p.1 ∧ 0 < p.2 then
        (N : ℝ) ^ (i + 1) / Real.Gamma (i : ℝ) * p.1 ^ ((i : ℝ) - 1) *
          Real.exp (-((N : ℝ) * (p.1 + p.2)))
      else 0 := rfl

private lemma measurable_renewalTimeIncrementPDF (N i : ℕ) :
    Measurable (renewalTimeIncrementPDF N i) := by
  unfold renewalTimeIncrementPDF
  exact Measurable.ite
    ((measurableSet_Ioi.preimage measurable_fst).inter
      (measurableSet_Ioi.preimage measurable_snd))
    (by fun_prop) measurable_const

/-- Under `IsRenewalIncrements P t`, for `N ≥ 1` and `i ≥ 1`, the joint law of
`(τᵢ, t_{i+1})` has Lebesgue density `renewalTimeIncrementPDF N i`. -/
theorem map_renewalTime_increment_eq_withDensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {t : ℕ → ℕ → Ω → ℝ} (ht : IsRenewalIncrements P t) {N i : ℕ}
    (hN : 1 ≤ N) (hi : 1 ≤ i) :
    P.map (fun ω ↦ ((renewalTime N i t ω : ℝ), t N (i + 1) ω)) =
      (volume.prod volume).withDensity
        (fun p ↦ ENNReal.ofReal (renewalTimeIncrementPDF N i p)) := by
  let _ : IsProbabilityMeasure P := ht.isProbabilityMeasure
  have hr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr hi
  let S : Ω → ℝ := fun ω ↦ ∑ m ∈ Finset.range i, t N (m + 1) ω
  have hS_law : HasLaw S (gammaMeasure (i : ℝ) (N : ℝ)) P := by
    have hlaw := hasLaw_finset_sum_gammaMeasure ht hN
      (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hi))
    rwa [Finset.card_range] at hlaw
  have ht_law : HasLaw (t N (i + 1)) (expMeasure (N : ℝ)) P := ht.hasLaw hN (Nat.succ_pos i)
  have hindep : IndepFun S (t N (i + 1)) P :=
    indepFun_finset_sum_of_notMem (ht.iIndepFun hN)
      (fun m ↦ (ht.hasLaw hN (Nat.succ_pos m)).aemeasurable)
      (Finset.notMem_range_self (n := i))
  have hae : (fun ω ↦ ((renewalTime N i t ω : ℝ), t N (i + 1) ω)) =ᵐ[P]
      fun ω ↦ (S ω, t N (i + 1) ω) := by
    filter_upwards [ht.ae_renewalTime_coe hN] with ω hω
    exact Prod.ext hω rfl
  have hexp_def : expMeasure (N : ℝ) =
      volume.withDensity fun x ↦ ENNReal.ofReal (exponentialPDFReal (N : ℝ) x) := rfl
  rw [Measure.map_congr hae, (hindep.hasLaw_prod hS_law ht_law).map_eq,
    gammaMeasure_eq_withDensity_ofReal, hexp_def,
    withDensity_prod_withDensity volume volume _ _
      (measurable_gammaPDFReal _ _).ennreal_ofReal
      (measurable_exponentialPDFReal _).ennreal_ofReal
      (fun _ ↦ ENNReal.ofReal_ne_top) (fun _ ↦ ENNReal.ofReal_ne_top)]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_ne_zero_prod₂] with p ⟨hp1, hp2⟩
  rw [← ENNReal.ofReal_mul (gammaPDFReal_nonneg hi_pos hr p.1), renewalTimeIncrementPDF_def]
  congr 1
  by_cases ha : 0 < p.1
  · by_cases hb : 0 < p.2
    · rw [ite_eq_left ⟨ha, hb⟩, gammaPDFReal_of_nonneg ha.le, exponentialPDFReal,
        gammaPDFReal_of_nonneg hb.le]
      simp only [Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one,
        Real.rpow_natCast]
      have hexp : Real.exp (-((N : ℝ) * p.1)) * Real.exp (-((N : ℝ) * p.2)) =
          Real.exp (-((N : ℝ) * (p.1 + p.2))) := by
        rw [← Real.exp_add]; congr 1; ring
      calc ((N : ℝ) ^ i / Real.Gamma (i : ℝ) * p.1 ^ ((i : ℝ) - 1) *
              Real.exp (-((N : ℝ) * p.1))) * ((N : ℝ) * Real.exp (-((N : ℝ) * p.2)))
        _ = ((N : ℝ) ^ i * (N : ℝ)) / Real.Gamma (i : ℝ) * p.1 ^ ((i : ℝ) - 1) *
              (Real.exp (-((N : ℝ) * p.1)) * Real.exp (-((N : ℝ) * p.2))) := by ring
        _ = (N : ℝ) ^ (i + 1) / Real.Gamma (i : ℝ) * p.1 ^ ((i : ℝ) - 1) *
              Real.exp (-((N : ℝ) * (p.1 + p.2))) := by rw [pow_succ, hexp]
    · have hb_lt : p.2 < 0 := lt_of_le_of_ne (not_lt.mp hb) hp2
      have hexp_neg : exponentialPDFReal (N : ℝ) p.2 = 0 := by
        rw [exponentialPDFReal, gammaPDFReal, ite_eq_right hb_lt.not_ge]
      rw [ite_eq_right (fun h ↦ hb h.2), hexp_neg, mul_zero]
  · have ha_lt : p.1 < 0 := lt_of_le_of_ne (not_lt.mp ha) hp1
    rw [ite_eq_right (fun h ↦ ha h.1), gammaPDFReal, ite_eq_right ha_lt.not_ge, zero_mul]

/-- Under `IsRenewalIncrements P t`, for `N ≥ 1` and `i ≥ 1`, `(τᵢ, t_{i+1})` has a Lebesgue
probability density function. -/
theorem hasPDF_renewalTime_increment {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {t : ℕ → ℕ → Ω → ℝ} (ht : IsRenewalIncrements P t) {N i : ℕ}
    (hN : 1 ≤ N) (hi : 1 ≤ i) :
    HasPDF (fun ω ↦ ((renewalTime N i t ω : ℝ), t N (i + 1) ω)) P (volume.prod volume) :=
  hasPDF_of_map_eq_withDensity
    (((ht.aemeasurable_renewalTime hN).coe_nnreal_real).prodMk
      (ht.hasLaw hN (Nat.succ_pos i)).aemeasurable)
    _ (measurable_renewalTimeIncrementPDF N i).ennreal_ofReal.aemeasurable
    (map_renewalTime_increment_eq_withDensity ht hN hi)

end Increment

/-! ### 3. Joint density of `(τᵢ, τ_{i+1})` -/

section Pair

/-- Joint probability density function of `(τᵢ, τ_{i+1})` under renewal sampling of rate `N`:
`f(a, b) = (N^{i+1} / Γ(i)) a^{i-1} e^{-N b}` on `0 < a < b`. -/
@[expose] noncomputable def renewalTimePairPDF (N i : ℕ) (p : ℝ × ℝ) : ℝ :=
  if 0 < p.1 ∧ p.1 < p.2 then
    (N : ℝ) ^ (i + 1) / Real.Gamma (i : ℝ) * p.1 ^ ((i : ℝ) - 1) *
      Real.exp (-((N : ℝ) * p.2))
  else 0

/-- Definitional expansion of `renewalTimePairPDF`. -/
theorem renewalTimePairPDF_def (N i : ℕ) (p : ℝ × ℝ) :
    renewalTimePairPDF N i p =
      if 0 < p.1 ∧ p.1 < p.2 then
        (N : ℝ) ^ (i + 1) / Real.Gamma (i : ℝ) * p.1 ^ ((i : ℝ) - 1) *
          Real.exp (-((N : ℝ) * p.2))
      else 0 := rfl

private lemma measurable_renewalTimePairPDF (N i : ℕ) :
    Measurable (renewalTimePairPDF N i) := by
  unfold renewalTimePairPDF
  exact Measurable.ite
    ((measurableSet_Ioi.preimage measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_snd))
    (by fun_prop) measurable_const

/-- Under `IsRenewalIncrements P t`, for `N ≥ 1` and `i ≥ 1`, the joint law of
`(τᵢ, τ_{i+1})` has Lebesgue density `renewalTimePairPDF N i`. -/
theorem map_renewalTime_pair_eq_withDensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {t : ℕ → ℕ → Ω → ℝ} (ht : IsRenewalIncrements P t) {N i : ℕ}
    (hN : 1 ≤ N) (hi : 1 ≤ i) :
    P.map (fun ω ↦ ((renewalTime N i t ω : ℝ), (renewalTime N (i + 1) t ω : ℝ))) =
      (volume.prod volume).withDensity
        (fun p ↦ ENNReal.ofReal (renewalTimePairPDF N i p)) := by
  have hae : (fun ω ↦ ((renewalTime N i t ω : ℝ), (renewalTime N (i + 1) t ω : ℝ))) =ᵐ[P]
      shear₂ ∘ fun ω ↦ ((renewalTime N i t ω : ℝ), t N (i + 1) ω) := by
    filter_upwards [ht.ae_pos_increment hN (Nat.succ_pos i)] with ω hpos
    ext
    · rfl
    · simp [shear₂, renewalTime_succ, Real.coe_toNNReal _ hpos.le]
  have hae_meas : AEMeasurable (fun ω ↦ ((renewalTime N i t ω : ℝ), t N (i + 1) ω)) P :=
    ((ht.aemeasurable_renewalTime hN).coe_nnreal_real).prodMk
      (ht.hasLaw hN (Nat.succ_pos i)).aemeasurable
  rw [Measure.map_congr hae, ← AEMeasurable.map_map_of_aemeasurable measurable_shear₂.aemeasurable
    hae_meas, map_renewalTime_increment_eq_withDensity ht hN hi,
    map_withDensity_of_inv measurable_shear₂ measurable_invShear₂
      invShear₂_shear₂ map_shear₂_volume
      (measurable_renewalTimeIncrementPDF N i).ennreal_ofReal]
  congr 1
  ext p
  simp only [Function.comp_apply, renewalTimeIncrementPDF_def, renewalTimePairPDF_def, invShear₂]
  congr 1
  by_cases h1 : 0 < p.1 ∧ 0 < p.2 - p.1
  · have h2 : 0 < p.1 ∧ p.1 < p.2 := ⟨h1.1, by linarith [h1.2]⟩
    simp only [h1, h2, and_self, add_sub_cancel]
  · have h2 : ¬(0 < p.1 ∧ p.1 < p.2) := fun h ↦ h1 ⟨h.1, by linarith [h.2]⟩
    simp only [h1, h2, ↓reduceIte]

/-- Under `IsRenewalIncrements P t`, for `N ≥ 1` and `i ≥ 1`, `(τᵢ, τ_{i+1})` has a Lebesgue
probability density function. -/
theorem hasPDF_renewalTime_pair {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {t : ℕ → ℕ → Ω → ℝ} (ht : IsRenewalIncrements P t) {N i : ℕ}
    (hN : 1 ≤ N) (hi : 1 ≤ i) :
    HasPDF (fun ω ↦ ((renewalTime N i t ω : ℝ), (renewalTime N (i + 1) t ω : ℝ))) P
      (volume.prod volume) :=
  hasPDF_of_map_eq_withDensity
    (((ht.aemeasurable_renewalTime hN).coe_nnreal_real).prodMk
      ((ht.aemeasurable_renewalTime hN).coe_nnreal_real))
    _ (measurable_renewalTimePairPDF N i).ennreal_ofReal.aemeasurable
    (map_renewalTime_pair_eq_withDensity ht hN hi)

end Pair

/-! ### 4. Joint density of `(τ_{i-1}, t_i, t_{i+1})` -/

section TwoIncrements

/-- Joint probability density function of `(τ_{i-1}, t_i, t_{i+1})` under renewal sampling of
rate `N`: `f(a, b, c) = (N^{i+1} / Γ(i - 1)) a^{i-2} e^{-N(a + b + c)}` on
`0 < a, 0 < b, 0 < c`. -/
@[expose] noncomputable def renewalTimeTwoIncrementsPDF (N i : ℕ) (p : ℝ × ℝ × ℝ) : ℝ :=
  if 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 then
    (N : ℝ) ^ (i + 1) / Real.Gamma ((i - 1 : ℕ) : ℝ) *
      p.1 ^ (((i - 1 : ℕ) : ℝ) - 1) * Real.exp (-((N : ℝ) * (p.1 + p.2.1 + p.2.2)))
  else 0

/-- Definitional expansion of `renewalTimeTwoIncrementsPDF`. -/
theorem renewalTimeTwoIncrementsPDF_def (N i : ℕ) (p : ℝ × ℝ × ℝ) :
    renewalTimeTwoIncrementsPDF N i p =
      if 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 then
        (N : ℝ) ^ (i + 1) / Real.Gamma ((i - 1 : ℕ) : ℝ) *
          p.1 ^ (((i - 1 : ℕ) : ℝ) - 1) * Real.exp (-((N : ℝ) * (p.1 + p.2.1 + p.2.2)))
      else 0 := rfl

private lemma measurable_renewalTimeTwoIncrementsPDF (N i : ℕ) :
    Measurable (renewalTimeTwoIncrementsPDF N i) := by
  unfold renewalTimeTwoIncrementsPDF
  exact Measurable.ite
    ((measurableSet_Ioi.preimage measurable_fst).inter
      ((measurableSet_Ioi.preimage (measurable_fst.comp measurable_snd)).inter
        (measurableSet_Ioi.preimage (measurable_snd.comp measurable_snd))))
    (by fun_prop) measurable_const

/-- Under `IsRenewalIncrements P t`, for `N ≥ 1` and `i ≥ 2`, the joint law of
`(τ_{i-1}, t_i, t_{i+1})` has Lebesgue density `renewalTimeTwoIncrementsPDF N i`. -/
theorem map_renewalTime_two_increments_eq_withDensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {t : ℕ → ℕ → Ω → ℝ} (ht : IsRenewalIncrements P t) {N i : ℕ}
    (hN : 1 ≤ N) (hi : 2 ≤ i) :
    P.map (fun ω ↦ ((renewalTime N (i - 1) t ω : ℝ), t N i ω, t N (i + 1) ω)) =
      (volume.prod (volume.prod volume)).withDensity
        (fun p ↦ ENNReal.ofReal (renewalTimeTwoIncrementsPDF N i p)) := by
  let _ : IsProbabilityMeasure P := ht.isProbabilityMeasure
  have hr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hi1 : 1 ≤ i - 1 := by omega
  have hi1_pos : (0 : ℝ) < ((i - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hi1
  let S : Ω → ℝ := fun ω ↦ ∑ m ∈ Finset.range (i - 1), t N (m + 1) ω
  have hS_law : HasLaw S (gammaMeasure ((i - 1 : ℕ) : ℝ) (N : ℝ)) P := by
    have hlaw := hasLaw_finset_sum_gammaMeasure ht hN
      (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hi1))
    rwa [Finset.card_range] at hlaw
  have hti_law : HasLaw (t N i) (expMeasure (N : ℝ)) P := ht.hasLaw hN (by omega)
  have hti1_law : HasLaw (t N (i + 1)) (expMeasure (N : ℝ)) P := ht.hasLaw hN (Nat.succ_pos i)
  have hindep_bc : IndepFun (t N i) (t N (i + 1)) P := by
    have h2 := (ht.iIndepFun hN).indepFun (i := i - 1) (j := i) (by omega)
    have hidx : (i - 1) + 1 = i := by omega
    rwa [hidx] at h2
  have hindep_abc : IndepFun S (fun ω ↦ (t N i ω, t N (i + 1) ω)) P := by
    have hdisj : Disjoint (Finset.range (i - 1)) ({i - 1, i} : Finset ℕ) := by
      rw [Finset.disjoint_iff_ne]
      intro m hm k hk
      rw [Finset.mem_range] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      omega
    have hblocks := (ht.iIndepFun hN).indepFun_finset₀ (Finset.range (i - 1)) {i - 1, i} hdisj
      fun m ↦ (ht.hasLaw hN (Nat.succ_pos m)).aemeasurable
    let g₁ : (Finset.range (i - 1) → ℝ) → ℝ := fun f ↦ ∑ m : Finset.range (i - 1), f m
    let g₂ : (({i - 1, i} : Finset ℕ) → ℝ) → ℝ × ℝ := fun f ↦
      (f ⟨i - 1, by simp⟩, f ⟨i, by simp⟩)
    have hg₁ : Measurable g₁ := Finset.measurable_sum Finset.univ fun m _ ↦ measurable_pi_apply m
    have hg₂ : Measurable g₂ := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    have hcomp := hblocks.comp hg₁ hg₂
    have hS_eq : (g₁ ∘ fun ω (m : Finset.range (i - 1)) ↦ t N (m.1 + 1) ω) = S := by
      ext ω; exact Finset.sum_attach (Finset.range (i - 1)) fun m ↦ t N (m + 1) ω
    have hbc_eq : (g₂ ∘ fun ω (m : ({i - 1, i} : Finset ℕ)) ↦ t N (m.1 + 1) ω) =
        fun ω ↦ (t N i ω, t N (i + 1) ω) := by
      ext ω
      · have hidx : (i - 1) + 1 = i := by omega
        simp [g₂, hidx]
      · rfl
    rwa [hS_eq, hbc_eq] at hcomp
  have hae : (fun ω ↦ ((renewalTime N (i - 1) t ω : ℝ), t N i ω, t N (i + 1) ω)) =ᵐ[P]
      fun ω ↦ (S ω, t N i ω, t N (i + 1) ω) := by
    filter_upwards [ht.ae_renewalTime_coe (i := i - 1) hN] with ω hω
    exact Prod.ext hω rfl
  have hexp_def : expMeasure (N : ℝ) =
      volume.withDensity fun x ↦ ENNReal.ofReal (exponentialPDFReal (N : ℝ) x) := rfl
  have hg_bc : Measurable fun p : ℝ × ℝ ↦
      ENNReal.ofReal (exponentialPDFReal (N : ℝ) p.1) *
        ENNReal.ofReal (exponentialPDFReal (N : ℝ) p.2) :=
    ((measurable_exponentialPDFReal _).ennreal_ofReal.comp measurable_fst).mul
      ((measurable_exponentialPDFReal _).ennreal_ofReal.comp measurable_snd)
  have hprod_bc :
      (volume.withDensity fun x ↦ ENNReal.ofReal (exponentialPDFReal (N : ℝ) x)).prod
        (volume.withDensity fun x ↦ ENNReal.ofReal (exponentialPDFReal (N : ℝ) x)) =
      (volume.prod volume).withDensity fun p : ℝ × ℝ ↦
        ENNReal.ofReal (exponentialPDFReal (N : ℝ) p.1) *
          ENNReal.ofReal (exponentialPDFReal (N : ℝ) p.2) :=
    withDensity_prod_withDensity volume volume _ _
      (measurable_exponentialPDFReal _).ennreal_ofReal
      (measurable_exponentialPDFReal _).ennreal_ofReal
      (fun _ ↦ ENNReal.ofReal_ne_top) (fun _ ↦ ENNReal.ofReal_ne_top)
  rw [Measure.map_congr hae,
    (hindep_abc.hasLaw_prod hS_law (hindep_bc.hasLaw_prod hti_law hti1_law)).map_eq,
    gammaMeasure_eq_withDensity_ofReal, hexp_def, hprod_bc,
    withDensity_prod_withDensity volume (volume.prod volume) _ _
      (measurable_gammaPDFReal _ _).ennreal_ofReal hg_bc
      (fun _ ↦ ENNReal.ofReal_ne_top)
      (fun _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_ne_zero_prod₃] with p ⟨hp1, hp21, hp22⟩
  rw [← ENNReal.ofReal_mul (exponentialPDFReal_nonneg hr p.2.1),
    ← ENNReal.ofReal_mul (gammaPDFReal_nonneg hi1_pos hr p.1),
    renewalTimeTwoIncrementsPDF_def]
  congr 1
  by_cases ha : 0 < p.1
  · by_cases hb : 0 < p.2.1
    · by_cases hc : 0 < p.2.2
      · rw [ite_eq_left ⟨ha, hb, hc⟩, gammaPDFReal_of_nonneg ha.le,
          exponentialPDFReal, gammaPDFReal_of_nonneg hb.le,
          exponentialPDFReal, gammaPDFReal_of_nonneg hc.le]
        simp only [Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one,
          Real.rpow_natCast]
        have hpow : (N : ℝ) ^ (i - 1) * (N : ℝ) * (N : ℝ) = (N : ℝ) ^ (i + 1) := by
          rw [← pow_succ, ← pow_succ]; congr 1; omega
        have hexp : Real.exp (-((N : ℝ) * p.1)) *
            (Real.exp (-((N : ℝ) * p.2.1)) * Real.exp (-((N : ℝ) * p.2.2))) =
            Real.exp (-((N : ℝ) * (p.1 + p.2.1 + p.2.2))) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        calc ((N : ℝ) ^ (i - 1) / Real.Gamma ((i - 1 : ℕ) : ℝ) *
                p.1 ^ (((i - 1 : ℕ) : ℝ) - 1) * Real.exp (-((N : ℝ) * p.1))) *
              (((N : ℝ) * Real.exp (-((N : ℝ) * p.2.1))) *
                ((N : ℝ) * Real.exp (-((N : ℝ) * p.2.2))))
          _ = ((N : ℝ) ^ (i - 1) * (N : ℝ) * (N : ℝ)) / Real.Gamma ((i - 1 : ℕ) : ℝ) *
                p.1 ^ (((i - 1 : ℕ) : ℝ) - 1) *
                (Real.exp (-((N : ℝ) * p.1)) *
                  (Real.exp (-((N : ℝ) * p.2.1)) * Real.exp (-((N : ℝ) * p.2.2)))) := by ring
          _ = (N : ℝ) ^ (i + 1) / Real.Gamma ((i - 1 : ℕ) : ℝ) *
                p.1 ^ (((i - 1 : ℕ) : ℝ) - 1) *
                Real.exp (-((N : ℝ) * (p.1 + p.2.1 + p.2.2))) := by rw [hpow, hexp]
      · have hc_lt : p.2.2 < 0 := lt_of_le_of_ne (not_lt.mp hc) hp22
        have hexp_neg : exponentialPDFReal (N : ℝ) p.2.2 = 0 := by
          rw [exponentialPDFReal, gammaPDFReal, ite_eq_right hc_lt.not_ge]
        rw [ite_eq_right (fun h ↦ hc h.2.2), hexp_neg, mul_zero, mul_zero]
    · have hb_lt : p.2.1 < 0 := lt_of_le_of_ne (not_lt.mp hb) hp21
      have hexp_neg : exponentialPDFReal (N : ℝ) p.2.1 = 0 := by
        rw [exponentialPDFReal, gammaPDFReal, ite_eq_right hb_lt.not_ge]
      rw [ite_eq_right (fun h ↦ hb h.2.1), hexp_neg, zero_mul, mul_zero]
  · have ha_lt : p.1 < 0 := lt_of_le_of_ne (not_lt.mp ha) hp1
    rw [ite_eq_right (fun h ↦ ha h.1), gammaPDFReal, ite_eq_right ha_lt.not_ge, zero_mul]

/-- Under `IsRenewalIncrements P t`, for `N ≥ 1` and `i ≥ 2`, `(τ_{i-1}, t_i, t_{i+1})` has a
Lebesgue probability density function. -/
theorem hasPDF_renewalTime_two_increments {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {t : ℕ → ℕ → Ω → ℝ} (ht : IsRenewalIncrements P t) {N i : ℕ}
    (hN : 1 ≤ N) (hi : 2 ≤ i) :
    HasPDF (fun ω ↦ ((renewalTime N (i - 1) t ω : ℝ), t N i ω, t N (i + 1) ω)) P
      (volume.prod (volume.prod volume)) :=
  hasPDF_of_map_eq_withDensity
    (((ht.aemeasurable_renewalTime hN).coe_nnreal_real).prodMk
      ((ht.hasLaw hN (by omega)).aemeasurable.prodMk
        (ht.hasLaw hN (Nat.succ_pos i)).aemeasurable))
    _ (measurable_renewalTimeTwoIncrementsPDF N i).ennreal_ofReal.aemeasurable
    (map_renewalTime_two_increments_eq_withDensity ht hN hi)

end TwoIncrements

/-! ### 5. Joint density of `(τ_{i-1}, τ_i, τ_{i+1})` -/

section Triple

/-- Joint probability density function of `(τ_{i-1}, τ_i, τ_{i+1})` under renewal sampling of
rate `N`: `f(a, b, c) = (N^{i+1} / Γ(i - 1)) a^{i-2} e^{-N c}` on `0 < a < b < c`. -/
@[expose] noncomputable def renewalTimeTriplePDF (N i : ℕ) (p : ℝ × ℝ × ℝ) : ℝ :=
  if 0 < p.1 ∧ p.1 < p.2.1 ∧ p.2.1 < p.2.2 then
    (N : ℝ) ^ (i + 1) / Real.Gamma ((i - 1 : ℕ) : ℝ) *
      p.1 ^ (((i - 1 : ℕ) : ℝ) - 1) * Real.exp (-((N : ℝ) * p.2.2))
  else 0

/-- Definitional expansion of `renewalTimeTriplePDF`. -/
theorem renewalTimeTriplePDF_def (N i : ℕ) (p : ℝ × ℝ × ℝ) :
    renewalTimeTriplePDF N i p =
      if 0 < p.1 ∧ p.1 < p.2.1 ∧ p.2.1 < p.2.2 then
        (N : ℝ) ^ (i + 1) / Real.Gamma ((i - 1 : ℕ) : ℝ) *
          p.1 ^ (((i - 1 : ℕ) : ℝ) - 1) * Real.exp (-((N : ℝ) * p.2.2))
      else 0 := rfl

private lemma measurable_renewalTimeTriplePDF (N i : ℕ) :
    Measurable (renewalTimeTriplePDF N i) := by
  unfold renewalTimeTriplePDF
  exact Measurable.ite
    ((measurableSet_Ioi.preimage measurable_fst).inter
      ((measurableSet_lt measurable_fst (measurable_fst.comp measurable_snd)).inter
        (measurableSet_lt (measurable_fst.comp measurable_snd)
          (measurable_snd.comp measurable_snd))))
    (by fun_prop) measurable_const

/-- Under `IsRenewalIncrements P t`, for `N ≥ 1` and `i ≥ 2`, the joint law of
`(τ_{i-1}, τ_i, τ_{i+1})` has Lebesgue density `renewalTimeTriplePDF N i`. -/
theorem map_renewalTime_triple_eq_withDensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {t : ℕ → ℕ → Ω → ℝ} (ht : IsRenewalIncrements P t) {N i : ℕ}
    (hN : 1 ≤ N) (hi : 2 ≤ i) :
    P.map (fun ω ↦
      ((renewalTime N (i - 1) t ω : ℝ), (renewalTime N i t ω : ℝ),
        (renewalTime N (i + 1) t ω : ℝ))) =
      (volume.prod (volume.prod volume)).withDensity
        (fun p ↦ ENNReal.ofReal (renewalTimeTriplePDF N i p)) := by
  have hae : (fun ω ↦
      ((renewalTime N (i - 1) t ω : ℝ), (renewalTime N i t ω : ℝ),
        (renewalTime N (i + 1) t ω : ℝ))) =ᵐ[P]
      shear₃ ∘ fun ω ↦ ((renewalTime N (i - 1) t ω : ℝ), t N i ω, t N (i + 1) ω) := by
    filter_upwards [ht.ae_pos_increment hN (by omega : 1 ≤ i),
      ht.ae_pos_increment hN (Nat.succ_pos i)] with ω hpi hpi1
    have hidx : (i - 1) + 1 = i := by omega
    have hti : (renewalTime N i t ω : ℝ) =
        (renewalTime N (i - 1) t ω : ℝ) + t N i ω := by
      have h0 : 0 ≤ t N ((i - 1) + 1) ω := by rw [hidx]; exact hpi.le
      conv_lhs => rw [← hidx, renewalTime_succ]
      rw [NNReal.coe_add, Real.coe_toNNReal _ h0, hidx]
    ext
    · rfl
    · simp [shear₃, hti]
    · simp [shear₃, renewalTime_succ, Real.coe_toNNReal _ hpi1.le, hti, add_assoc]
  have hae_meas :
      AEMeasurable (fun ω ↦ ((renewalTime N (i - 1) t ω : ℝ), t N i ω, t N (i + 1) ω)) P :=
    ((ht.aemeasurable_renewalTime hN).coe_nnreal_real).prodMk
      ((ht.hasLaw hN (by omega)).aemeasurable.prodMk
        (ht.hasLaw hN (Nat.succ_pos i)).aemeasurable)
  rw [Measure.map_congr hae, ← AEMeasurable.map_map_of_aemeasurable measurable_shear₃.aemeasurable
    hae_meas, map_renewalTime_two_increments_eq_withDensity ht hN hi,
    map_withDensity_of_inv measurable_shear₃ measurable_invShear₃
      invShear₃_shear₃ map_shear₃_volume
      (measurable_renewalTimeTwoIncrementsPDF N i).ennreal_ofReal]
  congr 1
  ext p
  simp only [Function.comp_apply, renewalTimeTwoIncrementsPDF_def, renewalTimeTriplePDF_def,
    invShear₃]
  congr 1
  by_cases h1 : 0 < p.1 ∧ 0 < p.2.1 - p.1 ∧ 0 < p.2.2 - p.2.1
  · have h2 : 0 < p.1 ∧ p.1 < p.2.1 ∧ p.2.1 < p.2.2 :=
      ⟨h1.1, by linarith [h1.2.1], by linarith [h1.2.2]⟩
    have hsum : p.1 + (p.2.1 - p.1) + (p.2.2 - p.2.1) = p.2.2 := by ring
    simp only [h1, h2, and_self, hsum]
  · have h2 : ¬(0 < p.1 ∧ p.1 < p.2.1 ∧ p.2.1 < p.2.2) :=
      fun h ↦ h1 ⟨h.1, by linarith [h.2.1], by linarith [h.2.2]⟩
    simp only [h1, h2, ↓reduceIte]

/-- Under `IsRenewalIncrements P t`, for `N ≥ 1` and `i ≥ 2`, `(τ_{i-1}, τ_i, τ_{i+1})` has a
Lebesgue probability density function. -/
theorem hasPDF_renewalTime_triple {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {t : ℕ → ℕ → Ω → ℝ} (ht : IsRenewalIncrements P t) {N i : ℕ}
    (hN : 1 ≤ N) (hi : 2 ≤ i) :
    HasPDF (fun ω ↦
      ((renewalTime N (i - 1) t ω : ℝ), (renewalTime N i t ω : ℝ),
        (renewalTime N (i + 1) t ω : ℝ))) P (volume.prod (volume.prod volume)) :=
  hasPDF_of_map_eq_withDensity
    (((ht.aemeasurable_renewalTime hN).coe_nnreal_real).prodMk
      (((ht.aemeasurable_renewalTime hN).coe_nnreal_real).prodMk
        ((ht.aemeasurable_renewalTime hN).coe_nnreal_real)))
    _ (measurable_renewalTimeTriplePDF N i).ennreal_ofReal.aemeasurable
    (map_renewalTime_triple_eq_withDensity ht hN hi)

end Triple

/-! ### 6. Joint density of `(τ_j, τ_{j+1}, τ_i, τ_{i+1})` -/

section Four

/-- Joint probability density function of `(τ_j, τ_{j+1}, τ_i, τ_{i+1})` under renewal sampling
of rate `N`: `f(a, b, c, d) = (N^{i+1} / (Γ(j) Γ(i - j - 1))) a^{j-1} (c - b)^{i-j-2} e^{-N d}`
on `0 < a < b < c < d`. -/
@[expose] noncomputable def renewalTimeFourPDF (N j i : ℕ) (p : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  if 0 < p.1 ∧ p.1 < p.2.1 ∧ p.2.1 < p.2.2.1 ∧ p.2.2.1 < p.2.2.2 then
    (N : ℝ) ^ (i + 1) / (Real.Gamma (j : ℝ) * Real.Gamma ((i - j - 1 : ℕ) : ℝ)) *
      p.1 ^ ((j : ℝ) - 1) * (p.2.2.1 - p.2.1) ^ (((i - j - 1 : ℕ) : ℝ) - 1) *
      Real.exp (-((N : ℝ) * p.2.2.2))
  else 0

/-- Definitional expansion of `renewalTimeFourPDF`. -/
theorem renewalTimeFourPDF_def (N j i : ℕ) (p : ℝ × ℝ × ℝ × ℝ) :
    renewalTimeFourPDF N j i p =
      if 0 < p.1 ∧ p.1 < p.2.1 ∧ p.2.1 < p.2.2.1 ∧ p.2.2.1 < p.2.2.2 then
        (N : ℝ) ^ (i + 1) / (Real.Gamma (j : ℝ) * Real.Gamma ((i - j - 1 : ℕ) : ℝ)) *
          p.1 ^ ((j : ℝ) - 1) * (p.2.2.1 - p.2.1) ^ (((i - j - 1 : ℕ) : ℝ) - 1) *
          Real.exp (-((N : ℝ) * p.2.2.2))
      else 0 := rfl

private lemma measurable_renewalTimeFourPDF (N j i : ℕ) :
    Measurable (renewalTimeFourPDF N j i) := by
  unfold renewalTimeFourPDF
  exact Measurable.ite
    ((measurableSet_Ioi.preimage measurable_fst).inter
      ((measurableSet_lt measurable_fst (measurable_fst.comp measurable_snd)).inter
        ((measurableSet_lt (measurable_fst.comp measurable_snd)
            (measurable_fst.comp (measurable_snd.comp measurable_snd))).inter
          (measurableSet_lt (measurable_fst.comp (measurable_snd.comp measurable_snd))
            (measurable_snd.comp (measurable_snd.comp measurable_snd))))))
    (by fun_prop) measurable_const

private noncomputable def renewalBlockIncrementsPDF (N j k : ℕ) (p : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  if 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2.1 ∧ 0 < p.2.2.2 then
    (N : ℝ) ^ (j + 1 + k + 1) / (Real.Gamma (j : ℝ) * Real.Gamma (k : ℝ)) *
      p.1 ^ ((j : ℝ) - 1) * p.2.2.1 ^ ((k : ℝ) - 1) *
      Real.exp (-((N : ℝ) * (p.1 + p.2.1 + p.2.2.1 + p.2.2.2)))
  else 0

private lemma measurable_renewalBlockIncrementsPDF (N j k : ℕ) :
    Measurable (renewalBlockIncrementsPDF N j k) := by
  unfold renewalBlockIncrementsPDF
  exact Measurable.ite
    ((measurableSet_Ioi.preimage measurable_fst).inter
      ((measurableSet_Ioi.preimage (measurable_fst.comp measurable_snd)).inter
        ((measurableSet_Ioi.preimage
            (measurable_fst.comp (measurable_snd.comp measurable_snd))).inter
          (measurableSet_Ioi.preimage
            (measurable_snd.comp (measurable_snd.comp measurable_snd))))))
    (by fun_prop) measurable_const

/-- Under `IsRenewalIncrements P t`, for `N ≥ 1`, `j ≥ 1`, and `j + 2 ≤ i`, the joint law of
`(τ_j, τ_{j+1}, τ_i, τ_{i+1})` has Lebesgue density `renewalTimeFourPDF N j i`. -/
theorem map_renewalTime_four_eq_withDensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {t : ℕ → ℕ → Ω → ℝ} (ht : IsRenewalIncrements P t) {N j i : ℕ}
    (hN : 1 ≤ N) (hj : 1 ≤ j) (hij : j + 2 ≤ i) :
    P.map (fun ω ↦
      ((renewalTime N j t ω : ℝ), (renewalTime N (j + 1) t ω : ℝ),
        (renewalTime N i t ω : ℝ), (renewalTime N (i + 1) t ω : ℝ))) =
      (volume.prod (volume.prod (volume.prod volume))).withDensity
        (fun p ↦ ENNReal.ofReal (renewalTimeFourPDF N j i p)) := by
  let _ : IsProbabilityMeasure P := ht.isProbabilityMeasure
  have hr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let k : ℕ := i - j - 1
  have hk : 1 ≤ k := by omega
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let U₁ : Ω → ℝ := fun ω ↦ ∑ m ∈ Finset.range j, t N (m + 1) ω
  let U₂ : Ω → ℝ := fun ω ↦ t N (j + 1) ω
  let U₃ : Ω → ℝ := fun ω ↦ ∑ m ∈ Finset.Ico (j + 1) i, t N (m + 1) ω
  let U₄ : Ω → ℝ := fun ω ↦ t N (i + 1) ω
  have hU₁_law : HasLaw U₁ (gammaMeasure (j : ℝ) (N : ℝ)) P := by
    have hlaw := hasLaw_finset_sum_gammaMeasure ht hN
      (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hj))
    rwa [Finset.card_range] at hlaw
  have hU₂_law : HasLaw U₂ (expMeasure (N : ℝ)) P := ht.hasLaw hN (Nat.succ_pos j)
  have hU₃_law : HasLaw U₃ (gammaMeasure (k : ℝ) (N : ℝ)) P := by
    have hlaw := hasLaw_finset_sum_gammaMeasure ht hN
      (Finset.nonempty_Ico.mpr (show j + 1 < i by omega))
    rwa [Nat.card_Ico] at hlaw
  have hU₄_law : HasLaw U₄ (expMeasure (N : ℝ)) P := ht.hasLaw hN (Nat.succ_pos i)
  have hindep₃₄ : IndepFun U₃ U₄ P :=
    indepFun_finset_sum_of_notMem (ht.iIndepFun hN)
      (fun m ↦ (ht.hasLaw hN (Nat.succ_pos m)).aemeasurable) (by simp [Finset.mem_Ico])
  have hindep₂₃₄ : IndepFun U₂ (fun ω ↦ (U₃ ω, U₄ ω)) P := by
    have hdisj : Disjoint ({j} : Finset ℕ) (Finset.Icc (j + 1) i) := by
      rw [Finset.disjoint_singleton_left, Finset.mem_Icc]; omega
    have hblocks := (ht.iIndepFun hN).indepFun_finset₀ ({j} : Finset ℕ)
      (Finset.Icc (j + 1) i) hdisj
      fun m ↦ (ht.hasLaw hN (Nat.succ_pos m)).aemeasurable
    let g₁ : (({j} : Finset ℕ) → ℝ) → ℝ := fun f ↦ f ⟨j, by simp⟩
    let g₂ : (Finset.Icc (j + 1) i → ℝ) → ℝ × ℝ := fun f ↦
      (∑ m : Finset.Ico (j + 1) i, f ⟨m.1, Finset.Ico_subset_Icc_self m.2⟩,
       f ⟨i, Finset.right_mem_Icc.mpr (by omega)⟩)
    have hg₁ : Measurable g₁ := measurable_pi_apply (⟨j, by simp⟩ : ({j} : Finset ℕ))
    have hg₂ : Measurable g₂ :=
      (Finset.measurable_sum Finset.univ fun (m : Finset.Ico (j + 1) i) _ ↦
        measurable_pi_apply (⟨m.1, Finset.Ico_subset_Icc_self m.2⟩ : Finset.Icc (j + 1) i)).prodMk
        (measurable_pi_apply (⟨i, Finset.right_mem_Icc.mpr (by omega)⟩ : Finset.Icc (j + 1) i))
    have hcomp := hblocks.comp hg₁ hg₂
    have h2_eq : (g₁ ∘ fun ω (m : ({j} : Finset ℕ)) ↦ t N (m.1 + 1) ω) = U₂ := rfl
    have h34_eq : (g₂ ∘ fun ω (m : Finset.Icc (j + 1) i) ↦ t N (m.1 + 1) ω) =
        fun ω ↦ (U₃ ω, U₄ ω) := by
      ext ω
      · exact Finset.sum_attach (Finset.Ico (j + 1) i) fun m ↦ t N (m + 1) ω
      · rfl
    rwa [h2_eq, h34_eq] at hcomp
  have hindep₁₂₃₄ : IndepFun U₁ (fun ω ↦ (U₂ ω, U₃ ω, U₄ ω)) P := by
    have hdisj : Disjoint (Finset.range j) (Finset.Icc j i) := by
      rw [Finset.disjoint_iff_ne]
      intro m hm n hn
      rw [Finset.mem_range] at hm; rw [Finset.mem_Icc] at hn; omega
    have hblocks := (ht.iIndepFun hN).indepFun_finset₀ (Finset.range j) (Finset.Icc j i) hdisj
      fun m ↦ (ht.hasLaw hN (Nat.succ_pos m)).aemeasurable
    let g₁ : (Finset.range j → ℝ) → ℝ := fun f ↦ ∑ m : Finset.range j, f m
    let g₂ : (Finset.Icc j i → ℝ) → ℝ × ℝ × ℝ := fun f ↦
      (f ⟨j, Finset.left_mem_Icc.mpr (by omega)⟩,
       ∑ m : Finset.Ico (j + 1) i,
         f ⟨m.1, Finset.Icc_subset_Icc_left (Nat.le_succ j) (Finset.Ico_subset_Icc_self m.2)⟩,
       f ⟨i, Finset.right_mem_Icc.mpr (by omega)⟩)
    have hg₁ : Measurable g₁ := Finset.measurable_sum Finset.univ fun m _ ↦ measurable_pi_apply m
    have hg₂ : Measurable g₂ :=
      (measurable_pi_apply (⟨j, Finset.left_mem_Icc.mpr (by omega)⟩ : Finset.Icc j i)).prodMk
        ((Finset.measurable_sum Finset.univ fun (m : Finset.Ico (j + 1) i) _ ↦
          measurable_pi_apply (⟨m.1, Finset.Icc_subset_Icc_left (Nat.le_succ j)
            (Finset.Ico_subset_Icc_self m.2)⟩ : Finset.Icc j i)).prodMk
          (measurable_pi_apply (⟨i, Finset.right_mem_Icc.mpr (by omega)⟩ : Finset.Icc j i)))
    have hcomp := hblocks.comp hg₁ hg₂
    have h1_eq : (g₁ ∘ fun ω (m : Finset.range j) ↦ t N (m.1 + 1) ω) = U₁ := by
      ext ω; exact Finset.sum_attach (Finset.range j) fun m ↦ t N (m + 1) ω
    have h234_eq : (g₂ ∘ fun ω (m : Finset.Icc j i) ↦ t N (m.1 + 1) ω) =
        fun ω ↦ (U₂ ω, U₃ ω, U₄ ω) := by
      ext ω
      · rfl
      · exact Finset.sum_attach (Finset.Ico (j + 1) i) fun m ↦ t N (m + 1) ω
      · rfl
    rwa [h1_eq, h234_eq] at hcomp
  have h1234_law := hindep₁₂₃₄.hasLaw_prod hU₁_law
    (hindep₂₃₄.hasLaw_prod hU₂_law (hindep₃₄.hasLaw_prod hU₃_law hU₄_law))
  have hblocks_map : P.map (fun ω ↦ (U₁ ω, U₂ ω, U₃ ω, U₄ ω)) =
      (volume.prod (volume.prod (volume.prod volume))).withDensity
        (fun p ↦ ENNReal.ofReal (renewalBlockIncrementsPDF N j k p)) := by
    have hexp_def : expMeasure (N : ℝ) =
        volume.withDensity fun x ↦ ENNReal.ofReal (exponentialPDFReal (N : ℝ) x) := rfl
    have hg₃₄ : Measurable fun q : ℝ × ℝ ↦
        ENNReal.ofReal (gammaPDFReal (k : ℝ) (N : ℝ) q.1) *
          ENNReal.ofReal (exponentialPDFReal (N : ℝ) q.2) :=
      ((measurable_gammaPDFReal _ _).ennreal_ofReal.comp measurable_fst).mul
        ((measurable_exponentialPDFReal _).ennreal_ofReal.comp measurable_snd)
    have hg₂₃₄ : Measurable fun r : ℝ × ℝ × ℝ ↦
        ENNReal.ofReal (exponentialPDFReal (N : ℝ) r.1) *
          (ENNReal.ofReal (gammaPDFReal (k : ℝ) (N : ℝ) r.2.1) *
            ENNReal.ofReal (exponentialPDFReal (N : ℝ) r.2.2)) :=
      ((measurable_exponentialPDFReal _).ennreal_ofReal.comp measurable_fst).mul
        (hg₃₄.comp measurable_snd)
    have hgamma_neg : ∀ (α r x : ℝ), x < 0 → gammaPDFReal α r x = 0 := by
      intro α r x hx; rw [gammaPDFReal, ite_eq_right hx.not_ge]
    have hexp_neg : ∀ (r x : ℝ), x < 0 → exponentialPDFReal r x = 0 := by
      intro r x hx; exact hgamma_neg 1 r x hx
    rw [h1234_law.map_eq]
    simp_rw [gammaMeasure_eq_withDensity_ofReal, hexp_def]
    rw [withDensity_prod_withDensity volume volume _ _
        (measurable_gammaPDFReal _ _).ennreal_ofReal
        (measurable_exponentialPDFReal _).ennreal_ofReal
        (fun _ ↦ ENNReal.ofReal_ne_top) (fun _ ↦ ENNReal.ofReal_ne_top),
      withDensity_prod_withDensity volume (volume.prod volume) _ _
        (measurable_exponentialPDFReal _).ennreal_ofReal hg₃₄
        (fun _ ↦ ENNReal.ofReal_ne_top)
        (fun _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
      withDensity_prod_withDensity volume (volume.prod (volume.prod volume)) _ _
        (measurable_gammaPDFReal _ _).ennreal_ofReal hg₂₃₄
        (fun _ ↦ ENNReal.ofReal_ne_top)
        (fun _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_ne_zero_prod₄] with p ⟨hp1, hp21, hp221, hp222⟩
    rw [← ENNReal.ofReal_mul (gammaPDFReal_nonneg hk_pos hr p.2.2.1),
      ← ENNReal.ofReal_mul (exponentialPDFReal_nonneg hr p.2.1),
      ← ENNReal.ofReal_mul (gammaPDFReal_nonneg hj_pos hr p.1),
      renewalBlockIncrementsPDF]
    congr 1
    by_cases ha : 0 < p.1
    · by_cases hu : 0 < p.2.1
      · by_cases hv : 0 < p.2.2.1
        · by_cases hw : 0 < p.2.2.2
          · rw [ite_eq_left ⟨ha, hu, hv, hw⟩,
              gammaPDFReal_of_nonneg ha.le, gammaPDFReal_of_nonneg hv.le,
              exponentialPDFReal, gammaPDFReal_of_nonneg hu.le,
              exponentialPDFReal, gammaPDFReal_of_nonneg hw.le]
            simp only [Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one,
              Real.rpow_natCast]
            have hpow : (N : ℝ) ^ j * (N : ℝ) * (N : ℝ) ^ k * (N : ℝ) =
                (N : ℝ) ^ (j + 1 + k + 1) := by rw [← pow_succ, ← pow_add, ← pow_succ]
            have hexp : Real.exp (-((N : ℝ) * p.1)) *
                (Real.exp (-((N : ℝ) * p.2.1)) *
                  (Real.exp (-((N : ℝ) * p.2.2.1)) * Real.exp (-((N : ℝ) * p.2.2.2)))) =
                Real.exp (-((N : ℝ) * (p.1 + p.2.1 + p.2.2.1 + p.2.2.2))) := by
              rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
            calc ((N : ℝ) ^ j / Real.Gamma (j : ℝ) * p.1 ^ ((j : ℝ) - 1) *
                    Real.exp (-((N : ℝ) * p.1))) *
                  (((N : ℝ) * Real.exp (-((N : ℝ) * p.2.1))) *
                    (((N : ℝ) ^ k / Real.Gamma (k : ℝ) * p.2.2.1 ^ ((k : ℝ) - 1) *
                        Real.exp (-((N : ℝ) * p.2.2.1))) *
                      ((N : ℝ) * Real.exp (-((N : ℝ) * p.2.2.2)))))
              _ = ((N : ℝ) ^ j * (N : ℝ) * (N : ℝ) ^ k * (N : ℝ)) /
                    (Real.Gamma (j : ℝ) * Real.Gamma (k : ℝ)) *
                    p.1 ^ ((j : ℝ) - 1) * p.2.2.1 ^ ((k : ℝ) - 1) *
                    (Real.exp (-((N : ℝ) * p.1)) *
                      (Real.exp (-((N : ℝ) * p.2.1)) *
                        (Real.exp (-((N : ℝ) * p.2.2.1)) * Real.exp (-((N : ℝ) * p.2.2.2))))) := by
                  ring
              _ = (N : ℝ) ^ (j + 1 + k + 1) / (Real.Gamma (j : ℝ) * Real.Gamma (k : ℝ)) *
                    p.1 ^ ((j : ℝ) - 1) * p.2.2.1 ^ ((k : ℝ) - 1) *
                    Real.exp (-((N : ℝ) * (p.1 + p.2.1 + p.2.2.1 + p.2.2.2))) := by
                  rw [hpow, hexp]
          · have hw_lt : p.2.2.2 < 0 := lt_of_le_of_ne (not_lt.mp hw) hp222
            rw [ite_eq_right (fun h ↦ hw h.2.2.2), hexp_neg _ _ hw_lt,
              mul_zero, mul_zero, mul_zero]
        · have hv_lt : p.2.2.1 < 0 := lt_of_le_of_ne (not_lt.mp hv) hp221
          rw [ite_eq_right (fun h ↦ hv h.2.2.1), hgamma_neg _ _ _ hv_lt,
            zero_mul, mul_zero, mul_zero]
      · have hu_lt : p.2.1 < 0 := lt_of_le_of_ne (not_lt.mp hu) hp21
        rw [ite_eq_right (fun h ↦ hu h.2.1), hexp_neg _ _ hu_lt, zero_mul, mul_zero]
    · have ha_lt : p.1 < 0 := lt_of_le_of_ne (not_lt.mp ha) hp1
      rw [ite_eq_right (fun h ↦ ha h.1), hgamma_neg _ _ _ ha_lt, zero_mul]
  have hae : (fun ω ↦
      ((renewalTime N j t ω : ℝ), (renewalTime N (j + 1) t ω : ℝ),
        (renewalTime N i t ω : ℝ), (renewalTime N (i + 1) t ω : ℝ))) =ᵐ[P]
      shear₄ ∘ fun ω ↦ (U₁ ω, U₂ ω, U₃ ω, U₄ ω) := by
    filter_upwards [ht.ae_forall_renewalTime_coe hN] with ω hcoe
    have hsum_j1 : U₁ ω + U₂ ω = ∑ m ∈ Finset.range (j + 1), t N (m + 1) ω := by
      simp [U₁, U₂, Finset.sum_range_succ]
    have hsum_i : U₁ ω + U₂ ω + U₃ ω = ∑ m ∈ Finset.range i, t N (m + 1) ω := by
      rw [hsum_j1]
      exact Finset.sum_range_add_sum_Ico (fun m ↦ t N (m + 1) ω) (by omega : j + 1 ≤ i)
    ext
    · exact hcoe j
    · dsimp only [Function.comp_apply, shear₄]; rw [hcoe (j + 1), hsum_j1]
    · dsimp only [Function.comp_apply, shear₄]; rw [hcoe i, hsum_i]
    · dsimp only [Function.comp_apply, shear₄]; rw [hcoe (i + 1), Finset.sum_range_succ, hsum_i]
  rw [Measure.map_congr hae, ← AEMeasurable.map_map_of_aemeasurable measurable_shear₄.aemeasurable
    h1234_law.aemeasurable, hblocks_map,
    map_withDensity_of_inv measurable_shear₄ measurable_invShear₄
      invShear₄_shear₄ map_shear₄_volume
      (measurable_renewalBlockIncrementsPDF N j k).ennreal_ofReal]
  congr 1
  ext p
  simp only [Function.comp_apply, renewalBlockIncrementsPDF, renewalTimeFourPDF_def, invShear₄]
  congr 1
  by_cases h1 : 0 < p.1 ∧ 0 < p.2.1 - p.1 ∧ 0 < p.2.2.1 - p.2.1 ∧ 0 < p.2.2.2 - p.2.2.1
  · have h2 : 0 < p.1 ∧ p.1 < p.2.1 ∧ p.2.1 < p.2.2.1 ∧ p.2.2.1 < p.2.2.2 :=
      ⟨h1.1, by linarith [h1.2.1], by linarith [h1.2.2.1], by linarith [h1.2.2.2]⟩
    have hpow : j + 1 + k + 1 = i + 1 := by omega
    have hsum : p.1 + (p.2.1 - p.1) + (p.2.2.1 - p.2.1) + (p.2.2.2 - p.2.2.1) = p.2.2.2 := by
      ring
    simp only [h1, h2, and_self, ↓reduceIte, hpow, hsum]
    rfl
  · have h2 : ¬(0 < p.1 ∧ p.1 < p.2.1 ∧ p.2.1 < p.2.2.1 ∧ p.2.2.1 < p.2.2.2) :=
      fun h ↦ h1 ⟨h.1, by linarith [h.2.1], by linarith [h.2.2.1], by linarith [h.2.2.2]⟩
    simp only [h1, h2, ↓reduceIte]

/-- Under `IsRenewalIncrements P t`, for `N ≥ 1`, `j ≥ 1`, and `j + 2 ≤ i`,
`(τ_j, τ_{j+1}, τ_i, τ_{i+1})` has a Lebesgue probability density function. -/
theorem hasPDF_renewalTime_four {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {t : ℕ → ℕ → Ω → ℝ} (ht : IsRenewalIncrements P t) {N j i : ℕ}
    (hN : 1 ≤ N) (hj : 1 ≤ j) (hij : j + 2 ≤ i) :
    HasPDF (fun ω ↦
      ((renewalTime N j t ω : ℝ), (renewalTime N (j + 1) t ω : ℝ),
        (renewalTime N i t ω : ℝ), (renewalTime N (i + 1) t ω : ℝ))) P
      (volume.prod (volume.prod (volume.prod volume))) :=
  hasPDF_of_map_eq_withDensity
    (((ht.aemeasurable_renewalTime hN).coe_nnreal_real).prodMk
      (((ht.aemeasurable_renewalTime hN).coe_nnreal_real).prodMk
        (((ht.aemeasurable_renewalTime hN).coe_nnreal_real).prodMk
          ((ht.aemeasurable_renewalTime hN).coe_nnreal_real))))
    _ (measurable_renewalTimeFourPDF N j i).ennreal_ofReal.aemeasurable
    (map_renewalTime_four_eq_withDensity ht hN hj hij)

end Four

end Papers.arxiv_2012_08966
