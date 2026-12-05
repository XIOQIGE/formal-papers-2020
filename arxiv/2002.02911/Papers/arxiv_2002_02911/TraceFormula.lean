module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Corentin Léna, Andrea Serio, "Concrete
   method for recovering the Euler characteristic of quantum graphs", arXiv:2002.02911,
   https://arxiv.org/abs/2002.02911v2, DOI: https://doi.org/10.1088/1751-8121/ab95c1. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MetricGraph.KurasovTraceFormula
public import Papers.arxiv_2002_02911.CosinePowerFamily
public import Papers.arxiv_2002_02911.GraphModels
public import Papers.arxiv_2002_02911.MollifierRegularization
public import Papers.arxiv_2002_02911.SpectralTruncation
public import Papers.arxiv_2002_02911.TestFunctions

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Trace Formula, Mollified Extension to $\mathcal{T}$, and Explicit Series Formulas

Formalization of Sections 2.1--2.2 and Appendix A of `arXiv:2002.02911v2`
(`main.tex`, lines 154--302, 748--781):

- Order-$0$ tempered distribution bound on `G.kirchhoffSpectralDist`.
- Observation 2.1: `G.minOrbitLength` and `eulerChar_attachLoop`.
- Proposition 2.2: Kurasov--Nowaczyk trace formula and Schwartz
  wave-side identity.
- Appendix A mollified trace identity and Proposition 2.5 for all $\varphi \in \mathcal{T}$.
- Proposition 2.6, Corollary 2.7, non-interchangeability of $t \to \infty$ with
  finite truncation (`main.tex` lines 248--250), and standard-Kirchhoff/connectedness sharpness
  (lines 256--261).
- Section 2.2 triangular and cosine series formulas.

## Source correspondence

- `main.tex`: lines 154--298, 748--781.

## Formalization Notes

None (uses `MetricGraph.kurasov_nowaczyk_trace_formula`, proved unconditionally under standard Lean
axioms in `PaperLib.Analysis.MetricGraph.KurasovTraceFormula`; Eq.  handles
the removable $0/0$ singularity at $k_j / t = 2\pi$ cleanly via both the un-rewritten kernel
series and the explicit away-from-$2\pi$ series).
-/

public section

open Filter MeasureTheory MetricGraph Set
open scoped Real SchwartzMap Topology

namespace Papers.arxiv_2002_02911

section DistributionAndMinOrbit

/-- **Order-$0$ tempered distribution bound** (`main.tex` line 158, Eq. ):
`G.kirchhoffSpectralDist` is bounded on $\mathcal{S}(\mathbb{R})$ using only zeroth-derivative
(`n = 0`) Schwartz seminorms of weight orders `0` and `2`. -/
theorem kirchhoffSpectralDist_norm_le {V BEdge : Type*} [Finite V] [Fintype BEdge] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (ψ : 𝓢(ℝ, ℂ)) :
    ‖G.kirchhoffSpectralDist ψ‖ ≤
      (2 + 2 * ∑' j : ℕ, (1 + G.kirchhoffEigenfreq j ^ 2)⁻¹) *
        (SchwartzMap.seminorm ℂ 0 0 ψ + SchwartzMap.seminorm ℂ 2 0 ψ) := by
  have hsem_nn : 0 ≤ SchwartzMap.seminorm ℂ 0 0 ψ + SchwartzMap.seminorm ℂ 2 0 ψ :=
    add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
  have hpt (x : ℝ) : ‖ψ x‖ ≤
      (SchwartzMap.seminorm ℂ 0 0 ψ + SchwartzMap.seminorm ℂ 2 0 ψ) * (1 + x ^ 2)⁻¹ := by
    have h0 := SchwartzMap.norm_le_seminorm ℂ ψ x
    have h2 : x ^ 2 * ‖ψ x‖ ≤ SchwartzMap.seminorm ℂ 2 0 ψ := by
      simpa [Real.norm_eq_abs, sq_abs] using SchwartzMap.norm_pow_mul_le_seminorm ℂ ψ 2 x
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    linarith
  have h0 : ‖2 * ψ 0‖ ≤ 2 * (SchwartzMap.seminorm ℂ 0 0 ψ + SchwartzMap.seminorm ℂ 2 0 ψ) := by
    rw [norm_mul, Complex.norm_ofNat]
    have hle := SchwartzMap.norm_le_seminorm ℂ ψ 0
    have h2nn : 0 ≤ SchwartzMap.seminorm ℂ 2 0 ψ := apply_nonneg _ _
    linarith
  have hterm (j : ℕ) :
      ‖if 0 < G.kirchhoffEigenfreq j then
          ψ (G.kirchhoffEigenfreq j) + ψ (-G.kirchhoffEigenfreq j)
        else 0‖ ≤
        2 * (SchwartzMap.seminorm ℂ 0 0 ψ + SchwartzMap.seminorm ℂ 2 0 ψ) *
          (1 + G.kirchhoffEigenfreq j ^ 2)⁻¹ := by
    split_ifs
    · have hp := hpt (G.kirchhoffEigenfreq j)
      have hm := hpt (-G.kirchhoffEigenfreq j)
      rw [neg_sq] at hm
      exact (norm_add_le _ _).trans (by linarith)
    · rw [norm_zero]
      positivity
  have hsum_norm : Summable (fun j : ℕ ↦
      ‖if 0 < G.kirchhoffEigenfreq j then
          ψ (G.kirchhoffEigenfreq j) + ψ (-G.kirchhoffEigenfreq j)
        else 0‖) :=
    G.summable_norm_kirchhoffSpectralTerm ψ
  have htsum : ‖∑' j : ℕ,
      if 0 < G.kirchhoffEigenfreq j then
        ψ (G.kirchhoffEigenfreq j) + ψ (-G.kirchhoffEigenfreq j)
      else 0‖ ≤
      2 * (∑' j : ℕ, (1 + G.kirchhoffEigenfreq j ^ 2)⁻¹) *
        (SchwartzMap.seminorm ℂ 0 0 ψ + SchwartzMap.seminorm ℂ 2 0 ψ) := by
    refine (norm_tsum_le_tsum_norm hsum_norm).trans ?_
    calc
      ∑' j : ℕ, ‖if 0 < G.kirchhoffEigenfreq j then
          ψ (G.kirchhoffEigenfreq j) + ψ (-G.kirchhoffEigenfreq j) else 0‖
        ≤ ∑' j : ℕ, 2 * (SchwartzMap.seminorm ℂ 0 0 ψ + SchwartzMap.seminorm ℂ 2 0 ψ) *
            (1 + G.kirchhoffEigenfreq j ^ 2)⁻¹ :=
          hsum_norm.tsum_le_tsum hterm
            ((G.summable_inv_one_add_kirchhoffEigenfreq_sq).mul_left _)
      _ = 2 * (SchwartzMap.seminorm ℂ 0 0 ψ + SchwartzMap.seminorm ℂ 2 0 ψ) *
            ∑' j : ℕ, (1 + G.kirchhoffEigenfreq j ^ 2)⁻¹ := tsum_mul_left
      _ = 2 * (∑' j : ℕ, (1 + G.kirchhoffEigenfreq j ^ 2)⁻¹) *
            (SchwartzMap.seminorm ℂ 0 0 ψ + SchwartzMap.seminorm ℂ 2 0 ψ) := by ring
  rw [G.kirchhoffSpectralDist_apply]
  exact (norm_add_le _ _).trans ((add_le_add h0 htsum).trans_eq (by ring))

/-- **Observation 2.1** (`main.tex` lines 163--168, Eq. ): `G.minOrbitLength`
is attained by a shortest periodic orbit, equals the minimum of the shortest loop length and twice
the shortest edge length when a self-loop exists, and equals twice the shortest edge length when
`G` is loop-free. -/
theorem minOrbitLength_observation {V BEdge : Type*} [Finite BEdge] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) :
    (∃ p : G.PeriodicOrbit, G.orbitLength p = G.minOrbitLength ∧
        ∀ q : G.PeriodicOrbit, G.orbitLength p ≤ G.orbitLength q) ∧
      ((∃ e : BEdge, G.src e = G.tgt e) →
        G.minOrbitLength =
          min (⨅ e : { e : BEdge // G.src e = G.tgt e }, G.edgeLen e.1)
            (2 * ⨅ e : BEdge, G.edgeLen e)) ∧
      ((∀ e : BEdge, G.src e ≠ G.tgt e) →
        G.minOrbitLength = 2 * ⨅ e : BEdge, G.edgeLen e) := by
  refine ⟨?_, G.minOrbitLength_eq_min_of_exists_loop, G.minOrbitLength_eq_two_mul_iInf_of_no_loop⟩
  obtain ⟨p, hp⟩ := G.exists_orbitLength_eq_minOrbitLength
  exact ⟨p, hp, fun q ↦ hp.symm ▸ G.minOrbitLength_le q⟩

/-- Attaching a self-loop of length `η > 0` at `v₀` decreases the Euler characteristic by `1`
(`main.tex` lines 142, 377). -/
theorem eulerChar_attachLoop {V BEdge : Type*} [Fintype V] [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) (v₀ : V) (η : ℝ) (hη : 0 < η) :
    (attachLoop G v₀ η hη).eulerChar = G.eulerChar - 1 := by
  rw [eulerChar_def, eulerChar_def, card_sub_card_option]

end DistributionAndMinOrbit

section KurasovAndMollifiedTrace

private lemma tendsto_sum_real {α : Type*} {L : Filter α} {ι : Type*} (s : Finset ι)
    (f : ι → α → ℝ) (c : ι → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) L (𝓝 (c i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) L (𝓝 (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma schwartzWaveFourier_eq_fourierWave (φ : 𝓢(ℝ, ℂ)) (k : ℝ) :
    schwartzWaveFourier φ k = fourierWave (φ : ℝ → ℂ) k := by
  rw [schwartzWaveFourier_apply, fourierWave_def]
  refine integral_congr_ae (Eventually.of_forall fun ℓ ↦ ?_)
  simp only [smul_eq_mul]
  congr 2
  ring

private lemma fourierWave_complex_eq_fourierWaveReal (φ : ℝ → ℝ) (k : ℝ) :
    fourierWave (fun ℓ : ℝ ↦ (φ ℓ : ℂ)) k = fourierWaveReal φ k := by
  rw [fourierWaveReal_def]

/-- **Proposition 2.2** (`main.tex` lines 170--177, ): for any
connected compact rayless metric graph `G` (`[Nonempty BEdge]`) and Schwartz test function `ψ`,
`G.traceFormulaCutoff R ψ → G.kirchhoffSpectralDist ψ` as `R → ∞`. -/
theorem tendsto_traceFormulaCutoff_of_isConnected {V BEdge : Type*} [Fintype V] [Fintype BEdge]
    [Nonempty BEdge] (G : MetricGraph V BEdge Empty) (hG : G.IsConnected) (ψ : 𝓢(ℝ, ℂ)) :
    Tendsto (fun R : ℝ ↦ G.traceFormulaCutoff R ψ) atTop (𝓝 (G.kirchhoffSpectralDist ψ)) :=
  G.kurasov_nowaczyk_trace_formula hG ψ

/-- **Wave-side Schwartz trace formula** (`main.tex` lines 195--199, Eq. ):
for any `φ : 𝓢(ℝ, ℂ)` on a connected compact rayless metric graph `G`, the periodic-orbit wave sum
converges as `R → ∞` to `2 φ̂(0) + ∑_{m} (φ̂(k_{m+1}) + φ̂(-k_{m+1}))`. -/
theorem tendsto_orbitSum_eq_fourierWave_series {V BEdge : Type*} [Fintype V] [Fintype BEdge]
    [Nonempty BEdge] (G : MetricGraph V BEdge Empty) (hG : G.IsConnected) (φ : 𝓢(ℝ, ℂ)) :
    Tendsto (fun R : ℝ ↦
      (G.eulerChar : ℂ) * (∫ ℓ : ℝ, φ ℓ) +
        ((2 * G.totalLen : ℝ) : ℂ) * φ 0 +
        ∑' p : { p : G.PeriodicOrbit // G.orbitLength p ≤ R },
          ((G.primLength p.1 * G.scatteringWeight p.1 : ℝ) : ℂ) *
            (φ (-G.orbitLength p.1) + φ (G.orbitLength p.1)))
      atTop
      (𝓝 (2 * fourierWave (φ : ℝ → ℂ) 0 + ∑' m : ℕ,
        (fourierWave (φ : ℝ → ℂ) (G.kirchhoffEigenfreq (m + 1)) +
          fourierWave (φ : ℝ → ℂ) (-G.kirchhoffEigenfreq (m + 1))))) := by
  have hlim := G.tendsto_orbitSum_kirchhoffSpectralDist hG φ
  rw [G.kirchhoffSpectralDist_apply_of_isConnected hG (schwartzWaveFourier φ)] at hlim
  simpa only [schwartzWaveFourier_eq_fourierWave] using hlim

/-- **Appendix A mollified trace identity** (`main.tex` lines 755--762,
Eq. ): for any admissible test function `φ ∈ T` with support in
`[0, T]` and any `n : ℕ`, `φ_n = mollifyTestFun n φ` satisfies the finite periodic-orbit trace
formula. -/
theorem mollified_trace_identity {V BEdge : Type*} [Fintype V] [Fintype BEdge] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (hG : G.IsConnected) {T : ℝ} {φ : ℝ → ℝ}
    (hφ : IsAdmissibleTestFun T φ) (n : ℕ) :
    let Rₙ : ℝ := T + 1 / ((n : ℝ) + 1)
    (G.eulerChar : ℝ) + 2 * G.totalLen * mollifyTestFun n φ 0 +
      ∑' p : { p : G.PeriodicOrbit // G.orbitLength p ≤ Rₙ },
        G.primLength p.1 * G.scatteringWeight p.1 *
          (mollifyTestFun n φ (-G.orbitLength p.1) +
            mollifyTestFun n φ (G.orbitLength p.1)) =
      2 * (fourierWaveReal φ 0).re + 2 * ∑' m : ℕ,
        (fourierWaveReal (mollifierKernel n) (G.kirchhoffEigenfreq (m + 1))).re *
          (fourierWaveReal φ (G.kirchhoffEigenfreq (m + 1))).re := by
  intro Rₙ
  let ψₙ : 𝓢(ℝ, ℂ) := mollifySchwartz n φ hφ.continuous hφ.hasCompactSupport
  have hψₙ_apply (x : ℝ) : ψₙ x = (mollifyTestFun n φ x : ℂ) :=
    mollifySchwartz_apply n φ hφ.continuous hφ.hasCompactSupport x
  have hsupp_real : Function.support (mollifyTestFun n φ) ⊆
      Set.Icc (0 - 1 / ((n : ℝ) + 1)) Rₙ :=
    support_mollifyTestFun_subset_Icc n hφ.support_subset
  have hsupp_c : Function.support (ψₙ : ℝ → ℂ) ⊆ Set.Icc (-Rₙ) Rₙ := by
    intro x hx
    have hx' : x ∈ Function.support (mollifyTestFun n φ) := fun hz ↦
      hx (by rw [hψₙ_apply, hz, Complex.ofReal_zero])
    have hmem := hsupp_real hx'
    have hR : 0 < T := hφ.T_pos
    exact ⟨by linarith [hmem.1], hmem.2⟩
  have hdist := G.kirchhoffSpectralDist_schwartzWaveFourier_of_support_subset hG ψₙ hsupp_c
  have hLHS_int : (∫ ℓ : ℝ, ψₙ ℓ) = 1 := by
    simp_rw [hψₙ_apply]
    rw [integral_complex_ofReal, integral_mollifyTestFun n hφ.integrable, hφ.integral_eq_one,
      Complex.ofReal_one]
  have h0_c : schwartzWaveFourier ψₙ 0 = 1 := by
    rw [schwartzWaveFourier_zero, hLHS_int]
  have hLHS_re : (G.kirchhoffSpectralDist (schwartzWaveFourier ψₙ)).re =
      (G.eulerChar : ℝ) + 2 * G.totalLen * mollifyTestFun n φ 0 +
        ∑' p : { p : G.PeriodicOrbit // G.orbitLength p ≤ Rₙ },
          G.primLength p.1 * G.scatteringWeight p.1 *
            (mollifyTestFun n φ (-G.orbitLength p.1) + mollifyTestFun n φ (G.orbitLength p.1)) := by
    have hfin := G.finite_periodicOrbit_length_le Rₙ
    let _ := Fintype.ofFinite { p : G.PeriodicOrbit // G.orbitLength p ≤ Rₙ }
    have hLHS_c :
        G.kirchhoffSpectralDist (schwartzWaveFourier ψₙ) =
        (((G.eulerChar : ℝ) + 2 * G.totalLen * mollifyTestFun n φ 0 +
          ∑' p : { p : G.PeriodicOrbit // G.orbitLength p ≤ Rₙ },
            G.primLength p.1 * G.scatteringWeight p.1 *
              (mollifyTestFun n φ (-G.orbitLength p.1) +
                mollifyTestFun n φ (G.orbitLength p.1)) : ℝ) : ℂ) := by
      rw [hdist, hLHS_int]
      simp_rw [hψₙ_apply, tsum_fintype]
      push_cast
      ring
    rw [hLHS_c, Complex.ofReal_re]
  have hterm (m : ℕ) :
      schwartzWaveFourier ψₙ (G.kirchhoffEigenfreq (m + 1)) +
        schwartzWaveFourier ψₙ (-G.kirchhoffEigenfreq (m + 1)) =
        ((2 * (fourierWaveReal (mollifierKernel n) (G.kirchhoffEigenfreq (m + 1))).re *
          (fourierWaveReal φ (G.kirchhoffEigenfreq (m + 1))).re : ℝ) : ℂ) := by
    rw [schwartzWaveFourier_eq_fourierWave, schwartzWaveFourier_eq_fourierWave]
    have hcoe : (ψₙ : ℝ → ℂ) = fun ℓ ↦ (mollifyTestFun n φ ℓ : ℂ) := funext hψₙ_apply
    rw [hcoe, fourierWave_complex_eq_fourierWaveReal, fourierWave_complex_eq_fourierWaveReal,
      fourierWaveReal_add_neg_eq_two_mul_re,
      re_fourierWaveReal_mollifyTestFun n hφ.integrable]
    push_cast
    ring
  have hRHS_eq :
      2 * schwartzWaveFourier ψₙ 0 + ∑' m : ℕ,
        (schwartzWaveFourier ψₙ (G.kirchhoffEigenfreq (m + 1)) +
          schwartzWaveFourier ψₙ (-G.kirchhoffEigenfreq (m + 1))) =
      ((2 * (fourierWaveReal φ 0).re + 2 * ∑' m : ℕ,
        (fourierWaveReal (mollifierKernel n) (G.kirchhoffEigenfreq (m + 1))).re *
          (fourierWaveReal φ (G.kirchhoffEigenfreq (m + 1))).re : ℝ) : ℂ) := by
    have h0_φ : (fourierWaveReal φ 0).re = 1 := by
      rw [fourierWaveReal_zero, hφ.integral_eq_one, Complex.ofReal_one, Complex.one_re]
    simp_rw [hterm, h0_c, h0_φ]
    rw [← Complex.ofReal_tsum (fun m ↦
      2 * (fourierWaveReal (mollifierKernel n) (G.kirchhoffEigenfreq (m + 1))).re *
        (fourierWaveReal φ (G.kirchhoffEigenfreq (m + 1))).re),
      show (fun m : ℕ ↦
        2 * (fourierWaveReal (mollifierKernel n) (G.kirchhoffEigenfreq (m + 1))).re *
          (fourierWaveReal φ (G.kirchhoffEigenfreq (m + 1))).re) =
        fun m ↦ 2 * ((fourierWaveReal (mollifierKernel n) (G.kirchhoffEigenfreq (m + 1))).re *
          (fourierWaveReal φ (G.kirchhoffEigenfreq (m + 1))).re) from funext fun _ ↦ by ring,
      tsum_mul_left]
    push_cast
    ring
  have hRHS_re :
      (G.kirchhoffSpectralDist (schwartzWaveFourier ψₙ)).re =
      2 * (fourierWaveReal φ 0).re + 2 * ∑' m : ℕ,
        (fourierWaveReal (mollifierKernel n) (G.kirchhoffEigenfreq (m + 1))).re *
          (fourierWaveReal φ (G.kirchhoffEigenfreq (m + 1))).re := by
    rw [G.kirchhoffSpectralDist_apply_of_isConnected hG (schwartzWaveFourier ψₙ), hRHS_eq,
      Complex.ofReal_re]
  rw [← hLHS_re, hRHS_re]

/-- **Proposition 2.5** (`main.tex` lines 212--219, Eq. , proved in
Appendix A): every admissible test function `φ ∈ T` satisfies the periodic-orbit trace formula
with the spectral series on the right-hand side. -/
theorem traceFormula_admissible_tsum {V BEdge : Type*} [Fintype V] [Fintype BEdge] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (hG : G.IsConnected) {T : ℝ} {φ : ℝ → ℝ}
    (hφ : IsAdmissibleTestFun T φ) :
    (G.eulerChar : ℝ) +
      ∑' p : G.PeriodicOrbit, G.primLength p * G.scatteringWeight p *
        (φ (-G.orbitLength p) + φ (G.orbitLength p)) =
      spectralSeries G φ := by
  classical
  let R : ℝ := T + 1
  have hfin : Finite { p : G.PeriodicOrbit // G.orbitLength p ≤ R } :=
    G.finite_periodicOrbit_length_le R
  let _ := Fintype.ofFinite { p : G.PeriodicOrbit // G.orbitLength p ≤ R }
  let orbTerm (f : ℝ → ℝ) (p : G.PeriodicOrbit) : ℝ :=
    G.primLength p * G.scatteringWeight p * (f (-G.orbitLength p) + f (G.orbitLength p))
  have hLHS_n (n : ℕ) :
      (G.eulerChar : ℝ) + 2 * G.totalLen * mollifyTestFun n φ 0 +
        ∑ p : { p : G.PeriodicOrbit // G.orbitLength p ≤ R },
          orbTerm (mollifyTestFun n φ) p.1 =
      2 * (fourierWaveReal φ 0).re + 2 * ∑' m : ℕ,
        (fourierWaveReal (mollifierKernel n) (G.kirchhoffEigenfreq (m + 1))).re *
          (fourierWaveReal φ (G.kirchhoffEigenfreq (m + 1))).re := by
    have hm := mollified_trace_identity G hG hφ n
    dsimp only at hm
    have hRn_le : T + 1 / ((n : ℝ) + 1) ≤ R := by
      have : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      linarith
    have hfin_n := G.finite_periodicOrbit_length_le (T + 1 / ((n : ℝ) + 1))
    let _ := Fintype.ofFinite { p : G.PeriodicOrbit // G.orbitLength p ≤ T + 1 / ((n : ℝ) + 1) }
    let sR : Finset G.PeriodicOrbit :=
      Finset.univ.image (fun p : { p : G.PeriodicOrbit // G.orbitLength p ≤ R } ↦ p.1)
    let sn : Finset G.PeriodicOrbit := Finset.univ.image
      (fun p : { p : G.PeriodicOrbit // G.orbitLength p ≤ T + 1 / ((n : ℝ) + 1) } ↦ p.1)
    have hsR : ∑ p : { p : G.PeriodicOrbit // G.orbitLength p ≤ R },
        orbTerm (mollifyTestFun n φ) p.1 = ∑ p ∈ sR, orbTerm (mollifyTestFun n φ) p :=
      (Finset.sum_image (f := orbTerm (mollifyTestFun n φ))
        (g := fun p : { p : G.PeriodicOrbit // G.orbitLength p ≤ R } ↦ p.1)
        (fun a _ b _ h ↦ Subtype.ext h)).symm
    have hsn : ∑' p : { p : G.PeriodicOrbit // G.orbitLength p ≤ T + 1 / ((n : ℝ) + 1) },
        orbTerm (mollifyTestFun n φ) p.1 = ∑ p ∈ sn, orbTerm (mollifyTestFun n φ) p := by
      rw [tsum_fintype]
      exact (Finset.sum_image (f := orbTerm (mollifyTestFun n φ))
        (g := fun p : { p : G.PeriodicOrbit // G.orbitLength p ≤ T + 1 / ((n : ℝ) + 1) } ↦ p.1)
        (fun a _ b _ h ↦ Subtype.ext h)).symm
    have hzero : ∀ p ∈ sR, p ∉ sn → orbTerm (mollifyTestFun n φ) p = 0 := fun p _ hp ↦ by
      have hgt : T + 1 / ((n : ℝ) + 1) < G.orbitLength p := lt_of_not_ge fun hle ↦
        hp (Finset.mem_image.mpr ⟨⟨p, hle⟩, Finset.mem_univ _, rfl⟩)
      have hneg : mollifyTestFun n φ (-G.orbitLength p) = 0 :=
        mollifyTestFun_eq_zero_of_notMem_Icc n
          (fun ℓ hℓ ↦ Function.notMem_support.mp fun hm ↦ hℓ (hφ.support_subset hm))
          (fun hmem ↦ by linarith [hmem.1, G.orbitLength_pos p, hφ.T_pos])
      have hpos : mollifyTestFun n φ (G.orbitLength p) = 0 :=
        mollifyTestFun_eq_zero_of_notMem_Icc n
          (fun ℓ hℓ ↦ Function.notMem_support.mp fun hm ↦ hℓ (hφ.support_subset hm))
          (fun hmem ↦ by linarith [hmem.2])
      simp [orbTerm, hneg, hpos]
    have hsub : sn ⊆ sR := fun p hp ↦ by
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_image.mpr ⟨⟨q.1, q.2.trans hRn_le⟩, Finset.mem_univ _, rfl⟩
    have hsum_eq := Finset.sum_subset hsub hzero
    rw [hsR, ← hsum_eq, ← hsn]
    exact hm
  have hlim_LHS :
      Tendsto (fun n : ℕ ↦ (G.eulerChar : ℝ) + 2 * G.totalLen * mollifyTestFun n φ 0 +
          ∑ p : { p : G.PeriodicOrbit // G.orbitLength p ≤ R }, orbTerm (mollifyTestFun n φ) p.1)
        atTop
        (𝓝 ((G.eulerChar : ℝ) + 2 * G.totalLen * φ 0 +
          ∑ p : { p : G.PeriodicOrbit // G.orbitLength p ≤ R }, orbTerm φ p.1)) := by
    refine (tendsto_const_nhds.add
      ((tendsto_mollifyTestFun_atTop hφ.continuous 0).const_mul (2 * G.totalLen))).add ?_
    refine tendsto_sum_real Finset.univ
      (fun (p : { p : G.PeriodicOrbit // G.orbitLength p ≤ R }) n ↦
        orbTerm (mollifyTestFun n φ) p.1)
      (fun (p : { p : G.PeriodicOrbit // G.orbitLength p ≤ R }) ↦ orbTerm φ p.1)
      fun p _ ↦ ?_
    have h1 := tendsto_mollifyTestFun_atTop hφ.continuous (-G.orbitLength p.1)
    have h2 := tendsto_mollifyTestFun_atTop hφ.continuous (G.orbitLength p.1)
    exact (h1.add h2).const_mul (G.primLength p.1 * G.scatteringWeight p.1)
  have hlim_RHS :
      Tendsto (fun n : ℕ ↦ 2 * (fourierWaveReal φ 0).re + 2 * ∑' m : ℕ,
          (fourierWaveReal (mollifierKernel n) (G.kirchhoffEigenfreq (m + 1))).re *
            (fourierWaveReal φ (G.kirchhoffEigenfreq (m + 1))).re)
        atTop
        (𝓝 (2 * (fourierWaveReal φ 0).re + 2 * ∑' m : ℕ,
          (fourierWaveReal φ (G.kirchhoffEigenfreq (m + 1))).re)) := by
    have hsum_abs : Summable fun m : ℕ ↦ |(fourierWaveReal φ (G.kirchhoffEigenfreq (m + 1))).re| :=
      (summable_nat_add_iff 1).mpr (summable_abs_re_fourierWaveReal_kirchhoffEigenfreq G hφ)
    have hconv := tendsto_tsum_re_fourierWaveReal_mollifyTestFun_atTop hφ.integrable hsum_abs
    have hconv' : Tendsto (fun n : ℕ ↦ ∑' m : ℕ,
        (fourierWaveReal (mollifierKernel n) (G.kirchhoffEigenfreq (m + 1))).re *
          (fourierWaveReal φ (G.kirchhoffEigenfreq (m + 1))).re)
        atTop (𝓝 (∑' m : ℕ, (fourierWaveReal φ (G.kirchhoffEigenfreq (m + 1))).re)) :=
      hconv.congr fun n ↦ tsum_congr fun m ↦
        re_fourierWaveReal_mollifyTestFun n hφ.integrable (G.kirchhoffEigenfreq (m + 1))
    exact tendsto_const_nhds.add (hconv'.const_mul 2)
  have h_eq_fin :
      (G.eulerChar : ℝ) + 2 * G.totalLen * φ 0 +
        ∑ p : { p : G.PeriodicOrbit // G.orbitLength p ≤ R }, orbTerm φ p.1 =
      2 * (fourierWaveReal φ 0).re + 2 * ∑' m : ℕ,
        (fourierWaveReal φ (G.kirchhoffEigenfreq (m + 1))).re :=
    tendsto_nhds_unique hlim_LHS (hlim_RHS.congr fun n ↦ (hLHS_n n).symm)
  have hφ0 : φ 0 = 0 := hφ.eq_zero_of_le_zero le_rfl
  have horb_tsum : ∑' p : G.PeriodicOrbit, orbTerm φ p =
      ∑ p : { p : G.PeriodicOrbit // G.orbitLength p ≤ R }, orbTerm φ p.1 := by
    let sR : Finset G.PeriodicOrbit :=
      Finset.univ.image (fun p : { p : G.PeriodicOrbit // G.orbitLength p ≤ R } ↦ p.1)
    have hsupp : ∀ p : G.PeriodicOrbit, p ∉ sR → orbTerm φ p = 0 := fun p hp ↦ by
      have hgt : R < G.orbitLength p := lt_of_not_ge fun hle ↦
        hp (Finset.mem_image.mpr ⟨⟨p, hle⟩, Finset.mem_univ _, rfl⟩)
      have hneg : φ (-G.orbitLength p) = 0 :=
        hφ.eq_zero_of_le_zero (by linarith [G.orbitLength_pos p])
      have hpos : φ (G.orbitLength p) = 0 :=
        hφ.eq_zero_of_ge (by linarith)
      simp [orbTerm, hneg, hpos]
    rw [tsum_eq_sum hsupp]
    exact Finset.sum_image (f := orbTerm φ)
      (g := fun p : { p : G.PeriodicOrbit // G.orbitLength p ≤ R } ↦ p.1)
      (fun a _ b _ h ↦ Subtype.ext h)
  have hspec : spectralSeries G φ =
      2 * (fourierWaveReal φ 0).re + 2 * ∑' m : ℕ,
        (fourierWaveReal φ (G.kirchhoffEigenfreq (m + 1))).re := by
    have hsum := summable_re_fourierWaveReal_kirchhoffEigenfreq G hφ
    rw [spectralSeries_eq_tsum_of_isConnected G hG φ hsum, hsum.tsum_eq_zero_add,
      G.kirchhoffEigenfreq_zero, mul_add]
  rw [horb_tsum, hspec, ← h_eq_fin, hφ0, mul_zero, add_zero]

end KurasovAndMollifiedTrace

section ExactRecoveryAndLimits

/-- For `φ ∈ T` with `T = 1` and `1 / G.minOrbitLength ≤ t`, the rescaled function
`rescaleTestFun t φ` vanishes at `± G.orbitLength p` for every periodic orbit `p`. -/
theorem rescaleTestFun_orbit_eq_zero {V BEdge : Type*} [Finite BEdge] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) {φ : ℝ → ℝ} (hφ : IsAdmissibleTestFun 1 φ) {t : ℝ}
    (ht : 1 / G.minOrbitLength ≤ t) (p : G.PeriodicOrbit) :
    rescaleTestFun t φ (-G.orbitLength p) = 0 ∧ rescaleTestFun t φ (G.orbitLength p) = 0 := by
  have hmin_pos : 0 < G.minOrbitLength := G.minOrbitLength_pos
  have ht_pos : 0 < t := (div_pos one_pos hmin_pos).trans_le ht
  have h1 : 1 ≤ t * G.orbitLength p := by
    have hmul : 1 ≤ t * G.minOrbitLength := (div_le_iff₀ hmin_pos).mp ht
    exact hmul.trans (mul_le_mul_of_nonneg_left (G.minOrbitLength_le p) ht_pos.le)
  rw [rescaleTestFun_def, rescaleTestFun_def]
  refine ⟨?_, ?_⟩
  · rw [hφ.eq_zero_of_le_zero (by linarith [G.orbitLength_pos p]), mul_zero]
  · rw [hφ.eq_zero_of_ge h1, mul_zero]

/-- **Proposition 2.6** (`main.tex` lines 225--236, , ):
for any connected finite rayless metric graph `G` (`[Nonempty BEdge]`), any admissible `φ` with
support in `[0, 1]`, and any `t ≥ 1 / G.minOrbitLength`,
`G.eulerChar = spectralSeries G (rescaleTestFun t φ)`. -/
theorem eulerChar_eq_spectralSeries_rescale {V BEdge : Type*} [Fintype V] [Fintype BEdge]
    [Nonempty BEdge] (G : MetricGraph V BEdge Empty) (hG : G.IsConnected) {φ : ℝ → ℝ}
    (hφ : IsAdmissibleTestFun 1 φ) {t : ℝ} (ht : 1 / G.minOrbitLength ≤ t) :
    (G.eulerChar : ℝ) = spectralSeries G (rescaleTestFun t φ) := by
  have ht_pos : 0 < t := (div_pos one_pos G.minOrbitLength_pos).trans_le ht
  have htr := traceFormula_admissible_tsum G hG (hφ.rescale ht_pos)
  have horb0 : ∑' p : G.PeriodicOrbit, G.primLength p * G.scatteringWeight p *
      (rescaleTestFun t φ (-G.orbitLength p) + rescaleTestFun t φ (G.orbitLength p)) = 0 := by
    have hpt (p : G.PeriodicOrbit) : G.primLength p * G.scatteringWeight p *
        (rescaleTestFun t φ (-G.orbitLength p) + rescaleTestFun t φ (G.orbitLength p)) = 0 := by
      obtain ⟨h1, h2⟩ := rescaleTestFun_orbit_eq_zero G hφ ht p
      simp [h1, h2]
    simp_rw [hpt, tsum_zero]
  rwa [horb0, add_zero] at htr

/-- Explicit `tsum` form of **Proposition 2.6**. -/
theorem eulerChar_eq_tsum_rescale {V BEdge : Type*} [Fintype V] [Fintype BEdge] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (hG : G.IsConnected) {φ : ℝ → ℝ}
    (hφ : IsAdmissibleTestFun 1 φ) {t : ℝ} (ht : 1 / G.minOrbitLength ≤ t) :
    (G.eulerChar : ℝ) =
      2 + 2 * ∑' m : ℕ,
        (fourierWaveReal (rescaleTestFun t φ) (G.kirchhoffEigenfreq (m + 1))).re := by
  have ht_pos : 0 < t := (div_pos one_pos G.minOrbitLength_pos).trans_le ht
  have hsum := summable_re_fourierWaveReal_kirchhoffEigenfreq G (hφ.rescale ht_pos)
  have hspec : spectralSeries G (rescaleTestFun t φ) =
      2 + 2 * ∑' m : ℕ,
        (fourierWaveReal (rescaleTestFun t φ) (G.kirchhoffEigenfreq (m + 1))).re := by
    rw [spectralSeries_eq_tsum_of_isConnected G hG _ hsum, hsum.tsum_eq_zero_add,
      G.kirchhoffEigenfreq_zero, fourierWaveReal_rescaleTestFun ht_pos, zero_div,
      fourierWaveReal_zero, hφ.integral_eq_one]
    simp; ring
  exact (eulerChar_eq_spectralSeries_rescale G hG hφ ht).trans hspec

/-- General support-`[0, T]` version of **Proposition 2.6**: `G.eulerChar` agrees with
`spectralSeries G (rescaleTestFun t φ)` whenever `T / G.minOrbitLength ≤ t`. -/
theorem eulerChar_eq_spectralSeries_rescale_of_support {V BEdge : Type*} [Fintype V] [Fintype BEdge]
    [Nonempty BEdge] (G : MetricGraph V BEdge Empty) (hG : G.IsConnected) {T : ℝ} {φ : ℝ → ℝ}
    (hφ : IsAdmissibleTestFun T φ) {t : ℝ} (ht : T / G.minOrbitLength ≤ t) :
    (G.eulerChar : ℝ) = spectralSeries G (rescaleTestFun t φ) := by
  have ht_pos : 0 < t := (div_pos hφ.T_pos G.minOrbitLength_pos).trans_le ht
  have htr := traceFormula_admissible_tsum G hG (hφ.rescale ht_pos)
  have horb0 : ∑' p : G.PeriodicOrbit, G.primLength p * G.scatteringWeight p *
      (rescaleTestFun t φ (-G.orbitLength p) + rescaleTestFun t φ (G.orbitLength p)) = 0 := by
    have hpt (p : G.PeriodicOrbit) : G.primLength p * G.scatteringWeight p *
        (rescaleTestFun t φ (-G.orbitLength p) + rescaleTestFun t φ (G.orbitLength p)) = 0 := by
      have hmin_pos : 0 < G.minOrbitLength := G.minOrbitLength_pos
      have hmul : T ≤ t * G.minOrbitLength := (div_le_iff₀ hmin_pos).mp ht
      have hT_le : T ≤ t * G.orbitLength p :=
        hmul.trans (mul_le_mul_of_nonneg_left (G.minOrbitLength_le p) ht_pos.le)
      have hneg_le : t * (-G.orbitLength p) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos ht_pos.le (by linarith [G.orbitLength_pos p])
      rw [rescaleTestFun_def, rescaleTestFun_def,
        hφ.eq_zero_of_le_zero hneg_le,
        hφ.eq_zero_of_ge hT_le, mul_zero, add_zero, mul_zero]
    simp_rw [hpt, tsum_zero]
  rwa [horb0, add_zero] at htr

/-- **Corollary 2.7** (`main.tex` lines 241--247, , ):
for any admissible test function `φ ∈ T`, `spectralSeries G (rescaleTestFun t φ) → G.eulerChar`
as `t → ∞`. -/
theorem tendsto_spectralSeries_rescaleTestFun {V BEdge : Type*} [Fintype V] [Fintype BEdge]
    [Nonempty BEdge] (G : MetricGraph V BEdge Empty) (hG : G.IsConnected) {T : ℝ} {φ : ℝ → ℝ}
    (hφ : IsAdmissibleTestFun T φ) :
    Tendsto (fun t : ℝ ↦ spectralSeries G (rescaleTestFun t φ)) atTop (𝓝 (G.eulerChar : ℝ)) := by
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨T / G.minOrbitLength, fun t ht ↦ ?_⟩)
  exact eulerChar_eq_spectralSeries_rescale_of_support G hG hφ ht

/-- **Non-interchangeability of limit and sum** (`main.tex` lines 248--250): for any `φ ∈ T` and
frequency `k : ℝ`, `Re(φ̂_t(k)) → φ̂(0) = 1` as `t → ∞`; hence for every `J`, the finite
truncation satisfies `S_J(t) → 2J`, which never equals `χ(G) ≤ 1` when `J ≥ 1`. -/
theorem tendsto_re_fourierWaveReal_rescaleTestFun_atTop {T : ℝ} {φ : ℝ → ℝ}
    (hφ : IsAdmissibleTestFun T φ) (k : ℝ) :
    Tendsto (fun t : ℝ ↦ (fourierWaveReal (rescaleTestFun t φ) k).re) atTop (𝓝 (1 : ℝ)) := by
  have hcont : Continuous (fun y : ℝ ↦ (fourierWaveReal φ y).re) := by
    rw [show (fun y : ℝ ↦ (fourierWaveReal φ y).re) = fun y ↦ ∫ ℓ : ℝ, Real.cos (ℓ * y) * φ ℓ
      from funext fun y ↦ re_fourierWaveReal_eq_integral hφ.integrable y]
    refine continuous_of_dominated (bound := fun ℓ ↦ |φ ℓ|)
      (fun y ↦ ((Real.continuous_cos.comp (continuous_id.mul continuous_const)).mul
        hφ.continuous).aestronglyMeasurable)
      (fun y ↦ Eventually.of_forall fun ℓ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ.nonneg ℓ)]
        exact mul_le_of_le_one_left (hφ.nonneg ℓ) (Real.abs_cos_le_one _))
      hφ.integrable.abs (Eventually.of_forall fun ℓ ↦ by fun_prop)
  have h0 : (fourierWaveReal φ 0).re = 1 := by
    rw [fourierWaveReal_zero, hφ.integral_eq_one]; simp
  have hlim : Tendsto (fun t : ℝ ↦ (fourierWaveReal φ (k / t)).re) atTop (𝓝 (1 : ℝ)) :=
    h0 ▸ (hcont.tendsto 0).comp (tendsto_const_nhds.div_atTop tendsto_id)
  refine hlim.congr' (eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩)
  dsimp only
  rw [fourierWaveReal_rescaleTestFun (lt_of_lt_of_le zero_lt_one ht)]

/-- Finite-sum limit `S_J(t) → 2J` as `t → ∞`, establishing that the `t → ∞` limit cannot be
exchanged with the infinite spectral sum whenever `1 ≤ J` (`main.tex` lines 248--250). -/
theorem tendsto_truncatedSum_atTop {V BEdge : Type*} [Fintype V] [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) (hG : G.IsConnected) {T : ℝ} {φ : ℝ → ℝ}
    (hφ : IsAdmissibleTestFun T φ) (J : ℕ) :
    Tendsto (fun t : ℝ ↦ truncatedSum G φ J t) atTop (𝓝 (2 * (J : ℝ))) ∧
      (1 ≤ J → ¬ Tendsto (fun t : ℝ ↦ truncatedSum G φ J t) atTop (𝓝 (G.eulerChar : ℝ))) := by
  have hlim : Tendsto (fun t : ℝ ↦ truncatedSum G φ J t) atTop (𝓝 (2 * (J : ℝ))) := by
    have hsum : Tendsto (fun t : ℝ ↦ ∑ m ∈ Finset.range J,
        (fourierWaveReal (rescaleTestFun t φ) (G.kirchhoffEigenfreq m)).re)
        atTop (𝓝 (∑ _m ∈ Finset.range J, (1 : ℝ))) :=
      tendsto_sum_real (Finset.range J)
        (fun m t ↦ (fourierWaveReal (rescaleTestFun t φ) (G.kirchhoffEigenfreq m)).re)
        (fun _ ↦ 1) fun m _ ↦ tendsto_re_fourierWaveReal_rescaleTestFun_atTop hφ _
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum
    exact (hsum.const_mul 2).congr fun t ↦ (truncatedSum_def G φ J t).symm
  refine ⟨hlim, fun hJ hcontra ↦ ?_⟩
  have hchi : G.eulerChar ≤ 1 := by
    have hb := G.bettiNumber_eq_one_sub_eulerChar hG
    omega
  have heq : (2 : ℝ) * (J : ℝ) = (G.eulerChar : ℝ) := tendsto_nhds_unique hlim hcontra
  have hJr : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have hchir : (G.eulerChar : ℝ) ≤ 1 := by exact_mod_cast hchi
  linarith

/-- **Remark 2.8** (`main.tex` lines 256--261): both connectedness and standard Kirchhoff vertex
conditions (`D = ∅`) are essential for Proposition 2.2 / 2.6: `disjointTwoSegments` violates the
trace formula limit, and mixed boundary conditions `D = {false}` on `segmentGraph 1` fail to
recover `χ = 1`. -/
theorem remark_non_kirchhoff_and_disconnected_failure :
    (∃ ψ : 𝓢(ℝ, ℂ),
        ¬ Tendsto (fun R : ℝ ↦ disjointTwoSegments.traceFormulaCutoff R ψ) atTop
          (𝓝 (disjointTwoSegments.kirchhoffSpectralDist ψ))) ∧
      (∃ φ : 𝓢(ℝ, ℂ),
        Function.support (φ : ℝ → ℂ) ⊆ Set.Icc (1 / 4 : ℝ) (3 / 4) ∧
        (∫ ℓ : ℝ, φ ℓ) = 1 ∧
        (∑' j : ℕ,
          (schwartzWaveFourier φ
              (Real.sqrt ((segmentGraph 1 zero_lt_one).schrodingerEigval {false} 0 0 j)) +
            schwartzWaveFourier φ
              (-Real.sqrt ((segmentGraph 1 zero_lt_one).schrodingerEigval {false} 0 0 j)))) ≠
          ((segmentGraph 1 zero_lt_one).eulerChar : ℂ)) :=
  ⟨exists_not_tendsto_traceFormulaCutoff_disjointTwoSegments,
   exists_mixed_segmentGraph_spectral_ne_eulerChar⟩

end ExactRecoveryAndLimits

section ExplicitSeriesFormulas

/-- **Eq. ** (`main.tex` line 279): for any connected finite rayless metric
graph `G` (`[Nonempty BEdge]`) and `t ≥ 1 / G.minOrbitLength`, the triangular test function yields
$$\chi(\mathcal{G}) = 2 + 2\sum_{m=0}^\infty \cos\!\left(\frac{k_{m+1}}{2t}\right)
\left(\frac{\sin(k_{m+1}/(4t))}{k_{m+1}/(4t)}\right)^2.$$ -/
theorem eulerChar_eq_tri_tsum {V BEdge : Type*} [Fintype V] [Fintype BEdge] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (hG : G.IsConnected) {t : ℝ}
    (ht : 1 / G.minOrbitLength ≤ t) :
    (G.eulerChar : ℝ) =
      2 + 2 * ∑' m : ℕ,
        Real.cos (G.kirchhoffEigenfreq (m + 1) / (2 * t)) *
          (Real.sin (G.kirchhoffEigenfreq (m + 1) / (4 * t)) /
            (G.kirchhoffEigenfreq (m + 1) / (4 * t))) ^ 2 := by
  have ht_pos : 0 < t := (div_pos one_pos G.minOrbitLength_pos).trans_le ht
  rw [eulerChar_eq_tsum_rescale G hG isAdmissibleTestFun_triTestFun ht]
  congr 2
  refine tsum_congr fun m ↦ ?_
  have hk_pos : 0 < G.kirchhoffEigenfreq (m + 1) / t :=
    div_pos ((G.kirchhoffEigenfreq_pos_iff hG (m + 1)).mpr (Nat.le_add_left 1 m)) ht_pos
  rw [fourierWaveReal_rescaleTestFun ht_pos, fourierWaveReal_triTestFun hk_pos.ne']
  have hexp : Complex.exp (Complex.I * ((G.kirchhoffEigenfreq (m + 1) / t : ℝ) : ℂ) / 2) =
      (Real.cos (G.kirchhoffEigenfreq (m + 1) / (2 * t)) : ℂ) +
        (Real.sin (G.kirchhoffEigenfreq (m + 1) / (2 * t)) : ℂ) * Complex.I := by
    have harg : Complex.I * ((G.kirchhoffEigenfreq (m + 1) / t : ℝ) : ℂ) / 2 =
        ((G.kirchhoffEigenfreq (m + 1) / (2 * t) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hexp]
  have harg4 : (G.kirchhoffEigenfreq (m + 1) / t) / 4 = G.kirchhoffEigenfreq (m + 1) / (4 * t) := by
    ring
  rw [harg4]
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, sub_zero, add_zero, zero_mul]

/-- Unconditional kernel form of **Eq. ** (`main.tex` line 295) using
`cosTestFun`, valid even when some `k_m / t = 2π`. -/
theorem eulerChar_eq_cosTestFun_tsum {V BEdge : Type*} [Fintype V] [Fintype BEdge] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (hG : G.IsConnected) {t : ℝ}
    (ht : 1 / G.minOrbitLength ≤ t) :
    (G.eulerChar : ℝ) =
      2 + 2 * ∑' m : ℕ,
        (fourierWaveReal cosTestFun (G.kirchhoffEigenfreq (m + 1) / t)).re := by
  have ht_pos : 0 < t := (div_pos one_pos G.minOrbitLength_pos).trans_le ht
  rw [eulerChar_eq_tsum_rescale G hG isAdmissibleTestFun_cosTestFun ht]
  congr 2
  exact tsum_congr fun m ↦ congrArg Complex.re (fourierWaveReal_rescaleTestFun ht_pos _ _)

private lemma re_fourierWaveReal_cosTestFun_of_ne {x : ℝ}
    (hx0 : x ≠ 0) (hx1 : x ≠ 2 * Real.pi) (hx2 : x ≠ -(2 * Real.pi)) :
    (fourierWaveReal cosTestFun x).re =
      -(4 * Real.pi ^ 2 * Real.sin x) / (x * (x - 2 * Real.pi) * (x + 2 * Real.pi)) := by
  rw [fourierWaveReal_cosTestFun hx0 hx1 hx2]
  have hexp : Complex.exp (Complex.I * (x : ℂ) / 2) =
      (Real.cos (x / 2) : ℂ) + (Real.sin (x / 2) : ℂ) * Complex.I := by
    rw [show Complex.I * (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hre : (((-(8 * Real.pi ^ 2) / (x * (x - 2 * Real.pi) * (x + 2 * Real.pi)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (x : ℂ) / 2) * (Real.sin (x / 2) : ℂ)).re =
      (-(8 * Real.pi ^ 2) / (x * (x - 2 * Real.pi) * (x + 2 * Real.pi))) *
        Real.cos (x / 2) * Real.sin (x / 2) := by
    rw [hexp]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, sub_zero, add_zero, zero_mul]
  rw [hre, show Real.sin x = 2 * Real.sin (x / 2) * Real.cos (x / 2) by
    simpa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using Real.sin_two_mul (x / 2)]
  ring

/-- Explicit rational-sine form of **Eq. ** (`main.tex` line 295) away from the
removable singularity `k_m / t = 2π`. -/
theorem eulerChar_eq_cos_tsum_of_ne_two_pi {V BEdge : Type*} [Fintype V] [Fintype BEdge]
    [Nonempty BEdge] (G : MetricGraph V BEdge Empty) (hG : G.IsConnected) {t : ℝ}
    (ht : 1 / G.minOrbitLength ≤ t)
    (hne : ∀ m : ℕ, G.kirchhoffEigenfreq (m + 1) / t ≠ 2 * Real.pi) :
    (G.eulerChar : ℝ) =
      2 - 8 * Real.pi ^ 2 * ∑' m : ℕ,
        Real.sin (G.kirchhoffEigenfreq (m + 1) / t) /
          ((G.kirchhoffEigenfreq (m + 1) / t) *
            (G.kirchhoffEigenfreq (m + 1) / t - 2 * Real.pi) *
            (G.kirchhoffEigenfreq (m + 1) / t + 2 * Real.pi)) := by
  have ht_pos : 0 < t := (div_pos one_pos G.minOrbitLength_pos).trans_le ht
  rw [eulerChar_eq_cosTestFun_tsum G hG ht]
  have hterm (m : ℕ) :
      (fourierWaveReal cosTestFun (G.kirchhoffEigenfreq (m + 1) / t)).re =
        -(4 * Real.pi ^ 2) * (Real.sin (G.kirchhoffEigenfreq (m + 1) / t) /
          ((G.kirchhoffEigenfreq (m + 1) / t) *
            (G.kirchhoffEigenfreq (m + 1) / t - 2 * Real.pi) *
            (G.kirchhoffEigenfreq (m + 1) / t + 2 * Real.pi))) := by
    have hk_pos : 0 < G.kirchhoffEigenfreq (m + 1) / t :=
      div_pos ((G.kirchhoffEigenfreq_pos_iff hG (m + 1)).mpr (Nat.le_add_left 1 m)) ht_pos
    rw [re_fourierWaveReal_cosTestFun_of_ne hk_pos.ne' (hne m) (by linarith [Real.pi_pos])]
    ring
  simp_rw [hterm, tsum_mul_left]
  ring

/-- Value of `(fourierWaveReal cosTestFun (2 * π)).re = -1/2` at the removable `0/0` point of Eq.
. -/
theorem re_fourierWaveReal_cosTestFun_two_pi :
    (fourierWaveReal cosTestFun (2 * Real.pi)).re = -1 / 2 := by
  have hadm := isAdmissibleTestFun_cosTestFun
  rw [re_fourierWaveReal_eq_integral hadm.integrable]
  have heq : ∫ ℓ : ℝ, Real.cos (ℓ * (2 * Real.pi)) * cosTestFun ℓ =
      ∫ ℓ in (0 : ℝ)..1, Real.cos (2 * Real.pi * ℓ) * (1 - Real.cos (2 * Real.pi * ℓ)) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hsupp : ∫ ℓ : ℝ, Real.cos (ℓ * (2 * Real.pi)) * cosTestFun ℓ =
        ∫ ℓ in Set.Icc (0 : ℝ) 1, Real.cos (ℓ * (2 * Real.pi)) * cosTestFun ℓ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun ℓ hℓ ↦ by
        have hz : cosTestFun ℓ = 0 := by
          rw [cosTestFun_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hℓ]
        simp [hz]).symm
    rw [hsupp, ← setIntegral_congr_set Ioc_ae_eq_Icc]
    refine setIntegral_congr_fun measurableSet_Ioc fun ℓ hℓ ↦ ?_
    rw [cosTestFun_apply, ite_eq_left_iff.mpr (fun h ↦ absurd (Ioc_subset_Icc_self hℓ) h),
      mul_comm ℓ]
  rw [heq]
  have hsub : (fun ℓ : ℝ ↦ Real.cos (2 * Real.pi * ℓ) * (1 - Real.cos (2 * Real.pi * ℓ))) =
      fun ℓ : ℝ ↦ Real.cos (2 * Real.pi * ℓ) - Real.cos (2 * Real.pi * ℓ) ^ 2 := by
    ext ℓ; ring
  rw [hsub, intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable 0 1)
    ((by fun_prop : Continuous _).intervalIntegrable 0 1)]
  have hc1 : ∫ ℓ in (0 : ℝ)..1, Real.cos (2 * Real.pi * ℓ) = 0 := by
    have hd : ∀ ℓ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ Real.sin (2 * Real.pi * x) / (2 * Real.pi))
          (Real.cos (2 * Real.pi * ℓ)) ℓ := fun ℓ _ ↦ by
      convert (((hasDerivAt_id' ℓ).const_mul (2 * Real.pi)).sin).div_const (2 * Real.pi)
        using 1
      field_simp [Real.pi_ne_zero]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun x : ℝ ↦ Real.cos (2 * Real.pi * x)).intervalIntegrable 0 1)]
    simp
  have hc2 : ∫ ℓ in (0 : ℝ)..1, Real.cos (2 * Real.pi * ℓ) ^ 2 = 1 / 2 := by
    have hcomp := intervalIntegral.integral_comp_mul_left (fun u : ℝ ↦ Real.cos u ^ 2)
      (a := (0 : ℝ)) (b := 1) Real.two_pi_pos.ne'
    simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
    rw [hcomp, show (2 * Real.pi) = 0 + 2 * Real.pi by ring, integral_cos_sq]
    field_simp [Real.pi_ne_zero]
    simp only [Real.sin_zero, mul_zero, sub_zero]
    rw [show 0 + 2 * Real.pi = 2 * Real.pi by ring, Real.sin_two_pi]
    ring
  rw [hc1, hc2]; norm_num

/-- **Removable `0/0` distinction on `cycleGraph 1` at `t = 1`**: `eulerChar_eq_cosTestFun_tsum`
recovers `χ = 0` faithfully via `(fourierWaveReal cosTestFun (2π)).re = -1/2`, whereas evaluating
the naive algebraic quotient at the removable pole `k₁ = k₂ = 2π` drops those two terms to `0` and
gives `2 ≠ 0`. -/
theorem cycleGraph_one_removable_pole_at_one :
    let G := cycleGraph 1 zero_lt_one
    (G.eulerChar : ℝ) = 0 ∧
      G.kirchhoffEigenfreq 1 / 1 = 2 * Real.pi ∧
      G.kirchhoffEigenfreq 2 / 1 = 2 * Real.pi ∧
      (fourierWaveReal cosTestFun (G.kirchhoffEigenfreq 1 / 1)).re = -1 / 2 ∧
      (2 - 8 * Real.pi ^ 2 * ∑' m : ℕ,
        Real.sin (G.kirchhoffEigenfreq (m + 1) / 1) /
          ((G.kirchhoffEigenfreq (m + 1) / 1) *
            (G.kirchhoffEigenfreq (m + 1) / 1 - 2 * Real.pi) *
            (G.kirchhoffEigenfreq (m + 1) / 1 + 2 * Real.pi))) = 2 := by
  dsimp only
  set G := cycleGraph 1 zero_lt_one
  have hk (m : ℕ) : G.kirchhoffEigenfreq (m + 1) =
      2 * Real.pi * (((m + 2) / 2 : ℕ) : ℝ) := by
    rw [kirchhoffEigenfreq_def, kirchhoffEigval_def, cycleGraph_kirchhoff_schrodingerEigval_eq,
      div_one, Real.sqrt_sq (by positivity), show m + 1 + 1 = m + 2 by omega]
  have hk1 : G.kirchhoffEigenfreq 1 / 1 = 2 * Real.pi := by
    rw [div_one, hk 0]; norm_num
  have hk2 : G.kirchhoffEigenfreq 2 / 1 = 2 * Real.pi := by
    rw [div_one, hk 1]; norm_num
  have hzero (m : ℕ) :
      Real.sin (G.kirchhoffEigenfreq (m + 1) / 1) = 0 := by
    rw [div_one, hk m, show 2 * Real.pi * (((m + 2) / 2 : ℕ) : ℝ) =
      ((2 * ((m + 2) / 2) : ℕ) : ℝ) * Real.pi by push_cast; ring, Real.sin_nat_mul_pi]
  refine ⟨by norm_num [G], hk1, hk2, by rw [hk1, re_fourierWaveReal_cosTestFun_two_pi], ?_⟩
  simp_rw [hzero, zero_div, tsum_zero]
  norm_num

end ExplicitSeriesFormulas

end Papers.arxiv_2002_02911
