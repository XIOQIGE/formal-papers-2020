module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yida Wang, Shihao Yan, Weiwei Yang, Yueming
   Cai, "Covert Communications with Constrained Age of Information", arXiv:2006.12159 (v1),
   https://arxiv.org/abs/2006.12159. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2006_12159.AgeOfInformation

/-!
# Canonical Probability-Space Instantiations for Lemma 1 and Theorem 1

This module constructs concrete infinite-product probability spaces realizing Lemma 1
(Eqs. `(10)`–`(11)`, `creation1.tex:189-195`) and Theorem 1 (Eq. `(15)`, `creation1.tex:222-225`)
and bridges the effective update probability $pq = p \cdot q(P_A)$ directly to
`SystemModel.decodingSuccessProb`.

## Main declarations

- `Papers.arxiv_2006_12159.canonicalCompoundMeasure`,
  `Papers.arxiv_2006_12159.canonicalCompoundCount`,
  `Papers.arxiv_2006_12159.canonicalCompoundStep`,
  `Papers.arxiv_2006_12159.integral_and_integral_sq_canonicalCompoundSum`: joint non-vacuity
  realization of Lemma 1 on `(geometricMeasure q).prod (Measure.infinitePi ...)`.
- `Papers.arxiv_2006_12159.canonicalRenewalMeasure`,
  `Papers.arxiv_2006_12159.canonicalDecodingInterval`,
  `Papers.arxiv_2006_12159.canonicalDecodingTime`,
  `Papers.arxiv_2006_12159.canonicalShiftedDecodingTime`,
  `Papers.arxiv_2006_12159.canonicalRenewal_averageAoI`: joint non-vacuity realization of
  Theorem 1 for both the unshifted and $+1$-shifted decoding schedules.
- `Papers.arxiv_2006_12159.decodingSuccessProbUnit`,
  `Papers.arxiv_2006_12159.effectiveUpdateProb`,
  `Papers.arxiv_2006_12159.canonicalRenewal_averageAoI_decodingSuccessProb`: end-to-end
  realization of $\overline{A} = 1 / (p \cdot q(P_A))$ in terms of physical system parameters.

## Source correspondence

- Lemma 1, Eqs. `(10)`–`(11)` (`creation1.tex:189-195`):
  `integral_and_integral_sq_canonicalCompoundSum`.
- Theorem 1, Eq. `(15)` (`creation1.tex:222-225`): `canonicalRenewal_averageAoI`,
  `canonicalRenewal_averageAoI_decodingSuccessProb`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2006_12159

/-! ### Canonical Joint Non-Vacuity Instantiations and `decodingSuccessProb` Bridge -/

section CanonicalInstantiations

/-- Canonical product probability measure `(geometricMeasure q).prod (Measure.infinitePi (fun _ ↦
geometricMeasure p))` on `ℕ × (ℕ → ℕ)` realizing Lemma 1. -/
def canonicalCompoundMeasure (p q : unitInterval) : Measure (ℕ × (ℕ → ℕ)) :=
  (geometricMeasure q).prod (Measure.infinitePi fun _ : ℕ ↦ geometricMeasure p)

/-- Definitional unfolding of `canonicalCompoundMeasure`. -/
theorem canonicalCompoundMeasure_def (p q : unitInterval) :
    canonicalCompoundMeasure p q =
      (geometricMeasure q).prod (Measure.infinitePi fun _ : ℕ ↦ geometricMeasure p) :=
  (rfl)

/-- Canonical shifted geometric trial count $U(\omega) = \omega_1 + 1 \ge 1$. -/
def canonicalCompoundCount (ω : ℕ × (ℕ → ℕ)) : ℕ :=
  ω.1 + 1

/-- Definitional unfolding of `canonicalCompoundCount`. -/
theorem canonicalCompoundCount_def (ω : ℕ × (ℕ → ℕ)) :
    canonicalCompoundCount ω = ω.1 + 1 :=
  (rfl)

/-- Canonical shifted geometric inter-transmission interval $T_i(\omega) = \omega_2(i) + 1$. -/
def canonicalCompoundStep (i : ℕ) (ω : ℕ × (ℕ → ℕ)) : ℝ :=
  (ω.2 i : ℝ) + 1

/-- Definitional unfolding of `canonicalCompoundStep`. -/
theorem canonicalCompoundStep_def (i : ℕ) (ω : ℕ × (ℕ → ℕ)) :
    canonicalCompoundStep i ω = (ω.2 i : ℝ) + 1 :=
  (rfl)

/-- Joint non-vacuity realization of Lemma 1 on `canonicalCompoundMeasure p q` (`p ≠ 0`, `q ≠ 0`),
giving both $\mathbb{E}[X_k] = 1/(pq)$ and $\mathbb{E}[X_k^2] = (2 - pq)/(pq)^2$. -/
theorem integral_and_integral_sq_canonicalCompoundSum {p q : unitInterval} (hp : p ≠ 0)
    (hq : q ≠ 0) :
    (∫ ω, compoundRandomSum canonicalCompoundStep canonicalCompoundCount ω
        ∂canonicalCompoundMeasure p q = 1 / ((p : ℝ) * (q : ℝ))) ∧
      (∫ ω, (compoundRandomSum canonicalCompoundStep canonicalCompoundCount ω) ^ 2
          ∂canonicalCompoundMeasure p q =
        (2 - (p : ℝ) * (q : ℝ)) / ((p : ℝ) * (q : ℝ)) ^ 2) := by
  let μq : Measure ℕ := geometricMeasure q
  let μpi : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ ↦ geometricMeasure p
  let P : Measure (ℕ × (ℕ → ℕ)) := canonicalCompoundMeasure p q
  have _ : IsProbabilityMeasure P := by
    change IsProbabilityMeasure (canonicalCompoundMeasure p q)
    rw [canonicalCompoundMeasure_def]
    infer_instance
  have hU_meas : Measurable canonicalCompoundCount := by
    rw [funext canonicalCompoundCount_def]
    fun_prop
  have hU_pos : ∀ ω, 1 ≤ canonicalCompoundCount ω := fun ω ↦ by
    rw [canonicalCompoundCount_def]
    omega
  have hU_law : HasLaw (fun ω ↦ canonicalCompoundCount ω - 1) μq P := by
    have heq : (fun ω ↦ canonicalCompoundCount ω - 1) = Prod.fst := by
      funext ω
      simp [canonicalCompoundCount_def]
    rw [heq]
    exact ⟨measurable_fst.aemeasurable, by simp [P, canonicalCompoundMeasure_def, μq]⟩
  have hT_meas : ∀ i, Measurable (canonicalCompoundStep i) := fun i ↦ by
    rw [funext (canonicalCompoundStep_def i)]
    fun_prop
  have hT_indep : Pairwise fun i j ↦
      IndepFun (canonicalCompoundStep i) (canonicalCompoundStep j) P := by
    have hind_pi : iIndepFun (fun i (x : ℕ → ℕ) ↦ (x i : ℝ) + 1) μpi :=
      (iIndepFun_eval_infinitePi fun _ : ℕ ↦ geometricMeasure p).comp
        (fun _ (n : ℕ) ↦ (n : ℝ) + 1) fun _ ↦ by fun_prop
    intro i j hij
    have hmap_snd : P.map Prod.snd = μpi := by
      simp [P, canonicalCompoundMeasure_def, μpi]
    have hij_pi := (indepFun_iff_map_prod_eq_prod_map_map
      (by fun_prop : Measurable fun x : ℕ → ℕ ↦ (x i : ℝ) + 1).aemeasurable
      (by fun_prop : Measurable fun x : ℕ → ℕ ↦ (x j : ℝ) + 1).aemeasurable).1
      (hind_pi.indepFun hij)
    rw [indepFun_iff_map_prod_eq_prod_map_map (hT_meas i).aemeasurable (hT_meas j).aemeasurable]
    have h1 : P.map (fun ω ↦ (canonicalCompoundStep i ω, canonicalCompoundStep j ω)) =
        μpi.map (fun x : ℕ → ℕ ↦ ((x i : ℝ) + 1, (x j : ℝ) + 1)) := by
      rw [← hmap_snd, Measure.map_map (by fun_prop) measurable_snd]
      rfl
    have h2 : P.map (canonicalCompoundStep i) = μpi.map (fun x : ℕ → ℕ ↦ (x i : ℝ) + 1) := by
      rw [← hmap_snd, Measure.map_map (by fun_prop) measurable_snd]
      rfl
    have h3 : P.map (canonicalCompoundStep j) = μpi.map (fun x : ℕ → ℕ ↦ (x j : ℝ) + 1) := by
      rw [← hmap_snd, Measure.map_map (by fun_prop) measurable_snd]
      rfl
    rw [h1, h2, h3]
    exact hij_pi
  have hT_law : ∀ i, HasLaw (fun ω ↦ canonicalCompoundStep i ω - 1)
      ((geometricMeasure p).map (Nat.cast : ℕ → ℝ)) P := by
    intro i
    have heq : (fun ω ↦ canonicalCompoundStep i ω - 1) =
        (Nat.cast : ℕ → ℝ) ∘ (fun x : ℕ → ℕ ↦ x i) ∘ Prod.snd := by
      funext ω
      simp [canonicalCompoundStep_def]
    rw [heq]
    have h1 : HasLaw (Prod.snd : ℕ × (ℕ → ℕ) → ℕ → ℕ) μpi P :=
      ⟨measurable_snd.aemeasurable, by simp [P, canonicalCompoundMeasure_def, μpi]⟩
    have h2 : HasLaw (fun x : ℕ → ℕ ↦ x i) (geometricMeasure p) μpi :=
      ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
    have h3 : HasLaw (Nat.cast : ℕ → ℝ) ((geometricMeasure p).map (Nat.cast : ℕ → ℝ))
        (geometricMeasure p) :=
      hasLaw_map (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable
    exact h3.comp (h2.comp h1)
  have hUT_indep : IndepFun canonicalCompoundCount (fun ω i ↦ canonicalCompoundStep i ω) P := by
    have hfst_snd : IndepFun (Prod.fst : ℕ × (ℕ → ℕ) → ℕ) Prod.snd P := by
      rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
        measurable_snd.aemeasurable]
      simp [P, canonicalCompoundMeasure_def]
    have hφ : Measurable (fun n : ℕ ↦ n + 1) := by fun_prop
    have hψ : Measurable (fun (x : ℕ → ℕ) (i : ℕ) ↦ (x i : ℝ) + 1) :=
      measurable_pi_iff.2 fun i ↦ by fun_prop
    exact hfst_snd.comp hφ hψ
  exact ⟨integral_compoundRandomSum_shiftedGeometric hp hq hU_meas hU_pos hU_law
      hT_meas hT_law hUT_indep,
    integral_sq_compoundRandomSum_shiftedGeometric hp hq hU_meas hU_pos hU_law
      hT_meas hT_indep hT_law hUT_indep⟩

/-- Canonical infinite-product probability measure
`Measure.infinitePi (fun _ ↦ geometricMeasure pq)` on `ℕ → ℕ` realizing the i.i.d. shifted
geometric inter-decoding renewal process of Theorem 1. -/
def canonicalRenewalMeasure (pq : unitInterval) : Measure (ℕ → ℕ) :=
  Measure.infinitePi fun _ : ℕ ↦ geometricMeasure pq

/-- Definitional unfolding of `canonicalRenewalMeasure`. -/
theorem canonicalRenewalMeasure_def (pq : unitInterval) :
    canonicalRenewalMeasure pq = Measure.infinitePi fun _ : ℕ ↦ geometricMeasure pq :=
  (rfl)

/-- Canonical `k`-th inter-decoding duration $X_{k+1}(\omega) = \omega(k) + 1 \ge 1$ on `ℕ → ℕ`. -/
def canonicalDecodingInterval (k : ℕ) (ω : ℕ → ℕ) : ℝ≥0 :=
  ⟨(ω k : ℝ) + 1, by positivity⟩

/-- Definitional unfolding of `canonicalDecodingInterval`. -/
theorem canonicalDecodingInterval_def (k : ℕ) (ω : ℕ → ℕ) :
    canonicalDecodingInterval k ω = ⟨(ω k : ℝ) + 1, by positivity⟩ :=
  (rfl)

/-- Canonical `n`-th successful decoding epoch $t'_n(\omega) = \sum_{k < n} (\omega(k) + 1)$
with $t'_0(\omega) = 0$. -/
def canonicalDecodingTime (ω : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, (ω k + 1)

/-- Definitional unfolding of `canonicalDecodingTime`. -/
theorem canonicalDecodingTime_def (ω : ℕ → ℕ) (n : ℕ) :
    canonicalDecodingTime ω n = ∑ k ∈ Finset.range n, (ω k + 1) :=
  (rfl)

/-- Canonical `+1`-shifted decoding schedule $t'_{\mathrm{shift}}(\omega, 0) = 0$,
$t'_{\mathrm{shift}}(\omega, k + 1) = t'_k(\omega) + 1$ incorporating the initial slot offset in
$X_1 = \sum_{i=1}^{M_1} T_i + 1$ (`SystemModel.decodingInterval_one_eq_sum_txInterval_add_one`). -/
def canonicalShiftedDecodingTime (ω : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => canonicalDecodingTime ω (k + 1) + 1

private lemma strictMono_canonicalDecodingTime (ω : ℕ → ℕ) :
    StrictMono (canonicalDecodingTime ω) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [canonicalDecodingTime_def, canonicalDecodingTime_def, Finset.sum_range_succ]
  omega

private lemma canonicalDecodingInterval_eq (k : ℕ) (ω : ℕ → ℕ) :
    (canonicalDecodingInterval k ω : ℝ) =
      (decodingInterval (canonicalDecodingTime ω) (k + 1) : ℝ) := by
  have hd : decodingInterval (canonicalDecodingTime ω) (k + 1) = ω k + 1 := by
    rw [decodingInterval_def, Nat.add_sub_cancel,
      canonicalDecodingTime_def, canonicalDecodingTime_def, Finset.sum_range_succ]
    omega
  rw [canonicalDecodingInterval_def, hd, Nat.cast_add, Nat.cast_one]
  rfl

/-- Joint non-vacuity realization of Theorem 1 on `canonicalRenewalMeasure pq` (`pq ≠ 0`):
both the unshifted schedule `canonicalDecodingTime` and the `+1`-shifted schedule
`canonicalShiftedDecodingTime` satisfy almost-sure and expected convergence of the time-average AoI
to $1/(pq)$. -/
theorem canonicalRenewal_averageAoI {pq : unitInterval} (hpq : pq ≠ 0) :
    (∀ᵐ ω ∂canonicalRenewalMeasure pq,
        Tendsto (fun t : ℝ≥0 ↦ (cumulativeAoI (canonicalDecodingTime ω) ⌊(t : ℝ)⌋₊ : ℝ) / (t : ℝ))
          atTop (𝓝 (1 / (pq : ℝ)))) ∧
      Tendsto
        (fun t : ℝ≥0 ↦
          (∫ ω, (cumulativeAoI (canonicalDecodingTime ω) ⌊(t : ℝ)⌋₊ : ℝ)
            ∂canonicalRenewalMeasure pq) / (t : ℝ))
        atTop (𝓝 (1 / (pq : ℝ))) ∧
      (∀ᵐ ω ∂canonicalRenewalMeasure pq,
        Tendsto
          (fun t : ℝ≥0 ↦
            (cumulativeAoI (canonicalShiftedDecodingTime ω) ⌊(t : ℝ)⌋₊ : ℝ) / (t : ℝ))
          atTop (𝓝 (1 / (pq : ℝ)))) ∧
      Tendsto
        (fun t : ℝ≥0 ↦
          (∫ ω, (cumulativeAoI (canonicalShiftedDecodingTime ω) ⌊(t : ℝ)⌋₊ : ℝ)
            ∂canonicalRenewalMeasure pq) / (t : ℝ))
        atTop (𝓝 (1 / (pq : ℝ))) := by
  let P := canonicalRenewalMeasure pq
  have _ : IsProbabilityMeasure P := by
    change IsProbabilityMeasure (canonicalRenewalMeasure pq)
    rw [canonicalRenewalMeasure_def]
    infer_instance
  have hstep_meas : Measurable fun n : ℕ ↦ (⟨(n : ℝ) + 1, by positivity⟩ : ℝ≥0) :=
    measurable_coe_nnreal_real_iff.1
      ((Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).add measurable_const)
  have hX_meas : ∀ k, Measurable (canonicalDecodingInterval k) := fun k ↦ by
    rw [funext (canonicalDecodingInterval_def k)]
    exact hstep_meas.comp (measurable_pi_apply k)
  have hindepX : iIndepFun canonicalDecodingInterval P :=
    (iIndepFun_eval_infinitePi fun _ : ℕ ↦ geometricMeasure pq).comp
      (fun _ (n : ℕ) ↦ (⟨(n : ℝ) + 1, by positivity⟩ : ℝ≥0)) fun _ ↦ hstep_meas
  have hidX : ∀ k, IdentDistrib (canonicalDecodingInterval k) (canonicalDecodingInterval 0) P P :=
    fun k ↦ ((geometricMeasure pq).identDistrib_eval_infinitePi k 0).comp hstep_meas
  have hX0 : HasLaw (fun ω ↦ (canonicalDecodingInterval 0 ω : ℝ) - 1)
      ((geometricMeasure pq).map (Nat.cast : ℕ → ℝ)) P := by
    have heq : (fun ω ↦ (canonicalDecodingInterval 0 ω : ℝ) - 1) =
        (Nat.cast : ℕ → ℝ) ∘ fun ω : ℕ → ℕ ↦ ω 0 := by
      funext ω
      simp only [canonicalDecodingInterval_def, Function.comp_apply]
      change ((ω 0 : ℝ) + 1) - 1 = (ω 0 : ℝ)
      ring
    rw [heq]
    have h0 : HasLaw (fun ω : ℕ → ℕ ↦ ω 0) (geometricMeasure pq) P :=
      ⟨(measurable_pi_apply 0).aemeasurable, Measure.infinitePi_map_eval _ 0⟩
    have hcast : HasLaw (Nat.cast : ℕ → ℝ) ((geometricMeasure pq).map (Nat.cast : ℕ → ℝ))
        (geometricMeasure pq) :=
      hasLaw_map (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable
    exact hcast.comp h0
  exact ⟨ae_tendsto_cumulativeAoI_div hpq canonicalDecodingTime strictMono_canonicalDecodingTime
      (fun ω ↦ by simp [canonicalDecodingTime_def]) canonicalDecodingInterval hX_meas hindepX hidX
      canonicalDecodingInterval_eq hX0,
    tendsto_integral_cumulativeAoI_div hpq canonicalDecodingTime strictMono_canonicalDecodingTime
      (fun ω ↦ by simp [canonicalDecodingTime_def]) canonicalDecodingInterval hX_meas hindepX hidX
      canonicalDecodingInterval_eq hX0,
    ae_tendsto_cumulativeAoI_div_shift_add_one hpq canonicalDecodingTime
      canonicalShiftedDecodingTime strictMono_canonicalDecodingTime
      (fun ω ↦ by simp [canonicalDecodingTime_def]) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
      canonicalDecodingInterval hX_meas hindepX hidX canonicalDecodingInterval_eq hX0,
    tendsto_integral_cumulativeAoI_div_shift_add_one hpq canonicalDecodingTime
      canonicalShiftedDecodingTime strictMono_canonicalDecodingTime
      (fun ω ↦ by simp [canonicalDecodingTime_def]) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
      canonicalDecodingInterval hX_meas hindepX hidX canonicalDecodingInterval_eq hX0⟩

/-- Package Bob's successful decoding probability `SystemModel.decodingSuccessProb` as a nonzero
`unitInterval` parameter under standard physical system parameters. -/
def decodingSuccessProbUnit {P_A P_B φ σ_B_sq lam_AB lam_BB R : ℝ}
    (hPA : 0 < P_A) (hPB : 0 ≤ P_B) (hφ : 0 ≤ φ) (hσ : 0 ≤ σ_B_sq)
    (hlam_AB : 0 < lam_AB) (hlam_BB : 0 < lam_BB) (hR : 0 < R)
    (hdeg : 0 < φ * P_B ∨ 0 < σ_B_sq) : unitInterval :=
  ⟨decodingSuccessProb P_A P_B φ σ_B_sq lam_AB lam_BB R,
    ⟨(decodingSuccessProb_pos (σ_B_sq := σ_B_sq) hPA hPB hφ hlam_AB hlam_BB hR.le).le,
      (decodingSuccessProb_lt_one hPA hPB hφ hσ hlam_AB hlam_BB hR hdeg).le⟩⟩

/-- Definitional unfolding of `decodingSuccessProbUnit`. -/
theorem decodingSuccessProbUnit_def {P_A P_B φ σ_B_sq lam_AB lam_BB R : ℝ}
    (hPA : 0 < P_A) (hPB : 0 ≤ P_B) (hφ : 0 ≤ φ) (hσ : 0 ≤ σ_B_sq)
    (hlam_AB : 0 < lam_AB) (hlam_BB : 0 < lam_BB) (hR : 0 < R)
    (hdeg : 0 < φ * P_B ∨ 0 < σ_B_sq) :
    (decodingSuccessProbUnit hPA hPB hφ hσ hlam_AB hlam_BB hR hdeg : ℝ) =
      decodingSuccessProb P_A P_B φ σ_B_sq lam_AB lam_BB R :=
  (rfl)

lemma decodingSuccessProbUnit_ne_zero {P_A P_B φ σ_B_sq lam_AB lam_BB R : ℝ}
    (hPA : 0 < P_A) (hPB : 0 ≤ P_B) (hφ : 0 ≤ φ) (hσ : 0 ≤ σ_B_sq)
    (hlam_AB : 0 < lam_AB) (hlam_BB : 0 < lam_BB) (hR : 0 < R)
    (hdeg : 0 < φ * P_B ∨ 0 < σ_B_sq) :
    decodingSuccessProbUnit hPA hPB hφ hσ hlam_AB hlam_BB hR hdeg ≠ 0 := by
  intro h0
  have hpos := decodingSuccessProb_pos (σ_B_sq := σ_B_sq) hPA hPB hφ hlam_AB hlam_BB hR.le
  rw [← decodingSuccessProbUnit_def hPA hPB hφ hσ hlam_AB hlam_BB hR hdeg, h0] at hpos
  exact lt_irrefl 0 hpos

/-- Effective per-slot successful update probability $pq = p \cdot q(P_A)$ as a `unitInterval`
parameter combining Alice's transmit probability `p` with Bob's decoding probability
`SystemModel.decodingSuccessProb`. -/
def effectiveUpdateProb (p : unitInterval) {P_A P_B φ σ_B_sq lam_AB lam_BB R : ℝ}
    (hPA : 0 < P_A) (hPB : 0 ≤ P_B) (hφ : 0 ≤ φ) (hσ : 0 ≤ σ_B_sq)
    (hlam_AB : 0 < lam_AB) (hlam_BB : 0 < lam_BB) (hR : 0 < R)
    (hdeg : 0 < φ * P_B ∨ 0 < σ_B_sq) : unitInterval :=
  p * decodingSuccessProbUnit hPA hPB hφ hσ hlam_AB hlam_BB hR hdeg

/-- Definitional unfolding of `effectiveUpdateProb`. -/
theorem effectiveUpdateProb_def (p : unitInterval) {P_A P_B φ σ_B_sq lam_AB lam_BB R : ℝ}
    (hPA : 0 < P_A) (hPB : 0 ≤ P_B) (hφ : 0 ≤ φ) (hσ : 0 ≤ σ_B_sq)
    (hlam_AB : 0 < lam_AB) (hlam_BB : 0 < lam_BB) (hR : 0 < R)
    (hdeg : 0 < φ * P_B ∨ 0 < σ_B_sq) :
    (effectiveUpdateProb p hPA hPB hφ hσ hlam_AB hlam_BB hR hdeg : ℝ) =
      (p : ℝ) * decodingSuccessProb P_A P_B φ σ_B_sq lam_AB lam_BB R :=
  (rfl)

lemma effectiveUpdateProb_ne_zero {p : unitInterval} (hp : p ≠ 0)
    {P_A P_B φ σ_B_sq lam_AB lam_BB R : ℝ}
    (hPA : 0 < P_A) (hPB : 0 ≤ P_B) (hφ : 0 ≤ φ) (hσ : 0 ≤ σ_B_sq)
    (hlam_AB : 0 < lam_AB) (hlam_BB : 0 < lam_BB) (hR : 0 < R)
    (hdeg : 0 < φ * P_B ∨ 0 < σ_B_sq) :
    effectiveUpdateProb p hPA hPB hφ hσ hlam_AB hlam_BB hR hdeg ≠ 0 := by
  intro h0
  have hp_pos : 0 < (p : ℝ) := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp)
  have hq_pos := decodingSuccessProb_pos (σ_B_sq := σ_B_sq) hPA hPB hφ hlam_AB hlam_BB hR.le
  have hprod : (effectiveUpdateProb p hPA hPB hφ hσ hlam_AB hlam_BB hR hdeg : ℝ) = 0 := by
    rw [h0]
    rfl
  rw [effectiveUpdateProb_def] at hprod
  exact (mul_pos hp_pos hq_pos).ne' hprod

/-- End-to-end Theorem 1 instantiation in terms of the physical system parameters
$(p, P_A, P_B, \phi, \sigma_B^2, \lambda_{AB}, \lambda_{BB}, R)$: the canonical renewal AoI
process converges almost surely and in expectation to
$1 / (p \cdot q(P_A))$. -/
theorem canonicalRenewal_averageAoI_decodingSuccessProb {p : unitInterval} (hp : p ≠ 0)
    {P_A P_B φ σ_B_sq lam_AB lam_BB R : ℝ}
    (hPA : 0 < P_A) (hPB : 0 ≤ P_B) (hφ : 0 ≤ φ) (hσ : 0 ≤ σ_B_sq)
    (hlam_AB : 0 < lam_AB) (hlam_BB : 0 < lam_BB) (hR : 0 < R)
    (hdeg : 0 < φ * P_B ∨ 0 < σ_B_sq) :
    let pq := effectiveUpdateProb p hPA hPB hφ hσ hlam_AB hlam_BB hR hdeg
    (∀ᵐ ω ∂canonicalRenewalMeasure pq,
        Tendsto (fun t : ℝ≥0 ↦ (cumulativeAoI (canonicalDecodingTime ω) ⌊(t : ℝ)⌋₊ : ℝ) / (t : ℝ))
          atTop (𝓝 (1 / ((p : ℝ) * decodingSuccessProb P_A P_B φ σ_B_sq lam_AB lam_BB R)))) ∧
      Tendsto
        (fun t : ℝ≥0 ↦
          (∫ ω, (cumulativeAoI (canonicalDecodingTime ω) ⌊(t : ℝ)⌋₊ : ℝ)
            ∂canonicalRenewalMeasure pq) / (t : ℝ))
        atTop (𝓝 (1 / ((p : ℝ) * decodingSuccessProb P_A P_B φ σ_B_sq lam_AB lam_BB R))) := by
  intro pq
  have hpq : pq ≠ 0 := effectiveUpdateProb_ne_zero hp hPA hPB hφ hσ hlam_AB hlam_BB hR hdeg
  obtain ⟨hae, hint, _, _⟩ := canonicalRenewal_averageAoI hpq
  have hpq_val : (pq : ℝ) = (p : ℝ) * decodingSuccessProb P_A P_B φ σ_B_sq lam_AB lam_BB R :=
    effectiveUpdateProb_def p hPA hPB hφ hσ hlam_AB hlam_BB hR hdeg
  rw [hpq_val] at hae hint
  exact ⟨hae, hint⟩

end CanonicalInstantiations

end Papers.arxiv_2006_12159
