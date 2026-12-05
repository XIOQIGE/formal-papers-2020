module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Kumar, Barry Cardiff, Mark F.
   Flanagan, "NOMA-Based Cooperative Relaying with Receive Diversity in Nakagami-m Fading
   Channels", arXiv:2011.11692 (v1), https://arxiv.org/abs/2011.11692. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Nakagami.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Fintype.Sum
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Relations

/-!
# System Model for NOMA-Based Cooperative Relaying with Receive Diversity

Formalization of the system parameters, selection combining (SC) and maximal-ratio combining (MRC)
channel gains, SINR/SNR expressions, ergodic rate integrals, outage probability formulations, and
intended-domain Nakagami-$m$ channel realizations from Sections II, III-A/C, and IV-A/C of
*NOMA-Based Cooperative Relaying with Receive Diversity in Nakagami-$m$ Fading Channels*
(`arXiv:2011.11692v1`).

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2011_11692

open MeasureTheory ProbabilityTheory Set

/-! ### System Parameters and Decoding Thresholds -/

/-- Transmit signal-to-noise ratio $\rho = P / \sigma^2$. -/
def snr (P_tx σ_sq : ℝ) : ℝ := P_tx / σ_sq
theorem snr_def : snr = fun P_tx σ_sq ↦ P_tx / σ_sq := by unfold snr; rfl
@[simp] theorem snr_apply (P_tx σ_sq : ℝ) : snr P_tx σ_sq = P_tx / σ_sq := by unfold snr; rfl
theorem snr_pos {P_tx σ_sq : ℝ} (hP : 0 < P_tx) (hσ : 0 < σ_sq) : 0 < snr P_tx σ_sq :=
  div_pos hP hσ
theorem snr_nonneg {P_tx σ_sq : ℝ} (hP : 0 ≤ P_tx) (hσ : 0 ≤ σ_sq) : 0 ≤ snr P_tx σ_sq :=
  div_nonneg hP hσ

/-- Outage SINR/SNR threshold $\theta = 2^{2R} - 1$ for target rate $R$ per symbol. -/
def outageThreshold (R : ℝ) : ℝ := (2 : ℝ) ^ (2 * R) - 1
theorem outageThreshold_def : outageThreshold = fun R ↦ (2 : ℝ) ^ (2 * R) - 1 := by
  unfold outageThreshold; rfl
@[simp] theorem outageThreshold_apply (R : ℝ) : outageThreshold R = (2 : ℝ) ^ (2 * R) - 1 := by
  unfold outageThreshold; rfl
theorem outageThreshold_pos {R : ℝ} (hR : 0 < R) : 0 < outageThreshold R := by
  rw [outageThreshold_apply, sub_pos]
  exact Real.one_lt_rpow (by norm_num) (by linarith)
theorem outageThreshold_nonneg {R : ℝ} (hR : 0 ≤ R) : 0 ≤ outageThreshold R := by
  rw [outageThreshold_apply, sub_nonneg]
  exact Real.one_le_rpow (by norm_num) (by linarith)

/-- First outage threshold $\Delta_1 = \theta / (\rho (a_1 - a_2 \theta))$ for decoding $s_1$. -/
def delta1 (ρ R a₁ a₂ : ℝ) : ℝ :=
  outageThreshold R / (ρ * (a₁ - a₂ * outageThreshold R))
theorem delta1_def :
    delta1 = fun ρ R a₁ a₂ ↦ outageThreshold R / (ρ * (a₁ - a₂ * outageThreshold R)) := by
  unfold delta1; rfl
@[simp] theorem delta1_apply (ρ R a₁ a₂ : ℝ) :
    delta1 ρ R a₁ a₂ = outageThreshold R / (ρ * (a₁ - a₂ * outageThreshold R)) := by
  unfold delta1; rfl
theorem delta1_pos {ρ R a₁ a₂ : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    (ha : a₂ * outageThreshold R < a₁) : 0 < delta1 ρ R a₁ a₂ :=
  div_pos (outageThreshold_pos hR) (mul_pos hρ (sub_pos.mpr ha))

/-- Second outage threshold $\Delta_2 = \max\{\Delta_1, \theta / (a_2 \rho)\}$ at the relay. -/
def delta2 (ρ R a₁ a₂ : ℝ) : ℝ :=
  max (delta1 ρ R a₁ a₂) (outageThreshold R / (a₂ * ρ))
theorem delta2_def :
    delta2 = fun ρ R a₁ a₂ ↦ max (delta1 ρ R a₁ a₂) (outageThreshold R / (a₂ * ρ)) := by
  unfold delta2; rfl
@[simp] theorem delta2_apply (ρ R a₁ a₂ : ℝ) :
    delta2 ρ R a₁ a₂ = max (delta1 ρ R a₁ a₂) (outageThreshold R / (a₂ * ρ)) := by
  unfold delta2; rfl
theorem delta2_pos {ρ R a₁ a₂ : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    (ha : a₂ * outageThreshold R < a₁) : 0 < delta2 ρ R a₁ a₂ :=
  lt_max_of_lt_left (delta1_pos hρ hR ha)

/-- Third outage threshold $\Delta_3 = \theta / \rho$ for decoding $s_2$ at the destination. -/
def delta3 (ρ R : ℝ) : ℝ := outageThreshold R / ρ
theorem delta3_def : delta3 = fun ρ R ↦ outageThreshold R / ρ := by unfold delta3; rfl
@[simp] theorem delta3_apply (ρ R : ℝ) : delta3 ρ R = outageThreshold R / ρ := by
  unfold delta3; rfl
theorem delta3_pos {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) : 0 < delta3 ρ R :=
  div_pos (outageThreshold_pos hR) hρ

/-! ### Channel Gains and Diversity Combining -/

/-- Instantaneous squared envelope channel gain $|h(\omega)|^2$. -/
def linkGain {Ω₀ : Type*} (h : Ω₀ → ℂ) (ω : Ω₀) : ℝ := ‖h ω‖ ^ 2
theorem linkGain_def {Ω₀ : Type*} :
    (linkGain : (Ω₀ → ℂ) → Ω₀ → ℝ) = fun h ω ↦ ‖h ω‖ ^ 2 := by unfold linkGain; rfl
@[simp] theorem linkGain_apply {Ω₀ : Type*} (h : Ω₀ → ℂ) (ω : Ω₀) :
    linkGain h ω = ‖h ω‖ ^ 2 := by unfold linkGain; rfl
theorem linkGain_eq_normSq {Ω₀ : Type*} (h : Ω₀ → ℂ) (ω : Ω₀) :
    linkGain h ω = Complex.normSq (h ω) := by
  rw [linkGain_apply, Complex.normSq_eq_norm_sq]
theorem linkGain_nonneg {Ω₀ : Type*} (h : Ω₀ → ℂ) (ω : Ω₀) : 0 ≤ linkGain h ω :=
  sq_nonneg _
theorem measurable_linkGain {Ω₀ : Type*} [MeasurableSpace Ω₀] {h : Ω₀ → ℂ}
    (hh : Measurable h) : Measurable (linkGain h) :=
  (hh.norm).pow_const 2

private theorem sup'_sq_eq_sq_sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    s.sup' hs (fun i ↦ f i ^ 2) = (s.sup' hs f) ^ 2 := by
  apply le_antisymm
  · refine Finset.sup'_le hs _ fun i hi ↦ sq_le_sq.mpr ?_
    rw [abs_of_nonneg (hf i hi), abs_of_nonneg (le_trans (hf i hi) (Finset.le_sup' f hi))]
    exact Finset.le_sup' f hi
  · have hle : s.sup' hs f ≤ Real.sqrt (s.sup' hs (fun i ↦ f i ^ 2)) := by
      refine Finset.sup'_le hs _ fun i hi ↦ ?_
      rw [← Real.sqrt_sq (hf i hi)]
      exact Real.sqrt_le_sqrt (Finset.le_sup' (fun j ↦ f j ^ 2) hi)
    obtain ⟨i₀, hi₀⟩ := id hs
    have hsup_nn : 0 ≤ s.sup' hs f := le_trans (hf i₀ hi₀) (Finset.le_sup' f hi₀)
    calc
      (s.sup' hs f) ^ 2 ≤ (Real.sqrt (s.sup' hs (fun i ↦ f i ^ 2))) ^ 2 :=
        pow_le_pow_left₀ hsup_nn hle 2
      _ = s.sup' hs (fun i ↦ f i ^ 2) :=
        Real.sq_sqrt (le_trans (sq_nonneg _) (Finset.le_sup' (fun j ↦ f j ^ 2) hi₀))

/-- Selection combining (SC) effective channel gain $g_{sr} = \max_{1 \le i \le N_r} |h_{sr,i}|^2$
on the $S \to R$ link. -/
noncomputable def scGainSr {Ω₀ : Type*} {N_r : ℕ} (hNr : 1 ≤ N_r)
    (h_sr : Fin N_r → Ω₀ → ℂ) (ω : Ω₀) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hNr⟩, Finset.mem_univ _⟩ (fun i ↦ linkGain (h_sr i) ω)

theorem scGainSr_def {Ω₀ : Type*} {N_r : ℕ} (hNr : 1 ≤ N_r) :
    (scGainSr hNr : (Fin N_r → Ω₀ → ℂ) → Ω₀ → ℝ) = fun h_sr ω ↦
      Finset.univ.sup' ⟨⟨0, hNr⟩, Finset.mem_univ _⟩ (fun i ↦ linkGain (h_sr i) ω) := by
  unfold scGainSr; rfl

@[simp] theorem scGainSr_apply {Ω₀ : Type*} {N_r : ℕ} (hNr : 1 ≤ N_r)
    (h_sr : Fin N_r → Ω₀ → ℂ) (ω : Ω₀) :
    scGainSr hNr h_sr ω =
      Finset.univ.sup' ⟨⟨0, hNr⟩, Finset.mem_univ _⟩ (fun i ↦ linkGain (h_sr i) ω) := by
  unfold scGainSr; rfl

theorem scGainSr_nonneg {Ω₀ : Type*} {N_r : ℕ} (hNr : 1 ≤ N_r) (h_sr : Fin N_r → Ω₀ → ℂ)
    (ω : Ω₀) : 0 ≤ scGainSr hNr h_sr ω :=
  le_trans (linkGain_nonneg (h_sr ⟨0, hNr⟩) ω)
    (Finset.le_sup' (fun i ↦ linkGain (h_sr i) ω) (Finset.mem_univ ⟨0, hNr⟩))

theorem scGainSr_eq_sq_sup {Ω₀ : Type*} {N_r : ℕ} (hNr : 1 ≤ N_r) (h_sr : Fin N_r → Ω₀ → ℂ)
    (ω : Ω₀) :
    scGainSr hNr h_sr ω =
      (Finset.univ.sup' ⟨⟨0, hNr⟩, Finset.mem_univ _⟩ (fun i ↦ ‖h_sr i ω‖)) ^ 2 :=
  sup'_sq_eq_sq_sup' Finset.univ ⟨⟨0, hNr⟩, Finset.mem_univ _⟩ (fun i ↦ ‖h_sr i ω‖)
    (fun _ _ ↦ norm_nonneg _)

/-- Selection combining (SC) effective channel gain $g_{sd} = \max_{1 \le j \le N_d} |h_{sd,j}|^2$
on the $S \to D$ link. -/
noncomputable def scGainSd {Ω₀ : Type*} {N_d : ℕ} (hNd : 1 ≤ N_d)
    (h_sd : Fin N_d → Ω₀ → ℂ) (ω : Ω₀) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hNd⟩, Finset.mem_univ _⟩ (fun j ↦ linkGain (h_sd j) ω)

theorem scGainSd_def {Ω₀ : Type*} {N_d : ℕ} (hNd : 1 ≤ N_d) :
    (scGainSd hNd : (Fin N_d → Ω₀ → ℂ) → Ω₀ → ℝ) = fun h_sd ω ↦
      Finset.univ.sup' ⟨⟨0, hNd⟩, Finset.mem_univ _⟩ (fun j ↦ linkGain (h_sd j) ω) := by
  unfold scGainSd; rfl

@[simp] theorem scGainSd_apply {Ω₀ : Type*} {N_d : ℕ} (hNd : 1 ≤ N_d)
    (h_sd : Fin N_d → Ω₀ → ℂ) (ω : Ω₀) :
    scGainSd hNd h_sd ω =
      Finset.univ.sup' ⟨⟨0, hNd⟩, Finset.mem_univ _⟩ (fun j ↦ linkGain (h_sd j) ω) := by
  unfold scGainSd; rfl

theorem scGainSd_nonneg {Ω₀ : Type*} {N_d : ℕ} (hNd : 1 ≤ N_d) (h_sd : Fin N_d → Ω₀ → ℂ)
    (ω : Ω₀) : 0 ≤ scGainSd hNd h_sd ω :=
  le_trans (linkGain_nonneg (h_sd ⟨0, hNd⟩) ω)
    (Finset.le_sup' (fun j ↦ linkGain (h_sd j) ω) (Finset.mem_univ ⟨0, hNd⟩))

theorem scGainSd_eq_sq_sup {Ω₀ : Type*} {N_d : ℕ} (hNd : 1 ≤ N_d) (h_sd : Fin N_d → Ω₀ → ℂ)
    (ω : Ω₀) :
    scGainSd hNd h_sd ω =
      (Finset.univ.sup' ⟨⟨0, hNd⟩, Finset.mem_univ _⟩ (fun j ↦ ‖h_sd j ω‖)) ^ 2 :=
  sup'_sq_eq_sq_sup' Finset.univ ⟨⟨0, hNd⟩, Finset.mem_univ _⟩ (fun j ↦ ‖h_sd j ω‖)
    (fun _ _ ↦ norm_nonneg _)

/-- Selection combining (SC) effective channel gain $g_{rd} = \max_{1 \le k \le N_d} |h_{rd,k}|^2$
on the $R \to D$ link. -/
noncomputable def scGainRd {Ω₀ : Type*} {N_d : ℕ} (hNd : 1 ≤ N_d)
    (h_rd : Fin N_d → Ω₀ → ℂ) (ω : Ω₀) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hNd⟩, Finset.mem_univ _⟩ (fun k ↦ linkGain (h_rd k) ω)

theorem scGainRd_def {Ω₀ : Type*} {N_d : ℕ} (hNd : 1 ≤ N_d) :
    (scGainRd hNd : (Fin N_d → Ω₀ → ℂ) → Ω₀ → ℝ) = fun h_rd ω ↦
      Finset.univ.sup' ⟨⟨0, hNd⟩, Finset.mem_univ _⟩ (fun k ↦ linkGain (h_rd k) ω) := by
  unfold scGainRd; rfl

@[simp] theorem scGainRd_apply {Ω₀ : Type*} {N_d : ℕ} (hNd : 1 ≤ N_d)
    (h_rd : Fin N_d → Ω₀ → ℂ) (ω : Ω₀) :
    scGainRd hNd h_rd ω =
      Finset.univ.sup' ⟨⟨0, hNd⟩, Finset.mem_univ _⟩ (fun k ↦ linkGain (h_rd k) ω) := by
  unfold scGainRd; rfl

theorem scGainRd_nonneg {Ω₀ : Type*} {N_d : ℕ} (hNd : 1 ≤ N_d) (h_rd : Fin N_d → Ω₀ → ℂ)
    (ω : Ω₀) : 0 ≤ scGainRd hNd h_rd ω :=
  le_trans (linkGain_nonneg (h_rd ⟨0, hNd⟩) ω)
    (Finset.le_sup' (fun k ↦ linkGain (h_rd k) ω) (Finset.mem_univ ⟨0, hNd⟩))

theorem scGainRd_eq_sq_sup {Ω₀ : Type*} {N_d : ℕ} (hNd : 1 ≤ N_d) (h_rd : Fin N_d → Ω₀ → ℂ)
    (ω : Ω₀) :
    scGainRd hNd h_rd ω =
      (Finset.univ.sup' ⟨⟨0, hNd⟩, Finset.mem_univ _⟩ (fun k ↦ ‖h_rd k ω‖)) ^ 2 :=
  sup'_sq_eq_sq_sup' Finset.univ ⟨⟨0, hNd⟩, Finset.mem_univ _⟩ (fun k ↦ ‖h_rd k ω‖)
    (fun _ _ ↦ norm_nonneg _)

/-- Maximal-ratio combining (MRC) effective channel gain
$\mathfrak{g}_{sr} = \sum_{i = 1}^{N_r} |h_{sr,i}|^2$ on the $S \to R$ link. -/
noncomputable def mrcGainSr {Ω₀ : Type*} {N_r : ℕ} (h_sr : Fin N_r → Ω₀ → ℂ) (ω : Ω₀) : ℝ :=
  ∑ i : Fin N_r, linkGain (h_sr i) ω

theorem mrcGainSr_def {Ω₀ : Type*} {N_r : ℕ} :
    (mrcGainSr : (Fin N_r → Ω₀ → ℂ) → Ω₀ → ℝ) = fun h_sr ω ↦
      ∑ i : Fin N_r, linkGain (h_sr i) ω := by unfold mrcGainSr; rfl

@[simp] theorem mrcGainSr_apply {Ω₀ : Type*} {N_r : ℕ} (h_sr : Fin N_r → Ω₀ → ℂ) (ω : Ω₀) :
    mrcGainSr h_sr ω = ∑ i : Fin N_r, linkGain (h_sr i) ω := by unfold mrcGainSr; rfl

theorem mrcGainSr_nonneg {Ω₀ : Type*} {N_r : ℕ} (h_sr : Fin N_r → Ω₀ → ℂ) (ω : Ω₀) :
    0 ≤ mrcGainSr h_sr ω :=
  Finset.sum_nonneg fun i _ ↦ linkGain_nonneg (h_sr i) ω

/-- Maximal-ratio combining (MRC) effective channel gain
$\mathfrak{g}_{sd} = \sum_{j = 1}^{N_d} |h_{sd,j}|^2$ on the $S \to D$ link. -/
noncomputable def mrcGainSd {Ω₀ : Type*} {N_d : ℕ} (h_sd : Fin N_d → Ω₀ → ℂ) (ω : Ω₀) : ℝ :=
  ∑ j : Fin N_d, linkGain (h_sd j) ω

theorem mrcGainSd_def {Ω₀ : Type*} {N_d : ℕ} :
    (mrcGainSd : (Fin N_d → Ω₀ → ℂ) → Ω₀ → ℝ) = fun h_sd ω ↦
      ∑ j : Fin N_d, linkGain (h_sd j) ω := by unfold mrcGainSd; rfl

@[simp] theorem mrcGainSd_apply {Ω₀ : Type*} {N_d : ℕ} (h_sd : Fin N_d → Ω₀ → ℂ) (ω : Ω₀) :
    mrcGainSd h_sd ω = ∑ j : Fin N_d, linkGain (h_sd j) ω := by unfold mrcGainSd; rfl

theorem mrcGainSd_nonneg {Ω₀ : Type*} {N_d : ℕ} (h_sd : Fin N_d → Ω₀ → ℂ) (ω : Ω₀) :
    0 ≤ mrcGainSd h_sd ω :=
  Finset.sum_nonneg fun j _ ↦ linkGain_nonneg (h_sd j) ω

/-- Maximal-ratio combining (MRC) effective channel gain
$\mathfrak{g}_{rd} = \sum_{k = 1}^{N_d} |h_{rd,k}|^2$ on the $R \to D$ link. -/
noncomputable def mrcGainRd {Ω₀ : Type*} {N_d : ℕ} (h_rd : Fin N_d → Ω₀ → ℂ) (ω : Ω₀) : ℝ :=
  ∑ k : Fin N_d, linkGain (h_rd k) ω

theorem mrcGainRd_def {Ω₀ : Type*} {N_d : ℕ} :
    (mrcGainRd : (Fin N_d → Ω₀ → ℂ) → Ω₀ → ℝ) = fun h_rd ω ↦
      ∑ k : Fin N_d, linkGain (h_rd k) ω := by unfold mrcGainRd; rfl

@[simp] theorem mrcGainRd_apply {Ω₀ : Type*} {N_d : ℕ} (h_rd : Fin N_d → Ω₀ → ℂ) (ω : Ω₀) :
    mrcGainRd h_rd ω = ∑ k : Fin N_d, linkGain (h_rd k) ω := by unfold mrcGainRd; rfl

theorem mrcGainRd_nonneg {Ω₀ : Type*} {N_d : ℕ} (h_rd : Fin N_d → Ω₀ → ℂ) (ω : Ω₀) :
    0 ≤ mrcGainRd h_rd ω :=
  Finset.sum_nonneg fun k _ ↦ linkGain_nonneg (h_rd k) ω

theorem scGainSr_le_mrcGainSr {Ω₀ : Type*} {N_r : ℕ} (hNr : 1 ≤ N_r) (h_sr : Fin N_r → Ω₀ → ℂ)
    (ω : Ω₀) : scGainSr hNr h_sr ω ≤ mrcGainSr h_sr ω :=
  Finset.sup'_le _ _ fun _ hi ↦ Finset.single_le_sum (fun j _ ↦ linkGain_nonneg (h_sr j) ω) hi

theorem scGainSd_le_mrcGainSd {Ω₀ : Type*} {N_d : ℕ} (hNd : 1 ≤ N_d) (h_sd : Fin N_d → Ω₀ → ℂ)
    (ω : Ω₀) : scGainSd hNd h_sd ω ≤ mrcGainSd h_sd ω :=
  Finset.sup'_le _ _ fun _ hj ↦ Finset.single_le_sum (fun l _ ↦ linkGain_nonneg (h_sd l) ω) hj

theorem scGainRd_le_mrcGainRd {Ω₀ : Type*} {N_d : ℕ} (hNd : 1 ≤ N_d) (h_rd : Fin N_d → Ω₀ → ℂ)
    (ω : Ω₀) : scGainRd hNd h_rd ω ≤ mrcGainRd h_rd ω :=
  Finset.sup'_le _ _ fun _ hk ↦ Finset.single_le_sum (fun l _ ↦ linkGain_nonneg (h_rd l) ω) hk

/-! ### Decoding SINR / SNR Formulas and Bottleneck Gains -/

/-- Decoding SINR for symbol $s_1$ in the first time slot: $a_1 \rho g / (a_2 \rho g + 1)$. -/
def sinrDecodeS1 (ρ a₁ a₂ g : ℝ) : ℝ := a₁ * ρ * g / (a₂ * ρ * g + 1)

theorem sinrDecodeS1_def :
    sinrDecodeS1 = fun ρ a₁ a₂ g ↦ a₁ * ρ * g / (a₂ * ρ * g + 1) := by unfold sinrDecodeS1; rfl

@[simp] theorem sinrDecodeS1_apply (ρ a₁ a₂ g : ℝ) :
    sinrDecodeS1 ρ a₁ a₂ g = a₁ * ρ * g / (a₂ * ρ * g + 1) := by unfold sinrDecodeS1; rfl

/-- Decoding SNR for symbol $s_2$ at the relay after SIC in the first time slot: $a_2 \rho g$. -/
def snrDecodeS2Relay (ρ a₂ g : ℝ) : ℝ := a₂ * ρ * g

theorem snrDecodeS2Relay_def : snrDecodeS2Relay = fun ρ a₂ g ↦ a₂ * ρ * g := by
  unfold snrDecodeS2Relay; rfl

@[simp] theorem snrDecodeS2Relay_apply (ρ a₂ g : ℝ) : snrDecodeS2Relay ρ a₂ g = a₂ * ρ * g := by
  unfold snrDecodeS2Relay; rfl

/-- Decoding SNR for symbol $s_2$ at the destination in the second time slot: $\rho g$. -/
def snrDecodeS2Dest (ρ g : ℝ) : ℝ := ρ * g

theorem snrDecodeS2Dest_def : snrDecodeS2Dest = fun ρ g ↦ ρ * g := by
  unfold snrDecodeS2Dest; rfl

@[simp] theorem snrDecodeS2Dest_apply (ρ g : ℝ) : snrDecodeS2Dest ρ g = ρ * g := by
  unfold snrDecodeS2Dest; rfl

theorem sinrDecodeS1_nonneg {ρ a₁ a₂ g : ℝ} (hρ : 0 ≤ ρ) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hg : 0 ≤ g) : 0 ≤ sinrDecodeS1 ρ a₁ a₂ g := by
  have hnn : 0 ≤ a₂ * ρ * g := mul_nonneg (mul_nonneg ha₂ hρ) hg
  exact div_nonneg (mul_nonneg (mul_nonneg ha₁ hρ) hg) (by linarith)

theorem sinrDecodeS1_mono_g {ρ a₁ a₂ g₁ g₂ : ℝ} (hρ : 0 ≤ ρ) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hg₁ : 0 ≤ g₁) (hg : g₁ ≤ g₂) :
    sinrDecodeS1 ρ a₁ a₂ g₁ ≤ sinrDecodeS1 ρ a₁ a₂ g₂ := by
  simp only [sinrDecodeS1_apply]
  have hnn1 : 0 ≤ a₂ * ρ * g₁ := mul_nonneg (mul_nonneg ha₂ hρ) hg₁
  have hnn2 : 0 ≤ a₂ * ρ * g₂ := mul_nonneg (mul_nonneg ha₂ hρ) (le_trans hg₁ hg)
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have hdiff : 0 ≤ a₁ * ρ * (g₂ - g₁) := mul_nonneg (mul_nonneg ha₁ hρ) (sub_nonneg.mpr hg)
  nlinarith

theorem one_add_sinrDecodeS1_eq {ρ a₁ a₂ g : ℝ} (ha : a₁ + a₂ = 1)
    (hd : a₂ * ρ * g + 1 ≠ 0) :
    1 + sinrDecodeS1 ρ a₁ a₂ g = (1 + ρ * g) / (1 + a₂ * ρ * g) := by
  simp only [sinrDecodeS1_apply]
  have hd' : 1 + a₂ * ρ * g ≠ 0 := by
    intro h
    apply hd
    linear_combination h
  rw [one_add_div hd, div_eq_div_iff hd hd']
  linear_combination (a₂ * ρ * g + 1) * (ρ * g * ha)

theorem le_sinrDecodeS1_iff {ρ a₁ a₂ g θ : ℝ} (hρ : 0 < ρ) (ha₂ : 0 ≤ a₂) (hg : 0 ≤ g)
    (ha : 0 < a₁ - a₂ * θ) :
    θ ≤ sinrDecodeS1 ρ a₁ a₂ g ↔ θ / (ρ * (a₁ - a₂ * θ)) ≤ g := by
  simp only [sinrDecodeS1_apply]
  have hnn : 0 ≤ a₂ * ρ * g := mul_nonneg (mul_nonneg ha₂ hρ.le) hg
  rw [le_div_iff₀ (by linarith), div_le_iff₀ (mul_pos hρ ha)]
  constructor <;> intro h <;> nlinarith

theorem not_le_sinrDecodeS1_of_le {ρ a₁ a₂ g θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) (ha₂ : 0 ≤ a₂)
    (hg : 0 ≤ g) (ha : a₁ ≤ a₂ * θ) :
    ¬ (θ ≤ sinrDecodeS1 ρ a₁ a₂ g) := by
  simp only [sinrDecodeS1_apply]
  have hnn : 0 ≤ a₂ * ρ * g := mul_nonneg (mul_nonneg ha₂ hρ.le) hg
  rw [le_div_iff₀ (by linarith)]
  have h1 : (a₁ - a₂ * θ) * (ρ * g) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha) (mul_nonneg hρ.le hg)
  nlinarith

theorem le_snrDecodeS2Relay_iff {ρ a₂ g θ : ℝ} (hρ : 0 < ρ) (ha₂ : 0 < a₂) :
    θ ≤ snrDecodeS2Relay ρ a₂ g ↔ θ / (a₂ * ρ) ≤ g := by
  simp only [snrDecodeS2Relay_apply, div_le_iff₀ (mul_pos ha₂ hρ)]
  constructor <;> intro h <;> linarith

theorem le_snrDecodeS2Dest_iff {ρ g θ : ℝ} (hρ : 0 < ρ) :
    θ ≤ snrDecodeS2Dest ρ g ↔ θ / ρ ≤ g := by
  simp only [snrDecodeS2Dest_apply, div_le_iff₀ hρ]
  constructor <;> intro h <;> linarith

/-- Bottleneck channel gain $X = \min[g_{sr}, g_{sd}]$ for symbol $s_1$ under SC. -/
noncomputable def scMinGain1 {Ω₀ : Type*} {N_r N_d : ℕ} (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d)
    (h_sr : Fin N_r → Ω₀ → ℂ) (h_sd : Fin N_d → Ω₀ → ℂ) (ω : Ω₀) : ℝ :=
  min (scGainSr hNr h_sr ω) (scGainSd hNd h_sd ω)

theorem scMinGain1_def {Ω₀ : Type*} {N_r N_d : ℕ} (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d) :
    (scMinGain1 hNr hNd : (Fin N_r → Ω₀ → ℂ) → (Fin N_d → Ω₀ → ℂ) → Ω₀ → ℝ) =
      fun h_sr h_sd ω ↦ min (scGainSr hNr h_sr ω) (scGainSd hNd h_sd ω) := by
  unfold scMinGain1; rfl

@[simp] theorem scMinGain1_apply {Ω₀ : Type*} {N_r N_d : ℕ} (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d)
    (h_sr : Fin N_r → Ω₀ → ℂ) (h_sd : Fin N_d → Ω₀ → ℂ) (ω : Ω₀) :
    scMinGain1 hNr hNd h_sr h_sd ω = min (scGainSr hNr h_sr ω) (scGainSd hNd h_sd ω) := by
  unfold scMinGain1; rfl

theorem scMinGain1_nonneg {Ω₀ : Type*} {N_r N_d : ℕ} (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d)
    (h_sr : Fin N_r → Ω₀ → ℂ) (h_sd : Fin N_d → Ω₀ → ℂ) (ω : Ω₀) :
    0 ≤ scMinGain1 hNr hNd h_sr h_sd ω :=
  le_min (scGainSr_nonneg hNr h_sr ω) (scGainSd_nonneg hNd h_sd ω)

/-- Bottleneck channel gain $Y = \min[g_{sr} a_2, g_{rd}]$ for symbol $s_2$ under SC. -/
noncomputable def scMinGain2 {Ω₀ : Type*} {N_r N_d : ℕ} (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d) (a₂ : ℝ)
    (h_sr : Fin N_r → Ω₀ → ℂ) (h_rd : Fin N_d → Ω₀ → ℂ) (ω : Ω₀) : ℝ :=
  min (scGainSr hNr h_sr ω * a₂) (scGainRd hNd h_rd ω)

theorem scMinGain2_def {Ω₀ : Type*} {N_r N_d : ℕ} (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d) :
    (scMinGain2 hNr hNd : ℝ → (Fin N_r → Ω₀ → ℂ) → (Fin N_d → Ω₀ → ℂ) → Ω₀ → ℝ) =
      fun a₂ h_sr h_rd ω ↦ min (scGainSr hNr h_sr ω * a₂) (scGainRd hNd h_rd ω) := by
  unfold scMinGain2; rfl

@[simp] theorem scMinGain2_apply {Ω₀ : Type*} {N_r N_d : ℕ} (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d)
    (a₂ : ℝ) (h_sr : Fin N_r → Ω₀ → ℂ) (h_rd : Fin N_d → Ω₀ → ℂ) (ω : Ω₀) :
    scMinGain2 hNr hNd a₂ h_sr h_rd ω = min (scGainSr hNr h_sr ω * a₂) (scGainRd hNd h_rd ω) := by
  unfold scMinGain2; rfl

theorem scMinGain2_nonneg {Ω₀ : Type*} {N_r N_d : ℕ} (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d) {a₂ : ℝ}
    (ha₂ : 0 ≤ a₂) (h_sr : Fin N_r → Ω₀ → ℂ) (h_rd : Fin N_d → Ω₀ → ℂ) (ω : Ω₀) :
    0 ≤ scMinGain2 hNr hNd a₂ h_sr h_rd ω :=
  le_min (mul_nonneg (scGainSr_nonneg hNr h_sr ω) ha₂) (scGainRd_nonneg hNd h_rd ω)

/-- Equivalent channel gain $W = \min\{g_{sr}, g_{sd} + g_{rd}\}$ for CRS-OMA with SC. -/
noncomputable def scOmaGain {Ω₀ : Type*} {N_r N_d : ℕ} (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d)
    (h_sr : Fin N_r → Ω₀ → ℂ) (h_sd h_rd : Fin N_d → Ω₀ → ℂ) (ω : Ω₀) : ℝ :=
  min (scGainSr hNr h_sr ω) (scGainSd hNd h_sd ω + scGainRd hNd h_rd ω)

theorem scOmaGain_def {Ω₀ : Type*} {N_r N_d : ℕ} (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d) :
    (scOmaGain hNr hNd :
      (Fin N_r → Ω₀ → ℂ) → (Fin N_d → Ω₀ → ℂ) → (Fin N_d → Ω₀ → ℂ) → Ω₀ → ℝ) =
      fun h_sr h_sd h_rd ω ↦
        min (scGainSr hNr h_sr ω) (scGainSd hNd h_sd ω + scGainRd hNd h_rd ω) := by
  unfold scOmaGain; rfl

@[simp] theorem scOmaGain_apply {Ω₀ : Type*} {N_r N_d : ℕ} (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d)
    (h_sr : Fin N_r → Ω₀ → ℂ) (h_sd h_rd : Fin N_d → Ω₀ → ℂ) (ω : Ω₀) :
    scOmaGain hNr hNd h_sr h_sd h_rd ω =
      min (scGainSr hNr h_sr ω) (scGainSd hNd h_sd ω + scGainRd hNd h_rd ω) := by
  unfold scOmaGain; rfl

theorem scOmaGain_nonneg {Ω₀ : Type*} {N_r N_d : ℕ} (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d)
    (h_sr : Fin N_r → Ω₀ → ℂ) (h_sd h_rd : Fin N_d → Ω₀ → ℂ) (ω : Ω₀) :
    0 ≤ scOmaGain hNr hNd h_sr h_sd h_rd ω :=
  le_min (scGainSr_nonneg hNr h_sr ω)
    (add_nonneg (scGainSd_nonneg hNd h_sd ω) (scGainRd_nonneg hNd h_rd ω))

/-- Bottleneck channel gain $\mathcal{X} = \min\{\mathfrak{g}_{sr}, \mathfrak{g}_{sd}\}$
for symbol $s_1$ under MRC. -/
noncomputable def mrcMinGain1 {Ω₀ : Type*} {N_r N_d : ℕ}
    (h_sr : Fin N_r → Ω₀ → ℂ) (h_sd : Fin N_d → Ω₀ → ℂ) (ω : Ω₀) : ℝ :=
  min (mrcGainSr h_sr ω) (mrcGainSd h_sd ω)

theorem mrcMinGain1_def {Ω₀ : Type*} {N_r N_d : ℕ} :
    (mrcMinGain1 : (Fin N_r → Ω₀ → ℂ) → (Fin N_d → Ω₀ → ℂ) → Ω₀ → ℝ) = fun h_sr h_sd ω ↦
      min (mrcGainSr h_sr ω) (mrcGainSd h_sd ω) := by unfold mrcMinGain1; rfl

@[simp] theorem mrcMinGain1_apply {Ω₀ : Type*} {N_r N_d : ℕ}
    (h_sr : Fin N_r → Ω₀ → ℂ) (h_sd : Fin N_d → Ω₀ → ℂ) (ω : Ω₀) :
    mrcMinGain1 h_sr h_sd ω = min (mrcGainSr h_sr ω) (mrcGainSd h_sd ω) := by
  unfold mrcMinGain1; rfl

theorem mrcMinGain1_nonneg {Ω₀ : Type*} {N_r N_d : ℕ}
    (h_sr : Fin N_r → Ω₀ → ℂ) (h_sd : Fin N_d → Ω₀ → ℂ) (ω : Ω₀) :
    0 ≤ mrcMinGain1 h_sr h_sd ω :=
  le_min (mrcGainSr_nonneg h_sr ω) (mrcGainSd_nonneg h_sd ω)

/-- Bottleneck channel gain $\mathcal{Y} = \min\{\mathfrak{g}_{sr} a_2, \mathfrak{g}_{rd}\}$
for symbol $s_2$ under MRC. -/
noncomputable def mrcMinGain2 {Ω₀ : Type*} {N_r N_d : ℕ} (a₂ : ℝ)
    (h_sr : Fin N_r → Ω₀ → ℂ) (h_rd : Fin N_d → Ω₀ → ℂ) (ω : Ω₀) : ℝ :=
  min (mrcGainSr h_sr ω * a₂) (mrcGainRd h_rd ω)

theorem mrcMinGain2_def {Ω₀ : Type*} {N_r N_d : ℕ} :
    (mrcMinGain2 : ℝ → (Fin N_r → Ω₀ → ℂ) → (Fin N_d → Ω₀ → ℂ) → Ω₀ → ℝ) =
      fun a₂ h_sr h_rd ω ↦ min (mrcGainSr h_sr ω * a₂) (mrcGainRd h_rd ω) := by
  unfold mrcMinGain2; rfl

@[simp] theorem mrcMinGain2_apply {Ω₀ : Type*} {N_r N_d : ℕ} (a₂ : ℝ)
    (h_sr : Fin N_r → Ω₀ → ℂ) (h_rd : Fin N_d → Ω₀ → ℂ) (ω : Ω₀) :
    mrcMinGain2 a₂ h_sr h_rd ω = min (mrcGainSr h_sr ω * a₂) (mrcGainRd h_rd ω) := by
  unfold mrcMinGain2; rfl

theorem mrcMinGain2_nonneg {Ω₀ : Type*} {N_r N_d : ℕ} {a₂ : ℝ} (ha₂ : 0 ≤ a₂)
    (h_sr : Fin N_r → Ω₀ → ℂ) (h_rd : Fin N_d → Ω₀ → ℂ) (ω : Ω₀) :
    0 ≤ mrcMinGain2 a₂ h_sr h_rd ω :=
  le_min (mul_nonneg (mrcGainSr_nonneg h_sr ω) ha₂) (mrcGainRd_nonneg h_rd ω)

/-- Equivalent channel gain
$\mathcal{W} = \min\{\mathfrak{g}_{sr}, \mathfrak{g}_{sd} + \mathfrak{g}_{rd}\}$
for CRS-OMA with MRC. -/
noncomputable def mrcOmaGain {Ω₀ : Type*} {N_r N_d : ℕ}
    (h_sr : Fin N_r → Ω₀ → ℂ) (h_sd h_rd : Fin N_d → Ω₀ → ℂ) (ω : Ω₀) : ℝ :=
  min (mrcGainSr h_sr ω) (mrcGainSd h_sd ω + mrcGainRd h_rd ω)

theorem mrcOmaGain_def {Ω₀ : Type*} {N_r N_d : ℕ} :
    (mrcOmaGain : (Fin N_r → Ω₀ → ℂ) → (Fin N_d → Ω₀ → ℂ) → (Fin N_d → Ω₀ → ℂ) → Ω₀ → ℝ) =
      fun h_sr h_sd h_rd ω ↦
        min (mrcGainSr h_sr ω) (mrcGainSd h_sd ω + mrcGainRd h_rd ω) := by
  unfold mrcOmaGain; rfl

@[simp] theorem mrcOmaGain_apply {Ω₀ : Type*} {N_r N_d : ℕ}
    (h_sr : Fin N_r → Ω₀ → ℂ) (h_sd h_rd : Fin N_d → Ω₀ → ℂ) (ω : Ω₀) :
    mrcOmaGain h_sr h_sd h_rd ω =
      min (mrcGainSr h_sr ω) (mrcGainSd h_sd ω + mrcGainRd h_rd ω) := by
  unfold mrcOmaGain; rfl

theorem mrcOmaGain_nonneg {Ω₀ : Type*} {N_r N_d : ℕ}
    (h_sr : Fin N_r → Ω₀ → ℂ) (h_sd h_rd : Fin N_d → Ω₀ → ℂ) (ω : Ω₀) :
    0 ≤ mrcOmaGain h_sr h_sd h_rd ω :=
  le_min (mrcGainSr_nonneg h_sr ω)
    (add_nonneg (mrcGainSd_nonneg h_sd ω) (mrcGainRd_nonneg h_rd ω))

theorem scMinGain1_le_mrcMinGain1 {Ω₀ : Type*} {N_r N_d : ℕ} (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d)
    (h_sr : Fin N_r → Ω₀ → ℂ) (h_sd : Fin N_d → Ω₀ → ℂ) (ω : Ω₀) :
    scMinGain1 hNr hNd h_sr h_sd ω ≤ mrcMinGain1 h_sr h_sd ω :=
  min_le_min (scGainSr_le_mrcGainSr hNr h_sr ω) (scGainSd_le_mrcGainSd hNd h_sd ω)

theorem scMinGain2_le_mrcMinGain2 {Ω₀ : Type*} {N_r N_d : ℕ} (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d)
    {a₂ : ℝ} (ha₂ : 0 ≤ a₂) (h_sr : Fin N_r → Ω₀ → ℂ) (h_rd : Fin N_d → Ω₀ → ℂ) (ω : Ω₀) :
    scMinGain2 hNr hNd a₂ h_sr h_rd ω ≤ mrcMinGain2 a₂ h_sr h_rd ω :=
  min_le_min (mul_le_mul_of_nonneg_right (scGainSr_le_mrcGainSr hNr h_sr ω) ha₂)
    (scGainRd_le_mrcGainRd hNd h_rd ω)

theorem scOmaGain_le_mrcOmaGain {Ω₀ : Type*} {N_r N_d : ℕ} (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d)
    (h_sr : Fin N_r → Ω₀ → ℂ) (h_sd h_rd : Fin N_d → Ω₀ → ℂ) (ω : Ω₀) :
    scOmaGain hNr hNd h_sr h_sd h_rd ω ≤ mrcOmaGain h_sr h_sd h_rd ω :=
  min_le_min (scGainSr_le_mrcGainSr hNr h_sr ω)
    (add_le_add (scGainSd_le_mrcGainSd hNd h_sd ω) (scGainRd_le_mrcGainRd hNd h_rd ω))

/-! ### Ergodic Rates and Survival-Function Integral Representations -/

/-- Ergodic rate $\bar{C}_{s_1,\mathrm{SC}}$ for symbol $s_1$ under SC. -/
noncomputable def ergodicRateS1SC {Ω₀ : Type*} [MeasurableSpace Ω₀] {N_r N_d : ℕ}
    (P : Measure Ω₀) (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d) (ρ a₁ a₂ : ℝ)
    (h_sr : Fin N_r → Ω₀ → ℂ) (h_sd : Fin N_d → Ω₀ → ℂ) : ℝ :=
  ∫ ω, (1 / 2 : ℝ) * min
    (Real.logb 2 (1 + sinrDecodeS1 ρ a₁ a₂ (scGainSd hNd h_sd ω)))
    (Real.logb 2 (1 + sinrDecodeS1 ρ a₁ a₂ (scGainSr hNr h_sr ω))) ∂P

theorem ergodicRateS1SC_def {Ω₀ : Type*} [MeasurableSpace Ω₀] {N_r N_d : ℕ} :
    (ergodicRateS1SC : Measure Ω₀ → 1 ≤ N_r → 1 ≤ N_d → ℝ → ℝ → ℝ →
      (Fin N_r → Ω₀ → ℂ) → (Fin N_d → Ω₀ → ℂ) → ℝ) =
      fun P hNr hNd ρ a₁ a₂ h_sr h_sd ↦
        ∫ ω, (1 / 2 : ℝ) * min
          (Real.logb 2 (1 + sinrDecodeS1 ρ a₁ a₂ (scGainSd hNd h_sd ω)))
          (Real.logb 2 (1 + sinrDecodeS1 ρ a₁ a₂ (scGainSr hNr h_sr ω))) ∂P := by
  unfold ergodicRateS1SC; rfl

@[simp] theorem ergodicRateS1SC_apply {Ω₀ : Type*} [MeasurableSpace Ω₀] {N_r N_d : ℕ}
    (P : Measure Ω₀) (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d) (ρ a₁ a₂ : ℝ)
    (h_sr : Fin N_r → Ω₀ → ℂ) (h_sd : Fin N_d → Ω₀ → ℂ) :
    ergodicRateS1SC P hNr hNd ρ a₁ a₂ h_sr h_sd =
      ∫ ω, (1 / 2 : ℝ) * min
        (Real.logb 2 (1 + sinrDecodeS1 ρ a₁ a₂ (scGainSd hNd h_sd ω)))
        (Real.logb 2 (1 + sinrDecodeS1 ρ a₁ a₂ (scGainSr hNr h_sr ω))) ∂P := by
  unfold ergodicRateS1SC; rfl

/-- Ergodic rate $\bar{C}_{s_2,\mathrm{SC}}$ for symbol $s_2$ under SC. -/
noncomputable def ergodicRateS2SC {Ω₀ : Type*} [MeasurableSpace Ω₀] {N_r N_d : ℕ}
    (P : Measure Ω₀) (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d) (ρ a₂ : ℝ)
    (h_sr : Fin N_r → Ω₀ → ℂ) (h_rd : Fin N_d → Ω₀ → ℂ) : ℝ :=
  ∫ ω, (1 / 2 : ℝ) * min
    (Real.logb 2 (1 + snrDecodeS2Relay ρ a₂ (scGainSr hNr h_sr ω)))
    (Real.logb 2 (1 + snrDecodeS2Dest ρ (scGainRd hNd h_rd ω))) ∂P

theorem ergodicRateS2SC_def {Ω₀ : Type*} [MeasurableSpace Ω₀] {N_r N_d : ℕ} :
    (ergodicRateS2SC : Measure Ω₀ → 1 ≤ N_r → 1 ≤ N_d → ℝ → ℝ →
      (Fin N_r → Ω₀ → ℂ) → (Fin N_d → Ω₀ → ℂ) → ℝ) =
      fun P hNr hNd ρ a₂ h_sr h_rd ↦
        ∫ ω, (1 / 2 : ℝ) * min
          (Real.logb 2 (1 + snrDecodeS2Relay ρ a₂ (scGainSr hNr h_sr ω)))
          (Real.logb 2 (1 + snrDecodeS2Dest ρ (scGainRd hNd h_rd ω))) ∂P := by
  unfold ergodicRateS2SC; rfl

@[simp] theorem ergodicRateS2SC_apply {Ω₀ : Type*} [MeasurableSpace Ω₀] {N_r N_d : ℕ}
    (P : Measure Ω₀) (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d) (ρ a₂ : ℝ)
    (h_sr : Fin N_r → Ω₀ → ℂ) (h_rd : Fin N_d → Ω₀ → ℂ) :
    ergodicRateS2SC P hNr hNd ρ a₂ h_sr h_rd =
      ∫ ω, (1 / 2 : ℝ) * min
        (Real.logb 2 (1 + snrDecodeS2Relay ρ a₂ (scGainSr hNr h_sr ω)))
        (Real.logb 2 (1 + snrDecodeS2Dest ρ (scGainRd hNd h_rd ω))) ∂P := by
  unfold ergodicRateS2SC; rfl

/-- Total ergodic sum rate
$\bar{C}_{\mathrm{SC}} = \bar{C}_{s_1,\mathrm{SC}} + \bar{C}_{s_2,\mathrm{SC}}$
for CRS-NOMA with SC. -/
noncomputable def ergodicRateSC {Ω₀ : Type*} [MeasurableSpace Ω₀] {N_r N_d : ℕ}
    (P : Measure Ω₀) (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d) (ρ a₁ a₂ : ℝ)
    (h_sr : Fin N_r → Ω₀ → ℂ) (h_sd h_rd : Fin N_d → Ω₀ → ℂ) : ℝ :=
  ergodicRateS1SC P hNr hNd ρ a₁ a₂ h_sr h_sd + ergodicRateS2SC P hNr hNd ρ a₂ h_sr h_rd

theorem ergodicRateSC_def {Ω₀ : Type*} [MeasurableSpace Ω₀] {N_r N_d : ℕ} :
    (ergodicRateSC : Measure Ω₀ → 1 ≤ N_r → 1 ≤ N_d → ℝ → ℝ → ℝ →
      (Fin N_r → Ω₀ → ℂ) → (Fin N_d → Ω₀ → ℂ) → (Fin N_d → Ω₀ → ℂ) → ℝ) =
      fun P hNr hNd ρ a₁ a₂ h_sr h_sd h_rd ↦
        ergodicRateS1SC P hNr hNd ρ a₁ a₂ h_sr h_sd +
          ergodicRateS2SC P hNr hNd ρ a₂ h_sr h_rd := by
  unfold ergodicRateSC; rfl

@[simp] theorem ergodicRateSC_apply {Ω₀ : Type*} [MeasurableSpace Ω₀] {N_r N_d : ℕ}
    (P : Measure Ω₀) (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d) (ρ a₁ a₂ : ℝ)
    (h_sr : Fin N_r → Ω₀ → ℂ) (h_sd h_rd : Fin N_d → Ω₀ → ℂ) :
    ergodicRateSC P hNr hNd ρ a₁ a₂ h_sr h_sd h_rd =
      ergodicRateS1SC P hNr hNd ρ a₁ a₂ h_sr h_sd +
        ergodicRateS2SC P hNr hNd ρ a₂ h_sr h_rd := by
  unfold ergodicRateSC; rfl

/-- Ergodic rate $\bar{C}_{\mathrm{SC-OMA}} = \frac{1}{2} \mathbb{E}[\log_2(1 + W \rho)]$
for CRS-OMA with SC. -/
noncomputable def ergodicRateSCOMA {Ω₀ : Type*} [MeasurableSpace Ω₀] {N_r N_d : ℕ}
    (P : Measure Ω₀) (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d) (ρ : ℝ)
    (h_sr : Fin N_r → Ω₀ → ℂ) (h_sd h_rd : Fin N_d → Ω₀ → ℂ) : ℝ :=
  ∫ ω, (1 / 2 : ℝ) * Real.logb 2 (1 + scOmaGain hNr hNd h_sr h_sd h_rd ω * ρ) ∂P

theorem ergodicRateSCOMA_def {Ω₀ : Type*} [MeasurableSpace Ω₀] {N_r N_d : ℕ} :
    (ergodicRateSCOMA : Measure Ω₀ → 1 ≤ N_r → 1 ≤ N_d → ℝ →
      (Fin N_r → Ω₀ → ℂ) → (Fin N_d → Ω₀ → ℂ) → (Fin N_d → Ω₀ → ℂ) → ℝ) =
      fun P hNr hNd ρ h_sr h_sd h_rd ↦
        ∫ ω, (1 / 2 : ℝ) * Real.logb 2 (1 + scOmaGain hNr hNd h_sr h_sd h_rd ω * ρ) ∂P := by
  unfold ergodicRateSCOMA; rfl

@[simp] theorem ergodicRateSCOMA_apply {Ω₀ : Type*} [MeasurableSpace Ω₀] {N_r N_d : ℕ}
    (P : Measure Ω₀) (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d) (ρ : ℝ)
    (h_sr : Fin N_r → Ω₀ → ℂ) (h_sd h_rd : Fin N_d → Ω₀ → ℂ) :
    ergodicRateSCOMA P hNr hNd ρ h_sr h_sd h_rd =
      ∫ ω, (1 / 2 : ℝ) * Real.logb 2 (1 + scOmaGain hNr hNd h_sr h_sd h_rd ω * ρ) ∂P := by
  unfold ergodicRateSCOMA; rfl

/-- Ergodic rate $\bar{C}_{s_1,\mathrm{MRC}}$ for symbol $s_1$ under MRC. -/
noncomputable def ergodicRateS1MRC {Ω₀ : Type*} [MeasurableSpace Ω₀] {N_r N_d : ℕ}
    (P : Measure Ω₀) (ρ a₁ a₂ : ℝ)
    (h_sr : Fin N_r → Ω₀ → ℂ) (h_sd : Fin N_d → Ω₀ → ℂ) : ℝ :=
  ∫ ω, (1 / 2 : ℝ) * min
    (Real.logb 2 (1 + sinrDecodeS1 ρ a₁ a₂ (mrcGainSd h_sd ω)))
    (Real.logb 2 (1 + sinrDecodeS1 ρ a₁ a₂ (mrcGainSr h_sr ω))) ∂P

theorem ergodicRateS1MRC_def {Ω₀ : Type*} [MeasurableSpace Ω₀] {N_r N_d : ℕ} :
    (ergodicRateS1MRC : Measure Ω₀ → ℝ → ℝ → ℝ →
      (Fin N_r → Ω₀ → ℂ) → (Fin N_d → Ω₀ → ℂ) → ℝ) =
      fun P ρ a₁ a₂ h_sr h_sd ↦
        ∫ ω, (1 / 2 : ℝ) * min
          (Real.logb 2 (1 + sinrDecodeS1 ρ a₁ a₂ (mrcGainSd h_sd ω)))
          (Real.logb 2 (1 + sinrDecodeS1 ρ a₁ a₂ (mrcGainSr h_sr ω))) ∂P := by
  unfold ergodicRateS1MRC; rfl

@[simp] theorem ergodicRateS1MRC_apply {Ω₀ : Type*} [MeasurableSpace Ω₀] {N_r N_d : ℕ}
    (P : Measure Ω₀) (ρ a₁ a₂ : ℝ)
    (h_sr : Fin N_r → Ω₀ → ℂ) (h_sd : Fin N_d → Ω₀ → ℂ) :
    ergodicRateS1MRC P ρ a₁ a₂ h_sr h_sd =
      ∫ ω, (1 / 2 : ℝ) * min
        (Real.logb 2 (1 + sinrDecodeS1 ρ a₁ a₂ (mrcGainSd h_sd ω)))
        (Real.logb 2 (1 + sinrDecodeS1 ρ a₁ a₂ (mrcGainSr h_sr ω))) ∂P := by
  unfold ergodicRateS1MRC; rfl

/-- Ergodic rate $\bar{C}_{s_2,\mathrm{MRC}}$ for symbol $s_2$ under MRC. -/
noncomputable def ergodicRateS2MRC {Ω₀ : Type*} [MeasurableSpace Ω₀] {N_r N_d : ℕ}
    (P : Measure Ω₀) (ρ a₂ : ℝ)
    (h_sr : Fin N_r → Ω₀ → ℂ) (h_rd : Fin N_d → Ω₀ → ℂ) : ℝ :=
  ∫ ω, (1 / 2 : ℝ) * min
    (Real.logb 2 (1 + snrDecodeS2Relay ρ a₂ (mrcGainSr h_sr ω)))
    (Real.logb 2 (1 + snrDecodeS2Dest ρ (mrcGainRd h_rd ω))) ∂P

theorem ergodicRateS2MRC_def {Ω₀ : Type*} [MeasurableSpace Ω₀] {N_r N_d : ℕ} :
    (ergodicRateS2MRC : Measure Ω₀ → ℝ → ℝ →
      (Fin N_r → Ω₀ → ℂ) → (Fin N_d → Ω₀ → ℂ) → ℝ) =
      fun P ρ a₂ h_sr h_rd ↦
        ∫ ω, (1 / 2 : ℝ) * min
          (Real.logb 2 (1 + snrDecodeS2Relay ρ a₂ (mrcGainSr h_sr ω)))
          (Real.logb 2 (1 + snrDecodeS2Dest ρ (mrcGainRd h_rd ω))) ∂P := by
  unfold ergodicRateS2MRC; rfl

@[simp] theorem ergodicRateS2MRC_apply {Ω₀ : Type*} [MeasurableSpace Ω₀] {N_r N_d : ℕ}
    (P : Measure Ω₀) (ρ a₂ : ℝ)
    (h_sr : Fin N_r → Ω₀ → ℂ) (h_rd : Fin N_d → Ω₀ → ℂ) :
    ergodicRateS2MRC P ρ a₂ h_sr h_rd =
      ∫ ω, (1 / 2 : ℝ) * min
        (Real.logb 2 (1 + snrDecodeS2Relay ρ a₂ (mrcGainSr h_sr ω)))
        (Real.logb 2 (1 + snrDecodeS2Dest ρ (mrcGainRd h_rd ω))) ∂P := by
  unfold ergodicRateS2MRC; rfl

/-- Total ergodic sum rate
$\bar{C}_{\mathrm{MRC}} = \bar{C}_{s_1,\mathrm{MRC}} + \bar{C}_{s_2,\mathrm{MRC}}$
for CRS-NOMA with MRC. -/
noncomputable def ergodicRateMRC {Ω₀ : Type*} [MeasurableSpace Ω₀] {N_r N_d : ℕ}
    (P : Measure Ω₀) (ρ a₁ a₂ : ℝ)
    (h_sr : Fin N_r → Ω₀ → ℂ) (h_sd h_rd : Fin N_d → Ω₀ → ℂ) : ℝ :=
  ergodicRateS1MRC P ρ a₁ a₂ h_sr h_sd + ergodicRateS2MRC P ρ a₂ h_sr h_rd

theorem ergodicRateMRC_def {Ω₀ : Type*} [MeasurableSpace Ω₀] {N_r N_d : ℕ} :
    (ergodicRateMRC : Measure Ω₀ → ℝ → ℝ → ℝ →
      (Fin N_r → Ω₀ → ℂ) → (Fin N_d → Ω₀ → ℂ) → (Fin N_d → Ω₀ → ℂ) → ℝ) =
      fun P ρ a₁ a₂ h_sr h_sd h_rd ↦
        ergodicRateS1MRC P ρ a₁ a₂ h_sr h_sd + ergodicRateS2MRC P ρ a₂ h_sr h_rd := by
  unfold ergodicRateMRC; rfl

@[simp] theorem ergodicRateMRC_apply {Ω₀ : Type*} [MeasurableSpace Ω₀] {N_r N_d : ℕ}
    (P : Measure Ω₀) (ρ a₁ a₂ : ℝ)
    (h_sr : Fin N_r → Ω₀ → ℂ) (h_sd h_rd : Fin N_d → Ω₀ → ℂ) :
    ergodicRateMRC P ρ a₁ a₂ h_sr h_sd h_rd =
      ergodicRateS1MRC P ρ a₁ a₂ h_sr h_sd + ergodicRateS2MRC P ρ a₂ h_sr h_rd := by
  unfold ergodicRateMRC; rfl

/-- Ergodic rate $\bar{C}_{\mathrm{MRC-OMA}} = \frac{1}{2} \mathbb{E}[\log_2(1 + \mathcal{W} \rho)]$
for CRS-OMA with MRC. -/
noncomputable def ergodicRateMRCOMA {Ω₀ : Type*} [MeasurableSpace Ω₀] {N_r N_d : ℕ}
    (P : Measure Ω₀) (ρ : ℝ)
    (h_sr : Fin N_r → Ω₀ → ℂ) (h_sd h_rd : Fin N_d → Ω₀ → ℂ) : ℝ :=
  ∫ ω, (1 / 2 : ℝ) * Real.logb 2 (1 + mrcOmaGain h_sr h_sd h_rd ω * ρ) ∂P

theorem ergodicRateMRCOMA_def {Ω₀ : Type*} [MeasurableSpace Ω₀] {N_r N_d : ℕ} :
    (ergodicRateMRCOMA : Measure Ω₀ → ℝ →
      (Fin N_r → Ω₀ → ℂ) → (Fin N_d → Ω₀ → ℂ) → (Fin N_d → Ω₀ → ℂ) → ℝ) =
      fun P ρ h_sr h_sd h_rd ↦
        ∫ ω, (1 / 2 : ℝ) * Real.logb 2 (1 + mrcOmaGain h_sr h_sd h_rd ω * ρ) ∂P := by
  unfold ergodicRateMRCOMA; rfl

@[simp] theorem ergodicRateMRCOMA_apply {Ω₀ : Type*} [MeasurableSpace Ω₀] {N_r N_d : ℕ}
    (P : Measure Ω₀) (ρ : ℝ)
    (h_sr : Fin N_r → Ω₀ → ℂ) (h_sd h_rd : Fin N_d → Ω₀ → ℂ) :
    ergodicRateMRCOMA P ρ h_sr h_sd h_rd =
      ∫ ω, (1 / 2 : ℝ) * Real.logb 2 (1 + mrcOmaGain h_sr h_sd h_rd ω * ρ) ∂P := by
  unfold ergodicRateMRCOMA; rfl

private theorem min_logb_one_add_sinr_eq {ρ a₁ a₂ g₁ g₂ : ℝ} (hρ : 0 ≤ ρ) (ha₁ : 0 ≤ a₁)
    (ha₂ : 0 ≤ a₂) (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂) :
    min (Real.logb 2 (1 + sinrDecodeS1 ρ a₁ a₂ g₂))
        (Real.logb 2 (1 + sinrDecodeS1 ρ a₁ a₂ g₁)) =
      Real.logb 2 (1 + sinrDecodeS1 ρ a₁ a₂ (min g₁ g₂)) := by
  have hb : (1 : ℝ) < 2 := by norm_num
  have hpos1 : 0 < 1 + sinrDecodeS1 ρ a₁ a₂ g₁ :=
    add_pos_of_pos_of_nonneg zero_lt_one (sinrDecodeS1_nonneg hρ ha₁ ha₂ hg₁)
  have hpos2 : 0 < 1 + sinrDecodeS1 ρ a₁ a₂ g₂ :=
    add_pos_of_pos_of_nonneg zero_lt_one (sinrDecodeS1_nonneg hρ ha₁ ha₂ hg₂)
  rcases le_total g₁ g₂ with hle | hle
  · have hsinr := sinrDecodeS1_mono_g hρ ha₁ ha₂ hg₁ hle
    rw [min_eq_right (Real.logb_le_logb_of_le hb hpos1 (by linarith)), min_eq_left hle]
  · have hsinr := sinrDecodeS1_mono_g hρ ha₁ ha₂ hg₂ hle
    rw [min_eq_left (Real.logb_le_logb_of_le hb hpos2 (by linarith)), min_eq_right hle]

private theorem min_logb_one_add_snrS2_eq {ρ a₂ g_sr g_rd : ℝ} (hρ : 0 ≤ ρ)
    (h1 : 0 ≤ snrDecodeS2Relay ρ a₂ g_sr) (h2 : 0 ≤ snrDecodeS2Dest ρ g_rd) :
    min (Real.logb 2 (1 + snrDecodeS2Relay ρ a₂ g_sr))
        (Real.logb 2 (1 + snrDecodeS2Dest ρ g_rd)) =
      Real.logb 2 (1 + ρ * min (g_sr * a₂) g_rd) := by
  have hb : (1 : ℝ) < 2 := by norm_num
  have hpos1 : 0 < 1 + snrDecodeS2Relay ρ a₂ g_sr := by linarith
  have hpos2 : 0 < 1 + snrDecodeS2Dest ρ g_rd := by linarith
  have hmul_min : ρ * min (g_sr * a₂) g_rd =
      min (snrDecodeS2Relay ρ a₂ g_sr) (snrDecodeS2Dest ρ g_rd) := by
    simp only [snrDecodeS2Relay_apply, snrDecodeS2Dest_apply]
    rw [mul_min_of_nonneg _ _ hρ]
    ring_nf
  rcases le_total (snrDecodeS2Relay ρ a₂ g_sr) (snrDecodeS2Dest ρ g_rd) with hle | hle
  · rw [min_eq_left (Real.logb_le_logb_of_le hb hpos1 (by linarith)), hmul_min, min_eq_left hle]
  · rw [min_eq_right (Real.logb_le_logb_of_le hb hpos2 (by linarith)), hmul_min, min_eq_right hle]

/-- Bottleneck form of $\bar{C}_{s_1,\mathrm{SC}}$ (first equality in Eq. (1)). -/
theorem ergodicRateS1SC_eq_expectation_min {Ω₀ : Type*} [MeasurableSpace Ω₀] {N_r N_d : ℕ}
    (P : Measure Ω₀) (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d) {ρ a₁ a₂ : ℝ}
    (hρ : 0 ≤ ρ) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (h_sr : Fin N_r → Ω₀ → ℂ) (h_sd : Fin N_d → Ω₀ → ℂ) :
    ergodicRateS1SC P hNr hNd ρ a₁ a₂ h_sr h_sd =
      (1 / 2 : ℝ) * ∫ ω, Real.logb 2
        (1 + sinrDecodeS1 ρ a₁ a₂ (scMinGain1 hNr hNd h_sr h_sd ω)) ∂P := by
  rw [ergodicRateS1SC_apply, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [min_logb_one_add_sinr_eq hρ ha₁ ha₂
    (scGainSr_nonneg hNr h_sr ω) (scGainSd_nonneg hNd h_sd ω), scMinGain1_apply]

/-- Difference-of-logarithms form of $\bar{C}_{s_1,\mathrm{SC}}$ when $a_1 + a_2 = 1$
(third equality in Eq. (1)). -/
theorem ergodicRateS1SC_eq_expectation_sub {Ω₀ : Type*} [MeasurableSpace Ω₀] {N_r N_d : ℕ}
    (P : Measure Ω₀) (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d) {ρ a₁ a₂ : ℝ}
    (hρ : 0 ≤ ρ) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha : a₁ + a₂ = 1)
    (h_sr : Fin N_r → Ω₀ → ℂ) (h_sd : Fin N_d → Ω₀ → ℂ) :
    ergodicRateS1SC P hNr hNd ρ a₁ a₂ h_sr h_sd =
      (1 / 2 : ℝ) * ∫ ω, (Real.logb 2 (1 + ρ * scMinGain1 hNr hNd h_sr h_sd ω) -
        Real.logb 2 (1 + a₂ * ρ * scMinGain1 hNr hNd h_sr h_sd ω)) ∂P := by
  rw [ergodicRateS1SC_eq_expectation_min P hNr hNd hρ ha₁ ha₂ h_sr h_sd]
  congr 1
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  have hX := scMinGain1_nonneg hNr hNd h_sr h_sd ω
  have hnn : 0 ≤ a₂ * ρ * scMinGain1 hNr hNd h_sr h_sd ω := mul_nonneg (mul_nonneg ha₂ hρ) hX
  rw [one_add_sinrDecodeS1_eq ha (by linarith), Real.logb_div (by nlinarith) (by linarith)]

/-- Bottleneck form of $\bar{C}_{s_2,\mathrm{SC}}$ (second equality in Eq. (3)). -/
theorem ergodicRateS2SC_eq_expectation_min {Ω₀ : Type*} [MeasurableSpace Ω₀] {N_r N_d : ℕ}
    (P : Measure Ω₀) (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d) {ρ a₂ : ℝ}
    (hρ : 0 ≤ ρ) (ha₂ : 0 ≤ a₂)
    (h_sr : Fin N_r → Ω₀ → ℂ) (h_rd : Fin N_d → Ω₀ → ℂ) :
    ergodicRateS2SC P hNr hNd ρ a₂ h_sr h_rd =
      (1 / 2 : ℝ) * ∫ ω, Real.logb 2
        (1 + ρ * scMinGain2 hNr hNd a₂ h_sr h_rd ω) ∂P := by
  rw [ergodicRateS2SC_apply, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [min_logb_one_add_snrS2_eq hρ
    (mul_nonneg (mul_nonneg ha₂ hρ) (scGainSr_nonneg hNr h_sr ω))
    (mul_nonneg hρ (scGainRd_nonneg hNd h_rd ω)), scMinGain2_apply]

/-- Bottleneck form of $\bar{C}_{s_1,\mathrm{MRC}}$. -/
theorem ergodicRateS1MRC_eq_expectation_min {Ω₀ : Type*} [MeasurableSpace Ω₀] {N_r N_d : ℕ}
    (P : Measure Ω₀) {ρ a₁ a₂ : ℝ} (hρ : 0 ≤ ρ) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (h_sr : Fin N_r → Ω₀ → ℂ) (h_sd : Fin N_d → Ω₀ → ℂ) :
    ergodicRateS1MRC P ρ a₁ a₂ h_sr h_sd =
      (1 / 2 : ℝ) * ∫ ω, Real.logb 2
        (1 + sinrDecodeS1 ρ a₁ a₂ (mrcMinGain1 h_sr h_sd ω)) ∂P := by
  rw [ergodicRateS1MRC_apply, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [min_logb_one_add_sinr_eq hρ ha₁ ha₂
    (mrcGainSr_nonneg h_sr ω) (mrcGainSd_nonneg h_sd ω), mrcMinGain1_apply]

/-- Difference-of-logarithms form of $\bar{C}_{s_1,\mathrm{MRC}}$ when $a_1 + a_2 = 1$
(first equality in Eq. (17)). -/
theorem ergodicRateS1MRC_eq_expectation_sub {Ω₀ : Type*} [MeasurableSpace Ω₀] {N_r N_d : ℕ}
    (P : Measure Ω₀) {ρ a₁ a₂ : ℝ} (hρ : 0 ≤ ρ) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (ha : a₁ + a₂ = 1) (h_sr : Fin N_r → Ω₀ → ℂ) (h_sd : Fin N_d → Ω₀ → ℂ) :
    ergodicRateS1MRC P ρ a₁ a₂ h_sr h_sd =
      (1 / 2 : ℝ) * ∫ ω, (Real.logb 2 (1 + ρ * mrcMinGain1 h_sr h_sd ω) -
        Real.logb 2 (1 + a₂ * ρ * mrcMinGain1 h_sr h_sd ω)) ∂P := by
  rw [ergodicRateS1MRC_eq_expectation_min P hρ ha₁ ha₂ h_sr h_sd]
  congr 1
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  have hX := mrcMinGain1_nonneg h_sr h_sd ω
  have hnn : 0 ≤ a₂ * ρ * mrcMinGain1 h_sr h_sd ω := mul_nonneg (mul_nonneg ha₂ hρ) hX
  rw [one_add_sinrDecodeS1_eq ha (by linarith), Real.logb_div (by nlinarith) (by linarith)]

/-- Bottleneck form of $\bar{C}_{s_2,\mathrm{MRC}}$ (first equality in Eq. (19)). -/
theorem ergodicRateS2MRC_eq_expectation_min {Ω₀ : Type*} [MeasurableSpace Ω₀] {N_r N_d : ℕ}
    (P : Measure Ω₀) {ρ a₂ : ℝ} (hρ : 0 ≤ ρ) (ha₂ : 0 ≤ a₂)
    (h_sr : Fin N_r → Ω₀ → ℂ) (h_rd : Fin N_d → Ω₀ → ℂ) :
    ergodicRateS2MRC P ρ a₂ h_sr h_rd =
      (1 / 2 : ℝ) * ∫ ω, Real.logb 2 (1 + ρ * mrcMinGain2 a₂ h_sr h_rd ω) ∂P := by
  rw [ergodicRateS2MRC_apply, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [min_logb_one_add_snrS2_eq hρ
    (mul_nonneg (mul_nonneg ha₂ hρ) (mrcGainSr_nonneg h_sr ω))
    (mul_nonneg hρ (mrcGainRd_nonneg h_rd ω)), mrcMinGain2_apply]

/-- Layer-cake / survival-function integral representation for $\mathbb{E}[\ln(1 + c Z)]$:
when $c > 0$, $Z \ge 0$ a.s., and $\ln(1 + c Z)$ is integrable,
$$\mathbb{E}[\ln(1 + c Z)] = c \int_0^\infty \frac{1 - F_Z(x)}{1 + c x}\,dx.$$ -/
theorem expectation_log_one_add_mul_eq_integral_Ioi
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P]
    {Z : Ω₀ → ℝ} (hZm : AEMeasurable Z P) (hZ0 : 0 ≤ᵐ[P] Z) {c : ℝ} (hc : 0 < c)
    (hint : Integrable (fun ω ↦ Real.log (1 + c * Z ω)) P) :
    ∫ ω, Real.log (1 + c * Z ω) ∂P =
      c * ∫ x in Set.Ioi (0 : ℝ), (1 - ProbabilityTheory.cdf (P.map Z) x) / (1 + c * x) := by
  have hf_nn : 0 ≤ᵐ[P] fun ω ↦ Real.log (1 + c * Z ω) := by
    filter_upwards [hZ0] with ω hω
    have hω0 : 0 ≤ Z ω := hω
    exact Real.log_nonneg (by nlinarith)
  rw [hint.integral_eq_integral_meas_lt hf_nn]
  let φ : ℝ → ℝ := fun t ↦ (Real.exp t - 1) / c
  have hφ_pos : ∀ {t : ℝ}, 0 < t → 0 < φ t := fun ht ↦
    div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)) hc
  have hφ_img : φ '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext x
    simp only [mem_image, mem_Ioi, φ]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact hφ_pos ht
    · intro hx
      refine ⟨Real.log (1 + c * x), Real.log_pos (by nlinarith), ?_⟩
      rw [Real.exp_log (by nlinarith)]
      field_simp
      ring
  have hφ_inj : Set.InjOn φ (Set.Ioi (0 : ℝ)) := by
    intro t₁ _ t₂ _ h
    simp only [φ, div_left_inj₀ hc.ne', sub_left_inj, Real.exp_injective.eq_iff] at h
    exact h
  have hφ_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ (Real.exp t / c) (Set.Ioi 0) t :=
    fun t _ ↦ (((Real.hasDerivAt_exp t).sub_const 1).div_const c).hasDerivWithinAt
  have : IsProbabilityMeasure (P.map Z) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hZm MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have h_change :
      ∫ x in Set.Ioi (0 : ℝ), (1 - ProbabilityTheory.cdf (P.map Z) x) / (1 + c * x) =
        ∫ t in Set.Ioi (0 : ℝ),
          |Real.exp t / c| * ((1 - ProbabilityTheory.cdf (P.map Z) (φ t)) / (1 + c * φ t)) := by
    conv_lhs => rw [← hφ_img]
    rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioi hφ_deriv hφ_inj]
    simp only [smul_eq_mul]
  rw [h_change, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have hexp_pos : 0 < Real.exp t / c := div_pos (Real.exp_pos t) hc
  have h1c : 1 + c * φ t = Real.exp t := by
    simp only [φ]
    field_simp
    ring
  have hcancel :
      c * (|Real.exp t / c| * ((1 - ProbabilityTheory.cdf (P.map Z) (φ t)) / (1 + c * φ t))) =
        1 - ProbabilityTheory.cdf (P.map Z) (φ t) := by
    rw [abs_of_pos hexp_pos, h1c]
    field_simp
  rw [hcancel, ← MeasureTheory.Measure.measureReal_Ioi_eq_one_sub_cdf]
  have hset : ({ω | t < Real.log (1 + c * Z ω)} : Set Ω₀) =ᵐ[P] Z ⁻¹' Set.Ioi (φ t) := by
    filter_upwards [hZ0] with ω hω
    have hω0 : 0 ≤ Z ω := hω
    have hy_pos : 0 < 1 + c * Z ω := by nlinarith
    simp only [mem_preimage, mem_Ioi, φ, Real.lt_log_iff_exp_lt hy_pos, div_lt_iff₀ hc]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [Measure.real, Measure.real, measure_congr hset,
    Measure.map_apply_of_aemeasurable hZm measurableSet_Ioi]

private theorem integral_logb_sub_eq_integral_Ioi
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P]
    {X : Ω₀ → ℝ} (hXm : AEMeasurable X P) (hX0 : 0 ≤ᵐ[P] X)
    {ρ a₂ : ℝ} (hρ : 0 < ρ) (ha₂ : 0 < a₂)
    (hint1 : Integrable (fun ω ↦ Real.log (1 + ρ * X ω)) P)
    (hint2 : Integrable (fun ω ↦ Real.log (1 + a₂ * ρ * X ω)) P) :
    (1 / 2 : ℝ) * ∫ ω, (Real.logb 2 (1 + ρ * X ω) - Real.logb 2 (1 + a₂ * ρ * X ω)) ∂P =
      (1 / (2 * Real.log 2)) *
        ((ρ * ∫ x in Set.Ioi (0 : ℝ),
            (1 - ProbabilityTheory.cdf (P.map X) x) / (1 + ρ * x)) -
          ρ * a₂ * ∫ x in Set.Ioi (0 : ℝ),
            (1 - ProbabilityTheory.cdf (P.map X) x) / (1 + ρ * a₂ * x)) := by
  have hlogb :
      ∫ ω, (Real.logb 2 (1 + ρ * X ω) - Real.logb 2 (1 + a₂ * ρ * X ω)) ∂P =
        (∫ ω, (Real.log (1 + ρ * X ω) - Real.log (1 + a₂ * ρ * X ω)) ∂P) / Real.log 2 := by
    simp only [Real.logb, ← sub_div]
    rw [MeasureTheory.integral_div]
  have hint2' : Integrable (fun ω ↦ Real.log (1 + (ρ * a₂) * X ω)) P := by
    convert hint2 using 2 with ω
    ring
  have hsub_eq :
      ∫ ω, (Real.log (1 + ρ * X ω) - Real.log (1 + a₂ * ρ * X ω)) ∂P =
        ∫ ω, (Real.log (1 + ρ * X ω) - Real.log (1 + (ρ * a₂) * X ω)) ∂P := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    ring_nf
  have h1 := expectation_log_one_add_mul_eq_integral_Ioi P hXm hX0 hρ hint1
  have h2 := expectation_log_one_add_mul_eq_integral_Ioi P hXm hX0 (mul_pos hρ ha₂) hint2'
  calc
    (1 / 2 : ℝ) * ∫ ω, (Real.logb 2 (1 + ρ * X ω) - Real.logb 2 (1 + a₂ * ρ * X ω)) ∂P
      = (1 / 2 : ℝ) *
          ((∫ ω, Real.log (1 + ρ * X ω) ∂P - ∫ ω, Real.log (1 + (ρ * a₂) * X ω) ∂P) /
            Real.log 2) := by
        rw [hlogb, hsub_eq, MeasureTheory.integral_sub hint1 hint2']
    _ = (1 / 2 : ℝ) *
          (((ρ * ∫ x in Set.Ioi (0 : ℝ),
              (1 - ProbabilityTheory.cdf (P.map X) x) / (1 + ρ * x)) -
            (ρ * a₂) * ∫ x in Set.Ioi (0 : ℝ),
              (1 - ProbabilityTheory.cdf (P.map X) x) / (1 + (ρ * a₂) * x)) /
            Real.log 2) := by
        rw [h1, h2]
    _ = (1 / (2 * Real.log 2)) *
          ((ρ * ∫ x in Set.Ioi (0 : ℝ),
              (1 - ProbabilityTheory.cdf (P.map X) x) / (1 + ρ * x)) -
            ρ * a₂ * ∫ x in Set.Ioi (0 : ℝ),
              (1 - ProbabilityTheory.cdf (P.map X) x) / (1 + ρ * a₂ * x)) := by
        ring

private theorem integral_logb_eq_integral_Ioi
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P]
    {Y : Ω₀ → ℝ} (hYm : AEMeasurable Y P) (hY0 : 0 ≤ᵐ[P] Y) {ρ : ℝ} (hρ : 0 < ρ)
    (hint : Integrable (fun ω ↦ Real.log (1 + ρ * Y ω)) P) :
    (1 / 2 : ℝ) * ∫ ω, Real.logb 2 (1 + ρ * Y ω) ∂P =
      (ρ / (2 * Real.log 2)) * ∫ x in Set.Ioi (0 : ℝ),
        (1 - ProbabilityTheory.cdf (P.map Y) x) / (1 + ρ * x) := by
  have hlogb :
      ∫ ω, Real.logb 2 (1 + ρ * Y ω) ∂P = (∫ ω, Real.log (1 + ρ * Y ω) ∂P) / Real.log 2 := by
    simp only [Real.logb]
    rw [MeasureTheory.integral_div]
  rw [hlogb, expectation_log_one_add_mul_eq_integral_Ioi P hYm hY0 hρ hint]
  ring

/-- Survival-function integral representation of $\bar{C}_{s_1,\mathrm{SC}}$ (Eq. (1)). -/
theorem ergodicRateS1SC_eq_integral_Ioi {Ω₀ : Type*} [MeasurableSpace Ω₀] {N_r N_d : ℕ}
    (P : Measure Ω₀) [IsProbabilityMeasure P] (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d)
    {ρ a₁ a₂ : ℝ} (hρ : 0 < ρ) (ha₁ : 0 ≤ a₁) (ha₂ : 0 < a₂) (ha : a₁ + a₂ = 1)
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_sd : Fin N_d → Ω₀ → ℂ}
    (hXm : AEMeasurable (scMinGain1 hNr hNd h_sr h_sd) P)
    (hint1 : Integrable (fun ω ↦ Real.log (1 + ρ * scMinGain1 hNr hNd h_sr h_sd ω)) P)
    (hint2 : Integrable (fun ω ↦ Real.log (1 + a₂ * ρ * scMinGain1 hNr hNd h_sr h_sd ω)) P) :
    ergodicRateS1SC P hNr hNd ρ a₁ a₂ h_sr h_sd =
      (1 / (2 * Real.log 2)) *
        ((ρ * ∫ x in Set.Ioi (0 : ℝ),
            (1 - ProbabilityTheory.cdf (P.map (scMinGain1 hNr hNd h_sr h_sd)) x) / (1 + ρ * x)) -
          ρ * a₂ * ∫ x in Set.Ioi (0 : ℝ),
            (1 - ProbabilityTheory.cdf (P.map (scMinGain1 hNr hNd h_sr h_sd)) x) /
              (1 + ρ * a₂ * x)) := by
  rw [ergodicRateS1SC_eq_expectation_sub P hNr hNd hρ.le ha₁ ha₂.le ha h_sr h_sd]
  exact integral_logb_sub_eq_integral_Ioi P hXm
    (Filter.Eventually.of_forall (scMinGain1_nonneg hNr hNd h_sr h_sd)) hρ ha₂ hint1 hint2

/-- Survival-function integral representation of $\bar{C}_{s_2,\mathrm{SC}}$ (Eq. (3)). -/
theorem ergodicRateS2SC_eq_integral_Ioi {Ω₀ : Type*} [MeasurableSpace Ω₀] {N_r N_d : ℕ}
    (P : Measure Ω₀) [IsProbabilityMeasure P] (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d)
    {ρ a₂ : ℝ} (hρ : 0 < ρ) (ha₂ : 0 ≤ a₂)
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_rd : Fin N_d → Ω₀ → ℂ}
    (hYm : AEMeasurable (scMinGain2 hNr hNd a₂ h_sr h_rd) P)
    (hint : Integrable (fun ω ↦ Real.log (1 + ρ * scMinGain2 hNr hNd a₂ h_sr h_rd ω)) P) :
    ergodicRateS2SC P hNr hNd ρ a₂ h_sr h_rd =
      (ρ / (2 * Real.log 2)) * ∫ x in Set.Ioi (0 : ℝ),
        (1 - ProbabilityTheory.cdf (P.map (scMinGain2 hNr hNd a₂ h_sr h_rd)) x) / (1 + ρ * x) := by
  rw [ergodicRateS2SC_eq_expectation_min P hNr hNd hρ.le ha₂ h_sr h_rd]
  exact integral_logb_eq_integral_Ioi P hYm
    (Filter.Eventually.of_forall (scMinGain2_nonneg hNr hNd ha₂ h_sr h_rd)) hρ hint

/-- Survival-function integral representation of $\bar{C}_{s_1,\mathrm{MRC}}$ (Eq. (17)). -/
theorem ergodicRateS1MRC_eq_integral_Ioi {Ω₀ : Type*} [MeasurableSpace Ω₀] {N_r N_d : ℕ}
    (P : Measure Ω₀) [IsProbabilityMeasure P]
    {ρ a₁ a₂ : ℝ} (hρ : 0 < ρ) (ha₁ : 0 ≤ a₁) (ha₂ : 0 < a₂) (ha : a₁ + a₂ = 1)
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_sd : Fin N_d → Ω₀ → ℂ}
    (hXm : AEMeasurable (mrcMinGain1 h_sr h_sd) P)
    (hint1 : Integrable (fun ω ↦ Real.log (1 + ρ * mrcMinGain1 h_sr h_sd ω)) P)
    (hint2 : Integrable (fun ω ↦ Real.log (1 + a₂ * ρ * mrcMinGain1 h_sr h_sd ω)) P) :
    ergodicRateS1MRC P ρ a₁ a₂ h_sr h_sd =
      (1 / (2 * Real.log 2)) *
        ((ρ * ∫ x in Set.Ioi (0 : ℝ),
            (1 - ProbabilityTheory.cdf (P.map (mrcMinGain1 h_sr h_sd)) x) / (1 + ρ * x)) -
          ρ * a₂ * ∫ x in Set.Ioi (0 : ℝ),
            (1 - ProbabilityTheory.cdf (P.map (mrcMinGain1 h_sr h_sd)) x) /
              (1 + ρ * a₂ * x)) := by
  rw [ergodicRateS1MRC_eq_expectation_sub P hρ.le ha₁ ha₂.le ha h_sr h_sd]
  exact integral_logb_sub_eq_integral_Ioi P hXm
    (Filter.Eventually.of_forall (mrcMinGain1_nonneg h_sr h_sd)) hρ ha₂ hint1 hint2

/-- Survival-function integral representation of $\bar{C}_{s_2,\mathrm{MRC}}$ (Eq. (19)). -/
theorem ergodicRateS2MRC_eq_integral_Ioi {Ω₀ : Type*} [MeasurableSpace Ω₀] {N_r N_d : ℕ}
    (P : Measure Ω₀) [IsProbabilityMeasure P]
    {ρ a₂ : ℝ} (hρ : 0 < ρ) (ha₂ : 0 ≤ a₂)
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_rd : Fin N_d → Ω₀ → ℂ}
    (hYm : AEMeasurable (mrcMinGain2 a₂ h_sr h_rd) P)
    (hint : Integrable (fun ω ↦ Real.log (1 + ρ * mrcMinGain2 a₂ h_sr h_rd ω)) P) :
    ergodicRateS2MRC P ρ a₂ h_sr h_rd =
      (ρ / (2 * Real.log 2)) * ∫ x in Set.Ioi (0 : ℝ),
        (1 - ProbabilityTheory.cdf (P.map (mrcMinGain2 a₂ h_sr h_rd)) x) / (1 + ρ * x) := by
  rw [ergodicRateS2MRC_eq_expectation_min P hρ.le ha₂ h_sr h_rd]
  exact integral_logb_eq_integral_Ioi P hYm
    (Filter.Eventually.of_forall (mrcMinGain2_nonneg ha₂ h_sr h_rd)) hρ hint

/-! ### Outage Probability Definitions and Threshold Factorizations -/

/-- Outage probability $P_{\mathrm{SC}}$ of CRS-NOMA with selection combining, defined as the
complement of the joint decoding event for symbols $s_1$ and $s_2$ at the relay and destination. -/
noncomputable def outageProbSC {Ω₀ : Type*} [MeasurableSpace Ω₀] {N_r N_d : ℕ}
    (P : Measure Ω₀) (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d) (ρ R a₁ a₂ : ℝ)
    (h_sr : Fin N_r → Ω₀ → ℂ) (h_sd h_rd : Fin N_d → Ω₀ → ℂ) : ℝ :=
  1 - P.real {ω |
    outageThreshold R ≤ sinrDecodeS1 ρ a₁ a₂ (scGainSd hNd h_sd ω) ∧
    outageThreshold R ≤ sinrDecodeS1 ρ a₁ a₂ (scGainSr hNr h_sr ω) ∧
    outageThreshold R ≤ snrDecodeS2Relay ρ a₂ (scGainSr hNr h_sr ω) ∧
    outageThreshold R ≤ snrDecodeS2Dest ρ (scGainRd hNd h_rd ω)}

theorem outageProbSC_def {Ω₀ : Type*} [MeasurableSpace Ω₀] {N_r N_d : ℕ} :
    (outageProbSC : Measure Ω₀ → 1 ≤ N_r → 1 ≤ N_d → ℝ → ℝ → ℝ → ℝ →
      (Fin N_r → Ω₀ → ℂ) → (Fin N_d → Ω₀ → ℂ) → (Fin N_d → Ω₀ → ℂ) → ℝ) =
      fun P hNr hNd ρ R a₁ a₂ h_sr h_sd h_rd ↦
        1 - P.real {ω |
          outageThreshold R ≤ sinrDecodeS1 ρ a₁ a₂ (scGainSd hNd h_sd ω) ∧
          outageThreshold R ≤ sinrDecodeS1 ρ a₁ a₂ (scGainSr hNr h_sr ω) ∧
          outageThreshold R ≤ snrDecodeS2Relay ρ a₂ (scGainSr hNr h_sr ω) ∧
          outageThreshold R ≤ snrDecodeS2Dest ρ (scGainRd hNd h_rd ω)} := by
  unfold outageProbSC; rfl

@[simp] theorem outageProbSC_apply {Ω₀ : Type*} [MeasurableSpace Ω₀] {N_r N_d : ℕ}
    (P : Measure Ω₀) (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d) (ρ R a₁ a₂ : ℝ)
    (h_sr : Fin N_r → Ω₀ → ℂ) (h_sd h_rd : Fin N_d → Ω₀ → ℂ) :
    outageProbSC P hNr hNd ρ R a₁ a₂ h_sr h_sd h_rd =
      1 - P.real {ω |
        outageThreshold R ≤ sinrDecodeS1 ρ a₁ a₂ (scGainSd hNd h_sd ω) ∧
        outageThreshold R ≤ sinrDecodeS1 ρ a₁ a₂ (scGainSr hNr h_sr ω) ∧
        outageThreshold R ≤ snrDecodeS2Relay ρ a₂ (scGainSr hNr h_sr ω) ∧
        outageThreshold R ≤ snrDecodeS2Dest ρ (scGainRd hNd h_rd ω)} := by
  unfold outageProbSC; rfl

/-- Outage probability $P_{\mathrm{MRC}}$ of CRS-NOMA with maximal-ratio combining, defined as the
complement of the joint decoding event for symbols $s_1$ and $s_2$ at the relay and destination. -/
noncomputable def outageProbMRC {Ω₀ : Type*} [MeasurableSpace Ω₀] {N_r N_d : ℕ}
    (P : Measure Ω₀) (ρ R a₁ a₂ : ℝ)
    (h_sr : Fin N_r → Ω₀ → ℂ) (h_sd h_rd : Fin N_d → Ω₀ → ℂ) : ℝ :=
  1 - P.real {ω |
    outageThreshold R ≤ sinrDecodeS1 ρ a₁ a₂ (mrcGainSd h_sd ω) ∧
    outageThreshold R ≤ sinrDecodeS1 ρ a₁ a₂ (mrcGainSr h_sr ω) ∧
    outageThreshold R ≤ snrDecodeS2Relay ρ a₂ (mrcGainSr h_sr ω) ∧
    outageThreshold R ≤ snrDecodeS2Dest ρ (mrcGainRd h_rd ω)}

theorem outageProbMRC_def {Ω₀ : Type*} [MeasurableSpace Ω₀] {N_r N_d : ℕ} :
    (outageProbMRC : Measure Ω₀ → ℝ → ℝ → ℝ → ℝ →
      (Fin N_r → Ω₀ → ℂ) → (Fin N_d → Ω₀ → ℂ) → (Fin N_d → Ω₀ → ℂ) → ℝ) =
      fun P ρ R a₁ a₂ h_sr h_sd h_rd ↦
        1 - P.real {ω |
          outageThreshold R ≤ sinrDecodeS1 ρ a₁ a₂ (mrcGainSd h_sd ω) ∧
          outageThreshold R ≤ sinrDecodeS1 ρ a₁ a₂ (mrcGainSr h_sr ω) ∧
          outageThreshold R ≤ snrDecodeS2Relay ρ a₂ (mrcGainSr h_sr ω) ∧
          outageThreshold R ≤ snrDecodeS2Dest ρ (mrcGainRd h_rd ω)} := by
  unfold outageProbMRC; rfl

@[simp] theorem outageProbMRC_apply {Ω₀ : Type*} [MeasurableSpace Ω₀] {N_r N_d : ℕ}
    (P : Measure Ω₀) (ρ R a₁ a₂ : ℝ)
    (h_sr : Fin N_r → Ω₀ → ℂ) (h_sd h_rd : Fin N_d → Ω₀ → ℂ) :
    outageProbMRC P ρ R a₁ a₂ h_sr h_sd h_rd =
      1 - P.real {ω |
        outageThreshold R ≤ sinrDecodeS1 ρ a₁ a₂ (mrcGainSd h_sd ω) ∧
        outageThreshold R ≤ sinrDecodeS1 ρ a₁ a₂ (mrcGainSr h_sr ω) ∧
        outageThreshold R ≤ snrDecodeS2Relay ρ a₂ (mrcGainSr h_sr ω) ∧
        outageThreshold R ≤ snrDecodeS2Dest ρ (mrcGainRd h_rd ω)} := by
  unfold outageProbMRC; rfl

/-- When $a_1 \le a_2 \theta$, symbol $s_1$ can never be decoded and $P_{\mathrm{SC}} = 1$. -/
theorem outageProbSC_eq_one_of_le {Ω₀ : Type*} [MeasurableSpace Ω₀] {N_r N_d : ℕ}
    (P : Measure Ω₀) (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d) {ρ R a₁ a₂ : ℝ}
    (hρ : 0 < ρ) (hR : 0 < R) (ha₂ : 0 ≤ a₂) (ha : a₁ ≤ a₂ * outageThreshold R)
    (h_sr : Fin N_r → Ω₀ → ℂ) (h_sd h_rd : Fin N_d → Ω₀ → ℂ) :
    outageProbSC P hNr hNd ρ R a₁ a₂ h_sr h_sd h_rd = 1 := by
  rw [outageProbSC_apply]
  have hemp :
      {ω |
        outageThreshold R ≤ sinrDecodeS1 ρ a₁ a₂ (scGainSd hNd h_sd ω) ∧
        outageThreshold R ≤ sinrDecodeS1 ρ a₁ a₂ (scGainSr hNr h_sr ω) ∧
        outageThreshold R ≤ snrDecodeS2Relay ρ a₂ (scGainSr hNr h_sr ω) ∧
        outageThreshold R ≤ snrDecodeS2Dest ρ (scGainRd hNd h_rd ω)} = ∅ := by
    ext ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    intro ⟨h1, _⟩
    exact not_le_sinrDecodeS1_of_le hρ (outageThreshold_pos hR) ha₂
      (scGainSd_nonneg hNd h_sd ω) ha h1
  rw [hemp, measureReal_empty, sub_zero]

/-- When $a_1 \le a_2 \theta$, symbol $s_1$ can never be decoded and $P_{\mathrm{MRC}} = 1$. -/
theorem outageProbMRC_eq_one_of_le {Ω₀ : Type*} [MeasurableSpace Ω₀] {N_r N_d : ℕ}
    (P : Measure Ω₀) {ρ R a₁ a₂ : ℝ}
    (hρ : 0 < ρ) (hR : 0 < R) (ha₂ : 0 ≤ a₂) (ha : a₁ ≤ a₂ * outageThreshold R)
    (h_sr : Fin N_r → Ω₀ → ℂ) (h_sd h_rd : Fin N_d → Ω₀ → ℂ) :
    outageProbMRC P ρ R a₁ a₂ h_sr h_sd h_rd = 1 := by
  rw [outageProbMRC_apply]
  have hemp :
      {ω |
        outageThreshold R ≤ sinrDecodeS1 ρ a₁ a₂ (mrcGainSd h_sd ω) ∧
        outageThreshold R ≤ sinrDecodeS1 ρ a₁ a₂ (mrcGainSr h_sr ω) ∧
        outageThreshold R ≤ snrDecodeS2Relay ρ a₂ (mrcGainSr h_sr ω) ∧
        outageThreshold R ≤ snrDecodeS2Dest ρ (mrcGainRd h_rd ω)} = ∅ := by
    ext ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    intro ⟨h1, _⟩
    exact not_le_sinrDecodeS1_of_le hρ (outageThreshold_pos hR) ha₂
      (mrcGainSd_nonneg h_sd ω) ha h1
  rw [hemp, measureReal_empty, sub_zero]

private theorem measureReal_preimage_Ici_eq_one_sub_cdf
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P]
    {Z : Ω₀ → ℝ} (hZm : AEMeasurable Z P) {x : ℝ}
    (hcont : ContinuousAt (ProbabilityTheory.cdf (P.map Z)) x) :
    P.real (Z ⁻¹' Set.Ici x) = 1 - ProbabilityTheory.cdf (P.map Z) x := by
  have : IsProbabilityMeasure (P.map Z) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hZm MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hsingle : (P.map Z) {x} = 0 :=
    (MeasureTheory.Measure.continuousAt_cdf_iff (P.map Z) x).mp hcont
  have hdisj : Disjoint (Set.Ioi x) ({x} : Set ℝ) :=
    Set.disjoint_left.mpr fun _ hy hxy ↦ ne_of_gt hy hxy
  have hIci : (P.map Z) (Set.Ici x) = (P.map Z) (Set.Ioi x) := by
    rw [← Set.Ioi_union_left, measure_union hdisj (measurableSet_singleton x),
      hsingle, add_zero]
  rw [Measure.real, ← Measure.map_apply_of_aemeasurable hZm measurableSet_Ici, hIci,
    ← MeasureTheory.Measure.measureReal_Ioi_eq_one_sub_cdf]
  rfl

private theorem outageProb_general_eq_prod_one_sub_cdf
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P]
    {ρ R a₁ a₂ : ℝ} (hρ : 0 < ρ) (ha₂ : 0 < a₂) (ha : a₂ * outageThreshold R < a₁)
    {g_sr g_sd g_rd : Ω₀ → ℝ}
    (hg_sr0 : ∀ ω, 0 ≤ g_sr ω) (hg_sd0 : ∀ ω, 0 ≤ g_sd ω)
    (hg_srm : AEMeasurable g_sr P) (hg_sdm : AEMeasurable g_sd P) (hg_rdm : AEMeasurable g_rd P)
    (hindep : ProbabilityTheory.iIndepFun ![g_sr, g_sd, g_rd] P)
    (hcont_sd : ContinuousAt (ProbabilityTheory.cdf (P.map g_sd)) (delta1 ρ R a₁ a₂))
    (hcont_sr : ContinuousAt (ProbabilityTheory.cdf (P.map g_sr)) (delta2 ρ R a₁ a₂))
    (hcont_rd : ContinuousAt (ProbabilityTheory.cdf (P.map g_rd)) (delta3 ρ R)) :
    1 - P.real {ω |
      outageThreshold R ≤ sinrDecodeS1 ρ a₁ a₂ (g_sd ω) ∧
      outageThreshold R ≤ sinrDecodeS1 ρ a₁ a₂ (g_sr ω) ∧
      outageThreshold R ≤ snrDecodeS2Relay ρ a₂ (g_sr ω) ∧
      outageThreshold R ≤ snrDecodeS2Dest ρ (g_rd ω)} =
      1 - (1 - ProbabilityTheory.cdf (P.map g_sd) (delta1 ρ R a₁ a₂)) *
        (1 - ProbabilityTheory.cdf (P.map g_sr) (delta2 ρ R a₁ a₂)) *
        (1 - ProbabilityTheory.cdf (P.map g_rd) (delta3 ρ R)) := by
  have ha' : 0 < a₁ - a₂ * outageThreshold R := sub_pos.mpr ha
  have hevent :
      {ω |
        outageThreshold R ≤ sinrDecodeS1 ρ a₁ a₂ (g_sd ω) ∧
        outageThreshold R ≤ sinrDecodeS1 ρ a₁ a₂ (g_sr ω) ∧
        outageThreshold R ≤ snrDecodeS2Relay ρ a₂ (g_sr ω) ∧
        outageThreshold R ≤ snrDecodeS2Dest ρ (g_rd ω)} =
        (g_sr ⁻¹' Set.Ici (delta2 ρ R a₁ a₂)) ∩
          (g_sd ⁻¹' Set.Ici (delta1 ρ R a₁ a₂)) ∩
          (g_rd ⁻¹' Set.Ici (delta3 ρ R)) := by
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ici,
      le_sinrDecodeS1_iff hρ ha₂.le (hg_sd0 ω) ha',
      le_sinrDecodeS1_iff hρ ha₂.le (hg_sr0 ω) ha',
      le_snrDecodeS2Relay_iff hρ ha₂, le_snrDecodeS2Dest_iff hρ,
      delta1_apply, delta2_apply, delta3_apply, max_le_iff]
    tauto
  let sets : Fin 3 → Set ℝ := ![
    Set.Ici (delta2 ρ R a₁ a₂),
    Set.Ici (delta1 ρ R a₁ a₂),
    Set.Ici (delta3 ρ R)]
  have hsets : ∀ k : Fin 3, MeasurableSet[(inferInstance : MeasurableSpace ℝ).comap
      ((![g_sr, g_sd, g_rd] : Fin 3 → Ω₀ → ℝ) k)]
      ((![g_sr, g_sd, g_rd] : Fin 3 → Ω₀ → ℝ) k ⁻¹' sets k) := by
    intro k
    fin_cases k <;> exact ⟨Set.Ici _, measurableSet_Ici, rfl⟩
  have hinter :
      (⋂ k : Fin 3, (![g_sr, g_sd, g_rd] : Fin 3 → Ω₀ → ℝ) k ⁻¹' sets k) =
        (g_sr ⁻¹' Set.Ici (delta2 ρ R a₁ a₂)) ∩
          (g_sd ⁻¹' Set.Ici (delta1 ρ R a₁ a₂)) ∩
          (g_rd ⁻¹' Set.Ici (delta3 ρ R)) := by
    ext ω
    simp [Fin.forall_fin_succ, sets, and_assoc]
  have hmeas_prod :
      P ((g_sr ⁻¹' Set.Ici (delta2 ρ R a₁ a₂)) ∩
          (g_sd ⁻¹' Set.Ici (delta1 ρ R a₁ a₂)) ∩
          (g_rd ⁻¹' Set.Ici (delta3 ρ R))) =
        P (g_sr ⁻¹' Set.Ici (delta2 ρ R a₁ a₂)) *
          P (g_sd ⁻¹' Set.Ici (delta1 ρ R a₁ a₂)) *
          P (g_rd ⁻¹' Set.Ici (delta3 ρ R)) := by
    rw [← hinter, hindep.meas_iInter hsets, Fin.prod_univ_three]
    simp [sets, mul_assoc]
  rw [hevent, Measure.real, hmeas_prod, ENNReal.toReal_mul, ENNReal.toReal_mul]
  change 1 - P.real (g_sr ⁻¹' Set.Ici (delta2 ρ R a₁ a₂)) *
      P.real (g_sd ⁻¹' Set.Ici (delta1 ρ R a₁ a₂)) *
      P.real (g_rd ⁻¹' Set.Ici (delta3 ρ R)) = _
  rw [measureReal_preimage_Ici_eq_one_sub_cdf P hg_srm hcont_sr,
    measureReal_preimage_Ici_eq_one_sub_cdf P hg_sdm hcont_sd,
    measureReal_preimage_Ici_eq_one_sub_cdf P hg_rdm hcont_rd]
  ring

/-- Three-block independence preservation: if the individual channel coefficients
$h_{sr}, h_{sd}, h_{rd}$ are mutually independent and measurable, then any measurable
link-level observables $\Phi_{sr}(h_{sr})$, $\Phi_{sd}(h_{sd})$, $\Phi_{rd}(h_{rd})$ are
mutually independent. -/
theorem iIndepFun_three_blocks
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} {N_r N_d : ℕ}
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_sd h_rd : Fin N_d → Ω₀ → ℂ}
    (hm_sr : ∀ i, Measurable (h_sr i))
    (hm_sd : ∀ j, Measurable (h_sd j))
    (hm_rd : ∀ k, Measurable (h_rd k))
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim h_sr (Sum.elim h_sd h_rd)) P)
    {Φ_sr : (Fin N_r → ℂ) → ℝ} {Φ_sd Φ_rd : (Fin N_d → ℂ) → ℝ}
    (hΦ_sr : Measurable Φ_sr) (hΦ_sd : Measurable Φ_sd) (hΦ_rd : Measurable Φ_rd) :
    ProbabilityTheory.iIndepFun
      ![fun ω ↦ Φ_sr (fun i ↦ h_sr i ω),
        fun ω ↦ Φ_sd (fun j ↦ h_sd j ω),
        fun ω ↦ Φ_rd (fun k ↦ h_rd k ω)] P := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let I := Fin N_r ⊕ (Fin N_d ⊕ Fin N_d)
  let m₀ : I → MeasurableSpace Ω₀ :=
    fun idx ↦ (inferInstance : MeasurableSpace ℂ).comap
      (Sum.elim h_sr (Sum.elim h_sd h_rd) idx)
  have hm₀_le : ∀ idx, m₀ idx ≤ ‹MeasurableSpace Ω₀› := by
    intro idx
    rcases idx with i | (j | k)
    · exact (hm_sr i).comap_le
    · exact (hm_sd j).comap_le
    · exact (hm_rd k).comap_le
  let S₀ : Set I := Set.range Sum.inl
  let S₁ : Set I := Set.range (Sum.inr ∘ Sum.inl)
  let S₂ : Set I := Set.range (Sum.inr ∘ Sum.inr)
  let M : Fin 3 → MeasurableSpace Ω₀ :=
    ![⨆ idx ∈ S₀, m₀ idx, ⨆ idx ∈ S₁, m₀ idx, ⨆ idx ∈ S₂, m₀ idx]
  have hdisj01 : Disjoint S₀ S₁ := by
    rw [Set.disjoint_left]; rintro _ ⟨_, rfl⟩ ⟨_, h⟩; cases h
  have hdisj02 : Disjoint S₀ S₂ := by
    rw [Set.disjoint_left]; rintro _ ⟨_, rfl⟩ ⟨_, h⟩; cases h
  have hdisj12 : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]; rintro _ ⟨_, rfl⟩ ⟨_, h⟩; cases h
  have h0_12 : Indep (M 0) (⨆ idx ∈ S₁ ∪ S₂, m₀ idx) P :=
    indep_iSup_of_disjoint hm₀_le hindep.iIndep (disjoint_union_right.mpr ⟨hdisj01, hdisj02⟩)
  have h1_2 : Indep (M 1) (M 2) P :=
    indep_iSup_of_disjoint hm₀_le hindep.iIndep hdisj12
  rw [Indep_iff] at h0_12 h1_2
  have hindep_M : ProbabilityTheory.iIndep M P := by
    rw [iIndep_iff]
    intro T f hf
    let g : Fin 3 → Set Ω₀ := fun r ↦ if r ∈ T then f r else Set.univ
    have hmem : ∀ r : Fin 3, MeasurableSet[M r] (g r) := by
      intro r; dsimp [g]; split_ifs with hr
      · exact hf r hr
      · exact MeasurableSet.univ
    have hprod_eq : ∏ r ∈ T, P (f r) = P (g 0) * (P (g 1) * P (g 2)) := by
      have h1 : ∏ r ∈ (Finset.univ : Finset (Fin 3)), P (g r) = ∏ r ∈ T, P (f r) := by
        rw [← Finset.prod_subset (Finset.subset_univ T) (fun r _ hr ↦ by simp [g, hr])]
        exact Finset.prod_congr rfl fun r hr ↦ by simp [g, hr]
      rw [← h1, Fin.prod_univ_three, mul_assoc]
    have hinter_eq : (⋂ r ∈ T, f r) = g 0 ∩ (g 1 ∩ g 2) := by
      ext ω
      simp only [mem_iInter, mem_inter_iff]
      refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun ⟨h0, h1, h2⟩ r hr ↦ ?_⟩
      · dsimp [g]; split_ifs with hr; exacts [h 0 hr, trivial]
      · dsimp [g]; split_ifs with hr; exacts [h 1 hr, trivial]
      · dsimp [g]; split_ifs with hr; exacts [h 2 hr, trivial]
      · have hite : ∀ k : Fin 3, k ∈ T → g k = f k :=
          fun k hk ↦ ite_eq_left_iff.mpr fun hnot ↦ absurd hk hnot
        match r with
        | ⟨0, isLt⟩ =>
          have h0' : ω ∈ g ⟨0, isLt⟩ := h0
          rwa [hite ⟨0, isLt⟩ hr] at h0'
        | ⟨1, isLt⟩ =>
          have h1' : ω ∈ g ⟨1, isLt⟩ := h1
          rwa [hite ⟨1, isLt⟩ hr] at h1'
        | ⟨2, isLt⟩ =>
          have h2' : ω ∈ g ⟨2, isLt⟩ := h2
          rwa [hite ⟨2, isLt⟩ hr] at h2'
    have h12_meas : MeasurableSet[⨆ idx ∈ S₁ ∪ S₂, m₀ idx] (g 1 ∩ g 2) := by
      have hle1 : M 1 ≤ ⨆ idx ∈ S₁ ∪ S₂, m₀ idx := biSup_mono fun _ h ↦ Set.mem_union_left _ h
      have hle2 : M 2 ≤ ⨆ idx ∈ S₁ ∪ S₂, m₀ idx := biSup_mono fun _ h ↦ Set.mem_union_right _ h
      exact (hle1 _ (hmem 1)).inter (hle2 _ (hmem 2))
    rw [hinter_eq, hprod_eq, h0_12 _ _ (hmem 0) h12_meas, h1_2 _ _ (hmem 1) (hmem 2)]
  rw [iIndepFun_iff_iIndep]
  refine iIndep_of_iIndep_of_le hindep_M fun r ↦ ?_
  match r with
  | ⟨0, _⟩ =>
    change MeasurableSpace.comap (fun ω ↦ Φ_sr (fun i ↦ h_sr i ω)) inferInstance ≤
      ⨆ idx ∈ S₀, m₀ idx
    have h0 : Measurable[⨆ idx ∈ S₀, m₀ idx] (fun ω ↦ Φ_sr (fun i ↦ h_sr i ω)) :=
      hΦ_sr.comp (@Measurable.of_eval _ _ _ (⨆ idx ∈ S₀, m₀ idx) _ _ fun i ↦
        (comap_measurable (Sum.elim h_sr (Sum.elim h_sd h_rd) (Sum.inl i))).mono
          (le_biSup (f := m₀) (s := S₀) ⟨i, rfl⟩) le_rfl)
    exact h0.comap_le
  | ⟨1, _⟩ =>
    change MeasurableSpace.comap (fun ω ↦ Φ_sd (fun j ↦ h_sd j ω)) inferInstance ≤
      ⨆ idx ∈ S₁, m₀ idx
    have h1 : Measurable[⨆ idx ∈ S₁, m₀ idx] (fun ω ↦ Φ_sd (fun j ↦ h_sd j ω)) :=
      hΦ_sd.comp (@Measurable.of_eval _ _ _ (⨆ idx ∈ S₁, m₀ idx) _ _ fun j ↦
        (comap_measurable (Sum.elim h_sr (Sum.elim h_sd h_rd) (Sum.inr (Sum.inl j)))).mono
          (le_biSup (f := m₀) (s := S₁) ⟨j, rfl⟩) le_rfl)
    exact h1.comap_le
  | ⟨2, _⟩ =>
    change MeasurableSpace.comap (fun ω ↦ Φ_rd (fun k ↦ h_rd k ω)) inferInstance ≤
      ⨆ idx ∈ S₂, m₀ idx
    have h2 : Measurable[⨆ idx ∈ S₂, m₀ idx] (fun ω ↦ Φ_rd (fun k ↦ h_rd k ω)) :=
      hΦ_rd.comp (@Measurable.of_eval _ _ _ (⨆ idx ∈ S₂, m₀ idx) _ _ fun k ↦
        (comap_measurable (Sum.elim h_sr (Sum.elim h_sd h_rd) (Sum.inr (Sum.inr k)))).mono
          (le_biSup (f := m₀) (s := S₂) ⟨k, rfl⟩) le_rfl)
    exact h2.comap_le

private theorem measurable_finset_sup' {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun x ↦ s.sup' hs (fun i ↦ f i x)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    have hcons : (fun x ↦ (Finset.cons a t ha).sup' ⟨a, Finset.mem_cons_self a t⟩
        (fun i ↦ f i x)) = fun x ↦ max (f a x) (t.sup' ht (fun i ↦ f i x)) := by
      ext x; exact Finset.sup'_cons ht _
    rw [hcons]
    exact (hf a (Finset.mem_cons_self a t)).sup (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private theorem measurable_scGain_fn {N : ℕ} (hN : 1 ≤ N) :
    Measurable (fun v : Fin N → ℂ ↦
      Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun i ↦ ‖v i‖ ^ 2)) :=
  measurable_finset_sup' Finset.univ ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    (fun i (v : Fin N → ℂ) ↦ ‖v i‖ ^ 2)
    (fun i _ ↦ ((measurable_pi_apply i).norm).pow_const 2)

private theorem measurable_mrcGain_fn {N : ℕ} :
    Measurable (fun v : Fin N → ℂ ↦ ∑ i : Fin N, ‖v i‖ ^ 2) :=
  Finset.measurable_fun_sum _ fun i _ ↦ ((measurable_pi_apply i).norm).pow_const 2

/-- Closed-CDF product decomposition for $P_{\mathrm{SC}}$ (Eq. (11)) when $a_2 \theta < a_1$. -/
theorem outageProbSC_eq_prod_one_sub_cdf
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P]
    {N_r N_d : ℕ} (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d)
    {ρ R a₁ a₂ : ℝ} (hρ : 0 < ρ) (ha₂ : 0 < a₂) (ha : a₂ * outageThreshold R < a₁)
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_sd h_rd : Fin N_d → Ω₀ → ℂ}
    (hm_sr : ∀ i, Measurable (h_sr i))
    (hm_sd : ∀ j, Measurable (h_sd j))
    (hm_rd : ∀ k, Measurable (h_rd k))
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim h_sr (Sum.elim h_sd h_rd)) P)
    (hcont_sd : ContinuousAt
      (ProbabilityTheory.cdf (P.map (scGainSd hNd h_sd))) (delta1 ρ R a₁ a₂))
    (hcont_sr : ContinuousAt
      (ProbabilityTheory.cdf (P.map (scGainSr hNr h_sr))) (delta2 ρ R a₁ a₂))
    (hcont_rd : ContinuousAt
      (ProbabilityTheory.cdf (P.map (scGainRd hNd h_rd))) (delta3 ρ R)) :
    outageProbSC P hNr hNd ρ R a₁ a₂ h_sr h_sd h_rd =
      1 - (1 - ProbabilityTheory.cdf (P.map (scGainSd hNd h_sd)) (delta1 ρ R a₁ a₂)) *
        (1 - ProbabilityTheory.cdf (P.map (scGainSr hNr h_sr)) (delta2 ρ R a₁ a₂)) *
        (1 - ProbabilityTheory.cdf (P.map (scGainRd hNd h_rd)) (delta3 ρ R)) :=
  outageProb_general_eq_prod_one_sub_cdf P hρ ha₂ ha
    (scGainSr_nonneg hNr h_sr) (scGainSd_nonneg hNd h_sd)
    ((measurable_scGain_fn hNr).comp (Measurable.of_eval hm_sr)).aemeasurable
    ((measurable_scGain_fn hNd).comp (Measurable.of_eval hm_sd)).aemeasurable
    ((measurable_scGain_fn hNd).comp (Measurable.of_eval hm_rd)).aemeasurable
    (iIndepFun_three_blocks hm_sr hm_sd hm_rd hindep
      (measurable_scGain_fn hNr) (measurable_scGain_fn hNd) (measurable_scGain_fn hNd))
    hcont_sd hcont_sr hcont_rd

/-- Closed-CDF product decomposition for $P_{\mathrm{MRC}}$ (Eq. (27)) when $a_2 \theta < a_1$. -/
theorem outageProbMRC_eq_prod_one_sub_cdf
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P]
    {N_r N_d : ℕ} {ρ R a₁ a₂ : ℝ} (hρ : 0 < ρ) (ha₂ : 0 < a₂) (ha : a₂ * outageThreshold R < a₁)
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_sd h_rd : Fin N_d → Ω₀ → ℂ}
    (hm_sr : ∀ i, Measurable (h_sr i))
    (hm_sd : ∀ j, Measurable (h_sd j))
    (hm_rd : ∀ k, Measurable (h_rd k))
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim h_sr (Sum.elim h_sd h_rd)) P)
    (hcont_sd : ContinuousAt
      (ProbabilityTheory.cdf (P.map (mrcGainSd h_sd))) (delta1 ρ R a₁ a₂))
    (hcont_sr : ContinuousAt
      (ProbabilityTheory.cdf (P.map (mrcGainSr h_sr))) (delta2 ρ R a₁ a₂))
    (hcont_rd : ContinuousAt
      (ProbabilityTheory.cdf (P.map (mrcGainRd h_rd))) (delta3 ρ R)) :
    outageProbMRC P ρ R a₁ a₂ h_sr h_sd h_rd =
      1 - (1 - ProbabilityTheory.cdf (P.map (mrcGainSd h_sd)) (delta1 ρ R a₁ a₂)) *
        (1 - ProbabilityTheory.cdf (P.map (mrcGainSr h_sr)) (delta2 ρ R a₁ a₂)) *
        (1 - ProbabilityTheory.cdf (P.map (mrcGainRd h_rd)) (delta3 ρ R)) :=
  outageProb_general_eq_prod_one_sub_cdf P hρ ha₂ ha
    (mrcGainSr_nonneg h_sr) (mrcGainSd_nonneg h_sd)
    (measurable_mrcGain_fn.comp (Measurable.of_eval hm_sr)).aemeasurable
    (measurable_mrcGain_fn.comp (Measurable.of_eval hm_sd)).aemeasurable
    (measurable_mrcGain_fn.comp (Measurable.of_eval hm_rd)).aemeasurable
    (iIndepFun_three_blocks hm_sr hm_sd hm_rd hindep
      measurable_mrcGain_fn measurable_mrcGain_fn measurable_mrcGain_fn)
    hcont_sd hcont_sr hcont_rd

/-! ### Intended-Domain Joint Nakagami-$m$ Channel Realization -/

private theorem hasLaw_coord_norm_nakagami {I : Type*} [Fintype I] (μ : I → Measure ℝ)
    [∀ idx, IsProbabilityMeasure (μ idx)] (idx : I) {m : ℕ} {Ω : ℝ}
    (hμ : μ idx = TauCeti.Probability.nakagamiMeasure m Ω) :
    HasLaw (fun ω : I → ℝ ↦ ‖(ω idx : ℂ)‖) (TauCeti.Probability.nakagamiMeasure m Ω)
      (Measure.pi μ) := by
  have hae : (fun x : ℝ ↦ ‖(x : ℂ)‖) =ᵐ[TauCeti.Probability.nakagamiMeasure m Ω] id := by
    filter_upwards [TauCeti.Probability.ae_pos_nakagamiMeasure m Ω] with x hx
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx, id_eq]
  have hm_norm : Measurable (fun x : ℝ ↦ ‖(x : ℂ)‖) :=
    Complex.continuous_ofReal.measurable.norm
  refine ⟨(hm_norm.comp (measurable_pi_apply idx)).aemeasurable, ?_⟩
  have hcomp : (fun ω : I → ℝ ↦ ‖(ω idx : ℂ)‖) =
      (fun x : ℝ ↦ ‖(x : ℂ)‖) ∘ (fun ω : I → ℝ ↦ ω idx) := rfl
  rw [hcomp, ← Measure.map_map hm_norm (measurable_pi_apply idx),
    (MeasureTheory.measurePreserving_eval μ idx).map_eq, hμ,
    Measure.map_congr hae, Measure.map_id]

/-- Joint inhabitation of the Nakagami-$m$ fading channel model: for any antenna counts
$N_r, N_d$, integer shape parameters $m_{sr}, m_{sd}, m_{rd} \ge 1$, and mean-square fading
gains $\Omega_{sr}, \Omega_{sd}, \Omega_{rd} > 0$, there exists a probability space supporting
mutually independent complex channel coefficients $h_{sr,i}, h_{sd,j}, h_{rd,k}$ whose
envelopes follow $\mathrm{Nakagami}(m_{sr}, \Omega_{sr})$, $\mathrm{Nakagami}(m_{sd}, \Omega_{sd})$,
and $\mathrm{Nakagami}(m_{rd}, \Omega_{rd})$, respectively. -/
theorem exists_nakagami_channel_model
    (N_r N_d m_sr m_sd m_rd : ℕ)
    (hm_sr : 1 ≤ m_sr) (hm_sd : 1 ≤ m_sd) (hm_rd : 1 ≤ m_rd)
    {Ω_sr Ω_sd Ω_rd : ℝ} (hΩ_sr : 0 < Ω_sr) (hΩ_sd : 0 < Ω_sd) (hΩ_rd : 0 < Ω_rd) :
    ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (P : Measure Ω₀) (_ : IsProbabilityMeasure P)
      (h_sr : Fin N_r → Ω₀ → ℂ) (h_sd : Fin N_d → Ω₀ → ℂ) (h_rd : Fin N_d → Ω₀ → ℂ),
      (∀ i, Measurable (h_sr i)) ∧
      (∀ j, Measurable (h_sd j)) ∧
      (∀ k, Measurable (h_rd k)) ∧
      (∀ i, HasLaw (fun ω ↦ ‖h_sr i ω‖) (TauCeti.Probability.nakagamiMeasure m_sr Ω_sr) P) ∧
      (∀ j, HasLaw (fun ω ↦ ‖h_sd j ω‖) (TauCeti.Probability.nakagamiMeasure m_sd Ω_sd) P) ∧
      (∀ k, HasLaw (fun ω ↦ ‖h_rd k ω‖) (TauCeti.Probability.nakagamiMeasure m_rd Ω_rd) P) ∧
      ProbabilityTheory.iIndepFun (Sum.elim h_sr (Sum.elim h_sd h_rd)) P := by
  let μ : Fin N_r ⊕ (Fin N_d ⊕ Fin N_d) → Measure ℝ :=
    Sum.elim (fun _ ↦ TauCeti.Probability.nakagamiMeasure m_sr Ω_sr)
      (Sum.elim (fun _ ↦ TauCeti.Probability.nakagamiMeasure m_sd Ω_sd)
        (fun _ ↦ TauCeti.Probability.nakagamiMeasure m_rd Ω_rd))
  have : ∀ idx : Fin N_r ⊕ (Fin N_d ⊕ Fin N_d), IsProbabilityMeasure (μ idx) := by
    intro idx
    rcases idx with _ | (_ | _)
    · exact TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure
        (Nat.cast_pos.mpr (by omega)) hΩ_sr
    · exact TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure
        (Nat.cast_pos.mpr (by omega)) hΩ_sd
    · exact TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure
        (Nat.cast_pos.mpr (by omega)) hΩ_rd
  refine ⟨(Fin N_r ⊕ (Fin N_d ⊕ Fin N_d)) → ℝ, inferInstance, Measure.pi μ, inferInstance,
    fun i ω ↦ (ω (Sum.inl i) : ℂ),
    fun j ω ↦ (ω (Sum.inr (Sum.inl j)) : ℂ),
    fun k ω ↦ (ω (Sum.inr (Sum.inr k)) : ℂ),
    fun _ ↦ Complex.continuous_ofReal.measurable.comp (measurable_pi_apply _),
    fun _ ↦ Complex.continuous_ofReal.measurable.comp (measurable_pi_apply _),
    fun _ ↦ Complex.continuous_ofReal.measurable.comp (measurable_pi_apply _),
    fun i ↦ hasLaw_coord_norm_nakagami μ (Sum.inl i) rfl,
    fun j ↦ hasLaw_coord_norm_nakagami μ (Sum.inr (Sum.inl j)) rfl,
    fun k ↦ hasLaw_coord_norm_nakagami μ (Sum.inr (Sum.inr k)) rfl,
    ?_⟩
  have hpi := ProbabilityTheory.iIndepFun_pi
    (ι := Fin N_r ⊕ (Fin N_d ⊕ Fin N_d)) (μ := μ)
    (X := fun _ (x : ℝ) ↦ (x : ℂ))
    (fun _ ↦ Complex.continuous_ofReal.measurable.aemeasurable)
  refine hpi.congr fun idx ↦ Filter.Eventually.of_forall fun ω ↦ ?_
  rcases idx with i | (j | k) <;> rfl

end Papers.arxiv_2011_11692
