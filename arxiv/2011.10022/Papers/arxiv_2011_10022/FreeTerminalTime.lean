module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahya Aghaee, William W. Hager, "The Switch
   Point Algorithm", arXiv:2011.10022 (2021 revision), https://arxiv.org/abs/2011.10022, DOI:
   https://doi.org/10.1137/21M1393315. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Papers.arxiv_2011_10022.Case2Derivative

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Reparam
import TauCeti.MeasureTheory.Function.MetricDerivative.Reparameterization
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Free Terminal Time Rescaling, Costate Adjoint Derivative, and Case 2 Generalization

Time-horizon rescaling `t = τ T` to `[0, 1]`, piecewise switched and generalized Hamiltonians,
Case 1 and Case 2 free-terminal-time costate equations and objective derivatives (`\label{free}`,
`\label{Ttheorem}`, `\label{coupledT}`), vanishing Hamiltonian optimality, and a counterexample
to the unrescaled Case 2 boundary condition (`arXiv:2011.10022`, Sec. 4) under standard axioms.

## Formalization notes
* `paper.tex` (`arXiv:2011.10022`), Sec. 4, lines 1379, 1381
  write Case 2 boundary conditions at `T` instead of `1` as in `(4.5)`; for `\bar{T} \ne 1`
  this falsifies lines 1389–1394 (`erratum_unrescaled_case2_terminalTime_boundary`).
-/

public section
namespace Papers.arxiv_2011_10022
open Asymptotics Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

section Rescaling
private lemma qmp_mul_right_Icc {b c : ℝ} (hc : 0 < c) : QuasiMeasurePreserving (· * c)
    (volume.restrict (Icc 0 b)) (volume.restrict (Icc 0 (b * c))) := by
  rw [show (· * c : ℝ → ℝ) = (c • ·) from funext fun _ ↦ mul_comm _ _]
  exact (Measure.quasiMeasurePreserving_smul volume hc.ne').restrict fun _ h ↦
    ⟨by simpa [smul_eq_mul, mul_comm c] using mul_le_mul_of_nonneg_right h.1 hc.le,
     by simpa [smul_eq_mul, mul_comm c] using mul_le_mul_of_nonneg_right h.2 hc.le⟩
/-- Equivalence of Mayer trajectories on `[0, T]` (`0 < T`) and `[0, 1]` under `t = τ * T`. -/
theorem isMayerTrajectory_rescaled_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Type*} {T : ℝ} (hT : 0 < T) (f : E → U → E) (U_set : Set U) (x₀ : E) (x : ℝ → E)
    (u : ℝ → U) : IsMayerTrajectory T f (fun _ ↦ U_set) x₀ x u ↔ IsMayerTrajectory 1
      (fun z v ↦ T • f z v) (fun _ ↦ U_set) x₀ (fun τ ↦ x (τ * T)) (fun τ ↦ u (τ * T)) := by
  have k := TauCeti.absolutelyContinuousOnInterval_comp_mul_add_iff x T 0 0 1
  simp only [mul_zero, mul_one, add_zero] at k
  have hac : AbsolutelyContinuousOnInterval x 0 T ↔
      AbsolutelyContinuousOnInterval (fun τ ↦ x (τ * T)) 0 1 := ⟨fun hx ↦ (k.mpr hx).congr
    fun _ _ ↦ by simp [mul_comm], fun hx ↦ k.mp (hx.congr fun _ _ ↦ by simp [mul_comm])⟩
  have hu : (∀ t ∈ Icc 0 T, u t ∈ U_set) ↔ ∀ τ ∈ Icc 0 1, u (τ * T) ∈ U_set :=
    ⟨fun m τ h ↦ m _ ⟨mul_nonneg h.1 hT.le, by simpa using mul_le_mul_of_nonneg_right h.2 hT.le⟩,
     fun m t ht ↦ by
       simpa only [div_mul_cancel₀ t hT.ne'] using
         m (t / T) ⟨div_nonneg ht.1 hT.le, (div_le_one hT).mpr ht.2⟩⟩
  have hq₁ : QuasiMeasurePreserving (· * T) (volume.restrict (Icc 0 1))
      (volume.restrict (Icc 0 T)) := by simpa only [one_mul] using qmp_mul_right_Icc (b := 1) hT
  have hq₂ : QuasiMeasurePreserving (· / T) (volume.restrict (Icc 0 T))
      (volume.restrict (Icc 0 1)) := by
    simpa only [div_eq_mul_inv, mul_inv_cancel₀ hT.ne'] using
      qmp_mul_right_Icc (b := T) (inv_pos.mpr hT)
  have hd : (∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt x (f (x t) (u t)) t) ↔
      ∀ᵐ τ ∂volume.restrict (Icc 0 1),
        HasDerivAt (fun r ↦ x (r * T)) (T • f (x (τ * T)) (u (τ * T))) τ :=
    ⟨fun m ↦ (hq₁.ae m).mono fun τ d ↦ d.scomp τ (by simpa using (hasDerivAt_id' τ).mul_const T),
      fun m ↦ (hq₂.ae m).mono fun t d ↦ by
        have hc := d.scomp t (by simpa only [one_div] using (hasDerivAt_id' t).div_const T)
        rwa [show ((fun r ↦ x (r * T)) ∘ (· / T)) = x from funext fun s ↦ by
          dsimp; rw [div_mul_cancel₀ s hT.ne'], div_mul_cancel₀ t hT.ne',
          inv_smul_smul₀ hT.ne'] at hc⟩
  simp only [isMayerTrajectory_iff, hT.le, zero_le_one' ℝ, true_and, zero_mul, hac, hu, hd]
/-- Terminal objective preservation under the time rescaling `t = τ * T`. -/
theorem rescaled_terminal_cost_eq {E α : Type*} (C : E → α) (x : ℝ → E) (T : ℝ) :
    C ((fun τ ↦ x (τ * T)) 1) = C (x T) := by dsimp only; rw [one_mul]
/-- Essential boundedness (`L^∞`) equivalence between `[0, T]` (`0 < T`) and `[0, 1]`. -/
theorem memLp_top_rescaled_iff {F : Type*} [NormedAddCommGroup F] {T : ℝ} (hT : 0 < T)
    (u : ℝ → F) : MemLp u ∞ (volume.restrict (Icc 0 T)) ↔
      MemLp (fun τ ↦ u (τ * T)) ∞ (volume.restrict (Icc 0 1)) := by
  have step {b c : ℝ} (hc : 0 < c) {v : ℝ → F}
      (hv : MemLp v ∞ (volume.restrict (Icc 0 (b * c)))) :
      MemLp (fun τ ↦ v (τ * c)) ∞ (volume.restrict (Icc 0 b)) := by
    have hq := qmp_mul_right_Icc (b := b) hc
    obtain ⟨M, hM⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp
      (by simpa only [eLpNorm_exponent_top hv.aestronglyMeasurable] using hv.eLpNorm_lt_top)
    exact memLp_top_of_bound (hv.aestronglyMeasurable.comp_quasiMeasurePreserving hq) M
      ((hq.ae hM).mono fun _ hτ ↦ NNReal.coe_le_coe.mpr hτ)
  refine ⟨fun hu ↦ step hT (by simpa only [one_mul] using hu), fun hu ↦ ?_⟩
  have h := step (b := T) (inv_pos.mpr hT) (by simpa only [mul_inv_cancel₀ hT.ne'] using hu)
  rwa [show (fun τ ↦ u (τ * T⁻¹ * T)) = u from funext fun _ ↦
    congrArg u (by field_simp [hT.ne'])] at h
end Rescaling

section PiecewiseHamiltonians
/-- Active subinterval mode index `j : Fin (k + 1)` at time `τ` for schedule `s`. -/
noncomputable def activeSwitchMode {k : ℕ} (s : Fin (k + 2) → ℝ) (τ : ℝ) : Fin (k + 1) :=
  @dite _ (∃ j : Fin (k + 1), s j.castSucc ≤ τ ∧ τ < s j.succ) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ Fin.last k)
/-- Definitional unfolding of `activeSwitchMode`. -/
theorem activeSwitchMode_def {k : ℕ} (s : Fin (k + 2) → ℝ) : activeSwitchMode s = fun τ ↦
    @dite _ (∃ j : Fin (k + 1), s j.castSucc ≤ τ ∧ τ < s j.succ) (Classical.propDecidable _)
      (fun h ↦ Classical.choose h) (fun _ ↦ Fin.last k) := by rfl
/-- On `(s j.castSucc, s j.succ)` of a monotone schedule `s`, `activeSwitchMode s τ = j`. -/
theorem activeSwitchMode_of_mem_Ioo {k : ℕ} {s : Fin (k + 2) → ℝ} (hs : Monotone s)
    {j : Fin (k + 1)} {τ : ℝ} (hτ : τ ∈ Ioo (s j.castSucc) (s j.succ)) :
    activeSwitchMode s τ = j := by
  rw [activeSwitchMode_def]; dsimp only; split_ifs with hex
  · rcases lt_trichotomy (Classical.choose hex) j with h | rfl | h
    · exact absurd ((Classical.choose_spec hex).2.trans_le
        ((hs (Fin.succ_le_castSucc_iff.mpr h)).trans hτ.1.le)) (lt_irrefl _)
    · rfl
    · exact absurd (hτ.2.trans_le ((hs (Fin.succ_le_castSucc_iff.mpr h)).trans
        (Classical.choose_spec hex).1)) (lt_irrefl _)
  · exact absurd ⟨j, hτ.1.le, hτ.2⟩ hex
variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Piecewise switched Hamiltonian `H(x(τ), p(τ), τ) = H_j(x(τ), p(τ), τ)` along schedule `s`. -/
noncomputable def piecewiseSwitchedHamiltonian (s : Fin (k + 2) → ℝ)
    (f : Fin (k + 1) → E → ℝ → E) (x : ℝ → E) (p : ℝ → (E →L[ℝ] ℝ)) (τ : ℝ) : ℝ :=
  switchedHamiltonian f (activeSwitchMode s τ) (x τ) (p τ) τ
/-- Definitional unfolding of `piecewiseSwitchedHamiltonian`. -/
theorem piecewiseSwitchedHamiltonian_def (s : Fin (k + 2) → ℝ) (f : Fin (k + 1) → E → ℝ → E)
    (x : ℝ → E) (p : ℝ → (E →L[ℝ] ℝ)) : piecewiseSwitchedHamiltonian s f x p =
    fun τ ↦ switchedHamiltonian f (activeSwitchMode s τ) (x τ) (p τ) τ := by rfl
/-- Pointwise evaluation of `piecewiseSwitchedHamiltonian`. -/
@[simp, grind =] theorem piecewiseSwitchedHamiltonian_apply (s : Fin (k + 2) → ℝ)
    (f : Fin (k + 1) → E → ℝ → E) (x : ℝ → E) (p : ℝ → (E →L[ℝ] ℝ)) (τ : ℝ) :
    piecewiseSwitchedHamiltonian s f x p τ = p τ (f (activeSwitchMode s τ) (x τ) τ) := by
  simp only [piecewiseSwitchedHamiltonian_def, switchedHamiltonian_apply]
/-- Agreement of `piecewiseSwitchedHamiltonian` with `switchedHamiltonian` on `(s_j, s_{j+1})`. -/
theorem piecewiseSwitchedHamiltonian_eq_of_mem_Ioo {a b : ℝ} {s : Fin (k + 2) → ℝ}
    (hs : IsOrderedPartition a b s) (f : Fin (k + 1) → E → ℝ → E) (x : ℝ → E)
    (p : ℝ → (E →L[ℝ] ℝ)) {j : Fin (k + 1)} {τ : ℝ} (hτ : τ ∈ Ioo (s j.castSucc) (s j.succ)) :
    piecewiseSwitchedHamiltonian s f x p τ = switchedHamiltonian f j (x τ) (p τ) τ := by
  rw [piecewiseSwitchedHamiltonian_apply, activeSwitchMode_of_mem_Ioo hs.monotone hτ,
    switchedHamiltonian_apply]
/-- Subinterval decomposition of `∫ τ in 0..1, piecewiseSwitchedHamiltonian s f x p τ`. -/
theorem integral_piecewiseSwitchedHamiltonian_eq_sum {s : Fin (k + 2) → ℝ}
    {f : Fin (k + 1) → E → ℝ → E} {x : ℝ → E} {p : ℝ → (E →L[ℝ] ℝ)}
    (hs : IsOrderedPartition 0 1 s) (hint : ∀ j : Fin (k + 1), IntervalIntegrable
      (fun τ ↦ switchedHamiltonian f j (x τ) (p τ) τ) volume (s j.castSucc) (s j.succ)) :
    ∫ τ in (0 : ℝ)..1, piecewiseSwitchedHamiltonian s f x p τ = ∑ j : Fin (k + 1),
      ∫ τ in (s j.castSucc)..(s j.succ), switchedHamiltonian f j (x τ) (p τ) τ := by
  have heq (j : Fin (k + 1)) : EqOn (fun τ ↦ switchedHamiltonian f j (x τ) (p τ) τ)
      (piecewiseSwitchedHamiltonian s f x p) (Ioo (s j.castSucc) (s j.succ)) :=
    fun _ hτ ↦ (piecewiseSwitchedHamiltonian_eq_of_mem_Ioo hs f x p hτ).symm
  let c (i : ℕ) : ℝ := s ⟨min i (k + 1), Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hcl {i : ℕ} (hi : i < k + 1) : c i = s (Fin.castSucc ⟨i, hi⟩) :=
    congrArg s (Fin.ext (Nat.min_eq_left hi.le))
  have hcr {i : ℕ} (hi : i < k + 1) : c (i + 1) = s (Fin.succ ⟨i, hi⟩) :=
    congrArg s (Fin.ext (Nat.min_eq_left hi))
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := c)
    (n := k + 1) fun i hi ↦ by rw [hcl hi, hcr hi]; exact
      (hint ⟨i, hi⟩).congr_uIoo ((uIoo_of_le (hs.castSucc_le_succ ⟨i, hi⟩)).symm ▸ heq _)
  rw [← (by simpa [c] using hs.zero_eq : c 0 = 0), ← ((congrArg s (Fin.ext
    (min_self (k + 1)))).trans hs.last_eq : c (k + 1) = 1), ← hsum, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [hcl j.2, hcr j.2]
    exact intervalIntegral.integral_congr_Ioo_of_le (hs.castSucc_le_succ j) (heq j).symm
/-- Piecewise Case 2 generalized Hamiltonian `𝓗(x(τ), p(τ), y(τ), τ)` along schedule `s`. -/
noncomputable def piecewiseGeneralizedHamiltonian (s : Fin (k + 2) → ℝ)
    (f : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → E)
    (f_x : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → (E →L[ℝ] E))
    (x : ℝ → E) (p y₁ : ℝ → (E →L[ℝ] ℝ)) (y₂ : ℝ → ((E →L[ℝ] ℝ) →L[ℝ] ℝ)) (τ : ℝ) : ℝ :=
  generalizedHamiltonian f f_x (activeSwitchMode s τ) (x τ) (p τ) (y₁ τ) (y₂ τ) τ
/-- Definitional unfolding of `piecewiseGeneralizedHamiltonian`. -/
theorem piecewiseGeneralizedHamiltonian_def (s : Fin (k + 2) → ℝ)
    (f : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → E)
    (f_x : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → (E →L[ℝ] E))
    (x : ℝ → E) (p y₁ : ℝ → (E →L[ℝ] ℝ)) (y₂ : ℝ → ((E →L[ℝ] ℝ) →L[ℝ] ℝ)) :
    piecewiseGeneralizedHamiltonian s f f_x x p y₁ y₂ = fun τ ↦
      generalizedHamiltonian f f_x (activeSwitchMode s τ) (x τ) (p τ) (y₁ τ) (y₂ τ) τ := by rfl
/-- Pointwise evaluation of `piecewiseGeneralizedHamiltonian`. -/
@[simp, grind =] theorem piecewiseGeneralizedHamiltonian_apply (s : Fin (k + 2) → ℝ)
    (f : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → E)
    (f_x : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → (E →L[ℝ] E))
    (x : ℝ → E) (p y₁ : ℝ → (E →L[ℝ] ℝ)) (y₂ : ℝ → ((E →L[ℝ] ℝ) →L[ℝ] ℝ)) (τ : ℝ) :
    piecewiseGeneralizedHamiltonian s f f_x x p y₁ y₂ τ = y₁ τ (f (activeSwitchMode s τ)
      (x τ) (p τ) τ) - y₂ τ ((p τ).comp (f_x (activeSwitchMode s τ) (x τ) (p τ) τ)) := by
  simp only [piecewiseGeneralizedHamiltonian_def, generalizedHamiltonian_apply]
/-- Evaluating `piecewiseSwitchedHamiltonian` on `case2CoupledField` gives `𝓗`. -/
theorem piecewiseSwitchedHamiltonian_case2CoupledField (s : Fin (k + 2) → ℝ)
    (f : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → E)
    (f_x : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → (E →L[ℝ] E))
    (x : ℝ → E) (p y₁ : ℝ → (E →L[ℝ] ℝ)) (y₂ : ℝ → ((E →L[ℝ] ℝ) →L[ℝ] ℝ)) (τ : ℝ) :
    piecewiseSwitchedHamiltonian s (case2CoupledField f f_x) (fun r ↦ (x r, p r))
        (fun r ↦ (y₁ r).coprod (y₂ r)) τ =
      piecewiseGeneralizedHamiltonian s f f_x x p y₁ y₂ τ := by simp [sub_eq_add_neg]
/-- Subinterval agreement of `piecewiseGeneralizedHamiltonian` on `(s_j, s_{j+1})`. -/
theorem piecewiseGeneralizedHamiltonian_eq_of_mem_Ioo {a b : ℝ} {s : Fin (k + 2) → ℝ}
    (hs : IsOrderedPartition a b s) (f : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → E)
    (f_x : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → (E →L[ℝ] E))
    (x : ℝ → E) (p y₁ : ℝ → (E →L[ℝ] ℝ)) (y₂ : ℝ → ((E →L[ℝ] ℝ) →L[ℝ] ℝ))
    {j : Fin (k + 1)} {τ : ℝ} (hτ : τ ∈ Ioo (s j.castSucc) (s j.succ)) :
    piecewiseGeneralizedHamiltonian s f f_x x p y₁ y₂ τ =
      generalizedHamiltonian f f_x j (x τ) (p τ) (y₁ τ) (y₂ τ) τ := by
  rw [piecewiseGeneralizedHamiltonian_apply, activeSwitchMode_of_mem_Ioo hs.monotone hτ,
    generalizedHamiltonian_apply]
/-- Subinterval decomposition of `∫ τ in 0..1, piecewiseGeneralizedHamiltonian`. -/
theorem integral_piecewiseGeneralizedHamiltonian_eq_sum {s : Fin (k + 2) → ℝ}
    {f : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → E}
    {f_x : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → (E →L[ℝ] E)} {x : ℝ → E}
    {p y₁ : ℝ → (E →L[ℝ] ℝ)} {y₂ : ℝ → ((E →L[ℝ] ℝ) →L[ℝ] ℝ)} (hs : IsOrderedPartition 0 1 s)
    (hint : ∀ j : Fin (k + 1), IntervalIntegrable (fun τ ↦ generalizedHamiltonian f f_x j
      (x τ) (p τ) (y₁ τ) (y₂ τ) τ) volume (s j.castSucc) (s j.succ)) :
    ∫ τ in (0 : ℝ)..1, piecewiseGeneralizedHamiltonian s f f_x x p y₁ y₂ τ = ∑ j : Fin (k + 1),
      ∫ τ in (s j.castSucc)..(s j.succ),
        generalizedHamiltonian f f_x j (x τ) (p τ) (y₁ τ) (y₂ τ) τ := by
  simp_rw [← piecewiseSwitchedHamiltonian_case2CoupledField,
    ← switchedHamiltonian_case2CoupledField] at hint ⊢
  exact integral_piecewiseSwitchedHamiltonian_eq_sum hs hint
end PiecewiseHamiltonians

section FreeTerminalTimeCase1
private lemma fderiv_const_smul_all {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (c : ℝ) (g : X → Y) (x : X) :
    fderiv ℝ (fun z ↦ c • g z) x = c • fderiv ℝ g x := by
  rcases eq_or_ne c 0 with rfl | hc; · simp
  let _ := invertibleOfNonzero hc; exact fderiv_const_smul_of_invertible (f := g) (x := x) c
variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Solution predicate for the Case 1 free-terminal-time backward linear costate ODE. -/
def IsTerminalTimeCostateSol (s : Fin (k + 2) → ℝ) (C : E → ℝ) (T_bar : ℝ)
    (f : Fin (k + 1) → E → ℝ → E) (x_bar : ℝ → E) (p : ℝ → (E →L[ℝ] ℝ)) : Prop :=
  IsSwitchedDualCostateSol s (fun j τ ↦ T_bar • case1Linearization f x_bar j τ)
    (fderiv ℝ C (x_bar (s (Fin.last (k + 1))))) p
/-- Definitional unfolding of `IsTerminalTimeCostateSol`. -/
theorem isTerminalTimeCostateSol_def (s : Fin (k + 2) → ℝ) (C : E → ℝ) (T_bar : ℝ)
    (f : Fin (k + 1) → E → ℝ → E) (x_bar : ℝ → E) (p : ℝ → (E →L[ℝ] ℝ)) :
    IsTerminalTimeCostateSol s C T_bar f x_bar p = IsSwitchedDualCostateSol s
      (fun j τ ↦ T_bar • case1Linearization f x_bar j τ)
      (fderiv ℝ C (x_bar (s (Fin.last (k + 1))))) p := by rfl
/-- Characterization of `IsTerminalTimeCostateSol` via `IsSwitchedDualCostateSol`. -/
@[simp, grind =] theorem isTerminalTimeCostateSol_iff {s : Fin (k + 2) → ℝ} {C : E → ℝ}
    {T_bar : ℝ} {f : Fin (k + 1) → E → ℝ → E} {x_bar : ℝ → E} {p : ℝ → (E →L[ℝ] ℝ)} :
    IsTerminalTimeCostateSol s C T_bar f x_bar p ↔ IsSwitchedDualCostateSol s
      (fun j τ ↦ T_bar • case1Linearization f x_bar j τ)
      (fderiv ℝ C (x_bar (s (Fin.last (k + 1))))) p := Iff.rfl

section Case1Aux
variable {ρ L T_bar : ℝ} {s : Fin (k + 2) → ℝ} {C : E → ℝ} {f : Fin (k + 1) → E → ℝ → E}
  {x₀ : E} {x_bar : ℝ → E} {p : ℝ → (E →L[ℝ] ℝ)}
/-- Existence and uniqueness of `IsTerminalTimeCostateSol` under a.e. strong measurability. -/
theorem exists_terminalTimeCostateSol_of_aestronglyMeasurable (C : E → ℝ)
    (hs : IsOrderedPartition 0 1 s) (hρ : 0 < ρ) (hL : 0 ≤ L)
    (hf_lip : ∀ j : Fin (k + 1), ∀ τ ∈ Icc (s j.castSucc) (s j.succ),
      LipschitzOnWith (Real.toNNReal L) (fun χ ↦ f j χ τ) (Metric.closedBall (x_bar τ) ρ))
    (hmeas : ∀ j : Fin (k + 1), AEStronglyMeasurable (case1Linearization f x_bar j)
      (volume.restrict (Icc (s j.castSucc) (s j.succ)))) :
    ∃ p : ℝ → (E →L[ℝ] ℝ), IsTerminalTimeCostateSol s C T_bar f x_bar p ∧ ∀ q : ℝ → (E →L[ℝ] ℝ),
      IsTerminalTimeCostateSol s C T_bar f x_bar q → EqOn q p (Icc 0 1) := by
  have hA j : AEStronglyMeasurable (fun τ ↦ T_bar • case1Linearization f x_bar j τ)
      (volume.restrict (Icc (s j.castSucc) (s j.succ))) := (hmeas j).const_smul T_bar
  simpa only [isTerminalTimeCostateSol_iff] using exists_switchedDualCostateSol hs hA
    (fun j ↦ (integrableOn_const (C := |T_bar| * L) (hs := measure_Icc_lt_top.ne)).mono'
      (hA j).norm <| (ae_restrict_mem measurableSet_Icc).mono fun τ hτ ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _), norm_smul, Real.norm_eq_abs,
          case1Linearization_apply]
        exact mul_le_mul_of_nonneg_left ((norm_fderiv_le_of_lipschitzOn ℝ
          (Metric.closedBall_mem_nhds (x_bar τ) hρ) (hf_lip j τ hτ)).trans_eq
          (Real.coe_toNNReal L hL)) (abs_nonneg T_bar))
    (fderiv ℝ C (x_bar (s (Fin.last (k + 1)))))
/-- Global existence and uniqueness of `IsTerminalTimeCostateSol` under `HasStateRegularity`. -/
theorem exists_terminalTimeCostateSol_of_hasStateRegularity (C : E → ℝ) (hs : IsSwitchSchedule 1 s)
    (hx_bar : IsSwitchedIVPSol s (fun j z τ ↦ T_bar • f j z τ) x₀ x_bar)
    (hreg : HasStateRegularity s f x_bar) :
    ∃ p : ℝ → (E →L[ℝ] ℝ), IsTerminalTimeCostateSol s C T_bar f x_bar p ∧ ∀ q : ℝ → (E →L[ℝ] ℝ),
      IsTerminalTimeCostateSol s C T_bar f x_bar q → EqOn q p (Icc 0 1) := by
  obtain ⟨ρ', L', s_m, s_p, hρ', hL', hb, hcd, hlip⟩ := hasStateRegularity_iff.mp hreg
  have hiff {q} : IsTerminalTimeCostateSol s C T_bar f x_bar q ↔
      IsCase1CostateSol s C (fun j z τ ↦ T_bar • f j z τ) x_bar q := by
    rw [isTerminalTimeCostateSol_iff, isCase1CostateSol_iff, show case1Linearization
      (fun j z τ ↦ T_bar • f j z τ) x_bar = fun j τ ↦ T_bar • case1Linearization f x_bar j τ
      from funext fun _ ↦ funext fun _ ↦ by
        simp [case1Linearization_apply, fderiv_const_smul_all]]
  simpa only [hiff] using exists_case1CostateSol C hs hx_bar (hasStateRegularity_iff.mpr
    ⟨ρ', |T_bar| * L', s_m, s_p, hρ', mul_nonneg (abs_nonneg _) hL', hb,
     fun j q hq ↦ (hcd j q hq).const_smul T_bar,
     fun j t ht ↦ LipschitzOnWith.of_dist_le_mul fun χ₁ hχ₁ χ₂ hχ₂ ↦ by
       have hd := (hlip j t ht).dist_le_mul χ₁ hχ₁ χ₂ hχ₂
       rw [Real.coe_toNNReal L' hL', dist_eq_norm, dist_eq_norm] at hd
       rw [Real.coe_toNNReal _ (mul_nonneg (abs_nonneg _) hL'), dist_eq_norm, dist_eq_norm,
         fderiv_const_smul_all, fderiv_const_smul_all, ← smul_sub, norm_smul, Real.norm_eq_abs,
         mul_assoc]; exact mul_le_mul_of_nonneg_left hd (abs_nonneg T_bar)⟩)
omit [NormedSpace ℝ E] in
private lemma exists_tube_norm_bound {F : Type*} [NormedAddCommGroup F]
    {g : Fin (k + 1) → E → ℝ → F} (hs : IsOrderedPartition 0 1 s)
    (hx_c : ContinuousOn x_bar (Icc 0 1)) (hρ : 0 < ρ) (hL : 0 ≤ L)
    (hg_cont : ∀ j : Fin (k + 1), ContinuousOn (fun q : E × ℝ ↦ g j q.1 q.2)
      (stateTube x_bar ρ (s j.castSucc) (s j.succ)))
    (hg_lip : ∀ j : Fin (k + 1), ∀ τ ∈ Icc (s j.castSucc) (s j.succ),
      LipschitzOnWith (Real.toNNReal L) (fun χ ↦ g j χ τ) (Metric.closedBall (x_bar τ) ρ)) :
    ∃ M_g : ℝ, 0 ≤ M_g ∧ ∀ j : Fin (k + 1),
      ∀ q ∈ stateTube x_bar ρ (s j.castSucc) (s j.succ), ‖g j q.1 q.2‖ ≤ M_g := by
  choose m hm using fun j : Fin (k + 1) ↦ isCompact_Icc.exists_bound_of_continuousOn
    ((hg_cont j).comp ((hx_c.mono (Icc_subset_Icc (hs.mem_Icc _).1 (hs.mem_Icc _).2)).prodMk
      continuousOn_id) fun τ hτ ↦ mem_stateTube_iff.mpr ⟨hτ, Metric.mem_closedBall_self hρ.le⟩)
  refine ⟨(∑ j, max (m j) 0) + L * ρ, add_nonneg (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)
    (mul_nonneg hL hρ.le), fun j q hq ↦ ?_⟩
  obtain ⟨hτ, hχ⟩ := mem_stateTube_iff.mp hq
  have hlg := (hg_lip j q.2 hτ).dist_le_mul q.1 hχ (x_bar q.2) (Metric.mem_closedBall_self hρ.le)
  rw [Real.coe_toNNReal L hL, dist_eq_norm, dist_eq_norm] at hlg
  exact (norm_le_norm_add_norm_sub' _ (g j (x_bar q.2) q.2)).trans (add_le_add
    ((hm j q.2 hτ).trans ((le_max_left _ _).trans (Finset.single_le_sum
      (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ j))))
    (hlg.trans (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hχ) hL)))
/-- Integration-by-parts defect identity for a rescaled switched solution `x` paired with `p`. -/
theorem rescaled_defect_ibp_identity {T : ℝ} {x : ℝ → E} (hs : IsOrderedPartition 0 1 s)
    (hx : IsSwitchedIVPSol s (fun j z τ ↦ T • f j z τ) x₀ x)
    (hp : IsTerminalTimeCostateSol s C T_bar f x_bar p) :
    p 0 x₀ - p 1 (x 1) + ∑ j : Fin (k + 1), ∫ τ in (s j.castSucc)..(s j.succ),
      (T * switchedHamiltonian f j (x τ) (p τ) τ -
        T_bar * p τ (case1Linearization f x_bar j τ (x τ))) = 0 := by
  have hx_lin : IsSwitchedLinearIVPSol s (fun j τ ↦ T_bar • case1Linearization f x_bar j τ)
      (fun j τ ↦ T • f j (x τ) τ - T_bar • case1Linearization f x_bar j τ (x τ)) x₀ x :=
    isSwitchedLinearIVPSol_iff.mpr ⟨hx.absolutelyContinuousOnInterval, hx.initial_eq, fun j ↦
      (hx.ae_hasDerivAt_subinterval j).mono fun _ hd ↦ by
        simpa only [FunLike.coe_smul, Pi.smul_apply, add_sub_cancel]⟩
  have hibp := switched_dual_pairing_sub_eq_sum_integral hs hx_lin
    (isTerminalTimeCostateSol_iff.mp hp)
  simp_rw [map_sub, map_smul, smul_eq_mul, ← switchedHamiltonian_apply] at hibp
  rw [show x 0 = x₀ from hs.zero_eq ▸ hx.initial_eq] at hibp; linarith
private lemma tendsto_inv_sub_fderiv_rem {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {x₁ : E} {γ : ℝ → E} {K : ℝ} (hd : DifferentiableAt ℝ g x₁)
    (hbnd : ∀ᶠ T in 𝓝 T_bar, ‖γ T - x₁‖ ≤ K * |T - T_bar|) :
    Tendsto γ (𝓝[≠] T_bar) (𝓝 x₁) ∧ Tendsto (fun T ↦
      (T - T_bar)⁻¹ • (g (γ T) - g x₁ - fderiv ℝ g x₁ (γ T - x₁))) (𝓝[≠] T_bar) (𝓝 0) := by
  have hO : (fun T ↦ γ T - x₁) =O[𝓝[≠] T_bar] (fun T ↦ T - T_bar) := isBigO_iff.mpr
    ⟨K, (hbnd.filter_mono nhdsWithin_le_nhds).mono fun _ h ↦ by rwa [Real.norm_eq_abs]⟩
  have hγ := tendsto_sub_nhds_zero_iff.mp (hO.trans_tendsto (by
    simpa only [sub_self] using ((continuous_sub_right T_bar).continuousAt
      (x := T_bar)).tendsto.mono_left nhdsWithin_le_nhds))
  exact ⟨hγ, ((hd.hasFDerivAt.isLittleO.comp_tendsto hγ).trans_isBigO
    hO).tendsto_inv_smul_nhds_zero⟩
end Case1Aux

section Case1Main
variable [CompleteSpace E] {ρ L T_bar : ℝ} {s : Fin (k + 2) → ℝ} {C : E → ℝ}
  {f : Fin (k + 1) → E → ℝ → E} {x₀ : E} {x_bar : ℝ → E} {p : ℝ → (E →L[ℝ] ℝ)}
  (hs : IsSwitchSchedule 1 s) (hx_bar : IsSwitchedIVPSol s (fun j z τ ↦ T_bar • f j z τ) x₀ x_bar)
  (hρ : 0 < ρ) (hL : 0 ≤ L) (hf_cont : ∀ j : Fin (k + 1), ContinuousOn
    (fun q : E × ℝ ↦ f j q.1 q.2) (stateTube x_bar ρ (s j.castSucc) (s j.succ)))
  (hf_lip : ∀ j : Fin (k + 1), ∀ τ ∈ Icc (s j.castSucc) (s j.succ),
    LipschitzOnWith (Real.toNNReal L) (fun χ ↦ f j χ τ) (Metric.closedBall (x_bar τ) ρ))
include hs hx_bar hρ hL hf_cont hf_lip in
/-- Existence, `[0, 1]` uniqueness, tube invariance, and `|T - T_bar|` stability near `T_bar`. -/
theorem eventually_exists_rescaledSwitchedIVPSol :
    ∃ K_x : ℝ, 0 ≤ K_x ∧ ∀ᶠ T in 𝓝 T_bar,
      ∃ y : ℝ → E, IsSwitchedIVPSol s (fun j z τ ↦ T • f j z τ) x₀ y ∧
        (∀ τ ∈ Icc 0 1, y τ ∈ Metric.closedBall (x_bar τ) ρ) ∧
        (∀ z : ℝ → E, IsSwitchedIVPSol s (fun j z τ ↦ T • f j z τ) x₀ z → EqOn z y (Icc 0 1)) ∧
        (∀ τ ∈ Icc 0 1, ‖y τ - x_bar τ‖ ≤ K_x * |T - T_bar|) := by
  obtain ⟨M_f, _, hf_bdd⟩ := exists_tube_norm_bound hs.isOrderedPartition
    (hx_bar.continuousOn hs.isOrderedPartition) hρ hL hf_cont hf_lip
  let F_ext : Fin (k + 1) → (E × ℝ) → ℝ → (E × ℝ) := fun j q τ ↦ (q.2 • f j q.1 τ, 0)
  let X_bar : ℝ → E × ℝ := fun τ ↦ (x_bar τ, T_bar); let L_ext := (|T_bar| + ρ) * L + M_f
  have hL_ext : 0 ≤ L_ext := by positivity
  have hac_c (c : ℝ) :
      AbsolutelyContinuousOnInterval (fun _ ↦ c) (s 0) (s (Fin.last (k + 1))) :=
    (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval
  have hX_bar : IsSwitchedIVPSol s F_ext (x₀, T_bar) X_bar := isSwitchedIVPSol_iff.mpr
    ⟨hx_bar.absolutelyContinuousOnInterval.prodMk (hac_c T_bar), Prod.ext hx_bar.initial_eq rfl,
     fun j ↦ (hx_bar.ae_hasDerivAt_subinterval j).mono fun τ d ↦ d.prodMk (hasDerivAt_const τ _)⟩
  have hball {q : E × ℝ} {τ : ℝ} (hq : q ∈ Metric.closedBall (X_bar τ) ρ) :
      q.1 ∈ Metric.closedBall (x_bar τ) ρ ∧ |q.2 - T_bar| ≤ ρ := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hq ⊢
    exact ⟨(norm_fst_le (q - X_bar τ)).trans hq, (norm_snd_le (q - X_bar τ)).trans hq⟩
  have hF_cont (j : Fin (k + 1)) : ContinuousOn (fun r : (E × ℝ) × ℝ ↦ F_ext j r.1 r.2)
      {r : (E × ℝ) × ℝ | r.2 ∈ Icc (s j.castSucc) (s j.succ) ∧
        r.1 ∈ Metric.closedBall (X_bar r.2) ρ} := by
    refine ((continuous_snd.comp continuous_fst).continuousOn.smul ((hf_cont j).comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousOn ?_)).prodMk
      continuousOn_const
    exact fun r hr ↦ mem_stateTube_iff.mpr ⟨hr.1, (hball hr.2).1⟩
  have hF_lip (j : Fin (k + 1)) (τ : ℝ) (hτ : τ ∈ Icc (s j.castSucc) (s j.succ)) :
      LipschitzOnWith (Real.toNNReal L_ext) (fun q ↦ F_ext j q τ)
        (Metric.closedBall (X_bar τ) ρ) := by
    refine LipschitzOnWith.of_dist_le_mul fun q₁ hq₁ q₂ hq₂ ↦ ?_
    rw [Real.coe_toNNReal L_ext hL_ext, dist_eq_norm, dist_eq_norm]
    have hq₁_2 : |q₁.2| ≤ |T_bar| + ρ := by
      simpa only [sub_add_cancel, add_comm ρ] using
        (abs_add_le (q₁.2 - T_bar) T_bar).trans (add_le_add_left (hball hq₁).2 |T_bar|)
    have hdf := (hf_lip j τ hτ).dist_le_mul q₁.1 (hball hq₁).1 q₂.1 (hball hq₂).1
    rw [Real.coe_toNNReal L hL, dist_eq_norm, dist_eq_norm] at hdf
    have h1 : ‖q₁.2 • (f j q₁.1 τ - f j q₂.1 τ)‖ ≤ (|T_bar| + ρ) * L * ‖q₁ - q₂‖ := by
      rw [norm_smul, Real.norm_eq_abs]; exact (mul_le_mul hq₁_2 (hdf.trans
        (mul_le_mul_of_nonneg_left (norm_fst_le (q₁ - q₂)) hL)) (norm_nonneg _)
        (by positivity)).trans_eq (by ring)
    have h2 : ‖(q₁.2 - q₂.2) • f j q₂.1 τ‖ ≤ M_f * ‖q₁ - q₂‖ := by
      rw [norm_smul, Real.norm_eq_abs]; exact (mul_le_mul (norm_snd_le (q₁ - q₂)) (hf_bdd j
        (q₂.1, τ) (mem_stateTube_iff.mpr ⟨hτ, (hball hq₂).1⟩)) (norm_nonneg _)
        (norm_nonneg _)).trans_eq (mul_comm _ _)
    rw [show F_ext j q₁ τ - F_ext j q₂ τ = (q₁.2 • (f j q₁.1 τ - f j q₂.1 τ) +
        (q₁.2 - q₂.2) • f j q₂.1 τ, (0 : ℝ)) by ext <;> simp [F_ext]; module]
    rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
    exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by dsimp [L_ext]; ring)
  let K_x := Real.exp L_ext; refine ⟨K_x, Real.exp_nonneg _, ?_⟩
  filter_upwards [Metric.ball_mem_nhds T_bar (div_pos hρ (by positivity : 0 < K_x + 1))]
    with T hTb
  rw [Metric.mem_ball, Real.dist_eq] at hTb
  have hlt : Real.exp (L_ext * 1) * ‖(x₀, T_bar) - (x₀, T)‖ < ρ := by
    rw [mul_one, show ‖(x₀, T_bar) - (x₀, T)‖ = |T - T_bar| by simp [Prod.norm_def, abs_sub_comm]]
    exact (mul_le_mul_of_nonneg_right (by linarith : K_x ≤ K_x + 1) (abs_nonneg _)).trans_lt
      ((lt_div_iff₀' (by positivity)).mp hTb)
  obtain ⟨Y, hYs, hYt, hYp, hYu⟩ := exists_switchedIVPSol_of_tubeLipschitz (y₀ := (x₀, T))
    hs hX_bar hρ hL_ext hF_cont hF_lip hlt.le
  let π₁ := ContinuousLinearMap.fst ℝ E ℝ; let π₂ := ContinuousLinearMap.snd ℝ E ℝ
  have hY2 {τ : ℝ} (hτ : τ ∈ Icc 0 1) : (Y τ).2 = T := by
    have h := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      zero_le_one (integrableOn_zero : IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Icc 0 1))).mp
      ⟨by simpa only [hs.zero_eq, hs.last_eq] using
          π₂.lipschitzWith.comp_absolutelyContinuousOnInterval hYs.absolutelyContinuousOnInterval,
        hs.isOrderedPartition.ae_restrict_Icc_iff.mpr fun j ↦
          (hYs.ae_hasDerivAt_subinterval j).mono fun r hd ↦ by
            simpa [π₂] using π₂.hasFDerivAt.comp_hasDerivAt r hd⟩ τ hτ
    simpa [π₂, show (Y 0).2 = T by rw [← hs.zero_eq, hYs.initial_eq]] using h
  refine ⟨fun τ ↦ (Y τ).1, isSwitchedIVPSol_iff.mpr
    ⟨π₁.lipschitzWith.comp_absolutelyContinuousOnInterval hYs.absolutelyContinuousOnInterval,
      congrArg Prod.fst hYs.initial_eq, fun j ↦ (ae_restrict_iff' measurableSet_Icc).mpr <|
        ((ae_restrict_iff' measurableSet_Icc).mp (hYs.ae_hasDerivAt_subinterval j)).mono
          fun τ hd hτ ↦ (π₁.hasFDerivAt.comp_hasDerivAt τ (hd hτ)).congr_deriv (by
            simp [π₁, F_ext, hY2 ⟨(hs.mem_Icc _).1.trans hτ.1, hτ.2.trans (hs.mem_Icc _).2⟩])⟩,
    fun τ hτ ↦ (hball (hYt τ hτ)).1, fun z hz τ hτ ↦ congrArg Prod.fst (hYu hlt (fun r ↦ (z r, T))
      (isSwitchedIVPSol_iff.mpr ⟨hz.absolutelyContinuousOnInterval.prodMk (hac_c T),
        Prod.ext hz.initial_eq rfl, fun j ↦ (hz.ae_hasDerivAt_subinterval j).mono fun r hd ↦
          hd.prodMk (hasDerivAt_const r T)⟩) hτ), fun τ hτ ↦ ?_⟩
  have hbY := (hYp Y hYs hYt).1 τ hτ
  rw [show ‖(x₀, T) - (x₀, T_bar)‖ = |T - T_bar| by simp [Prod.norm_def]] at hbY
  exact (norm_fst_le (Y τ - X_bar τ)).trans (hbY.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hτ.2 hL_ext))
    (abs_nonneg _)))
include hs hx_bar hρ hL hf_cont hf_lip in
private lemma eventually_isSwitchedIVPSol_rescaled_switchedTrajectory : ∀ᶠ T in 𝓝 T_bar,
    IsSwitchedIVPSol s (fun j z τ ↦ T • f j z τ) x₀ (switchedTrajectory
      (fun j z τ ↦ T • f j z τ) x₀ s) := by
  obtain ⟨_, _, hev⟩ := eventually_exists_rescaledSwitchedIVPSol hs hx_bar hρ hL hf_cont hf_lip
  exact hev.mono fun _ ⟨y, hy, _, _, _⟩ ↦ isSwitchedIVPSol_switchedTrajectory ⟨y, hy⟩
variable (hf_diff : ∀ j : Fin (k + 1), ∀ᵐ τ ∂volume.restrict (Icc (s j.castSucc) (s j.succ)),
    DifferentiableAt ℝ (fun z ↦ f j z τ) (x_bar τ))
  (hC : DifferentiableAt ℝ C (x_bar 1)) (hp : IsTerminalTimeCostateSol s C T_bar f x_bar p)
include hs hx_bar hρ hL hf_cont hf_lip hf_diff hC hp in
/-- Free-terminal-time objective derivative along any rescaled switched IVP solution family. -/
theorem hasDerivAt_cost_terminalTime_of_family {x_fam : ℝ → ℝ → E}
    (hx_fam : ∀ᶠ T in 𝓝 T_bar, IsSwitchedIVPSol s (fun j z τ ↦ T • f j z τ) x₀ (x_fam T)) :
    HasDerivAt (fun T ↦ C (x_fam T 1))
      (∫ τ in (0 : ℝ)..1, piecewiseSwitchedHamiltonian s f x_bar p τ) T_bar := by
  obtain ⟨K_x, _, hev_ex⟩ :=
    eventually_exists_rescaledSwitchedIVPSol hs hx_bar hρ hL hf_cont hf_lip
  obtain ⟨M_f, _, hf_bdd⟩ := exists_tube_norm_bound hs.isOrderedPartition
    (hx_bar.continuousOn hs.isOrderedPartition) hρ hL hf_cont hf_lip
  obtain ⟨hp_ac0, hp_t0, hp_ae⟩ :=
    isSwitchedDualCostateSol_iff.mp (isTerminalTimeCostateSol_iff.mp hp)
  have hp_ac : AbsolutelyContinuousOnInterval p 0 1 := by
    simpa [hs.zero_eq, hs.last_eq] using hp_ac0
  have hp_cont : ContinuousOn p (Icc 0 1) := uIcc_of_le (zero_le_one' ℝ) ▸ hp_ac.continuousOn
  obtain ⟨M_p0, hMp0⟩ := isCompact_Icc.exists_bound_of_continuousOn hp_cont
  have hev : ∀ᶠ T in 𝓝 T_bar, IsSwitchedIVPSol s (fun j z τ ↦ T • f j z τ) x₀ (x_fam T) ∧
      (∀ τ ∈ Icc 0 1, x_fam T τ ∈ Metric.closedBall (x_bar τ) ρ) ∧
      (∀ τ ∈ Icc 0 1, ‖x_fam T τ - x_bar τ‖ ≤ K_x * |T - T_bar|) := by
    filter_upwards [hx_fam, hev_ex] with T hT ⟨y, _, hy_t, huniq, hy_b⟩
    exact ⟨hT, fun τ hτ ↦ huniq _ hT hτ ▸ hy_t τ hτ, fun τ hτ ↦ huniq _ hT hτ ▸ hy_b τ hτ⟩
  have hx1 : x_fam T_bar 1 = x_bar 1 := by simpa only [sub_self, abs_zero, mul_zero,
    norm_le_zero_iff, sub_eq_zero] using hev.self_of_nhds.2.2 1 ⟨zero_le_one, le_rfl⟩
  let A := case1Linearization f x_bar; let r_T (j : Fin (k + 1)) (T τ : ℝ) : E :=
    (T - T_bar)⁻¹ • (f j (x_fam T τ) τ - f j (x_bar τ) τ - A j τ (x_fam T τ - x_bar τ))
  let g_q (j : Fin (k + 1)) (T τ : ℝ) : E := f j (x_fam T τ) τ + T_bar • r_T j T τ
  have hz_lin {T : ℝ} (hTs : IsSwitchedIVPSol s (fun j z τ ↦ T • f j z τ) x₀ (x_fam T))
      (hT_ne : T ≠ T_bar) : IsSwitchedLinearIVPSol s (fun j τ ↦ T_bar • A j τ)
        (fun j τ ↦ g_q j T τ) 0 (fun τ ↦ (T - T_bar)⁻¹ • (x_fam T τ - x_bar τ)) := by
    refine isSwitchedLinearIVPSol_iff.mpr ⟨(hTs.absolutelyContinuousOnInterval.sub
      hx_bar.absolutelyContinuousOnInterval).const_smul (T - T_bar)⁻¹,
      by simp [hTs.initial_eq, hx_bar.initial_eq], fun j ↦ ?_⟩
    filter_upwards [hTs.ae_hasDerivAt_subinterval j, hx_bar.ae_hasDerivAt_subinterval j]
      with τ dT d0
    refine ((dT.sub d0).const_smul (T - T_bar)⁻¹).congr_deriv ?_
    have hsc : (T - T_bar)⁻¹ * T = 1 + T_bar * (T - T_bar)⁻¹ := by
      field_simp [sub_ne_zero.mpr hT_ne]; ring
    dsimp only [g_q, r_T]; simp only [FunLike.coe_smul, Pi.smul_apply, map_sub, map_smul,
      smul_sub, smul_smul, mul_comm (T - T_bar)⁻¹ T_bar, hsc, add_smul, one_smul]; abel
  have hcell (j : Fin (k + 1)) : Tendsto (fun T ↦ ∫ τ in (s j.castSucc)..(s j.succ),
      p τ (g_q j T τ)) (𝓝[≠] T_bar) (𝓝 (∫ τ in (s j.castSucc)..(s j.succ),
      switchedHamiltonian f j (x_bar τ) (p τ) τ)) := by
    have hle := hs.castSucc_le_succ j
    have hsub := Icc_subset_Icc (hs.mem_Icc j.castSucc).1 (hs.mem_Icc j.succ).2
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ max M_p0 0 * (M_f + |T_bar| * (2 * L * K_x))) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
        with T ⟨hTs, _, _⟩ hT_ne
      have hz := isSwitchedLinearIVPSol_iff.mp (hz_lin hTs hT_ne)
      have hsub_u : uIcc (s j.castSucc) (s j.succ) ⊆ uIcc 0 1 := by
        rwa [uIcc_of_le hle, uIcc_of_le (zero_le_one' ℝ)]
      refine ((((hp_ac.mono hsub_u).prodMk ((by simpa only [hs.zero_eq, hs.last_eq] using hz.1 :
          AbsolutelyContinuousOnInterval _ 0 1).mono hsub_u)).comp_of_contDiffAt
          (φ := fun q : (E →L[ℝ] ℝ) × E ↦ q.1 q.2) fun _ _ ↦
            isBoundedBilinearMap_apply.contDiff.contDiffAt).intervalIntegrable_deriv
          ).aestronglyMeasurable_restrict_uIoc.congr ?_
      rw [uIoc_of_le hle]; refine ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self ?_
      filter_upwards [hp_ae j, hz.2.2 j] with τ hdp hdz
      rw [show deriv ((fun q : (E →L[ℝ] ℝ) × E ↦ q.1 q.2) ∘ fun t ↦
          (p t, (T - T_bar)⁻¹ • (x_fam T t - x_bar t))) τ = deriv (fun y ↦
          (p y) ((T - T_bar)⁻¹ • (x_fam T y - x_bar y))) τ from rfl, (hdp.clm_apply hdz).deriv]
      simp only [A, neg_apply, ContinuousLinearMap.comp_apply, map_add]; ring
    · filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
        with T ⟨_, hTt, hTd⟩ hT_ne
      refine Eventually.of_forall fun τ hτ_u ↦ ?_
      have hτ : τ ∈ Icc (s j.castSucc) (s j.succ) := Ioc_subset_Icc_self (uIoc_of_le hle ▸ hτ_u)
      have hτ01 := hsub hτ; have hld := (hf_lip j τ hτ).dist_le_mul (x_fam T τ) (hTt τ hτ01)
        (x_bar τ) (Metric.mem_closedBall_self hρ.le)
      rw [Real.coe_toNNReal L hL, dist_eq_norm, dist_eq_norm] at hld
      have hAn : ‖A j τ‖ ≤ L := by dsimp only [A]; rw [case1Linearization_apply]; exact
        (norm_fderiv_le_of_lipschitzOn ℝ (Metric.closedBall_mem_nhds (x_bar τ) hρ)
          (hf_lip j τ hτ)).trans_eq (Real.coe_toNNReal L hL)
      have hr_le : ‖r_T j T τ‖ ≤ 2 * L * K_x := by
        dsimp only [r_T]; rw [norm_smul, Real.norm_eq_abs, abs_inv]
        exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hld.trans
          (mul_le_mul_of_nonneg_left (hTd τ hτ01) hL)) (((A j τ).le_opNorm _).trans
          (mul_le_mul hAn (hTd τ hτ01) (norm_nonneg _) hL)))) (inv_nonneg.mpr
          (abs_nonneg _))).trans_eq (by
            field_simp [abs_ne_zero.mpr (sub_ne_zero.mpr hT_ne)]; ring)
      exact ((p τ).le_opNorm _).trans (mul_le_mul ((hMp0 τ hτ01).trans (le_max_left _ _))
        ((norm_add_le _ _).trans (add_le_add (hf_bdd j (x_fam T τ, τ) (mem_stateTube_iff.mpr
          ⟨hτ, hTt τ hτ01⟩)) ((norm_smul T_bar (r_T j T τ)).le.trans (mul_le_mul_of_nonneg_left
            hr_le (abs_nonneg _))))) (norm_nonneg _) (le_max_right M_p0 0))
    · filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hf_diff j)] with τ hτ_d hτ_u
      have hτ : τ ∈ Icc (s j.castSucc) (s j.succ) := Ioc_subset_Icc_self (uIoc_of_le hle ▸ hτ_u)
      obtain ⟨hx_t, hr_t⟩ := tendsto_inv_sub_fderiv_rem (hτ_d hτ)
        (hev.mono fun _ ⟨_, _, hb⟩ ↦ hb τ (hsub hτ))
      have h2 : Tendsto (fun T ↦ T_bar • r_T j T τ) (𝓝[≠] T_bar) (𝓝 0) := by
        simpa only [r_T, A, case1Linearization_apply, smul_zero] using hr_t.const_smul T_bar
      rw [switchedHamiltonian_apply]; exact (p τ).continuous.continuousAt.tendsto.comp
        (by simpa only [Function.comp_apply, add_zero] using
          ((hτ_d hτ).continuousAt.tendsto.comp hx_t).add h2 : Tendsto (fun T ↦ g_q j T τ) _ _)
  have hsum : Tendsto (fun T ↦ (T - T_bar)⁻¹ * fderiv ℝ C (x_bar 1) (x_fam T 1 - x_bar 1))
      (𝓝[≠] T_bar) (𝓝 (∫ τ in (0 : ℝ)..1, piecewiseSwitchedHamiltonian s f x_bar p τ)) := by
    rw [integral_piecewiseSwitchedHamiltonian_eq_sum hs.isOrderedPartition fun j ↦ by
      have hsub := Icc_subset_Icc (hs.mem_Icc j.castSucc).1 (hs.mem_Icc j.succ).2
      refine ContinuousOn.intervalIntegrable_of_Icc (hs.castSucc_le_succ j) ?_
      simp_rw [switchedHamiltonian_apply]
      exact isBoundedBilinearMap_apply.continuous.comp_continuousOn ((hp_cont.mono hsub).prodMk
        ((hf_cont j).comp (((hx_bar.continuousOn hs.isOrderedPartition).mono hsub).prodMk
          continuousOn_id) fun τ hτ ↦ mem_stateTube_iff.mpr
            ⟨hτ, Metric.mem_closedBall_self hρ.le⟩))]
    refine (tendsto_finsetSum Finset.univ fun j _ ↦ hcell j).congr' ?_
    filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with T ⟨hTs, _, _⟩ hT_ne
    have hibp := switched_dual_pairing_sub_eq_sum_integral hs.isOrderedPartition
      (hz_lin hTs hT_ne) (isTerminalTimeCostateSol_iff.mp hp)
    rw [show (T - T_bar)⁻¹ • (x_fam T 0 - x_bar 0) = 0 by rw [← hs.zero_eq, hTs.initial_eq,
      hx_bar.initial_eq, sub_self, smul_zero], map_zero, sub_zero, show p 1 = fderiv ℝ C (x_bar 1)
      by simpa only [hs.last_eq] using hp_t0, map_smul, smul_eq_mul] at hibp; exact hibp.symm
  rw [hasDerivAt_iff_tendsto_slope]
  refine (by simpa only [smul_eq_mul, zero_add] using (tendsto_inv_sub_fderiv_rem hC
    (hev.mono fun _ ⟨_, _, hb⟩ ↦ hb 1 ⟨zero_le_one, le_rfl⟩)).2.add hsum :
    Tendsto _ _ _).congr fun T ↦ by rw [slope_def_field, hx1]; ring
include hs hx_bar hρ hL hf_cont hf_lip hf_diff hC hp in
/-- Canonical free-terminal-time Case 1 objective derivative for `switchedTrajectory`. -/
theorem hasDerivAt_cost_terminalTime :
    HasDerivAt (fun T ↦ C (switchedTrajectory (fun j z τ ↦ T • f j z τ) x₀ s 1))
      (∫ τ in (0 : ℝ)..1, piecewiseSwitchedHamiltonian s f x_bar p τ) T_bar :=
  hasDerivAt_cost_terminalTime_of_family hs hx_bar hρ hL hf_cont hf_lip hf_diff hC hp
    (eventually_isSwitchedIVPSol_rescaled_switchedTrajectory hs hx_bar hρ hL hf_cont hf_lip)
include hs hx_bar hρ hL hf_cont hf_lip hf_diff hC hp in
/-- At a local minimizer `T_bar` of the free-terminal-time objective, `∫_0^1 H = 0`. -/
theorem integral_piecewiseSwitchedHamiltonian_eq_zero_of_isLocalMin
    (hmin : IsLocalMin (fun T ↦ C (switchedTrajectory (fun j z τ ↦ T • f j z τ) x₀ s 1)) T_bar) :
    ∫ τ in (0 : ℝ)..1, piecewiseSwitchedHamiltonian s f x_bar p τ = 0 :=
  hmin.hasDerivAt_eq_zero
    (hasDerivAt_cost_terminalTime hs hx_bar hρ hL hf_cont hf_lip hf_diff hC hp)
end Case1Main
/-- The mode Hamiltonian for `T • f_j` carries the factor `T`. -/
theorem switchedHamiltonian_rescaled_eq (T : ℝ) (f : Fin (k + 1) → E → ℝ → E)
    (j : Fin (k + 1)) (x : E) (p : E →L[ℝ] ℝ) (τ : ℝ) :
    switchedHamiltonian (fun r z t ↦ T • f r z t) j x p τ =
      T * switchedHamiltonian f j x p τ := by simp
/-- An a.e. constant `piecewiseSwitchedHamiltonian` on `[0, 1]` with zero integral is `0`. -/
theorem eq_zero_of_ae_eq_const_and_integral_zero {s : Fin (k + 2) → ℝ}
    {f : Fin (k + 1) → E → ℝ → E} {x_bar : ℝ → E} {p : ℝ → (E →L[ℝ] ℝ)} {H₀ : ℝ}
    (hconst : piecewiseSwitchedHamiltonian s f x_bar p =ᵐ[volume.restrict (Icc 0 1)] fun _ ↦ H₀)
    (hint : ∫ τ in (0 : ℝ)..1, piecewiseSwitchedHamiltonian s f x_bar p τ = 0) : H₀ = 0 := by
  have h : piecewiseSwitchedHamiltonian s f x_bar p =ᵐ[volume.restrict (uIoc 0 1)] fun _ ↦ H₀ :=
    uIoc_of_le (zero_le_one' ℝ) ▸ ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hconst
  simpa using (intervalIntegral.integral_congr_ae_restrict h).symm.trans hint
end FreeTerminalTimeCase1

section FreeTerminalTimeCase2
open ContinuousLinearMap (compL inl inr)
variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Solution predicate for the Case 2 free-terminal-time generalized costate ODE on `[0, 1]`. -/
def IsFreeTimeCase2GenCostateSol (s : Fin (k + 2) → ℝ) (C : E → ℝ) (T_bar : ℝ)
    (f : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → E)
    (f_x : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → (E →L[ℝ] E)) (x_bar : ℝ → E)
    (p_bar y₁ : ℝ → (E →L[ℝ] ℝ)) (y₂ : ℝ → ((E →L[ℝ] ℝ) →L[ℝ] ℝ)) : Prop :=
  AbsolutelyContinuousOnInterval y₁ (s 0) (s (Fin.last (k + 1))) ∧
  AbsolutelyContinuousOnInterval y₂ (s 0) (s (Fin.last (k + 1))) ∧
  y₁ (s (Fin.last (k + 1))) = fderiv ℝ C (x_bar (s (Fin.last (k + 1)))) ∧
  y₂ (s (Fin.last (k + 1))) = 0 ∧ ∀ j : Fin (k + 1), ∀ᵐ τ ∂volume.restrict
    (Icc (s j.castSucc) (s j.succ)), HasDerivAt y₁ (-(T_bar • fderiv ℝ (fun z ↦
      generalizedHamiltonian f f_x j z (p_bar τ) (y₁ τ) (y₂ τ) τ) (x_bar τ))) τ ∧
    HasDerivAt y₂ (-(T_bar • fderiv ℝ (fun q ↦
      generalizedHamiltonian f f_x j (x_bar τ) q (y₁ τ) (y₂ τ) τ) (p_bar τ))) τ
/-- Definitional unfolding of `IsFreeTimeCase2GenCostateSol`. -/
theorem isFreeTimeCase2GenCostateSol_def (s : Fin (k + 2) → ℝ) (C : E → ℝ) (T_bar : ℝ)
    (f : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → E)
    (f_x : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → (E →L[ℝ] E)) (x_bar : ℝ → E)
    (p_bar y₁ : ℝ → (E →L[ℝ] ℝ)) (y₂ : ℝ → ((E →L[ℝ] ℝ) →L[ℝ] ℝ)) :
    IsFreeTimeCase2GenCostateSol s C T_bar f f_x x_bar p_bar y₁ y₂ =
      (AbsolutelyContinuousOnInterval y₁ (s 0) (s (Fin.last (k + 1))) ∧
      AbsolutelyContinuousOnInterval y₂ (s 0) (s (Fin.last (k + 1))) ∧
      y₁ (s (Fin.last (k + 1))) = fderiv ℝ C (x_bar (s (Fin.last (k + 1)))) ∧
      y₂ (s (Fin.last (k + 1))) = 0 ∧ ∀ j : Fin (k + 1), ∀ᵐ τ ∂volume.restrict
        (Icc (s j.castSucc) (s j.succ)), HasDerivAt y₁ (-(T_bar • fderiv ℝ (fun z ↦
          generalizedHamiltonian f f_x j z (p_bar τ) (y₁ τ) (y₂ τ) τ) (x_bar τ))) τ ∧
        HasDerivAt y₂ (-(T_bar • fderiv ℝ (fun q ↦
          generalizedHamiltonian f f_x j (x_bar τ) q (y₁ τ) (y₂ τ) τ) (p_bar τ))) τ) := by rfl
section Case2Body
variable {ρ L T_bar : ℝ} {s : Fin (k + 2) → ℝ} {C : E → ℝ}
  {f : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → E}
  {f_x : Fin (k + 1) → E → (E →L[ℝ] ℝ) → ℝ → (E →L[ℝ] E)} {x₀ : E} {p₀ : E →L[ℝ] ℝ}
  {x_bar : ℝ → E} {p_bar y₁ : ℝ → (E →L[ℝ] ℝ)} {y₂ : ℝ → ((E →L[ℝ] ℝ) →L[ℝ] ℝ)}
/-- Pointwise characterization of `IsFreeTimeCase2GenCostateSol`. -/
@[simp, grind =] theorem isFreeTimeCase2GenCostateSol_iff :
    IsFreeTimeCase2GenCostateSol s C T_bar f f_x x_bar p_bar y₁ y₂ ↔
      AbsolutelyContinuousOnInterval y₁ (s 0) (s (Fin.last (k + 1))) ∧
      AbsolutelyContinuousOnInterval y₂ (s 0) (s (Fin.last (k + 1))) ∧
      y₁ (s (Fin.last (k + 1))) = fderiv ℝ C (x_bar (s (Fin.last (k + 1)))) ∧
      y₂ (s (Fin.last (k + 1))) = 0 ∧ ∀ j : Fin (k + 1), ∀ᵐ τ ∂volume.restrict
        (Icc (s j.castSucc) (s j.succ)), HasDerivAt y₁ (-(T_bar • fderiv ℝ (fun z ↦
          generalizedHamiltonian f f_x j z (p_bar τ) (y₁ τ) (y₂ τ) τ) (x_bar τ))) τ ∧
        HasDerivAt y₂ (-(T_bar • fderiv ℝ (fun q ↦
          generalizedHamiltonian f f_x j (x_bar τ) q (y₁ τ) (y₂ τ) τ) (p_bar τ))) τ := Iff.rfl
private lemma differentiableAt_case2CoupledField {j : Fin (k + 1)} {q₀ : E × (E →L[ℝ] ℝ)} {τ : ℝ}
    (hd : DifferentiableAt ℝ (fun q : E × (E →L[ℝ] ℝ) ↦ (f j q.1 q.2 τ, f_x j q.1 q.2 τ)) q₀) :
    DifferentiableAt ℝ (fun q ↦ case2CoupledField f f_x j q τ) q₀ := by
  let B := (compL ℝ E E ℝ).comp (ContinuousLinearMap.snd ℝ E (E →L[ℝ] ℝ))
  rw [show (fun q ↦ case2CoupledField f f_x j q τ) = fun q ↦ (f j q.1 q.2 τ,
      -(B q) (f_x j q.1 q.2 τ)) from funext fun q ↦ by simp [B]]
  exact ((ContinuousLinearMap.fst ℝ E (E →L[ℝ] E)).differentiableAt.comp q₀ hd).prodMk
    (B.differentiableAt.clm_apply ((ContinuousLinearMap.snd ℝ E (E →L[ℝ] E)).differentiableAt.comp
      q₀ hd)).neg
/-- Equivalence between `IsFreeTimeCase2GenCostateSol` and `IsTerminalTimeCostateSol`. -/
theorem isFreeTimeCase2GenCostateSol_iff_isTerminalTimeCostateSol (hs : IsOrderedPartition 0 1 s)
    (hf_diff : ∀ j : Fin (k + 1), ∀ᵐ τ ∂volume.restrict (Icc (s j.castSucc) (s j.succ)),
      DifferentiableAt ℝ (fun q : E × (E →L[ℝ] ℝ) ↦ (f j q.1 q.2 τ, f_x j q.1 q.2 τ))
        (x_bar τ, p_bar τ)) (hC : DifferentiableAt ℝ C (x_bar 1)) :
    IsFreeTimeCase2GenCostateSol s C T_bar f f_x x_bar p_bar y₁ y₂ ↔ IsTerminalTimeCostateSol s
      (fun q : E × (E →L[ℝ] ℝ) ↦ C q.1) T_bar (case2CoupledField f f_x)
      (fun τ ↦ (x_bar τ, p_bar τ)) (fun τ ↦ (y₁ τ).coprod (y₂ τ)) := by
  let i₁ := inl ℝ E (E →L[ℝ] ℝ); let i₂ := inr ℝ E (E →L[ℝ] ℝ)
  let e₁ := (compL ℝ (E × (E →L[ℝ] ℝ)) E ℝ).flip (ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ))
  let e₂ := (compL ℝ (E × (E →L[ℝ] ℝ)) (E →L[ℝ] ℝ) ℝ).flip
    (ContinuousLinearMap.snd ℝ E (E →L[ℝ] ℝ))
  let pr₁ := (compL ℝ E (E × (E →L[ℝ] ℝ)) ℝ).flip i₁
  let pr₂ := (compL ℝ (E →L[ℝ] ℝ) (E × (E →L[ℝ] ℝ)) ℝ).flip i₂
  have hcop (u₁ : E →L[ℝ] ℝ) (u₂ : (E →L[ℝ] ℝ) →L[ℝ] ℝ) : e₁ u₁ + e₂ u₂ = u₁.coprod u₂ := by
    apply ContinuousLinearMap.ext; rintro ⟨v, w⟩; simp [e₁, e₂]
  have hfn_c : (fun τ ↦ e₁ (y₁ τ) + e₂ (y₂ τ)) = fun τ ↦ (y₁ τ).coprod (y₂ τ) :=
    funext fun τ ↦ hcop (y₁ τ) (y₂ τ)
  have hp₁ : (pr₁ ∘ fun τ ↦ (y₁ τ).coprod (y₂ τ)) = y₁ := funext fun _ ↦ by ext v; simp [pr₁, i₁]
  have hp₂ : (pr₂ ∘ fun τ ↦ (y₁ τ).coprod (y₂ τ)) = y₂ := funext fun _ ↦ by ext w; simp [pr₂, i₂]
  have hac_iff : (AbsolutelyContinuousOnInterval y₁ 0 1 ∧ AbsolutelyContinuousOnInterval y₂ 0 1) ↔
      AbsolutelyContinuousOnInterval (fun τ ↦ (y₁ τ).coprod (y₂ τ)) 0 1 :=
    ⟨fun ⟨h₁, h₂⟩ ↦ hfn_c ▸ ((e₁.lipschitzWith.comp_absolutelyContinuousOnInterval h₁).add
        (e₂.lipschitzWith.comp_absolutelyContinuousOnInterval h₂)),
     fun h ↦ ⟨hp₁ ▸ pr₁.lipschitzWith.comp_absolutelyContinuousOnInterval h,
       hp₂ ▸ pr₂.lipschitzWith.comp_absolutelyContinuousOnInterval h⟩⟩
  have hterm_C : fderiv ℝ (fun q : E × (E →L[ℝ] ℝ) ↦ C q.1) (x_bar 1, p_bar 1) =
      (fderiv ℝ C (x_bar 1)).coprod 0 := by
    rw [show (fun q : E × (E →L[ℝ] ℝ) ↦ C q.1) = C ∘ ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ)
      from rfl, (hC.hasFDerivAt.comp (x_bar 1, p_bar 1)
        (ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ)).hasFDerivAt).fderiv]
    apply ContinuousLinearMap.ext; rintro ⟨v, w⟩; simp
  have hcop_eq {u₁ v₁ : E →L[ℝ] ℝ} {u₂ v₂ : (E →L[ℝ] ℝ) →L[ℝ] ℝ} :
      u₁.coprod u₂ = v₁.coprod v₂ ↔ u₁ = v₁ ∧ u₂ = v₂ :=
    ⟨fun h ↦ ⟨by simpa [i₁] using congrArg (·.comp i₁) h,
      by simpa [i₂] using congrArg (·.comp i₂) h⟩, fun ⟨h₁, h₂⟩ ↦ h₁ ▸ h₂ ▸ rfl⟩
  rw [isFreeTimeCase2GenCostateSol_iff, isTerminalTimeCostateSol_iff,
    isSwitchedDualCostateSol_iff, hs.zero_eq, hs.last_eq, ← and_assoc, hac_iff, hterm_C,
    hcop_eq, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun j ↦ eventually_congr ((hf_diff j).mono fun τ hd_pair ↦ ?_)
  let yt := (y₁ τ).coprod (y₂ τ)
  let L_τ := case1Linearization (case2CoupledField f f_x) (fun r ↦ (x_bar r, p_bar r)) j τ
  let A_τ := yt.comp L_τ
  let H_q (q : E × (E →L[ℝ] ℝ)) := generalizedHamiltonian f f_x j q.1 q.2 (y₁ τ) (y₂ τ) τ
  have hd_H : HasFDerivAt H_q A_τ (x_bar τ, p_bar τ) := by
    rw [show H_q = yt ∘ fun q ↦ case2CoupledField f f_x j q τ from funext fun ⟨z, q⟩ ↦ by
      simp [H_q, yt, sub_eq_add_neg]]; dsimp only [A_τ, L_τ]; rw [case1Linearization_apply]
    exact yt.hasFDerivAt.comp _ (differentiableAt_case2CoupledField hd_pair).hasFDerivAt
  have hd_Hx : fderiv ℝ (fun z ↦ generalizedHamiltonian f f_x j z (p_bar τ) (y₁ τ) (y₂ τ) τ)
      (x_bar τ) = A_τ.comp i₁ := by
    change fderiv ℝ (H_q ∘ fun z ↦ (z, p_bar τ)) (x_bar τ) = _
    exact (hd_H.comp (x_bar τ) ((hasFDerivAt_id (x_bar τ)).prodMk (hasFDerivAt_const _ _))).fderiv
  have hd_Hp : fderiv ℝ (fun q ↦ generalizedHamiltonian f f_x j (x_bar τ) q (y₁ τ) (y₂ τ) τ)
      (p_bar τ) = A_τ.comp i₂ := by
    change fderiv ℝ (H_q ∘ fun q ↦ (x_bar τ, q)) (p_bar τ) = _
    exact (hd_H.comp (p_bar τ) ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id (p_bar τ)))).fderiv
  rw [hd_Hx, hd_Hp]; refine ⟨fun ⟨h₁, h₂⟩ ↦ ?_, fun h ↦ ⟨?_, ?_⟩⟩
  · have hc : HasDerivAt (fun r ↦ e₁ (y₁ r) + e₂ (y₂ r)) _ τ :=
      (e₁.hasFDerivAt.comp_hasDerivAt τ h₁).add (e₂.hasFDerivAt.comp_hasDerivAt τ h₂)
    rwa [hfn_c, show e₁ (-(T_bar • A_τ.comp i₁)) + e₂ (-(T_bar • A_τ.comp i₂)) =
        -(yt.comp (T_bar • L_τ)) by
      rw [hcop]; apply ContinuousLinearMap.ext; rintro ⟨v, w⟩; simp only [A_τ, i₁, i₂,
        ContinuousLinearMap.coprod_apply, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, map_smul, smul_eq_mul]
      rw [← neg_add, ← mul_add, ← map_add, ← map_add, Prod.mk_add_mk, add_zero, zero_add]] at hc
  · have hc₁ := pr₁.hasFDerivAt.comp_hasDerivAt τ h
    rwa [hp₁, show pr₁ (-(yt.comp (T_bar • L_τ))) = -(T_bar • A_τ.comp i₁) by
      ext v; simp [pr₁, A_τ, i₁]] at hc₁
  · have hc₂ := pr₂.hasFDerivAt.comp_hasDerivAt τ h
    rwa [hp₂, show pr₂ (-(yt.comp (T_bar • L_τ))) = -(T_bar • A_τ.comp i₂) by
      ext w; simp [pr₂, A_τ, i₂]] at hc₂
/-- Vanishing of the coupled state-costate defect integral along any solution `(x, p)`. -/
theorem case2_coupled_defect_zero {T : ℝ} {x x' : ℝ → E} {p p' : ℝ → (E →L[ℝ] ℝ)}
    (hs : IsOrderedPartition 0 1 s) (hsol : IsSwitchedIVPSol s (fun j q τ ↦
      T • case2CoupledField f f_x j q τ) (x₀, p₀) (fun τ ↦ (x τ, p τ))) (hd : ∀ j : Fin (k + 1),
      ∀ᵐ τ ∂volume.restrict (Icc (s j.castSucc) (s j.succ)), HasDerivAt x (x' τ) τ ∧
      HasDerivAt p (p' τ) τ) : ∑ j : Fin (k + 1), ∫ τ in (s j.castSucc)..(s j.succ),
      (y₁ τ (T • f j (x τ) (p τ) τ - x' τ) - y₂ τ (T • (p τ).comp (f_x j (x τ) (p τ) τ) + p' τ))
      = 0 := by
  refine Finset.sum_eq_zero fun j _ ↦ intervalIntegral.integral_zero_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hsol.ae_hasDerivAt_subinterval j),
    (ae_restrict_iff' measurableSet_Icc).mp (hd j)] with τ hsol_τ hd_τ hmem
  have hm := Ioc_subset_Icc_self (uIoc_of_le (hs.castSucc_le_succ j) ▸ hmem)
  have heq := (hsol_τ hm).unique ((hd_τ hm).1.prodMk (hd_τ hm).2)
  simp only [case2CoupledField_apply, Prod.smul_mk, Prod.mk.injEq, smul_neg] at heq
  rw [← heq.1, ← heq.2, sub_self, add_neg_cancel, map_zero, map_zero, sub_self]
variable [CompleteSpace E] (hs : IsSwitchSchedule 1 s)
  (hsol_bar : IsSwitchedIVPSol s (fun j q τ ↦ T_bar • case2CoupledField f f_x j q τ)
    (x₀, p₀) (fun τ ↦ (x_bar τ, p_bar τ))) (hρ : 0 < ρ) (hL : 0 ≤ L)
  (hf_cont : ∀ j : Fin (k + 1), ContinuousOn
    (fun r : (E × (E →L[ℝ] ℝ)) × ℝ ↦ (f j r.1.1 r.1.2 r.2, f_x j r.1.1 r.1.2 r.2))
    (stateTube (fun τ ↦ (x_bar τ, p_bar τ)) ρ (s j.castSucc) (s j.succ)))
  (hf_lip : ∀ j : Fin (k + 1), ∀ τ ∈ Icc (s j.castSucc) (s j.succ),
    LipschitzOnWith (Real.toNNReal L) (fun q : E × (E →L[ℝ] ℝ) ↦
      (f j q.1 q.2 τ, f_x j q.1 q.2 τ)) (Metric.closedBall (x_bar τ, p_bar τ) ρ))
omit [CompleteSpace E] in
include hs hsol_bar hρ hL hf_cont hf_lip in
private lemma coupledField_tube_regularity :
    (∀ j : Fin (k + 1), ContinuousOn (fun r : (E × (E →L[ℝ] ℝ)) × ℝ ↦
      case2CoupledField f f_x j r.1 r.2) (stateTube (fun τ ↦ (x_bar τ, p_bar τ)) ρ (s j.castSucc)
      (s j.succ))) ∧ ∃ L_c : ℝ, 0 ≤ L_c ∧ ∀ j : Fin (k + 1), ∀ τ ∈ Icc (s j.castSucc) (s j.succ),
      LipschitzOnWith (Real.toNNReal L_c) (fun q ↦ case2CoupledField f f_x j q τ)
        (Metric.closedBall (x_bar τ, p_bar τ) ρ) := by
  have hxp_c := hsol_bar.continuousOn hs.isOrderedPartition
  obtain ⟨M_p0, hMp0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_snd.comp_continuousOn hxp_c)
  obtain ⟨M_G, _, hG_bdd⟩ := exists_tube_norm_bound
    (g := fun j (q : E × (E →L[ℝ] ℝ)) τ ↦ (f j q.1 q.2 τ, f_x j q.1 q.2 τ))
    hs.isOrderedPartition hxp_c hρ hL hf_cont hf_lip
  refine ⟨fun j ↦ ((continuous_fst.comp_continuousOn (hf_cont j)).prodMk
      (isBoundedBilinearMap_apply.continuous.comp_continuousOn ((((compL ℝ E E ℝ).continuous.comp
        (continuous_snd.comp continuous_fst)).continuousOn).prodMk
        (continuous_snd.comp_continuousOn (hf_cont j)))).neg).congr fun r _ ↦ by simp,
    max L (M_G + (max M_p0 0 + ρ) * L), le_max_of_le_left hL, fun j τ hτ ↦
    LipschitzOnWith.of_dist_le_mul fun q₁ hq₁ q₂ hq₂ ↦ ?_⟩
  rw [Real.coe_toNNReal _ (le_max_of_le_left hL), dist_eq_norm, dist_eq_norm]
  have hG_d := (hf_lip j τ hτ).dist_le_mul q₁ hq₁ q₂ hq₂
  rw [Real.coe_toNNReal L hL, dist_eq_norm, dist_eq_norm] at hG_d
  have hq₁_p : ‖q₁.2‖ ≤ max M_p0 0 + ρ := (norm_le_norm_add_norm_sub' q₁.2 (p_bar τ)).trans
    (add_le_add ((hMp0 τ ⟨(hs.mem_Icc _).1.trans hτ.1, hτ.2.trans (hs.mem_Icc _).2⟩).trans
      (le_max_left _ _)) ((norm_snd_le (q₁ - (x_bar τ, p_bar τ))).trans
        (by simpa [dist_eq_norm] using hq₁)))
  have h1 : ‖(q₁.2 - q₂.2).comp (f_x j q₂.1 q₂.2 τ)‖ ≤ M_G * ‖q₁ - q₂‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul (norm_snd_le (q₁ - q₂))
      ((norm_snd_le _).trans (hG_bdd j (q₂, τ) (mem_stateTube_iff.mpr ⟨hτ, hq₂⟩)))
      (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _))
  have h2 : ‖q₁.2.comp (f_x j q₁.1 q₁.2 τ - f_x j q₂.1 q₂.2 τ)‖ ≤
      (max M_p0 0 + ρ) * L * ‖q₁ - q₂‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul hq₁_p ((norm_snd_le _).trans hG_d)
      (norm_nonneg _) (by linarith [le_max_right M_p0 0, hρ.le])).trans_eq (by ring))
  have hbound : ‖-q₁.2.comp (f_x j q₁.1 q₁.2 τ) - -q₂.2.comp (f_x j q₂.1 q₂.2 τ)‖ ≤
      max L (M_G + (max M_p0 0 + ρ) * L) * ‖q₁ - q₂‖ := by
    rw [show -q₁.2.comp (f_x j q₁.1 q₁.2 τ) - -q₂.2.comp (f_x j q₂.1 q₂.2 τ) =
      -((q₁.2 - q₂.2).comp (f_x j q₂.1 q₂.2 τ) + q₁.2.comp (f_x j q₁.1 q₁.2 τ -
        f_x j q₂.1 q₂.2 τ)) by ext v; simp [sub_eq_add_neg]; ring, norm_neg]
    exact (((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  simp only [case2CoupledField_apply, Prod.mk_sub_mk, Prod.norm_def] at hbound ⊢
  exact max_le (((norm_fst_le _).trans hG_d).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (norm_nonneg _))) hbound
variable (hf_diff : ∀ j : Fin (k + 1), ∀ᵐ τ ∂volume.restrict (Icc (s j.castSucc) (s j.succ)),
    DifferentiableAt ℝ (fun q : E × (E →L[ℝ] ℝ) ↦ (f j q.1 q.2 τ, f_x j q.1 q.2 τ))
      (x_bar τ, p_bar τ)) (hC : DifferentiableAt ℝ C (x_bar 1))
  (hy : IsFreeTimeCase2GenCostateSol s C T_bar f f_x x_bar p_bar y₁ y₂)
include hs hsol_bar hρ hL hf_cont hf_lip hf_diff hC hy in
/-- Case 2 free-terminal-time objective derivative along any rescaled coupled solution family. -/
theorem hasDerivAt_cost_case2_terminalTime_of_family {x_fam : ℝ → ℝ → E}
    {p_fam : ℝ → ℝ → (E →L[ℝ] ℝ)} (hfam : ∀ᶠ T in 𝓝 T_bar, IsSwitchedIVPSol s
      (fun j q τ ↦ T • case2CoupledField f f_x j q τ) (x₀, p₀) (fun τ ↦ (x_fam T τ, p_fam T τ))) :
    HasDerivAt (fun T ↦ C (x_fam T 1))
      (∫ τ in (0 : ℝ)..1, piecewiseGeneralizedHamiltonian s f f_x x_bar p_bar y₁ y₂ τ) T_bar := by
  obtain ⟨hF_cont, _, hLc_nn, hF_lip⟩ :=
    coupledField_tube_regularity hs hsol_bar hρ hL hf_cont hf_lip
  have hd := hasDerivAt_cost_terminalTime_of_family hs hsol_bar hρ hLc_nn hF_cont hF_lip
    (fun j ↦ (hf_diff j).mono fun _ hd ↦ differentiableAt_case2CoupledField hd)
    (hC.comp (x_bar 1, p_bar 1) differentiableAt_fst)
    ((isFreeTimeCase2GenCostateSol_iff_isTerminalTimeCostateSol
      hs.isOrderedPartition hf_diff hC).mp hy) hfam
  simp only [piecewiseSwitchedHamiltonian_case2CoupledField] at hd; exact hd
include hs hsol_bar hρ hL hf_cont hf_lip hf_diff hC hy in
/-- Canonical Case 2 free-terminal-time objective derivative for `case2StateTrajectory`. -/
theorem hasDerivAt_cost_case2_terminalTime :
    HasDerivAt (fun T ↦ C (case2StateTrajectory (fun j z q τ ↦ T • f j z q τ)
        (fun j z q τ ↦ T • f_x j z q τ) x₀ p₀ s 1))
      (∫ τ in (0 : ℝ)..1, piecewiseGeneralizedHamiltonian s f f_x x_bar p_bar y₁ y₂ τ) T_bar := by
  have hcf (T : ℝ) : case2CoupledField (fun j z q τ ↦ T • f j z q τ)
      (fun j z q τ ↦ T • f_x j z q τ) = fun j q τ ↦ T • case2CoupledField f f_x j q τ := by
    ext j q τ <;> simp
  obtain ⟨hF_cont, _, hLc_nn, hF_lip⟩ :=
    coupledField_tube_regularity hs hsol_bar hρ hL hf_cont hf_lip
  simpa only [case2StateTrajectory_apply, hcf] using hasDerivAt_cost_case2_terminalTime_of_family
    hs hsol_bar hρ hL hf_cont hf_lip hf_diff hC hy (by
      simpa only [Prod.mk.eta] using eventually_isSwitchedIVPSol_rescaled_switchedTrajectory
        hs hsol_bar hρ hLc_nn hF_cont hF_lip)
end Case2Body

/-- Counterexample on `E = ℝ` (`T_bar = 2`) showing `τ = T_bar` boundary gives `exp 4 ≠ exp 2`. -/
theorem erratum_unrescaled_case2_terminalTime_boundary :
    let s₀ := uniformSwitchSchedule 0 1; let C₀ : ℝ → ℝ := id
    let f₀ : Fin 1 → ℝ → (ℝ →L[ℝ] ℝ) → ℝ → ℝ := fun _ z _ _ ↦ z
    let fx₀ : Fin 1 → ℝ → (ℝ →L[ℝ] ℝ) → ℝ → (ℝ →L[ℝ] ℝ) :=
      fun _ _ _ _ ↦ ContinuousLinearMap.id ℝ ℝ
    let x_fam : ℝ → ℝ → ℝ := fun T τ ↦ Real.exp (T * τ); let p_zero : ℝ → (ℝ →L[ℝ] ℝ) := fun _ ↦ 0
    let y₁ (c τ : ℝ) : ℝ →L[ℝ] ℝ := Real.exp (2 * (c - τ)) • ContinuousLinearMap.id ℝ ℝ
    let y₂_zero : ℝ → ((ℝ →L[ℝ] ℝ) →L[ℝ] ℝ) := fun _ ↦ 0
    let I_c (c : ℝ) : ℝ := ∫ τ in (0 : ℝ)..1,
      piecewiseGeneralizedHamiltonian s₀ f₀ fx₀ (x_fam 2) p_zero (y₁ c) y₂_zero τ
    IsSwitchSchedule 1 s₀ ∧ (∀ T : ℝ, IsSwitchedIVPSol s₀ (fun j q τ ↦
      T • case2CoupledField f₀ fx₀ j q τ) (1, 0) (fun τ ↦ (x_fam T τ, p_zero τ))) ∧
      deriv (fun T ↦ C₀ (x_fam T 1)) 2 = Real.exp 2 ∧
      IsFreeTimeCase2GenCostateSol s₀ C₀ 2 f₀ fx₀ (x_fam 2) p_zero (y₁ 1) y₂_zero ∧
      I_c 1 = deriv (fun T ↦ C₀ (x_fam T 1)) 2 ∧ y₁ 2 2 = fderiv ℝ C₀ (x_fam 2 2) ∧
      y₂_zero 2 = 0 ∧ (∀ j : Fin 1, ∀ τ : ℝ, HasDerivAt (y₁ 2) (-((2 : ℝ) • fderiv ℝ (fun z ↦
        generalizedHamiltonian f₀ fx₀ j z (p_zero τ) (y₁ 2 τ) (y₂_zero τ) τ) (x_fam 2 τ))) τ ∧
        HasDerivAt y₂_zero (-((2 : ℝ) • fderiv ℝ (fun q ↦ generalizedHamiltonian f₀ fx₀ j
          (x_fam 2 τ) q (y₁ 2 τ) (y₂_zero τ) τ) (p_zero τ))) τ) ∧
      I_c 2 = Real.exp 4 ∧ I_c 2 ≠ deriv (fun T ↦ C₀ (x_fam T 1)) 2 := by
  intro s₀ C₀ f₀ fx₀ x_fam p_zero y₁ y₂_zero I_c
  have hs₀ : IsSwitchSchedule 1 s₀ := isSwitchSchedule_uniformSwitchSchedule zero_lt_one
  have hy_ode (c : ℝ) (j : Fin 1) (τ : ℝ) : HasDerivAt (y₁ c) (-((2 : ℝ) • fderiv ℝ (fun z ↦
      generalizedHamiltonian f₀ fx₀ j z (p_zero τ) (y₁ c τ) (y₂_zero τ) τ) (x_fam 2 τ))) τ ∧
      HasDerivAt y₂_zero (-((2 : ℝ) • fderiv ℝ (fun q ↦ generalizedHamiltonian f₀ fx₀ j
        (x_fam 2 τ) q (y₁ c τ) (y₂_zero τ) τ) (p_zero τ))) τ := by
    rw [show (fun z ↦ generalizedHamiltonian f₀ fx₀ j z (p_zero τ) (y₁ c τ) (y₂_zero τ) τ) =
      y₁ c τ from funext fun _ ↦ by simp [f₀, fx₀, y₂_zero], (y₁ c τ).fderiv,
      show (fun q ↦ generalizedHamiltonian f₀ fx₀ j (x_fam 2 τ) q (y₁ c τ) (y₂_zero τ) τ) =
      fun _ ↦ y₁ c τ (x_fam 2 τ) from funext fun _ ↦ by simp [f₀, fx₀, y₂_zero],
      fderiv_const_apply, smul_zero, neg_zero]
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (2 * (c - r))) (-(2 * Real.exp (2 * (c - τ))))
        τ := by simpa [mul_comm] using
      (((hasDerivAt_const τ c).sub (hasDerivAt_id' τ)).const_mul (2 : ℝ)).exp
    exact ⟨(hexp.smul_const (ContinuousLinearMap.id ℝ ℝ)).congr_deriv (by
      apply ContinuousLinearMap.ext; intro v; simp [y₁, smul_eq_mul]; ring),
      hasDerivAt_const τ _⟩
  have hint_c (c : ℝ) : I_c c = Real.exp (2 * c) := by
    have heq : EqOn (fun τ ↦ piecewiseGeneralizedHamiltonian s₀ f₀ fx₀ (x_fam 2) p_zero (y₁ c)
        y₂_zero τ) (fun _ ↦ Real.exp (2 * c)) (Ioo 0 1) := fun τ hτ ↦ by
      dsimp only; rw [piecewiseGeneralizedHamiltonian_eq_of_mem_Ioo hs₀.isOrderedPartition f₀ fx₀
        (x_fam 2) p_zero (y₁ c) y₂_zero (by rwa [show (0 : Fin 1).castSucc = 0 from rfl,
          show (0 : Fin 1).succ = Fin.last 1 from rfl, hs₀.zero_eq, hs₀.last_eq])]
      simp only [generalizedHamiltonian_apply, f₀, y₂_zero, zero_apply, sub_zero, y₁, smul_apply,
        ContinuousLinearMap.id_apply, x_fam, smul_eq_mul, ← Real.exp_add]
      congr 1; ring
    dsimp only [I_c]; rw [intervalIntegral.integral_congr_Ioo_of_le (zero_le_one' ℝ) heq]; simp
  have hdc : deriv (fun T ↦ C₀ (x_fam T 1)) 2 = Real.exp 2 := by
    rw [show (fun T ↦ C₀ (x_fam T 1)) = Real.exp from funext fun T ↦ by simp [C₀, x_fam],
      (Real.hasDerivAt_exp 2).deriv]
  have h2 : I_c 2 = Real.exp 4 := by simpa only [(by norm_num : (2 : ℝ) * 2 = 4)] using hint_c 2
  refine ⟨hs₀, fun T ↦ isSwitchedIVPSol_iff.mpr ⟨(by fun_prop : ContDiff ℝ 1 (fun τ : ℝ ↦
      (Real.exp (T * τ), (0 : ℝ →L[ℝ] ℝ)))).contDiffOn.absolutelyContinuousOnInterval,
      by simp [s₀, x_fam, p_zero], fun _ ↦ Eventually.of_forall fun τ ↦ ?_⟩, hdc,
    isFreeTimeCase2GenCostateSol_iff.mpr ⟨(by dsimp [y₁]; fun_prop :
      ContDiff ℝ 1 (y₁ 1)).contDiffOn.absolutelyContinuousOnInterval,
      (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval,
      by rw [hs₀.last_eq]; simp [C₀, y₁], rfl, fun j ↦ Eventually.of_forall (hy_ode 1 j)⟩,
    by simpa only [mul_one, hdc] using hint_c 1, by simp [C₀, y₁], rfl, hy_ode 2, h2, fun h ↦ ?_⟩
  · rw [case2CoupledField_apply, Prod.smul_mk]
    exact (by simpa only [x_fam, mul_one, smul_eq_mul, mul_comm] using
      ((hasDerivAt_id' τ).const_mul T).exp : HasDerivAt (x_fam T) (T • x_fam T τ) τ).prodMk
      (by simpa [p_zero] using hasDerivAt_const τ (0 : ℝ →L[ℝ] ℝ))
  · rw [h2, hdc] at h; have h42 := Real.exp_injective h; norm_num at h42
/-- Negative witness showing `IsTerminalTimeCostateSol` is non-tautological on `ℝ`. -/
theorem witness_not_isTerminalTimeCostateSol :
    ¬ IsTerminalTimeCostateSol (uniformSwitchSchedule 0 1) (fun z : ℝ ↦ z) 1
      (fun (_ : Fin 1) (_ _ : ℝ) ↦ (0 : ℝ)) (fun _ ↦ 0) (fun _ ↦ 0) := by
  rw [isTerminalTimeCostateSol_iff, isSwitchedDualCostateSol_iff]
  rintro ⟨_, h1, _⟩; have h := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) h1; simp at h
/-- Negative witness showing `IsFreeTimeCase2GenCostateSol` is non-tautological on `ℝ`. -/
theorem witness_not_isFreeTimeCase2GenCostateSol :
    ¬ IsFreeTimeCase2GenCostateSol (uniformSwitchSchedule 0 1) (fun z : ℝ ↦ z) 1
      (fun (_ : Fin 1) (_ : ℝ) (_ : ℝ →L[ℝ] ℝ) (_ : ℝ) ↦ (0 : ℝ))
      (fun (_ : Fin 1) (_ : ℝ) (_ : ℝ →L[ℝ] ℝ) (_ : ℝ) ↦ (0 : ℝ →L[ℝ] ℝ))
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) := by
  rw [isFreeTimeCase2GenCostateSol_iff]
  rintro ⟨_, _, h1, _, _⟩; have h := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) h1; simp at h
end FreeTerminalTimeCase2
end Papers.arxiv_2011_10022

