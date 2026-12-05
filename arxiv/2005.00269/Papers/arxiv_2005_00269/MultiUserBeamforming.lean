module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaohui Yang, Mingzhe Chen, Walid Saad, Wei
   Xu, Mohammad Shikh-Bahaei, H. Vincent Poor, Shuguang Cui, "Energy-Efficient Wireless
   Communications with Distributed Reconfigurable Intelligent Surfaces", arXiv:2005.00269 (v1),
   https://arxiv.org/abs/2005.00269. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Fractional.Dinkelbach
public import Papers.arxiv_2005_00269.MultiUserPhase
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Multi-User Beamforming Optimization via Successive Convex Approximation and Dinkelbach's Method

Formalizes Subsection IV-B of Yang et al., *Energy-Efficient Wireless Communications with
Distributed Reconfigurable Intelligent Surfaces* (`arXiv:2005.00269v1`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations
- `Papers.arxiv_2005_00269.beamformingSlackEE`, `FeasibleBeamformingSlack`,
  `beamformingSlack_eq_userSINR_of_isMaxOn`, `isMaxOn_beamformingSlack_iff_energyEfficiency`,
  `le_userSINR_iff_exists_gamma`.
- `Papers.arxiv_2005_00269.rotateBeamformer`, `totalTransmitPower_rotateBeamformer`,
  `totalPower_rotateBeamformer`, `userSINR_rotateBeamformer`,
  `re_inner_rotateBeamformer_eq_norm`,
  `mul_le_norm_inner_sq_iff_sqrt_le_re_rotateBeamformer`.
- `Papers.arxiv_2005_00269.geomMeanTaylorUpper`, `geomMeanTaylorUpper_self`,
  `geomMeanTaylorUpper_eq_half_add`, `sqrt_mul_le_geomMeanTaylorUpper`.
- `Papers.arxiv_2005_00269.FeasibleBeamformingSCA`, `feasibleBeamformingSCA_imp_slack`,
  `feasibleBeamformingSCA_imp_multiUser`, `feasibleBeamformingSCA_rotateBeamformer_self`,
  `MUBeamSCASet`, `convex_feasibleBeamformingSCA`, `beamformingSCANum`, `beamformingSCADenom`,
  `concaveOn_beamformingSCANum`, `convexOn_beamformingSCADenom`,
  `isMaxOn_beamformingSCA_iff_dinkelbach`, `energyEfficiency_mono_of_beamformingSCA_step`,
  `exists_feasibleBeamformingSCA_witness_K2_L2_M2`.

## Source correspondence
- Subsection IV-B (`RIS_EE_version3.tex:1022–1095`): Eqs. (50)–(54).
-/

public section
namespace Papers.arxiv_2005_00269
open Matrix Finset
section MultiUserBeamforming

/-- Joint variable $(\boldsymbol{w}, \boldsymbol{\zeta}, \boldsymbol{\gamma})$ for beamforming. -/
abbrev MUBeamSCAVar (K M : ℕ) : Type := MUBeamformer K M × (Fin K → ℝ) × (Fin K → ℝ)
variable {K L M : ℕ} {N : Fin L → ℕ}

private theorem sq_convex_comb_le {x y a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := by
  have h : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
    rw [← one_mul (a * x ^ 2 + b * y ^ 2), ← hab]; ring
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
private theorem norm_sq_smul_add_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖a • u + b • v‖ ^ 2 ≤ a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans_eq
    (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])) 2).trans
    (sq_convex_comb_le ha hb hab)
private theorem const_le_convex_comb {c x y a b : ℝ} (hx : c ≤ x) (hy : c ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : c ≤ a * x + b * y := by
  have hc : (a + b) * c = c := by rw [hab, one_mul]
  linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]
private theorem logb_two_concave_comb {x y a b : ℝ} (hx : 0 < 1 + x) (hy : 0 < 1 + y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * Real.logb 2 (1 + x) + b * Real.logb 2 (1 + y) ≤ Real.logb 2 (1 + (a * x + b * y)) := by
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2 hx hy ha hb hab; simp only [smul_eq_mul] at hlog
  rw [show a * (1 + x) + b * (1 + y) = 1 + (a * x + b * y) by nlinarith] at hlog
  simp only [Real.logb]; rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right hlog (Real.log_pos (by norm_num)).le
private theorem sum_logb_concave_comb (η₁ η₂ : Fin K → ℝ) {a b : ℝ}
    (h₁ : ∀ k, 0 < 1 + η₁ k) (h₂ : ∀ k, 0 < 1 + η₂ k) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * (∑ k, Real.logb 2 (1 + η₁ k)) + b * (∑ k, Real.logb 2 (1 + η₂ k)) ≤
      ∑ k, Real.logb 2 (1 + (a * η₁ k + b * η₂ k)) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ ↦ logb_two_concave_comb (h₁ k) (h₂ k) ha hb hab
private theorem rpow_rate_floor_iff {B R γ : ℝ} (hB : 0 < B) (hγ : -1 < γ) :
    (2 : ℝ) ^ (R / B) - 1 ≤ γ ↔ R ≤ B * Real.logb 2 (1 + γ) := by
  rw [sub_le_iff_le_add', ← Real.le_logb_iff_rpow_le (by norm_num) (by linarith),
    div_le_iff₀ hB, mul_comm]
private theorem rpow_two_pos (x : ℝ) : 0 < (2 : ℝ) ^ x := Real.rpow_pos_of_pos (by norm_num) x
private theorem sum_logb_le_of_floor {η γ : Fin K → ℝ} {B : ℝ} {R : Fin K → ℝ}
    (hfl : ∀ k, (2 : ℝ) ^ (R k / B) - 1 ≤ η k) (hle : ∀ k, η k ≤ γ k) :
    ∑ k, Real.logb 2 (1 + η k) ≤ ∑ k, Real.logb 2 (1 + γ k) :=
  Finset.sum_le_sum fun k _ ↦ Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by linarith [hfl k, rpow_two_pos (R k / B)]) (by linarith [hle k])
private theorem eq_of_sum_logb_ge {η₁ η₂ : Fin K → ℝ} (hle : ∀ k, η₁ k ≤ η₂ k)
    (hpos : ∀ k, 0 < 1 + η₁ k)
    (hsum : ∑ k, Real.logb 2 (1 + η₂ k) ≤ ∑ k, Real.logb 2 (1 + η₁ k)) (k : Fin K) :
    η₁ k = η₂ k := by
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin K)),
      Real.logb 2 (1 + η₁ i) ≤ Real.logb 2 (1 + η₂ i) := fun i _ ↦
    Real.logb_le_logb_of_le (by norm_num) (hpos i) (by linarith [hle i])
  have hall := (Finset.sum_eq_sum_iff_of_le hterm).mp (le_antisymm (Finset.sum_le_sum hterm) hsum)
  linarith [(Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 2)).injOn (hpos k)
    (lt_of_lt_of_le (hpos k) (by linarith [hle k])) (hall k (Finset.mem_univ k))]

/-! ### Slack Beamforming Subproblem and Phase-Alignment Reformulation -/

/-- Fractional energy-efficiency objective for the slack beamforming subproblem. -/
noncomputable def beamformingSlackEE (net : RISNetwork K L M N) (x : Fin L → ℝ)
    (w : MUBeamformer K M) (ζ : Fin K → ℝ) : ℝ :=
  (net.B * ∑ k, Real.logb 2 (1 + ζ k)) / totalPower net w x
theorem beamformingSlackEE_def (net : RISNetwork K L M N) (x) : beamformingSlackEE net x =
    fun w ζ ↦ (net.B * ∑ k, Real.logb 2 (1 + ζ k)) / totalPower net w x := by rfl
@[simp, grind =] theorem beamformingSlackEE_apply (net : RISNetwork K L M N) (x w ζ) :
    beamformingSlackEE net x w ζ = (net.B * ∑ k, Real.logb 2 (1 + ζ k)) / totalPower net w x :=
  by rfl
/-- Feasibility predicate for the slack multi-user beamforming subproblem. -/
def FeasibleBeamformingSlack (net : RISNetwork K L M N) (θ : MUPhaseAngles L N) (x : Fin L → ℝ)
    (w : MUBeamformer K M) (ζ : Fin K → ℝ) : Prop :=
  (∀ k, ζ k ≤ userSINR net θ x w k) ∧ totalTransmitPower w ≤ net.P_max ∧
    (∀ k, (2 : ℝ) ^ (net.R_req k / net.B) - 1 ≤ ζ k)
theorem FeasibleBeamformingSlack_def (net : RISNetwork K L M N) (θ x) :
    FeasibleBeamformingSlack net θ x = fun w ζ ↦ (∀ k, ζ k ≤ userSINR net θ x w k) ∧
      totalTransmitPower w ≤ net.P_max ∧ (∀ k, (2 : ℝ) ^ (net.R_req k / net.B) - 1 ≤ ζ k) := by rfl
@[simp, grind =] theorem feasibleBeamformingSlack_iff (net : RISNetwork K L M N) (θ x w ζ) :
    FeasibleBeamformingSlack net θ x w ζ ↔ (∀ k, ζ k ≤ userSINR net θ x w k) ∧
      totalTransmitPower w ≤ net.P_max ∧ (∀ k, (2 : ℝ) ^ (net.R_req k / net.B) - 1 ≤ ζ k) := by rfl
/-- At any maximizer of `beamformingSlackEE` over `FeasibleBeamformingSlack` with $B > 0$ and
positive total power, the SINR slack constraints hold with equality $\zeta_k^* =
\gamma_k(\boldsymbol{w}^*)$ for every user $k$. -/
theorem beamformingSlack_eq_userSINR_of_isMaxOn {net : RISNetwork K L M N} {θ x wStar ζStar}
    (hB : 0 < net.B) (hP : 0 < totalPower net wStar x)
    (hfeas : FeasibleBeamformingSlack net θ x wStar ζStar)
    (hmax : IsMaxOn (fun q : MUBeamformer K M × (Fin K → ℝ) ↦ beamformingSlackEE net x q.1 q.2)
      {q | FeasibleBeamformingSlack net θ x q.1 q.2} (wStar, ζStar)) :
    ∀ k, ζStar k = userSINR net θ x wStar k := by
  rcases hfeas with ⟨hsinr, hpow, hfl⟩
  have hee := isMaxOn_iff.mp hmax (wStar, userSINR net θ x wStar)
    ⟨fun _ ↦ le_rfl, hpow, fun k ↦ (hfl k).trans (hsinr k)⟩
  exact eq_of_sum_logb_ge hsinr (fun k ↦ by linarith [hfl k, rpow_two_pos (net.R_req k / net.B)])
    (le_of_mul_le_mul_left ((div_le_div_iff_of_pos_right hP).mp hee) hB)
/-- Equivalence between maximizing `beamformingSlackEE` over `FeasibleBeamformingSlack` and
maximizing `energyEfficiency` over `FeasibleMultiUser` for fixed $(\boldsymbol{\theta},
\boldsymbol{x})$. -/
theorem isMaxOn_beamformingSlack_iff_energyEfficiency {net : RISNetwork K L M N} {θ x wStar}
    (hB : 0 < net.B) (hP : ∀ w, totalTransmitPower w ≤ net.P_max → 0 < totalPower net w x)
    (hθ : PhaseInRange θ) (hx : BinaryOnOff x) :
    (IsMaxOn (fun q : MUBeamformer K M × (Fin K → ℝ) ↦ beamformingSlackEE net x q.1 q.2)
      {q | FeasibleBeamformingSlack net θ x q.1 q.2} (wStar, userSINR net θ x wStar) ∧
      FeasibleBeamformingSlack net θ x wStar (userSINR net θ x wStar)) ↔
      (IsMaxOn (fun w ↦ energyEfficiency net θ w x) {w | FeasibleMultiUser net θ w x} wStar ∧
        FeasibleMultiUser net θ wStar x) := by
  have hfeas_iff : ∀ w, FeasibleBeamformingSlack net θ x w (userSINR net θ x w) ↔
      FeasibleMultiUser net θ w x := fun w ↦ by
    simp only [feasibleBeamformingSlack_iff, feasibleMultiUser_iff, le_rfl, implies_true,
      true_and, userRate_apply]
    exact ⟨fun ⟨hw, hfl⟩ ↦ ⟨fun k ↦ (rpow_rate_floor_iff hB
        (by linarith [userSINR_nonneg net θ x w k])).mp (hfl k), hw, hθ, hx⟩,
      fun ⟨hr, hw, _, _⟩ ↦ ⟨hw, fun k ↦ (rpow_rate_floor_iff hB
        (by linarith [userSINR_nonneg net θ x w k])).mpr (hr k)⟩⟩
  have hobj : ∀ w, beamformingSlackEE net x w (userSINR net θ x w) =
      energyEfficiency net θ w x := fun w ↦ by
    rw [beamformingSlackEE_apply, energyEfficiency_apply, sumRate_apply]
  refine ⟨fun ⟨hmax, hf⟩ ↦ ⟨isMaxOn_iff.mpr fun w hw ↦ ?_, (hfeas_iff wStar).mp hf⟩,
    fun ⟨hmax, hf⟩ ↦ ⟨isMaxOn_iff.mpr ?_, (hfeas_iff wStar).mpr hf⟩⟩
  · rw [← hobj w, ← hobj wStar]
    exact isMaxOn_iff.mp hmax (w, userSINR net θ x w) ((hfeas_iff w).mpr hw)
  · rintro ⟨w, ζ⟩ ⟨hsinr, hw, hfl⟩
    have hw_mu := (hfeas_iff w).mp ⟨fun _ ↦ le_rfl, hw, fun k ↦ (hfl k).trans (hsinr k)⟩
    have h1 : beamformingSlackEE net x w ζ ≤ beamformingSlackEE net x w (userSINR net θ x w) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sum_logb_le_of_floor hfl hsinr) hB.le) (hP w hw).le
    change beamformingSlackEE net x w ζ ≤ beamformingSlackEE net x wStar (userSINR net θ x wStar)
    rw [hobj wStar]; exact h1.trans ((hobj w).le.trans (isMaxOn_iff.mp hmax w hw_mu))
/-- Equivalence between $\zeta_k \le \mathrm{userSINR}_k$ and existence of an interference slack
$\gamma_k > 0$ bounding `interferencePlusNoise` with $\gamma_k \zeta_k \le
|\tilde{\boldsymbol{g}}_k^H \boldsymbol{w}_k|^2$. -/
theorem le_userSINR_iff_exists_gamma {net : RISNetwork K L M N} {θ x w k ζ_k}
    (hσ : 0 < net.σ) (hζ : 0 ≤ ζ_k) :
    ζ_k ≤ userSINR net θ x w k ↔ ∃ γ_k > 0, interferencePlusNoise net θ x w k ≤ γ_k ∧
      γ_k * ζ_k ≤ ‖@inner ℂ _ _ (effectiveChannel net θ x k) (w k)‖ ^ 2 := by
  have hd := interferencePlusNoise_pos net θ x w k hσ.ne'; rw [userSINR_apply]
  refine ⟨fun h ↦ ⟨interferencePlusNoise net θ x w k, hd, le_rfl,
    by rw [mul_comm]; exact (le_div_iff₀ hd).mp h⟩, ?_⟩
  rintro ⟨γ_k, _, hγ, hmul⟩; rw [le_div_iff₀ hd]; linarith [mul_le_mul_of_nonneg_right hγ hζ]
/-- Phase-aligned beamformer with real nonnegative desired inner products. -/
noncomputable def rotateBeamformer (net : RISNetwork K L M N) (θ : MUPhaseAngles L N)
    (x : Fin L → ℝ) (w : MUBeamformer K M) (k : Fin K) : EuclideanSpace ℂ (Fin M) :=
  Complex.exp (-Complex.I *
    (Complex.arg (@inner ℂ _ _ (effectiveChannel net θ x k) (w k)) : ℂ)) • w k
theorem rotateBeamformer_def (net : RISNetwork K L M N) (θ x w) : rotateBeamformer net θ x w =
    fun k ↦ Complex.exp (-Complex.I *
      (Complex.arg (@inner ℂ _ _ (effectiveChannel net θ x k) (w k)) : ℂ)) • w k := by rfl
@[simp, grind =] theorem rotateBeamformer_apply (net : RISNetwork K L M N) (θ x w k) :
    rotateBeamformer net θ x w k = Complex.exp (-Complex.I *
      (Complex.arg (@inner ℂ _ _ (effectiveChannel net θ x k) (w k)) : ℂ)) • w k := by rfl
private theorem norm_exp_neg_I_mul_ofReal (r : ℝ) : ‖Complex.exp (-Complex.I * (r : ℂ))‖ = 1 := by
  rw [show -Complex.I * (r : ℂ) = Complex.I * ((-r : ℝ) : ℂ) by push_cast; ring]
  exact Complex.norm_exp_I_mul_ofReal (-r)
/-- Phase rotation via `rotateBeamformer` preserves `totalTransmitPower`. -/
theorem totalTransmitPower_rotateBeamformer (net : RISNetwork K L M N) (θ x w) :
    totalTransmitPower (rotateBeamformer net θ x w) = totalTransmitPower w := by
  simp only [totalTransmitPower_apply, rotateBeamformer_apply, norm_smul,
    norm_exp_neg_I_mul_ofReal, one_mul]
/-- Phase rotation via `rotateBeamformer` preserves total network power `totalPower`. -/
theorem totalPower_rotateBeamformer (net : RISNetwork K L M N) (θ x w) :
    totalPower net (rotateBeamformer net θ x w) x = totalPower net w x := by
  rw [totalPower_apply, totalPower_apply, totalTransmitPower_rotateBeamformer]
/-- Phase rotation via `rotateBeamformer` leaves every user's SINR invariant. -/
theorem userSINR_rotateBeamformer (net : RISNetwork K L M N) (θ x w m) :
    userSINR net θ x (rotateBeamformer net θ x w) m = userSINR net θ x w m := by
  have hn : ∀ i, ‖@inner ℂ _ _ (effectiveChannel net θ x m) (rotateBeamformer net θ x w i)‖ =
      ‖@inner ℂ _ _ (effectiveChannel net θ x m) (w i)‖ := fun i ↦ by
    rw [rotateBeamformer_apply, inner_smul_right, norm_mul, norm_exp_neg_I_mul_ofReal, one_mul]
  simp only [userSINR_apply, interferencePlusNoise_apply, hn]
/-- Phase alignment via `rotateBeamformer` makes the desired inner product real and equal to its
norm $\mathrm{Re}(\tilde{\boldsymbol{g}}_k^H \tilde{\boldsymbol{w}}_k) = |\tilde{\boldsymbol{g}}_k^H
\boldsymbol{w}_k|$. -/
theorem re_inner_rotateBeamformer_eq_norm (net : RISNetwork K L M N) (θ x w k) :
    (@inner ℂ _ _ (effectiveChannel net θ x k) (rotateBeamformer net θ x w k)).re =
      ‖@inner ℂ _ _ (effectiveChannel net θ x k) (w k)‖ := by
  set z := @inner ℂ _ _ (effectiveChannel net θ x k) (w k)
  rw [rotateBeamformer_apply, inner_smul_right]
  have hz : Complex.exp (-Complex.I * (Complex.arg z : ℂ)) * z = (‖z‖ : ℂ) := by
    nth_rw 2 [(Complex.norm_mul_exp_arg_mul_I z).symm]; rw [mul_left_comm, ← Complex.exp_add,
      show -Complex.I * (Complex.arg z : ℂ) + (Complex.arg z : ℂ) * Complex.I = 0 by ring,
      Complex.exp_zero, mul_one]
  rw [hz, Complex.ofReal_re]
/-- Equivalence between $\gamma_k \zeta_k \le |\tilde{\boldsymbol{g}}_k^H \boldsymbol{w}_k|^2$ and
$\sqrt{\gamma_k \zeta_k} \le \mathrm{Re}(\tilde{\boldsymbol{g}}_k^H \tilde{\boldsymbol{w}}_k)$ for
the phase-aligned beamformer. -/
theorem mul_le_norm_inner_sq_iff_sqrt_le_re_rotateBeamformer {net : RISNetwork K L M N}
    {θ x w k γ_k ζ_k} :
    γ_k * ζ_k ≤ ‖@inner ℂ _ _ (effectiveChannel net θ x k) (w k)‖ ^ 2 ↔ Real.sqrt (γ_k * ζ_k) ≤
      (@inner ℂ _ _ (effectiveChannel net θ x k) (rotateBeamformer net θ x w k)).re := by
  rw [re_inner_rotateBeamformer_eq_norm, Real.sqrt_le_iff]
  exact ⟨fun h ↦ ⟨norm_nonneg _, h⟩, fun h ↦ h.2⟩

/-! ### Geometric-Mean Majorization and Convex Fractional Beamforming SCA -/

/-- First-order AM-GM Taylor majorant of $\sqrt{\gamma \zeta}$ around $(\gamma_0, \zeta_0)$. -/
noncomputable def geomMeanTaylorUpper (γPrev ζPrev γ ζ : ℝ) : ℝ :=
  Real.sqrt (γPrev * ζPrev) + (1 / 2 : ℝ) * Real.sqrt (γPrev / ζPrev) * (ζ - ζPrev) +
    (1 / 2 : ℝ) * Real.sqrt (ζPrev / γPrev) * (γ - γPrev)
theorem geomMeanTaylorUpper_def : geomMeanTaylorUpper = fun γPrev ζPrev γ ζ ↦
    Real.sqrt (γPrev * ζPrev) + (1 / 2 : ℝ) * Real.sqrt (γPrev / ζPrev) * (ζ - ζPrev) +
      (1 / 2 : ℝ) * Real.sqrt (ζPrev / γPrev) * (γ - γPrev) := by rfl
@[simp, grind =] theorem geomMeanTaylorUpper_apply (γPrev ζPrev γ ζ : ℝ) :
    geomMeanTaylorUpper γPrev ζPrev γ ζ =
      Real.sqrt (γPrev * ζPrev) + (1 / 2 : ℝ) * Real.sqrt (γPrev / ζPrev) * (ζ - ζPrev) +
        (1 / 2 : ℝ) * Real.sqrt (ζPrev / γPrev) * (γ - γPrev) := by rfl
/-- Tightness of `geomMeanTaylorUpper` at the expansion point $(\gamma_0, \zeta_0)$. -/
theorem geomMeanTaylorUpper_self (γPrev ζPrev : ℝ) :
    geomMeanTaylorUpper γPrev ζPrev γPrev ζPrev = Real.sqrt (γPrev * ζPrev) := by simp
/-- Algebraic simplification of `geomMeanTaylorUpper` to the weighted arithmetic mean
$\frac{1}{2}(\sqrt{\gamma_0 / \zeta_0}\,\zeta + \sqrt{\zeta_0 / \gamma_0}\,\gamma)$ for positive
$(\gamma_0, \zeta_0)$. -/
theorem geomMeanTaylorUpper_eq_half_add {γPrev ζPrev : ℝ} (hγPrev : 0 < γPrev)
    (hζPrev : 0 < ζPrev) (γ ζ : ℝ) : geomMeanTaylorUpper γPrev ζPrev γ ζ =
      (1 / 2 : ℝ) * (Real.sqrt (γPrev / ζPrev) * ζ + Real.sqrt (ζPrev / γPrev) * γ) := by
  rw [geomMeanTaylorUpper_apply, Real.sqrt_mul hγPrev.le, Real.sqrt_div hγPrev.le,
    Real.sqrt_div hζPrev.le]
  have h1 : Real.sqrt γPrev / Real.sqrt ζPrev * ζPrev = Real.sqrt γPrev * Real.sqrt ζPrev := by
    have hsq := Real.sq_sqrt hζPrev.le; field_simp [Real.sqrt_ne_zero'.mpr hζPrev]; linarith
  have h2 : Real.sqrt ζPrev / Real.sqrt γPrev * γPrev = Real.sqrt γPrev * Real.sqrt ζPrev := by
    have hsq := Real.sq_sqrt hγPrev.le; field_simp [Real.sqrt_ne_zero'.mpr hγPrev]; linarith
  nlinarith
/-- Global AM-GM upper-bound property $\sqrt{\gamma \zeta} \le
\mathrm{geomMeanTaylorUpper}(\gamma_0, \zeta_0, \gamma, \zeta)$ for $\gamma_0, \zeta_0 > 0$ and
$\gamma, \zeta \ge 0$. -/
theorem sqrt_mul_le_geomMeanTaylorUpper {γPrev ζPrev γ ζ : ℝ} (hγPrev : 0 < γPrev)
    (hζPrev : 0 < ζPrev) (hγ : 0 ≤ γ) (hζ : 0 ≤ ζ) :
    Real.sqrt (γ * ζ) ≤ geomMeanTaylorUpper γPrev ζPrev γ ζ := by
  let A := Real.sqrt (γPrev / ζPrev) * ζ; let B := Real.sqrt (ζPrev / γPrev) * γ
  have hA : 0 ≤ A := mul_nonneg (Real.sqrt_nonneg _) hζ
  have hB : 0 ≤ B := mul_nonneg (Real.sqrt_nonneg _) hγ
  have hAB : A * B = γ * ζ := by
    simp only [A, B, Real.sqrt_div hγPrev.le, Real.sqrt_div hζPrev.le]
    field_simp [Real.sqrt_ne_zero'.mpr hγPrev, Real.sqrt_ne_zero'.mpr hζPrev]
  rw [geomMeanTaylorUpper_eq_half_add hγPrev hζPrev, ← hAB, Real.sqrt_mul hA]
  nlinarith [sq_nonneg (Real.sqrt A - Real.sqrt B), Real.sq_sqrt hA, Real.sq_sqrt hB]
/-- Feasibility predicate for the approximated convex beamforming SCA subproblem. -/
def FeasibleBeamformingSCA (net : RISNetwork K L M N) (θ : MUPhaseAngles L N) (x : Fin L → ℝ)
    (γPrev ζPrev : Fin K → ℝ) (w : MUBeamformer K M) (ζ γ : Fin K → ℝ) : Prop :=
  (∀ k, interferencePlusNoise net θ x w k ≤ γ k) ∧
    (∀ k, geomMeanTaylorUpper (γPrev k) (ζPrev k) (γ k) (ζ k) ≤
      (@inner ℂ _ _ (effectiveChannel net θ x k) (w k)).re) ∧
    totalTransmitPower w ≤ net.P_max ∧
    (∀ k, (2 : ℝ) ^ (net.R_req k / net.B) - 1 ≤ ζ k) ∧ (∀ k, 0 ≤ γ k)
theorem FeasibleBeamformingSCA_def (net : RISNetwork K L M N) (θ x γPrev ζPrev) :
    FeasibleBeamformingSCA net θ x γPrev ζPrev = fun w ζ γ ↦
      (∀ k, interferencePlusNoise net θ x w k ≤ γ k) ∧
      (∀ k, geomMeanTaylorUpper (γPrev k) (ζPrev k) (γ k) (ζ k) ≤
        (@inner ℂ _ _ (effectiveChannel net θ x k) (w k)).re) ∧
      totalTransmitPower w ≤ net.P_max ∧
      (∀ k, (2 : ℝ) ^ (net.R_req k / net.B) - 1 ≤ ζ k) ∧ (∀ k, 0 ≤ γ k) := by rfl
@[simp, grind =] theorem feasibleBeamformingSCA_iff (net : RISNetwork K L M N)
    (θ x γPrev ζPrev w ζ γ) : FeasibleBeamformingSCA net θ x γPrev ζPrev w ζ γ ↔
      (∀ k, interferencePlusNoise net θ x w k ≤ γ k) ∧
      (∀ k, geomMeanTaylorUpper (γPrev k) (ζPrev k) (γ k) (ζ k) ≤
        (@inner ℂ _ _ (effectiveChannel net θ x k) (w k)).re) ∧
      totalTransmitPower w ≤ net.P_max ∧
      (∀ k, (2 : ℝ) ^ (net.R_req k / net.B) - 1 ≤ ζ k) ∧ (∀ k, 0 ≤ γ k) := by rfl
/-- Every feasible solution of `FeasibleBeamformingSCA` satisfies `FeasibleBeamformingSlack`. -/
theorem feasibleBeamformingSCA_imp_slack {net : RISNetwork K L M N} {θ x γPrev ζPrev w ζ γ}
    (hσ : 0 < net.σ) (hB : 0 < net.B) (hR : ∀ k, 0 ≤ net.R_req k)
    (hγPrev : ∀ k, 0 < γPrev k) (hζPrev : ∀ k, 0 < ζPrev k)
    (hsca : FeasibleBeamformingSCA net θ x γPrev ζPrev w ζ γ) :
    FeasibleBeamformingSlack net θ x w ζ := by
  rcases hsca with ⟨hinterf, hsoc, hpow, hfl, hγ0⟩; refine ⟨fun k ↦ ?_, hpow, hfl⟩
  have hζ0 : 0 ≤ ζ k := by
    linarith [hfl k, Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (div_nonneg (hR k) hB.le)]
  refine (le_userSINR_iff_exists_gamma hσ hζ0).mpr ⟨γ k,
    lt_of_lt_of_le (interferencePlusNoise_pos net θ x w k hσ.ne') (hinterf k), hinterf k, ?_⟩
  have hle := (sqrt_mul_le_geomMeanTaylorUpper (hγPrev k) (hζPrev k) (hγ0 k) hζ0).trans
    ((hsoc k).trans (Complex.re_le_norm _))
  exact (Real.sq_sqrt (mul_nonneg (hγ0 k) hζ0)).symm.le.trans
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2)
/-- Every feasible solution of `FeasibleBeamformingSCA` satisfies `FeasibleMultiUser` when paired
with in-range phases $\boldsymbol{\theta}$ and binary RIS activations $\boldsymbol{x}$. -/
theorem feasibleBeamformingSCA_imp_multiUser {net : RISNetwork K L M N} {θ x γPrev ζPrev w ζ γ}
    (hσ : 0 < net.σ) (hB : 0 < net.B) (hR : ∀ k, 0 ≤ net.R_req k) (hγPrev : ∀ k, 0 < γPrev k)
    (hζPrev : ∀ k, 0 < ζPrev k) (hθ : PhaseInRange θ) (hx : BinaryOnOff x)
    (hsca : FeasibleBeamformingSCA net θ x γPrev ζPrev w ζ γ) : FeasibleMultiUser net θ w x := by
  rcases feasibleBeamformingSCA_imp_slack hσ hB hR hγPrev hζPrev hsca with ⟨hsinr, hpow, hfl⟩
  refine (feasibleMultiUser_iff net θ w x).mpr ⟨fun k ↦ ?_, hpow, hθ, hx⟩
  rw [userRate_apply]; exact (rpow_rate_floor_iff hB
    (by linarith [userSINR_nonneg net θ x w k])).mp ((hfl k).trans (hsinr k))
/-- Phase-aligning a feasible previous iterate via `rotateBeamformer` yields a self-feasible point
for `FeasibleBeamformingSCA`. -/
theorem feasibleBeamformingSCA_rotateBeamformer_self {net : RISNetwork K L M N}
    {θ x wPrev ζPrev γPrev} (hinterf : ∀ k, interferencePlusNoise net θ x wPrev k ≤ γPrev k)
    (hbil : ∀ k, γPrev k * ζPrev k ≤ ‖@inner ℂ _ _ (effectiveChannel net θ x k) (wPrev k)‖ ^ 2)
    (hpow : totalTransmitPower wPrev ≤ net.P_max)
    (hfl : ∀ k, (2 : ℝ) ^ (net.R_req k / net.B) - 1 ≤ ζPrev k) (hγ0 : ∀ k, 0 ≤ γPrev k) :
    FeasibleBeamformingSCA net θ x γPrev ζPrev (rotateBeamformer net θ x wPrev) ζPrev γPrev := by
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, ?_, hfl, hγ0⟩
  · have hn : ∀ i, ‖@inner ℂ _ _ (effectiveChannel net θ x k) (rotateBeamformer net θ x wPrev i)‖ =
        ‖@inner ℂ _ _ (effectiveChannel net θ x k) (wPrev i)‖ := fun i ↦ by
      rw [rotateBeamformer_apply, inner_smul_right, norm_mul, norm_exp_neg_I_mul_ofReal, one_mul]
    simpa only [interferencePlusNoise_apply, hn] using hinterf k
  · rw [geomMeanTaylorUpper_self]
    exact mul_le_norm_inner_sq_iff_sqrt_le_re_rotateBeamformer.mp (hbil k)
  · rwa [totalTransmitPower_rotateBeamformer]
private theorem inner_real_smul_right (u v : EuclideanSpace ℂ (Fin M)) (r : ℝ) :
    @inner ℂ _ _ u (r • v) = r • @inner ℂ _ _ u v := by
  rw [← Complex.coe_smul, inner_smul_right, Complex.real_smul]
private theorem totalTransmitPower_convex_comb (w₁ w₂ : MUBeamformer K M) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    totalTransmitPower (a • w₁ + b • w₂) ≤
      a * totalTransmitPower w₁ + b * totalTransmitPower w₂ := by
  simp only [totalTransmitPower_apply]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ ↦ norm_sq_smul_add_le (w₁ k) (w₂ k) ha hb hab
private theorem affine_two_comb (c₀ c₁ c₂ u₀ v₀ u₁ v₁ u₂ v₂ : ℝ) {a b : ℝ} (hab : a + b = 1) :
    c₀ + c₁ * (a * v₁ + b * v₂ - v₀) + c₂ * (a * u₁ + b * u₂ - u₀) =
      a * (c₀ + c₁ * (v₁ - v₀) + c₂ * (u₁ - u₀)) +
      b * (c₀ + c₁ * (v₂ - v₀) + c₂ * (u₂ - u₀)) := by
  obtain rfl : b = 1 - a := by linarith
  ring
/-- Feasible set of the beamforming SCA subproblem. -/
abbrev MUBeamSCASet (net : RISNetwork K L M N) (θ : MUPhaseAngles L N) (x : Fin L → ℝ)
    (γPrev ζPrev : Fin K → ℝ) : Set (MUBeamSCAVar K M) :=
  {q | FeasibleBeamformingSCA net θ x γPrev ζPrev q.1 q.2.1 q.2.2}
/-- Convexity of `MUBeamSCASet` over $\mathbb{R}$. -/
theorem convex_feasibleBeamformingSCA (net : RISNetwork K L M N) (θ x γPrev ζPrev) :
    Convex ℝ (MUBeamSCASet net θ x γPrev ζPrev) := by
  rintro ⟨w₁, ζ₁, γ₁⟩ ⟨hint₁, hsoc₁, hpow₁, hfl₁, hγ₁⟩
    ⟨w₂, ζ₂, γ₂⟩ ⟨hint₂, hsoc₂, hpow₂, hfl₂, hγ₂⟩ a b ha hb hab
  rw [Set.mem_ofPred_eq]; change FeasibleBeamformingSCA net θ x γPrev ζPrev
    (a • w₁ + b • w₂) (a • ζ₁ + b • ζ₂) (a • γ₁ + b • γ₂)
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, ?_, fun k ↦ const_le_convex_comb (hfl₁ k) (hfl₂ k) ha hb hab,
    fun k ↦ add_nonneg (mul_nonneg ha (hγ₁ k)) (mul_nonneg hb (hγ₂ k))⟩
  · have hsum : (∑ i ∈ Finset.univ.erase k,
        ‖@inner ℂ _ _ (effectiveChannel net θ x k) ((a • w₁ + b • w₂) i)‖ ^ 2) ≤
        a * (∑ i ∈ Finset.univ.erase k, ‖@inner ℂ _ _ (effectiveChannel net θ x k) (w₁ i)‖ ^ 2) +
        b * (∑ i ∈ Finset.univ.erase k,
          ‖@inner ℂ _ _ (effectiveChannel net θ x k) (w₂ i)‖ ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum ?_
      intro i _; simp only [Pi.add_apply, Pi.smul_apply, inner_add_right, inner_real_smul_right]
      exact norm_sq_smul_add_le _ _ ha hb hab
    have h1 := hint₁ k; have h2 := hint₂ k
    simp only [interferencePlusNoise_apply] at h1 h2 ⊢
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hsum ⊢; nlinarith
  · have haff : geomMeanTaylorUpper (γPrev k) (ζPrev k)
        (a * γ₁ k + b * γ₂ k) (a * ζ₁ k + b * ζ₂ k) =
        a * geomMeanTaylorUpper (γPrev k) (ζPrev k) (γ₁ k) (ζ₁ k) +
        b * geomMeanTaylorUpper (γPrev k) (ζPrev k) (γ₂ k) (ζ₂ k) := by
      simp only [geomMeanTaylorUpper_apply]; exact affine_two_comb _ _ _ _ _ _ _ _ _ hab
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, inner_add_right, inner_real_smul_right,
      Complex.add_re, Complex.smul_re]
    rw [haff]; linarith [mul_le_mul_of_nonneg_left (hsoc₁ k) ha,
      mul_le_mul_of_nonneg_left (hsoc₂ k) hb]
  · have hp : (a + b) * net.P_max = net.P_max := by rw [hab, one_mul]
    linarith [totalTransmitPower_convex_comb w₁ w₂ ha hb hab,
      mul_le_mul_of_nonneg_left (hpow₁ : totalTransmitPower w₁ ≤ net.P_max) ha,
      mul_le_mul_of_nonneg_left (hpow₂ : totalTransmitPower w₂ ≤ net.P_max) hb]
/-- Numerator $B \sum_{k=1}^K \log_2(1 + \zeta_k)$ of the beamforming fractional SCA problem. -/
noncomputable def beamformingSCANum (net : RISNetwork K L M N) (q : MUBeamSCAVar K M) : ℝ :=
  net.B * ∑ k, Real.logb 2 (1 + q.2.1 k)
theorem beamformingSCANum_def (net : RISNetwork K L M N) : (beamformingSCANum net :
    MUBeamSCAVar K M → ℝ) = fun q ↦ net.B * ∑ k, Real.logb 2 (1 + q.2.1 k) := by rfl
@[simp, grind =] theorem beamformingSCANum_apply (net : RISNetwork K L M N) (q) :
    beamformingSCANum net q = net.B * ∑ k, Real.logb 2 (1 + q.2.1 k) := by rfl
/-- Denominator $P_{\mathrm{t}}(\boldsymbol{w}, \boldsymbol{x})$ of the beamforming SCA problem. -/
noncomputable def beamformingSCADenom (net : RISNetwork K L M N) (x : Fin L → ℝ)
    (q : MUBeamSCAVar K M) : ℝ := totalPower net q.1 x
theorem beamformingSCADenom_def (net : RISNetwork K L M N) (x) :
    (beamformingSCADenom net x : MUBeamSCAVar K M → ℝ) = fun q ↦ totalPower net q.1 x := by rfl
@[simp, grind =] theorem beamformingSCADenom_apply (net : RISNetwork K L M N) (x q) :
    beamformingSCADenom net x q = totalPower net q.1 x := by rfl
/-- Concavity of the fractional numerator `beamformingSCANum` on `MUBeamSCASet`. -/
theorem concaveOn_beamformingSCANum (net : RISNetwork K L M N) (θ x γPrev ζPrev)
    (hB : 0 ≤ net.B) :
    ConcaveOn ℝ (MUBeamSCASet net θ x γPrev ζPrev) (beamformingSCANum net) := by
  refine ⟨convex_feasibleBeamformingSCA net θ x γPrev ζPrev, ?_⟩
  rintro ⟨w₁, ζ₁, γ₁⟩ ⟨_, _, _, hfl₁, _⟩ ⟨w₂, ζ₂, γ₂⟩ ⟨_, _, _, hfl₂, _⟩ a b ha hb hab
  simp only [smul_eq_mul, beamformingSCANum_apply]
  have hsum := sum_logb_concave_comb ζ₁ ζ₂
    (fun k ↦ by linarith [hfl₁ k, rpow_two_pos (net.R_req k / net.B)])
    (fun k ↦ by linarith [hfl₂ k, rpow_two_pos (net.R_req k / net.B)]) ha hb hab
  calc a * (net.B * ∑ k, Real.logb 2 (1 + ζ₁ k)) + b * (net.B * ∑ k, Real.logb 2 (1 + ζ₂ k))
      = net.B * (a * (∑ k, Real.logb 2 (1 + ζ₁ k)) + b * (∑ k, Real.logb 2 (1 + ζ₂ k))) := by ring
    _ ≤ net.B * ∑ k, Real.logb 2 (1 + (a * ζ₁ k + b * ζ₂ k)) := mul_le_mul_of_nonneg_left hsum hB
/-- Convexity of the fractional denominator `beamformingSCADenom` on `MUBeamSCASet`. -/
theorem convexOn_beamformingSCADenom (net : RISNetwork K L M N) (θ x γPrev ζPrev)
    (hμ : 0 ≤ net.μ) :
    ConvexOn ℝ (MUBeamSCASet net θ x γPrev ζPrev) (beamformingSCADenom net x) := by
  refine ⟨convex_feasibleBeamformingSCA net θ x γPrev ζPrev, ?_⟩
  rintro ⟨w₁, ζ₁, γ₁⟩ _ ⟨w₂, ζ₂, γ₂⟩ _ a b ha hb hab
  simp only [smul_eq_mul, beamformingSCADenom_apply, totalPower_apply]
  have hmul := mul_le_mul_of_nonneg_left (totalTransmitPower_convex_comb w₁ w₂ ha hb hab) hμ
  have hc : (a + b) * (net.P_B + (∑ k, net.P_user k) + risPowerConsumption net x) =
      net.P_B + (∑ k, net.P_user k) + risPowerConsumption net x := by rw [hab, one_mul]
  change net.μ * totalTransmitPower (a • w₁ + b • w₂) +
    net.P_B + (∑ k, net.P_user k) + risPowerConsumption net x ≤ _; linarith
/-- Concavity of the parametric Dinkelbach objective and root-optimality equivalence for maximizing
`beamformingSlackEE` over `MUBeamSCASet`. -/
theorem isMaxOn_beamformingSCA_iff_dinkelbach {net : RISNetwork K L M N} {θ x γPrev ζPrev qStar}
    (hB : 0 ≤ net.B) (hμ : 0 ≤ net.μ) (hcircuit : 0 < net.P_B + ∑ k, net.P_user k)
    (hPR : 0 ≤ net.P_R) (hx : ∀ l, 0 ≤ x l) (hqStar : qStar ∈ MUBeamSCASet net θ x γPrev ζPrev)
    {lamStar : ℝ} (hlam : 0 ≤ lamStar) :
    ConcaveOn ℝ (MUBeamSCASet net θ x γPrev ζPrev)
        (PaperLib.Optimization.Dinkelbach.dinkelbachGap (beamformingSCANum net)
          (beamformingSCADenom net x) lamStar) ∧
      ((IsMaxOn (fun q ↦ beamformingSlackEE net x q.1 q.2.1)
          (MUBeamSCASet net θ x γPrev ζPrev) qStar ∧
        beamformingSlackEE net x qStar.1 qStar.2.1 = lamStar) ↔
        (IsMaxOn (PaperLib.Optimization.Dinkelbach.dinkelbachGap (beamformingSCANum net)
            (beamformingSCADenom net x) lamStar) (MUBeamSCASet net θ x γPrev ζPrev) qStar ∧
        PaperLib.Optimization.Dinkelbach.dinkelbachGap (beamformingSCANum net)
          (beamformingSCADenom net x) lamStar qStar = 0)) := by
  refine ⟨PaperLib.Optimization.Dinkelbach.concaveOn_dinkelbachGap
    (concaveOn_beamformingSCANum net θ x γPrev ζPrev hB)
    (convexOn_beamformingSCADenom net θ x γPrev ζPrev hμ) hlam, ?_⟩
  have hg : ∀ q ∈ MUBeamSCASet net θ x γPrev ζPrev, 0 < beamformingSCADenom net x q :=
    fun q _ ↦ totalPower_pos net q.1 x hμ hcircuit hPR hx
  have hfrac : (fun q : MUBeamSCAVar K M ↦ beamformingSlackEE net x q.1 q.2.1) =
      PaperLib.Optimization.Dinkelbach.fractionalRatio (beamformingSCANum net)
        (beamformingSCADenom net x) :=
    funext fun q ↦ by simp [PaperLib.Optimization.Dinkelbach.fractionalRatio_apply]
  rw [hfrac, congrFun hfrac qStar]
  exact PaperLib.Optimization.Dinkelbach.isMaxOn_fractionalRatio_iff_dinkelbachGap_eq
    hg hqStar lamStar
/-- Monotonic improvement of `energyEfficiency` across any feasible beamforming SCA step whose
`beamformingSlackEE` value is at least that of the phase-aligned previous iterate. -/
theorem energyEfficiency_mono_of_beamformingSCA_step {net : RISNetwork K L M N}
    {θ x wPrev wNext ζNext γNext} (hσ : 0 < net.σ) (hB : 0 < net.B) (hR : ∀ k, 0 ≤ net.R_req k)
    (hPNext : 0 < totalPower net wNext x) (hsinr_pos : ∀ k, 0 < userSINR net θ x wPrev k)
    (hscaNext : FeasibleBeamformingSCA net θ x
      (interferencePlusNoise net θ x wPrev) (userSINR net θ x wPrev) wNext ζNext γNext)
    (himpr : beamformingSlackEE net x (rotateBeamformer net θ x wPrev) (userSINR net θ x wPrev) ≤
      beamformingSlackEE net x wNext ζNext) :
    energyEfficiency net θ wPrev x ≤ energyEfficiency net θ wNext x := by
  rcases feasibleBeamformingSCA_imp_slack hσ hB hR
      (fun k ↦ interferencePlusNoise_pos net θ x wPrev k hσ.ne') hsinr_pos hscaNext with
    ⟨hsinrNext, _, hflNext⟩
  have hprev : beamformingSlackEE net x (rotateBeamformer net θ x wPrev)
      (userSINR net θ x wPrev) = energyEfficiency net θ wPrev x := by
    rw [beamformingSlackEE_apply, totalPower_rotateBeamformer, energyEfficiency_apply,
      sumRate_apply]
  have hnext : beamformingSlackEE net x wNext ζNext ≤ energyEfficiency net θ wNext x := by
    rw [beamformingSlackEE_apply, energyEfficiency_apply, sumRate_apply]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sum_logb_le_of_floor hflNext hsinrNext) hB.le) hPNext.le
  exact hprev.symm.le.trans (himpr.trans hnext)

/-! ### Genuine-Carrier Beamforming SCA Non-Vacuity Witness -/

private noncomputable def beamSCAWitnessNet : RISNetwork 2 2 2 (fun _ ↦ 2) :=
  { g := fun k ↦ (2 : ℂ) • EuclideanSpace.single k 1, G := fun _ ↦ 1
    h := fun k _ ↦ EuclideanSpace.single k 1, B := 1, σ := 1, ν := 1, P_B := 1
    P_user := fun _ ↦ 1, P_R := 1, R_req := fun _ ↦ 2, P_max := 10 }
/-- Genuine multi-user ($K = 2, L = 2, M = 2, N_1 = N_2 = 2$) witness jointly inhabiting
`FeasibleMultiUser`, strictly positive `userSINR` for all users, `FeasibleBeamformingSCA`, and
strictly positive `beamformingSlackEE`. -/
theorem exists_feasibleBeamformingSCA_witness_K2_L2_M2 :
    ∃ (net : RISNetwork 2 2 2 (fun _ ↦ 2))
      (θ : MUPhaseAngles 2 (fun _ ↦ 2)) (w wNext : MUBeamformer 2 2) (x : Fin 2 → ℝ)
      (γPrev ζPrev ζ γ : Fin 2 → ℝ),
      FeasibleMultiUser net θ w x ∧ (∀ k, 0 < userSINR net θ x w k) ∧
      FeasibleBeamformingSCA net θ x γPrev ζPrev wNext ζ γ ∧
      0 < beamformingSlackEE net x wNext ζ := by
  let θ0 : MUPhaseAngles 2 (fun _ ↦ 2) := fun _ _ ↦ 0; let x0 : Fin 2 → ℝ := fun _ ↦ 1
  let w0 : MUBeamformer 2 2 := fun k ↦ EuclideanSpace.single k 1
  have hσ1 : beamSCAWitnessNet.σ = 1 := rfl; have hB1 : beamSCAWitnessNet.B = 1 := rfl
  have hR2 : ∀ k, beamSCAWitnessNet.R_req k = 2 := fun _ ↦ rfl
  have hphase : risPhaseMatrix θ0 = fun _ ↦ 1 := by
    ext l i j; simp [θ0, risPhaseMatrix_apply, Matrix.one_apply]
  have heff : ∀ k : Fin 2, effectiveChannel beamSCAWitnessNet θ0 x0 k =
      (4 : ℂ) • EuclideanSpace.single k 1 := fun k ↦ by
    ext m; fin_cases k <;> fin_cases m <;>
      simp [effectiveChannel_apply, cascadedRISChannel_apply, beamSCAWitnessNet, hphase, x0] <;>
      norm_num
  have hinner_eq : ∀ k i : Fin 2, @inner ℂ _ _ (effectiveChannel beamSCAWitnessNet θ0 x0 k)
      (w0 i) = if k = i then 4 else 0 := fun k i ↦ by
    rw [heff k]; fin_cases k <;> fin_cases i <;>
      simp [w0, inner_smul_left, EuclideanSpace.inner_single_left, map_ofNat]
  have hint_eq : ∀ k : Fin 2, interferencePlusNoise beamSCAWitnessNet θ0 x0 w0 k = 1 := fun k ↦ by
    rw [interferencePlusNoise_apply, hσ1, Finset.sum_eq_zero fun i hi ↦ by
      rw [hinner_eq k i]; simp [(Finset.ne_of_mem_erase hi).symm]]; norm_num
  have hsinr_eq : ∀ k : Fin 2, userSINR beamSCAWitnessNet θ0 x0 w0 k = 16 := fun k ↦ by
    rw [userSINR_apply, hinner_eq k k, hint_eq k]; simp; norm_num
  have hpow : totalTransmitPower w0 ≤ beamSCAWitnessNet.P_max := by
    simp [totalTransmitPower_apply, w0, PiLp.norm_single, beamSCAWitnessNet]; norm_num
  have hfeas : FeasibleMultiUser beamSCAWitnessNet θ0 w0 x0 := by
    refine (feasibleMultiUser_iff _ _ _ _).mpr ⟨fun k ↦ ?_, hpow,
      (phaseInRange_iff θ0).mpr fun _ _ ↦ ⟨le_rfl, mul_nonneg (by norm_num) Real.pi_nonneg⟩,
      (binaryOnOff_iff x0).mpr fun _ ↦ Or.inr rfl⟩
    rw [userRate_apply, hsinr_eq k, hB1, hR2 k, one_mul]
    exact (by rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]; norm_num : (2 : ℝ) = Real.logb 2 4).trans_le
      (Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num))
  let γ0 := interferencePlusNoise beamSCAWitnessNet θ0 x0 w0
  let ζ0 := userSINR beamSCAWitnessNet θ0 x0 w0
  let wNext := rotateBeamformer beamSCAWitnessNet θ0 x0 w0
  refine ⟨beamSCAWitnessNet, θ0, w0, wNext, x0, γ0, ζ0, ζ0, γ0, hfeas,
    fun k ↦ by rw [hsinr_eq k]; norm_num,
    feasibleBeamformingSCA_rotateBeamformer_self (fun _ ↦ le_rfl)
      (fun k ↦ by rw [show γ0 k = 1 from hint_eq k, show ζ0 k = 16 from hsinr_eq k,
        hinner_eq k k]; simp; norm_num) hpow
      (fun k ↦ by rw [show ζ0 k = 16 from hsinr_eq k, hB1, hR2 k]; norm_num)
      (fun k ↦ by rw [show γ0 k = 1 from hint_eq k]; norm_num), ?_⟩
  rw [beamformingSlackEE_apply, hB1, one_mul]
  have hpos_num : 0 < ∑ k : Fin 2, Real.logb 2 (1 + ζ0 k) := by
    rw [Fin.sum_univ_two, show ζ0 0 = 16 from hsinr_eq 0, show ζ0 1 = 16 from hsinr_eq 1]
    linarith [Real.logb_pos (by norm_num : (1 : ℝ) < 2) (by norm_num : (1 : ℝ) < 1 + 16)]
  exact div_pos hpos_num (totalPower_pos beamSCAWitnessNet wNext x0
    (by simp [beamSCAWitnessNet]) (by simp [beamSCAWitnessNet]; norm_num)
    (by simp [beamSCAWitnessNet]) (fun _ ↦ by simp [x0]))

end MultiUserBeamforming
end Papers.arxiv_2005_00269
end
