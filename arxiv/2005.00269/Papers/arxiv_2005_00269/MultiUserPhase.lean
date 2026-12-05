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

public import Papers.arxiv_2005_00269.Defs
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Multi-User Phase-Shift Optimization via Penalty and Successive Convex Approximation

Formalizes Subsection IV-A of Yang et al., *Energy-Efficient Wireless Communications with
Distributed Reconfigurable Intelligent Surfaces* (`arXiv:2005.00269v1`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations
- `Papers.arxiv_2005_00269.multiUserPhaseSlackObj`, `FeasibleMultiUserPhaseSlack`,
  `multiUserPhaseSlack_eq_userSINR_of_isMaxOn`, `isMaxOn_multiUserPhaseSlack_iff_energyEfficiency`.
- `Papers.arxiv_2005_00269.muPhaseUnitVec`, `muDirectGain`, `muCascadedVec`,
  `muStackedCascadedVec`, `muAffineGain`, `muSINRFromUnitVec`, `FeasibleMuUnitModulus`,
  `isMaxOn_feasibleMuUnitModulus_iff`, `FeasibleMuPenalty`, `muPenaltyObj`,
  `isMaxOn_feasibleMuUnitModulus_of_penalty`, `le_muSINRFromUnitVec_iff_dc_quad`.
- `Papers.arxiv_2005_00269.muSinrNumMinorant`, `muPhaseSCAObj`, `muBilMajorant`,
  `FeasibleMuPhaseSCA`, `convex_feasibleMuPhaseSCA`, `concaveOn_muPhaseSCAObj`,
  `muPenaltyObj_mono_of_sca_step`.
- `Papers.arxiv_2005_00269.errata_muPhase_unweighted_cascaded_mismatch`,
  `errata_muPhase_printed_penalty_not_real_minorant`,
  `errata_muPhase_printed_sinr_sca_not_self_feasible`,
  `exists_feasibleMuPhaseSCA_witness_K2_L2_M2`.

## Source correspondence
- Subsection IV-A (`RIS_EE_version3.tex:907–1021`): Eqs. (41)–(49).
-/

public section
namespace Papers.arxiv_2005_00269
open Matrix Finset
section MultiUserPhase

/-- Phase-angle array $\boldsymbol{\theta} = (\theta_{ln})_{l,n}$. -/
abbrev MUPhaseAngles (L : ℕ) (N : Fin L → ℕ) : Type := ∀ l : Fin L, Fin (N l) → ℝ
/-- Multi-user BS beamforming tuple $\boldsymbol{w} = (\boldsymbol{w}_k)_{k \in \mathcal{K}}$. -/
abbrev MUBeamformer (K M : ℕ) : Type := Fin K → EuclideanSpace ℂ (Fin M)
/-- Stacked RIS reflecting-element index $(l, n)$ with $l \in \mathcal{L}, n \in \mathcal{N}_l$. -/
abbrev MUElementIndex (L : ℕ) (N : Fin L → ℕ) : Type := Σ l : Fin L, Fin (N l)
/-- Stacked complex RIS phase vector $\boldsymbol{s} \in \mathbb{C}^{\sum_l N_l}$. -/
abbrev MUPhaseVec (L : ℕ) (N : Fin L → ℕ) : Type := MUElementIndex L N → ℂ
/-- Joint variable tuple $(\boldsymbol{s}, \boldsymbol{\eta}, \boldsymbol{\beta})$ for phase SCA. -/
abbrev MUPhaseSCAVar (L : ℕ) (N : Fin L → ℕ) (K : ℕ) : Type :=
  MUPhaseVec L N × (Fin K → ℝ) × (Fin K → ℝ)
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
private theorem complex_sq_norm_eq_re_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
private theorem mul_eq_quarter_sq_sub_sq (β η : ℝ) :
    β * η = (1 / 4 : ℝ) * ((β + η) ^ 2 - (β - η) ^ 2) := by ring

/-! ### Slack Phase Subproblem and Unit-Modulus Penalty Reformulation -/

/-- Sum-rate slack objective $\sum_{k=1}^K \log_2(1 + \eta_k)$ for multi-user phase design. -/
noncomputable def multiUserPhaseSlackObj (η : Fin K → ℝ) : ℝ := ∑ k, Real.logb 2 (1 + η k)
theorem multiUserPhaseSlackObj_def :
    (multiUserPhaseSlackObj : (Fin K → ℝ) → ℝ) = fun η ↦ ∑ k, Real.logb 2 (1 + η k) := by rfl
@[simp, grind =] theorem multiUserPhaseSlackObj_apply (η : Fin K → ℝ) :
    multiUserPhaseSlackObj η = ∑ k, Real.logb 2 (1 + η k) := by rfl
/-- Feasibility predicate for the slack multi-user phase subproblem. -/
def FeasibleMultiUserPhaseSlack (net : RISNetwork K L M N) (w : MUBeamformer K M) (x : Fin L → ℝ)
    (θ : MUPhaseAngles L N) (η : Fin K → ℝ) : Prop :=
  (∀ k, η k ≤ userSINR net θ x w k) ∧ (∀ k, (2 : ℝ) ^ (net.R_req k / net.B) - 1 ≤ η k) ∧
    PhaseInRange θ
theorem FeasibleMultiUserPhaseSlack_def (net : RISNetwork K L M N) (w x) :
    FeasibleMultiUserPhaseSlack net w x = fun θ η ↦ (∀ k, η k ≤ userSINR net θ x w k) ∧
      (∀ k, (2 : ℝ) ^ (net.R_req k / net.B) - 1 ≤ η k) ∧ PhaseInRange θ := by rfl
@[simp, grind =] theorem feasibleMultiUserPhaseSlack_iff (net : RISNetwork K L M N) (w x θ η) :
    FeasibleMultiUserPhaseSlack net w x θ η ↔ (∀ k, η k ≤ userSINR net θ x w k) ∧
      (∀ k, (2 : ℝ) ^ (net.R_req k / net.B) - 1 ≤ η k) ∧ PhaseInRange θ := by rfl
/-- Any feasible solution of `FeasibleMultiUserPhaseSlack` yields `FeasibleMultiUser` whenever
$B > 0$, transmit power is within $P_{\max}$, and $\boldsymbol{x}$ is binary. -/
theorem feasibleMultiUser_of_phaseSlack {net : RISNetwork K L M N} {w x θ η}
    (hB : 0 < net.B) (hw : totalTransmitPower w ≤ net.P_max) (hx : BinaryOnOff x)
    (hfeas : FeasibleMultiUserPhaseSlack net w x θ η) : FeasibleMultiUser net θ w x := by
  rcases hfeas with ⟨hsinr, hfl, hθ⟩
  refine (feasibleMultiUser_iff net θ w x).mpr ⟨fun k ↦ ?_, hw, hθ, hx⟩
  rw [userRate_apply]; exact (rpow_rate_floor_iff hB
    (by linarith [userSINR_nonneg net θ x w k])).mp ((hfl k).trans (hsinr k))
/-- Any feasible phase-slack update that does not decrease `multiUserPhaseSlackObj` relative to
`userSINR` at $\boldsymbol{\theta}_{\mathrm{prev}}$ monotonically improves `energyEfficiency`. -/
theorem energyEfficiency_mono_of_phaseSlack_step {net : RISNetwork K L M N}
    {w x θPrev θNext ηNext} (hB : 0 < net.B) (hP : 0 < totalPower net w x)
    (hfeas : FeasibleMultiUserPhaseSlack net w x θNext ηNext)
    (himpr : multiUserPhaseSlackObj (userSINR net θPrev x w) ≤ multiUserPhaseSlackObj ηNext) :
    energyEfficiency net θPrev w x ≤ energyEfficiency net θNext w x := by
  rcases hfeas with ⟨hsinr, hfl, _⟩
  have hle := himpr.trans (sum_logb_le_of_floor hfl hsinr)
  simp only [energyEfficiency_apply, sumRate_apply, multiUserPhaseSlackObj_apply] at hle ⊢
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle hB.le) hP.le
/-- At any maximizer of `multiUserPhaseSlackObj` over `FeasibleMultiUserPhaseSlack`, the SINR slack
constraints hold with equality $\eta_k^* = \gamma_k(\boldsymbol{\theta}^*)$ for all $k$. -/
theorem multiUserPhaseSlack_eq_userSINR_of_isMaxOn {net : RISNetwork K L M N} {w x θStar ηStar}
    (hfeas : FeasibleMultiUserPhaseSlack net w x θStar ηStar)
    (hmax : IsMaxOn (fun q : MUPhaseAngles L N × (Fin K → ℝ) ↦ multiUserPhaseSlackObj q.2)
      {q | FeasibleMultiUserPhaseSlack net w x q.1 q.2} (θStar, ηStar)) :
    ∀ k, ηStar k = userSINR net θStar x w k := by
  rcases hfeas with ⟨hsinr, hfl, hθ⟩
  exact eq_of_sum_logb_ge hsinr (fun k ↦ by linarith [hfl k, rpow_two_pos (net.R_req k / net.B)])
    (isMaxOn_iff.mp hmax (θStar, userSINR net θStar x w)
      ⟨fun _ ↦ le_rfl, fun k ↦ (hfl k).trans (hsinr k), hθ⟩)
/-- Equivalence between maximizing `multiUserPhaseSlackObj` over `FeasibleMultiUserPhaseSlack` and
maximizing `energyEfficiency` over `FeasibleMultiUser` for fixed $(\boldsymbol{w},
\boldsymbol{x})$. -/
theorem isMaxOn_multiUserPhaseSlack_iff_energyEfficiency {net : RISNetwork K L M N} {w x θStar}
    (hB : 0 < net.B) (hP : 0 < totalPower net w x) (hw : totalTransmitPower w ≤ net.P_max)
    (hx : BinaryOnOff x) :
    (IsMaxOn (fun q : MUPhaseAngles L N × (Fin K → ℝ) ↦ multiUserPhaseSlackObj q.2)
      {q | FeasibleMultiUserPhaseSlack net w x q.1 q.2} (θStar, userSINR net θStar x w) ∧
      FeasibleMultiUserPhaseSlack net w x θStar (userSINR net θStar x w)) ↔
      (IsMaxOn (fun θ ↦ energyEfficiency net θ w x) {θ | FeasibleMultiUser net θ w x} θStar ∧
        FeasibleMultiUser net θStar w x) := by
  have hfeas_iff : ∀ θ, FeasibleMultiUserPhaseSlack net w x θ (userSINR net θ x w) ↔
      FeasibleMultiUser net θ w x := fun θ ↦ by
    refine ⟨feasibleMultiUser_of_phaseSlack hB hw hx, fun h ↦ ?_⟩
    rcases (feasibleMultiUser_iff net θ w x).mp h with ⟨hr, _, hθ, _⟩
    refine ⟨fun _ ↦ le_rfl, fun k ↦ ?_, hθ⟩
    have hrk := hr k; rw [userRate_apply] at hrk
    exact (rpow_rate_floor_iff hB (by linarith [userSINR_nonneg net θ x w k])).mpr hrk
  refine ⟨fun ⟨hmax, hf⟩ ↦ ⟨isMaxOn_iff.mpr fun θ hθ ↦ ?_, (hfeas_iff θStar).mp hf⟩,
    fun ⟨hmax, hf⟩ ↦ ⟨isMaxOn_iff.mpr ?_, (hfeas_iff θStar).mpr hf⟩⟩
  · exact energyEfficiency_mono_of_phaseSlack_step hB hP hf
      (isMaxOn_iff.mp hmax (θ, userSINR net θ x w) ((hfeas_iff θ).mpr hθ))
  · rintro ⟨θ, η⟩ ⟨hsinr, hfl, hθ⟩
    have hee := isMaxOn_iff.mp hmax θ
      ((hfeas_iff θ).mp ⟨fun _ ↦ le_rfl, fun k ↦ (hfl k).trans (hsinr k), hθ⟩)
    simp only [energyEfficiency_apply, sumRate_apply] at hee
    exact (sum_logb_le_of_floor hfl hsinr).trans
      (le_of_mul_le_mul_left ((div_le_div_iff_of_pos_right hP).mp hee) hB)

/-- Stacked unit-modulus phase vector $\boldsymbol{s}$ with entries $s_{ln} = e^{j\theta_{ln}}$. -/
noncomputable def muPhaseUnitVec (θ : MUPhaseAngles L N) (q : MUElementIndex L N) : ℂ :=
  Complex.exp (Complex.I * (θ q.1 q.2 : ℂ))
theorem muPhaseUnitVec_def (θ : MUPhaseAngles L N) :
    muPhaseUnitVec θ = fun q ↦ Complex.exp (Complex.I * (θ q.1 q.2 : ℂ)) := by rfl
@[simp, grind =] theorem muPhaseUnitVec_apply (θ : MUPhaseAngles L N) (q : MUElementIndex L N) :
    muPhaseUnitVec θ q = Complex.exp (Complex.I * (θ q.1 q.2 : ℂ)) := by rfl
/-- Every entry of `muPhaseUnitVec θ` has unit complex norm $|s_{ln}| = 1$. -/
theorem norm_muPhaseUnitVec (θ : MUPhaseAngles L N) (q : MUElementIndex L N) :
    ‖muPhaseUnitVec θ q‖ = 1 := Complex.norm_exp_I_mul_ofReal (θ q.1 q.2)
/-- Direct BS-to-user complex gain $\bar{g}_{ki} = \boldsymbol{g}_k^H \boldsymbol{w}_i$. -/
noncomputable def muDirectGain (net : RISNetwork K L M N) (w : MUBeamformer K M) (k i : Fin K) :
    ℂ := @inner ℂ _ _ (net.g k) (w i)
theorem muDirectGain_def (net : RISNetwork K L M N) (w) :
    muDirectGain net w = fun k i ↦ @inner ℂ _ _ (net.g k) (w i) := by rfl
@[simp, grind =] theorem muDirectGain_apply (net : RISNetwork K L M N) (w k i) :
    muDirectGain net w k i = @inner ℂ _ _ (net.g k) (w i) := by rfl
/-- Per-RIS cascaded channel vector $\boldsymbol{t}_{kli} \in \mathbb{C}^{N_l}$. -/
noncomputable def muCascadedVec (net : RISNetwork K L M N) (w : MUBeamformer K M)
    (k : Fin K) (l : Fin L) (i : Fin K) (n : Fin (N l)) : ℂ :=
  star (star ((net.h k l).ofLp n) * (net.G l *ᵥ (w i).ofLp) n)
theorem muCascadedVec_def (net : RISNetwork K L M N) (w k l i) : muCascadedVec net w k l i =
    fun n ↦ star (star ((net.h k l).ofLp n) * (net.G l *ᵥ (w i).ofLp) n) := by rfl
@[simp, grind =] theorem muCascadedVec_apply (net : RISNetwork K L M N) (w k l i n) :
    muCascadedVec net w k l i n =
      star (star ((net.h k l).ofLp n) * (net.G l *ᵥ (w i).ofLp) n) := by rfl
/-- Stacked active-RIS weighted cascaded channel vector $\boldsymbol{t}_{ki}$ over all $(l, n)$. -/
noncomputable def muStackedCascadedVec (net : RISNetwork K L M N) (x : Fin L → ℝ)
    (w : MUBeamformer K M) (k i : Fin K) (q : MUElementIndex L N) : ℂ :=
  (x q.1 : ℂ) * muCascadedVec net w k q.1 i q.2
theorem muStackedCascadedVec_def (net : RISNetwork K L M N) (x w k i) :
    muStackedCascadedVec net x w k i =
      fun q ↦ (x q.1 : ℂ) * muCascadedVec net w k q.1 i q.2 := by rfl
@[simp, grind =] theorem muStackedCascadedVec_apply (net : RISNetwork K L M N) (x w k i q) :
    muStackedCascadedVec net x w k i q = (x q.1 : ℂ) * muCascadedVec net w k q.1 i q.2 := by rfl
/-- Affine channel gain $\boldsymbol{t}_{ki}^H \boldsymbol{s} + \bar{g}_{ki}$. -/
noncomputable abbrev muAffineGain (net : RISNetwork K L M N) (x : Fin L → ℝ) (w : MUBeamformer K M)
    (s : MUPhaseVec L N) (k i : Fin K) : ℂ :=
  star (muStackedCascadedVec net x w k i) ⬝ᵥ s + muDirectGain net w k i
/-- Per-RIS bilinear identity $\boldsymbol{h}_{kl}^H \boldsymbol{\Theta}_l \boldsymbol{G}_l
\boldsymbol{w}_i = \boldsymbol{t}_{kli}^H \boldsymbol{s}_l$. -/
theorem ris_bilinear_eq_muCascadedVec (net : RISNetwork K L M N) (θ w k l i) :
    star (net.h k l).ofLp ⬝ᵥ (risPhaseMatrix θ l *ᵥ (net.G l *ᵥ (w i).ofLp)) =
      star (muCascadedVec net w k l i) ⬝ᵥ fun n ↦ muPhaseUnitVec θ ⟨l, n⟩ := by
  simp only [dotProduct, Pi.star_apply, muCascadedVec_apply, star_star, muPhaseUnitVec_apply,
    risPhaseMatrix_def, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Full effective-channel inner product expansion $\tilde{\boldsymbol{g}}_k^H \boldsymbol{w}_i =
\boldsymbol{t}_{ki}^H \boldsymbol{s} + \bar{g}_{ki}$. -/
theorem inner_effectiveChannel_eq_muCascaded (net : RISNetwork K L M N) (θ x w k i) :
    @inner ℂ _ _ (effectiveChannel net θ x k) (w i) =
      star (muStackedCascadedVec net x w k i) ⬝ᵥ muPhaseUnitVec θ + muDirectGain net w k i := by
  have hsum : star (muStackedCascadedVec net x w k i) ⬝ᵥ muPhaseUnitVec θ =
      ∑ l, (x l : ℂ) * (star (muCascadedVec net w k l i) ⬝ᵥ fun n ↦ muPhaseUnitVec θ ⟨l, n⟩) := by
    simp only [dotProduct, Fintype.sum_sigma, Pi.star_apply, muStackedCascadedVec_apply,
      star_mul', Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [inner_effectiveChannel_eq, muDirectGain_apply, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct_comm (w i).ofLp, hsum, add_comm]
  congr 1; exact Finset.sum_congr rfl fun l _ ↦ by rw [ris_bilinear_eq_muCascadedVec]

/-- Multi-user SINR expressed in terms of an arbitrary complex phase vector $\boldsymbol{s}$. -/
noncomputable def muSINRFromUnitVec (net : RISNetwork K L M N) (x : Fin L → ℝ)
    (w : MUBeamformer K M) (s : MUPhaseVec L N) (k : Fin K) : ℝ :=
  ‖muAffineGain net x w s k k‖ ^ 2 /
    ((∑ i ∈ Finset.univ.erase k, ‖muAffineGain net x w s k i‖ ^ 2) + net.σ ^ 2)
theorem muSINRFromUnitVec_def (net : RISNetwork K L M N) (x w s) :
    muSINRFromUnitVec net x w s = fun k ↦ ‖muAffineGain net x w s k k‖ ^ 2 /
      ((∑ i ∈ Finset.univ.erase k, ‖muAffineGain net x w s k i‖ ^ 2) + net.σ ^ 2) := by rfl
@[simp, grind =] theorem muSINRFromUnitVec_apply (net : RISNetwork K L M N) (x w s k) :
    muSINRFromUnitVec net x w s k = ‖muAffineGain net x w s k k‖ ^ 2 /
      ((∑ i ∈ Finset.univ.erase k, ‖muAffineGain net x w s k i‖ ^ 2) + net.σ ^ 2) := by rfl
/-- Evaluating `muSINRFromUnitVec` at `muPhaseUnitVec θ` recovers `userSINR net θ x w k`. -/
theorem muSINRFromUnitVec_muPhaseUnitVec (net : RISNetwork K L M N) (θ x w k) :
    muSINRFromUnitVec net x w (muPhaseUnitVec θ) k = userSINR net θ x w k := by
  simp only [muSINRFromUnitVec_apply, userSINR_apply, interferencePlusNoise_apply,
    inner_effectiveChannel_eq_muCascaded, muAffineGain]
/-- Feasibility predicate for the unit-modulus phase reformulation. -/
def FeasibleMuUnitModulus (net : RISNetwork K L M N) (x : Fin L → ℝ) (w : MUBeamformer K M)
    (s : MUPhaseVec L N) (η : Fin K → ℝ) : Prop :=
  (∀ q, ‖s q‖ = 1) ∧ (∀ k, η k ≤ muSINRFromUnitVec net x w s k) ∧
    (∀ k, (2 : ℝ) ^ (net.R_req k / net.B) - 1 ≤ η k)
theorem FeasibleMuUnitModulus_def (net : RISNetwork K L M N) (x w) : FeasibleMuUnitModulus net x w =
    fun s η ↦ (∀ q, ‖s q‖ = 1) ∧ (∀ k, η k ≤ muSINRFromUnitVec net x w s k) ∧
      (∀ k, (2 : ℝ) ^ (net.R_req k / net.B) - 1 ≤ η k) := by rfl
@[simp, grind =] theorem feasibleMuUnitModulus_iff (net : RISNetwork K L M N) (x w s η) :
    FeasibleMuUnitModulus net x w s η ↔ (∀ q, ‖s q‖ = 1) ∧
      (∀ k, η k ≤ muSINRFromUnitVec net x w s k) ∧
      (∀ k, (2 : ℝ) ^ (net.R_req k / net.B) - 1 ≤ η k) := by rfl
/-- Existence of phase angles satisfying `FeasibleMultiUserPhaseSlack` for $\boldsymbol{\eta}$ is
equivalent to existence of a unit-modulus vector satisfying `FeasibleMuUnitModulus`. -/
theorem exists_phase_feasibleMultiUserPhaseSlack_iff_unitModulus (net : RISNetwork K L M N)
    (x w η) :
    (∃ θ, FeasibleMultiUserPhaseSlack net w x θ η) ↔ (∃ s, FeasibleMuUnitModulus net x w s η) := by
  refine ⟨fun ⟨θ, hsinr, hfl, _⟩ ↦ ⟨muPhaseUnitVec θ, norm_muPhaseUnitVec θ, fun k ↦ ?_, hfl⟩, ?_⟩
  · rw [muSINRFromUnitVec_muPhaseUnitVec]; exact hsinr k
  · rintro ⟨s, hs, hsinr, hfl⟩
    choose θ hθ_mem hθ_exp using fun l n ↦
      (norm_eq_one_iff_exists_mem_Icc_two_pi (s ⟨l, n⟩)).mp (hs ⟨l, n⟩)
    have hs_eq : muPhaseUnitVec θ = s := funext fun ⟨l, n⟩ ↦ hθ_exp l n
    refine ⟨θ, fun k ↦ ?_, hfl, (phaseInRange_iff θ).mpr hθ_mem⟩
    rw [← muSINRFromUnitVec_muPhaseUnitVec, hs_eq]; exact hsinr k
/-- Global optimality equivalence between `FeasibleMultiUserPhaseSlack` and `FeasibleMuUnitModulus`
via `muPhaseUnitVec`. -/
theorem isMaxOn_feasibleMuUnitModulus_iff (net : RISNetwork K L M N)
    (w : MUBeamformer K M) (x : Fin L → ℝ)
    (θStar : MUPhaseAngles L N) (ηStar : Fin K → ℝ) (hθStar : PhaseInRange θStar) :
    (IsMaxOn (fun q : MUPhaseAngles L N × (Fin K → ℝ) ↦ multiUserPhaseSlackObj q.2)
      {q | FeasibleMultiUserPhaseSlack net w x q.1 q.2} (θStar, ηStar) ∧
      FeasibleMultiUserPhaseSlack net w x θStar ηStar) ↔
      (IsMaxOn (fun q : MUPhaseVec L N × (Fin K → ℝ) ↦ multiUserPhaseSlackObj q.2)
        {q | FeasibleMuUnitModulus net x w q.1 q.2} (muPhaseUnitVec θStar, ηStar) ∧
        FeasibleMuUnitModulus net x w (muPhaseUnitVec θStar) ηStar) := by
  have hfeas_iff : FeasibleMultiUserPhaseSlack net w x θStar ηStar ↔
      FeasibleMuUnitModulus net x w (muPhaseUnitVec θStar) ηStar := by
    simp only [feasibleMultiUserPhaseSlack_iff, feasibleMuUnitModulus_iff,
      muSINRFromUnitVec_muPhaseUnitVec, norm_muPhaseUnitVec, implies_true, true_and]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, hθStar⟩⟩
  refine ⟨fun ⟨hmax, hf⟩ ↦ ⟨isMaxOn_iff.mpr fun ⟨s, η⟩ hs ↦ ?_, hfeas_iff.mp hf⟩,
    fun ⟨hmax, hf⟩ ↦ ⟨isMaxOn_iff.mpr fun ⟨θ, η⟩ hθ ↦ ?_, hfeas_iff.mpr hf⟩⟩
  · rcases (exists_phase_feasibleMultiUserPhaseSlack_iff_unitModulus net x w η).mpr ⟨s, hs⟩ with
      ⟨θ, hθ⟩; exact isMaxOn_iff.mp hmax (θ, η) hθ
  · rcases (exists_phase_feasibleMultiUserPhaseSlack_iff_unitModulus net x w η).mp ⟨θ, hθ⟩ with
      ⟨s, hs⟩; exact isMaxOn_iff.mp hmax (s, η) hs

/-- Feasibility predicate for the unit-disk penalized multi-user phase reformulation. -/
def FeasibleMuPenalty (net : RISNetwork K L M N) (x : Fin L → ℝ) (w : MUBeamformer K M)
    (s : MUPhaseVec L N) (η : Fin K → ℝ) : Prop :=
  (∀ q, ‖s q‖ ≤ 1) ∧ (∀ k, η k ≤ muSINRFromUnitVec net x w s k) ∧
    (∀ k, (2 : ℝ) ^ (net.R_req k / net.B) - 1 ≤ η k)
theorem FeasibleMuPenalty_def (net : RISNetwork K L M N) (x w) : FeasibleMuPenalty net x w =
    fun s η ↦ (∀ q, ‖s q‖ ≤ 1) ∧ (∀ k, η k ≤ muSINRFromUnitVec net x w s k) ∧
      (∀ k, (2 : ℝ) ^ (net.R_req k / net.B) - 1 ≤ η k) := by rfl
@[simp, grind =] theorem feasibleMuPenalty_iff (net : RISNetwork K L M N) (x w s η) :
    FeasibleMuPenalty net x w s η ↔ (∀ q, ‖s q‖ ≤ 1) ∧
      (∀ k, η k ≤ muSINRFromUnitVec net x w s k) ∧
      (∀ k, (2 : ℝ) ^ (net.R_req k / net.B) - 1 ≤ η k) := by rfl
/-- Unit-disk penalized sum-rate objective
$\sum_{k=1}^K \log_2(1 + \eta_k) + C \sum_{l=1}^L \sum_{n=1}^{N_l} (|s_{ln}|^2 - 1)$. -/
noncomputable def muPenaltyObj (C : ℝ) (s : MUPhaseVec L N) (η : Fin K → ℝ) : ℝ :=
  multiUserPhaseSlackObj η + C * ∑ q : MUElementIndex L N, (‖s q‖ ^ 2 - 1)
theorem muPenaltyObj_def (C : ℝ) : (muPenaltyObj C : MUPhaseVec L N → (Fin K → ℝ) → ℝ) =
    fun s η ↦ multiUserPhaseSlackObj η + C * ∑ q : MUElementIndex L N, (‖s q‖ ^ 2 - 1) := by rfl
@[simp, grind =] theorem muPenaltyObj_apply (C : ℝ) (s : MUPhaseVec L N) (η : Fin K → ℝ) :
    muPenaltyObj C s η = multiUserPhaseSlackObj η + C * ∑ q, (‖s q‖ ^ 2 - 1) := by rfl
/-- Over $|s_{ln}| \le 1$ with $C \ge 0$, `muPenaltyObj C s η` never exceeds
`multiUserPhaseSlackObj η`. -/
theorem muPenaltyObj_le_of_norm_le_one {C : ℝ} (hC : 0 ≤ C) {s : MUPhaseVec L N}
    (hs : ∀ q, ‖s q‖ ≤ 1) (η : Fin K → ℝ) : muPenaltyObj C s η ≤ multiUserPhaseSlackObj η := by
  have hsum : ∑ q : MUElementIndex L N, (‖s q‖ ^ 2 - 1) ≤ 0 :=
    Finset.sum_nonpos fun q _ ↦ by nlinarith [hs q, norm_nonneg (s q)]
  rw [muPenaltyObj_apply]; linarith [mul_nonpos_of_nonneg_of_nonpos hC hsum]
/-- For $C > 0$ and $|s_{ln}| \le 1$, `muPenaltyObj C s η` equals `multiUserPhaseSlackObj η` if and
only if every entry has unit modulus $|s_{ln}| = 1$. -/
theorem muPenaltyObj_eq_iff_norm_eq_one {C : ℝ} (hC : 0 < C) {s : MUPhaseVec L N}
    (hs : ∀ q, ‖s q‖ ≤ 1) (η : Fin K → ℝ) :
    muPenaltyObj C s η = multiUserPhaseSlackObj η ↔ ∀ q, ‖s q‖ = 1 := by
  rw [muPenaltyObj_apply, add_eq_left, mul_eq_zero, or_iff_right hC.ne']
  have hnp : ∀ q ∈ (Finset.univ : Finset (MUElementIndex L N)), ‖s q‖ ^ 2 - 1 ≤ 0 :=
    fun q _ ↦ by nlinarith [hs q, norm_nonneg (s q)]
  refine ⟨fun hsum q ↦ ?_, fun h1 ↦ Finset.sum_eq_zero fun q _ ↦ by simp [h1 q]⟩
  nlinarith [(Finset.sum_eq_zero_iff_of_nonpos hnp).mp hsum q (Finset.mem_univ q),
    hs q, norm_nonneg (s q)]
/-- Any maximizer of `muPenaltyObj C` over `FeasibleMuPenalty` with $|s_{ln}^*| = 1$ is feasible
for and globally maximizes `multiUserPhaseSlackObj` over `FeasibleMuUnitModulus`. -/
theorem isMaxOn_feasibleMuUnitModulus_of_penalty {net : RISNetwork K L M N}
    {x : Fin L → ℝ} {w : MUBeamformer K M} {C : ℝ}
    {sStar : MUPhaseVec L N} {ηStar : Fin K → ℝ}
    (hfeas : FeasibleMuPenalty net x w sStar ηStar) (hunit : ∀ q, ‖sStar q‖ = 1)
    (hmax : IsMaxOn (fun q : MUPhaseVec L N × (Fin K → ℝ) ↦ muPenaltyObj C q.1 q.2)
      {q | FeasibleMuPenalty net x w q.1 q.2} (sStar, ηStar)) :
    FeasibleMuUnitModulus net x w sStar ηStar ∧
      IsMaxOn (fun q : MUPhaseVec L N × (Fin K → ℝ) ↦ multiUserPhaseSlackObj q.2)
        {q | FeasibleMuUnitModulus net x w q.1 q.2} (sStar, ηStar) := by
  rcases hfeas with ⟨_, hsinr, hfl⟩
  refine ⟨⟨hunit, hsinr, hfl⟩, isMaxOn_iff.mpr fun ⟨s, η⟩ ⟨hs, hsinr_s, hfl_s⟩ ↦ ?_⟩
  simpa [muPenaltyObj_apply, hs, hunit] using
    isMaxOn_iff.mp hmax (s, η) ⟨fun q ↦ (hs q).le, hsinr_s, hfl_s⟩
/-- Equivalence between $\eta_k \le \gamma_k(\boldsymbol{s})$ and existence of $\beta_k > 0$
satisfying the convex interference upper bound and $\beta_k \eta_k \le |\boldsymbol{t}_{kk}^H
\boldsymbol{s} + \bar{g}_{kk}|^2$. -/
theorem le_muSINRFromUnitVec_iff_exists_beta {net : RISNetwork K L M N} {x w s k η_k}
    (hσ : 0 < net.σ) (hη : 0 ≤ η_k) :
    η_k ≤ muSINRFromUnitVec net x w s k ↔ ∃ β_k > 0,
      (∑ i ∈ Finset.univ.erase k, ‖muAffineGain net x w s k i‖ ^ 2) + net.σ ^ 2 ≤ β_k ∧
      β_k * η_k ≤ ‖muAffineGain net x w s k k‖ ^ 2 := by
  set d := (∑ i ∈ Finset.univ.erase k, ‖muAffineGain net x w s k i‖ ^ 2) + net.σ ^ 2
  have hd : 0 < d := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (sq_pos_of_pos hσ)
  rw [muSINRFromUnitVec_apply]; refine ⟨fun h ↦ ⟨d, hd, le_rfl, ?_⟩, ?_⟩
  · rw [mul_comm]; exact (le_div_iff₀ hd).mp h
  · rintro ⟨β_k, _, hβ, hmul⟩; rw [le_div_iff₀ hd]; linarith [mul_le_mul_of_nonneg_right hβ hη]
/-- Difference-of-convex quadratic reformulation of the multi-user SINR lower bound via
$\frac{1}{4}((\beta_k + \eta_k)^2 - (\beta_k - \eta_k)^2) \le
|\boldsymbol{t}_{kk}^H \boldsymbol{s} + \bar{g}_{kk}|^2$. -/
theorem le_muSINRFromUnitVec_iff_dc_quad {net : RISNetwork K L M N} {x w s k η_k}
    (hσ : 0 < net.σ) (hη : 0 ≤ η_k) :
    η_k ≤ muSINRFromUnitVec net x w s k ↔ ∃ β_k > 0,
      (∑ i ∈ Finset.univ.erase k, ‖muAffineGain net x w s k i‖ ^ 2) + net.σ ^ 2 ≤ β_k ∧
      (1 / 4 : ℝ) * ((β_k + η_k) ^ 2 - (β_k - η_k) ^ 2) ≤
        ‖muAffineGain net x w s k k‖ ^ 2 := by
  simp only [← mul_eq_quarter_sq_sub_sq]; exact le_muSINRFromUnitVec_iff_exists_beta hσ hη

/-! ### Repaired Convex Phase SCA Subproblem -/

/-- Repaired quadratic Taylor minorant $2 \mathrm{Re}(u_0^* u) - |u_0|^2 \le |u|^2$. -/
noncomputable def muSinrNumMinorant (uPrev u : ℂ) : ℝ := 2 * (star uPrev * u).re - ‖uPrev‖ ^ 2
theorem muSinrNumMinorant_def :
    muSinrNumMinorant = fun uPrev u ↦ 2 * (star uPrev * u).re - ‖uPrev‖ ^ 2 := by rfl
@[simp, grind =] theorem muSinrNumMinorant_apply (uPrev u : ℂ) :
    muSinrNumMinorant uPrev u = 2 * (star uPrev * u).re - ‖uPrev‖ ^ 2 := by rfl
/-- Tightness of `muSinrNumMinorant` at the expansion point $u = u_0$. -/
theorem muSinrNumMinorant_self (uPrev : ℂ) : muSinrNumMinorant uPrev uPrev = ‖uPrev‖ ^ 2 := by
  rw [muSinrNumMinorant_apply, complex_sq_norm_eq_re_im]
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
/-- Global lower-bound property $2 \mathrm{Re}(u_0^* u) - |u_0|^2 \le |u|^2$ for all $u_0, u \in
\mathbb{C}$. -/
theorem muSinrNumMinorant_le_norm_sq (uPrev u : ℂ) : muSinrNumMinorant uPrev u ≤ ‖u‖ ^ 2 := by
  rw [muSinrNumMinorant_apply, complex_sq_norm_eq_re_im uPrev, complex_sq_norm_eq_re_im u]
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg (u.re - uPrev.re), sq_nonneg (u.im - uPrev.im)]
/-- Repaired real-valued first-order Taylor lower bound on `muPenaltyObj` at `sPrev`. -/
noncomputable def muPhaseSCAObj (C : ℝ) (sPrev s : MUPhaseVec L N) (η : Fin K → ℝ) : ℝ :=
  multiUserPhaseSlackObj η + 2 * C * (∑ q, (star (sPrev q) * (s q - sPrev q)).re) +
    C * ∑ q, (‖sPrev q‖ ^ 2 - 1)
theorem muPhaseSCAObj_def (C : ℝ) (sPrev : MUPhaseVec L N) :
    (muPhaseSCAObj C sPrev : MUPhaseVec L N → (Fin K → ℝ) → ℝ) = fun s η ↦
      multiUserPhaseSlackObj η + 2 * C * (∑ q, (star (sPrev q) * (s q - sPrev q)).re) +
        C * ∑ q, (‖sPrev q‖ ^ 2 - 1) := by rfl
@[simp, grind =] theorem muPhaseSCAObj_apply (C : ℝ) (sPrev s : MUPhaseVec L N) (η : Fin K → ℝ) :
    muPhaseSCAObj C sPrev s η = multiUserPhaseSlackObj η +
      2 * C * (∑ q, (star (sPrev q) * (s q - sPrev q)).re) + C * ∑ q, (‖sPrev q‖ ^ 2 - 1) := by rfl
/-- Tightness of `muPhaseSCAObj` at $\boldsymbol{s} = \boldsymbol{s}_{\mathrm{prev}}$. -/
theorem muPhaseSCAObj_self (C : ℝ) (sPrev : MUPhaseVec L N) (η : Fin K → ℝ) :
    muPhaseSCAObj C sPrev sPrev η = muPenaltyObj C sPrev η := by simp
/-- Global minorization `muPhaseSCAObj C sPrev s η ≤ muPenaltyObj C s η` for $C \ge 0$. -/
theorem muPhaseSCAObj_le_muPenaltyObj {C : ℝ} (hC : 0 ≤ C) (sPrev s : MUPhaseVec L N)
    (η : Fin K → ℝ) : muPhaseSCAObj C sPrev s η ≤ muPenaltyObj C s η := by
  rw [muPhaseSCAObj_apply, muPenaltyObj_apply]
  have hsum : 2 * (∑ q, (star (sPrev q) * (s q - sPrev q)).re) + ∑ q, (‖sPrev q‖ ^ 2 - 1) ≤
      ∑ q : MUElementIndex L N, (‖s q‖ ^ 2 - 1) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun q _ ↦ ?_
    have h := muSinrNumMinorant_le_norm_sq (sPrev q) (s q)
    rw [muSinrNumMinorant_apply] at h; rw [mul_sub, Complex.sub_re]
    linarith [muSinrNumMinorant_self (sPrev q), muSinrNumMinorant_apply (sPrev q) (sPrev q)]
  linarith [mul_le_mul_of_nonneg_left hsum hC]
/-- Repaired difference-of-convex quadratic majorant of $\beta \eta$. -/
noncomputable def muBilMajorant (βPrev ηPrev β η : ℝ) : ℝ :=
  (1 / 4 : ℝ) * ((β + η) ^ 2 - 2 * (βPrev - ηPrev) * (β - η) + (βPrev - ηPrev) ^ 2)
theorem muBilMajorant_def : muBilMajorant = fun βPrev ηPrev β η ↦
    (1 / 4 : ℝ) * ((β + η) ^ 2 - 2 * (βPrev - ηPrev) * (β - η) + (βPrev - ηPrev) ^ 2) := by rfl
@[simp, grind =] theorem muBilMajorant_apply (βPrev ηPrev β η : ℝ) :
    muBilMajorant βPrev ηPrev β η =
      (1 / 4 : ℝ) * ((β + η) ^ 2 - 2 * (βPrev - ηPrev) * (β - η) + (βPrev - ηPrev) ^ 2) := by rfl
/-- Tightness of `muBilMajorant` at $(\beta_{\mathrm{prev}}, \eta_{\mathrm{prev}})$. -/
theorem muBilMajorant_self (βPrev ηPrev : ℝ) :
    muBilMajorant βPrev ηPrev βPrev ηPrev = βPrev * ηPrev := by rw [muBilMajorant_apply]; ring
/-- Global majorization $\beta \eta \le \mathrm{muBilMajorant}(\beta_{\mathrm{prev}},
\eta_{\mathrm{prev}}, \beta, \eta)$. -/
theorem mul_le_muBilMajorant (βPrev ηPrev β η : ℝ) : β * η ≤ muBilMajorant βPrev ηPrev β η := by
  rw [muBilMajorant_apply]; nlinarith [sq_nonneg ((β - η) - (βPrev - ηPrev))]
/-- Feasibility predicate for the repaired convex SCA subproblem of multi-user phase design. -/
def FeasibleMuPhaseSCA (net : RISNetwork K L M N) (x : Fin L → ℝ) (w : MUBeamformer K M)
    (sPrev : MUPhaseVec L N) (ηPrev βPrev : Fin K → ℝ) (s : MUPhaseVec L N) (η β : Fin K → ℝ) :
    Prop :=
  (∀ k, 0 ≤ β k) ∧
    (∀ k, (∑ i ∈ Finset.univ.erase k, ‖muAffineGain net x w s k i‖ ^ 2) + net.σ ^ 2 ≤ β k) ∧
    (∀ k, muBilMajorant (βPrev k) (ηPrev k) (β k) (η k) ≤
      muSinrNumMinorant (muAffineGain net x w sPrev k k) (muAffineGain net x w s k k)) ∧
    (∀ q, ‖s q‖ ≤ 1) ∧ (∀ k, (2 : ℝ) ^ (net.R_req k / net.B) - 1 ≤ η k)
theorem FeasibleMuPhaseSCA_def (net : RISNetwork K L M N) (x w sPrev ηPrev βPrev) :
    FeasibleMuPhaseSCA net x w sPrev ηPrev βPrev = fun s η β ↦ (∀ k, 0 ≤ β k) ∧
      (∀ k, (∑ i ∈ Finset.univ.erase k, ‖muAffineGain net x w s k i‖ ^ 2) + net.σ ^ 2 ≤ β k) ∧
      (∀ k, muBilMajorant (βPrev k) (ηPrev k) (β k) (η k) ≤
        muSinrNumMinorant (muAffineGain net x w sPrev k k) (muAffineGain net x w s k k)) ∧
      (∀ q, ‖s q‖ ≤ 1) ∧ (∀ k, (2 : ℝ) ^ (net.R_req k / net.B) - 1 ≤ η k) := by rfl
@[simp, grind =] theorem feasibleMuPhaseSCA_iff (net : RISNetwork K L M N)
    (x w sPrev ηPrev βPrev s η β) : FeasibleMuPhaseSCA net x w sPrev ηPrev βPrev s η β ↔
      (∀ k, 0 ≤ β k) ∧
      (∀ k, (∑ i ∈ Finset.univ.erase k, ‖muAffineGain net x w s k i‖ ^ 2) + net.σ ^ 2 ≤ β k) ∧
      (∀ k, muBilMajorant (βPrev k) (ηPrev k) (β k) (η k) ≤
        muSinrNumMinorant (muAffineGain net x w sPrev k k) (muAffineGain net x w s k k)) ∧
      (∀ q, ‖s q‖ ≤ 1) ∧ (∀ k, (2 : ℝ) ^ (net.R_req k / net.B) - 1 ≤ η k) := by rfl
/-- Every feasible solution of `FeasibleMuPhaseSCA` satisfies `FeasibleMuPenalty`. -/
theorem feasibleMuPhaseSCA_imp_nonlinear {net : RISNetwork K L M N} {x w sPrev s ηPrev βPrev η β}
    (hσ : 0 < net.σ) (hB : 0 < net.B) (hR : ∀ k, 0 ≤ net.R_req k)
    (hsca : FeasibleMuPhaseSCA net x w sPrev ηPrev βPrev s η β) :
    FeasibleMuPenalty net x w s η := by
  rcases hsca with ⟨_, hβ_lb, hdc, hdisk, hfl⟩; refine ⟨hdisk, fun k ↦ ?_, hfl⟩
  have hη0 : 0 ≤ η k := by
    linarith [hfl k, Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (div_nonneg (hR k) hB.le)]
  exact (le_muSINRFromUnitVec_iff_exists_beta hσ hη0).mpr ⟨β k, lt_of_lt_of_le
    (add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_pos_of_pos hσ))
    (hβ_lb k), hβ_lb k, (mul_le_muBilMajorant _ _ _ _).trans
      ((hdc k).trans (muSinrNumMinorant_le_norm_sq _ _))⟩
/-- Self-feasibility of the expansion point in `FeasibleMuPhaseSCA`. -/
theorem feasibleMuPhaseSCA_self {net : RISNetwork K L M N} {x w sPrev ηPrev βPrev}
    (hβ0 : ∀ k, 0 ≤ βPrev k) (hβ_lb : ∀ k,
      (∑ i ∈ Finset.univ.erase k, ‖muAffineGain net x w sPrev k i‖ ^ 2) + net.σ ^ 2 ≤ βPrev k)
    (hbil : ∀ k, βPrev k * ηPrev k ≤ ‖muAffineGain net x w sPrev k k‖ ^ 2)
    (hdisk : ∀ q, ‖sPrev q‖ ≤ 1) (hfl : ∀ k, (2 : ℝ) ^ (net.R_req k / net.B) - 1 ≤ ηPrev k) :
    FeasibleMuPhaseSCA net x w sPrev ηPrev βPrev sPrev ηPrev βPrev := by
  refine ⟨hβ0, hβ_lb, fun k ↦ ?_, hdisk, hfl⟩
  rw [muBilMajorant_self, muSinrNumMinorant_self]; exact hbil k
private theorem affine_dot_comb {ι : Type*} [Fintype ι] (v : ι → ℂ) (c : ℂ)
    {s₁ s₂ : ι → ℂ} {a b : ℝ} (hab : a + b = 1) :
    v ⬝ᵥ (a • s₁ + b • s₂) + c = a • (v ⬝ᵥ s₁ + c) + b • (v ⬝ᵥ s₂ + c) := by
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_add, smul_add, add_add_add_comm,
    ← add_smul, hab, one_smul]
private theorem re_mul_smul_add (u v₁ v₂ : ℂ) (a b : ℝ) :
    (u * (a • v₁ + b • v₂)).re = a * (u * v₁).re + b * (u * v₂).re := by
  have h (r : ℝ) (v : ℂ) : (u * (r • v)).re = r * (u * v).re := by
    rw [Complex.real_smul, show u * ((r : ℂ) * v) = (r : ℂ) * (u * v) by ring,
      ← Complex.real_smul, Complex.smul_re, smul_eq_mul]
  rw [mul_add, Complex.add_re, h, h]
/-- Feasible set of the repaired multi-user phase SCA subproblem. -/
abbrev MUPhaseSCASet (net : RISNetwork K L M N) (x : Fin L → ℝ) (w : MUBeamformer K M)
    (sPrev : MUPhaseVec L N) (ηPrev βPrev : Fin K → ℝ) : Set (MUPhaseSCAVar L N K) :=
  {p | FeasibleMuPhaseSCA net x w sPrev ηPrev βPrev p.1 p.2.1 p.2.2}
/-- Convexity of `MUPhaseSCASet` over $\mathbb{R}$. -/
theorem convex_feasibleMuPhaseSCA (net : RISNetwork K L M N) (x w sPrev ηPrev βPrev) :
    Convex ℝ (MUPhaseSCASet net x w sPrev ηPrev βPrev) := by
  rintro ⟨s₁, η₁, β₁⟩ ⟨hβ₁, hinterf₁, hdc₁, hdisk₁, hfl₁⟩
    ⟨s₂, η₂, β₂⟩ ⟨hβ₂, hinterf₂, hdc₂, hdisk₂, hfl₂⟩ a b ha hb hab
  rw [Set.mem_ofPred_eq]; change FeasibleMuPhaseSCA net x w sPrev ηPrev βPrev
    (a • s₁ + b • s₂) (a • η₁ + b • η₂) (a • β₁ + b • β₂)
  refine ⟨fun k ↦ add_nonneg (mul_nonneg ha (hβ₁ k)) (mul_nonneg hb (hβ₂ k)),
    fun k ↦ ?_, fun k ↦ ?_, fun q ↦ ?_, fun k ↦ const_le_convex_comb (hfl₁ k) (hfl₂ k) ha hb hab⟩
  · have hsum : (∑ i ∈ Finset.univ.erase k, ‖muAffineGain net x w (a • s₁ + b • s₂) k i‖ ^ 2) ≤
        a * (∑ i ∈ Finset.univ.erase k, ‖muAffineGain net x w s₁ k i‖ ^ 2) +
        b * (∑ i ∈ Finset.univ.erase k, ‖muAffineGain net x w s₂ k i‖ ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum ?_
      intro i _; dsimp only [muAffineGain]; rw [affine_dot_comb _ _ hab]
      exact norm_sq_smul_add_le _ _ ha hb hab
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [hinterf₁ k, hinterf₂ k]
  · simp only [muBilMajorant_apply, muSinrNumMinorant_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, muAffineGain]
    have hsq : ((a * β₁ k + b * β₂ k) + (a * η₁ k + b * η₂ k)) ^ 2 ≤
        a * (β₁ k + η₁ k) ^ 2 + b * (β₂ k + η₂ k) ^ 2 := by
      rw [show (a * β₁ k + b * β₂ k) + (a * η₁ k + b * η₂ k) =
        a * (β₁ k + η₁ k) + b * (β₂ k + η₂ k) by ring]; exact sq_convex_comb_le ha hb hab
    rw [affine_dot_comb _ _ hab, re_mul_smul_add]
    have h1 := hdc₁ k; have h2 := hdc₂ k
    simp only [muBilMajorant_apply, muSinrNumMinorant_apply, muAffineGain] at h1 h2; nlinarith
  · simp only [Pi.add_apply, Pi.smul_apply]
    have htri := (norm_add_le (a • s₁ q) (b • s₂ q)).trans_eq
      (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
    nlinarith [hdisk₁ q, hdisk₂ q]
/-- Concavity of the repaired linearized penalty objective `muPhaseSCAObj` on `MUPhaseSCASet`. -/
theorem concaveOn_muPhaseSCAObj (net : RISNetwork K L M N) (x w C sPrev ηPrev βPrev) :
    ConcaveOn ℝ (MUPhaseSCASet net x w sPrev ηPrev βPrev)
      (fun p ↦ muPhaseSCAObj C sPrev p.1 p.2.1) := by
  refine ⟨convex_feasibleMuPhaseSCA net x w sPrev ηPrev βPrev, ?_⟩
  rintro ⟨s₁, η₁, β₁⟩ ⟨_, _, _, _, hfl₁⟩ ⟨s₂, η₂, β₂⟩ ⟨_, _, _, _, hfl₂⟩ a b ha hb hab
  simp only [smul_eq_mul, muPhaseSCAObj_apply, multiUserPhaseSlackObj_apply]
  have hlog := sum_logb_concave_comb η₁ η₂
    (fun k ↦ by linarith [hfl₁ k, rpow_two_pos (net.R_req k / net.B)])
    (fun k ↦ by linarith [hfl₂ k, rpow_two_pos (net.R_req k / net.B)]) ha hb hab
  have hlin : (∑ q, (star (sPrev q) * ((a • s₁ + b • s₂) q - sPrev q)).re) =
      a * (∑ q, (star (sPrev q) * (s₁ q - sPrev q)).re) +
      b * (∑ q, (star (sPrev q) * (s₂ q - sPrev q)).re) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hd : (a • s₁ + b • s₂) q - sPrev q = a • (s₁ q - sPrev q) + b • (s₂ q - sPrev q) := by
      simp only [Pi.add_apply, Pi.smul_apply]
      rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]
    rw [hd, re_mul_smul_add]
  change a * _ + b * _ ≤ (∑ k, Real.logb 2 (1 + (a * η₁ k + b * η₂ k))) +
    2 * C * (∑ q, (star (sPrev q) * ((a • s₁ + b • s₂) q - sPrev q)).re) +
    C * ∑ q, (‖sPrev q‖ ^ 2 - 1)
  have hc : (a + b) * (C * ∑ q, (‖sPrev q‖ ^ 2 - 1)) = C * ∑ q, (‖sPrev q‖ ^ 2 - 1) := by
    rw [hab, one_mul]
  rw [hlin]; linarith
/-- Monotonic improvement of `muPenaltyObj` across any phase SCA step that does not decrease
`muPhaseSCAObj`. -/
theorem muPenaltyObj_mono_of_sca_step {C : ℝ} (hC : 0 ≤ C) {sPrev sNext : MUPhaseVec L N}
    {ηPrev ηNext : Fin K → ℝ}
    (himpr : muPhaseSCAObj C sPrev sPrev ηPrev ≤ muPhaseSCAObj C sPrev sNext ηNext) :
    muPenaltyObj C sPrev ηPrev ≤ muPenaltyObj C sNext ηNext :=
  (muPhaseSCAObj_self C sPrev ηPrev).symm.le.trans
    (himpr.trans (muPhaseSCAObj_le_muPenaltyObj hC sPrev sNext ηNext))

/-! ### Genuine-Carrier Statement-Discrepancy Counterexamples & Non-Vacuity Witness -/

/-- Unweighted stacked cascaded channel vector omitting the binary RIS activation weights $x_l$. -/
noncomputable def paperUnweightedStackedVec (net : RISNetwork K L M N)
    (w : MUBeamformer K M) (k i : Fin K) (q : MUElementIndex L N) : ℂ :=
  muCascadedVec net w k q.1 i q.2
theorem paperUnweightedStackedVec_def (net : RISNetwork K L M N) (w k i) :
    paperUnweightedStackedVec net w k i = fun q ↦ muCascadedVec net w k q.1 i q.2 := by rfl
@[simp, grind =] theorem paperUnweightedStackedVec_apply (net : RISNetwork K L M N) (w k i q) :
    paperUnweightedStackedVec net w k i q = muCascadedVec net w k q.1 i q.2 := by rfl
/-- Unconjugated complex linearized penalty term
$2 C \sum_{l=1}^L \sum_{n=1}^{N_l} s_{ln}^{(n-1)} (s_{ln} - s_{ln}^{(n-1)}) \in \mathbb{C}$. -/
noncomputable def paperPrintedPenaltyTerm (C : ℝ) (sPrev s : MUPhaseVec L N) : ℂ :=
  ((2 * C : ℝ) : ℂ) * ∑ q : MUElementIndex L N, sPrev q * (s q - sPrev q)
theorem paperPrintedPenaltyTerm_def (C : ℝ) :
    (paperPrintedPenaltyTerm C : MUPhaseVec L N → MUPhaseVec L N → ℂ) = fun sPrev s ↦
      ((2 * C : ℝ) : ℂ) * ∑ q : MUElementIndex L N, sPrev q * (s q - sPrev q) := by rfl
@[simp, grind =] theorem paperPrintedPenaltyTerm_apply (C : ℝ) (sPrev s : MUPhaseVec L N) :
    paperPrintedPenaltyTerm C sPrev s =
      ((2 * C : ℝ) : ℂ) * ∑ q : MUElementIndex L N, sPrev q * (s q - sPrev q) := by rfl
/-- Left-hand expression $2 \mathrm{Re}((\boldsymbol{t}_{kk}^H \boldsymbol{s}^{(n-1)} +
\bar{g}_{kk})^* \boldsymbol{t}_{kk}^H \boldsymbol{s}) - |\boldsymbol{t}_{kk}^H
\boldsymbol{s}^{(n-1)} + \bar{g}_{kk}|^2$ omitting $\bar{g}_{kk}$ from the second factor. -/
noncomputable def paperPrintedSinrLHS (net : RISNetwork K L M N) (x : Fin L → ℝ)
    (w : MUBeamformer K M) (sPrev s : MUPhaseVec L N) (k : Fin K) : ℝ :=
  2 * (star (muAffineGain net x w sPrev k k) *
      (star (muStackedCascadedVec net x w k k) ⬝ᵥ s)).re -
    ‖muAffineGain net x w sPrev k k‖ ^ 2
theorem paperPrintedSinrLHS_def (net : RISNetwork K L M N) (x w sPrev) :
    paperPrintedSinrLHS net x w sPrev = fun s k ↦
      2 * (star (muAffineGain net x w sPrev k k) *
          (star (muStackedCascadedVec net x w k k) ⬝ᵥ s)).re -
        ‖muAffineGain net x w sPrev k k‖ ^ 2 := by rfl
@[simp, grind =] theorem paperPrintedSinrLHS_apply (net : RISNetwork K L M N) (x w sPrev s k) :
    paperPrintedSinrLHS net x w sPrev s k =
      2 * (star (muAffineGain net x w sPrev k k) *
          (star (muStackedCascadedVec net x w k k) ⬝ᵥ s)).re -
        ‖muAffineGain net x w sPrev k k‖ ^ 2 := by rfl
/-- Right-hand quadratic expression $\frac{1}{4}((\beta_k + \eta_k)^2 - (\beta_k^{(n-1)} -
\eta_k^{(n-1)})(\beta_k - \eta_k) + (\beta_k^{(n-1)} - \eta_k^{(n-1)})^2)$ omitting factor $2$. -/
noncomputable def paperPrintedBilRHS (βPrev ηPrev β η : ℝ) : ℝ :=
  (1 / 4 : ℝ) * ((β + η) ^ 2 - (βPrev - ηPrev) * (β - η) + (βPrev - ηPrev) ^ 2)
theorem paperPrintedBilRHS_def : paperPrintedBilRHS = fun βPrev ηPrev β η ↦
    (1 / 4 : ℝ) * ((β + η) ^ 2 - (βPrev - ηPrev) * (β - η) + (βPrev - ηPrev) ^ 2) := by rfl
@[simp, grind =] theorem paperPrintedBilRHS_apply (βPrev ηPrev β η : ℝ) :
    paperPrintedBilRHS βPrev ηPrev β η =
      (1 / 4 : ℝ) * ((β + η) ^ 2 - (βPrev - ηPrev) * (β - η) + (βPrev - ηPrev) ^ 2) := by rfl

private noncomputable def errataWitnessNet : RISNetwork 2 2 2 (fun _ ↦ 1) :=
  { g := fun k ↦ (3 : ℂ) • EuclideanSpace.single k 1, B := 1, σ := 1, ν := 1, P_B := 1
    G := fun l ↦ Matrix.of fun _ m ↦ if (l = 0 ∧ m = 1) ∨ (l = 1 ∧ m = 0) then 1 else 0
    h := fun k l ↦ if (k = 0 ∧ l = 1) ∨ (k = 1 ∧ l = 0) then EuclideanSpace.single 0 1 else 0
    P_user := fun _ ↦ 1, P_R := 1, R_req := fun _ ↦ 1, P_max := 10 }
private noncomputable def errataWitnessBeam : MUBeamformer 2 2 := fun k ↦ EuclideanSpace.single k 1
private theorem errataWitness_pos :
    0 < errataWitnessNet.B ∧ 0 < errataWitnessNet.σ ∧ 0 < errataWitnessNet.ν ∧
      0 < errataWitnessNet.P_B ∧ (∀ k, 0 < errataWitnessNet.P_user k) ∧
      0 < errataWitnessNet.P_R ∧ (∀ k, 0 ≤ errataWitnessNet.R_req k) ∧
      0 < errataWitnessNet.P_max := by
  refine ⟨by norm_num [errataWitnessNet], by norm_num [errataWitnessNet],
    by norm_num [errataWitnessNet], by norm_num [errataWitnessNet], fun _ ↦ ?_,
    by norm_num [errataWitnessNet], fun _ ↦ ?_, by norm_num [errataWitnessNet]⟩ <;>
    norm_num [errataWitnessNet]
private theorem errataWitness_directGain (k i : Fin 2) :
    muDirectGain errataWitnessNet errataWitnessBeam k i = if k = i then 3 else 0 := by
  fin_cases k <;> fin_cases i <;> simp [muDirectGain_apply, errataWitnessNet, errataWitnessBeam,
    inner_smul_left, EuclideanSpace.inner_single_left, map_ofNat]
private theorem errataWitness_cascadedVec (k l i : Fin 2) (n : Fin 1) :
    muCascadedVec errataWitnessNet errataWitnessBeam k l i n =
      if (k = 0 ∧ l = 1 ∧ i = 0) ∨ (k = 1 ∧ l = 0 ∧ i = 1) then 1 else 0 := by
  fin_cases n; fin_cases k <;> fin_cases l <;> fin_cases i <;>
    simp [muCascadedVec_apply, errataWitnessNet, errataWitnessBeam, Matrix.mulVec, dotProduct]
private theorem errataWitness_affineGain_offdiag (x : Fin 2 → ℝ)
    (s : MUPhaseVec 2 (fun _ ↦ 1)) {k i : Fin 2} (hne : k ≠ i) :
    muAffineGain errataWitnessNet x errataWitnessBeam s k i = 0 := by
  fin_cases k <;> fin_cases i <;> first | exact absurd rfl hne |
    (simp only [muAffineGain, dotProduct, Fintype.sum_sigma, Fin.sum_univ_two, Fin.sum_univ_one,
      Pi.star_apply, muStackedCascadedVec_apply, errataWitness_cascadedVec,
      errataWitness_directGain]; norm_num)
private theorem errataWitness_affineGain_diag (x : Fin 2 → ℝ) (s : MUPhaseVec 2 (fun _ ↦ 1)) :
    muAffineGain errataWitnessNet x errataWitnessBeam s 0 0 = (x 1 : ℂ) * s ⟨1, 0⟩ + 3 ∧
      muAffineGain errataWitnessNet x errataWitnessBeam s 1 1 = (x 0 : ℂ) * s ⟨0, 0⟩ + 3 := by
  constructor <;> (simp only [muAffineGain, dotProduct, Fintype.sum_sigma, Fin.sum_univ_two,
    Fin.sum_univ_one, Pi.star_apply, muStackedCascadedVec_apply, errataWitness_cascadedVec,
    errataWitness_directGain]; simp [Complex.conj_ofReal])
private theorem errataWitness_interf_zero (x : Fin 2 → ℝ) (s : MUPhaseVec 2 (fun _ ↦ 1))
    (k : Fin 2) : ∑ i ∈ Finset.univ.erase k,
      ‖muAffineGain errataWitnessNet x errataWitnessBeam s k i‖ ^ 2 = 0 :=
  Finset.sum_eq_zero fun i hi ↦ by
    rw [errataWitness_affineGain_offdiag x s (Finset.ne_of_mem_erase hi).symm]; simp

private theorem errataWitness_feasible {θ : MUPhaseAngles 2 (fun _ ↦ 1)} {x : Fin 2 → ℝ}
    (hθ : PhaseInRange θ) (hx : BinaryOnOff x) :
    FeasibleMultiUser errataWitnessNet θ errataWitnessBeam x := by
  have hσ1 : errataWitnessNet.σ = 1 := rfl; have hB1 : errataWitnessNet.B = 1 := rfl
  have hR1 : ∀ k, errataWitnessNet.R_req k = 1 := fun _ ↦ rfl
  refine (feasibleMultiUser_iff _ _ _ _).mpr ⟨fun k ↦ ?_,
    by simp [totalTransmitPower_apply, errataWitnessBeam, PiLp.norm_single, errataWitnessNet]
       norm_num, hθ, hx⟩
  have hbound (l : Fin 2) (q : MUElementIndex 2 (fun _ ↦ 1)) :
      2 ≤ ‖(x l : ℂ) * muPhaseUnitVec θ q + 3‖ := by
    let z : ℂ := (x l : ℂ) * muPhaseUnitVec θ q
    have hx1 : ‖z‖ ≤ 1 := by
      rcases (binaryOnOff_iff x).mp hx l with h0 | h1 <;> simp [z, *]
    have htri := norm_add_le (z + 3) (-z)
    rw [show z + 3 + -z = (3 : ℂ) by ring, norm_neg] at htri
    linarith [show ‖(3 : ℂ)‖ = 3 by norm_num]
  have hnorm : 2 ≤ ‖muAffineGain errataWitnessNet x errataWitnessBeam (muPhaseUnitVec θ) k k‖ := by
    fin_cases k
    · rw [Fin.zero_eta, (errataWitness_affineGain_diag x _).1]; exact hbound 1 ⟨1, 0⟩
    · rw [Fin.mk_one, (errataWitness_affineGain_diag x _).2]; exact hbound 0 ⟨0, 0⟩
  have hsinr : 1 ≤ userSINR errataWitnessNet θ x errataWitnessBeam k := by
    rw [← muSINRFromUnitVec_muPhaseUnitVec, muSINRFromUnitVec_apply,
      errataWitness_interf_zero, hσ1]; nlinarith
  rw [userRate_apply, hB1, hR1 k, one_mul]
  exact (Real.logb_self_eq_one (by norm_num)).symm.trans_le
    (Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith))

/-- Genuine-carrier counterexample on `RISNetwork 2 2 2 (fun _ ↦ 1)`: when one RIS is deactivated
($\boldsymbol{x} = (1, 0)$) with nonzero channel matrices, replacing `muStackedCascadedVec` by
`paperUnweightedStackedVec` strictly miscomputes `userSINR`. -/
theorem errata_muPhase_unweighted_cascaded_mismatch :
    ∃ (net : RISNetwork 2 2 2 (fun _ ↦ 1)) (θ : MUPhaseAngles 2 (fun _ ↦ 1))
      (w : MUBeamformer 2 2), let x : Fin 2 → ℝ := ![1, 0]
      0 < net.B ∧ 0 < net.σ ∧ 0 < net.ν ∧ 0 < net.P_B ∧ (∀ k, 0 < net.P_user k) ∧
      0 < net.P_R ∧ (∀ k, 0 ≤ net.R_req k) ∧ 0 < net.P_max ∧ FeasibleMultiUser net θ w x ∧
      userSINR net θ x w 0 <
        ‖star (paperUnweightedStackedVec net w 0 0) ⬝ᵥ muPhaseUnitVec θ +
            muDirectGain net w 0 0‖ ^ 2 /
          ((∑ i ∈ Finset.univ.erase 0,
              ‖star (paperUnweightedStackedVec net w 0 i) ⬝ᵥ muPhaseUnitVec θ +
                muDirectGain net w 0 i‖ ^ 2) + net.σ ^ 2) := by
  let θ0 : MUPhaseAngles 2 (fun _ ↦ 1) := fun _ _ ↦ 0; let x0 : Fin 2 → ℝ := ![1, 0]
  have hσ1 : errataWitnessNet.σ = 1 := rfl
  have hθ0 : PhaseInRange θ0 :=
    (phaseInRange_iff θ0).mpr fun _ _ ↦ ⟨le_rfl, mul_nonneg (by norm_num) Real.pi_nonneg⟩
  have hx0 : BinaryOnOff x0 := (binaryOnOff_iff x0).mpr fun l ↦ by fin_cases l <;> simp [x0]
  rcases errataWitness_pos with ⟨hB, hσ, hν, hPB, hPu, hPR, hR, hPmax⟩
  refine ⟨errataWitnessNet, θ0, errataWitnessBeam, hB, hσ, hν, hPB, hPu, hPR, hR, hPmax,
    errataWitness_feasible hθ0 hx0, ?_⟩
  have hsinr : userSINR errataWitnessNet θ0 x0 errataWitnessBeam 0 = 9 := by
    rw [← muSINRFromUnitVec_muPhaseUnitVec, muSINRFromUnitVec_apply,
      (errataWitness_affineGain_diag x0 _).1, errataWitness_interf_zero, hσ1]
    simp [x0, θ0]; norm_num
  have hunw_num : star (paperUnweightedStackedVec errataWitnessNet errataWitnessBeam 0 0) ⬝ᵥ
      muPhaseUnitVec θ0 + muDirectGain errataWitnessNet errataWitnessBeam 0 0 = 4 := by
    simp only [dotProduct, Fintype.sum_sigma, Fin.sum_univ_two, Fin.sum_univ_one, Pi.star_apply,
      paperUnweightedStackedVec_apply, errataWitness_cascadedVec, errataWitness_directGain,
      muPhaseUnitVec_apply, θ0]; norm_num
  have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  rw [hsinr, hunw_num, herase, Finset.sum_singleton, hσ1]
  simp only [dotProduct, Fintype.sum_sigma, Fin.sum_univ_two, Fin.sum_univ_one, Pi.star_apply,
    paperUnweightedStackedVec_apply, errataWitness_cascadedVec, errataWitness_directGain]; norm_num

/-- Genuine-carrier counterexample on `RISNetwork 2 2 2 (fun _ ↦ 1)`: for feasible unit-modulus
phase vectors, the unconjugated complex penalty sum has nonzero imaginary part and its real part
violates global minorization of `muPenaltyObj C` for every $C > 0$. -/
theorem errata_muPhase_printed_penalty_not_real_minorant :
    ∃ (net : RISNetwork 2 2 2 (fun _ ↦ 1))
      (θPrev θ : MUPhaseAngles 2 (fun _ ↦ 1)) (w : MUBeamformer 2 2) (x : Fin 2 → ℝ),
      let sPrev := muPhaseUnitVec θPrev; let s := muPhaseUnitVec θ; let η := userSINR net θ x w
      0 < net.B ∧ 0 < net.σ ∧ 0 < net.ν ∧ 0 < net.P_B ∧ (∀ k, 0 < net.P_user k) ∧
      0 < net.P_R ∧ (∀ k, 0 ≤ net.R_req k) ∧ 0 < net.P_max ∧
      FeasibleMultiUser net θPrev w x ∧ FeasibleMultiUser net θ w x ∧
      (∑ q, sPrev q * (s q - sPrev q)).im ≠ 0 ∧
      ∀ C > 0, (paperPrintedPenaltyTerm C sPrev s).im ≠ 0 ∧
        muPenaltyObj C s η < multiUserPhaseSlackObj η + (paperPrintedPenaltyTerm C sPrev s).re := by
  let θPrev : MUPhaseAngles 2 (fun _ ↦ 1) := fun _ _ ↦ Real.pi / 2
  let θ : MUPhaseAngles 2 (fun _ ↦ 1) := fun _ _ ↦ 0; let x : Fin 2 → ℝ := fun _ ↦ 1
  have hθPrev : PhaseInRange θPrev := (phaseInRange_iff θPrev).mpr fun _ _ ↦ by
    dsimp only [θPrev]; exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hθ : PhaseInRange θ :=
    (phaseInRange_iff θ).mpr fun _ _ ↦ ⟨le_rfl, mul_nonneg (by norm_num) Real.pi_nonneg⟩
  have hx : BinaryOnOff x := (binaryOnOff_iff x).mpr fun _ ↦ Or.inr rfl
  rcases errataWitness_pos with ⟨hB, hσ, hν, hPB, hPu, hPR, hR, hPmax⟩
  refine ⟨errataWitnessNet, θPrev, θ, errataWitnessBeam, x, hB, hσ, hν, hPB, hPu, hPR, hR, hPmax,
    errataWitness_feasible hθPrev hx, errataWitness_feasible hθ hx, ?_⟩
  have hexpI : ∀ q : MUElementIndex 2 (fun _ ↦ 1), muPhaseUnitVec θPrev q = Complex.I := fun q ↦ by
    rw [muPhaseUnitVec_apply]; simp only [θPrev, Complex.ofReal_div, Complex.ofReal_ofNat]
    rw [mul_comm, Complex.exp_pi_div_two_mul_I]
  have hsum : (∑ q : MUElementIndex 2 (fun _ ↦ 1),
      muPhaseUnitVec θPrev q * (muPhaseUnitVec θ q - muPhaseUnitVec θPrev q)) =
      2 + 2 * Complex.I := by
    simp only [Fintype.sum_sigma, Fin.sum_univ_two, Fin.sum_univ_one, hexpI, muPhaseUnitVec_apply,
      θ, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    calc Complex.I * (1 - Complex.I) + Complex.I * (1 - Complex.I)
        = -2 * (Complex.I * Complex.I) + 2 * Complex.I := by ring
      _ = 2 + 2 * Complex.I := by rw [Complex.I_mul_I]; ring
  refine ⟨by rw [hsum]; simp, fun C hC ↦ ⟨by
    rw [paperPrintedPenaltyTerm_apply, hsum]; simp [hC.ne'], ?_⟩⟩
  have hpen : muPenaltyObj C (muPhaseUnitVec θ) (userSINR errataWitnessNet θ x errataWitnessBeam) =
      multiUserPhaseSlackObj (userSINR errataWitnessNet θ x errataWitnessBeam) := by
    simp [muPenaltyObj_apply]
  have hre : (paperPrintedPenaltyTerm C (muPhaseUnitVec θPrev) (muPhaseUnitVec θ)).re = 4 * C := by
    rw [paperPrintedPenaltyTerm_apply, hsum]; simp; ring
  rw [hpen, hre]; linarith

/-- Genuine-carrier counterexample on `RISNetwork 2 2 2 (fun _ ↦ 1)`: at a feasible iterate
satisfying repaired `FeasibleMuPhaseSCA`, `paperPrintedBilRHS ≤ paperPrintedSinrLHS` fails strictly
at the expansion point itself for every user. -/
theorem errata_muPhase_printed_sinr_sca_not_self_feasible :
    ∃ (net : RISNetwork 2 2 2 (fun _ ↦ 1)) (θ : MUPhaseAngles 2 (fun _ ↦ 1))
      (w : MUBeamformer 2 2) (x : Fin 2 → ℝ),
      let sPrev := muPhaseUnitVec θ; let ηPrev := userSINR net θ x w
      let βPrev := interferencePlusNoise net θ x w
      0 < net.B ∧ 0 < net.σ ∧ 0 < net.ν ∧ 0 < net.P_B ∧ (∀ k, 0 < net.P_user k) ∧
      0 < net.P_R ∧ (∀ k, 0 ≤ net.R_req k) ∧ 0 < net.P_max ∧ FeasibleMultiUser net θ w x ∧
      FeasibleMuPhaseSCA net x w sPrev ηPrev βPrev sPrev ηPrev βPrev ∧
      ∀ k, paperPrintedSinrLHS net x w sPrev sPrev k <
        paperPrintedBilRHS (βPrev k) (ηPrev k) (βPrev k) (ηPrev k) := by
  let θ0 : MUPhaseAngles 2 (fun _ ↦ 1) := fun _ _ ↦ 0; let x1 : Fin 2 → ℝ := fun _ ↦ 1
  have hσ1 : errataWitnessNet.σ = 1 := rfl; have hB1 : errataWitnessNet.B = 1 := rfl
  have hR1 : ∀ k, errataWitnessNet.R_req k = 1 := fun _ ↦ rfl
  have hθ0 : PhaseInRange θ0 :=
    (phaseInRange_iff θ0).mpr fun _ _ ↦ ⟨le_rfl, mul_nonneg (by norm_num) Real.pi_nonneg⟩
  have hx1 : BinaryOnOff x1 := (binaryOnOff_iff x1).mpr fun _ ↦ Or.inr rfl
  rcases errataWitness_pos with ⟨hB, hσ, hν, hPB, hPu, hPR, hR, hPmax⟩
  have hdiag : ∀ k : Fin 2,
      muAffineGain errataWitnessNet x1 errataWitnessBeam (muPhaseUnitVec θ0) k k = 4 := fun k ↦ by
    fin_cases k
    · rw [Fin.zero_eta, (errataWitness_affineGain_diag x1 _).1]; simp [x1, θ0]; norm_num
    · rw [Fin.mk_one, (errataWitness_affineGain_diag x1 _).2]; simp [x1, θ0]; norm_num
  have hβ_eq : ∀ k : Fin 2,
      interferencePlusNoise errataWitnessNet θ0 x1 errataWitnessBeam k = 1 := fun k ↦ by
    rw [interferencePlusNoise_apply, hσ1, Finset.sum_eq_zero fun i hi ↦ by
      rw [inner_effectiveChannel_eq_muCascaded]
      change ‖muAffineGain errataWitnessNet x1 errataWitnessBeam (muPhaseUnitVec θ0) k i‖ ^ 2 = 0
      rw [errataWitness_affineGain_offdiag x1 (muPhaseUnitVec θ0)
        (Finset.ne_of_mem_erase hi).symm]; simp]; norm_num
  have hη_eq : ∀ k : Fin 2, userSINR errataWitnessNet θ0 x1 errataWitnessBeam k = 16 := fun k ↦ by
    rw [← muSINRFromUnitVec_muPhaseUnitVec, muSINRFromUnitVec_apply, hdiag k,
      errataWitness_interf_zero, hσ1]; norm_num
  refine ⟨errataWitnessNet, θ0, errataWitnessBeam, x1, hB, hσ, hν, hPB, hPu, hPR, hR, hPmax,
    errataWitness_feasible hθ0 hx1,
    feasibleMuPhaseSCA_self (fun k ↦ by rw [hβ_eq k]; norm_num)
      (fun k ↦ by rw [errataWitness_interf_zero, hσ1, hβ_eq k]; norm_num)
      (fun k ↦ by rw [hβ_eq k, hη_eq k, hdiag k]; norm_num)
      (fun q ↦ (norm_muPhaseUnitVec θ0 q).le) (fun k ↦ by rw [hη_eq k, hB1, hR1 k]; norm_num),
    fun k ↦ ?_⟩
  have htDot : star (muStackedCascadedVec errataWitnessNet x1 errataWitnessBeam k k) ⬝ᵥ
      muPhaseUnitVec θ0 = 1 := by
    fin_cases k <;> simp only [dotProduct, Fintype.sum_sigma, Fin.sum_univ_two, Fin.sum_univ_one,
      Pi.star_apply, muStackedCascadedVec_apply, errataWitness_cascadedVec, muPhaseUnitVec_apply,
      x1, θ0] <;> norm_num
  rw [paperPrintedSinrLHS_apply, paperPrintedBilRHS_apply, hdiag k, htDot, hβ_eq k, hη_eq k]
  norm_num

private noncomputable def phaseSCAWitnessNet : RISNetwork 2 2 2 (fun _ ↦ 2) :=
  { g := fun k ↦ (2 : ℂ) • EuclideanSpace.single k 1, G := fun _ ↦ 1
    h := fun k _ ↦ EuclideanSpace.single k 1, B := 1, σ := 1, ν := 1, P_B := 1
    P_user := fun _ ↦ 1, P_R := 1, R_req := fun _ ↦ 2, P_max := 10 }
/-- Genuine multi-user ($K = 2, L = 2, M = 2, N_1 = N_2 = 2$) witness jointly inhabiting
`FeasibleMultiUser`, strictly positive `userSINR` for all users, and `FeasibleMuPhaseSCA`. -/
theorem exists_feasibleMuPhaseSCA_witness_K2_L2_M2 :
    ∃ (net : RISNetwork 2 2 2 (fun _ ↦ 2))
      (θ : MUPhaseAngles 2 (fun _ ↦ 2)) (w : MUBeamformer 2 2) (x : Fin 2 → ℝ)
      (sPrev s : MUPhaseVec 2 (fun _ ↦ 2)) (ηPrev βPrev η β : Fin 2 → ℝ),
      FeasibleMultiUser net θ w x ∧ (∀ k, 0 < userSINR net θ x w k) ∧
      FeasibleMuPhaseSCA net x w sPrev ηPrev βPrev s η β := by
  let θ0 : MUPhaseAngles 2 (fun _ ↦ 2) := fun _ _ ↦ 0; let x0 : Fin 2 → ℝ := fun _ ↦ 1
  let w0 : MUBeamformer 2 2 := fun k ↦ EuclideanSpace.single k 1
  have hσ1 : phaseSCAWitnessNet.σ = 1 := rfl; have hB1 : phaseSCAWitnessNet.B = 1 := rfl
  have hR2 : ∀ k, phaseSCAWitnessNet.R_req k = 2 := fun _ ↦ rfl
  have hphase : risPhaseMatrix θ0 = fun _ ↦ 1 := by
    ext l i j; simp [θ0, risPhaseMatrix_apply, Matrix.one_apply]
  have heff : ∀ k : Fin 2, effectiveChannel phaseSCAWitnessNet θ0 x0 k =
      (4 : ℂ) • EuclideanSpace.single k 1 := fun k ↦ by
    ext m; fin_cases k <;> fin_cases m <;>
      simp [effectiveChannel_apply, cascadedRISChannel_apply, phaseSCAWitnessNet, hphase, x0] <;>
      norm_num
  have hinner_eq : ∀ k i : Fin 2, @inner ℂ _ _ (effectiveChannel phaseSCAWitnessNet θ0 x0 k)
      (w0 i) = if k = i then 4 else 0 := fun k i ↦ by
    rw [heff k]; fin_cases k <;> fin_cases i <;>
      simp [w0, inner_smul_left, EuclideanSpace.inner_single_left, map_ofNat]
  have hint_eq : ∀ k : Fin 2, interferencePlusNoise phaseSCAWitnessNet θ0 x0 w0 k = 1 := fun k ↦ by
    rw [interferencePlusNoise_apply, hσ1, Finset.sum_eq_zero fun i hi ↦ by
      rw [hinner_eq k i]; simp [(Finset.ne_of_mem_erase hi).symm]]; norm_num
  have hsinr_eq : ∀ k : Fin 2, userSINR phaseSCAWitnessNet θ0 x0 w0 k = 16 := fun k ↦ by
    rw [userSINR_apply, hinner_eq k k, hint_eq k]; simp; norm_num
  have hfeas : FeasibleMultiUser phaseSCAWitnessNet θ0 w0 x0 := by
    refine (feasibleMultiUser_iff _ _ _ _).mpr ⟨fun k ↦ ?_,
      by simp [totalTransmitPower_apply, w0, PiLp.norm_single, phaseSCAWitnessNet]; norm_num,
      (phaseInRange_iff θ0).mpr fun _ _ ↦ ⟨le_rfl, mul_nonneg (by norm_num) Real.pi_nonneg⟩,
      (binaryOnOff_iff x0).mpr fun _ ↦ Or.inr rfl⟩
    rw [userRate_apply, hsinr_eq k, hB1, hR2 k, one_mul]
    exact (by rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]; norm_num : (2 : ℝ) = Real.logb 2 4).trans_le
      (Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num))
  let s0 := muPhaseUnitVec θ0; let η0 := userSINR phaseSCAWitnessNet θ0 x0 w0
  let β0 := interferencePlusNoise phaseSCAWitnessNet θ0 x0 w0
  have haff : ∀ k i : Fin 2, muAffineGain phaseSCAWitnessNet x0 w0 s0 k i =
      @inner ℂ _ _ (effectiveChannel phaseSCAWitnessNet θ0 x0 k) (w0 i) := fun k i ↦
    (inner_effectiveChannel_eq_muCascaded phaseSCAWitnessNet θ0 x0 w0 k i).symm
  refine ⟨phaseSCAWitnessNet, θ0, w0, x0, s0, s0, η0, β0, η0, β0, hfeas,
    fun k ↦ by rw [hsinr_eq k]; norm_num,
    feasibleMuPhaseSCA_self (fun k ↦ by rw [show β0 k = 1 from hint_eq k]; norm_num)
      (fun k ↦ by simp only [haff, β0, interferencePlusNoise_apply, le_rfl]) (fun k ↦ ?_)
      (fun q ↦ (norm_muPhaseUnitVec θ0 q).le)
      (fun k ↦ by rw [show η0 k = 16 from hsinr_eq k, hB1, hR2 k]; norm_num)⟩
  rw [show β0 k = 1 from hint_eq k, show η0 k = 16 from hsinr_eq k, haff k k, hinner_eq k k]
  simp; norm_num

end MultiUserPhase
end Papers.arxiv_2005_00269
end
