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

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.Mul

/-!
# Downlink Multi-RIS System Model, Energy Efficiency Problem, and Single-User MRT Reduction

This module formalizes Section II (System Model and Problem Formulation) and the Section III
introductory single-user reduction (up to Subsection III-A) of Yang et al., *Energy-Efficient
Wireless Communications with Distributed Reconfigurable Intelligent Surfaces*
(`arXiv:2005.00269v1`).

All definitions and theorems are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations
- `Papers.arxiv_2005_00269.RISNetwork`: downlink MISO system with $K$ users, $M$ BS antennas,
  and $L$ reconfigurable intelligent surfaces (RISs) with $N_l$ reflecting elements each.
- `Papers.arxiv_2005_00269.risPhaseMatrix`: diagonal unit-modulus phase-shift matrix
  $\boldsymbol{\Theta}_l = \mathrm{diag}(e^{j\theta_{l1}}, \dots, e^{j\theta_{lN_l}})$.
- `Papers.arxiv_2005_00269.effectiveChannel`, `receivedSignal`, `userSINR`, `userRate`,
  `sumRate`, `totalPower`, `energyEfficiency`, `FeasibleMultiUser`: the multi-user energy
  efficiency maximization MINLP.
- `Papers.arxiv_2005_00269.mrtBeamformer`, `alignedSingleUserBeam`, `singleUserChannelGain`,
  `singleUserRate`, `singleUserPower`, `singleUserEE`, `FeasibleSingleUser`,
  `FeasibleJointPhasePower`, `isMaxOn_singleUser_mrt_iff`, `isMaxOn_singleUserEE_of_two_stage`:
  single-user ($K = 1$) specialization, MRT reduction, and two-stage decoupling.

## Source correspondence
- Section II (`RIS_EE_version3.tex:192–319`): Eqs. (1)–(6).
- Section III intro & Subsection III-A intro (`RIS_EE_version3.tex:322–380`): Eqs. (7)–(10).
-/

public section

namespace Papers.arxiv_2005_00269

open Matrix Finset

/-! ### Section II: Downlink MISO Multi-RIS Network -/

/-- Downlink MISO wireless communication network assisted by $L$ distributed reconfigurable
intelligent surfaces (RISs), serving $K$ single-antenna users from an $M$-antenna base station
(BS), where RIS $l$ has $N_l$ reflecting elements. -/
@[ext]
structure RISNetwork (K L M : ℕ) (N : Fin L → ℕ) where
  /-- Direct channel vector $\boldsymbol{g}_k \in \mathbb{C}^M$ from the BS to user $k$. -/
  g : Fin K → EuclideanSpace ℂ (Fin M)
  /-- Channel matrix $\boldsymbol{G}_l \in \mathbb{C}^{N_l \times M}$ from the BS to RIS $l$. -/
  G : ∀ l : Fin L, Matrix (Fin (N l)) (Fin M) ℂ
  /-- Channel vector $\boldsymbol{h}_{kl} \in \mathbb{C}^{N_l}$ from RIS $l$ to user $k$. -/
  h : Fin K → ∀ l : Fin L, EuclideanSpace ℂ (Fin (N l))
  /-- Channel bandwidth $B$. -/
  B : ℝ
  /-- Additive white Gaussian noise standard deviation $\sigma$ (noise power $\sigma^2$). -/
  σ : ℝ
  /-- Power amplifier efficiency $\nu$ at the BS (inverse efficiency $\mu = \nu^{-1}$). -/
  ν : ℝ
  /-- Circuit power consumption $P_{\mathrm{B}}$ of the BS. -/
  P_B : ℝ
  /-- Circuit power consumption $P_k$ of user $k$. -/
  P_user : Fin K → ℝ
  /-- Power consumption $P_{\mathrm{R}}$ of each RIS reflecting element. -/
  P_R : ℝ
  /-- Minimum data rate requirement $R_k$ of user $k$. -/
  R_req : Fin K → ℝ
  /-- Maximum transmit power $P_{\max}$ of the BS. -/
  P_max : ℝ

/-- Inverse power amplifier efficiency $\mu = \nu^{-1}$ at the base station. -/
noncomputable def RISNetwork.μ {K L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork K L M N) : ℝ :=
  net.ν⁻¹

theorem RISNetwork.μ_def {K L M : ℕ} {N : Fin L → ℕ} :
    (RISNetwork.μ : RISNetwork K L M N → ℝ) = fun net ↦ net.ν⁻¹ := by
  ext net
  simp [RISNetwork.μ]

@[simp, grind =]
theorem RISNetwork.μ_apply {K L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork K L M N) :
    net.μ = net.ν⁻¹ := by
  simp [RISNetwork.μ]

/-! ### Section II-A: Transmission Model -/

/-- Diagonal phase-shift matrix
$\boldsymbol{\Theta}_l = \mathrm{diag}(e^{j\theta_{l1}}, \dots, e^{j\theta_{lN_l}})$ of RIS $l$. -/
noncomputable def risPhaseMatrix {L : ℕ} {N : Fin L → ℕ}
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) (l : Fin L) :
    Matrix (Fin (N l)) (Fin (N l)) ℂ :=
  Matrix.diagonal fun n ↦ Complex.exp (Complex.I * (θ l n : ℂ))

theorem risPhaseMatrix_def {L : ℕ} {N : Fin L → ℕ} :
    (risPhaseMatrix : (∀ l : Fin L, Fin (N l) → ℝ) → ∀ l : Fin L,
      Matrix (Fin (N l)) (Fin (N l)) ℂ) =
      fun θ l ↦ Matrix.diagonal fun n ↦ Complex.exp (Complex.I * (θ l n : ℂ)) := by
  ext θ l i j
  simp [risPhaseMatrix]

@[simp, grind =]
theorem risPhaseMatrix_apply {L : ℕ} {N : Fin L → ℕ}
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) (l : Fin L) (i j : Fin (N l)) :
    risPhaseMatrix θ l i j =
      if i = j then Complex.exp (Complex.I * (θ l i : ℂ)) else 0 := by
  simp [risPhaseMatrix, Matrix.diagonal_apply]

/-- Diagonal entry $(n, n)$ of `risPhaseMatrix θ l` equals $e^{j\theta_{ln}}$. -/
theorem risPhaseMatrix_diagonal {L : ℕ} {N : Fin L → ℕ}
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) (l : Fin L) (n : Fin (N l)) :
    risPhaseMatrix θ l n n = Complex.exp (Complex.I * (θ l n : ℂ)) := by
  simp

/-- Conjugate transpose of `risPhaseMatrix θ l` is $\mathrm{diag}(e^{-j\theta_{l1}}, \dots,
e^{-j\theta_{lN_l}})$. -/
theorem conjTranspose_risPhaseMatrix {L : ℕ} {N : Fin L → ℕ}
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) (l : Fin L) :
    (risPhaseMatrix θ l)ᴴ =
      Matrix.diagonal fun n ↦ Complex.exp (-Complex.I * (θ l n : ℂ)) := by
  ext i j
  simp only [Matrix.conjTranspose_apply, risPhaseMatrix_apply, Matrix.diagonal_apply]
  by_cases hij : j = i
  · subst hij
    simp only [↓reduceIte, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal]
  · have hji : i ≠ j := Ne.symm hij
    simp [hij, hji]

/-- Every diagonal reflection coefficient of `risPhaseMatrix θ l` has unit modulus. -/
theorem norm_risPhaseMatrix_diagonal {L : ℕ} {N : Fin L → ℕ}
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) (l : Fin L) (n : Fin (N l)) :
    ‖risPhaseMatrix θ l n n‖ = 1 := by
  rw [risPhaseMatrix_diagonal]
  exact Complex.norm_exp_I_mul_ofReal (θ l n)

/-- Equivalence between unit modulus $|z| = 1$ and $z = e^{jt}$ for some $t \in [0, 2\pi]$. -/
theorem norm_eq_one_iff_exists_mem_Icc_two_pi (z : ℂ) :
    ‖z‖ = 1 ↔ ∃ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      Complex.exp (Complex.I * (t : ℂ)) = z := by
  constructor
  · intro hz
    have hmul := Complex.norm_mul_exp_arg_mul_I z
    rw [hz, Complex.ofReal_one, one_mul] at hmul
    have harg := Complex.arg_mem_Ioc z
    by_cases ha : 0 ≤ Complex.arg z
    · refine ⟨Complex.arg z, ⟨ha, le_trans harg.2 (by linarith [Real.pi_pos])⟩, ?_⟩
      simpa [mul_comm] using hmul
    · push Not at ha
      refine ⟨Complex.arg z + 2 * Real.pi,
        ⟨by linarith [harg.1, Real.pi_pos], by linarith⟩, ?_⟩
      have hexp :
          Complex.exp (Complex.I * ((Complex.arg z + 2 * Real.pi : ℝ) : ℂ)) =
            Complex.exp ((Complex.arg z : ℂ) * Complex.I) := by
        calc
          Complex.exp (Complex.I * ((Complex.arg z + 2 * Real.pi : ℝ) : ℂ))
              = Complex.exp ((Complex.arg z : ℂ) * Complex.I +
                  2 * (Real.pi : ℂ) * Complex.I) := by
                congr 1
                push_cast
                ring
          _ = Complex.exp ((Complex.arg z : ℂ) * Complex.I) :=
                Complex.exp_periodic ((Complex.arg z : ℂ) * Complex.I)
      exact hexp.trans hmul
  · rintro ⟨t, _, rfl⟩
    exact Complex.norm_exp_I_mul_ofReal t

/-- Transmitted signal $\boldsymbol{s} = \sum_{k=1}^K \boldsymbol{w}_k s_k$ at the BS. -/
def transmittedSignal {K M : ℕ} (w : Fin K → EuclideanSpace ℂ (Fin M))
    (s : Fin K → ℂ) : EuclideanSpace ℂ (Fin M) :=
  ∑ k, s k • w k

theorem transmittedSignal_def {K M : ℕ} :
    (transmittedSignal : (Fin K → EuclideanSpace ℂ (Fin M)) →
      (Fin K → ℂ) → EuclideanSpace ℂ (Fin M)) =
      fun w s ↦ ∑ k, s k • w k := by
  ext w s
  simp [transmittedSignal]

@[simp, grind =]
theorem transmittedSignal_apply {K M : ℕ}
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (s : Fin K → ℂ) (m : Fin M) :
    transmittedSignal w s m = ∑ k, s k * w k m := by
  simp [transmittedSignal]

/-- Cascaded BS-RIS-user channel contribution
$\boldsymbol{G}_l^H \boldsymbol{\Theta}_l^H \boldsymbol{h}_{kl} \in \mathbb{C}^M$ via RIS $l$. -/
noncomputable def cascadedRISChannel {K L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork K L M N) (θ : ∀ l : Fin L, Fin (N l) → ℝ)
    (k : Fin K) (l : Fin L) : EuclideanSpace ℂ (Fin M) :=
  WithLp.toLp 2 ((net.G l)ᴴ *ᵥ ((risPhaseMatrix θ l)ᴴ *ᵥ (net.h k l).ofLp))

theorem cascadedRISChannel_def {K L M : ℕ} {N : Fin L → ℕ} :
    (cascadedRISChannel : RISNetwork K L M N → (∀ l : Fin L, Fin (N l) → ℝ) →
      Fin K → Fin L → EuclideanSpace ℂ (Fin M)) =
      fun net θ k l ↦
        WithLp.toLp 2 ((net.G l)ᴴ *ᵥ ((risPhaseMatrix θ l)ᴴ *ᵥ (net.h k l).ofLp)) := by
  ext net θ k l m
  simp [cascadedRISChannel]

@[simp, grind =]
theorem cascadedRISChannel_apply {K L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork K L M N) (θ : ∀ l : Fin L, Fin (N l) → ℝ)
    (k : Fin K) (l : Fin L) (m : Fin M) :
    cascadedRISChannel net θ k l m =
      ((net.G l)ᴴ *ᵥ ((risPhaseMatrix θ l)ᴴ *ᵥ (net.h k l).ofLp)) m := by
  simp [cascadedRISChannel]

/-- Effective channel vector
$\tilde{\boldsymbol{g}}_k = \boldsymbol{g}_k + \sum_{l=1}^L x_l \boldsymbol{G}_l^H
\boldsymbol{\Theta}_l^H \boldsymbol{h}_{kl} \in \mathbb{C}^M$ for user $k$. -/
noncomputable def effectiveChannel {K L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork K L M N) (θ : ∀ l : Fin L, Fin (N l) → ℝ)
    (x : Fin L → ℝ) (k : Fin K) : EuclideanSpace ℂ (Fin M) :=
  net.g k + ∑ l, (x l : ℂ) • cascadedRISChannel net θ k l

theorem effectiveChannel_def {K L M : ℕ} {N : Fin L → ℕ} :
    (effectiveChannel : RISNetwork K L M N → (∀ l : Fin L, Fin (N l) → ℝ) →
      (Fin L → ℝ) → Fin K → EuclideanSpace ℂ (Fin M)) =
      fun net θ x k ↦ net.g k + ∑ l, (x l : ℂ) • cascadedRISChannel net θ k l := by
  ext net θ x k m
  simp [effectiveChannel]

@[simp, grind =]
theorem effectiveChannel_apply {K L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork K L M N) (θ : ∀ l : Fin L, Fin (N l) → ℝ)
    (x : Fin L → ℝ) (k : Fin K) (m : Fin M) :
    effectiveChannel net θ x k m =
      net.g k m + ∑ l, (x l : ℂ) * cascadedRISChannel net θ k l m := by
  simp [effectiveChannel]

private theorem star_conjTranspose_mulVec_dotProduct {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) (v : Fin m → ℂ) (u : Fin n → ℂ) :
    star (Aᴴ *ᵥ v) ⬝ᵥ u = star v ⬝ᵥ (A *ᵥ u) := by
  have hstar : star (Aᴴ *ᵥ v) = star v ᵥ* A := by
    ext j
    simp [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
  rw [hstar, Matrix.dotProduct_mulVec]

/-- Row-vector channel expansion matching
$\tilde{\boldsymbol{g}}_k^H \boldsymbol{u} = (\boldsymbol{g}_k^H + \sum_{l=1}^L x_l
\boldsymbol{h}_{kl}^H \boldsymbol{\Theta}_l \boldsymbol{G}_l) \boldsymbol{u}$. -/
theorem inner_effectiveChannel_eq {K L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork K L M N) (θ : ∀ l : Fin L, Fin (N l) → ℝ)
    (x : Fin L → ℝ) (k : Fin K) (u : EuclideanSpace ℂ (Fin M)) :
    @inner ℂ _ _ (effectiveChannel net θ x k) u =
      star (net.g k).ofLp ⬝ᵥ u.ofLp +
        ∑ l, (x l : ℂ) *
          (star (net.h k l).ofLp ⬝ᵥ (risPhaseMatrix θ l *ᵥ (net.G l *ᵥ u.ofLp))) := by
  rw [effectiveChannel, inner_add_left, sum_inner]
  congr 1
  · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [inner_smul_left, Complex.conj_ofReal]
    congr 1
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, cascadedRISChannel]
    change star ((net.G l)ᴴ *ᵥ ((risPhaseMatrix θ l)ᴴ *ᵥ (net.h k l).ofLp)) ⬝ᵥ u.ofLp = _
    rw [star_conjTranspose_mulVec_dotProduct, star_conjTranspose_mulVec_dotProduct]

/-- Received baseband signal
$y_k = (\boldsymbol{g}_k^H + \sum_{l=1}^L x_l \boldsymbol{h}_{kl}^H \boldsymbol{\Theta}_l
\boldsymbol{G}_l) \boldsymbol{s} + n_k$ at user $k$. -/
noncomputable def receivedSignal {K L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork K L M N) (θ : ∀ l : Fin L, Fin (N l) → ℝ)
    (x : Fin L → ℝ) (sVec : EuclideanSpace ℂ (Fin M))
    (noise : Fin K → ℂ) (k : Fin K) : ℂ :=
  @inner ℂ _ _ (effectiveChannel net θ x k) sVec + noise k

theorem receivedSignal_def {K L M : ℕ} {N : Fin L → ℕ} :
    (receivedSignal : RISNetwork K L M N → (∀ l : Fin L, Fin (N l) → ℝ) →
      (Fin L → ℝ) → EuclideanSpace ℂ (Fin M) → (Fin K → ℂ) → Fin K → ℂ) =
      fun net θ x sVec noise k ↦
        @inner ℂ _ _ (effectiveChannel net θ x k) sVec + noise k := by
  ext net θ x sVec noise k
  simp [receivedSignal]

@[simp, grind =]
theorem receivedSignal_apply {K L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork K L M N) (θ : ∀ l : Fin L, Fin (N l) → ℝ)
    (x : Fin L → ℝ) (sVec : EuclideanSpace ℂ (Fin M))
    (noise : Fin K → ℂ) (k : Fin K) :
    receivedSignal net θ x sVec noise k =
      @inner ℂ _ _ (effectiveChannel net θ x k) sVec + noise k := by
  simp [receivedSignal]

/-- Decomposition of `receivedSignal` into desired signal, multi-user interference, and additive
noise. -/
theorem receivedSignal_transmittedSignal {K L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork K L M N) (θ : ∀ l : Fin L, Fin (N l) → ℝ)
    (x : Fin L → ℝ) (w : Fin K → EuclideanSpace ℂ (Fin M))
    (s noise : Fin K → ℂ) (k : Fin K) :
    receivedSignal net θ x (transmittedSignal w s) noise k =
      s k * @inner ℂ _ _ (effectiveChannel net θ x k) (w k) +
        (∑ i ∈ Finset.univ.erase k,
          s i * @inner ℂ _ _ (effectiveChannel net θ x k) (w i)) +
        noise k := by
  rw [receivedSignal_apply, transmittedSignal, inner_sum]
  have hsum :
      (∑ i : Fin K, @inner ℂ _ _ (effectiveChannel net θ x k) (s i • w i)) =
        s k * @inner ℂ _ _ (effectiveChannel net θ x k) (w k) +
          ∑ i ∈ Finset.univ.erase k,
            s i * @inner ℂ _ _ (effectiveChannel net θ x k) (w i) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    simp [inner_smul_right]
  rw [hsum]

/-- Interference-plus-noise power
$\sum_{i \neq k} |\tilde{\boldsymbol{g}}_k^H \boldsymbol{w}_i|^2 + \sigma^2$ at user $k$. -/
noncomputable def interferencePlusNoise {K L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork K L M N) (θ : ∀ l : Fin L, Fin (N l) → ℝ)
    (x : Fin L → ℝ) (w : Fin K → EuclideanSpace ℂ (Fin M)) (k : Fin K) : ℝ :=
  (∑ i ∈ Finset.univ.erase k,
    ‖@inner ℂ _ _ (effectiveChannel net θ x k) (w i)‖ ^ 2) + net.σ ^ 2

theorem interferencePlusNoise_def {K L M : ℕ} {N : Fin L → ℕ} :
    (interferencePlusNoise : RISNetwork K L M N → (∀ l : Fin L, Fin (N l) → ℝ) →
      (Fin L → ℝ) → (Fin K → EuclideanSpace ℂ (Fin M)) → Fin K → ℝ) =
      fun net θ x w k ↦
        (∑ i ∈ Finset.univ.erase k,
          ‖@inner ℂ _ _ (effectiveChannel net θ x k) (w i)‖ ^ 2) + net.σ ^ 2 := by
  ext net θ x w k
  simp [interferencePlusNoise]

@[simp, grind =]
theorem interferencePlusNoise_apply {K L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork K L M N) (θ : ∀ l : Fin L, Fin (N l) → ℝ)
    (x : Fin L → ℝ) (w : Fin K → EuclideanSpace ℂ (Fin M)) (k : Fin K) :
    interferencePlusNoise net θ x w k =
      (∑ i ∈ Finset.univ.erase k,
        ‖@inner ℂ _ _ (effectiveChannel net θ x k) (w i)‖ ^ 2) + net.σ ^ 2 := by
  simp [interferencePlusNoise]

/-- Nonnegativity of interference-plus-noise power at user $k$. -/
theorem interferencePlusNoise_nonneg {K L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork K L M N) (θ : ∀ l : Fin L, Fin (N l) → ℝ)
    (x : Fin L → ℝ) (w : Fin K → EuclideanSpace ℂ (Fin M)) (k : Fin K) :
    0 ≤ interferencePlusNoise net θ x w k := by
  rw [interferencePlusNoise_apply]
  exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)

/-- Strict positivity of interference-plus-noise power whenever $\sigma \ne 0$. -/
theorem interferencePlusNoise_pos {K L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork K L M N) (θ : ∀ l : Fin L, Fin (N l) → ℝ)
    (x : Fin L → ℝ) (w : Fin K → EuclideanSpace ℂ (Fin M)) (k : Fin K)
    (hσ : net.σ ≠ 0) :
    0 < interferencePlusNoise net θ x w k := by
  rw [interferencePlusNoise_apply]
  exact add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_pos_of_ne_zero hσ)

/-- Received SINR $\gamma_k$ at user $k$. -/
noncomputable def userSINR {K L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork K L M N) (θ : ∀ l : Fin L, Fin (N l) → ℝ)
    (x : Fin L → ℝ) (w : Fin K → EuclideanSpace ℂ (Fin M)) (k : Fin K) : ℝ :=
  ‖@inner ℂ _ _ (effectiveChannel net θ x k) (w k)‖ ^ 2 /
    interferencePlusNoise net θ x w k

theorem userSINR_def {K L M : ℕ} {N : Fin L → ℕ} :
    (userSINR : RISNetwork K L M N → (∀ l : Fin L, Fin (N l) → ℝ) →
      (Fin L → ℝ) → (Fin K → EuclideanSpace ℂ (Fin M)) → Fin K → ℝ) =
      fun net θ x w k ↦
        ‖@inner ℂ _ _ (effectiveChannel net θ x k) (w k)‖ ^ 2 /
          interferencePlusNoise net θ x w k := by
  ext net θ x w k
  simp [userSINR]

@[simp, grind =]
theorem userSINR_apply {K L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork K L M N) (θ : ∀ l : Fin L, Fin (N l) → ℝ)
    (x : Fin L → ℝ) (w : Fin K → EuclideanSpace ℂ (Fin M)) (k : Fin K) :
    userSINR net θ x w k =
      ‖@inner ℂ _ _ (effectiveChannel net θ x k) (w k)‖ ^ 2 /
        interferencePlusNoise net θ x w k := by
  simp [userSINR]

/-- Nonnegativity of `userSINR` at user $k$. -/
theorem userSINR_nonneg {K L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork K L M N) (θ : ∀ l : Fin L, Fin (N l) → ℝ)
    (x : Fin L → ℝ) (w : Fin K → EuclideanSpace ℂ (Fin M)) (k : Fin K) :
    0 ≤ userSINR net θ x w k :=
  div_nonneg (sq_nonneg _) (interferencePlusNoise_nonneg net θ x w k)

/-- Achievable data rate $B \log_2(1 + \gamma_k)$ of user $k$. -/
noncomputable def userRate {K L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork K L M N) (θ : ∀ l : Fin L, Fin (N l) → ℝ)
    (x : Fin L → ℝ) (w : Fin K → EuclideanSpace ℂ (Fin M)) (k : Fin K) : ℝ :=
  net.B * Real.logb 2 (1 + userSINR net θ x w k)

theorem userRate_def {K L M : ℕ} {N : Fin L → ℕ} :
    (userRate : RISNetwork K L M N → (∀ l : Fin L, Fin (N l) → ℝ) →
      (Fin L → ℝ) → (Fin K → EuclideanSpace ℂ (Fin M)) → Fin K → ℝ) =
      fun net θ x w k ↦ net.B * Real.logb 2 (1 + userSINR net θ x w k) := by
  ext net θ x w k
  simp [userRate]

@[simp, grind =]
theorem userRate_apply {K L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork K L M N) (θ : ∀ l : Fin L, Fin (N l) → ℝ)
    (x : Fin L → ℝ) (w : Fin K → EuclideanSpace ℂ (Fin M)) (k : Fin K) :
    userRate net θ x w k =
      net.B * Real.logb 2 (1 + userSINR net θ x w k) := by
  simp [userRate]

/-- Nonnegativity of `userRate` when $B \ge 0$. -/
theorem userRate_nonneg {K L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork K L M N) (θ : ∀ l : Fin L, Fin (N l) → ℝ)
    (x : Fin L → ℝ) (w : Fin K → EuclideanSpace ℂ (Fin M)) (k : Fin K)
    (hB : 0 ≤ net.B) :
    0 ≤ userRate net θ x w k := by
  rw [userRate_apply]
  refine mul_nonneg hB (Real.logb_nonneg (by norm_num) ?_)
  linarith [userSINR_nonneg net θ x w k]

/-- System sum-rate $R_{\mathrm{t}} = B \sum_{k=1}^K \log_2(1 + \gamma_k)$. -/
noncomputable def sumRate {K L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork K L M N) (θ : ∀ l : Fin L, Fin (N l) → ℝ)
    (x : Fin L → ℝ) (w : Fin K → EuclideanSpace ℂ (Fin M)) : ℝ :=
  net.B * ∑ k, Real.logb 2 (1 + userSINR net θ x w k)

theorem sumRate_def {K L M : ℕ} {N : Fin L → ℕ} :
    (sumRate : RISNetwork K L M N → (∀ l : Fin L, Fin (N l) → ℝ) →
      (Fin L → ℝ) → (Fin K → EuclideanSpace ℂ (Fin M)) → ℝ) =
      fun net θ x w ↦ net.B * ∑ k, Real.logb 2 (1 + userSINR net θ x w k) := by
  ext net θ x w
  simp [sumRate]

@[simp, grind =]
theorem sumRate_apply {K L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork K L M N) (θ : ∀ l : Fin L, Fin (N l) → ℝ)
    (x : Fin L → ℝ) (w : Fin K → EuclideanSpace ℂ (Fin M)) :
    sumRate net θ x w =
      net.B * ∑ k, Real.logb 2 (1 + userSINR net θ x w k) := by
  simp [sumRate]

/-- `sumRate` equals the sum of individual `userRate` values across all $K$ users. -/
theorem sumRate_eq_sum_userRate {K L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork K L M N) (θ : ∀ l : Fin L, Fin (N l) → ℝ)
    (x : Fin L → ℝ) (w : Fin K → EuclideanSpace ℂ (Fin M)) :
    sumRate net θ x w = ∑ k, userRate net θ x w k := by
  simp [sumRate_apply, userRate_apply, Finset.mul_sum]

/-! ### Section II-B & II-C: Power Consumption and Multi-User MINLP -/

/-- Total BS beamforming power $\sum_{k=1}^K \|\boldsymbol{w}_k\|_2^2$. -/
noncomputable def totalTransmitPower {K M : ℕ}
    (w : Fin K → EuclideanSpace ℂ (Fin M)) : ℝ :=
  ∑ k, ‖w k‖ ^ 2

theorem totalTransmitPower_def {K M : ℕ} :
    (totalTransmitPower : (Fin K → EuclideanSpace ℂ (Fin M)) → ℝ) =
      fun w ↦ ∑ k, ‖w k‖ ^ 2 := by
  ext w
  simp [totalTransmitPower]

@[simp, grind =]
theorem totalTransmitPower_apply {K M : ℕ}
    (w : Fin K → EuclideanSpace ℂ (Fin M)) :
    totalTransmitPower w = ∑ k, ‖w k‖ ^ 2 := by
  simp [totalTransmitPower]

/-- Hermitian inner-product identity $\sum_{k=1}^K \mathrm{Re}(\boldsymbol{w}_k^H
\boldsymbol{w}_k) = \sum_{k=1}^K \|\boldsymbol{w}_k\|_2^2$. -/
theorem sum_re_inner_self_eq_totalTransmitPower {K M : ℕ}
    (w : Fin K → EuclideanSpace ℂ (Fin M)) :
    (∑ k, RCLike.re (@inner ℂ _ _ (w k) (w k))) = totalTransmitPower w := by
  rw [totalTransmitPower_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_self_eq_norm_sq_to_K]
  norm_cast

/-- Total RIS power consumption $\sum_{l=1}^L x_l N_l P_{\mathrm{R}}$. -/
noncomputable def risPowerConsumption {K L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork K L M N) (x : Fin L → ℝ) : ℝ :=
  ∑ l, x l * (N l : ℝ) * net.P_R

theorem risPowerConsumption_def {K L M : ℕ} {N : Fin L → ℕ} :
    (risPowerConsumption : RISNetwork K L M N → (Fin L → ℝ) → ℝ) =
      fun net x ↦ ∑ l, x l * (N l : ℝ) * net.P_R := by
  ext net x
  simp [risPowerConsumption]

@[simp, grind =]
theorem risPowerConsumption_apply {K L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork K L M N) (x : Fin L → ℝ) :
    risPowerConsumption net x = ∑ l, x l * (N l : ℝ) * net.P_R := by
  simp [risPowerConsumption]

/-- Total system power consumption
$P_{\mathrm{t}} = \mu \sum_{k=1}^K \|\boldsymbol{w}_k\|_2^2 + P_{\mathrm{B}} + \sum_{k=1}^K P_k
+ \sum_{l=1}^L x_l N_l P_{\mathrm{R}}$. -/
noncomputable def totalPower {K L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork K L M N) (w : Fin K → EuclideanSpace ℂ (Fin M))
    (x : Fin L → ℝ) : ℝ :=
  net.μ * totalTransmitPower w + net.P_B + (∑ k, net.P_user k) +
    risPowerConsumption net x

theorem totalPower_def {K L M : ℕ} {N : Fin L → ℕ} :
    (totalPower : RISNetwork K L M N → (Fin K → EuclideanSpace ℂ (Fin M)) →
      (Fin L → ℝ) → ℝ) =
      fun net w x ↦
        net.μ * totalTransmitPower w + net.P_B + (∑ k, net.P_user k) +
          risPowerConsumption net x := by
  ext net w x
  simp [totalPower]

@[simp, grind =]
theorem totalPower_apply {K L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork K L M N) (w : Fin K → EuclideanSpace ℂ (Fin M))
    (x : Fin L → ℝ) :
    totalPower net w x =
      net.μ * totalTransmitPower w + net.P_B + (∑ k, net.P_user k) +
        risPowerConsumption net x := by
  simp [totalPower]

/-- Total system power consumption is strictly positive under nonnegative amplifier and RIS
powers, nonnegative activations, and positive BS-plus-user circuit power. -/
theorem totalPower_pos {K L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork K L M N) (w : Fin K → EuclideanSpace ℂ (Fin M))
    (x : Fin L → ℝ) (hμ : 0 ≤ net.μ)
    (hcircuit : 0 < net.P_B + ∑ k, net.P_user k)
    (hPR : 0 ≤ net.P_R) (hx : ∀ l, 0 ≤ x l) :
    0 < totalPower net w x := by
  rw [totalPower_apply]
  have htx : 0 ≤ net.μ * totalTransmitPower w :=
    mul_nonneg hμ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hris : 0 ≤ risPowerConsumption net x :=
    Finset.sum_nonneg fun l _ ↦
      mul_nonneg (mul_nonneg (hx l) (Nat.cast_nonneg _)) hPR
  linarith

/-- System energy efficiency $R_{\mathrm{t}} / P_{\mathrm{t}}$. -/
noncomputable def energyEfficiency {K L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork K L M N) (θ : ∀ l : Fin L, Fin (N l) → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (x : Fin L → ℝ) : ℝ :=
  sumRate net θ x w / totalPower net w x

theorem energyEfficiency_def {K L M : ℕ} {N : Fin L → ℕ} :
    (energyEfficiency : RISNetwork K L M N → (∀ l : Fin L, Fin (N l) → ℝ) →
      (Fin K → EuclideanSpace ℂ (Fin M)) → (Fin L → ℝ) → ℝ) =
      fun net θ w x ↦ sumRate net θ x w / totalPower net w x := by
  ext net θ w x
  simp [energyEfficiency]

@[simp, grind =]
theorem energyEfficiency_apply {K L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork K L M N) (θ : ∀ l : Fin L, Fin (N l) → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (x : Fin L → ℝ) :
    energyEfficiency net θ w x = sumRate net θ x w / totalPower net w x := by
  simp [energyEfficiency]

/-- Phase shift constraint $\theta_{ln} \in [0, 2\pi]$ for all $l \in \mathcal{L}$ and
$n \in \mathcal{N}_l$. -/
def PhaseInRange {L : ℕ} {N : Fin L → ℕ}
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) : Prop :=
  ∀ l n, θ l n ∈ Set.Icc 0 (2 * Real.pi)

theorem PhaseInRange_def {L : ℕ} {N : Fin L → ℕ} :
    (PhaseInRange : (∀ l : Fin L, Fin (N l) → ℝ) → Prop) =
      fun θ ↦ ∀ l n, θ l n ∈ Set.Icc 0 (2 * Real.pi) := by
  ext θ
  simp [PhaseInRange]

@[simp, grind =]
theorem phaseInRange_iff {L : ℕ} {N : Fin L → ℕ}
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) :
    PhaseInRange θ ↔ ∀ l n, θ l n ∈ Set.Icc 0 (2 * Real.pi) := by
  simp [PhaseInRange]

/-- Array-level equivalence between unit-modulus diagonal reflection entries and phase angles
satisfying `PhaseInRange`. -/
theorem unit_diagonal_iff_exists_phaseInRange {L : ℕ} {N : Fin L → ℕ}
    (z : ∀ l : Fin L, Fin (N l) → ℂ) :
    (∀ l n, ‖z l n‖ = 1) ↔
      ∃ θ : ∀ l : Fin L, Fin (N l) → ℝ,
        PhaseInRange θ ∧ ∀ l n, risPhaseMatrix θ l n n = z l n := by
  constructor
  · intro hz
    choose θ hθ_mem hθ_exp using fun l n ↦
      (norm_eq_one_iff_exists_mem_Icc_two_pi (z l n)).mp (hz l n)
    refine ⟨θ, (phaseInRange_iff θ).mpr hθ_mem, fun l n ↦ ?_⟩
    rw [risPhaseMatrix_diagonal]
    exact hθ_exp l n
  · rintro ⟨θ, _, hθ⟩ l n
    rw [← hθ l n]
    exact norm_risPhaseMatrix_diagonal θ l n

/-- Binary RIS on-off constraint $x_l \in \{0, 1\}$ for all $l \in \mathcal{L}$. -/
def BinaryOnOff {L : ℕ} (x : Fin L → ℝ) : Prop :=
  ∀ l, x l = 0 ∨ x l = 1

theorem BinaryOnOff_def {L : ℕ} :
    (BinaryOnOff : (Fin L → ℝ) → Prop) = fun x ↦ ∀ l, x l = 0 ∨ x l = 1 := by
  ext x
  simp [BinaryOnOff]

@[simp, grind =]
theorem binaryOnOff_iff {L : ℕ} (x : Fin L → ℝ) :
    BinaryOnOff x ↔ ∀ l, x l = 0 ∨ x l = 1 := by
  simp [BinaryOnOff]

/-- Every entry of a binary RIS on-off vector is nonnegative. -/
theorem BinaryOnOff.nonneg {L : ℕ} {x : Fin L → ℝ}
    (hx : BinaryOnOff x) (l : Fin L) : 0 ≤ x l := by
  rcases hx l with h0 | h1 <;> linarith

/-- Every entry of a binary RIS on-off vector is at most $1$. -/
theorem BinaryOnOff.le_one {L : ℕ} {x : Fin L → ℝ}
    (hx : BinaryOnOff x) (l : Fin L) : x l ≤ 1 := by
  rcases hx l with h0 | h1 <;> linarith

/-- Idempotence $x_l^2 = x_l$ for binary RIS on-off indicators $x_l \in \{0, 1\}$. -/
theorem BinaryOnOff.sq_eq_self {L : ℕ} {x : Fin L → ℝ}
    (hx : BinaryOnOff x) (l : Fin L) : x l ^ 2 = x l := by
  rcases hx l with h0 | h1 <;> simp [*]

/-- Feasibility predicate for the multi-user energy efficiency optimization MINLP. -/
def FeasibleMultiUser {K L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork K L M N) (θ : ∀ l : Fin L, Fin (N l) → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (x : Fin L → ℝ) : Prop :=
  (∀ k, net.R_req k ≤ userRate net θ x w k) ∧
    totalTransmitPower w ≤ net.P_max ∧
    PhaseInRange θ ∧
    BinaryOnOff x

theorem FeasibleMultiUser_def {K L M : ℕ} {N : Fin L → ℕ} :
    (FeasibleMultiUser : RISNetwork K L M N → (∀ l : Fin L, Fin (N l) → ℝ) →
      (Fin K → EuclideanSpace ℂ (Fin M)) → (Fin L → ℝ) → Prop) =
      fun net θ w x ↦
        (∀ k, net.R_req k ≤ userRate net θ x w k) ∧
          totalTransmitPower w ≤ net.P_max ∧
          PhaseInRange θ ∧
          BinaryOnOff x := by
  ext net θ w x
  simp [FeasibleMultiUser]

@[simp, grind =]
theorem feasibleMultiUser_iff {K L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork K L M N) (θ : ∀ l : Fin L, Fin (N l) → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (x : Fin L → ℝ) :
    FeasibleMultiUser net θ w x ↔
      (∀ k, net.R_req k ≤ userRate net θ x w k) ∧
        totalTransmitPower w ≤ net.P_max ∧
        PhaseInRange θ ∧
        BinaryOnOff x := by
  simp [FeasibleMultiUser]

/-! ### Section III Intro: Single-User Specialization (`K = 1`) and MRT Reduction -/

/-- For a single user ($K = 1$), multi-user interference vanishes and interference-plus-noise
equals $\sigma^2$. -/
theorem interferencePlusNoise_singleUser {L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork 1 L M N) (θ : ∀ l : Fin L, Fin (N l) → ℝ)
    (x : Fin L → ℝ) (w : Fin 1 → EuclideanSpace ℂ (Fin M)) :
    interferencePlusNoise net θ x w 0 = net.σ ^ 2 := by
  simp [interferencePlusNoise_apply]

/-- For a single user ($K = 1$), received SINR reduces to $|\tilde{\boldsymbol{g}}_1^H
\boldsymbol{w}_1|^2 / \sigma^2$. -/
theorem userSINR_singleUser {L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork 1 L M N) (θ : ∀ l : Fin L, Fin (N l) → ℝ)
    (x : Fin L → ℝ) (w : Fin 1 → EuclideanSpace ℂ (Fin M)) :
    userSINR net θ x w 0 =
      ‖@inner ℂ _ _ (effectiveChannel net θ x 0) (w 0)‖ ^ 2 / net.σ ^ 2 := by
  rw [userSINR_apply, interferencePlusNoise_singleUser]

/-- Single-user effective channel gain
$\|\boldsymbol{g}_1^H + \sum_{l=1}^L x_l \boldsymbol{h}_{1l}^H \boldsymbol{\Theta}_l
\boldsymbol{G}_l\|_2^2$. -/
noncomputable def singleUserChannelGain {L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork 1 L M N) (θ : ∀ l : Fin L, Fin (N l) → ℝ)
    (x : Fin L → ℝ) : ℝ :=
  ‖effectiveChannel net θ x 0‖ ^ 2

theorem singleUserChannelGain_def {L M : ℕ} {N : Fin L → ℕ} :
    (singleUserChannelGain : RISNetwork 1 L M N → (∀ l : Fin L, Fin (N l) → ℝ) →
      (Fin L → ℝ) → ℝ) =
      fun net θ x ↦ ‖effectiveChannel net θ x 0‖ ^ 2 := by
  ext net θ x
  simp [singleUserChannelGain]

@[simp, grind =]
theorem singleUserChannelGain_apply {L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork 1 L M N) (θ : ∀ l : Fin L, Fin (N l) → ℝ)
    (x : Fin L → ℝ) :
    singleUserChannelGain net θ x = ‖effectiveChannel net θ x 0‖ ^ 2 := by
  simp [singleUserChannelGain]

/-- Nonnegativity of `singleUserChannelGain`. -/
theorem singleUserChannelGain_nonneg {L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork 1 L M N) (θ : ∀ l : Fin L, Fin (N l) → ℝ)
    (x : Fin L → ℝ) :
    0 ≤ singleUserChannelGain net θ x :=
  sq_nonneg _

/-- Single-user data rate under scalar transmit power $p_1$ and MRT beamforming. -/
noncomputable def singleUserRate {L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork 1 L M N) (θ : ∀ l : Fin L, Fin (N l) → ℝ)
    (p₁ : ℝ) (x : Fin L → ℝ) : ℝ :=
  net.B * Real.logb 2 (1 + p₁ * singleUserChannelGain net θ x / net.σ ^ 2)

theorem singleUserRate_def {L M : ℕ} {N : Fin L → ℕ} :
    (singleUserRate : RISNetwork 1 L M N → (∀ l : Fin L, Fin (N l) → ℝ) →
      ℝ → (Fin L → ℝ) → ℝ) =
      fun net θ p₁ x ↦
        net.B * Real.logb 2 (1 + p₁ * singleUserChannelGain net θ x / net.σ ^ 2) := by
  ext net θ p₁ x
  simp [singleUserRate]

@[simp, grind =]
theorem singleUserRate_apply {L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork 1 L M N) (θ : ∀ l : Fin L, Fin (N l) → ℝ)
    (p₁ : ℝ) (x : Fin L → ℝ) :
    singleUserRate net θ p₁ x =
      net.B * Real.logb 2 (1 + p₁ * singleUserChannelGain net θ x / net.σ ^ 2) := by
  simp [singleUserRate]

/-- Single-user total power consumption $\mu p_1 + P_1 + P_{\mathrm{B}} + \sum_{l=1}^L x_l N_l
P_{\mathrm{R}}$. -/
noncomputable def singleUserPower {L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork 1 L M N) (p₁ : ℝ) (x : Fin L → ℝ) : ℝ :=
  net.μ * p₁ + net.P_user 0 + net.P_B + risPowerConsumption net x

theorem singleUserPower_def {L M : ℕ} {N : Fin L → ℕ} :
    (singleUserPower : RISNetwork 1 L M N → ℝ → (Fin L → ℝ) → ℝ) =
      fun net p₁ x ↦ net.μ * p₁ + net.P_user 0 + net.P_B + risPowerConsumption net x := by
  ext net p₁ x
  simp [singleUserPower]

@[simp, grind =]
theorem singleUserPower_apply {L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork 1 L M N) (p₁ : ℝ) (x : Fin L → ℝ) :
    singleUserPower net p₁ x =
      net.μ * p₁ + net.P_user 0 + net.P_B + risPowerConsumption net x := by
  simp [singleUserPower]

/-- Single-user energy efficiency under scalar transmit power $p_1$ and MRT beamforming. -/
noncomputable def singleUserEE {L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork 1 L M N) (θ : ∀ l : Fin L, Fin (N l) → ℝ)
    (p₁ : ℝ) (x : Fin L → ℝ) : ℝ :=
  singleUserRate net θ p₁ x / singleUserPower net p₁ x

theorem singleUserEE_def {L M : ℕ} {N : Fin L → ℕ} :
    (singleUserEE : RISNetwork 1 L M N → (∀ l : Fin L, Fin (N l) → ℝ) →
      ℝ → (Fin L → ℝ) → ℝ) =
      fun net θ p₁ x ↦ singleUserRate net θ p₁ x / singleUserPower net p₁ x := by
  ext net θ p₁ x
  simp [singleUserEE]

@[simp, grind =]
theorem singleUserEE_apply {L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork 1 L M N) (θ : ∀ l : Fin L, Fin (N l) → ℝ)
    (p₁ : ℝ) (x : Fin L → ℝ) :
    singleUserEE net θ p₁ x = singleUserRate net θ p₁ x / singleUserPower net p₁ x := by
  simp [singleUserEE]

/-- Feasibility predicate for the single-user scalar-power problem over $(\boldsymbol{\theta},
p_1, \boldsymbol{x})$. -/
def FeasibleSingleUser {L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork 1 L M N) (θ : ∀ l : Fin L, Fin (N l) → ℝ)
    (p₁ : ℝ) (x : Fin L → ℝ) : Prop :=
  net.R_req 0 ≤ singleUserRate net θ p₁ x ∧
    p₁ ∈ Set.Icc 0 net.P_max ∧
    PhaseInRange θ ∧
    BinaryOnOff x

theorem FeasibleSingleUser_def {L M : ℕ} {N : Fin L → ℕ} :
    (FeasibleSingleUser : RISNetwork 1 L M N → (∀ l : Fin L, Fin (N l) → ℝ) →
      ℝ → (Fin L → ℝ) → Prop) =
      fun net θ p₁ x ↦
        net.R_req 0 ≤ singleUserRate net θ p₁ x ∧
          p₁ ∈ Set.Icc 0 net.P_max ∧
          PhaseInRange θ ∧
          BinaryOnOff x := by
  ext net θ p₁ x
  simp [FeasibleSingleUser]

@[simp, grind =]
theorem feasibleSingleUser_iff {L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork 1 L M N) (θ : ∀ l : Fin L, Fin (N l) → ℝ)
    (p₁ : ℝ) (x : Fin L → ℝ) :
    FeasibleSingleUser net θ p₁ x ↔
      net.R_req 0 ≤ singleUserRate net θ p₁ x ∧
        p₁ ∈ Set.Icc 0 net.P_max ∧
        PhaseInRange θ ∧
        BinaryOnOff x := by
  simp [FeasibleSingleUser]

/-- Feasibility predicate for the single-user joint phase and power subproblem at fixed
RIS on-off vector $\boldsymbol{x}$. -/
def FeasibleJointPhasePower {L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork 1 L M N) (x : Fin L → ℝ)
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) (p₁ : ℝ) : Prop :=
  net.R_req 0 ≤ singleUserRate net θ p₁ x ∧
    p₁ ∈ Set.Icc 0 net.P_max ∧
    PhaseInRange θ

theorem FeasibleJointPhasePower_def {L M : ℕ} {N : Fin L → ℕ} :
    (FeasibleJointPhasePower : RISNetwork 1 L M N → (Fin L → ℝ) →
      (∀ l : Fin L, Fin (N l) → ℝ) → ℝ → Prop) =
      fun net x θ p₁ ↦
        net.R_req 0 ≤ singleUserRate net θ p₁ x ∧
          p₁ ∈ Set.Icc 0 net.P_max ∧
          PhaseInRange θ := by
  ext net x θ p₁
  simp [FeasibleJointPhasePower]

@[simp, grind =]
theorem feasibleJointPhasePower_iff {L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork 1 L M N) (x : Fin L → ℝ)
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) (p₁ : ℝ) :
    FeasibleJointPhasePower net x θ p₁ ↔
      net.R_req 0 ≤ singleUserRate net θ p₁ x ∧
        p₁ ∈ Set.Icc 0 net.P_max ∧
        PhaseInRange θ := by
  simp [FeasibleJointPhasePower]

/-- Maximum ratio transmission (MRT) beamforming vector
$\boldsymbol{w}_1 = \sqrt{p_1} \tilde{\boldsymbol{g}}_1 / \|\tilde{\boldsymbol{g}}_1\|_2$. -/
noncomputable def mrtBeamformer {M : ℕ}
    (gEff : EuclideanSpace ℂ (Fin M)) (p₁ : ℝ) : EuclideanSpace ℂ (Fin M) :=
  ((Real.sqrt p₁ / ‖gEff‖ : ℝ) : ℂ) • gEff

theorem mrtBeamformer_def {M : ℕ} :
    (mrtBeamformer : EuclideanSpace ℂ (Fin M) → ℝ → EuclideanSpace ℂ (Fin M)) =
      fun gEff p₁ ↦ ((Real.sqrt p₁ / ‖gEff‖ : ℝ) : ℂ) • gEff := by
  ext gEff p₁ m
  simp [mrtBeamformer]

@[simp, grind =]
theorem mrtBeamformer_apply {M : ℕ}
    (gEff : EuclideanSpace ℂ (Fin M)) (p₁ : ℝ) (m : Fin M) :
    mrtBeamformer gEff p₁ m = ((Real.sqrt p₁ / ‖gEff‖ : ℝ) : ℂ) * gEff m := by
  simp [mrtBeamformer]

/-- At zero scalar transmit power, `mrtBeamformer` vanishes. -/
theorem mrtBeamformer_zero_power {M : ℕ} (gEff : EuclideanSpace ℂ (Fin M)) :
    mrtBeamformer gEff 0 = 0 := by
  simp [mrtBeamformer]

/-- On the zero effective channel vector, `mrtBeamformer` vanishes. -/
theorem mrtBeamformer_zero_channel {M : ℕ} (p₁ : ℝ) :
    mrtBeamformer (0 : EuclideanSpace ℂ (Fin M)) p₁ = 0 := by
  simp [mrtBeamformer]

/-- Squared Euclidean norm of `mrtBeamformer gEff p₁` equals $p_1$ when $p_1 \ge 0$ and
$\tilde{\boldsymbol{g}}_1 \ne 0$. -/
theorem norm_sq_mrtBeamformer {M : ℕ}
    {gEff : EuclideanSpace ℂ (Fin M)} {p₁ : ℝ}
    (hp : 0 ≤ p₁) (hg : gEff ≠ 0) :
    ‖mrtBeamformer gEff p₁‖ ^ 2 = p₁ := by
  have hgnorm : 0 < ‖gEff‖ := norm_pos_iff.mpr hg
  have hdiv : 0 ≤ Real.sqrt p₁ / ‖gEff‖ :=
    div_nonneg (Real.sqrt_nonneg p₁) (le_of_lt hgnorm)
  rw [mrtBeamformer, norm_smul, Complex.norm_real, Real.norm_of_nonneg hdiv,
    div_mul_cancel₀ _ (ne_of_gt hgnorm), Real.sq_sqrt hp]

/-- Squared alignment inner product $|\tilde{\boldsymbol{g}}_1^H \boldsymbol{w}_1|^2 = p_1
\|\tilde{\boldsymbol{g}}_1\|_2^2$ for `mrtBeamformer`. -/
theorem norm_inner_mrtBeamformer_sq {M : ℕ}
    (gEff : EuclideanSpace ℂ (Fin M)) {p₁ : ℝ} (hp : 0 ≤ p₁) :
    ‖@inner ℂ _ _ gEff (mrtBeamformer gEff p₁)‖ ^ 2 = p₁ * ‖gEff‖ ^ 2 := by
  by_cases hg : gEff = 0
  · subst hg
    simp [mrtBeamformer]
  · have hgnorm : 0 < ‖gEff‖ := norm_pos_iff.mpr hg
    have hdiv : 0 ≤ Real.sqrt p₁ / ‖gEff‖ :=
      div_nonneg (Real.sqrt_nonneg p₁) (le_of_lt hgnorm)
    rw [mrtBeamformer, inner_smul_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hdiv, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg gEff)]
    have hcancel : Real.sqrt p₁ / ‖gEff‖ * ‖gEff‖ ^ 2 = Real.sqrt p₁ * ‖gEff‖ := by
      field_simp [ne_of_gt hgnorm]
    rw [hcancel, mul_pow, Real.sq_sqrt hp]

/-- Aligned single-user beamforming vector extending `mrtBeamformer` to the zero-channel
boundary case when `0 < M`. -/
noncomputable def alignedSingleUserBeam {M : ℕ}
    (gEff : EuclideanSpace ℂ (Fin M)) (p₁ : ℝ) : EuclideanSpace ℂ (Fin M) :=
  if gEff ≠ 0 then mrtBeamformer gEff p₁
  else if hM : 0 < M then
    ((Real.sqrt p₁ : ℝ) : ℂ) • EuclideanSpace.single ⟨0, hM⟩ 1
  else 0

theorem alignedSingleUserBeam_def {M : ℕ} :
    (alignedSingleUserBeam : EuclideanSpace ℂ (Fin M) → ℝ →
      EuclideanSpace ℂ (Fin M)) =
      fun gEff p₁ ↦
        if gEff ≠ 0 then mrtBeamformer gEff p₁
        else if hM : 0 < M then
          ((Real.sqrt p₁ : ℝ) : ℂ) • EuclideanSpace.single ⟨0, hM⟩ 1
        else 0 := by
  ext gEff p₁ m
  simp [alignedSingleUserBeam]

@[simp, grind =]
theorem alignedSingleUserBeam_apply {M : ℕ}
    (gEff : EuclideanSpace ℂ (Fin M)) (p₁ : ℝ) (m : Fin M) :
    alignedSingleUserBeam gEff p₁ m =
      (if gEff ≠ 0 then mrtBeamformer gEff p₁
       else if hM : 0 < M then
         ((Real.sqrt p₁ : ℝ) : ℂ) • EuclideanSpace.single ⟨0, hM⟩ 1
       else 0) m := by
  simp [alignedSingleUserBeam]

/-- On any nonzero channel vector, `alignedSingleUserBeam` coincides with `mrtBeamformer`. -/
theorem alignedSingleUserBeam_of_ne_zero {M : ℕ}
    {gEff : EuclideanSpace ℂ (Fin M)} (hg : gEff ≠ 0) (p₁ : ℝ) :
    alignedSingleUserBeam gEff p₁ = mrtBeamformer gEff p₁ := by
  simp [alignedSingleUserBeam, hg]

/-- Squared Euclidean norm of `alignedSingleUserBeam gEff p₁` equals $p_1$ whenever
$\tilde{\boldsymbol{g}}_1 \ne 0$, $p_1 = 0$, or $M > 0$. -/
theorem norm_sq_alignedSingleUserBeam {M : ℕ}
    (gEff : EuclideanSpace ℂ (Fin M)) {p₁ : ℝ} (hp : 0 ≤ p₁)
    (hdom : gEff ≠ 0 ∨ p₁ = 0 ∨ 0 < M) :
    ‖alignedSingleUserBeam gEff p₁‖ ^ 2 = p₁ := by
  by_cases hg : gEff ≠ 0
  · rw [alignedSingleUserBeam_of_ne_zero hg, norm_sq_mrtBeamformer hp hg]
  · push Not at hg
    rcases hdom with hne | rfl | hM
    · exact absurd hg hne
    · simp [alignedSingleUserBeam, hg]
    · simp [alignedSingleUserBeam, hg, hM, norm_smul, PiLp.norm_single, Real.sq_sqrt hp]

/-- Squared inner product $|\tilde{\boldsymbol{g}}_1^H \boldsymbol{w}_1|^2 = p_1
\|\tilde{\boldsymbol{g}}_1\|_2^2$ for `alignedSingleUserBeam`. -/
theorem norm_inner_alignedSingleUserBeam_sq {M : ℕ}
    (gEff : EuclideanSpace ℂ (Fin M)) {p₁ : ℝ} (hp : 0 ≤ p₁) :
    ‖@inner ℂ _ _ gEff (alignedSingleUserBeam gEff p₁)‖ ^ 2 = p₁ * ‖gEff‖ ^ 2 := by
  by_cases hg : gEff ≠ 0
  · rw [alignedSingleUserBeam_of_ne_zero hg, norm_inner_mrtBeamformer_sq gEff hp]
  · push Not at hg
    subst hg
    simp

/-- Cauchy-Schwarz upper bound showing that MRT beamforming maximizes single-user data rate at
any transmit power $\|\boldsymbol{w}_1\|_2^2$. -/
theorem userRate_singleUser_le_singleUserRate {L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork 1 L M N) (θ : ∀ l : Fin L, Fin (N l) → ℝ)
    (x : Fin L → ℝ) (w : Fin 1 → EuclideanSpace ℂ (Fin M))
    (hB : 0 ≤ net.B) :
    userRate net θ x w 0 ≤ singleUserRate net θ (‖w 0‖ ^ 2) x := by
  rw [userRate_apply, singleUserRate_apply, userSINR_singleUser, singleUserChannelGain_apply]
  refine mul_le_mul_of_nonneg_left ?_ hB
  have hcs :
      ‖@inner ℂ _ _ (effectiveChannel net θ x 0) (w 0)‖ ^ 2 ≤
        ‖w 0‖ ^ 2 * ‖effectiveChannel net θ x 0‖ ^ 2 := by
    calc
      ‖@inner ℂ _ _ (effectiveChannel net θ x 0) (w 0)‖ ^ 2
          ≤ (‖effectiveChannel net θ x 0‖ * ‖w 0‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
      _ = ‖w 0‖ ^ 2 * ‖effectiveChannel net θ x 0‖ ^ 2 := by ring
  have hsinr :
      ‖@inner ℂ _ _ (effectiveChannel net θ x 0) (w 0)‖ ^ 2 / net.σ ^ 2 ≤
        ‖w 0‖ ^ 2 * ‖effectiveChannel net θ x 0‖ ^ 2 / net.σ ^ 2 :=
    div_le_div_of_nonneg_right hcs (sq_nonneg _)
  have hpos :
      0 < 1 + ‖@inner ℂ _ _ (effectiveChannel net θ x 0) (w 0)‖ ^ 2 / net.σ ^ 2 := by
    positivity
  exact Real.logb_le_logb_of_le (by norm_num) hpos (by linarith)

/-- MRT upper bound on single-user energy efficiency: for any beamformer $\boldsymbol{w}_1$,
`energyEfficiency` is bounded above by `singleUserEE` at scalar power $\|\boldsymbol{w}_1\|_2^2$. -/
theorem energyEfficiency_singleUser_le_singleUserEE {L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork 1 L M N) (θ : ∀ l : Fin L, Fin (N l) → ℝ)
    (x : Fin L → ℝ) (w : Fin 1 → EuclideanSpace ℂ (Fin M))
    (hB : 0 ≤ net.B) (hP : 0 < singleUserPower net (‖w 0‖ ^ 2) x) :
    energyEfficiency net θ w x ≤ singleUserEE net θ (‖w 0‖ ^ 2) x := by
  have hsum : sumRate net θ x w = userRate net θ x w 0 := by
    rw [sumRate_eq_sum_userRate]
    simp
  have hpow : totalPower net w x = singleUserPower net (‖w 0‖ ^ 2) x := by
    simp [totalPower_apply, totalTransmitPower_apply, singleUserPower_apply]
    ring
  rw [energyEfficiency_apply, singleUserEE_apply, hsum, hpow]
  exact div_le_div_of_nonneg_right
    (userRate_singleUser_le_singleUserRate net θ x w hB) (le_of_lt hP)

/-- Every feasible vector-beamforming configuration for $K = 1$ induces a feasible scalar-power
configuration at $p_1 = \|\boldsymbol{w}_1\|_2^2$. -/
theorem feasibleMultiUser_singleUser_imp_feasibleSingleUser {L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork 1 L M N) (θ : ∀ l : Fin L, Fin (N l) → ℝ)
    (w : Fin 1 → EuclideanSpace ℂ (Fin M)) (x : Fin L → ℝ)
    (hB : 0 ≤ net.B) (hfeas : FeasibleMultiUser net θ w x) :
    FeasibleSingleUser net θ (‖w 0‖ ^ 2) x := by
  rcases hfeas with ⟨hrate, hpow, hθ, hx⟩
  refine ⟨?_, ⟨sq_nonneg _, ?_⟩, hθ, hx⟩
  · exact le_trans (hrate 0) (userRate_singleUser_le_singleUserRate net θ x w hB)
  · simpa [totalTransmitPower_apply] using hpow

/-- Conversely, any feasible scalar-power configuration $(\boldsymbol{\theta}, p_1, \boldsymbol{x})$
is achieved by aligned MRT beamforming with identical energy efficiency. -/
theorem mrtBeamformer_achieves_singleUserEE {L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork 1 L M N) (θ : ∀ l : Fin L, Fin (N l) → ℝ)
    (p₁ : ℝ) (x : Fin L → ℝ)
    (hfeas : FeasibleSingleUser net θ p₁ x)
    (hdom : effectiveChannel net θ x 0 ≠ 0 ∨ p₁ = 0 ∨ 0 < M) :
    ∃ w : Fin 1 → EuclideanSpace ℂ (Fin M),
      FeasibleMultiUser net θ w x ∧
      energyEfficiency net θ w x = singleUserEE net θ p₁ x := by
  rcases hfeas with ⟨hrate, ⟨hp0, hpmax⟩, hθ, hx⟩
  let gEff := effectiveChannel net θ x 0
  have hnormsq : ‖alignedSingleUserBeam gEff p₁‖ ^ 2 = p₁ :=
    norm_sq_alignedSingleUserBeam gEff hp0 hdom
  have hsinr :
      userSINR net θ x (fun _ ↦ alignedSingleUserBeam gEff p₁) 0 =
        p₁ * singleUserChannelGain net θ x / net.σ ^ 2 := by
    rw [userSINR_singleUser, singleUserChannelGain_apply]
    change ‖@inner ℂ _ _ gEff (alignedSingleUserBeam gEff p₁)‖ ^ 2 / net.σ ^ 2 =
      p₁ * ‖gEff‖ ^ 2 / net.σ ^ 2
    rw [norm_inner_alignedSingleUserBeam_sq gEff hp0]
  have hurate :
      userRate net θ x (fun _ ↦ alignedSingleUserBeam gEff p₁) 0 =
        singleUserRate net θ p₁ x := by
    rw [userRate_apply, singleUserRate_apply, hsinr]
  refine ⟨fun _ ↦ alignedSingleUserBeam gEff p₁, ?_, ?_⟩
  · refine ⟨fun k ↦ ?_, ?_, hθ, hx⟩
    · fin_cases k
      have hk0 : (⟨0, Nat.zero_lt_one⟩ : Fin 1) = 0 := rfl
      rw [hk0, hurate]
      exact hrate
    · simpa [totalTransmitPower_apply, hnormsq] using hpmax
  · have hsum :
        sumRate net θ x (fun _ ↦ alignedSingleUserBeam gEff p₁) =
          singleUserRate net θ p₁ x := by
      rw [sumRate_eq_sum_userRate]
      simpa using hurate
    have hpow :
        totalPower net (fun _ ↦ alignedSingleUserBeam gEff p₁) x =
          singleUserPower net p₁ x := by
      simp [totalPower_apply, totalTransmitPower_apply, singleUserPower_apply, hnormsq]
      ring
    rw [energyEfficiency_apply, singleUserEE_apply, hsum, hpow]

/-- Exact global optimality equivalence between the single-user vector-beamforming problem and
the scalar-power MRT problem when $M > 0$. -/
theorem isMaxOn_singleUser_mrt_iff {L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork 1 L M N) (hM : 0 < M) (hB : 0 ≤ net.B)
    (hP : ∀ p₁ ∈ Set.Icc 0 net.P_max, ∀ x, BinaryOnOff x → 0 < singleUserPower net p₁ x)
    (θStar : ∀ l : Fin L, Fin (N l) → ℝ) (pStar : ℝ) (xStar : Fin L → ℝ)
    (hfeas : FeasibleSingleUser net θStar pStar xStar) :
    IsMaxOn (fun q : (∀ l : Fin L, Fin (N l) → ℝ) × ℝ × (Fin L → ℝ) ↦
        singleUserEE net q.1 q.2.1 q.2.2)
      {q | FeasibleSingleUser net q.1 q.2.1 q.2.2} (θStar, pStar, xStar) ↔
      ∃ wStar : Fin 1 → EuclideanSpace ℂ (Fin M),
        FeasibleMultiUser net θStar wStar xStar ∧
        energyEfficiency net θStar wStar xStar = singleUserEE net θStar pStar xStar ∧
        IsMaxOn (fun q : (∀ l : Fin L, Fin (N l) → ℝ) ×
            (Fin 1 → EuclideanSpace ℂ (Fin M)) × (Fin L → ℝ) ↦
            energyEfficiency net q.1 q.2.1 q.2.2)
          {q | FeasibleMultiUser net q.1 q.2.1 q.2.2} (θStar, wStar, xStar) := by
  constructor
  · intro hmax
    obtain ⟨wStar, hw_feas, hw_eq⟩ :=
      mrtBeamformer_achieves_singleUserEE net θStar pStar xStar hfeas (Or.inr (Or.inr hM))
    refine ⟨wStar, hw_feas, hw_eq, ?_⟩
    rintro ⟨θ, w, x⟩ hq
    have hsq : FeasibleSingleUser net θ (‖w 0‖ ^ 2) x :=
      feasibleMultiUser_singleUser_imp_feasibleSingleUser net θ w x hB hq
    have hpos : 0 < singleUserPower net (‖w 0‖ ^ 2) x := hP _ hsq.2.1 x hsq.2.2.2
    exact (energyEfficiency_singleUser_le_singleUserEE net θ x w hB hpos).trans
      ((@hmax (θ, ‖w 0‖ ^ 2, x) hsq).trans_eq hw_eq.symm)
  · rintro ⟨wStar, _, hw_eq, hmax⟩ ⟨θ, p₁, x⟩ hq
    obtain ⟨w, hw_feas, hw_val⟩ :=
      mrtBeamformer_achieves_singleUserEE net θ p₁ x hq (Or.inr (Or.inr hM))
    exact hw_val.symm.le.trans ((@hmax (θ, w, x) hw_feas).trans_eq hw_eq)

/-- Two-stage decoupling theorem for the single-user joint phase and power optimization
subproblem at fixed RIS on-off vector $\boldsymbol{x}$: if $\boldsymbol{\theta}^\star \in
[0, 2\pi]^Q$ maximizes the effective channel gain over $[0, 2\pi]^Q$ and $p_1^\star$ maximizes
the single-user energy efficiency at $\boldsymbol{\theta}^\star$, then
$(\boldsymbol{\theta}^\star, p_1^\star)$ is globally optimal for the joint problem. -/
theorem isMaxOn_singleUserEE_of_two_stage {L M : ℕ} {N : Fin L → ℕ}
    (net : RISNetwork 1 L M N) (x : Fin L → ℝ)
    (θStar : ∀ l : Fin L, Fin (N l) → ℝ) (pStar : ℝ)
    (hB : 0 ≤ net.B)
    (hP : ∀ p₁ ∈ Set.Icc 0 net.P_max, 0 < singleUserPower net p₁ x)
    (hθStar : PhaseInRange θStar)
    (hθ : IsMaxOn (fun θ ↦ singleUserChannelGain net θ x)
      {θ | PhaseInRange θ} θStar)
    (hp : IsMaxOn (fun p₁ ↦ singleUserEE net θStar p₁ x)
      {p₁ | FeasibleJointPhasePower net x θStar p₁} pStar) :
    IsMaxOn (fun q : (∀ l : Fin L, Fin (N l) → ℝ) × ℝ ↦
        singleUserEE net q.1 q.2 x)
      {q | FeasibleJointPhasePower net x q.1 q.2} (θStar, pStar) := by
  rintro ⟨θ, p₁⟩ hq
  rcases hq with ⟨hq_rate, hq_pow, hq_phase⟩
  have hgain : singleUserChannelGain net θ x ≤ singleUserChannelGain net θStar x :=
    hθ hq_phase
  have hsinr_le :
      p₁ * singleUserChannelGain net θ x / net.σ ^ 2 ≤
        p₁ * singleUserChannelGain net θStar x / net.σ ^ 2 := by
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    exact mul_le_mul_of_nonneg_left hgain hq_pow.1
  have hpos :
      0 < 1 + p₁ * singleUserChannelGain net θ x / net.σ ^ 2 := by
    have hnonneg : 0 ≤ p₁ * singleUserChannelGain net θ x / net.σ ^ 2 :=
      div_nonneg
        (mul_nonneg hq_pow.1 (singleUserChannelGain_nonneg net θ x))
        (sq_nonneg _)
    linarith
  have hrate_le : singleUserRate net θ p₁ x ≤ singleUserRate net θStar p₁ x := by
    rw [singleUserRate_apply, singleUserRate_apply]
    exact mul_le_mul_of_nonneg_left
      (Real.logb_le_logb_of_le (by norm_num) hpos (by linarith)) hB
  have hp_feas : p₁ ∈ {p | FeasibleJointPhasePower net x θStar p} :=
    ⟨le_trans hq_rate hrate_le, hq_pow, hθStar⟩
  have hee_le : singleUserEE net θ p₁ x ≤ singleUserEE net θStar p₁ x := by
    rw [singleUserEE_apply, singleUserEE_apply]
    exact div_le_div_of_nonneg_right hrate_le (le_of_lt (hP p₁ hq_pow))
  exact le_trans hee_le (hp hp_feas)

/-! ### Intended-Domain Non-Vacuity Witness -/

private noncomputable def witnessNetwork : RISNetwork 2 2 2 (fun _ ↦ 2) where
  g k := EuclideanSpace.single k 1
  G _ := 1
  h k _ := EuclideanSpace.single k 1
  B := 1
  σ := 1
  ν := 1
  P_B := 1
  P_user _ := 1
  P_R := 1
  R_req _ := 1
  P_max := 10

private noncomputable def witnessBeam : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
  fun k ↦ EuclideanSpace.single k 1

private theorem witness_userRate_ge_one (k : Fin 2) :
    1 ≤ userRate witnessNetwork (fun _ _ ↦ 0) (fun _ ↦ 1) witnessBeam k := by
  have hphase : risPhaseMatrix (fun (_ : Fin 2) (_ : Fin 2) ↦ (0 : ℝ)) = fun _ ↦ 1 := by
    ext l i j
    simp [risPhaseMatrix_apply, Matrix.one_apply]
  have heff :
      effectiveChannel witnessNetwork (fun _ _ ↦ 0) (fun _ ↦ 1) k =
        (3 : ℂ) • EuclideanSpace.single k 1 := by
    ext m
    fin_cases k <;> fin_cases m <;>
      simp [effectiveChannel_apply, cascadedRISChannel_apply, witnessNetwork, hphase,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      norm_num
  have hself :
      @inner ℂ _ _ (effectiveChannel witnessNetwork (fun _ _ ↦ 0) (fun _ ↦ 1) k)
        (witnessBeam k) = 3 := by
    rw [heff]
    simp [witnessBeam, inner_smul_left, map_ofNat]
  have hinterf :
      interferencePlusNoise witnessNetwork (fun _ _ ↦ 0) (fun _ ↦ 1) witnessBeam k = 1 := by
    rw [interferencePlusNoise_apply, heff]
    fin_cases k <;>
      simp [witnessBeam, Fin.sum_univ_two, witnessNetwork, inner_smul_left,
        EuclideanSpace.inner_single_left]
  have hsinr :
      userSINR witnessNetwork (fun _ _ ↦ 0) (fun _ ↦ 1) witnessBeam k = 9 := by
    rw [userSINR_apply, hself, hinterf]
    norm_num
  rw [userRate_apply, hsinr]
  simp only [witnessNetwork, one_mul]
  have hlog : Real.logb 2 2 ≤ Real.logb 2 (1 + 9) :=
    Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
  rw [Real.logb_self_eq_one (by norm_num)] at hlog
  exact hlog

/-- Non-vacuity of the multi-user multi-RIS energy efficiency formulation on a concrete
non-degenerate instance ($K = 2, L = 2, M = 2, N_1 = N_2 = 2$) with both RISs active. -/
theorem exists_feasibleMultiUser_pos_energyEfficiency :
    ∃ (net : RISNetwork 2 2 2 (fun _ ↦ 2))
      (θ : Fin 2 → Fin 2 → ℝ)
      (w : Fin 2 → EuclideanSpace ℂ (Fin 2))
      (x : Fin 2 → ℝ),
      FeasibleMultiUser net θ w x ∧ 0 < energyEfficiency net θ w x := by
  refine ⟨witnessNetwork, fun _ _ ↦ 0, witnessBeam, fun _ ↦ 1, ?_, ?_⟩
  · refine ⟨fun k ↦ witness_userRate_ge_one k, ?_, ?_, ?_⟩
    · simp [totalTransmitPower_apply, witnessBeam, PiLp.norm_single, witnessNetwork]
      norm_num
    · intro _ _
      exact ⟨le_rfl, mul_nonneg (by norm_num) Real.pi_nonneg⟩
    · intro _
      exact Or.inr rfl
  · have hpow : 0 < totalPower witnessNetwork witnessBeam (fun _ ↦ 1) := by
      refine totalPower_pos witnessNetwork witnessBeam (fun _ ↦ 1) ?_ ?_ ?_ ?_
      · simp [witnessNetwork]
      · simp [witnessNetwork]
        norm_num
      · simp [witnessNetwork]
      · intro _
        norm_num
    have hsum : 0 < sumRate witnessNetwork (fun _ _ ↦ 0) (fun _ ↦ 1) witnessBeam := by
      rw [sumRate_eq_sum_userRate]
      refine Finset.sum_pos (fun k _ ↦ ?_) Finset.univ_nonempty
      linarith [witness_userRate_ge_one k]
    exact div_pos hsum hpow

end Papers.arxiv_2005_00269

end
