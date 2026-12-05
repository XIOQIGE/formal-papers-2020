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

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2005_00269.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Topology.ClusterPt
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Single-User RIS Phase Optimization via Successive Convex Approximation

This module formalizes Subsection III-A-1 (First Stage: Phase-Shift Reformulation, SCA Surrogate,
Closed-Form Phase Alignment, Iterative SCA Method, and KKT Convergence) of Yang et al.,
*Energy-Efficient Wireless Communications with Distributed Reconfigurable Intelligent Surfaces*
(`arXiv:2005.00269v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations
- `Papers.arxiv_2005_00269.RISIndex`, `cascadedMatrix`, `unitPhaseVec`, `stackedConjPhaseVec`,
  `stackedCascadedMatrix`, `phaseChannelVec`, `phaseChannelGain`, `UnitModulusVec`,
  `RelaxedModulusVec`: stacked unit-modulus phase-shift reformulation and relaxed convex domain.
- `Papers.arxiv_2005_00269.singleUserChannelGain_eq_phaseChannelGain`,
  `phaseAnglesFromConjVec`, `isMaxOn_singleUserChannelGain_iff_phaseChannelGain`,
  `isMaxOn_singleUserChannelGain_phaseAnglesFromConjVec`: exact objective and global-optimality
  equivalence between phase-angle maximization on $[0, 2\pi]^Q$ and unit-modulus maximization.
- `Papers.arxiv_2005_00269.scaPhaseSurrogate`, `convex_relaxedModulusVec`,
  `concaveOn_scaPhaseSurrogate`, `localPhaseField`, `scaPhaseStep`,
  `lemma1_isMaxOn_scaPhaseSurrogate`, `lemma1_eq_scaPhaseStep_iff`: first-order affine Taylor
  surrogate, convex relaxed program, repaired four-quadrant phase alignment, and sharp uniqueness.
- `Papers.arxiv_2005_00269.paperTwoQuadAngle`, `paperLiteralPhaseStep`,
  `errata_lemma1_literal_not_isMaxOn`, `errata_lemma2_literal_not_monotone`,
  `errata_alg1_literal_not_convergent`: literal negative-exponent two-quadrant formula and
  single-user counterexamples under positive system parameters.
- `Papers.arxiv_2005_00269.scaPhaseSeq`, `HasPhaseLICQ`, `IsPhaseKKTPoint`,
  `phaseOptNLP_hasLICQ`, `phaseChannelGain_scaPhaseStep_sub`, `lemma2_sca_monotonicity_and_kkt`,
  `exists_scaPhaseSeq_strict_gain_and_isolated_kkt_L2_M2`: iterative SCA ascent, LICQ, cluster
  KKT stationarity, isolated-limit convergence, and multi-RIS non-vacuity witness.

## Source correspondence
- Subsection III-A-1 (`RIS_EE_version3.tex:381–486`): Eqs. (11)–(15), Lemma 1, Algorithm 1, and
  Lemma 2.
-/

public section
namespace Papers.arxiv_2005_00269
open Filter Matrix Set Topology
/-! ### Part 1: Stacked Phase-Shift Reformulation and First-Order Taylor Surrogate -/
/-- Stacked index type $\mathcal{Q} = \bigsqcup_{l=1}^L \mathcal{N}_l$ of cardinality $\sum N_l$. -/
abbrev RISIndex (L : ℕ) (N : Fin L → ℕ) : Type := Σ l : Fin L, Fin (N l)
theorem RISIndex_def (L : ℕ) (N : Fin L → ℕ) : RISIndex L N = (Σ l : Fin L, Fin (N l)) := by rfl
/-- Total number of RIS reflecting elements $|\mathcal{Q}| = \sum_{l=1}^L N_l$. -/
theorem card_risIndex (L : ℕ) (N : Fin L → ℕ) :
    Fintype.card (RISIndex L N) = ∑ l : Fin L, N l := by simp [RISIndex]
section Reformulation
variable {L M : ℕ} {N : Fin L → ℕ}
/-- Per-RIS cascaded matrix $\mathrm{diag}(\boldsymbol{h}_{1l}^H) \boldsymbol{G}_l$. -/
noncomputable def cascadedMatrix (net : RISNetwork 1 L M N) (l : Fin L) :
    Matrix (Fin (N l)) (Fin M) ℂ := Matrix.diagonal (fun n ↦ star ((net.h 0 l).ofLp n)) * net.G l
theorem cascadedMatrix_def : (@cascadedMatrix L M N) =
    fun net l ↦ Matrix.diagonal (fun n ↦ star ((net.h 0 l).ofLp n)) * net.G l := by rfl
@[simp, grind =] theorem cascadedMatrix_apply (net : RISNetwork 1 L M N) (l : Fin L)
    (n : Fin (N l)) (m : Fin M) :
    cascadedMatrix net l n m = star ((net.h 0 l).ofLp n) * net.G l n m := by
  simp [cascadedMatrix, Matrix.diagonal_mul]
/-- Per-RIS unit-modulus phase shift vector $[e^{j\theta_{l1}}, \dots, e^{j\theta_{lN_l}}]^T$. -/
noncomputable def unitPhaseVec (θ : ∀ l : Fin L, Fin (N l) → ℝ) (l : Fin L) : Fin (N l) → ℂ :=
  fun n ↦ Complex.exp (Complex.I * (θ l n : ℂ))
theorem unitPhaseVec_def :
    (@unitPhaseVec L N) = fun θ l n ↦ Complex.exp (Complex.I * (θ l n : ℂ)) := by rfl
@[simp, grind =] theorem unitPhaseVec_apply (θ : ∀ l : Fin L, Fin (N l) → ℝ) (l : Fin L)
    (n : Fin (N l)) : unitPhaseVec θ l n = Complex.exp (Complex.I * (θ l n : ℂ)) := by rfl
/-- Bilinear factorization $\boldsymbol{h}_{1l}^H \boldsymbol{\Theta}_l \boldsymbol{G}_l
\boldsymbol{u} = \boldsymbol{\theta}_l^T \boldsymbol{U}_{1l} \boldsymbol{u}$. -/
theorem star_h_dotProduct_risPhaseMatrix_mulVec (net : RISNetwork 1 L M N)
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) (l : Fin L) (u : Fin M → ℂ) :
    star (net.h 0 l).ofLp ⬝ᵥ (risPhaseMatrix θ l *ᵥ (net.G l *ᵥ u)) =
      unitPhaseVec θ l ⬝ᵥ (cascadedMatrix net l *ᵥ u) := by
  rw [risPhaseMatrix_def, cascadedMatrix_def]; dsimp only; rw [← Matrix.mulVec_mulVec]
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, unitPhaseVec_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Stacked conjugate phase vector $[\boldsymbol{\theta}_1^*; \dots; \boldsymbol{\theta}_L^*]$. -/
noncomputable def stackedConjPhaseVec (θ : ∀ l : Fin L, Fin (N l) → ℝ) :
    EuclideanSpace ℂ (RISIndex L N) :=
  WithLp.toLp 2 fun q ↦ Complex.exp (-Complex.I * (θ q.1 q.2 : ℂ))
theorem stackedConjPhaseVec_def : (@stackedConjPhaseVec L N) =
    fun θ ↦ WithLp.toLp 2 fun q ↦ Complex.exp (-Complex.I * (θ q.1 q.2 : ℂ)) := by rfl
@[simp, grind =] theorem stackedConjPhaseVec_apply (θ : ∀ l : Fin L, Fin (N l) → ℝ)
    (q : RISIndex L N) :
    (stackedConjPhaseVec θ).ofLp q = Complex.exp (-Complex.I * (θ q.1 q.2 : ℂ)) := by rfl
/-- Stacked active cascaded matrix $[x_1 \boldsymbol{U}_{11}; \dots; x_L \boldsymbol{U}_{1L}]$. -/
noncomputable def stackedCascadedMatrix (net : RISNetwork 1 L M N) (x : Fin L → ℝ) :
    Matrix (RISIndex L N) (Fin M) ℂ := fun q m ↦ (x q.1 : ℂ) * cascadedMatrix net q.1 q.2 m
theorem stackedCascadedMatrix_def : (@stackedCascadedMatrix L M N) =
    fun net x q m ↦ (x q.1 : ℂ) * cascadedMatrix net q.1 q.2 m := by rfl
@[simp, grind =] theorem stackedCascadedMatrix_apply (net : RISNetwork 1 L M N) (x : Fin L → ℝ)
    (q : RISIndex L N) (m : Fin M) :
    stackedCascadedMatrix net x q m = (x q.1 : ℂ) * cascadedMatrix net q.1 q.2 m := by rfl
end Reformulation
section AbstractPhaseModel
variable {M : ℕ} {ι : Type*} [Fintype ι] (g₁ : EuclideanSpace ℂ (Fin M)) (U₁ : Matrix ι (Fin M) ℂ)
/-- Combined BS-to-user channel vector $\boldsymbol{g}_1 + \boldsymbol{U}_1^H \boldsymbol{v}$. -/
noncomputable def phaseChannelVec (v : EuclideanSpace ℂ ι) : EuclideanSpace ℂ (Fin M) :=
  g₁ + WithLp.toLp 2 (U₁ᴴ *ᵥ v.ofLp)
theorem phaseChannelVec_def :
    (@phaseChannelVec M ι _) = fun g₁ U₁ v ↦ g₁ + WithLp.toLp 2 (U₁ᴴ *ᵥ v.ofLp) := by rfl
@[simp, grind =] theorem phaseChannelVec_apply (v : EuclideanSpace ℂ ι) (m : Fin M) :
    (phaseChannelVec g₁ U₁ v).ofLp m = g₁.ofLp m + (U₁ᴴ *ᵥ v.ofLp) m := by simp [phaseChannelVec]
/-- Stacked channel gain $\|\boldsymbol{g}_1 + \boldsymbol{U}_1^H \boldsymbol{v}\|_2^2$. -/
noncomputable def phaseChannelGain (v : EuclideanSpace ℂ ι) : ℝ := ‖phaseChannelVec g₁ U₁ v‖ ^ 2
theorem phaseChannelGain_def :
    (@phaseChannelGain M ι _) = fun g₁ U₁ v ↦ ‖phaseChannelVec g₁ U₁ v‖ ^ 2 := by rfl
@[simp, grind =] theorem phaseChannelGain_apply (v : EuclideanSpace ℂ ι) :
    phaseChannelGain g₁ U₁ v = ‖phaseChannelVec g₁ U₁ v‖ ^ 2 := by rfl
end AbstractPhaseModel
/-- Unit-modulus constraint $|v_q| = 1$ for all $q \in \mathcal{Q}$. -/
def UnitModulusVec {ι : Type*} (v : EuclideanSpace ℂ ι) : Prop := ∀ q, ‖v.ofLp q‖ = 1
theorem UnitModulusVec_def {ι : Type*} : (@UnitModulusVec ι) = fun v ↦ ∀ q, ‖v.ofLp q‖ = 1 := by rfl
@[simp, grind =] theorem unitModulusVec_iff {ι : Type*} (v : EuclideanSpace ℂ ι) :
    UnitModulusVec v ↔ ∀ q, ‖v.ofLp q‖ = 1 := by rfl
/-- Convex relaxed unit-modulus constraint $|v_q| \le 1$ for all $q \in \mathcal{Q}$. -/
def RelaxedModulusVec {ι : Type*} (v : EuclideanSpace ℂ ι) : Prop := ∀ q, ‖v.ofLp q‖ ≤ 1
theorem RelaxedModulusVec_def {ι : Type*} :
    (@RelaxedModulusVec ι) = fun v ↦ ∀ q, ‖v.ofLp q‖ ≤ 1 := by rfl
@[simp, grind =] theorem relaxedModulusVec_iff {ι : Type*} (v : EuclideanSpace ℂ ι) :
    RelaxedModulusVec v ↔ ∀ q, ‖v.ofLp q‖ ≤ 1 := by rfl
/-- Every unit-modulus phase vector satisfies the relaxed constraint `RelaxedModulusVec`. -/
theorem UnitModulusVec.relaxedModulusVec {ι : Type*} {v : EuclideanSpace ℂ ι}
    (hv : UnitModulusVec v) : RelaxedModulusVec v := fun q ↦ (hv q).le
/-- Convexity of the relaxed unit-disk product domain `{v | RelaxedModulusVec v}` over `ℝ`. -/
theorem convex_relaxedModulusVec {ι : Type*} :
    Convex ℝ {v : EuclideanSpace ℂ ι | RelaxedModulusVec v} := by
  rintro v₁ hv₁ v₂ hv₂ a b ha hb hab q
  change ‖(a • v₁.ofLp q + b • v₂.ofLp q)‖ ≤ 1
  calc ‖a • v₁.ofLp q + b • v₂.ofLp q‖
      ≤ ‖a • v₁.ofLp q‖ + ‖b • v₂.ofLp q‖ := norm_add_le _ _
    _ = a * ‖v₁.ofLp q‖ + b * ‖v₂.ofLp q‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left (hv₁ q) ha)
        (mul_le_mul_of_nonneg_left (hv₂ q) hb)
    _ = 1 := by linarith
section Equivalence
variable {L M : ℕ} {N : Fin L → ℕ}
/-- Identity between `effectiveChannel net θ x 0` and the stacked representation
`phaseChannelVec (net.g 0) (stackedCascadedMatrix net x) (stackedConjPhaseVec θ)`. -/
theorem effectiveChannel_eq_phaseChannelVec (net : RISNetwork 1 L M N)
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) (x : Fin L → ℝ) : effectiveChannel net θ x 0 =
      phaseChannelVec (net.g 0) (stackedCascadedMatrix net x) (stackedConjPhaseVec θ) := by
  ext m; change effectiveChannel net θ x 0 m = (phaseChannelVec _ _ _).ofLp m
  rw [effectiveChannel_apply, phaseChannelVec_apply]; congr 1
  simp only [cascadedRISChannel_apply, conjTranspose_risPhaseMatrix]
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
    stackedCascadedMatrix_apply, cascadedMatrix_apply, stackedConjPhaseVec_apply, Fintype.sum_sigma,
    Finset.mul_sum, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal, RingHomCompTriple.comp_apply,
    RingHom.id_apply, neg_mul]; ring
/-- Exact equivalence between `singleUserChannelGain` and `phaseChannelGain`. -/
theorem singleUserChannelGain_eq_phaseChannelGain (net : RISNetwork 1 L M N)
    (θ : ∀ l : Fin L, Fin (N l) → ℝ) (x : Fin L → ℝ) : singleUserChannelGain net θ x =
      phaseChannelGain (net.g 0) (stackedCascadedMatrix net x) (stackedConjPhaseVec θ) := by
  rw [singleUserChannelGain_apply, effectiveChannel_eq_phaseChannelVec, phaseChannelGain_apply]
/-- Every stacked conjugate phase vector `stackedConjPhaseVec θ` has unit-modulus entries. -/
theorem unitModulusVec_stackedConjPhaseVec (θ : ∀ l : Fin L, Fin (N l) → ℝ) :
    UnitModulusVec (stackedConjPhaseVec θ) := fun q ↦ by
  rw [stackedConjPhaseVec_apply, show -Complex.I * (θ q.1 q.2 : ℂ) =
    Complex.I * ((-θ q.1 q.2 : ℝ) : ℂ) by push_cast; ring]; exact Complex.norm_exp_I_mul_ofReal _
/-- Recovery of phase angles $\theta_{ln} \in [0, 2\pi]$ from $\boldsymbol{v}^*$. -/
noncomputable def phaseAnglesFromConjVec (v : EuclideanSpace ℂ (RISIndex L N))
    (l : Fin L) (n : Fin (N l)) : ℝ :=
  let a := Complex.arg (star (v.ofLp ⟨l, n⟩)); if 0 ≤ a then a else a + 2 * Real.pi
theorem phaseAnglesFromConjVec_def : (@phaseAnglesFromConjVec L N) = fun v l n ↦
    let a := Complex.arg (star (v.ofLp ⟨l, n⟩)); if 0 ≤ a then a else a + 2 * Real.pi := by rfl
@[simp, grind =] theorem phaseAnglesFromConjVec_apply (v : EuclideanSpace ℂ (RISIndex L N))
    (l : Fin L) (n : Fin (N l)) : phaseAnglesFromConjVec v l n =
      if 0 ≤ Complex.arg (star (v.ofLp ⟨l, n⟩)) then Complex.arg (star (v.ofLp ⟨l, n⟩))
      else Complex.arg (star (v.ofLp ⟨l, n⟩)) + 2 * Real.pi := by rfl
/-- Extracted phase angles `phaseAnglesFromConjVec v` always lie in $[0, 2\pi]$. -/
theorem phaseInRange_phaseAnglesFromConjVec (v : EuclideanSpace ℂ (RISIndex L N)) :
    PhaseInRange (phaseAnglesFromConjVec v) := by
  rw [phaseInRange_iff]; intro l n; rw [phaseAnglesFromConjVec_apply]
  have harg := Complex.arg_mem_Ioc (star (v.ofLp ⟨l, n⟩))
  split_ifs with ha
  · exact ⟨ha, le_trans harg.2 (by linarith [Real.pi_pos])⟩
  · exact ⟨by linarith [harg.1, Real.pi_pos], by linarith⟩
/-- Right-inverse identity `stackedConjPhaseVec (phaseAnglesFromConjVec v) = v` for unit-modulus
vectors `v`. -/
theorem stackedConjPhaseVec_phaseAnglesFromConjVec {v : EuclideanSpace ℂ (RISIndex L N)}
    (hv : UnitModulusVec v) : stackedConjPhaseVec (phaseAnglesFromConjVec v) = v := by
  ext ⟨l, n⟩; change (stackedConjPhaseVec (phaseAnglesFromConjVec v)).ofLp ⟨l, n⟩ = v.ofLp ⟨l, n⟩
  rw [stackedConjPhaseVec_apply, phaseAnglesFromConjVec_apply]; set z := star (v.ofLp ⟨l, n⟩)
  have hmul := Complex.norm_mul_exp_arg_mul_I z
  rw [show ‖z‖ = 1 by simpa [z] using hv ⟨l, n⟩, Complex.ofReal_one, one_mul] at hmul
  have hexp_pos : ∀ t : ℝ, Complex.exp (Complex.I * (t : ℂ)) = z →
      Complex.exp (-Complex.I * (t : ℂ)) = v.ofLp ⟨l, n⟩ := fun t ht ↦ by
    simpa [z, Complex.star_def, ← Complex.exp_conj] using congrArg star ht
  split_ifs with ha
  · exact hexp_pos (Complex.arg z) (by simpa [mul_comm] using hmul)
  · refine hexp_pos (Complex.arg z + 2 * Real.pi) ?_
    rw [show Complex.I * ((Complex.arg z + 2 * Real.pi : ℝ) : ℂ) =
      (Complex.arg z : ℂ) * Complex.I + 2 * (Real.pi : ℂ) * Complex.I by push_cast; ring]
    exact (Complex.exp_periodic _).trans hmul
/-- Global optimality equivalence between maximizing `singleUserChannelGain net · x` over
`{θ | PhaseInRange θ}` and maximizing `phaseChannelGain (net.g 0) (stackedCascadedMatrix net x)`
over `{v | UnitModulusVec v}`. -/
theorem isMaxOn_singleUserChannelGain_iff_phaseChannelGain (net : RISNetwork 1 L M N)
    (x : Fin L → ℝ) (θStar : ∀ l : Fin L, Fin (N l) → ℝ) :
    IsMaxOn (fun θ ↦ singleUserChannelGain net θ x) {θ | PhaseInRange θ} θStar ↔
      IsMaxOn (phaseChannelGain (net.g 0) (stackedCascadedMatrix net x))
        {v | UnitModulusVec v} (stackedConjPhaseVec θStar) := by
  refine ⟨fun hmax v hv ↦ ?_, fun hmax θ _ ↦ ?_⟩
  · have hle := hmax (phaseInRange_phaseAnglesFromConjVec v)
    simpa only [Set.mem_ofPred_eq, singleUserChannelGain_eq_phaseChannelGain,
      stackedConjPhaseVec_phaseAnglesFromConjVec hv] using hle
  · simpa only [Set.mem_ofPred_eq, singleUserChannelGain_eq_phaseChannelGain] using
      hmax (unitModulusVec_stackedConjPhaseVec θ)
/-- Any global maximizer `vStar` of `phaseChannelGain` on `{v | UnitModulusVec v}` yields a
feasible global maximizer `phaseAnglesFromConjVec vStar` of `singleUserChannelGain` on
`{θ | PhaseInRange θ}` with equal channel gain. -/
theorem isMaxOn_singleUserChannelGain_phaseAnglesFromConjVec (net : RISNetwork 1 L M N)
    (x : Fin L → ℝ) {vStar : EuclideanSpace ℂ (RISIndex L N)} (hvStar : UnitModulusVec vStar)
    (hmax : IsMaxOn (phaseChannelGain (net.g 0) (stackedCascadedMatrix net x))
      {v | UnitModulusVec v} vStar) :
    PhaseInRange (phaseAnglesFromConjVec vStar) ∧
      singleUserChannelGain net (phaseAnglesFromConjVec vStar) x =
        phaseChannelGain (net.g 0) (stackedCascadedMatrix net x) vStar ∧
      IsMaxOn (fun θ ↦ singleUserChannelGain net θ x) {θ | PhaseInRange θ}
        (phaseAnglesFromConjVec vStar) := by
  refine ⟨phaseInRange_phaseAnglesFromConjVec vStar, ?_, ?_⟩
  · rw [singleUserChannelGain_eq_phaseChannelGain,
      stackedConjPhaseVec_phaseAnglesFromConjVec hvStar]
  · rw [isMaxOn_singleUserChannelGain_iff_phaseChannelGain,
      stackedConjPhaseVec_phaseAnglesFromConjVec hvStar]
    exact hmax
end Equivalence
section SurrogateAndField
variable {M : ℕ} {ι : Type*} [Fintype ι] (g₁ : EuclideanSpace ℂ (Fin M)) (U₁ : Matrix ι (Fin M) ℂ)
/-- First-order SCA surrogate $2 \mathrm{Re}((\boldsymbol{g}_1 + \boldsymbol{U}_1^H
\boldsymbol{v}^{(n-1)})^H \boldsymbol{U}_1^H \boldsymbol{v}) - \|\boldsymbol{g}_1 +
\boldsymbol{U}_1^H \boldsymbol{v}^{(n-1)}\|_2^2$. -/
noncomputable def scaPhaseSurrogate (vPrev v : EuclideanSpace ℂ ι) : ℝ :=
  2 * Complex.re (@inner ℂ _ _ (phaseChannelVec g₁ U₁ vPrev)
    (WithLp.toLp 2 (U₁ᴴ *ᵥ v.ofLp))) - phaseChannelGain g₁ U₁ vPrev
theorem scaPhaseSurrogate_def : (@scaPhaseSurrogate M ι _) = fun g₁ U₁ vPrev v ↦
    2 * Complex.re (@inner ℂ _ _ (phaseChannelVec g₁ U₁ vPrev)
      (WithLp.toLp 2 (U₁ᴴ *ᵥ v.ofLp))) - phaseChannelGain g₁ U₁ vPrev := by rfl
@[simp, grind =] theorem scaPhaseSurrogate_apply (vPrev v : EuclideanSpace ℂ ι) :
    scaPhaseSurrogate g₁ U₁ vPrev v = 2 * Complex.re (@inner ℂ _ _ (phaseChannelVec g₁ U₁ vPrev)
      (WithLp.toLp 2 (U₁ᴴ *ᵥ v.ofLp))) - phaseChannelGain g₁ U₁ vPrev := by rfl
/-- Exact quadratic expansion relating `phaseChannelGain` to `scaPhaseSurrogate`. -/
theorem phaseChannelGain_eq_scaPhaseSurrogate_add (vPrev v : EuclideanSpace ℂ ι) :
    phaseChannelGain g₁ U₁ v = scaPhaseSurrogate g₁ U₁ vPrev v +
      2 * Complex.re (@inner ℂ _ _ (phaseChannelVec g₁ U₁ vPrev) g₁) +
      ‖WithLp.toLp 2 (U₁ᴴ *ᵥ (v - vPrev).ofLp)‖ ^ 2 := by
  set w₀ := phaseChannelVec g₁ U₁ vPrev; set u : EuclideanSpace ℂ (Fin M) := WithLp.toLp 2
    (U₁ᴴ *ᵥ v.ofLp); set du : EuclideanSpace ℂ (Fin M) := WithLp.toLp 2 (U₁ᴴ *ᵥ (v - vPrev).ofLp)
  have hw : phaseChannelVec g₁ U₁ v = w₀ + du := by
    ext m; simp [phaseChannelVec, w₀, du, Matrix.mulVec_sub]
  have hdu : du = u - (w₀ - g₁) := by ext m; simp [du, u, w₀, phaseChannelVec, Matrix.mulVec_sub]
  have hexp : ‖w₀ + du‖ ^ 2 = ‖w₀‖ ^ 2 + 2 * Complex.re (@inner ℂ _ _ w₀ du) + ‖du‖ ^ 2 := by
    simpa [RCLike.re_to_complex] using norm_add_sq (𝕜 := ℂ) w₀ du
  have hself : Complex.re (@inner ℂ _ _ w₀ w₀) = ‖w₀‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have hinner : Complex.re (@inner ℂ _ _ w₀ du) =
      Complex.re (@inner ℂ _ _ w₀ u) - ‖w₀‖ ^ 2 + Complex.re (@inner ℂ _ _ w₀ g₁) := by
    rw [hdu, inner_sub_right, inner_sub_right]; simp only [Complex.sub_re]; linarith
  rw [phaseChannelGain_apply, hw, hexp, hinner, scaPhaseSurrogate_apply, phaseChannelGain_apply]
  change ‖w₀‖ ^ 2 + 2 * (Complex.re (@inner ℂ _ _ w₀ u) - ‖w₀‖ ^ 2 +
    Complex.re (@inner ℂ _ _ w₀ g₁)) + ‖du‖ ^ 2 = 2 * Complex.re (@inner ℂ _ _ w₀ u) - ‖w₀‖ ^ 2 +
    2 * Complex.re (@inner ℂ _ _ w₀ g₁) + ‖du‖ ^ 2; ring
/-! ### Part 2A: Literal Formula and Disproof Counterexamples -/
/-- Alignment field $\boldsymbol{U}_1 (\boldsymbol{g}_1 + \boldsymbol{U}_1^H \boldsymbol{v})$. -/
noncomputable def localPhaseField (v : EuclideanSpace ℂ ι) : ι → ℂ :=
  U₁ *ᵥ (phaseChannelVec g₁ U₁ v).ofLp
theorem localPhaseField_def :
    (@localPhaseField M ι _) = fun g₁ U₁ v ↦ U₁ *ᵥ (phaseChannelVec g₁ U₁ v).ofLp := by rfl
@[simp, grind =] theorem localPhaseField_apply (v : EuclideanSpace ℂ ι) (q : ι) :
    localPhaseField g₁ U₁ v q = (U₁ *ᵥ (phaseChannelVec g₁ U₁ v).ofLp) q := by rfl
private theorem re_inner_phaseChannelVec_eq_sum (vPrev v : EuclideanSpace ℂ ι) :
    Complex.re (@inner ℂ _ _ (phaseChannelVec g₁ U₁ vPrev) (WithLp.toLp 2 (U₁ᴴ *ᵥ v.ofLp))) =
      ∑ q : ι, Complex.re (star (localPhaseField g₁ U₁ vPrev q) * v.ofLp q) := by
  have hstar : ∀ q : ι, star (localPhaseField g₁ U₁ vPrev q) =
      ∑ m : Fin M, star (U₁ q m) * star ((phaseChannelVec g₁ U₁ vPrev).ofLp m) := fun q ↦ by
    rw [localPhaseField_apply, Matrix.mulVec, dotProduct, Complex.star_def, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp
  have hinner : @inner ℂ _ _ (phaseChannelVec g₁ U₁ vPrev) (WithLp.toLp 2 (U₁ᴴ *ᵥ v.ofLp)) =
      ∑ q : ι, star (localPhaseField g₁ U₁ vPrev q) * v.ofLp q := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    change star (phaseChannelVec g₁ U₁ vPrev).ofLp ⬝ᵥ (U₁ᴴ *ᵥ v.ofLp) = _
    simp only [hstar, Finset.sum_mul, dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply,
      Pi.star_apply, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hinner, Complex.re_sum]
/-- Concavity (in fact ℝ-affinity) of the first-order surrogate `scaPhaseSurrogate` on the convex
relaxed domain `{v | RelaxedModulusVec v}`. -/
theorem concaveOn_scaPhaseSurrogate (vPrev : EuclideanSpace ℂ ι) :
    ConcaveOn ℝ {v : EuclideanSpace ℂ ι | RelaxedModulusVec v} (scaPhaseSurrogate g₁ U₁ vPrev) := by
  refine ⟨convex_relaxedModulusVec, fun v₁ _ v₂ _ a b _ _ hab ↦ ?_⟩
  simp only [smul_eq_mul, scaPhaseSurrogate_apply, re_inner_phaseChannelVec_eq_sum]
  have hlin : (∑ q : ι, Complex.re (star (localPhaseField g₁ U₁ vPrev q) *
        (a • v₁ + b • v₂).ofLp q)) =
      a * (∑ q : ι, Complex.re (star (localPhaseField g₁ U₁ vPrev q) * v₁.ofLp q)) +
        b * (∑ q : ι, Complex.re (star (localPhaseField g₁ U₁ vPrev q) * v₂.ofLp q)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    change Complex.re (star (localPhaseField g₁ U₁ vPrev q) * (a • v₁.ofLp q + b • v₂.ofLp q)) = _
    simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  rw [hlin]
  linarith [show phaseChannelGain g₁ U₁ vPrev = (a + b) * phaseChannelGain g₁ U₁ vPrev by
    rw [hab, one_mul]]
end SurrogateAndField
/-- Two-quadrant inverse-tangent angle $\arctan(\mathrm{Im}(z) / \mathrm{Re}(z))$. -/
noncomputable def paperTwoQuadAngle (z : ℂ) : ℝ := Real.arctan (z.im / z.re)
theorem paperTwoQuadAngle_def : paperTwoQuadAngle = fun z : ℂ ↦ Real.arctan (z.im / z.re) := by rfl
@[simp, grind =] theorem paperTwoQuadAngle_apply (z : ℂ) :
    paperTwoQuadAngle z = Real.arctan (z.im / z.re) := by rfl
/-- Literal negative-exponent two-quadrant update $\exp(-j \arctan(\mathrm{Im} / \mathrm{Re}))$. -/
noncomputable def paperLiteralPhaseStep {M : ℕ} {ι : Type*} [Fintype ι]
    (g₁ : EuclideanSpace ℂ (Fin M)) (U₁ : Matrix ι (Fin M) ℂ) (vPrev : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ ι := WithLp.toLp 2 fun q ↦
  Complex.exp (-Complex.I * (paperTwoQuadAngle (localPhaseField g₁ U₁ vPrev q) : ℂ))
theorem paperLiteralPhaseStep_def {M : ℕ} {ι : Type*} [Fintype ι] :
    (@paperLiteralPhaseStep M ι _) = fun g₁ U₁ vPrev ↦ WithLp.toLp 2 fun q ↦
      Complex.exp (-Complex.I * (paperTwoQuadAngle (localPhaseField g₁ U₁ vPrev q) : ℂ)) := by rfl
@[simp, grind =] theorem paperLiteralPhaseStep_apply {M : ℕ} {ι : Type*} [Fintype ι]
    (g₁ : EuclideanSpace ℂ (Fin M)) (U₁ : Matrix ι (Fin M) ℂ) (vPrev : EuclideanSpace ℂ ι) (q : ι) :
    (paperLiteralPhaseStep g₁ U₁ vPrev).ofLp q =
      Complex.exp (-Complex.I * (paperTwoQuadAngle (localPhaseField g₁ U₁ vPrev q) : ℂ)) := by rfl
private noncomputable def errataNet (g₀ : EuclideanSpace ℂ (Fin 1)) :
    RISNetwork 1 1 1 (fun _ ↦ 1) :=
  { g := fun _ ↦ g₀, G := fun _ ↦ Matrix.of fun _ _ ↦ 1, h := fun _ _ ↦ WithLp.toLp 2 fun _ ↦ 1,
    B := 1, σ := 1, ν := 1, P_B := 1, P_user := fun _ ↦ 1, P_R := 1, R_req := fun _ ↦ 0,
    P_max := 1 }
private def errataOnOff : Fin 1 → ℝ := fun _ ↦ 1
private abbrev ErrataVec := EuclideanSpace ℂ (RISIndex 1 (fun _ ↦ 1))
private noncomputable abbrev errataNet1 := errataNet (WithLp.toLp 2 fun _ ↦ Complex.I)
private noncomputable abbrev errataG1 := errataNet1.g 0
private noncomputable abbrev errataU1 := stackedCascadedMatrix errataNet1 errataOnOff
private noncomputable def errataInit1 : ErrataVec := WithLp.toLp 2 fun _ ↦ 1
private theorem univ_risIndex_one : (Finset.univ : Finset (RISIndex 1 (fun _ ↦ 1))) = {⟨0, 0⟩} := by
  ext ⟨l, n⟩; fin_cases l; fin_cases n; rfl
private theorem errata_witness {P : RISNetwork 1 1 1 (fun _ ↦ 1) → (Fin 1 → ℝ) → ErrataVec → Prop}
    (g₀ : EuclideanSpace ℂ (Fin 1)) (v₀ : ErrataVec) (hv₀ : UnitModulusVec v₀)
    (hP : P (errataNet g₀) errataOnOff v₀) :
    ∃ net x v, 0 < net.B ∧ 0 < net.σ ∧ 0 < net.ν ∧ 0 < net.P_B ∧ 0 < net.P_user 0 ∧ 0 < net.P_R ∧
      0 ≤ net.R_req 0 ∧ 0 < net.P_max ∧ BinaryOnOff x ∧ UnitModulusVec v ∧ P net x v :=
  ⟨errataNet g₀, errataOnOff, v₀, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one,
    zero_lt_one, le_rfl, zero_lt_one, (binaryOnOff_iff _).mpr fun _ ↦ Or.inr rfl, hv₀, hP⟩
private theorem exp_neg_I_arctan_one : Complex.exp (-Complex.I * (Real.arctan 1 : ℂ)) =
    ((Real.sqrt 2 / 2 : ℝ) : ℂ) - ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
  rw [Real.arctan_one, show -Complex.I * ((Real.pi / 4 : ℝ) : ℂ) =
    ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I,
    Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]; push_cast; ring
private theorem errata1_step_eq (q : RISIndex 1 (fun _ ↦ 1)) :
    localPhaseField errataG1 errataU1 errataInit1 q = 1 + Complex.I ∧
      (paperLiteralPhaseStep errataG1 errataU1 errataInit1).ofLp q =
        ((Real.sqrt 2 / 2 : ℝ) : ℂ) - ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
  have hf : localPhaseField errataG1 errataU1 errataInit1 q = 1 + Complex.I := by
    rcases q with ⟨l, n⟩; fin_cases l; fin_cases n
    simp [errataG1, errataU1, errataNet1, localPhaseField_apply, phaseChannelVec_apply,
      stackedCascadedMatrix_apply, cascadedMatrix_apply, errataNet, errataOnOff, errataInit1,
      Matrix.mulVec, dotProduct, univ_risIndex_one, add_comm]
  exact ⟨hf, by rw [paperLiteralPhaseStep_apply, hf, paperTwoQuadAngle_apply,
    show (1 + Complex.I).im / (1 + Complex.I).re = 1 by simp, exp_neg_I_arctan_one]⟩
/-- Disproof of surrogate optimality for `paperLiteralPhaseStep` under positive network
parameters. -/
theorem errata_lemma1_literal_not_isMaxOn :
    ∃ (net : RISNetwork 1 1 1 (fun _ ↦ 1)) (x : Fin 1 → ℝ)
      (v₀ : EuclideanSpace ℂ (RISIndex 1 (fun _ ↦ 1))),
      0 < net.B ∧ 0 < net.σ ∧ 0 < net.ν ∧ 0 < net.P_B ∧ 0 < net.P_user 0 ∧ 0 < net.P_R ∧
      0 ≤ net.R_req 0 ∧ 0 < net.P_max ∧ BinaryOnOff x ∧ UnitModulusVec v₀ ∧
      ¬ IsMaxOn (scaPhaseSurrogate (net.g 0) (stackedCascadedMatrix net x) v₀)
          {v | RelaxedModulusVec v}
          (paperLiteralPhaseStep (net.g 0) (stackedCascadedMatrix net x) v₀) := by
  refine errata_witness (WithLp.toLp 2 fun _ ↦ Complex.I) errataInit1
    ((unitModulusVec_iff _).mpr fun _ ↦ by simp [errataInit1]) fun hmax ↦ ?_
  have hle := hmax ((relaxedModulusVec_iff errataInit1).mpr fun _ ↦ by simp [errataInit1])
  change scaPhaseSurrogate errataG1 errataU1 errataInit1 errataInit1 ≤ scaPhaseSurrogate errataG1
    errataU1 errataInit1 (paperLiteralPhaseStep errataG1 errataU1 errataInit1) at hle
  rw [scaPhaseSurrogate_apply, scaPhaseSurrogate_apply, re_inner_phaseChannelVec_eq_sum,
    re_inner_phaseChannelVec_eq_sum, univ_risIndex_one, Finset.sum_singleton, Finset.sum_singleton,
    (errata1_step_eq ⟨0, 0⟩).1, (errata1_step_eq ⟨0, 0⟩).2] at hle
  simp only [errataInit1, Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im] at hle
  linarith
/-- Disproof of objective monotonicity for `paperLiteralPhaseStep` under positive network
parameters. -/
theorem errata_lemma2_literal_not_monotone :
    ∃ (net : RISNetwork 1 1 1 (fun _ ↦ 1)) (x : Fin 1 → ℝ)
      (v₀ : EuclideanSpace ℂ (RISIndex 1 (fun _ ↦ 1))),
      0 < net.B ∧ 0 < net.σ ∧ 0 < net.ν ∧ 0 < net.P_B ∧ 0 < net.P_user 0 ∧ 0 < net.P_R ∧
      0 ≤ net.R_req 0 ∧ 0 < net.P_max ∧ BinaryOnOff x ∧ UnitModulusVec v₀ ∧
      phaseChannelGain (net.g 0) (stackedCascadedMatrix net x)
          (paperLiteralPhaseStep (net.g 0) (stackedCascadedMatrix net x) v₀) <
        phaseChannelGain (net.g 0) (stackedCascadedMatrix net x) v₀ := by
  refine errata_witness (WithLp.toLp 2 fun _ ↦ Complex.I) errataInit1
    ((unitModulusVec_iff _).mpr fun _ ↦ by simp [errataInit1]) ?_
  change phaseChannelGain errataG1 errataU1 (paperLiteralPhaseStep errataG1 errataU1 errataInit1) <
    phaseChannelGain errataG1 errataU1 errataInit1
  have hnorm_eq : ∀ w : EuclideanSpace ℂ (Fin 1), ‖w‖ ^ 2 = Complex.normSq (w.ofLp 0) := fun w ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Complex.sq_norm]
  rw [phaseChannelGain_apply, phaseChannelGain_apply, hnorm_eq, hnorm_eq]
  have hw0 : (phaseChannelVec errataG1 errataU1 errataInit1).ofLp 0 = Complex.I + 1 := by
    simp [errataG1, errataU1, errataNet1, phaseChannelVec_apply, Matrix.mulVec, dotProduct,
      univ_risIndex_one, stackedCascadedMatrix_apply, cascadedMatrix_apply, errataNet, errataOnOff,
      errataInit1]
  have hw1 : (phaseChannelVec errataG1 errataU1
      (paperLiteralPhaseStep errataG1 errataU1 errataInit1)).ofLp 0 =
      Complex.I + (((Real.sqrt 2 / 2 : ℝ) : ℂ) - ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [phaseChannelVec_apply]; simp only [Matrix.mulVec, dotProduct, univ_risIndex_one,
      Finset.sum_singleton, (errata1_step_eq ⟨0, 0⟩).2]
    simp [errataG1, errataU1, errataNet1, stackedCascadedMatrix_apply, cascadedMatrix_apply,
      errataNet, errataOnOff]
  rw [hw0, hw1]; simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, Complex.mul_im]
  nlinarith [Real.sq_sqrt (zero_le_two : (0 : ℝ) ≤ 2), Real.sqrt_pos.mpr zero_lt_two]
/-- Disproof of iterate convergence for `paperLiteralPhaseStep` via a period-$2$ oscillation under
positive network parameters. -/
theorem errata_alg1_literal_not_convergent :
    ∃ (net : RISNetwork 1 1 1 (fun _ ↦ 1)) (x : Fin 1 → ℝ)
      (v₀ : EuclideanSpace ℂ (RISIndex 1 (fun _ ↦ 1))),
      0 < net.B ∧ 0 < net.σ ∧ 0 < net.ν ∧ 0 < net.P_B ∧ 0 < net.P_user 0 ∧ 0 < net.P_R ∧
      0 ≤ net.R_req 0 ∧ 0 < net.P_max ∧ BinaryOnOff x ∧ UnitModulusVec v₀ ∧
      ¬ ∃ vStar, Tendsto
          (fun n ↦ (paperLiteralPhaseStep (net.g 0) (stackedCascadedMatrix net x))^[n] v₀)
          atTop (𝓝 vStar) := by
  set c : ℝ := Real.sqrt 2 / 2; have hc_pos : 0 < c := by dsimp [c]; positivity
  have hc_sq : c * c + c * c = 1 := by
    dsimp [c]; nlinarith [Real.sq_sqrt (zero_le_two : (0 : ℝ) ≤ 2)]
  let vPos : ErrataVec := WithLp.toLp 2 fun _ ↦ (c : ℂ) + (c : ℂ) * Complex.I
  let vNeg : ErrataVec := WithLp.toLp 2 fun _ ↦ (c : ℂ) - (c : ℂ) * Complex.I
  have hvPos_unit : UnitModulusVec vPos := (unitModulusVec_iff _).mpr fun _ ↦ by
    have hsq : ‖(c : ℂ) + (c : ℂ) * Complex.I‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [hc_sq]
    nlinarith [norm_nonneg ((c : ℂ) + (c : ℂ) * Complex.I)]
  refine errata_witness 0 vPos hvPos_unit fun ⟨vStar, htend⟩ ↦ ?_
  let step := paperLiteralPhaseStep ((errataNet 0).g 0)
    (stackedCascadedMatrix (errataNet 0) errataOnOff)
  have hf : ∀ w : ErrataVec, localPhaseField ((errataNet 0).g 0)
      (stackedCascadedMatrix (errataNet 0) errataOnOff) w ⟨0, 0⟩ = w.ofLp ⟨0, 0⟩ := fun w ↦ by
    simp [localPhaseField_apply, phaseChannelVec_apply, Matrix.mulVec, dotProduct,
      univ_risIndex_one, stackedCascadedMatrix_apply, cascadedMatrix_apply, errataNet, errataOnOff]
  have hstep_pos : step vPos = vNeg := by
    ext ⟨l, n⟩; fin_cases l; fin_cases n; change (step vPos).ofLp ⟨0, 0⟩ = _; dsimp [step]
    rw [paperLiteralPhaseStep_apply, hf, paperTwoQuadAngle_apply,
      show (vPos.ofLp ⟨0, 0⟩).im / (vPos.ofLp ⟨0, 0⟩).re = 1 by simp [vPos, div_self hc_pos.ne'],
      exp_neg_I_arctan_one]
  have hstep_neg : step vNeg = vPos := by
    ext ⟨l, n⟩; fin_cases l; fin_cases n; change (step vNeg).ofLp ⟨0, 0⟩ = _; dsimp [step]
    rw [paperLiteralPhaseStep_apply, hf, paperTwoQuadAngle_apply,
      show (vNeg.ofLp ⟨0, 0⟩).im / (vNeg.ofLp ⟨0, 0⟩).re = -1 by
        simp [vNeg, neg_div_self hc_pos.ne'],
      Real.arctan_neg, Real.arctan_one, show -Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ) =
        ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have heven : ∀ k : ℕ, step^[2 * k] vPos = vPos := fun k ↦ Nat.rec rfl (fun k ih ↦ by
    rw [Nat.mul_succ, add_comm (2 * k) 2, Function.iterate_add_apply, ih]
    simp [Function.iterate_succ_apply', hstep_pos, hstep_neg]) k
  have hodd : ∀ k : ℕ, step^[2 * k + 1] vPos = vNeg := fun k ↦ by
    rw [Function.iterate_succ_apply', heven k, hstep_pos]
  have hsub_even := (htend.comp
    (tendsto_atTop_mono (fun k ↦ Nat.le_mul_of_pos_left k two_pos) tendsto_id)).congr heven
  have hsub_odd := (htend.comp (tendsto_atTop_mono
    (fun k ↦ Nat.le_succ_of_le (Nat.le_mul_of_pos_left k two_pos)) tendsto_id)).congr hodd
  have heq : vPos = vNeg := (tendsto_nhds_unique tendsto_const_nhds hsub_even).trans
    (tendsto_nhds_unique hsub_odd tendsto_const_nhds)
  have him := congrArg (fun v : ErrataVec ↦ (v.ofLp ⟨0, 0⟩).im) heq
  simp only [vPos, vNeg, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add,
    zero_sub] at him; linarith
/-! ### Part 2B: Repaired Closed-Form SCA Phase Alignment and Uniqueness -/
private theorem norm_mul_exp_I_arg (y : ℂ) :
    (‖y‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg y : ℂ)) = y := by
  simpa [mul_comm] using Complex.norm_mul_exp_arg_mul_I y
private theorem star_mul_exp_I_arg (y : ℂ) :
    star y * Complex.exp (Complex.I * (Complex.arg y : ℂ)) = (‖y‖ : ℂ) := by
  have hy : star y = (‖y‖ : ℂ) * Complex.exp (-(Complex.I * (Complex.arg y : ℂ))) := by
    conv_lhs => rw [← norm_mul_exp_I_arg y]
    simp [star_mul', ← Complex.exp_conj]
  rw [hy, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
private theorem two_mul_norm_sub_re_star_mul (y w : ℂ) :
    2 * (‖y‖ - Complex.re (star y * w)) = ‖y‖ * (1 - ‖w‖ ^ 2) +
      ‖y‖ * ‖Complex.exp (Complex.I * (Complex.arg y : ℂ)) - w‖ ^ 2 := by
  set u := Complex.exp (Complex.I * (Complex.arg y : ℂ))
  have hu : ‖u‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hy : star y = (‖y‖ : ℂ) * star u := by
    conv_lhs => rw [← norm_mul_exp_I_arg y]
    simp [u, star_mul', mul_comm]
  have hre : Complex.re (star y * w) = ‖y‖ * Complex.re (star u * w) := by rw [hy, mul_assoc]; simp
  have hdist : ‖u - w‖ ^ 2 = 1 + ‖w‖ ^ 2 - 2 * Complex.re (star u * w) := by
    have hu2 : u.re * u.re + u.im * u.im = 1 := by
      rw [← Complex.normSq_apply, ← Complex.sq_norm, hu, one_pow]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; linarith
  rw [hre, hdist]; ring
section RepairedSCA
variable {M : ℕ} {ι : Type*} [Fintype ι] (g₁ : EuclideanSpace ℂ (Fin M)) (U₁ : Matrix ι (Fin M) ℂ)
/-- Repaired four-quadrant SCA phase update $\exp(j \arg(\boldsymbol{U}_1 (\boldsymbol{g}_1 +
\boldsymbol{U}_1^H \boldsymbol{v}^{(n-1)})))$. -/
noncomputable def scaPhaseStep (vPrev : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun q ↦ Complex.exp (Complex.I * (Complex.arg (localPhaseField g₁ U₁ vPrev q) : ℂ))
theorem scaPhaseStep_def : (@scaPhaseStep M ι _) = fun g₁ U₁ vPrev ↦ WithLp.toLp 2 fun q ↦
    Complex.exp (Complex.I * (Complex.arg (localPhaseField g₁ U₁ vPrev q) : ℂ)) := by rfl
@[simp, grind =] theorem scaPhaseStep_apply (vPrev : EuclideanSpace ℂ ι) (q : ι) :
    (scaPhaseStep g₁ U₁ vPrev).ofLp q =
      Complex.exp (Complex.I * (Complex.arg (localPhaseField g₁ U₁ vPrev q) : ℂ)) := by rfl
/-- Every coordinate of the repaired update `scaPhaseStep` has unit modulus. -/
theorem unitModulusVec_scaPhaseStep (vPrev : EuclideanSpace ℂ ι) :
    UnitModulusVec (scaPhaseStep g₁ U₁ vPrev) := fun q ↦ by
  rw [scaPhaseStep_apply]; exact Complex.norm_exp_I_mul_ofReal _
/-- Phase alignment identity: evaluating the linear alignment term at `scaPhaseStep` yields the
$\ell_1$ norm $\sum_q |y_q|$ of `localPhaseField`. -/
theorem re_inner_localPhaseField_scaPhaseStep (vPrev : EuclideanSpace ℂ ι) :
    Complex.re (@inner ℂ _ _ (phaseChannelVec g₁ U₁ vPrev)
      (WithLp.toLp 2 (U₁ᴴ *ᵥ (scaPhaseStep g₁ U₁ vPrev).ofLp))) =
      ∑ q : ι, ‖localPhaseField g₁ U₁ vPrev q‖ := by
  rw [re_inner_phaseChannelVec_eq_sum]; exact Finset.sum_congr rfl fun q _ ↦ by
    rw [scaPhaseStep_apply, star_mul_exp_I_arg, Complex.ofReal_re]
/-- Maximization of `scaPhaseSurrogate` over `{v | RelaxedModulusVec v}` by `scaPhaseStep`. -/
theorem lemma1_isMaxOn_scaPhaseSurrogate (vPrev : EuclideanSpace ℂ ι) :
    IsMaxOn (scaPhaseSurrogate g₁ U₁ vPrev) {v | RelaxedModulusVec v}
      (scaPhaseStep g₁ U₁ vPrev) := by
  intro v hv; set y := localPhaseField g₁ U₁ vPrev
  change scaPhaseSurrogate g₁ U₁ vPrev v ≤ scaPhaseSurrogate g₁ U₁ vPrev (scaPhaseStep g₁ U₁ vPrev)
  rw [scaPhaseSurrogate_apply, scaPhaseSurrogate_apply, re_inner_localPhaseField_scaPhaseStep,
    re_inner_phaseChannelVec_eq_sum]
  have hsum : ∑ q : ι, Complex.re (star (y q) * v.ofLp q) ≤ ∑ q : ι, ‖y q‖ :=
    Finset.sum_le_sum fun q _ ↦ by
      have hsq : 0 ≤ 1 - ‖v.ofLp q‖ ^ 2 := by nlinarith [hv q, norm_nonneg (v.ofLp q)]
      linarith [show 0 ≤ 2 * (‖y q‖ - Complex.re (star (y q) * v.ofLp q)) by
        rw [two_mul_norm_sub_re_star_mul]; positivity]
  linarith
/-- Sharp uniqueness characterization: `scaPhaseStep` is the unique global maximizer of
`scaPhaseSurrogate` on `{v | RelaxedModulusVec v}` iff `∀ q, localPhaseField g₁ U₁ vPrev q ≠ 0`. -/
theorem lemma1_eq_scaPhaseStep_iff (vPrev : EuclideanSpace ℂ ι) :
    (∀ v, RelaxedModulusVec v →
        scaPhaseSurrogate g₁ U₁ vPrev v = scaPhaseSurrogate g₁ U₁ vPrev (scaPhaseStep g₁ U₁ vPrev) →
        v = scaPhaseStep g₁ U₁ vPrev) ↔ ∀ q, localPhaseField g₁ U₁ vPrev q ≠ 0 := by
  classical
  set y := localPhaseField g₁ U₁ vPrev; set v₁ := scaPhaseStep g₁ U₁ vPrev
  refine ⟨fun huniq q hy0 ↦ ?_, fun hne v hv hsurr ↦ ?_⟩
  · let vAlt : EuclideanSpace ℂ ι := WithLp.toLp 2 fun r ↦ if r = q then 0 else v₁.ofLp r
    have hvAlt_rel : RelaxedModulusVec vAlt := fun r ↦ by
      by_cases hr : r = q <;> simp [vAlt, hr, v₁]
    have hvAlt_eq : scaPhaseSurrogate g₁ U₁ vPrev vAlt = scaPhaseSurrogate g₁ U₁ vPrev v₁ := by
      rw [scaPhaseSurrogate_apply, scaPhaseSurrogate_apply, re_inner_localPhaseField_scaPhaseStep,
        re_inner_phaseChannelVec_eq_sum]; congr 2; refine Finset.sum_congr rfl fun r _ ↦ ?_
      change Complex.re (star (y r) * (if r = q then 0 else v₁.ofLp r)) = ‖y r‖
      split_ifs with hr
      · subst hr; simp [hy0]
      · rw [scaPhaseStep_apply, star_mul_exp_I_arg, Complex.ofReal_re]
    have hcoord := congrArg (fun w : EuclideanSpace ℂ ι ↦ w.ofLp q) (huniq vAlt hvAlt_rel hvAlt_eq)
    have hnorm := unitModulusVec_scaPhaseStep g₁ U₁ vPrev q
    rw [← hcoord, show vAlt.ofLp q = 0 by simp [vAlt]] at hnorm; norm_num at hnorm
  · rw [scaPhaseSurrogate_apply, scaPhaseSurrogate_apply, re_inner_localPhaseField_scaPhaseStep,
      re_inner_phaseChannelVec_eq_sum] at hsurr
    have hsum_zero : ∑ q : ι, 2 * (‖y q‖ - Complex.re (star (y q) * v.ofLp q)) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]; linarith
    have hnn : ∀ q ∈ (Finset.univ : Finset ι),
        0 ≤ 2 * (‖y q‖ - Complex.re (star (y q) * v.ofLp q)) := fun q _ ↦ by
      have hsq : 0 ≤ 1 - ‖v.ofLp q‖ ^ 2 := by nlinarith [hv q, norm_nonneg (v.ofLp q)]
      rw [two_mul_norm_sub_re_star_mul]; positivity
    ext q; have hq0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum_zero q (Finset.mem_univ q)
    rw [two_mul_norm_sub_re_star_mul, ← scaPhaseStep_apply] at hq0
    have h1 : 0 ≤ ‖y q‖ * (1 - ‖v.ofLp q‖ ^ 2) :=
      mul_nonneg (norm_nonneg _) (by nlinarith [hv q, norm_nonneg (v.ofLp q)])
    have hdist : ‖v₁.ofLp q - v.ofLp q‖ ^ 2 = 0 := by
      nlinarith [norm_pos_iff.mpr (hne q), sq_nonneg ‖v₁.ofLp q - v.ofLp q‖]
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdist))).symm
/-! ### Part 2C: Iterative SCA Sequence, KKT Encoding, Quadratic Ascent, and Convergence -/
/-- Iterative SCA phase sequence generated by `scaPhaseStep` from initial `v₀`. -/
noncomputable def scaPhaseSeq (v₀ : EuclideanSpace ℂ ι) : ℕ → EuclideanSpace ℂ ι
  | 0 => v₀
  | n + 1 => scaPhaseStep g₁ U₁ (scaPhaseSeq v₀ n)
theorem scaPhaseSeq_def (v₀ : EuclideanSpace ℂ ι) : scaPhaseSeq g₁ U₁ v₀ =
    fun n ↦ (scaPhaseStep g₁ U₁)^[n] v₀ := funext fun n ↦ Nat.rec rfl
  (fun n ih ↦ by simp [scaPhaseSeq, Function.iterate_succ_apply', ih]) n
@[simp, grind =] theorem scaPhaseSeq_zero (v₀ : EuclideanSpace ℂ ι) :
    scaPhaseSeq g₁ U₁ v₀ 0 = v₀ := by rfl
@[simp, grind =] theorem scaPhaseSeq_succ (v₀ : EuclideanSpace ℂ ι) (n : ℕ) :
    scaPhaseSeq g₁ U₁ v₀ (n + 1) = scaPhaseStep g₁ U₁ (scaPhaseSeq g₁ U₁ v₀ n) := by rfl
/-- Every iterate of `scaPhaseSeq` initialized at a unit-modulus vector satisfies
`UnitModulusVec`. -/
theorem unitModulusVec_scaPhaseSeq {v₀ : EuclideanSpace ℂ ι} (hv₀ : UnitModulusVec v₀) (n : ℕ) :
    UnitModulusVec (scaPhaseSeq g₁ U₁ v₀ n) :=
  Nat.rec hv₀ (fun _ _ ↦ unitModulusVec_scaPhaseStep g₁ U₁ _) n
end RepairedSCA

/-- Equality constraint $h_q(\boldsymbol{v}) = |v_q|^2 - 1$ for the unit-modulus phase problem
(Eq. (12)). -/
noncomputable def phaseOptEqCon {ι : Type*} (q : ι) (v : EuclideanSpace ℂ ι) : ℝ :=
  ‖v.ofLp q‖ ^ 2 - 1

theorem phaseOptEqCon_def {ι : Type*} (q : ι) :
    (phaseOptEqCon q : EuclideanSpace ℂ ι → ℝ) = fun v ↦ ‖v.ofLp q‖ ^ 2 - 1 := by rfl

@[simp, grind =] theorem phaseOptEqCon_apply {ι : Type*} (q : ι) (v : EuclideanSpace ℂ ι) :
    phaseOptEqCon q v = ‖v.ofLp q‖ ^ 2 - 1 := by rfl

/-- Linear independence constraint qualification (LICQ) for the unit-modulus equality constraints
$h_q(\boldsymbol{v}) = |v_q|^2 - 1 = 0$ at $\boldsymbol{v}$ in `StrongDual ℝ`. -/
def HasPhaseLICQ {ι : Type*} (v : EuclideanSpace ℂ ι) : Prop :=
  LinearIndependent ℝ (fun q : ι ↦ fderiv ℝ (phaseOptEqCon q) v)

theorem HasPhaseLICQ_def {ι : Type*} (v : EuclideanSpace ℂ ι) :
    HasPhaseLICQ v = LinearIndependent ℝ (fun q : ι ↦ fderiv ℝ (phaseOptEqCon q) v) := by rfl

@[simp, grind =] theorem hasPhaseLICQ_iff {ι : Type*} (v : EuclideanSpace ℂ ι) :
    HasPhaseLICQ v ↔ LinearIndependent ℝ (fun q : ι ↦ fderiv ℝ (phaseOptEqCon q) v) := by rfl

/-- Primal-dual KKT stationarity for the unit-modulus phase optimization problem (Eq. (12)):
primal feasibility `UnitModulusVec v` and vanishing Lagrangian Fréchet derivative
$D_v(-\|\boldsymbol{g}_1 + \boldsymbol{U}_1^H \boldsymbol{v}\|^2) -
\sum_q \mu_q D_v(|v_q|^2 - 1) = 0$. -/
def IsPhaseKKTPoint {M : ℕ} {ι : Type*} [Fintype ι] (g₁ : EuclideanSpace ℂ (Fin M))
    (U₁ : Matrix ι (Fin M) ℂ) (v : EuclideanSpace ℂ ι) (μ : ι → ℝ) : Prop :=
  UnitModulusVec v ∧
    fderiv ℝ (fun w ↦ -phaseChannelGain g₁ U₁ w) v -
      ∑ q : ι, μ q • fderiv ℝ (phaseOptEqCon q) v = 0

theorem IsPhaseKKTPoint_def {M : ℕ} {ι : Type*} [Fintype ι] (g₁ : EuclideanSpace ℂ (Fin M))
    (U₁ : Matrix ι (Fin M) ℂ) (v : EuclideanSpace ℂ ι) (μ : ι → ℝ) :
    IsPhaseKKTPoint g₁ U₁ v μ =
      (UnitModulusVec v ∧
        fderiv ℝ (fun w ↦ -phaseChannelGain g₁ U₁ w) v -
          ∑ q : ι, μ q • fderiv ℝ (phaseOptEqCon q) v = 0) := by rfl

@[simp, grind =] theorem isPhaseKKTPoint_iff {M : ℕ} {ι : Type*} [Fintype ι]
    (g₁ : EuclideanSpace ℂ (Fin M)) (U₁ : Matrix ι (Fin M) ℂ) (v : EuclideanSpace ℂ ι)
    (μ : ι → ℝ) :
    IsPhaseKKTPoint g₁ U₁ v μ ↔
      UnitModulusVec v ∧
        fderiv ℝ (fun w ↦ -phaseChannelGain g₁ U₁ w) v -
          ∑ q : ι, μ q • fderiv ℝ (phaseOptEqCon q) v = 0 := by rfl

/-- Equivalence between vanishing of `phaseOptEqCon` and `UnitModulusVec`. -/
theorem forall_phaseOptEqCon_eq_zero_iff {ι : Type*} (v : EuclideanSpace ℂ ι) :
    (∀ q, phaseOptEqCon q v = 0) ↔ UnitModulusVec v := by
  rw [unitModulusVec_iff]
  refine ⟨fun heq q ↦ ?_, fun hv q ↦ by simp [phaseOptEqCon_apply, hv q]⟩
  have hq := heq q; simp only [phaseOptEqCon_apply, sub_eq_zero] at hq
  nlinarith [norm_nonneg (v.ofLp q)]
/-- Compactness of the finite-dimensional unit-torus `{v | UnitModulusVec v}` in
`EuclideanSpace ℂ ι`. -/
theorem isCompact_unitModulusVec {ι : Type*} [Finite ι] :
    IsCompact {v : EuclideanSpace ℂ ι | UnitModulusVec v} := by
  cases nonempty_fintype ι
  have hclosed : IsClosed {v : EuclideanSpace ℂ ι | UnitModulusVec v} := by
    rw [show {v : EuclideanSpace ℂ ι | UnitModulusVec v} =
        ⋂ q : ι, {v : EuclideanSpace ℂ ι | ‖v.ofLp q‖ = 1} by ext v; simp [UnitModulusVec]]
    exact isClosed_iInter fun q ↦
      isClosed_eq (continuous_norm.comp (EuclideanSpace.proj q).continuous) continuous_const
  refine Metric.isCompact_of_isClosed_isBounded hclosed
    ((Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℂ ι)).mpr ⟨Fintype.card ι, ?_⟩)
  intro v hv; rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖v‖ ^ 2 = (Fintype.card ι : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]; simpa using (Finset.sum_congr rfl fun q _ ↦ by
      rw [hv q, one_pow] : ∑ q : ι, ‖v.ofLp q‖ ^ 2 = ∑ _ : ι, (1 : ℝ))
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · rw [h0, Nat.cast_zero] at hsq ⊢; exact (sq_eq_zero_iff.mp hsq).le
  · nlinarith [norm_nonneg v, (show (1 : ℝ) ≤ Fintype.card ι by exact_mod_cast hpos)]
private theorem fderiv_phaseOptEqCon_apply {ι : Type*} [Finite ι] (q : ι)
    (v d : EuclideanSpace ℂ ι) :
    fderiv ℝ (phaseOptEqCon q) v d = 2 * Complex.re (star (v.ofLp q) * d.ofLp q) := by
  cases nonempty_fintype ι
  let projR : EuclideanSpace ℂ ι →L[ℝ] ℂ := (EuclideanSpace.proj q).restrictScalars ℝ
  have hfd : HasFDerivAt (phaseOptEqCon q)
      (2 • (innerSL ℝ (v.ofLp q)).comp projR) v :=
    ((projR.hasFDerivAt (x := v)).norm_sq.sub_const 1).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ by simp [phaseOptEqCon, projR])
  rw [hfd.fderiv]; simp [projR, Complex.inner]; ring
/-- `HasPhaseLICQ` holds at every feasible unit-modulus phase vector of Eq. (12). -/
theorem phaseOptNLP_hasLICQ {ι : Type*} [Finite ι] {v : EuclideanSpace ℂ ι}
    (hv : UnitModulusVec v) : HasPhaseLICQ v := by
  cases nonempty_fintype ι
  classical
  rw [hasPhaseLICQ_iff, Fintype.linearIndependent_iff]; intro μ hsum q₀
  let e₀ := EuclideanSpace.single q₀ (v.ofLp q₀)
  have heval := congrArg (fun L : StrongDual ℝ (EuclideanSpace ℂ ι) ↦ L e₀) hsum
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, zero_apply] at heval
  have hterm : (∑ q : ι, μ q * fderiv ℝ (phaseOptEqCon q) v e₀) = 2 * μ q₀ := by
    rw [Finset.sum_eq_single q₀]
    · rw [fderiv_phaseOptEqCon_apply, show e₀.ofLp q₀ = v.ofLp q₀ by simp [e₀,
        EuclideanSpace.single], show Complex.re (star (v.ofLp q₀) * v.ofLp q₀) = ‖v.ofLp q₀‖ ^ 2 by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [Complex.mul_re], hv q₀]; ring
    · intro q _ hne; rw [fderiv_phaseOptEqCon_apply,
        show e₀.ofLp q = 0 by simp [e₀, EuclideanSpace.single, hne.symm]]; simp
    · intro hmem; exact absurd (Finset.mem_univ q₀) hmem
  linarith
section KKTAndConvergence
variable {M : ℕ} {ι : Type*} [Fintype ι] (g₁ : EuclideanSpace ℂ (Fin M)) (U₁ : Matrix ι (Fin M) ℂ)
private noncomputable def conjMulVecCLM : EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ (Fin M) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (U₁ᴴ *ᵥ v.ofLp), map_add' := fun x y ↦ by
        ext m; simp [Matrix.mulVec_add]
      map_smul' := fun r x ↦ by
        ext m; change (U₁ᴴ *ᵥ ((r : ℝ) • x).ofLp) m = (r : ℝ) • (U₁ᴴ *ᵥ x.ofLp) m
        rw [show ((r : ℝ) • x).ofLp = (r : ℂ) • x.ofLp by ext q; simp [Complex.real_smul],
          Matrix.mulVec_smul]; simp [Complex.real_smul] }
private theorem fderiv_neg_phaseChannelGain_apply (v d : EuclideanSpace ℂ ι) :
    fderiv ℝ (fun w ↦ -phaseChannelGain g₁ U₁ w) v d =
      -(2 * ∑ q : ι, Complex.re (star (localPhaseField g₁ U₁ v q) * d.ofLp q)) := by
  have hvec : HasFDerivAt (phaseChannelVec g₁ U₁) (conjMulVecCLM U₁) v :=
    (((conjMulVecCLM U₁).hasFDerivAt (x := v)).const_add g₁).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ by ext m; simp [phaseChannelVec, conjMulVecCLM])
  have hfd : HasFDerivAt (fun w ↦ -phaseChannelGain g₁ U₁ w)
      (-(2 • (innerSL ℝ (phaseChannelVec g₁ U₁ v)).comp (conjMulVecCLM U₁))) v :=
    hvec.norm_sq.neg.congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ by simp [phaseChannelGain])
  rw [hfd.fderiv]; simp only [neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat]; congr 2
  rw [show @inner ℝ _ _ (phaseChannelVec g₁ U₁ v) (conjMulVecCLM U₁ d) =
    Complex.re (@inner ℂ _ _ (phaseChannelVec g₁ U₁ v) (WithLp.toLp 2 (U₁ᴴ *ᵥ d.ofLp))) by
    simp [PiLp.inner_apply, conjMulVecCLM, Complex.inner]]
  exact re_inner_phaseChannelVec_eq_sum g₁ U₁ v d
/-- Exact quadratic ascent identity for one step of `scaPhaseStep` from any unit-modulus vector. -/
theorem phaseChannelGain_scaPhaseStep_sub {v : EuclideanSpace ℂ ι} (hv : UnitModulusVec v) :
    phaseChannelGain g₁ U₁ (scaPhaseStep g₁ U₁ v) - phaseChannelGain g₁ U₁ v =
      (∑ q : ι, ‖localPhaseField g₁ U₁ v q‖ * ‖(scaPhaseStep g₁ U₁ v).ofLp q - v.ofLp q‖ ^ 2) +
        ‖WithLp.toLp 2 (U₁ᴴ *ᵥ (scaPhaseStep g₁ U₁ v - v).ofLp)‖ ^ 2 := by
  set y := localPhaseField g₁ U₁ v; set v₁ := scaPhaseStep g₁ U₁ v
  have hexp_next := phaseChannelGain_eq_scaPhaseSurrogate_add g₁ U₁ v v₁
  have hexp_curr := phaseChannelGain_eq_scaPhaseSurrogate_add g₁ U₁ v v
  rw [show ‖WithLp.toLp 2 (U₁ᴴ *ᵥ (v - v).ofLp)‖ ^ 2 = 0 by simp, add_zero] at hexp_curr
  rw [show phaseChannelGain g₁ U₁ v₁ - phaseChannelGain g₁ U₁ v =
      (scaPhaseSurrogate g₁ U₁ v v₁ - scaPhaseSurrogate g₁ U₁ v v) +
        ‖WithLp.toLp 2 (U₁ᴴ *ᵥ (v₁ - v).ofLp)‖ ^ 2 by linarith]; congr 1
  rw [scaPhaseSurrogate_apply, scaPhaseSurrogate_apply, re_inner_localPhaseField_scaPhaseStep,
    re_inner_phaseChannelVec_eq_sum, show (2 * ∑ q : ι, ‖y q‖ - phaseChannelGain g₁ U₁ v) -
      (2 * ∑ q : ι, Complex.re (star (y q) * v.ofLp q) - phaseChannelGain g₁ U₁ v) =
      ∑ q : ι, 2 * (‖y q‖ - Complex.re (star (y q) * v.ofLp q)) by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring]
  exact Finset.sum_congr rfl fun q _ ↦ by
    rw [two_mul_norm_sub_re_star_mul, hv q, scaPhaseStep_apply]; ring
private theorem isKKTPoint_of_aligned {vStar : EuclideanSpace ℂ ι} (hv : UnitModulusVec vStar)
    (halign : ∀ q : ι, localPhaseField g₁ U₁ vStar q =
      (‖localPhaseField g₁ U₁ vStar q‖ : ℂ) * vStar.ofLp q) :
    IsPhaseKKTPoint g₁ U₁ vStar (fun q ↦ -‖localPhaseField g₁ U₁ vStar q‖) := by
  rw [isPhaseKKTPoint_iff]
  refine ⟨hv, ?_⟩
  ext d; simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
    zero_apply]; rw [fderiv_neg_phaseChannelGain_apply]
  have hsum : (∑ q : ι, -‖localPhaseField g₁ U₁ vStar q‖ *
      fderiv ℝ (phaseOptEqCon q) vStar d) =
      -(2 * ∑ q : ι, Complex.re (star (localPhaseField g₁ U₁ vStar q) * d.ofLp q)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [fderiv_phaseOptEqCon_apply]; conv_rhs => rw [halign q]
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal, mul_assoc, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring
  rw [hsum, sub_self]
private theorem continuous_localPhaseField (q : ι) :
    Continuous fun v : EuclideanSpace ℂ ι ↦ localPhaseField g₁ U₁ v q := by
  let rowCLM : EuclideanSpace ℂ (Fin M) →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ (U₁ *ᵥ w.ofLp) q, map_add' := fun x y ↦ by simp [Matrix.mulVec_add]
      map_smul' := fun r x ↦ by
        change (U₁ *ᵥ ((r : ℝ) • x).ofLp) q = (r : ℝ) • (U₁ *ᵥ x.ofLp) q
        rw [show ((r : ℝ) • x).ofLp = (r : ℂ) • x.ofLp by ext m; simp [Complex.real_smul],
          Matrix.mulVec_smul]; simp [Complex.real_smul] }
  exact rowCLM.continuous.comp (continuous_const.add (conjMulVecCLM U₁).continuous)
private theorem isolated_clusterPt_tendsto {v₀ vStar : EuclideanSpace ℂ ι}
    (hv₀ : UnitModulusVec v₀) (hdiff_tend : Tendsto (fun n ↦
      phaseChannelGain g₁ U₁ (scaPhaseSeq g₁ U₁ v₀ (n + 1)) -
        phaseChannelGain g₁ U₁ (scaPhaseSeq g₁ U₁ v₀ n)) atTop (𝓝 0))
    (hcl : MapClusterPt vStar atTop (scaPhaseSeq g₁ U₁ v₀))
    (hiso : ∃ U ∈ 𝓝 vStar, ∀ w ∈ U, MapClusterPt w atTop (scaPhaseSeq g₁ U₁ v₀) → w = vStar)
    (hne : ∀ q : ι, localPhaseField g₁ U₁ vStar q ≠ 0) :
    Tendsto (scaPhaseSeq g₁ U₁ v₀) atTop (𝓝 vStar) ∧
      Tendsto (fun n ↦ ‖scaPhaseSeq g₁ U₁ v₀ (n + 1) - scaPhaseSeq g₁ U₁ v₀ n‖) atTop (𝓝 0) := by
  set seq := scaPhaseSeq g₁ U₁ v₀; let F := localPhaseField g₁ U₁
  have hlim : Tendsto seq atTop (𝓝 vStar) := by
    by_cases hempty : IsEmpty ι
    · exact tendsto_const_nhds.congr fun _ ↦ Subsingleton.elim _ _
    · rw [not_isEmpty_iff] at hempty; obtain ⟨U, hU, hisoU⟩ := hiso
      obtain ⟨r₁, hr₁_pos, hr₁U⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
      have hpos_f : ∀ q : ι, 0 < ‖F vStar q‖ / 2 := fun q ↦ half_pos (norm_pos_iff.mpr (hne q))
      have hevt_field : ∀ᶠ v in 𝓝 vStar, ∀ q : ι, ‖F vStar q‖ / 2 ≤ ‖F v q‖ :=
        eventually_all.mpr fun q ↦
          (continuous_norm.comp (continuous_localPhaseField g₁ U₁ q)).continuousAt.eventually
            (Ici_mem_nhds (by dsimp [F]; linarith [hpos_f q]))
      obtain ⟨r₂, hr₂_pos, hr₂_field⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hevt_field
      set r₀ := min r₁ r₂; have hr₀_pos : 0 < r₀ := lt_min hr₁_pos hr₂_pos
      set δ := Finset.univ.inf' Finset.univ_nonempty fun q : ι ↦ ‖F vStar q‖ / 2
      have hδ_pos : 0 < δ := (Finset.lt_inf'_iff _).mpr fun q _ ↦ hpos_f q
      rw [Metric.tendsto_nhds]; intro ε hε; set r := min ε r₀; have hr : 0 < r := lt_min hε hr₀_pos
      let A := {v | UnitModulusVec v} ∩ (Metric.closedBall vStar r₀ \ Metric.ball vStar (r / 2))
      have hA_cpct : IsCompact A :=
        isCompact_unitModulusVec.inter_right (Metric.isClosed_closedBall.sdiff Metric.isOpen_ball)
      have hnot_A : ∀ᶠ n in atTop, seq n ∉ A := by
        by_contra hfreq; rw [Filter.not_eventually] at hfreq
        have hneBot : (map seq atTop ⊓ 𝓟 A).NeBot := Filter.neBot_iff.mpr fun hbot ↦ hfreq
          (by simpa [Filter.mem_inf_principal] using Filter.empty_mem_iff_bot.mpr hbot)
        obtain ⟨w, hwA, hwcl⟩ := hA_cpct.exists_clusterPt (f := map seq atTop ⊓ 𝓟 A) inf_le_right
        exact hwA.2.2 (by simp [hisoU w (hr₁U (Metric.closedBall_subset_closedBall
          (min_le_left _ _) hwA.2.1)) (hwcl.mono inf_le_left), half_pos hr])
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        (hnot_A.and (hdiff_tend.eventually (gt_mem_nhds (show 0 < δ * (r / 2) ^ 2 by positivity))))
      have htrap : ∀ n ≥ N, dist (seq n) vStar < r / 2 → dist (seq (n + 1)) vStar < r / 2 := by
        intro n hn hdist_n
        have hmem_r₂ : seq n ∈ Metric.closedBall vStar r₂ := by
          rw [Metric.mem_closedBall]; linarith [le_trans (min_le_right ε r₀) (min_le_right r₁ r₂)]
        have hnorm_step : δ * ‖seq (n + 1) - seq n‖ ^ 2 ≤
            phaseChannelGain g₁ U₁ (seq (n + 1)) - phaseChannelGain g₁ U₁ (seq n) := by
          have hasc := phaseChannelGain_scaPhaseStep_sub g₁ U₁
            (unitModulusVec_scaPhaseSeq g₁ U₁ hv₀ n)
          rw [← scaPhaseSeq_succ] at hasc
          have hsum_le : δ * ‖seq (n + 1) - seq n‖ ^ 2 ≤
              ∑ q : ι, ‖F (seq n) q‖ * ‖(seq (n + 1)).ofLp q - (seq n).ofLp q‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
            exact Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_right
              (le_trans (Finset.inf'_le _ (Finset.mem_univ q)) (hr₂_field hmem_r₂ q)) (sq_nonneg _)
          have hsq0 : 0 ≤ ‖WithLp.toLp 2 (U₁ᴴ *ᵥ (seq (n + 1) - seq n).ofLp)‖ ^ 2 := sq_nonneg _
          dsimp only [F, seq] at hsum_le hsq0 ⊢; linarith
        have hlt_sq : ‖seq (n + 1) - seq n‖ ^ 2 < (r / 2) ^ 2 :=
          lt_of_mul_lt_mul_left (lt_of_le_of_lt hnorm_step (hN n hn).2) hδ_pos.le
        have hstep_lt : dist (seq (n + 1)) (seq n) < r / 2 := by
          rw [dist_eq_norm]; nlinarith [norm_nonneg (seq (n + 1) - seq n), hr]
        have hball_r₀ : seq (n + 1) ∈ Metric.closedBall vStar r₀ := Metric.mem_closedBall.mpr
          (by linarith [dist_triangle (seq (n + 1)) (seq n) vStar, min_le_right ε r₀])
        by_contra hge; exact (hN (n + 1) (by omega)).1
          ⟨unitModulusVec_scaPhaseSeq g₁ U₁ hv₀ (n + 1), hball_r₀,
            fun hb ↦ hge (Metric.mem_ball.mp hb)⟩
      obtain ⟨n₀, hn₀N, hn₀_ball⟩ := Filter.frequently_atTop.mp
        (mapClusterPt_iff_frequently.mp hcl _ (Metric.ball_mem_nhds vStar (half_pos hr))) N
      refine Filter.eventually_atTop.mpr ⟨n₀, fun n hn ↦ ?_⟩
      have hlt_half : dist (seq n) vStar < r / 2 := Nat.le_induction
        (Metric.mem_ball.mp hn₀_ball) (fun k hk ih ↦ htrap k (le_trans hn₀N hk) ih) n hn
      exact lt_of_lt_of_le (lt_trans hlt_half (half_lt_self hr)) (min_le_left ε r₀)
  refine ⟨hlim, ?_⟩
  have hstep : Tendsto (fun n ↦ seq (n + 1) - seq n) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self] using (hlim.comp (tendsto_add_atTop_nat 1)).sub hlim
  simpa only [Function.comp_def, norm_zero] using continuous_norm.continuousAt.tendsto.comp hstep
/-- Monotonicity, bounded convergence, cluster-point KKT stationarity, and convergence to isolated
non-degenerate cluster points for `scaPhaseSeq`. -/
theorem lemma2_sca_monotonicity_and_kkt {v₀ : EuclideanSpace ℂ ι} (hv₀ : UnitModulusVec v₀) :
    (Monotone fun n ↦ phaseChannelGain g₁ U₁ (scaPhaseSeq g₁ U₁ v₀ n)) ∧
      (∃ fStar : ℝ, Tendsto (fun n ↦ phaseChannelGain g₁ U₁ (scaPhaseSeq g₁ U₁ v₀ n))
        atTop (𝓝 fStar)) ∧
      (∃ vStar, MapClusterPt vStar atTop (scaPhaseSeq g₁ U₁ v₀)) ∧
      (∀ vStar, MapClusterPt vStar atTop (scaPhaseSeq g₁ U₁ v₀) →
        IsPhaseKKTPoint g₁ U₁ vStar (fun q ↦ -‖localPhaseField g₁ U₁ vStar q‖)) ∧
      (∀ vStar, (Tendsto (scaPhaseSeq g₁ U₁ v₀) atTop (𝓝 vStar) →
          IsPhaseKKTPoint g₁ U₁ vStar (fun q ↦ -‖localPhaseField g₁ U₁ vStar q‖)) ∧
        ((MapClusterPt vStar atTop (scaPhaseSeq g₁ U₁ v₀) ∧
            (∃ U ∈ 𝓝 vStar, ∀ w ∈ U, MapClusterPt w atTop (scaPhaseSeq g₁ U₁ v₀) → w = vStar) ∧
            ∀ q : ι, localPhaseField g₁ U₁ vStar q ≠ 0) →
          Tendsto (scaPhaseSeq g₁ U₁ v₀) atTop (𝓝 vStar) ∧ Tendsto
            (fun n ↦ ‖scaPhaseSeq g₁ U₁ v₀ (n + 1) - scaPhaseSeq g₁ U₁ v₀ n‖) atTop (𝓝 0))) := by
  set seq := scaPhaseSeq g₁ U₁ v₀; set F := localPhaseField g₁ U₁; set G := phaseChannelGain g₁ U₁
  have hmono : Monotone fun n ↦ G (seq n) := monotone_nat_of_le_succ fun n ↦ by
    have hasc := phaseChannelGain_scaPhaseStep_sub g₁ U₁ (unitModulusVec_scaPhaseSeq g₁ U₁ hv₀ n)
    rw [← scaPhaseSeq_succ] at hasc
    have hnn : 0 ≤ (∑ q : ι, ‖F (seq n) q‖ * ‖(seq (n + 1)).ofLp q - (seq n).ofLp q‖ ^ 2) +
        ‖WithLp.toLp 2 (U₁ᴴ *ᵥ (seq (n + 1) - seq n).ofLp)‖ ^ 2 :=
      add_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) (sq_nonneg _)
    linarith
  have hcont : Continuous G :=
    (continuous_norm.comp (continuous_const.add (conjMulVecCLM U₁).continuous)).pow 2
  have hbdd : BddAbove (range fun n ↦ G (seq n)) :=
    (isCompact_unitModulusVec.image hcont).bddAbove.mono fun _ ⟨n, h⟩ ↦
      h ▸ ⟨seq n, unitModulusVec_scaPhaseSeq g₁ U₁ hv₀ n, rfl⟩
  have hf_tend := tendsto_atTop_ciSup hmono hbdd
  have hdiff_tend : Tendsto (fun n ↦ G (seq (n + 1)) - G (seq n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (hf_tend.comp (tendsto_add_atTop_nat 1)).sub hf_tend
  have hmem_K : ∀ᶠ n in atTop, seq n ∈ {v : EuclideanSpace ℂ ι | UnitModulusVec v} :=
    Eventually.of_forall fun n ↦ unitModulusVec_scaPhaseSeq g₁ U₁ hv₀ n
  obtain ⟨v₀Star, _, hcl₀⟩ := isCompact_unitModulusVec.exists_clusterPt
    (f := map seq atTop) (Filter.le_principal_iff.mpr hmem_K)
  have hkkt_cl : ∀ vStar, MapClusterPt vStar atTop seq →
      IsPhaseKKTPoint g₁ U₁ vStar (fun q ↦ -‖F vStar q‖) := fun vStar hvStar ↦ by
    have hv_unit := isCompact_unitModulusVec.isClosed.mem_of_mapClusterPt hvStar hmem_K
    refine isKKTPoint_of_aligned g₁ U₁ hv_unit fun q ↦ ?_
    let ψ : EuclideanSpace ℂ ι → ℝ := fun v ↦ 2 * (‖F v q‖ - Complex.re (star (F v q) * v.ofLp q))
    have hψ_cont : Continuous ψ := continuous_const.mul
      ((continuous_norm.comp (continuous_localPhaseField g₁ U₁ q)).sub
        (Complex.continuous_re.comp ((continuous_star.comp (continuous_localPhaseField g₁ U₁ q)).mul
          (EuclideanSpace.proj q).continuous)))
    have hψ_seq (n : ℕ) :
        ψ (seq n) = ‖F (seq n) q‖ * ‖(seq (n + 1)).ofLp q - (seq n).ofLp q‖ ^ 2 := by
      change 2 * (‖F (seq n) q‖ - Complex.re (star (F (seq n) q) * (seq n).ofLp q)) = _
      rw [two_mul_norm_sub_re_star_mul, unitModulusVec_scaPhaseSeq g₁ U₁ hv₀ n q,
        ← scaPhaseStep_apply, ← scaPhaseSeq_succ]; ring
    have hψ_zero : Tendsto (ψ ∘ seq) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff_tend
        (fun n ↦ by change 0 ≤ ψ (seq n); rw [hψ_seq n]; positivity) fun n ↦ by
          change ψ (seq n) ≤ _; rw [hψ_seq n]
          have hasc := phaseChannelGain_scaPhaseStep_sub g₁ U₁
            (unitModulusVec_scaPhaseSeq g₁ U₁ hv₀ n)
          rw [← scaPhaseSeq_succ] at hasc
          have hle := Finset.single_le_sum (f := fun r : ι ↦ ‖F (seq n) r‖ *
            ‖(seq (n + 1)).ofLp r - (seq n).ofLp r‖ ^ 2) (fun _ _ ↦ by positivity)
            (Finset.mem_univ q)
          have hsq0 : 0 ≤ ‖WithLp.toLp 2 (U₁ᴴ *ᵥ (seq (n + 1) - seq n).ofLp)‖ ^ 2 := sq_nonneg _
          linarith
    have hψ_vStar : ψ vStar = 0 :=
      eq_of_nhds_neBot (ClusterPt.mono (hψ_cont.continuousAt.mapClusterPt hvStar) hψ_zero)
    set y := F vStar q; set w := vStar.ofLp q
    have hw2 : w.re * w.re + w.im * w.im = 1 := by
      rw [← Complex.normSq_apply, ← Complex.sq_norm, hv_unit q, one_pow]
    have hy2 : y.re * y.re + y.im * y.im = ‖y‖ ^ 2 := by
      rw [← Complex.normSq_apply, ← Complex.sq_norm]
    have hsq_eq : ‖y - (‖y‖ : ℂ) * w‖ ^ 2 = ‖y‖ * ψ vStar := by
      change ‖y - (‖y‖ : ℂ) * w‖ ^ 2 = ‖y‖ * (2 * (‖y‖ - Complex.re (star y * w)))
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im]; nlinarith [hw2, hy2]
    rw [hψ_vStar, mul_zero] at hsq_eq
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_eq))
  exact ⟨hmono, ⟨_, hf_tend⟩, ⟨v₀Star, hcl₀⟩, hkkt_cl, fun vStar ↦
    ⟨fun htend ↦ hkkt_cl vStar htend.mapClusterPt,
     fun ⟨hcl, hiso, hne⟩ ↦ isolated_clusterPt_tendsto g₁ U₁ hv₀ hdiff_tend hcl hiso hne⟩⟩
end KKTAndConvergence

/-! ### Intended-Domain Multi-RIS Non-Vacuity Witness -/

private noncomputable def scaWitnessNet : RISNetwork 1 2 2 (fun _ ↦ 1) where
  g _ := WithLp.toLp 2 fun _ ↦ 2
  G l := Matrix.of fun _ m ↦ if m = l then 1 else 0
  h _ _ := WithLp.toLp 2 fun _ ↦ 1
  B := 1; σ := 1; ν := 1; P_B := 1; P_user _ := 1; P_R := 1; R_req _ := 0; P_max := 1

/-- Concrete multi-RIS witness ($L = 2, M = 2, N_1 = N_2 = 1$) with positive system parameters
exhibiting strict gain improvement and full iterate convergence of `scaPhaseSeq` to an isolated
non-degenerate KKT point of Eq. (12). -/
theorem exists_scaPhaseSeq_strict_gain_and_isolated_kkt_L2_M2 :
    ∃ (net : RISNetwork 1 2 2 (fun _ ↦ 1)) (x : Fin 2 → ℝ)
      (v₀ vStar : EuclideanSpace ℂ (RISIndex 2 (fun _ ↦ 1))),
      let g₁ := net.g 0
      let U₁ := stackedCascadedMatrix net x
      0 < net.B ∧ 0 < net.σ ∧ 0 < net.ν ∧ 0 < net.P_B ∧ 0 < net.P_user 0 ∧
        0 < net.P_R ∧ 0 ≤ net.R_req 0 ∧ 0 < net.P_max ∧
        BinaryOnOff x ∧ UnitModulusVec v₀ ∧
        phaseChannelGain g₁ U₁ v₀ < phaseChannelGain g₁ U₁ vStar ∧
        MapClusterPt vStar atTop (scaPhaseSeq g₁ U₁ v₀) ∧
        (∃ U ∈ 𝓝 vStar, ∀ w ∈ U, MapClusterPt w atTop (scaPhaseSeq g₁ U₁ v₀) → w = vStar) ∧
        (∀ q, localPhaseField g₁ U₁ vStar q ≠ 0) ∧
        Tendsto (scaPhaseSeq g₁ U₁ v₀) atTop (𝓝 vStar) ∧
        IsPhaseKKTPoint g₁ U₁ vStar (fun q ↦ -‖localPhaseField g₁ U₁ vStar q‖) := by
  let x₀ : Fin 2 → ℝ := fun _ ↦ 1
  let v₀ : EuclideanSpace ℂ (RISIndex 2 (fun _ ↦ 1)) := WithLp.toLp 2 fun _ ↦ -1
  let vStar : EuclideanSpace ℂ (RISIndex 2 (fun _ ↦ 1)) := WithLp.toLp 2 fun _ ↦ 1
  let g₁ := scaWitnessNet.g 0
  let U₁ := stackedCascadedMatrix scaWitnessNet x₀
  have hv₀ : UnitModulusVec v₀ := (unitModulusVec_iff v₀).mpr fun _ ↦ by simp [v₀]
  have hvec : ∀ (v : EuclideanSpace ℂ (RISIndex 2 (fun _ ↦ 1))) (m : Fin 2),
      (phaseChannelVec g₁ U₁ v).ofLp m = 2 + v.ofLp ⟨m, 0⟩ := fun v m ↦ by
    rw [phaseChannelVec_apply]
    simp [g₁, U₁, scaWitnessNet, x₀, stackedCascadedMatrix_apply, cascadedMatrix_apply,
      Matrix.mulVec, dotProduct, Fintype.sum_sigma]
  have hfield : ∀ (v : EuclideanSpace ℂ (RISIndex 2 (fun _ ↦ 1))) (q : RISIndex 2 (fun _ ↦ 1)),
      localPhaseField g₁ U₁ v q = 2 + v.ofLp q := by
    rintro v ⟨l, n⟩; fin_cases n
    rw [localPhaseField_apply, Matrix.mulVec, dotProduct]
    simp_rw [hvec]
    fin_cases l <;> simp [U₁, scaWitnessNet, x₀, stackedCascadedMatrix_apply, cascadedMatrix_apply]
  have hstep₀ : scaPhaseStep g₁ U₁ v₀ = vStar := by
    ext q; change (scaPhaseStep g₁ U₁ v₀).ofLp q = vStar.ofLp q
    rw [scaPhaseStep_apply, hfield, show (2 : ℂ) + v₀.ofLp q = 1 by simp [v₀]; norm_num,
      Complex.arg_one]; simp [vStar]
  have hstepStar : scaPhaseStep g₁ U₁ vStar = vStar := by
    ext q; change (scaPhaseStep g₁ U₁ vStar).ofLp q = vStar.ofLp q
    rw [scaPhaseStep_apply, hfield, show (2 : ℂ) + vStar.ofLp q = ((3 : ℝ) : ℂ) by
      simp [vStar]; norm_num, Complex.arg_ofReal_of_nonneg (by norm_num)]; simp [vStar]
  have hseq_succ : ∀ k : ℕ, scaPhaseSeq g₁ U₁ v₀ (k + 1) = vStar :=
    Nat.rec (by simp [hstep₀]) fun k ih ↦ by rw [scaPhaseSeq_succ, ih, hstepStar]
  have htend : Tendsto (scaPhaseSeq g₁ U₁ v₀) atTop (𝓝 vStar) :=
    tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
      rcases n with _ | k
      · omega
      · exact (hseq_succ k).symm⟩)
  have hgain₀ : phaseChannelGain g₁ U₁ v₀ = 2 := by
    rw [phaseChannelGain_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hvec, hvec]
    simp [v₀]; norm_num
  have hgainStar : phaseChannelGain g₁ U₁ vStar = 18 := by
    rw [phaseChannelGain_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hvec, hvec]
    simp [vStar]; norm_num
  refine ⟨scaWitnessNet, x₀, v₀, vStar,
    by simp [scaWitnessNet], by simp [scaWitnessNet], by simp [scaWitnessNet],
    by simp [scaWitnessNet], by simp [scaWitnessNet], by simp [scaWitnessNet],
    by simp [scaWitnessNet], by simp [scaWitnessNet],
    (binaryOnOff_iff x₀).mpr fun _ ↦ Or.inr rfl, hv₀, by linarith, htend.mapClusterPt,
    ⟨Set.univ, Filter.univ_mem, fun w _ hw ↦ eq_of_nhds_neBot (ClusterPt.mono hw htend)⟩,
    fun q ↦ by rw [hfield]; simp [vStar]; norm_num, htend,
    ((lemma2_sca_monotonicity_and_kkt g₁ U₁ hv₀).2.2.2.2 vStar).1 htend⟩

end Papers.arxiv_2005_00269
end
