module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Hideki Fukushima-Kimura, Satoshi
   Handa, Katsuhiro Kamakura, Yoshinori Kamijima, Kazushi Kawamura, Akira Sakai, "Mixing time
   and simulated annealing for the stochastic cellular automata", arXiv:2007.11287 (v5),
   https://arxiv.org/abs/2007.11287. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2007_11287.PinningMinimum
public import Papers.arxiv_2007_11287.SimulatedAnnealing
public import Papers.arxiv_2007_11287.TransportationMixing

/-!
# End-to-End Simulated Annealing Theorems and Intended-Domain Witnesses

Connects the diagonal-minimum ground-state characterization (`PinningMinimum`) directly to the
simulated annealing convergence theorems (`SimulatedAnnealing`) under the pinning-parameter
condition (`SatisfiesPinningCondition`), and provides a concrete joint-satisfiability witness
on a two-spin antiferromagnetic Ising model with external field.

## Main declarations

* `Papers.arxiv_2007_11287.tendsto_scaEquilibrium_uniformGroundStateDist_of_pinning`:
  equilibrium summability and convergence $\pi_{\beta_t, q}^{\mathrm{SCA}} \to
  \pi_\infty^{\mathrm{G}}$ directly under `SatisfiesPinningCondition`.
* `Papers.arxiv_2007_11287.tendsto_inhomog_scaMatrix_of_pinning`: full Theorem 3.2 simulated
  annealing convergence directly under `SatisfiesPinningCondition` and the logarithmic cooling
  schedule $\beta_t = \log t / \Gamma$.
* `Papers.arxiv_2007_11287.exists_joint_pinning_and_mixing_witness`: concrete non-degenerate
  two-spin antiferromagnetic Ising system jointly satisfying all hypotheses of Theorem 2.2 and
  Theorem 3.2.

## Source correspondence

`sca.tex` (`arXiv:2007.11287v5`):
* Theorem 3.2 (`\label{thm:SAforSCA}`, Eqs. 3.6–3.9):
  `tendsto_scaEquilibrium_uniformGroundStateDist_of_pinning`,
  `tendsto_inhomog_scaMatrix_of_pinning`.
-/

public section

open scoped BigOperators Matrix Topology
open Filter Finset ProbabilityTheory

namespace Papers.arxiv_2007_11287

section EndToEndSimulatedAnnealing

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Equilibrium variation summability and convergence
$\pi_{\beta_t, q}^{\mathrm{SCA}} \to \pi_\infty^{\mathrm{G}}$ directly from the pinning condition
(Eq. 1.13) for any monotone cooling schedule $\beta_t \to \infty$ (Theorem 3.2, first part). -/
theorem tendsto_scaEquilibrium_uniformGroundStateDist_of_pinning {J : Matrix V V ℝ}
    (hJ : J.IsSymm) (hdiag : ∀ x, J x x = 0) {C : Finset V} {q : V → ℝ}
    (hq : SatisfiesPinningCondition J C q) (h : V → ℝ) {β : ℕ → ℝ}
    (hβ_mono : Monotone β) (hβ_top : Tendsto β atTop atTop) :
    (Summable fun t ↦
      tvDistVec (scaEquilibrium (β (t + 1)) J h q) (scaEquilibrium (β t) J h q)) ∧
    Tendsto (fun t ↦ tvDistVec (scaEquilibrium (β t) J h q) (uniformGroundStateDist J h))
      atTop (𝓝 0) := by
  classical
  let F : ℕ :=
    2 ^ (univ.filter fun x : V ↦ q x = 0 ∧ h x = 0 ∧ ∀ y : V, J x y = 0).card
  have hF : 0 < F := Nat.two_pow_pos _
  have hmin_eq : minExtendedHamiltonian J h q =
      univ.inf' univ_nonempty fun p : (V → Bool) × (V → Bool) ↦
        extendedHamiltonian J h q p.1 p.2 :=
    le_antisymm
      ((le_inf'_iff _ _).mpr fun (p : (V → Bool) × (V → Bool)) _ ↦
        minExtendedHamiltonian_le J h q p.1 p.2)
      (le_minExtendedHamiltonian_iff.mpr fun σ τ ↦ inf'_le _ (mem_univ (σ, τ)))
  have hmin (σ : V → Bool) :
      (univ.filter fun τ : V → Bool ↦
        extendedHamiltonian J h q σ τ =
          univ.inf' univ_nonempty fun p : (V → Bool) × (V → Bool) ↦
            extendedHamiltonian J h q p.1 p.2).card =
        if σ ∈ groundStates J h then F else 0 := by
    simp_rw [← hmin_eq]
    by_cases hσ : σ ∈ groundStates J h
    · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hσ hnot]
      have hc := card_extendedHamiltonian_minimizers_of_mem_groundStates hJ hdiag hq h hσ
      convert hc
    · rw [ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hσ]
      rw [card_eq_zero, filter_eq_empty_iff]
      intro τ _ heq
      have hiff := (extendedHamiltonian_eq_min_iff hJ hdiag hq h σ τ).mp heq
      exact hσ hiff.1
  exact ⟨summable_tvDistVec_scaEquilibrium hβ_mono hβ_top J h q,
    tendsto_scaEquilibrium_uniformGroundStateDist hβ_top J h q hF hmin⟩

/-- Full simulated annealing convergence theorem (Theorem 3.2): under the pinning condition (Eq.
1.13) and logarithmic cooling schedule
$\beta_t = \log t / \Gamma$, the inhomogeneous SCA Markov chain converges uniformly over all
initial probability distributions to the uniform distribution $\pi_\infty^{\mathrm{G}}$ over
ground states. -/
theorem tendsto_inhomog_scaMatrix_of_pinning {J : Matrix V V ℝ}
    (hJ : J.IsSymm) (hdiag : ∀ x, J x x = 0) {C : Finset V} {q : V → ℝ}
    (hq : SatisfiesPinningCondition J C q) (h : V → ℝ) (hΓ : 0 < coolingConst J h q)
    {j : ℕ} (hj : 1 ≤ j) :
    Tendsto (fun t ↦ sSup {r : ℝ | ∃ μ, IsProbDist μ ∧
      r = tvDistVec
        (μ ᵥ* inhomogTransition (fun k ↦ scaMatrix (coolingSchedule (coolingConst J h q) k) J h q)
          j t)
        (uniformGroundStateDist J h)}) atTop (𝓝 0) := by
  classical
  have hq_nonneg : ∀ x, 0 ≤ q x := nonneg_of_satisfiesPinningCondition hJ hdiag hq
  let F : ℕ :=
    2 ^ (univ.filter fun x : V ↦ q x = 0 ∧ h x = 0 ∧ ∀ y : V, J x y = 0).card
  have hF : 0 < F := Nat.two_pow_pos _
  have hmin_eq : minExtendedHamiltonian J h q =
      univ.inf' univ_nonempty fun p : (V → Bool) × (V → Bool) ↦
        extendedHamiltonian J h q p.1 p.2 :=
    le_antisymm
      ((le_inf'_iff _ _).mpr fun (p : (V → Bool) × (V → Bool)) _ ↦
        minExtendedHamiltonian_le J h q p.1 p.2)
      (le_minExtendedHamiltonian_iff.mpr fun σ τ ↦ inf'_le _ (mem_univ (σ, τ)))
  have hmin (σ : V → Bool) :
      (univ.filter fun τ : V → Bool ↦
        extendedHamiltonian J h q σ τ =
          univ.inf' univ_nonempty fun p : (V → Bool) × (V → Bool) ↦
            extendedHamiltonian J h q p.1 p.2).card =
        if σ ∈ groundStates J h then F else 0 := by
    simp_rw [← hmin_eq]
    by_cases hσ : σ ∈ groundStates J h
    · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hσ hnot]
      have hc := card_extendedHamiltonian_minimizers_of_mem_groundStates hJ hdiag hq h hσ
      convert hc
    · rw [ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hσ]
      rw [card_eq_zero, filter_eq_empty_iff]
      intro τ _ heq
      have hiff := (extendedHamiltonian_eq_min_iff hJ hdiag hq h σ τ).mp heq
      exact hσ hiff.1
  exact tendsto_inhomog_scaMatrix_uniformGroundStateDist hJ hq_nonneg hΓ hF hmin hj

end EndToEndSimulatedAnnealing

section IntendedDomainWitness

/-- Non-degenerate intended-domain witness on a two-spin antiferromagnetic Ising model
($V = \mathrm{Fin}\,2$, $J_{0,1} = J_{1,0} = -1$, $h = (1/2, 0)$, $q = (1/2, 1/2)$,
$C = \emptyset$): all hypotheses of Theorem 2.2 (at $\beta = 1/10$) and Theorem 3.2 (pinning
condition and $0 < \Gamma$) are jointly satisfied, with unique ground state `(true, false)`. -/
theorem exists_joint_pinning_and_mixing_witness :
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else -1
    let h : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 2 else 0
    let q : Fin 2 → ℝ := fun _ ↦ 1 / 2
    J.IsSymm ∧
    (∀ x, J x x = 0) ∧
    SatisfiesPinningCondition J ∅ q ∧
    0 < coolingConst J h q ∧
    0 < scaHighTempContractionRate (1 / 10) J q ∧
    scaHighTempContractionRate (1 / 10) J q < 1 ∧
    groundStates J h = {![true, false]} := by
  intro J h q
  have hJ : J.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [J]
  have hdiag : ∀ x, J x x = 0 := fun x ↦ by simp [J]
  have hHerm : (-J).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hJ.neg
  have hsup_le : sSup (spectrum ℝ (-J)) ≤ 1 := by
    rw [hHerm.spectrum_real_eq_range_eigenvalues]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨i, rfl⟩
    let v := hHerm.eigenvectorBasis i
    have hmul := hHerm.mulVec_eigenvectorBasis i
    have h0 : v.ofLp 1 = hHerm.eigenvalues i * v.ofLp 0 := by
      have := congrFun hmul 0
      simpa [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two, J] using this
    have h1 : v.ofLp 0 = hHerm.eigenvalues i * v.ofLp 1 := by
      have := congrFun hmul 1
      simpa [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two, J] using this
    have hne : v ≠ 0 := hHerm.eigenvectorBasis.orthonormal.ne_zero i
    have hsq : hHerm.eigenvalues i ^ 2 = 1 := by
      by_cases hv0 : v.ofLp 0 = 0
      · have hv1 : v.ofLp 1 ≠ 0 := by
          intro hv1
          apply hne
          ext k; fin_cases k <;> simp [hv0, hv1]
        have h1' : v.ofLp 1 = hHerm.eigenvalues i ^ 2 * v.ofLp 1 := by
          calc v.ofLp 1 = hHerm.eigenvalues i * v.ofLp 0 := h0
            _ = hHerm.eigenvalues i * (hHerm.eigenvalues i * v.ofLp 1) := by rw [h1]
            _ = hHerm.eigenvalues i ^ 2 * v.ofLp 1 := by ring
        exact mul_right_cancel₀ hv1 (by linarith)
      · have h0' : v.ofLp 0 = hHerm.eigenvalues i ^ 2 * v.ofLp 0 := by
          calc v.ofLp 0 = hHerm.eigenvalues i * v.ofLp 1 := h1
            _ = hHerm.eigenvalues i * (hHerm.eigenvalues i * v.ofLp 0) := by rw [h0]
            _ = hHerm.eigenvalues i ^ 2 * v.ofLp 0 := by ring
        exact mul_right_cancel₀ hv0 (by linarith)
    nlinarith
  have hpin : SatisfiesPinningCondition J ∅ q := by
    rw [satisfiesPinningCondition_iff]
    intro x
    simp only [notMem_empty, ↓reduceIte, q]
    linarith
  have hΓ : 0 < coolingConst J h q := by
    simp [coolingConst_apply, coolingSiteConst_apply, Fin.sum_univ_two, J, h, q]
    norm_num
  have hr_eq : scaHighTempContractionRate (1 / 10) J q =
      Real.tanh (1 / 40) + Real.tanh (1 / 20) := by
    have h0 : Real.tanh ((1 / 10 : ℝ) * q 0 / 2) +
        ∑ y : Fin 2, Real.tanh ((1 / 10 : ℝ) * |J 0 y| / 2) =
        Real.tanh (1 / 40) + Real.tanh (1 / 20) := by
      simp [Fin.sum_univ_two, J, q]; ring_nf
    have h1 : Real.tanh ((1 / 10 : ℝ) * q 1 / 2) +
        ∑ y : Fin 2, Real.tanh ((1 / 10 : ℝ) * |J 1 y| / 2) =
        Real.tanh (1 / 40) + Real.tanh (1 / 20) := by
      simp [Fin.sum_univ_two, J, q]; ring_nf
    refine le_antisymm ?_ ?_
    · rw [scaHighTempContractionRate_def]
      refine sup'_le _ _ fun x _ ↦ ?_
      fin_cases x
      · exact h0.le
      · exact h1.le
    · rw [← h0]
      exact le_scaHighTempContractionRate (1 / 10) J q 0
  have htanh_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
    rw [Real.tanh_eq_sinh_div_cosh]
    refine div_pos ?_ (Real.cosh_pos _)
    rw [Real.sinh_eq]
    have hexp : Real.exp (-x) < Real.exp x := Real.exp_lt_exp.mpr (by linarith)
    linarith
  have hr_pos : 0 < scaHighTempContractionRate (1 / 10) J q := by
    rw [hr_eq]
    exact add_pos (htanh_pos (by norm_num)) (htanh_pos (by norm_num))
  have htanh_lt {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 6) : Real.tanh x < x := by
    rw [Real.tanh_eq_sinh_div_cosh, div_lt_iff₀ (Real.cosh_pos _), Real.sinh_eq, Real.cosh_eq]
    have hxp : Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 := by
      have hb := Real.exp_bound (x := x) (by rw [abs_of_pos hx0]; linarith) (n := 4) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
        Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, div_one, abs_of_pos hx0] at hb
      have hle := (abs_le.mp hb).2
      have h4 : 0 < x ^ 4 := pow_pos hx0 4
      linarith
    have hxm : 1 - x + x ^ 2 / 2 - x ^ 3 / 6 - x ^ 4 ≤ Real.exp (-x) := by
      have hb := Real.exp_bound (x := -x) (by rw [abs_neg, abs_of_pos hx0]; linarith)
        (n := 4) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
        Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, div_one, abs_neg, abs_of_pos hx0] at hb
      have hle := (abs_le.mp hb).1
      have hpow2 : (-x) ^ 2 = x ^ 2 := by ring
      have hpow3 : (-x) ^ 3 = -x ^ 3 := by ring
      rw [hpow2, hpow3] at hle
      have h4 : 0 < x ^ 4 := pow_pos hx0 4
      linarith
    have h2pos : 0 < x ^ 2 := sq_pos_of_pos hx0
    have h3pos : 0 < x ^ 3 := pow_pos hx0 3
    have h4pos : 0 < x ^ 4 := pow_pos hx0 4
    have hprod2 : x * x ^ 2 = x ^ 3 := by ring
    have hprod4 : x * x ^ 4 = x ^ 5 := by ring
    nlinarith
  have hr_lt : scaHighTempContractionRate (1 / 10) J q < 1 := by
    rw [hr_eq]
    have ht1 : Real.tanh (1 / 40 : ℝ) < 1 / 40 := htanh_lt (by norm_num) (by norm_num)
    have ht2 : Real.tanh (1 / 20 : ℝ) < 1 / 20 := htanh_lt (by norm_num) (by norm_num)
    linarith
  have hgs : groundStates J h = {![true, false]} := by
    have hH (σ : Fin 2 → Bool) :
        isingHamiltonian J h σ =
          isingSpin (σ 0) * isingSpin (σ 1) - (1 / 2 : ℝ) * isingSpin (σ 0) := by
      simp [isingHamiltonian_def, Fin.sum_univ_two, J, h]; ring
    have hmin_eq : minHamiltonian J h = -3 / 2 := by
      refine le_antisymm ?_ (le_minHamiltonian_iff.mpr fun σ ↦ ?_)
      · calc minHamiltonian J h ≤ isingHamiltonian J h ![true, false] :=
              minHamiltonian_le J h ![true, false]
          _ = -3 / 2 := by rw [hH]; simp; norm_num
      · rw [hH]
        rcases Bool.eq_false_or_eq_true (σ 0) with h0 | h0 <;>
          rcases Bool.eq_false_or_eq_true (σ 1) with h1 | h1 <;>
          simp [h0, h1] <;> norm_num
    ext σ
    simp only [mem_groundStates_iff, mem_singleton, hH, hmin_eq]
    constructor
    · intro heq
      ext i; fin_cases i
      · rcases Bool.eq_false_or_eq_true (σ 0) with h0 | h0 <;>
          rcases Bool.eq_false_or_eq_true (σ 1) with h1 | h1 <;>
          simp [h0, h1] at heq ⊢ <;> norm_num at heq
      · rcases Bool.eq_false_or_eq_true (σ 0) with h0 | h0 <;>
          rcases Bool.eq_false_or_eq_true (σ 1) with h1 | h1 <;>
          simp [h0, h1] at heq ⊢ <;> norm_num at heq
    · rintro rfl; simp; norm_num
  exact ⟨hJ, hdiag, hpin, hΓ, hr_pos, hr_lt, hgs⟩

end IntendedDomainWitness

end Papers.arxiv_2007_11287
