module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yutong Zhang, Boya Di, Hongliang Zhang,
   Jinlong Lin, Yonghui Li, Lingyang Song, "Beyond Cell-free MIMO: Energy Efficient
   Reconfigurable Intelligent Surface Aided Cell-free MIMO Communications", arXiv:2011.08473
   (v1), https://arxiv.org/abs/2011.08473. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2011_08473.WeierstrassStationarity

import Mathlib.Topology.Order.MonotoneConvergence

/-!
# RIS Phase Quantization, Coordinate Sweep, EEM Convergence, and Benchmark Witness

This module formalizes nearest-point $b$-bit discrete RIS phase quantization, closed-form and
coordinate-wise discrete phase sweeps, configuration-space search complexity counts, global
boundedness and monotone sequence convergence for alternating EEM iterates, and a concrete
non-degenerate multi-BS multi-RIS multi-user intended-domain witness under standard Lean axioms
(`arXiv:2011.08473v1`). Feasible-set compactness, maximizer existence, and concrete callback-free
alternating EEM trajectory convergence are formalized in `Papers.arxiv_2011_08473.EEMAlgorithm`.

## Main declarations

* **Discrete Phase Quantization & Search Complexity**: `discretePhaseSet_nonempty`,
  `phaseChordalDistSq`, `IsNearestDiscretePhase`, `exists_nearestDiscretePhase`,
  `quantizePhaseIndex`, `quantizePhase`, `isNearestDiscretePhase_quantizePhase`,
  `quantizePhase_eq_self_of_mem`, `quantizePhaseIndex_eq_of_lt`, `risPhaseConfigMatrix`,
  `isFeasibleRIS_risPhaseConfigMatrix`, `arctanBranchZeroPi`, `risQuantizedArctanUpdate`,
  `isFeasibleRIS_risQuantizedArctanUpdate`, `risQuantizedArctanUpdate_exact_grid`,
  `card_risElemIndex`, `card_risConfigSpace`, `risCoordSweep_numUpdates`.
* **Coordinate-Sweep Discrete Minimization**: `risCoordMinUpdate`, `risCoordMinUpdate_le_update`,
  `risCoordMinUpdate_le_self`, `risCoordSweep`, `risCoordSweep_le_self`, `IsCoordLocalMin`,
  `risCoordSweepIter`, `risCoordSweepIter_antitone`, `exists_risCoordSweepIter_localMin`.
* **Alternating EEM Boundedness & Convergence**: `eem_iteration_nondecreasing`,
  `eem_energyEfficiency_iteration_nondecreasing`, `eem_sequence_monotone`,
  `eem_sequence_tendsto_of_bddAbove`, `eem_sequence_exists_stopping_step`,
  `bddAbove_energyEfficiency_of_isFeasibleHBF`, `eem_energyEfficiency_sequence_tendsto`,
  `eem_energyEfficiency_exists_stopping_step`.
* **Intended-Domain Witness**: `benchmarkHD`, `benchmarkHRU`, `benchmarkHBR`, `benchmarkTheta`,
  `benchmarkQ`, `benchmarkH`, `benchmarkPower`, `benchmarkVD`, `exists_intended_domain_witness`.

## Source correspondence

* `arXiv:2011.08473v1`, Section IV-B & Algorithm 2 (lines 491–516): nearest-point
  discrete phase quantization onto `discretePhaseSet` and sequential coordinate sweep over
  $(m, l) \in \mathrm{Fin}\ M \times \mathrm{Fin}\ L$.
* `arXiv:2011.08473v1`, Section IV-C and Section V-A (lines 518–555): alternating EEM algorithm
  monotonicity, bounded convergence, finite-$\varepsilon$ stopping termination, and $M L$ vs.
  $2^{b M L}$ search complexity counts.

## Formalization notes

None in the results proved in this module; see `Papers.arxiv_2011_08473.EEMAlgorithm` for
feasible-set compactness, subproblem and joint maximizer existence, and concrete alternating EEM
trajectory convergence.
-/

public section

namespace Papers.arxiv_2011_08473

open scoped Matrix ComplexConjugate

/-! ### Nearest-Point Discrete Phase Quantization, Coordinate Sweep, and Search-Space Complexity -/

/-- The finite set of $b$-bit discrete phase shifts is always non-empty. -/
theorem discretePhaseSet_nonempty (b : ℕ) : (discretePhaseSet b).Nonempty := by
  rw [← Finset.card_pos, card_discretePhaseSet]; positivity

/-- Circular chordal distance squared between unit-modulus RIS responses
$|e^{j\theta} - e^{j\phi}|^2 = 2 - 2\cos(\theta - \phi)$, respecting $2\pi$-periodicity. -/
noncomputable def phaseChordalDistSq (θ φ : ℝ) : ℝ :=
  ‖risElementResponse θ - risElementResponse φ‖ ^ 2
theorem phaseChordalDistSq_def (θ φ : ℝ) :
    phaseChordalDistSq θ φ = ‖risElementResponse θ - risElementResponse φ‖ ^ 2 := by rfl

theorem phaseChordalDistSq_nonneg (θ φ : ℝ) : 0 ≤ phaseChordalDistSq θ φ :=
  sq_nonneg _

theorem phaseChordalDistSq_eq_two_sub_two_cos (θ φ : ℝ) :
    phaseChordalDistSq θ φ = 2 - 2 * Real.cos (θ - φ) := by
  have hdiff : risElementResponse θ - risElementResponse φ =
      ((Real.cos θ - Real.cos φ : ℝ) : ℂ) + ((Real.sin θ - Real.sin φ : ℝ) : ℂ) * Complex.I := by
    rw [risElementResponse_def, risElementResponse_def, mul_comm Complex.I (θ : ℂ),
      mul_comm Complex.I (φ : ℂ), Complex.exp_mul_I, Complex.exp_mul_I]
    apply Complex.ext <;> simp
  have hsq : ‖risElementResponse θ - risElementResponse φ‖ ^ 2 =
      (Real.cos θ - Real.cos φ) ^ 2 + (Real.sin θ - Real.sin φ) ^ 2 := by
    rw [hdiff, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
      zero_add]
    ring
  rw [phaseChordalDistSq_def, hsq]
  have hid : (Real.cos θ - Real.cos φ) ^ 2 + (Real.sin θ - Real.sin φ) ^ 2 =
      (Real.cos θ ^ 2 + Real.sin θ ^ 2) + (Real.cos φ ^ 2 + Real.sin φ ^ 2) -
        2 * (Real.cos θ * Real.cos φ + Real.sin θ * Real.sin φ) := by ring
  rw [hid, Real.cos_sq_add_sin_sq, Real.cos_sq_add_sin_sq, ← Real.cos_sub]
  ring

theorem phaseChordalDistSq_eq_zero_iff (θ φ : ℝ) :
    phaseChordalDistSq θ φ = 0 ↔ risElementResponse θ = risElementResponse φ := by
  rw [phaseChordalDistSq_def, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-- Predicate asserting that $\theta_q$ is a nearest quantized phase in `discretePhaseSet b` to a
continuous phase $\theta \in \mathbb{R}$ on the unit circle (minimizing chordal distance
$\|e^{j\theta} - e^{j\theta_q}\|^2$). -/
def IsNearestDiscretePhase (b : ℕ) (θ θ_q : ℝ) : Prop :=
  θ_q ∈ discretePhaseSet b ∧
    ∀ φ ∈ discretePhaseSet b, phaseChordalDistSq θ θ_q ≤ phaseChordalDistSq θ φ
theorem isNearestDiscretePhase_def (b : ℕ) (θ θ_q : ℝ) :
    IsNearestDiscretePhase b θ θ_q ↔
      θ_q ∈ discretePhaseSet b ∧
        ∀ φ ∈ discretePhaseSet b, phaseChordalDistSq θ θ_q ≤ phaseChordalDistSq θ φ := by rfl

/-- Existence of a nearest $b$-bit quantized phase index $i \in \{0, \dots, 2^b - 1\}$ for every
continuous phase $\theta \in \mathbb{R}$ on the unit circle. -/
theorem exists_nearestDiscretePhase (b : ℕ) (θ : ℝ) :
    ∃ i : Fin (2 ^ b), IsNearestDiscretePhase b θ (discretePhaseShift b i.val) := by
  obtain ⟨θ_q, hmem, hmin⟩ := Finset.exists_min_image (discretePhaseSet b)
    (fun φ ↦ phaseChordalDistSq θ φ) (discretePhaseSet_nonempty b)
  obtain ⟨i, hi, rfl⟩ := (mem_discretePhaseSet_iff b θ_q).mp hmem
  exact ⟨⟨i, hi⟩, hmem, hmin⟩

/-- Nearest-neighbor $b$-bit quantization index selector for a continuous phase $\theta$. -/
noncomputable def quantizePhaseIndex (b : ℕ) (θ : ℝ) : Fin (2 ^ b) :=
  (exists_nearestDiscretePhase b θ).choose

/-- Nearest-neighbor $b$-bit quantized phase shift in `discretePhaseSet b`. -/
noncomputable def quantizePhase (b : ℕ) (θ : ℝ) : ℝ :=
  discretePhaseShift b (quantizePhaseIndex b θ).val
theorem quantizePhase_def (b : ℕ) (θ : ℝ) :
    quantizePhase b θ = discretePhaseShift b (quantizePhaseIndex b θ).val := by rfl

theorem isNearestDiscretePhase_quantizePhase (b : ℕ) (θ : ℝ) :
    IsNearestDiscretePhase b θ (quantizePhase b θ) := (exists_nearestDiscretePhase b θ).choose_spec

theorem quantizePhase_eq_self_of_mem {b : ℕ} {θ : ℝ} (hθ : θ ∈ discretePhaseSet b) :
    quantizePhase b θ = θ := by
  have hmin := (isNearestDiscretePhase_quantizePhase b θ).2 θ hθ
  have h0 : phaseChordalDistSq θ θ = 0 := (phaseChordalDistSq_eq_zero_iff θ θ).mpr rfl
  have hq0 : phaseChordalDistSq θ (quantizePhase b θ) = 0 :=
    le_antisymm (hmin.trans_eq h0) (phaseChordalDistSq_nonneg _ _)
  have hexp := (phaseChordalDistSq_eq_zero_iff θ (quantizePhase b θ)).mp hq0
  obtain ⟨i, hi, rfl⟩ := (mem_discretePhaseSet_iff b θ).mp hθ
  set j := quantizePhaseIndex b (discretePhaseShift b i)
  have hexp' : Complex.exp (Complex.I * (discretePhaseShift b j.val : ℂ)) =
      Complex.exp (Complex.I * (discretePhaseShift b i : ℂ)) := by
    simpa [quantizePhase_def, risElementResponse_def] using hexp.symm
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp'
  have hre : discretePhaseShift b j.val = discretePhaseShift b i + (n : ℝ) * (2 * Real.pi) := by
    have hmul := congrArg Complex.im hn
    simpa [Complex.add_im, Complex.mul_im] using hmul
  have hj0 := discretePhaseShift_nonneg b j.val
  have hj2 := discretePhaseShift_lt_two_pi j.isLt
  have hi0 := discretePhaseShift_nonneg b i
  have hi2 := discretePhaseShift_lt_two_pi hi
  have hlt1 : (-1 : ℤ) < n := by
    by_contra hle
    have hnle : (n : ℝ) ≤ -1 := by exact_mod_cast not_lt.mp hle
    nlinarith [Real.pi_pos]
  have hlt2 : n < (1 : ℤ) := by
    by_contra hge
    have hnge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast not_lt.mp hge
    nlinarith [Real.pi_pos]
  have hn0 : n = 0 := by omega
  subst hn0
  simp only [Int.cast_zero, zero_mul, add_zero] at hre
  exact hre

theorem quantizePhaseIndex_eq_of_lt {b i : ℕ} (hi : i < 2 ^ b) :
    quantizePhaseIndex b (discretePhaseShift b i) = ⟨i, hi⟩ := by
  ext
  have hmem : discretePhaseShift b i ∈ discretePhaseSet b :=
    (mem_discretePhaseSet_iff b (discretePhaseShift b i)).mpr ⟨i, hi, rfl⟩
  have hval := quantizePhase_eq_self_of_mem hmem
  rw [quantizePhase_def] at hval
  exact discretePhaseShift_injective b hval

/-- Diagonal RIS phase-shift matrix associated with a $b$-bit index assignment `idx`. -/
noncomputable def risPhaseConfigMatrix {M L : ℕ} (b : ℕ)
    (idx : Fin M × Fin L → Fin (2 ^ b)) : Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ :=
  phaseShiftMatrix (fun ml ↦ discretePhaseShift b (idx ml).val)
theorem risPhaseConfigMatrix_def {M L : ℕ} (b : ℕ) (idx : Fin M × Fin L → Fin (2 ^ b)) :
    risPhaseConfigMatrix b idx =
      phaseShiftMatrix (fun ml ↦ discretePhaseShift b (idx ml).val) := by rfl

theorem isFeasibleRIS_risPhaseConfigMatrix {M L : ℕ} (b : ℕ)
    (idx : Fin M × Fin L → Fin (2 ^ b)) : IsFeasibleRIS b (risPhaseConfigMatrix b idx) :=
  ⟨idx, rfl⟩

/-- Branch of $\arctan \chi$ lying in $[0, \pi)$: $\arctan \chi$ for $\chi \ge 0$ and
$\arctan \chi + \pi$ for $\chi < 0$, so that $2\alpha \in [0, 2\pi)$. -/
noncomputable def arctanBranchZeroPi (χ : ℝ) : ℝ :=
  if χ < 0 then Real.arctan χ + Real.pi else Real.arctan χ
theorem arctanBranchZeroPi_def (χ : ℝ) :
    arctanBranchZeroPi χ = if χ < 0 then Real.arctan χ + Real.pi else Real.arctan χ := by rfl

theorem arctanBranchZeroPi_mem_Ico (χ : ℝ) :
    0 ≤ arctanBranchZeroPi χ ∧ arctanBranchZeroPi χ < Real.pi := by
  rw [arctanBranchZeroPi_def]
  split_ifs with hlt
  · refine ⟨by linarith [Real.neg_pi_div_two_lt_arctan χ, Real.pi_pos], ?_⟩
    have hlt0 : Real.arctan χ < 0 := Real.arctan_lt_zero.mpr hlt
    linarith
  · exact ⟨Real.arctan_nonneg.mpr (le_of_not_gt hlt),
      (Real.arctan_lt_pi_div_two χ).trans (by linarith [Real.pi_pos])⟩

theorem tan_arctanBranchZeroPi (χ : ℝ) : Real.tan (arctanBranchZeroPi χ) = χ := by
  rw [arctanBranchZeroPi_def]
  split_ifs with hlt
  · rw [Real.tan_add_pi, Real.tan_arctan]
  · exact Real.tan_arctan χ

theorem two_mul_arctanBranchZeroPi_tan_half {θ : ℝ} (h0 : 0 ≤ θ) (h2pi : θ < 2 * Real.pi)
    (hcos : Real.cos (θ / 2) ≠ 0) :
    2 * arctanBranchZeroPi (Real.tan (θ / 2)) = θ := by
  rw [arctanBranchZeroPi_def]
  have hpi : θ ≠ Real.pi := fun h ↦ by simp [h, Real.cos_pi_div_two] at hcos
  rcases lt_or_gt_of_ne hpi with hlt | hgt
  · have htan_nn : 0 ≤ Real.tan (θ / 2) :=
      Real.tan_nonneg_of_nonneg_of_le_pi_div_two (by linarith) (by linarith)
    split_ifs with hlt0
    · exact False.elim ((not_lt.mpr htan_nn) hlt0)
    · rw [Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith)]; ring
  · have htan_neg : Real.tan (θ / 2) < 0 := by
      have hsin_pos : 0 < Real.sin (θ / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hcos_neg : Real.cos (θ / 2) < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith)
        (by linarith [Real.pi_pos])
      rw [Real.tan_eq_sin_div_cos]
      exact div_neg_of_pos_of_neg hsin_pos hcos_neg
    have hsub : Real.tan (θ / 2) = Real.tan (θ / 2 - Real.pi) := by
      rw [← Real.tan_add_pi (θ / 2 - Real.pi), sub_add_cancel]
    split_ifs
    rw [hsub, Real.arctan_tan (by linarith) (by linarith)]; ring

/-- Single-element RIS phase update mapping a candidate Weierstrass root $\chi \in \mathbb{R}$ at
element $(m, l)$ to $\theta^\star = 2\,\mathrm{arctanBranchZeroPi}(\chi) \in [0, 2\pi)$ and
quantizing to `quantizePhaseIndex`. -/
noncomputable def risQuantizedArctanUpdate {M L : ℕ} (b : ℕ)
    (idx : Fin M × Fin L → Fin (2 ^ b)) (ml : Fin M × Fin L) (χ : ℝ) :
    Fin M × Fin L → Fin (2 ^ b) :=
  Function.update idx ml (quantizePhaseIndex b (2 * arctanBranchZeroPi χ))
theorem risQuantizedArctanUpdate_def {M L : ℕ} (b : ℕ)
    (idx : Fin M × Fin L → Fin (2 ^ b)) (ml : Fin M × Fin L) (χ : ℝ) :
    risQuantizedArctanUpdate b idx ml χ =
      Function.update idx ml (quantizePhaseIndex b (2 * arctanBranchZeroPi χ)) := by rfl

theorem isFeasibleRIS_risQuantizedArctanUpdate {M L : ℕ} (b : ℕ)
    (idx : Fin M × Fin L → Fin (2 ^ b)) (ml : Fin M × Fin L) (χ : ℝ) :
    IsFeasibleRIS b (risPhaseConfigMatrix b (risQuantizedArctanUpdate b idx ml χ)) :=
  isFeasibleRIS_risPhaseConfigMatrix b _

theorem risQuantizedArctanUpdate_exact_grid {M L : ℕ} (b : ℕ)
    (idx : Fin M × Fin L → Fin (2 ^ b)) (ml : Fin M × Fin L) {i : ℕ} (hi : i < 2 ^ b)
    (hcos : Real.cos (discretePhaseShift b i / 2) ≠ 0) :
    risQuantizedArctanUpdate b idx ml (Real.tan (discretePhaseShift b i / 2)) ml = ⟨i, hi⟩ := by
  rw [risQuantizedArctanUpdate_def, Function.update_self,
    two_mul_arctanBranchZeroPi_tan_half (discretePhaseShift_nonneg b i)
      (discretePhaseShift_lt_two_pi hi) hcos,
    quantizePhaseIndex_eq_of_lt hi]

/-- Per-sweep element count $|\mathrm{Fin}\ M \times \mathrm{Fin}\ L| = M L$, independent of $b$. -/
theorem card_risElemIndex (M L : ℕ) : Fintype.card (Fin M × Fin L) = M * L := by simp

/-- Exhaustive discrete RIS configuration space cardinality
$|\mathrm{Fin}\ M \times \mathrm{Fin}\ L \to \mathrm{Fin}\ (2^b)| = 2^{b M L}$. -/
theorem card_risConfigSpace (M L b : ℕ) :
    Fintype.card (Fin M × Fin L → Fin (2 ^ b)) = 2 ^ (b * (M * L)) := by simp [pow_mul]

private theorem exists_min_coordUpdate {M L : ℕ} (b : ℕ)
    (J : (Fin M × Fin L → Fin (2 ^ b)) → ℝ)
    (idx : Fin M × Fin L → Fin (2 ^ b)) (ml : Fin M × Fin L) :
    ∃ i_star : Fin (2 ^ b),
      ∀ i : Fin (2 ^ b), J (Function.update idx ml i_star) ≤ J (Function.update idx ml i) := by
  obtain ⟨i_star, _, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun i ↦ J (Function.update idx ml i)) ⟨⟨0, by positivity⟩, Finset.mem_univ _⟩
  exact ⟨i_star, fun i ↦ hmin i (Finset.mem_univ i)⟩

/-- Coordinate-wise discrete phase minimization update at RIS element $(m, l)$ with tie-breaking in
favor of the current index when no strict reduction of $J$ occurs. -/
noncomputable def risCoordMinUpdate {M L : ℕ} (b : ℕ)
    (J : (Fin M × Fin L → Fin (2 ^ b)) → ℝ)
    (idx : Fin M × Fin L → Fin (2 ^ b)) (ml : Fin M × Fin L) :
    Fin M × Fin L → Fin (2 ^ b) :=
  let cand := Function.update idx ml (exists_min_coordUpdate b J idx ml).choose
  if J cand < J idx then cand else idx

theorem risCoordMinUpdate_le_update {M L : ℕ} (b : ℕ)
    (J : (Fin M × Fin L → Fin (2 ^ b)) → ℝ)
    (idx : Fin M × Fin L → Fin (2 ^ b)) (ml : Fin M × Fin L) (i : Fin (2 ^ b)) :
    J (risCoordMinUpdate b J idx ml) ≤ J (Function.update idx ml i) := by
  dsimp only [risCoordMinUpdate]
  have hmin := (exists_min_coordUpdate b J idx ml).choose_spec i
  have hself : J (Function.update idx ml (exists_min_coordUpdate b J idx ml).choose) ≤ J idx := by
    simpa using (exists_min_coordUpdate b J idx ml).choose_spec (idx ml)
  split_ifs with hlt
  · exact hmin
  · linarith

theorem risCoordMinUpdate_le_self {M L : ℕ} (b : ℕ)
    (J : (Fin M × Fin L → Fin (2 ^ b)) → ℝ)
    (idx : Fin M × Fin L → Fin (2 ^ b)) (ml : Fin M × Fin L) :
    J (risCoordMinUpdate b J idx ml) ≤ J idx := by
  simpa using risCoordMinUpdate_le_update b J idx ml (idx ml)

/-- Sequential coordinate sweep updating each RIS element in `elems` via `risCoordMinUpdate`. -/
noncomputable def risCoordSweep {M L : ℕ} (b : ℕ) (J : (Fin M × Fin L → Fin (2 ^ b)) → ℝ)
    (elems : List (Fin M × Fin L)) (idx : Fin M × Fin L → Fin (2 ^ b)) :
    Fin M × Fin L → Fin (2 ^ b) := elems.foldl (risCoordMinUpdate b J) idx

theorem risCoordSweep_le_self {M L : ℕ} (b : ℕ) (J : (Fin M × Fin L → Fin (2 ^ b)) → ℝ)
    (elems : List (Fin M × Fin L)) (idx : Fin M × Fin L → Fin (2 ^ b)) :
    J (risCoordSweep b J elems idx) ≤ J idx := by
  induction elems generalizing idx with
  | nil => exact le_rfl
  | cons hd tl ih =>
    exact (ih (risCoordMinUpdate b J idx hd)).trans (risCoordMinUpdate_le_self b J idx hd)

private theorem risCoordSweep_lt_or_eq_localMin_on {M L : ℕ} (b : ℕ)
    (J : (Fin M × Fin L → Fin (2 ^ b)) → ℝ) (elems : List (Fin M × Fin L))
    (idx : Fin M × Fin L → Fin (2 ^ b)) :
    J (risCoordSweep b J elems idx) < J idx ∨
      (risCoordSweep b J elems idx = idx ∧
        ∀ ml ∈ elems, ∀ i : Fin (2 ^ b), J idx ≤ J (Function.update idx ml i)) := by
  induction elems generalizing idx with
  | nil => exact Or.inr ⟨rfl, fun _ hmem ↦ False.elim (List.not_mem_nil hmem)⟩
  | cons hd tl ih =>
    simp only [risCoordSweep, List.foldl_cons]
    by_cases hlt : J (risCoordMinUpdate b J idx hd) < J idx
    · exact Or.inl ((risCoordSweep_le_self b J tl _).trans_lt hlt)
    · have hEq : risCoordMinUpdate b J idx hd = idx := by
        dsimp only [risCoordMinUpdate] at hlt ⊢
        split_ifs at hlt ⊢ with hc
        · exact False.elim (hlt hc)
        · rfl
      have hhd : ∀ i : Fin (2 ^ b), J idx ≤ J (Function.update idx hd i) := fun i ↦
        (congrArg J hEq.symm).le.trans (risCoordMinUpdate_le_update b J idx hd i)
      rw [hEq]
      rcases ih idx with hlt_tl | ⟨hEq_tl, htl⟩
      · exact Or.inl hlt_tl
      · refine Or.inr ⟨hEq_tl, fun ml hmem i ↦ ?_⟩
        rcases List.mem_cons.mp hmem with rfl | hmem_tl
        · exact hhd i
        · exact htl ml hmem_tl i

/-- Coordinate-wise discrete local optimality of an RIS phase configuration `idx` with respect to
objective $J$: no single-element $b$-bit phase change strictly decreases $J$. -/
def IsCoordLocalMin {M L : ℕ} (b : ℕ) (J : (Fin M × Fin L → Fin (2 ^ b)) → ℝ)
    (idx : Fin M × Fin L → Fin (2 ^ b)) : Prop :=
  ∀ (ml : Fin M × Fin L) (i : Fin (2 ^ b)), J idx ≤ J (Function.update idx ml i)
theorem isCoordLocalMin_def {M L : ℕ} (b : ℕ) (J : (Fin M × Fin L → Fin (2 ^ b)) → ℝ)
    (idx : Fin M × Fin L → Fin (2 ^ b)) :
    IsCoordLocalMin b J idx ↔
      ∀ (ml : Fin M × Fin L) (i : Fin (2 ^ b)), J idx ≤ J (Function.update idx ml i) := by rfl

/-- Iterated full coordinate sweeps over all $M \times L$ RIS elements starting from `idx₀`. -/
noncomputable def risCoordSweepIter {M L : ℕ} (b : ℕ) (J : (Fin M × Fin L → Fin (2 ^ b)) → ℝ)
    (idx₀ : Fin M × Fin L → Fin (2 ^ b)) : ℕ → (Fin M × Fin L → Fin (2 ^ b))
  | 0 => idx₀
  | n + 1 =>
    risCoordSweep b J (Finset.univ : Finset (Fin M × Fin L)).toList
      (risCoordSweepIter b J idx₀ n)

@[simp] theorem risCoordSweepIter_zero {M L : ℕ} (b : ℕ)
    (J : (Fin M × Fin L → Fin (2 ^ b)) → ℝ) (idx₀ : Fin M × Fin L → Fin (2 ^ b)) :
    risCoordSweepIter b J idx₀ 0 = idx₀ := by rfl

@[simp] theorem risCoordSweepIter_succ {M L : ℕ} (b : ℕ)
    (J : (Fin M × Fin L → Fin (2 ^ b)) → ℝ) (idx₀ : Fin M × Fin L → Fin (2 ^ b)) (n : ℕ) :
    risCoordSweepIter b J idx₀ (n + 1) =
      risCoordSweep b J (Finset.univ : Finset (Fin M × Fin L)).toList
        (risCoordSweepIter b J idx₀ n) := by rfl

/-- Feasibility and monotonic non-increase of $J$ along `risCoordSweepIter`. -/
theorem risCoordSweepIter_antitone {M L : ℕ} (b : ℕ) (J : (Fin M × Fin L → Fin (2 ^ b)) → ℝ)
    (idx₀ : Fin M × Fin L → Fin (2 ^ b)) :
    (∀ n : ℕ, IsFeasibleRIS b (risPhaseConfigMatrix b (risCoordSweepIter b J idx₀ n))) ∧
    Antitone (fun n : ℕ ↦ J (risCoordSweepIter b J idx₀ n)) :=
  ⟨fun _ ↦ isFeasibleRIS_risPhaseConfigMatrix b _,
    antitone_nat_of_succ_le (fun _ ↦ risCoordSweep_le_self b J _ _)⟩

/-- **Finite-step convergence to a coordinate-wise local minimum**: because the discrete RIS
configuration space has finite cardinality $2^{b M L}$, `risCoordSweepIter` terminates in at most
$2^{b M L}$ sweeps at a stationary configuration satisfying `IsCoordLocalMin`. -/
theorem exists_risCoordSweepIter_localMin {M L : ℕ} (b : ℕ)
    (J : (Fin M × Fin L → Fin (2 ^ b)) → ℝ) (idx₀ : Fin M × Fin L → Fin (2 ^ b)) :
    ∃ N ≤ 2 ^ (b * (M * L)),
      IsCoordLocalMin b J (risCoordSweepIter b J idx₀ N) ∧
      ∀ n ≥ N, risCoordSweepIter b J idx₀ n = risCoordSweepIter b J idx₀ N := by
  have hStep : ∀ n : ℕ,
      J (risCoordSweepIter b J idx₀ (n + 1)) < J (risCoordSweepIter b J idx₀ n) ∨
        (risCoordSweepIter b J idx₀ (n + 1) = risCoordSweepIter b J idx₀ n ∧
          IsCoordLocalMin b J (risCoordSweepIter b J idx₀ n)) := fun n ↦ by
    rcases risCoordSweep_lt_or_eq_localMin_on b J
      (Finset.univ : Finset (Fin M × Fin L)).toList (risCoordSweepIter b J idx₀ n) with
      hlt | ⟨hEq, hloc⟩
    · exact Or.inl hlt
    · exact Or.inr ⟨hEq, fun ml i ↦ hloc ml (Finset.mem_toList.mpr (Finset.mem_univ ml)) i⟩
  set C := 2 ^ (b * (M * L))
  by_cases hExists : ∃ N ≤ C,
      risCoordSweepIter b J idx₀ (N + 1) = risCoordSweepIter b J idx₀ N ∧
        IsCoordLocalMin b J (risCoordSweepIter b J idx₀ N)
  · obtain ⟨N, hNle, hFix, hLoc⟩ := hExists
    refine ⟨N, hNle, hLoc, fun n hn ↦ ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn; clear hn
    induction d with
    | zero => rfl
    | succ m ih => rw [← add_assoc, risCoordSweepIter_succ, ih, ← risCoordSweepIter_succ, hFix]
  · push Not at hExists
    have hStrict : ∀ n ≤ C,
        J (risCoordSweepIter b J idx₀ (n + 1)) < J (risCoordSweepIter b J idx₀ n) := fun n hn ↦
      (hStep n).elim id (fun h ↦ False.elim (hExists n hn h.1 h.2))
    have hChain : ∀ {i j : ℕ}, i < j → j ≤ C + 1 →
        J (risCoordSweepIter b J idx₀ j) < J (risCoordSweepIter b J idx₀ i) := by
      intro i j hij hjle; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
      induction d with
      | zero => exact hStrict i (by omega)
      | succ m ih => exact (hStrict (i + m + 1) (by omega)).trans (ih (by omega) (by omega))
    let f : Fin (C + 2) → (Fin M × Fin L → Fin (2 ^ b)) :=
      fun k ↦ risCoordSweepIter b J idx₀ k.val
    have hf_inj : Function.Injective f := fun k₁ k₂ hEq ↦ by
      rcases lt_trichotomy k₁.val k₂.val with hlt | hval | hgt
      · exact False.elim ((ne_of_lt (hChain hlt (by omega))) (congrArg J hEq).symm)
      · exact Fin.ext hval
      · exact False.elim ((ne_of_lt (hChain hgt (by omega))) (congrArg J hEq))
    have hCard := Fintype.card_le_of_injective f hf_inj
    rw [Fintype.card_fin, card_risConfigSpace] at hCard; omega

/-! ### Monotone Convergence and Global Upper Boundedness of the Alternating EEM Algorithm -/

/-- Single-iteration monotonicity of the alternating EEM algorithm. -/
theorem eem_iteration_nondecreasing {α β : Type*} (η : α → β → ℝ)
    {V_old V_new : α} {Q_old Q_new : β}
    (hDig : η V_old Q_old ≤ η V_new Q_old) (hRIS : η V_new Q_old ≤ η V_new Q_new) :
    η V_old Q_old ≤ η V_new Q_new := hDig.trans hRIS

/-- Single-iteration monotonicity specialized to the system energy efficiency
$\eta(\mathbf{V}_D, \mathbf{Q})$. -/
theorem eem_energyEfficiency_iteration_nondecreasing {K N Na M L : ℕ}
    (B : ℝ) (H_D : Matrix (Fin K) (Fin N × Fin Na) ℂ)
    (H_RU : Matrix (Fin M × Fin L) (Fin K) ℂ)
    (H_BR : Matrix (Fin M × Fin L) (Fin N × Fin Na) ℂ)
    (σ : ℝ) (ω P_B : Fin N → ℝ) (P_R : Fin M → ℝ) (P_U : Fin K → ℝ)
    {V_old V_new : Matrix (Fin N × Fin Na) (Fin K) ℂ}
    {Q_old Q_new : Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ}
    (hDig : energyEfficiency B (equivChannel H_D H_RU Q_old H_BR) V_old σ ω P_B P_R L P_U ≤
      energyEfficiency B (equivChannel H_D H_RU Q_old H_BR) V_new σ ω P_B P_R L P_U)
    (hRIS : energyEfficiency B (equivChannel H_D H_RU Q_old H_BR) V_new σ ω P_B P_R L P_U ≤
      energyEfficiency B (equivChannel H_D H_RU Q_new H_BR) V_new σ ω P_B P_R L P_U) :
    energyEfficiency B (equivChannel H_D H_RU Q_old H_BR) V_old σ ω P_B P_R L P_U ≤
      energyEfficiency B (equivChannel H_D H_RU Q_new H_BR) V_new σ ω P_B P_R L P_U :=
  hDig.trans hRIS

/-- Monotone non-decreasing objective sequence of alternating EEM iterates. -/
theorem eem_sequence_monotone {α β : Type*} (η : α → β → ℝ) (V_seq : ℕ → α) (Q_seq : ℕ → β)
    (hDig : ∀ n : ℕ, η (V_seq n) (Q_seq n) ≤ η (V_seq (n + 1)) (Q_seq n))
    (hRIS : ∀ n : ℕ, η (V_seq (n + 1)) (Q_seq n) ≤ η (V_seq (n + 1)) (Q_seq (n + 1))) :
    Monotone (fun n : ℕ ↦ η (V_seq n) (Q_seq n)) :=
  monotone_nat_of_le_succ (fun n ↦ eem_iteration_nondecreasing η (hDig n) (hRIS n))

/-- Convergence of any bounded-above sequence of alternating EEM iterates to its supremum. -/
theorem eem_sequence_tendsto_of_bddAbove {α β : Type*} (η : α → β → ℝ)
    (V_seq : ℕ → α) (Q_seq : ℕ → β)
    (hDig : ∀ n : ℕ, η (V_seq n) (Q_seq n) ≤ η (V_seq (n + 1)) (Q_seq n))
    (hRIS : ∀ n : ℕ, η (V_seq (n + 1)) (Q_seq n) ≤ η (V_seq (n + 1)) (Q_seq (n + 1)))
    (hBdd : BddAbove (Set.range (fun n : ℕ ↦ η (V_seq n) (Q_seq n)))) :
    Filter.Tendsto (fun n : ℕ ↦ η (V_seq n) (Q_seq n))
      Filter.atTop (nhds (⨆ n : ℕ, η (V_seq n) (Q_seq n))) :=
  tendsto_atTop_ciSup (eem_sequence_monotone η V_seq Q_seq hDig hRIS) hBdd

/-- Finite-threshold termination guarantee: for any monotone non-decreasing, bounded-above EEM
objective sequence $\eta^{(n)}$ and $\varepsilon > 0$, there exists $\zeta \ge 1$ satisfying
$0 \le \eta^{(\zeta)} - \eta^{(\zeta - 1)} \le \varepsilon$. -/
theorem eem_sequence_exists_stopping_step {η_seq : ℕ → ℝ}
    (hMono : Monotone η_seq) (hBdd : BddAbove (Set.range η_seq)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ζ : ℕ, 1 ≤ ζ ∧ 0 ≤ η_seq ζ - η_seq (ζ - 1) ∧ η_seq ζ - η_seq (ζ - 1) ≤ ε := by
  by_contra hNot; push Not at hNot
  have hStep : ∀ n : ℕ, ε < η_seq (n + 1) - η_seq n := fun n ↦
    hNot (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) (sub_nonneg.mpr (hMono (Nat.le_succ n)))
  have hGrowth : ∀ n : ℕ, η_seq 0 + (n : ℝ) * ε ≤ η_seq n := fun n ↦ by
    induction n with
    | zero => simp
    | succ m ih => have hm := hStep m; push_cast; linarith
  rcases hBdd with ⟨M, hM⟩
  rcases exists_nat_gt ((M - η_seq 0) / ε) with ⟨N, hN⟩
  linarith [(div_lt_iff₀ hε).mp hN, hM ⟨N, rfl⟩, hGrowth N]

/-- **Uniform upper bound on system energy efficiency over the feasible HBF set**: for fixed
system parameters with $B \ge 0$, $\sigma \neq 0$, $\omega_n \ge 0$, and positive hardware static
power $\mathcal{P}_s > 0$, the exact objective `energyEfficiency` is bounded above uniformly over
all pairs $(\mathbf{V}_D, \mathbf{Q})$ satisfying `IsFeasibleHBF P_T b V_D Q`. -/
theorem bddAbove_energyEfficiency_of_isFeasibleHBF {K N Na M L : ℕ} (b : ℕ)
    {B σ : ℝ} (hB : 0 ≤ B) (hσ : σ ≠ 0)
    (H_D : Matrix (Fin K) (Fin N × Fin Na) ℂ)
    (H_RU : Matrix (Fin M × Fin L) (Fin K) ℂ)
    (H_BR : Matrix (Fin M × Fin L) (Fin N × Fin Na) ℂ)
    (P_T : Fin N → ℝ) {ω P_B : Fin N → ℝ} {P_R : Fin M → ℝ} {P_U : Fin K → ℝ}
    (hω : ∀ n, 0 ≤ ω n) (hPs : 0 < staticPower P_B P_R L P_U) :
    ∃ η_ub : ℝ, ∀ V_D Q, IsFeasibleHBF P_T b V_D Q →
      energyEfficiency B (equivChannel H_D H_RU Q H_BR) V_D σ ω P_B P_R L P_U ≤ η_ub := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  let P_tot : ℝ := max 0 (∑ n : Fin N, P_T n)
  let C_V : ℝ := Real.sqrt P_tot
  let C_H : ℝ := ∑ k : Fin K, ∑ na : Fin N × Fin Na,
    (‖H_D k na‖ + ∑ ml : Fin M × Fin L, ‖H_RU ml k‖ * ‖H_BR ml na‖)
  let R_ub : ℝ := (K : ℝ) * Real.logb 2 (1 + (C_H * C_V) ^ 2 / σ ^ 2)
  refine ⟨B * R_ub / staticPower P_B P_R L P_U, fun V_D Q ⟨hV, hQ⟩ ↦ ?_⟩
  have hCH_nn : 0 ≤ C_H := Finset.sum_nonneg (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦
    add_nonneg (norm_nonneg _) (Finset.sum_nonneg (fun _ _ ↦
      mul_nonneg (norm_nonneg _) (norm_nonneg _)))))
  have hCV_nn : 0 ≤ C_V := Real.sqrt_nonneg _
  have hV_entry : ∀ na : Fin N × Fin Na, ∀ k : Fin K, ‖V_D na k‖ ≤ C_V := by
    intro ⟨n, a⟩ k
    have hsq_le : ‖V_D (n, a) k‖ ^ 2 ≤ P_tot := by
      have h1 : ‖V_D (n, a) k‖ ^ 2 ≤ ∑ k' : Fin K, ‖V_D (n, a) k'‖ ^ 2 :=
        Finset.single_le_sum (f := fun k' : Fin K ↦ ‖V_D (n, a) k'‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
      have h2 : ∑ k' : Fin K, ‖V_D (n, a) k'‖ ^ 2 ≤ bsTransmitPower V_D n := by
        rw [bsTransmitPower_eq_sum_norm_sq]
        exact Finset.single_le_sum (f := fun a' : Fin Na ↦ ∑ k' : Fin K, ‖V_D (n, a') k'‖ ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)) (Finset.mem_univ a)
      have h3 : bsTransmitPower V_D n ≤ ∑ n' : Fin N, bsTransmitPower V_D n' :=
        Finset.single_le_sum (fun n' _ ↦ bsTransmitPower_nonneg V_D n') (Finset.mem_univ n)
      have h4 : ∑ n' : Fin N, bsTransmitPower V_D n' ≤ ∑ n' : Fin N, P_T n' :=
        Finset.sum_le_sum (fun n' _ ↦ hV n')
      exact h1.trans (h2.trans (h3.trans (h4.trans (le_max_right 0 _))))
    calc ‖V_D (n, a) k‖ = Real.sqrt (‖V_D (n, a) k‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ C_V := Real.sqrt_le_sqrt hsq_le
  rcases hQ with ⟨idx, rfl⟩
  set H_q := equivChannel H_D H_RU
    (phaseShiftMatrix (fun ml ↦ discretePhaseShift b (idx ml).val)) H_BR with hHq_def
  have hgain_bd : ∀ k : Fin K, ‖userChannelGain H_q V_D k k‖ ≤ C_H * C_V := by
    intro k
    rw [userChannelGain_def, Matrix.mul_apply]
    calc ‖∑ na : Fin N × Fin Na, H_q k na * V_D na k‖
        ≤ ∑ na : Fin N × Fin Na, ‖H_q k na * V_D na k‖ := norm_sum_le _ _
      _ ≤ ∑ na : Fin N × Fin Na,
            (‖H_D k na‖ + ∑ ml : Fin M × Fin L, ‖H_RU ml k‖ * ‖H_BR ml na‖) * C_V := by
          refine Finset.sum_le_sum (fun na _ ↦ ?_)
          rw [norm_mul, hHq_def, equivChannel_phaseShiftMatrix_apply]
          have href : ‖∑ ml : Fin M × Fin L, star (H_RU ml k) *
                risElementResponse (discretePhaseShift b (idx ml).val) * H_BR ml na‖ ≤
              ∑ ml : Fin M × Fin L, ‖H_RU ml k‖ * ‖H_BR ml na‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun ml _ ↦ ?_))
            rw [norm_mul, norm_mul, norm_star, norm_risElementResponse, mul_one]
          have hentry : ‖H_D k na + ∑ ml : Fin M × Fin L, star (H_RU ml k) *
                risElementResponse (discretePhaseShift b (idx ml).val) * H_BR ml na‖ ≤
              ‖H_D k na‖ + ∑ ml : Fin M × Fin L, ‖H_RU ml k‖ * ‖H_BR ml na‖ :=
            (norm_add_le _ _).trans (add_le_add le_rfl href)
          exact mul_le_mul hentry (hV_entry na k) (norm_nonneg _)
            (add_nonneg (norm_nonneg _) (Finset.sum_nonneg (fun _ _ ↦
              mul_nonneg (norm_nonneg _) (norm_nonneg _))))
      _ = (∑ na : Fin N × Fin Na,
            (‖H_D k na‖ + ∑ ml : Fin M × Fin L, ‖H_RU ml k‖ * ‖H_BR ml na‖)) * C_V := by
          rw [Finset.sum_mul]
      _ ≤ C_H * C_V := by
          have hk_le : (∑ na : Fin N × Fin Na,
              (‖H_D k na‖ + ∑ ml : Fin M × Fin L, ‖H_RU ml k‖ * ‖H_BR ml na‖)) ≤ C_H :=
            Finset.single_le_sum (f := fun k' : Fin K ↦ ∑ na : Fin N × Fin Na,
                (‖H_D k' na‖ + ∑ ml : Fin M × Fin L, ‖H_RU ml k'‖ * ‖H_BR ml na‖))
              (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ add_nonneg (norm_nonneg _)
                (Finset.sum_nonneg (fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)))))
              (Finset.mem_univ k)
          exact mul_le_mul_of_nonneg_right hk_le hCV_nn
  have hrate_bd : sumRate H_q V_D σ ≤ R_ub := by
    rw [sumRate_def]
    calc ∑ k : Fin K, userRate H_q V_D σ k
        ≤ ∑ _k : Fin K, Real.logb 2 (1 + (C_H * C_V) ^ 2 / σ ^ 2) := by
          refine Finset.sum_le_sum (fun k _ ↦ ?_)
          rw [userRate_def]
          have hsinr_nn : 0 ≤ userSINR H_q V_D σ k := userSINR_nonneg _ _ _ _
          have hnum_sq : ‖userChannelGain H_q V_D k k‖ ^ 2 ≤ (C_H * C_V) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hgain_bd k) 2
          have hint_nn : 0 ≤ interferencePower H_q V_D k := interferencePower_nonneg _ _ _
          have hsinr_bd : userSINR H_q V_D σ k ≤ (C_H * C_V) ^ 2 / σ ^ 2 := by
            rw [userSINR_def]
            calc ‖userChannelGain H_q V_D k k‖ ^ 2 / (interferencePower H_q V_D k + σ ^ 2)
                ≤ ‖userChannelGain H_q V_D k k‖ ^ 2 / σ ^ 2 :=
                  div_le_div_of_nonneg_left (sq_nonneg _) hσ2 (by linarith)
              _ ≤ (C_H * C_V) ^ 2 / σ ^ 2 := div_le_div_of_nonneg_right hnum_sq hσ2.le
          exact Real.logb_le_logb_of_le one_lt_two (by linarith) (by linarith)
      _ = R_ub := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have htot_ge : staticPower P_B P_R L P_U ≤ totalPower ω P_B P_R L P_U V_D := by
    rw [totalPower_eq_weighted_transmit_add_staticPower]
    have htx : 0 ≤ ∑ n : Fin N, ω n * bsTransmitPower V_D n :=
      Finset.sum_nonneg (fun n _ ↦ mul_nonneg (hω n) (bsTransmitPower_nonneg V_D n))
    linarith
  rw [energyEfficiency_def]
  have hnum_nn : 0 ≤ B * sumRate H_q V_D σ := mul_nonneg hB (sumRate_nonneg _ _ _)
  calc B * sumRate H_q V_D σ / totalPower ω P_B P_R L P_U V_D
      ≤ B * sumRate H_q V_D σ / staticPower P_B P_R L P_U :=
        div_le_div_of_nonneg_left hnum_nn hPs htot_ge
    _ ≤ B * R_ub / staticPower P_B P_R L P_U :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrate_bd hB) hPs.le

/-- **Unconditional convergence of feasible alternating EEM iterates**: any sequence of feasible
hybrid beamformer pairs `(V_seq n, Q_seq n)` satisfying the digital and RIS alternating-step
improvement inequalities converges to its supremum energy efficiency without assuming `BddAbove`. -/
theorem eem_energyEfficiency_sequence_tendsto {K N Na M L : ℕ} (b : ℕ)
    {B σ : ℝ} (hB : 0 ≤ B) (hσ : σ ≠ 0)
    (H_D : Matrix (Fin K) (Fin N × Fin Na) ℂ)
    (H_RU : Matrix (Fin M × Fin L) (Fin K) ℂ)
    (H_BR : Matrix (Fin M × Fin L) (Fin N × Fin Na) ℂ)
    (P_T : Fin N → ℝ) {ω P_B : Fin N → ℝ} {P_R : Fin M → ℝ} {P_U : Fin K → ℝ}
    (hω : ∀ n, 0 ≤ ω n) (hPs : 0 < staticPower P_B P_R L P_U)
    (V_seq : ℕ → Matrix (Fin N × Fin Na) (Fin K) ℂ)
    (Q_seq : ℕ → Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ)
    (hFeas : ∀ n : ℕ, IsFeasibleHBF P_T b (V_seq n) (Q_seq n))
    (hDig : ∀ n : ℕ,
      energyEfficiency B (equivChannel H_D H_RU (Q_seq n) H_BR) (V_seq n) σ ω P_B P_R L P_U ≤
        energyEfficiency B (equivChannel H_D H_RU (Q_seq n) H_BR)
          (V_seq (n + 1)) σ ω P_B P_R L P_U)
    (hRIS : ∀ n : ℕ,
      energyEfficiency B (equivChannel H_D H_RU (Q_seq n) H_BR)
          (V_seq (n + 1)) σ ω P_B P_R L P_U ≤
        energyEfficiency B (equivChannel H_D H_RU (Q_seq (n + 1)) H_BR)
          (V_seq (n + 1)) σ ω P_B P_R L P_U) :
    Filter.Tendsto (fun n : ℕ ↦
        energyEfficiency B (equivChannel H_D H_RU (Q_seq n) H_BR) (V_seq n) σ ω P_B P_R L P_U)
      Filter.atTop (nhds (⨆ n : ℕ,
        energyEfficiency B (equivChannel H_D H_RU (Q_seq n) H_BR)
          (V_seq n) σ ω P_B P_R L P_U)) := by
  obtain ⟨η_ub, hη⟩ :=
    bddAbove_energyEfficiency_of_isFeasibleHBF b hB hσ H_D H_RU H_BR P_T hω hPs
  refine eem_sequence_tendsto_of_bddAbove
    (fun V Q ↦ energyEfficiency B (equivChannel H_D H_RU Q H_BR) V σ ω P_B P_R L P_U)
    V_seq Q_seq hDig hRIS ⟨η_ub, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact hη (V_seq n) (Q_seq n) (hFeas n)

/-- **Unconditional finite-threshold termination on system energy efficiency**: for every
$\varepsilon > 0$, any feasible alternating EEM iterate sequence reaches a step $\zeta \ge 1$ with
$0 \le \eta^{(\zeta)} - \eta^{(\zeta - 1)} \le \varepsilon$. -/
theorem eem_energyEfficiency_exists_stopping_step {K N Na M L : ℕ} (b : ℕ)
    {B σ : ℝ} (hB : 0 ≤ B) (hσ : σ ≠ 0)
    (H_D : Matrix (Fin K) (Fin N × Fin Na) ℂ)
    (H_RU : Matrix (Fin M × Fin L) (Fin K) ℂ)
    (H_BR : Matrix (Fin M × Fin L) (Fin N × Fin Na) ℂ)
    (P_T : Fin N → ℝ) {ω P_B : Fin N → ℝ} {P_R : Fin M → ℝ} {P_U : Fin K → ℝ}
    (hω : ∀ n, 0 ≤ ω n) (hPs : 0 < staticPower P_B P_R L P_U)
    (V_seq : ℕ → Matrix (Fin N × Fin Na) (Fin K) ℂ)
    (Q_seq : ℕ → Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ)
    (hFeas : ∀ n : ℕ, IsFeasibleHBF P_T b (V_seq n) (Q_seq n))
    (hDig : ∀ n : ℕ,
      energyEfficiency B (equivChannel H_D H_RU (Q_seq n) H_BR) (V_seq n) σ ω P_B P_R L P_U ≤
        energyEfficiency B (equivChannel H_D H_RU (Q_seq n) H_BR)
          (V_seq (n + 1)) σ ω P_B P_R L P_U)
    (hRIS : ∀ n : ℕ,
      energyEfficiency B (equivChannel H_D H_RU (Q_seq n) H_BR)
          (V_seq (n + 1)) σ ω P_B P_R L P_U ≤
        energyEfficiency B (equivChannel H_D H_RU (Q_seq (n + 1)) H_BR)
          (V_seq (n + 1)) σ ω P_B P_R L P_U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ζ : ℕ, 1 ≤ ζ ∧
      0 ≤ energyEfficiency B (equivChannel H_D H_RU (Q_seq ζ) H_BR)
            (V_seq ζ) σ ω P_B P_R L P_U -
          energyEfficiency B (equivChannel H_D H_RU (Q_seq (ζ - 1)) H_BR)
            (V_seq (ζ - 1)) σ ω P_B P_R L P_U ∧
      energyEfficiency B (equivChannel H_D H_RU (Q_seq ζ) H_BR)
            (V_seq ζ) σ ω P_B P_R L P_U -
          energyEfficiency B (equivChannel H_D H_RU (Q_seq (ζ - 1)) H_BR)
            (V_seq (ζ - 1)) σ ω P_B P_R L P_U ≤ ε := by
  obtain ⟨η_ub, hη⟩ :=
    bddAbove_energyEfficiency_of_isFeasibleHBF b hB hσ H_D H_RU H_BR P_T hω hPs
  refine eem_sequence_exists_stopping_step
    (eem_sequence_monotone
      (fun V Q ↦ energyEfficiency B (equivChannel H_D H_RU Q H_BR) V σ ω P_B P_R L P_U)
      V_seq Q_seq hDig hRIS)
    ⟨η_ub, ?_⟩ hε
  rintro _ ⟨n, rfl⟩
  exact hη (V_seq n) (Q_seq n) (hFeas n)

/-! ### Concrete Non-Degenerate Intended-Domain Multi-BS Multi-RIS Multi-User Witness -/

/-- Explicit direct channel matrix $\mathbf{H}_D \in \mathbb{C}^{2 \times (2 \times 1)}$. -/
def benchmarkHD : Matrix (Fin 2) (Fin 2 × Fin 1) ℂ :=
  Matrix.of (fun k na ↦ if k = na.1 then 1 else 0)
/-- Explicit RIS-user channel matrix $\mathbf{H}_{RU} \in \mathbb{C}^{(2 \times 2) \times 2}$. -/
def benchmarkHRU : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ :=
  Matrix.of (fun ml k ↦ if ml.1 = k ∧ ml.2 = 0 then 1 else 0)
/-- Explicit BS-RIS channel matrix
$\mathbf{H}_{BR} \in \mathbb{C}^{(2 \times 2) \times (2 \times 1)}$. -/
def benchmarkHBR : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 1) ℂ :=
  Matrix.of (fun ml na ↦ if ml.1 = na.1 ∧ ml.2 = 0 then 1 else 0)
/-- Explicit $b = 2$-bit discrete phase-shift assignment $\theta_{m,l} = 0$. -/
noncomputable def benchmarkTheta : Fin 2 × Fin 2 → ℝ := fun _ ↦ discretePhaseShift 2 0
/-- Explicit $4 \times 4$ diagonal RIS phase-shift matrix $\mathbf{Q}$. -/
noncomputable def benchmarkQ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  phaseShiftMatrix benchmarkTheta
/-- Explicit total equivalent channel matrix
$\mathbf{H} = \mathbf{H}_D + \mathbf{H}_{RU}^H \mathbf{Q} \mathbf{H}_{BR}$. -/
noncomputable def benchmarkH : Matrix (Fin 2) (Fin 2 × Fin 1) ℂ :=
  equivChannel benchmarkHD benchmarkHRU benchmarkQ benchmarkHBR
/-- Explicit strictly positive user power allocation $p = (3, 3)$ for the $K = 2$ users. -/
def benchmarkPower : Fin 2 → ℝ := fun _ ↦ 3
/-- Explicit zero-forcing digital beamformer $\mathbf{V}_D = \widetilde{\mathbf{V}}_D
\mathbf{P}^{1/2}$. -/
noncomputable def benchmarkVD : Matrix (Fin 2 × Fin 1) (Fin 2) ℂ :=
  zfBeamformer benchmarkH benchmarkPower

theorem benchmarkQ_eq_one : benchmarkQ = 1 := by
  ext ml₁ ml₂; by_cases h : ml₁ = ml₂
  · subst h; simp [benchmarkQ, benchmarkTheta]
  · simp [benchmarkQ, phaseShiftMatrix_apply_ne _ h, h]

theorem isFeasibleRIS_benchmarkQ : IsFeasibleRIS 2 benchmarkQ := ⟨fun _ ↦ ⟨0, by decide⟩, rfl⟩

theorem benchmarkH_eq_two_smul : benchmarkH = (2 : ℂ) • benchmarkHD := by
  ext k na
  rw [benchmarkH, equivChannel_def, benchmarkQ_eq_one, Matrix.mul_one, Matrix.add_apply,
    Matrix.mul_apply, Fintype.sum_prod_type]
  rcases na with ⟨n, a⟩; fin_cases k <;> fin_cases n <;> fin_cases a <;>
    simp [benchmarkHD, benchmarkHRU, benchmarkHBR, Fin.sum_univ_two] <;> norm_num

theorem benchmarkH_mul_conjTranspose :
    benchmarkH * benchmarkHᴴ = (4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  rw [benchmarkH_eq_two_smul, Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  fin_cases i <;> fin_cases j <;> simp [benchmarkHD] <;> norm_num

theorem inv_benchmarkH_mul_conjTranspose :
    (benchmarkH * benchmarkHᴴ)⁻¹ = (4⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [benchmarkH_mul_conjTranspose]; refine Matrix.inv_eq_right_inv ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem isUnit_benchmarkH_mul_conjTranspose : IsUnit (benchmarkH * benchmarkHᴴ) := by
  rw [benchmarkH_mul_conjTranspose]; refine ⟨⟨(4 : ℂ) • 1, (4⁻¹ : ℂ) • 1, ?_, ?_⟩, rfl⟩ <;>
  · ext i j; fin_cases i <;> fin_cases j <;> simp

/-- **Intended-domain non-vacuity theorem**: the explicit multi-BS ($N = 2, N_a = 1$),
multi-RIS ($M = 2, L = 2, b = 2$), multi-user ($K = 2$) benchmark system jointly satisfies
invertibility of $\mathbf{H}\mathbf{H}^H$, hybrid beamforming and ZF power feasibility, complete
inter-user interference cancellation, positive SINR/rate/energy efficiency, and quadratic-transform
multiplier optimality. -/
theorem exists_intended_domain_witness :
    benchmarkHD ≠ 0 ∧ benchmarkHRU ≠ 0 ∧ benchmarkHBR ≠ 0 ∧
    IsUnit (benchmarkH * benchmarkHᴴ) ∧ (∀ k : Fin 2, 0 < benchmarkPower k) ∧
    IsFeasibleZFPower benchmarkH (fun _ ↦ 10) benchmarkPower ∧
    IsFeasibleHBF (fun _ ↦ 10) 2 benchmarkVD benchmarkQ ∧
    (∀ k : Fin 2, interferencePower benchmarkH benchmarkVD k = 0) ∧
    (∀ k : Fin 2, userSINR benchmarkH benchmarkVD 1 k = 3) ∧
    (∀ k : Fin 2, userRate benchmarkH benchmarkVD 1 k = 2) ∧
    sumRate benchmarkH benchmarkVD 1 = 4 ∧
    0 < totalPower (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1) 2
          (fun _ : Fin 2 ↦ 1) benchmarkVD ∧
    0 < energyEfficiency 1 benchmarkH benchmarkVD 1
          (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1) 2 (fun _ : Fin 2 ↦ 1) ∧
    zfQuadTransformObj benchmarkPower (optimalQuadMultiplier benchmarkPower 1 1 2) 1 1 2 =
      zfPowerAllocObj benchmarkPower 1 1 2 ∧
    zfQuadTransformObj benchmarkPower (paperQuadMultiplier benchmarkPower 1 1 2) 1 1 2 <
      zfPowerAllocObj benchmarkPower 1 1 2 := by
  have hHD_ne : benchmarkHD ≠ 0 := fun h0 ↦ by
    simpa [benchmarkHD] using congrArg (fun M : Matrix (Fin 2) (Fin 2 × Fin 1) ℂ ↦ M 0 (0, 0)) h0
  have hHRU_ne : benchmarkHRU ≠ 0 := fun h0 ↦ by
    simpa [benchmarkHRU] using congrArg (fun M : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ ↦ M (0, 0) 0) h0
  have hHBR_ne : benchmarkHBR ≠ 0 := fun h0 ↦ by
    simpa [benchmarkHBR] using
      congrArg (fun M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 1) ℂ ↦ M (0, 0) (0, 0)) h0
  have hUnit := isUnit_benchmarkH_mul_conjTranspose
  have hp_pos : ∀ k : Fin 2, 0 < benchmarkPower k := fun _ ↦ by norm_num [benchmarkPower]
  have hp_nonneg : ∀ k : Fin 2, 0 ≤ benchmarkPower k := fun k ↦ (hp_pos k).le
  have hBase : zfBaseBeamformer benchmarkH = (2⁻¹ : ℂ) • benchmarkHDᴴ := by
    rw [zfBaseBeamformer_def, inv_benchmarkH_mul_conjTranspose, benchmarkH_eq_two_smul,
      Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul]
    norm_num
  have hFeasZF : IsFeasibleZFPower benchmarkH (fun _ ↦ 10) benchmarkPower := by
    rw [isFeasibleZFPower_def]; refine ⟨hp_nonneg, fun n ↦ ?_⟩
    rw [bsTransmitPower_zfBeamformer_eq_sum benchmarkH hp_nonneg n, hBase]
    fin_cases n <;> simp [benchmarkHD, benchmarkPower, Fin.sum_univ_two, Matrix.mul_apply] <;>
      norm_num
  have hFeasHBF : IsFeasibleHBF (fun _ ↦ 10) 2 benchmarkVD benchmarkQ :=
    ⟨(isFeasibleZFPower_def _ _ _).mp hFeasZF |>.2, isFeasibleRIS_benchmarkQ⟩
  have hInterf : ∀ k : Fin 2, interferencePower benchmarkH benchmarkVD k = 0 :=
    fun k ↦ interferencePower_zfBeamformer hUnit benchmarkPower k
  have hSINR : ∀ k : Fin 2, userSINR benchmarkH benchmarkVD 1 k = 3 := fun k ↦ by
    rw [benchmarkVD, userSINR_zfBeamformer hUnit (hp_nonneg k) 1]; norm_num [benchmarkPower]
  have hlog4 : Real.logb 2 (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, Real.logb_rpow (by norm_num) (by norm_num)]
  have hRate : ∀ k : Fin 2, userRate benchmarkH benchmarkVD 1 k = 2 := fun k ↦ by
    rw [userRate_def, hSINR k]; norm_num [hlog4]
  have hSumRate : sumRate benchmarkH benchmarkVD 1 = 4 := by simp [sumRate_def, hRate]; norm_num
  have hStatic_pos :
      0 < staticPower (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)) 2
            (fun _ : Fin 2 ↦ (1 : ℝ)) := by rw [staticPower_const]; norm_num
  have hTotP_pos := totalPower_pos benchmarkVD (ω := fun _ : Fin 2 ↦ 1) (P_B := fun _ ↦ 1)
    (P_R := fun _ ↦ 1) (L := 2) (P_U := fun _ ↦ 1) (fun _ ↦ by norm_num) hStatic_pos
  have hEE_pos :
      0 < energyEfficiency 1 benchmarkH benchmarkVD 1
            (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1) 2 (fun _ : Fin 2 ↦ 1) := by
    rw [energyEfficiency_def, hSumRate]; exact div_pos (by norm_num) hTotP_pos
  have hNum : zfPowerAllocNum benchmarkPower 1 = 4 := by
    rw [zfPowerAllocNum_eq_sumRate hUnit hp_nonneg 1]; exact hSumRate
  have hDen : zfPowerAllocDen benchmarkPower 1 2 = 8 := by
    rw [zfPowerAllocDen_def]; norm_num [benchmarkPower, Fin.sum_univ_two]
  exact ⟨hHD_ne, hHRU_ne, hHBR_ne, hUnit, hp_pos, hFeasZF, hFeasHBF, hInterf, hSINR,
    hRate, hSumRate, hTotP_pos, hEE_pos,
    zfQuadTransformObj_optimalQuadMultiplier (by linarith) (by linarith),
    zfQuadTransformObj_paperQuadMultiplier_lt (by linarith) (by linarith) (by linarith)⟩

/-! ### Coordinate-Sweep Update Count -/

/-- Each full sequential coordinate sweep over `Fin M × Fin L` performs $M \times L$ single-element
updates (independent of the quantization bit width $b$, contrasting with the $2^{b M L}$
cardinality `card_risConfigSpace` of the exhaustive discrete search space). -/
theorem risCoordSweep_numUpdates (M L : ℕ) :
    (Finset.univ : Finset (Fin M × Fin L)).toList.length = M * L := by
  simp

end Papers.arxiv_2011_08473

end
