module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin-long Luo, Yi-yan Yao, "Primal-dual
   path-following methods and the trust-region updating strategy for linear programming with
   noisy data", arXiv:2006.07568, https://arxiv.org/abs/2006.07568. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2006_07568.AlgorithmAndStep
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# One-Sided Neighborhood Preservation, Iterate Bounds, and Step Bounds

Formalization of the one-sided central-path neighborhood analysis for the primal–dual
path-following trust-region linear programming method from Luo and Yao (2020), *Primal-dual
path-following methods and the trust-region updating strategy for linear programming with
noisy data*, `arXiv:2006.07568`:

1. **One-sided central-path neighborhood**: `OneSidedNbhd` with its membership characterization
   `mem_oneSidedNbhd_iff` and projections `OneSidedNbhd.strictlyFeasible` and
   `OneSidedNbhd.comp_lower`.
2. **One-sided neighborhood preservation and unclamped step-bound counterexample**:
   `betaMax`, `unclampedDelta`, the unit-clamped threshold `repairedDelta`, exact complementarity
   measure evolution `compMeasure_add_smul_eq_of_isContinuationNewtonStep`, repaired neighborhood
   preservation `mem_oneSidedNbhd_of_le_repairedDelta` and `exists_pos_delta_mem_oneSidedNbhd`,
   together with the explicit compiling counterexample `lemma_3_1_unclamped_delta_counterexample`
   showing that without clamping the step threshold at `1`, a step `α ≤ unclampedDelta` can leave
   the positive orthant and the one-sided neighborhood.
3. **Uniform coordinate bounds along iterates**: monotonicity of the complementarity measure
   `compMeasure_pfmtrlpNext_le`, `compMeasure_pfmtrlpSeq_antitone`,
   `compMeasure_pfmtrlpSeq_le_init`, orthogonality of feasible differences
   `dotProduct_sub_eq_zero_of_strictlyFeasible`, and uniform positive lower and upper coordinate
   bounds `exists_coord_bounds_of_oneSidedNbhd`.
4. **Uniform norm bounds on continuation Newton steps**: extremal singular-value bounds for full
   row rank matrices `exists_singularValue_bounds_of_hasFullRowRank`, quadratic form bounds for
   the normal-equations matrix `normalMatrix_quadratic_bounds`, and uniform Euclidean norm bounds
   `exists_newtonDir_norm_bounds` for `(Δx_k, Δs_k)` across all iterations.

## Main declarations

- One-sided neighborhood: `Papers.arxiv_2006_07568.OneSidedNbhd`,
  `Papers.arxiv_2006_07568.oneSidedNbhd_def`,
  `Papers.arxiv_2006_07568.mem_oneSidedNbhd_iff`,
  `Papers.arxiv_2006_07568.OneSidedNbhd.strictlyFeasible`,
  `Papers.arxiv_2006_07568.OneSidedNbhd.comp_lower`.
- Step-size bounds & neighborhood preservation: `Papers.arxiv_2006_07568.betaMax`,
  `Papers.arxiv_2006_07568.betaMax_pos`, `Papers.arxiv_2006_07568.unclampedDelta`,
  `Papers.arxiv_2006_07568.repairedDelta`, `Papers.arxiv_2006_07568.repairedDelta_pos`,
  `Papers.arxiv_2006_07568.compMeasure_add_smul_eq_of_isContinuationNewtonStep`,
  `Papers.arxiv_2006_07568.mem_oneSidedNbhd_of_le_repairedDelta`,
  `Papers.arxiv_2006_07568.exists_pos_delta_mem_oneSidedNbhd`,
  `Papers.arxiv_2006_07568.lemma_3_1_unclamped_delta_counterexample`.
- Uniform iterate bounds: `Papers.arxiv_2006_07568.compMeasure_pfmtrlpNext_le`,
  `Papers.arxiv_2006_07568.compMeasure_pfmtrlpSeq_antitone`,
  `Papers.arxiv_2006_07568.compMeasure_pfmtrlpSeq_le_init`,
  `Papers.arxiv_2006_07568.dotProduct_sub_eq_zero_of_strictlyFeasible`,
  `Papers.arxiv_2006_07568.exists_coord_bounds_of_oneSidedNbhd`.
- Uniform Newton direction norm bounds:
  `Papers.arxiv_2006_07568.exists_singularValue_bounds_of_hasFullRowRank`,
  `Papers.arxiv_2006_07568.normalMatrix_quadratic_bounds`,
  `Papers.arxiv_2006_07568.exists_newtonDir_norm_bounds`.

## Source correspondence

Corresponds to `ptctrlp_jcm.tex` (Section 3, Lemmas 3.1–3.3, equations (45)–(69)):
- One-sided neighborhood `\mathbb{N}_{-\infty}(\gamma)` (equation (45)): `OneSidedNbhd`.
- Lemma 3.1 (equations (46)–(56)): `betaMax`, `unclampedDelta`,
  `repairedDelta`, `compMeasure_add_smul_eq_of_isContinuationNewtonStep`,
  `mem_oneSidedNbhd_of_le_repairedDelta`, `exists_pos_delta_mem_oneSidedNbhd`.
- Lemma 3.2 (equations (57)–(62)):
  `compMeasure_pfmtrlpNext_le`, `compMeasure_pfmtrlpSeq_antitone`,
  `compMeasure_pfmtrlpSeq_le_init`, `dotProduct_sub_eq_zero_of_strictlyFeasible`,
  `exists_coord_bounds_of_oneSidedNbhd`.
- Lemma 3.3 (equations (63)–(69)):
  `exists_singularValue_bounds_of_hasFullRowRank`, `normalMatrix_quadratic_bounds`,
  `exists_newtonDir_norm_bounds`.

## Formalization notes

In `ptctrlp_jcm.tex` (Section 3, Lemma 3.1, equations (54)–(56)), the threshold
`\delta_k = (1 - \gamma) \sigma_k \mu_k / (\beta_{\max}^k)^2` (`unclampedDelta`) is not clamped
above by `1`. When `\delta_k > 1`, a step size `\alpha` with `1 < \alpha \le \delta_k` can yield
`\mu_k(\alpha) = (1 - (1 - \sigma_k)\alpha)\mu_k < 0`, allowing iterates to cross zero out of the
strictly positive orthant and violate `x_k(\alpha)_i s_k(\alpha)_i \ge \gamma \mu_k(\alpha)`.
See `lemma_3_1_unclamped_delta_counterexample` for a concrete `1 × 2` witness and
`mem_oneSidedNbhd_of_le_repairedDelta` for the repaired bound using `min 1 \delta_k`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2006_07568

/-! ### 1. One-Sided Central-Path Neighborhood -/

section OneSidedNeighborhood

/-- One-sided central-path neighborhood `ℕ_{-∞}(γ)` of strictly feasible primal–dual points
satisfying `γ * μ ≤ x j * s j` for every coordinate `j`. -/
def OneSidedNbhd {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (γ : ℝ) : Set (PrimalDualPoint m n) :=
  {z | StrictlyFeasiblePoint A b c z ∧
    ∀ j, γ * Optimization.InteriorPoint.compMeasure z.x z.s ≤ z.x j * z.s j}

/-- Definitional unfolding of `OneSidedNbhd`. -/
theorem oneSidedNbhd_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (γ : ℝ) :
    OneSidedNbhd A b c γ =
      {z | StrictlyFeasiblePoint A b c z ∧
        ∀ j, γ * Optimization.InteriorPoint.compMeasure z.x z.s ≤ z.x j * z.s j} := rfl

@[simp, grind =] theorem mem_oneSidedNbhd_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {c : Fin n → ℝ} {γ : ℝ} {z : PrimalDualPoint m n} :
    z ∈ OneSidedNbhd A b c γ ↔
      StrictlyFeasiblePoint A b c z ∧
        ∀ j, γ * Optimization.InteriorPoint.compMeasure z.x z.s ≤ z.x j * z.s j :=
  Iff.rfl

/-- Strict primal–dual feasibility of a point in `OneSidedNbhd`. -/
theorem OneSidedNbhd.strictlyFeasible {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {c : Fin n → ℝ} {γ : ℝ} {z : PrimalDualPoint m n}
    (hz : z ∈ OneSidedNbhd A b c γ) : StrictlyFeasiblePoint A b c z := hz.1

/-- Coordinatewise lower complementarity bound for a point in `OneSidedNbhd`. -/
theorem OneSidedNbhd.comp_lower {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {c : Fin n → ℝ} {γ : ℝ} {z : PrimalDualPoint m n}
    (hz : z ∈ OneSidedNbhd A b c γ) (j : Fin n) :
    γ * Optimization.InteriorPoint.compMeasure z.x z.s ≤ z.x j * z.s j := hz.2 j

end OneSidedNeighborhood

/-! ### 2. Neighborhood Preservation and Unclamped-Threshold Counterexample -/

section NeighborhoodPreservation

/-- Maximum absolute coordinate `max_j max(|dx j|, |ds j|)` of the primal and slack Newton step
components, guarded to `0` when `n = 0`. -/
noncomputable def betaMax {n : ℕ} (dx ds : Fin n → ℝ) : ℝ :=
  if h : 0 < n then
    Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun j ↦ max |dx j| |ds j|)
  else 0

/-- Definitional unfolding of `betaMax`. -/
theorem betaMax_def {n : ℕ} (dx ds : Fin n → ℝ) :
    betaMax dx ds =
      if h : 0 < n then
        Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun j ↦ max |dx j| |ds j|)
      else 0 := rfl

/-- `betaMax dx ds` is always nonnegative. -/
theorem betaMax_nonneg {n : ℕ} (dx ds : Fin n → ℝ) : 0 ≤ betaMax dx ds := by
  rw [betaMax_def]
  split_ifs with h
  · exact le_trans (le_max_of_le_left (abs_nonneg _))
      (Finset.le_sup' (fun j ↦ max |dx j| |ds j|) (Finset.mem_univ ⟨0, h⟩))
  · exact le_rfl

/-- Every coordinate `|dx j|` is bounded above by `betaMax dx ds`. -/
theorem abs_le_betaMax_left {n : ℕ} (dx ds : Fin n → ℝ) (j : Fin n) :
    |dx j| ≤ betaMax dx ds := by
  rw [betaMax_def, dite_eq_left j.pos]
  exact le_trans (le_max_left _ _)
    (Finset.le_sup' (fun i ↦ max |dx i| |ds i|) (Finset.mem_univ j))

/-- Every coordinate `|ds j|` is bounded above by `betaMax dx ds`. -/
theorem abs_le_betaMax_right {n : ℕ} (dx ds : Fin n → ℝ) (j : Fin n) :
    |ds j| ≤ betaMax dx ds := by
  rw [betaMax_def, dite_eq_left j.pos]
  exact le_trans (le_max_right _ _)
    (Finset.le_sup' (fun i ↦ max |dx i| |ds i|) (Finset.mem_univ j))

/-- Every product `|dx j * ds j|` is bounded above by `betaMax dx ds ^ 2`. -/
theorem abs_mul_le_betaMax_sq {n : ℕ} (dx ds : Fin n → ℝ) (j : Fin n) :
    |dx j * ds j| ≤ betaMax dx ds ^ 2 := by
  rw [abs_mul, sq]
  exact mul_le_mul (abs_le_betaMax_left dx ds j) (abs_le_betaMax_right dx ds j)
    (abs_nonneg _) (betaMax_nonneg dx ds)

private lemma neg_betaMax_sq_le_mul {n : ℕ} (dx ds : Fin n → ℝ) (j : Fin n) :
    -(betaMax dx ds ^ 2) ≤ dx j * ds j :=
  neg_le_of_abs_le (abs_mul_le_betaMax_sq dx ds j)

/-- Along a continuation Newton step from a point in `OneSidedNbhd` with `0 < n`, `betaMax` is
strictly positive. -/
theorem betaMax_pos {m n : ℕ} (hn : 0 < n) {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {c : Fin n → ℝ} {γ : ℝ} {z dz : PrimalDualPoint m n}
    (hz : z ∈ OneSidedNbhd A b c γ)
    (hdz : IsContinuationNewtonStep A b c z
      (centeringSigma (avgResidualMu A b c z)) (avgResidualMu A b c z) dz) :
    0 < betaMax dz.x dz.s := by
  refine lt_of_le_of_ne (betaMax_nonneg dz.x dz.s) (fun h0 ↦ ?_)
  have hzero : ∀ j : Fin n, dz.x j = 0 ∧ dz.s j = 0 := by
    intro j
    have hx0 : |dz.x j| ≤ 0 := h0 ▸ abs_le_betaMax_left dz.x dz.s j
    have hs0 : |dz.s j| ≤ 0 := h0 ▸ abs_le_betaMax_right dz.x dz.s j
    exact ⟨abs_nonpos_iff.mp hx0, abs_nonpos_iff.mp hs0⟩
  set μ := avgResidualMu A b c z
  set σ := centeringSigma μ
  have hprod : ∀ j : Fin n, z.x j * z.s j = σ * μ := by
    intro j
    have hj := congrFun hdz.comp_eq j
    simp only [Pi.neg_apply, (hzero j).1, (hzero j).2, mul_zero, add_zero] at hj
    linarith
  have hdot : z.x ⬝ᵥ z.s = (n : ℝ) * (σ * μ) := by
    simp only [dotProduct, hprod, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hsf : StrictlyFeasiblePoint A b c z := OneSidedNbhd.strictlyFeasible hz
  have hμ_eq : μ = Optimization.InteriorPoint.compMeasure z.x z.s :=
    avgResidualMu_eq_compMeasure_of_strictlyFeasible hsf
  have hμ_pos : 0 < μ := avgResidualMu_pos_of_strictlyFeasible hn.ne' hsf
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdot_mu : z.x ⬝ᵥ z.s = (n : ℝ) * μ := by
    rw [hμ_eq, Optimization.InteriorPoint.compMeasure_def, Fintype.card_fin,
      ite_eq_right hn.ne']
    field_simp
  have hσ_lt : σ < 1 := lt_of_le_of_lt (centeringSigma_le μ) (by norm_num)
  have hlt : (n : ℝ) * (σ * μ) < (n : ℝ) * μ := by
    simpa only [one_mul] using mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hσ_lt hμ_pos) hn_pos
  linarith

/-- Unclamped step-size threshold `(1 - γ) * σ * μ / betaMax dz.x dz.s ^ 2`. -/
noncomputable def unclampedDelta {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (γ : ℝ) (z : PrimalDualPoint m n) : ℝ :=
  let μ := avgResidualMu A b c z
  let σ := centeringSigma μ
  let dz := continuationNewtonDir A b c z σ μ
  (1 - γ) * σ * μ / betaMax dz.x dz.s ^ 2

/-- Definitional unfolding of `unclampedDelta`. -/
theorem unclampedDelta_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (γ : ℝ) (z : PrimalDualPoint m n) :
    unclampedDelta A b c γ z =
      let μ := avgResidualMu A b c z
      let σ := centeringSigma μ
      let dz := continuationNewtonDir A b c z σ μ
      (1 - γ) * σ * μ / betaMax dz.x dz.s ^ 2 := rfl

/-- Unit-clamped step-size threshold `min 1 (unclampedDelta A b c γ z)` ensuring both strict
positivity of `(x, s)` and preservation of `OneSidedNbhd`. -/
noncomputable def repairedDelta {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (γ : ℝ) (z : PrimalDualPoint m n) : ℝ :=
  min 1 (unclampedDelta A b c γ z)

/-- Definitional unfolding of `repairedDelta`. -/
theorem repairedDelta_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (γ : ℝ) (z : PrimalDualPoint m n) :
    repairedDelta A b c γ z = min 1 (unclampedDelta A b c γ z) := rfl

/-- `repairedDelta` is always at most `1`. -/
theorem repairedDelta_le_one {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (γ : ℝ) (z : PrimalDualPoint m n) :
    repairedDelta A b c γ z ≤ 1 := by
  rw [repairedDelta_def]
  exact min_le_left _ _

/-- `repairedDelta` is always at most `unclampedDelta`. -/
theorem repairedDelta_le_unclampedDelta {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (γ : ℝ) (z : PrimalDualPoint m n) :
    repairedDelta A b c γ z ≤ unclampedDelta A b c γ z := by
  rw [repairedDelta_def]
  exact min_le_right _ _

/-- Strict positivity of `repairedDelta` on `OneSidedNbhd` when `γ < 1`, `0 < n`, and `A` has
full row rank. -/
theorem repairedDelta_pos {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {c : Fin n → ℝ} {γ : ℝ} {z : PrimalDualPoint m n}
    (hγ1 : γ < 1) (hn : 0 < n) (hA : A.HasFullRowRank)
    (hz : z ∈ OneSidedNbhd A b c γ) :
    0 < repairedDelta A b c γ z := by
  set μ := avgResidualMu A b c z
  set σ := centeringSigma μ
  set dz := continuationNewtonDir A b c z σ μ
  have hsf : StrictlyFeasiblePoint A b c z := OneSidedNbhd.strictlyFeasible hz
  have hxs : ∀ j, 0 < z.x j ∧ 0 < z.s j := fun j ↦ ⟨hsf.x_pos j, hsf.s_pos j⟩
  have hdz : IsContinuationNewtonStep A b c z σ μ dz :=
    continuationNewtonDir_spec hA b c hxs σ μ
  have hμ_pos : 0 < μ := avgResidualMu_pos_of_strictlyFeasible hn.ne' hsf
  have hσ_pos : 0 < σ := centeringSigma_pos hμ_pos
  have hbeta_pos : 0 < betaMax dz.x dz.s := betaMax_pos hn hz hdz
  have hunclamped_pos : 0 < unclampedDelta A b c γ z := by
    rw [unclampedDelta_def]
    dsimp only
    exact div_pos (mul_pos (mul_pos (sub_pos.mpr hγ1) hσ_pos) hμ_pos) (sq_pos_of_pos hbeta_pos)
  rw [repairedDelta_def]
  exact lt_min zero_lt_one hunclamped_pos

private lemma dotProduct_dir_eq_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {c : Fin n → ℝ} {z dz : PrimalDualPoint m n} {σ μ : ℝ}
    (hz : StrictlyFeasiblePoint A b c z)
    (hdz : IsContinuationNewtonStep A b c z σ μ dz) :
    dz.x ⬝ᵥ dz.s = 0 := by
  have hAx : A *ᵥ dz.x = 0 := by
    rw [hdz.primal_eq, hz.primal_eq, sub_self, neg_zero]
  have hds : dz.s = -(Aᵀ *ᵥ dz.y) := by
    ext j
    have hj := congrFun hdz.dual_eq j
    simp only [hz.dual_eq, sub_self, neg_zero, Pi.add_apply, Pi.zero_apply] at hj
    simp only [Pi.neg_apply]
    linarith
  calc
    dz.x ⬝ᵥ dz.s = dz.x ⬝ᵥ (-(Aᵀ *ᵥ dz.y)) := by rw [hds]
    _ = -(dz.x ⬝ᵥ (Aᵀ *ᵥ dz.y)) := dotProduct_neg _ _
    _ = -((dz.x ᵥ* Aᵀ) ⬝ᵥ dz.y) := by rw [Matrix.dotProduct_mulVec]
    _ = -((A *ᵥ dz.x) ⬝ᵥ dz.y) := by rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    _ = -(0 ⬝ᵥ dz.y) := by rw [hAx]
    _ = 0 := by simp only [zero_dotProduct, neg_zero]

/-- Exact affine evolution of the complementarity measure along a continuation Newton step:
`μ(α) = (1 - (1 - σ) * α) * μ`. -/
theorem compMeasure_add_smul_eq_of_isContinuationNewtonStep {m n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {c : Fin n → ℝ}
    {z dz : PrimalDualPoint m n} {σ : ℝ}
    (hz : StrictlyFeasiblePoint A b c z)
    (hdz : IsContinuationNewtonStep A b c z σ
      (Optimization.InteriorPoint.compMeasure z.x z.s) dz)
    (α : ℝ) :
    Optimization.InteriorPoint.compMeasure (z.x + α • dz.x) (z.s + α • dz.s) =
      (1 - (1 - σ) * α) * Optimization.InteriorPoint.compMeasure z.x z.s := by
  set μ := Optimization.InteriorPoint.compMeasure z.x z.s
  have hd_orth : dz.x ⬝ᵥ dz.s = 0 := dotProduct_dir_eq_zero hz hdz
  have hcomp_j : ∀ j : Fin n,
      (z.x + α • dz.x) j * (z.s + α • dz.s) j =
        (1 - α) * (z.x j * z.s j) + α * (σ * μ) + α ^ 2 * (dz.x j * dz.s j) := by
    intro j
    have hj := congrFun hdz.comp_eq j
    simp only [Pi.neg_apply] at hj
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      (z.x j + α * dz.x j) * (z.s j + α * dz.s j)
          = z.x j * z.s j + α * (z.s j * dz.x j + z.x j * dz.s j) +
              α ^ 2 * (dz.x j * dz.s j) := by ring
      _ = (1 - α) * (z.x j * z.s j) + α * (σ * μ) + α ^ 2 * (dz.x j * dz.s j) := by
          rw [hj]; ring
  have hdot_mu : z.x ⬝ᵥ z.s = (n : ℝ) * μ := by
    rw [show μ = Optimization.InteriorPoint.compMeasure z.x z.s from rfl,
      Optimization.InteriorPoint.compMeasure_def, Fintype.card_fin, ite_eq_right hn.ne']
    field_simp
  have hdot_step : (z.x + α • dz.x) ⬝ᵥ (z.s + α • dz.s) =
      (n : ℝ) * ((1 - (1 - σ) * α) * μ) := by
    calc
      (z.x + α • dz.x) ⬝ᵥ (z.s + α • dz.s)
          = ∑ j : Fin n,
              ((1 - α) * (z.x j * z.s j) + α * (σ * μ) + α ^ 2 * (dz.x j * dz.s j)) := by
            simp only [dotProduct, hcomp_j]
      _ = (1 - α) * (z.x ⬝ᵥ z.s) + (n : ℝ) * (α * (σ * μ)) + α ^ 2 * (dz.x ⬝ᵥ dz.s) := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
              Finset.card_fin, nsmul_eq_mul]
            rw [show ∑ i : Fin n, z.x i * z.s i = z.x ⬝ᵥ z.s from rfl,
              show ∑ i : Fin n, dz.x i * dz.s i = dz.x ⬝ᵥ dz.s from rfl]
            ring
      _ = (n : ℝ) * ((1 - (1 - σ) * α) * μ) := by
            rw [hdot_mu, hd_orth]
            ring
  rw [Optimization.InteriorPoint.compMeasure_def, Fintype.card_fin, ite_eq_right hn.ne',
    hdot_step]
  field_simp

/-- Repaired neighborhood preservation theorem: for any step size `0 < α ≤ repairedDelta A b c γ z`
with `0 < γ < 1`, `0 < n`, and `A.HasFullRowRank`, the updated iterate remains in
`OneSidedNbhd A b c γ`. -/
theorem mem_oneSidedNbhd_of_le_repairedDelta {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {c : Fin n → ℝ} {γ : ℝ} {z : PrimalDualPoint m n} {α : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hn : 0 < n) (hA : A.HasFullRowRank)
    (hz : z ∈ OneSidedNbhd A b c γ) (hα0 : 0 < α) (hα : α ≤ repairedDelta A b c γ z) :
    let μ := avgResidualMu A b c z
    let dz := continuationNewtonDir A b c z (centeringSigma μ) μ
    z + α • dz ∈ OneSidedNbhd A b c γ := by
  dsimp only
  set μ := avgResidualMu A b c z
  set σ := centeringSigma μ
  set dz := continuationNewtonDir A b c z σ μ
  have hsf : StrictlyFeasiblePoint A b c z := OneSidedNbhd.strictlyFeasible hz
  have hxs : ∀ j, 0 < z.x j ∧ 0 < z.s j := fun j ↦ ⟨hsf.x_pos j, hsf.s_pos j⟩
  have hdz : IsContinuationNewtonStep A b c z σ μ dz :=
    continuationNewtonDir_spec hA b c hxs σ μ
  have hμ_eq : μ = Optimization.InteriorPoint.compMeasure z.x z.s :=
    avgResidualMu_eq_compMeasure_of_strictlyFeasible hsf
  have hμ_pos : 0 < μ := avgResidualMu_pos_of_strictlyFeasible hn.ne' hsf
  have hσ_pos : 0 < σ := centeringSigma_pos hμ_pos
  have hσ_lt_one : σ < 1 := lt_of_le_of_lt (centeringSigma_le μ) (by norm_num)
  have hbeta_pos : 0 < betaMax dz.x dz.s := betaMax_pos hn hz hdz
  have hnum_pos : 0 < (1 - γ) * σ * μ := mul_pos (mul_pos (sub_pos.mpr hγ1) hσ_pos) hμ_pos
  have hdelta_pos : 0 < unclampedDelta A b c γ z := by
    rw [unclampedDelta_def]
    exact div_pos hnum_pos (sq_pos_of_pos hbeta_pos)
  have hα_le_one : α ≤ 1 := hα.trans (repairedDelta_le_one A b c γ z)
  have hα_le_unclamped : α ≤ unclampedDelta A b c γ z :=
    hα.trans (repairedDelta_le_unclampedDelta A b c γ z)
  have hcomp_t : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t ≤ unclampedDelta A b c γ z → ∀ j : Fin n,
      γ * Optimization.InteriorPoint.compMeasure (z.x + t • dz.x) (z.s + t • dz.s) ≤
        (z.x + t • dz.x) j * (z.s + t • dz.s) j := by
    intro t ht0 ht1 ht_unclamped j
    have hmu_t : Optimization.InteriorPoint.compMeasure (z.x + t • dz.x) (z.s + t • dz.s) =
        (1 - (1 - σ) * t) * μ := by
      simpa only [← hμ_eq] using
        compMeasure_add_smul_eq_of_isContinuationNewtonStep hn hsf (hμ_eq ▸ hdz) t
    have hj_step : (z.x + t • dz.x) j * (z.s + t • dz.s) j =
        (1 - t) * (z.x j * z.s j) + t * (σ * μ) + t ^ 2 * (dz.x j * dz.s j) := by
      have hj := congrFun hdz.comp_eq j
      simp only [Pi.neg_apply] at hj
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc
        (z.x j + t * dz.x j) * (z.s j + t * dz.s j)
            = z.x j * z.s j + t * (z.s j * dz.x j + z.x j * dz.s j) +
                t ^ 2 * (dz.x j * dz.s j) := by ring
        _ = (1 - t) * (z.x j * z.s j) + t * (σ * μ) + t ^ 2 * (dz.x j * dz.s j) := by
            rw [hj]; ring
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hlow_j : (1 - t) * (γ * μ) ≤ (1 - t) * (z.x j * z.s j) := by
      refine mul_le_mul_of_nonneg_left ?_ h1t
      simpa only [hμ_eq] using OneSidedNbhd.comp_lower hz j
    have hquad_j : -(t ^ 2 * betaMax dz.x dz.s ^ 2) ≤ t ^ 2 * (dz.x j * dz.s j) := by
      have hmul := mul_le_mul_of_nonneg_left (neg_betaMax_sq_le_mul dz.x dz.s j) (sq_nonneg t)
      linarith
    set θ := t / unclampedDelta A b c γ z
    have hθ1 : θ ≤ 1 := div_le_one_of_le₀ ht_unclamped hdelta_pos.le
    have ht_eq : t = θ * ((1 - γ) * σ * μ / betaMax dz.x dz.s ^ 2) :=
      (div_mul_cancel₀ t hdelta_pos.ne').symm
    have ht_quad : t * betaMax dz.x dz.s ^ 2 = θ * ((1 - γ) * σ * μ) := by
      have hbne : betaMax dz.x dz.s ^ 2 ≠ 0 := (sq_pos_of_pos hbeta_pos).ne'
      rw [ht_eq]
      field_simp
    have hrem_eq : (1 - γ) * σ * μ - t * betaMax dz.x dz.s ^ 2 =
        (1 - θ) * ((1 - γ) * σ * μ) := by
      rw [ht_quad]
      ring
    have hdiff_nonneg : 0 ≤ t * ((1 - γ) * σ * μ - t * betaMax dz.x dz.s ^ 2) := by
      rw [hrem_eq]
      exact mul_nonneg ht0 (mul_nonneg (sub_nonneg.mpr hθ1) hnum_pos.le)
    rw [hmu_t, hj_step]
    nlinarith
  have hprod_pos_t : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t ≤ unclampedDelta A b c γ z → ∀ j : Fin n,
      0 < (z.x + t • dz.x) j * (z.s + t • dz.s) j := by
    intro t ht0 ht1 ht_unclamped j
    have hmu_t : Optimization.InteriorPoint.compMeasure (z.x + t • dz.x) (z.s + t • dz.s) =
        (1 - (1 - σ) * t) * μ := by
      simpa only [← hμ_eq] using
        compMeasure_add_smul_eq_of_isContinuationNewtonStep hn hsf (hμ_eq ▸ hdz) t
    have h1σ : 0 < 1 - σ := sub_pos.mpr hσ_lt_one
    have h1σt : 0 < 1 - (1 - σ) * t := by
      have hmul : (1 - σ) * t ≤ (1 - σ) * 1 := mul_le_mul_of_nonneg_left ht1 h1σ.le
      linarith
    have hpos_lhs : 0 < γ * Optimization.InteriorPoint.compMeasure (z.x + t • dz.x)
        (z.s + t • dz.s) := by
      rw [hmu_t]
      exact mul_pos hγ0 (mul_pos h1σt hμ_pos)
    exact lt_of_lt_of_le hpos_lhs (hcomp_t t ht0 ht1 ht_unclamped j)
  have hx_pos : ∀ j : Fin n, 0 < (z + α • dz).x j := by
    intro j
    rw [PrimalDualPoint.add_x, PrimalDualPoint.smul_x]
    by_contra hle
    have hle' : z.x j + α * dz.x j ≤ 0 := not_lt.mp hle
    have hdx_neg : dz.x j < 0 := by
      by_contra hdx0
      have hdx_nonneg : 0 ≤ dz.x j := not_lt.mp hdx0
      linarith [hsf.x_pos j, mul_nonneg hα0.le hdx_nonneg]
    set t₀ := -z.x j / dz.x j
    have ht₀_pos : 0 < t₀ := div_pos_of_neg_of_neg (neg_lt_zero.mpr (hsf.x_pos j)) hdx_neg
    have ht₀_le : t₀ ≤ α := by
      have hneg_dx : 0 < -dz.x j := neg_pos.mpr hdx_neg
      have hmul : t₀ * (-dz.x j) ≤ α * (-dz.x j) := by
        have hne : dz.x j ≠ 0 := hdx_neg.ne
        have heq : t₀ * (-dz.x j) = z.x j := by
          simp only [t₀]
          field_simp
        rw [heq]
        linarith
      exact le_of_mul_le_mul_right hmul hneg_dx
    have hprod_pos := hprod_pos_t t₀ ht₀_pos.le (ht₀_le.trans hα_le_one)
      (ht₀_le.trans hα_le_unclamped) j
    have hx_zero : (z.x + t₀ • dz.x) j = 0 := by
      have hne : dz.x j ≠ 0 := hdx_neg.ne
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, t₀]
      field_simp
      ring
    rw [hx_zero, zero_mul] at hprod_pos
    exact lt_irrefl 0 hprod_pos
  have hs_pos : ∀ j : Fin n, 0 < (z + α • dz).s j := by
    intro j
    rw [PrimalDualPoint.add_s, PrimalDualPoint.smul_s]
    by_contra hle
    have hle' : z.s j + α * dz.s j ≤ 0 := not_lt.mp hle
    have hds_neg : dz.s j < 0 := by
      by_contra hds0
      have hds_nonneg : 0 ≤ dz.s j := not_lt.mp hds0
      linarith [hsf.s_pos j, mul_nonneg hα0.le hds_nonneg]
    set t₀ := -z.s j / dz.s j
    have ht₀_pos : 0 < t₀ := div_pos_of_neg_of_neg (neg_lt_zero.mpr (hsf.s_pos j)) hds_neg
    have ht₀_le : t₀ ≤ α := by
      have hneg_ds : 0 < -dz.s j := neg_pos.mpr hds_neg
      have hmul : t₀ * (-dz.s j) ≤ α * (-dz.s j) := by
        have hne : dz.s j ≠ 0 := hds_neg.ne
        have heq : t₀ * (-dz.s j) = z.s j := by
          simp only [t₀]
          field_simp
        rw [heq]
        linarith
      exact le_of_mul_le_mul_right hmul hneg_ds
    have hprod_pos := hprod_pos_t t₀ ht₀_pos.le (ht₀_le.trans hα_le_one)
      (ht₀_le.trans hα_le_unclamped) j
    have hs_zero : (z.s + t₀ • dz.s) j = 0 := by
      have hne : dz.s j ≠ 0 := hds_neg.ne
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, t₀]
      field_simp
      ring
    rw [hs_zero, mul_zero] at hprod_pos
    exact lt_irrefl 0 hprod_pos
  rw [mem_oneSidedNbhd_iff, strictlyFeasiblePoint_iff]
  refine ⟨⟨?_, ?_, hx_pos, hs_pos⟩, ?_⟩
  · rw [PrimalDualPoint.add_x, PrimalDualPoint.smul_x, Matrix.mulVec_add, Matrix.mulVec_smul,
      hdz.primal_eq, hsf.primal_eq, sub_self, neg_zero, smul_zero, add_zero]
  · rw [PrimalDualPoint.add_y, PrimalDualPoint.smul_y, PrimalDualPoint.add_s,
      PrimalDualPoint.smul_s, Matrix.mulVec_add, Matrix.mulVec_smul]
    have hsum : Aᵀ *ᵥ z.y + α • (Aᵀ *ᵥ dz.y) + (z.s + α • dz.s) =
        (Aᵀ *ᵥ z.y + z.s) + α • (Aᵀ *ᵥ dz.y + dz.s) := by
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsum, hdz.dual_eq, hsf.dual_eq, sub_self, neg_zero, smul_zero, add_zero]
  · intro j
    rw [PrimalDualPoint.add_x, PrimalDualPoint.smul_x, PrimalDualPoint.add_s,
      PrimalDualPoint.smul_s]
    exact hcomp_t α hα0.le hα_le_one hα_le_unclamped j

/-- Existential form of repaired one-sided neighborhood preservation along a continuation Newton
step. -/
theorem exists_pos_delta_mem_oneSidedNbhd {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {c : Fin n → ℝ} {γ : ℝ} {z : PrimalDualPoint m n}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hn : 0 < n) (hA : A.HasFullRowRank)
    (hz : z ∈ OneSidedNbhd A b c γ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ α : ℝ, 0 < α → α ≤ δ →
      let μ := avgResidualMu A b c z
      let dz := continuationNewtonDir A b c z (centeringSigma μ) μ
      z + α • dz ∈ OneSidedNbhd A b c γ :=
  ⟨repairedDelta A b c γ z, repairedDelta_pos hγ1 hn hA hz,
    fun _ hα0 hα ↦ mem_oneSidedNbhd_of_le_repairedDelta hγ0 hγ1 hn hA hz hα0 hα⟩

/-- Explicit `1 × 2` counterexample showing that the unclamped threshold
`δ = (1 - γ) * σ * μ / betaMax dz.x dz.s ^ 2` can exceed `1` (`2 < unclampedDelta`), and that at
step size `α = 2 ≤ unclampedDelta`, the updated iterate exits `OneSidedNbhd` with a negative primal
coordinate `(z + 2 • dz).x 0 < 0` and violates
`(z + 2 • dz).x 0 * (z + 2 • dz).s 0 ≥ γ * μ(2)`. -/
theorem lemma_3_1_unclamped_delta_counterexample :
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
    let b : Fin 1 → ℝ := ![101]
    let c : Fin 2 → ℝ := ![100, 1]
    let γ : ℝ := 1 / 1000
    let z : PrimalDualPoint 1 2 := ⟨![1, 100], ![0], ![100, 1]⟩
    let μ := avgResidualMu A b c z
    let dz := continuationNewtonDir A b c z (centeringSigma μ) μ
    A.HasFullRowRank ∧
      z ∈ OneSidedNbhd A b c γ ∧
      2 < unclampedDelta A b c γ z ∧
      z + (2 : ℝ) • dz ∉ OneSidedNbhd A b c γ ∧
      (z + (2 : ℝ) • dz).x 0 < 0 ∧
      (z + (2 : ℝ) • dz).x 0 * (z + (2 : ℝ) • dz).s 0 <
        γ * Optimization.InteriorPoint.compMeasure (z + (2 : ℝ) • dz).x (z + (2 : ℝ) • dz).s := by
  dsimp only
  set A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
  set b : Fin 1 → ℝ := ![101]
  set c : Fin 2 → ℝ := ![100, 1]
  set γ : ℝ := 1 / 1000
  set z : PrimalDualPoint 1 2 := ⟨![1, 100], ![0], ![100, 1]⟩
  have hA : A.HasFullRowRank := by
    rw [Matrix.hasFullRowRank_iff_surjective_mulVec]
    intro y
    refine ⟨![y 0, 0], ?_⟩
    ext i
    fin_cases i
    simp [A, Matrix.mulVec, dotProduct]
  have hxs : ∀ j : Fin 2, 0 < z.x j ∧ 0 < z.s j := by
    intro j
    fin_cases j <;> simp [z]
  have hcomp_z : Optimization.InteriorPoint.compMeasure z.x z.s = 100 := by
    rw [Optimization.InteriorPoint.compMeasure_def, Fintype.card_fin, ite_eq_right (by decide)]
    simp only [dotProduct, Fin.sum_univ_two, z]
    norm_num
  have hz : z ∈ OneSidedNbhd A b c γ := by
    rw [mem_oneSidedNbhd_iff, strictlyFeasiblePoint_iff]
    refine ⟨⟨?_, ?_, fun j ↦ (hxs j).1, fun j ↦ (hxs j).2⟩, ?_⟩
    · ext i
      fin_cases i
      simp [A, b, z, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      norm_num
    · ext j
      fin_cases j <;> simp [A, c, z]
    · intro j
      rw [hcomp_z]
      fin_cases j <;> simp [γ, z] <;> norm_num
  have hμ : avgResidualMu A b c z = 100 := by
    rw [avgResidualMu_eq_compMeasure_of_strictlyFeasible (OneSidedNbhd.strictlyFeasible hz),
      hcomp_z]
  have hσ : centeringSigma (avgResidualMu A b c z) = 1 / 20 := by
    rw [hμ, centeringSigma_def]
    norm_num
  set dzExact : PrimalDualPoint 1 2 :=
    ⟨![-9405 / 10001, 9405 / 10001], ![9595 / 10001], ![-9595 / 10001, -9595 / 10001]⟩
  have hstep : IsContinuationNewtonStep A b c z (1 / 20) 100 dzExact := by
    have hsf := OneSidedNbhd.strictlyFeasible hz
    rw [isContinuationNewtonStep_iff, hsf.primal_eq, hsf.dual_eq, sub_self, sub_self, neg_zero]
    refine ⟨?_, ?_, ?_⟩
    · ext i
      fin_cases i
      simp [A, dzExact, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      norm_num
    · ext j
      fin_cases j <;> simp [A, dzExact] <;> norm_num
    · ext j
      fin_cases j <;> simp [z, dzExact] <;> norm_num
  have hdz_eq : continuationNewtonDir A b c z
      (centeringSigma (avgResidualMu A b c z)) (avgResidualMu A b c z) = dzExact := by
    rw [hσ, hμ]
    exact (continuationNewtonDir_eq hA hxs hstep).symm
  have hbeta : betaMax dzExact.x dzExact.s = 9595 / 10001 := by
    rw [betaMax_def, dite_eq_left (by omega : 0 < 2)]
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun j _ ↦ ?_
      fin_cases j <;> simp [dzExact] <;> norm_num
    · have h0 := Finset.le_sup' (fun j : Fin 2 ↦ max |dzExact.x j| |dzExact.s j|)
        (Finset.mem_univ 0)
      have hle : (9595 / 10001 : ℝ) ≤ max |dzExact.x 0| |dzExact.s 0| := by
        simp [dzExact]
        norm_num
      exact hle.trans h0
  have hunclamped : 2 < unclampedDelta A b c γ z := by
    rw [unclampedDelta_def]
    dsimp only
    rw [hdz_eq, hσ, hμ, hbeta]
    norm_num [γ]
  have hx0_neg : (z + (2 : ℝ) • dzExact).x 0 < 0 := by
    simp only [PrimalDualPoint.add_x, PrimalDualPoint.smul_x, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, z, dzExact, Matrix.cons_val_zero]
    norm_num
  have hcomp_ineq : (z + (2 : ℝ) • dzExact).x 0 * (z + (2 : ℝ) • dzExact).s 0 <
      γ * Optimization.InteriorPoint.compMeasure (z + (2 : ℝ) • dzExact).x
        (z + (2 : ℝ) • dzExact).s := by
    have hcomp2 : Optimization.InteriorPoint.compMeasure (z + (2 : ℝ) • dzExact).x
        (z + (2 : ℝ) • dzExact).s = -90 := by
      rw [Optimization.InteriorPoint.compMeasure_def, Fintype.card_fin, ite_eq_right (by decide)]
      simp only [dotProduct, Fin.sum_univ_two, PrimalDualPoint.add_x, PrimalDualPoint.smul_x,
        PrimalDualPoint.add_s, PrimalDualPoint.smul_s, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        z, dzExact]
      norm_num
    rw [hcomp2]
    simp only [PrimalDualPoint.add_x, PrimalDualPoint.smul_x, PrimalDualPoint.add_s,
      PrimalDualPoint.smul_s, Pi.add_apply, Pi.smul_apply, smul_eq_mul, z, dzExact,
      Matrix.cons_val_zero, γ]
    norm_num
  rw [hdz_eq]
  refine ⟨hA, hz, hunclamped, fun hmem ↦ ?_, hx0_neg, hcomp_ineq⟩
  exact absurd ((OneSidedNbhd.strictlyFeasible hmem).x_pos 0) (not_lt.mpr hx0_neg.le)

end NeighborhoodPreservation

/-! ### 3. Uniform Coordinate Bounds Along PFMTRLP Iterates -/

section UniformCoordinateBounds

/-- One step of `pfmtrlpNext` does not increase the complementarity measure `compMeasure`. -/
theorem compMeasure_pfmtrlpNext_le {m n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.HasFullRowRank) (b : Fin m → ℝ) (c : Fin n → ℝ)
    {st : PfmtrlpIterate m n} (hz : StrictlyFeasiblePoint A b c st.point) (hdt : 0 < st.dt) :
    Optimization.InteriorPoint.compMeasure (pfmtrlpNext A b c st).point.x
      (pfmtrlpNext A b c st).point.s ≤
      Optimization.InteriorPoint.compMeasure st.point.x st.point.s := by
  rw [pfmtrlpNext_def]
  dsimp only
  split_ifs with hacc
  · set μ := avgResidualMu A b c st.point
    set σ := centeringSigma μ
    set dz := continuationNewtonDir A b c st.point σ μ
    set α := st.dt / (1 + st.dt)
    have hxs : ∀ j, 0 < st.point.x j ∧ 0 < st.point.s j := fun j ↦ ⟨hz.x_pos j, hz.s_pos j⟩
    have hdz : IsContinuationNewtonStep A b c st.point σ μ dz :=
      continuationNewtonDir_spec hA b c hxs σ μ
    have hμ_eq : μ = Optimization.InteriorPoint.compMeasure st.point.x st.point.s :=
      avgResidualMu_eq_compMeasure_of_strictlyFeasible hz
    rw [PrimalDualPoint.add_x, PrimalDualPoint.smul_x, PrimalDualPoint.add_s,
      PrimalDualPoint.smul_s,
      compMeasure_add_smul_eq_of_isContinuationNewtonStep hn hz (hμ_eq ▸ hdz) α]
    have hα_pos : 0 < α := div_pos hdt (by linarith)
    have h1σ : 0 ≤ 1 - σ := sub_nonneg.mpr (centeringSigma_le_one μ)
    have hfactor : 1 - (1 - σ) * α ≤ 1 := by linarith [mul_nonneg h1σ hα_pos.le]
    have hcomp_nonneg : 0 ≤ Optimization.InteriorPoint.compMeasure st.point.x st.point.s :=
      Optimization.InteriorPoint.compMeasure_nonneg (fun j ↦ (hz.x_pos j).le)
        (fun j ↦ (hz.s_pos j).le)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hfactor hcomp_nonneg
  · exact le_rfl

/-- The complementarity measure sequence along `pfmtrlpSeq` is antitone. -/
theorem compMeasure_pfmtrlpSeq_antitone {m n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.HasFullRowRank) (b : Fin m → ℝ) (c : Fin n → ℝ)
    {z₀ : PrimalDualPoint m n} (hz : StrictlyFeasiblePoint A b c z₀)
    {dt₀ : ℝ} (hdt : 0 < dt₀) :
    Antitone (fun k ↦ Optimization.InteriorPoint.compMeasure
      (pfmtrlpSeq A b c z₀ dt₀ k).point.x (pfmtrlpSeq A b c z₀ dt₀ k).point.s) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rw [pfmtrlpSeq_succ]
  exact compMeasure_pfmtrlpNext_le hn hA b c
    (pfmtrlpSeq_strictlyFeasible hA b c hz dt₀ k) (pfmtrlpSeq_dt_pos A b c z₀ hdt k)

/-- For all iterations `k`, the complementarity measure along `pfmtrlpSeq` is bounded above by the
initial complementarity measure `compMeasure z₀.x z₀.s`. -/
theorem compMeasure_pfmtrlpSeq_le_init {m n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.HasFullRowRank) (b : Fin m → ℝ) (c : Fin n → ℝ)
    {z₀ : PrimalDualPoint m n} (hz : StrictlyFeasiblePoint A b c z₀)
    {dt₀ : ℝ} (hdt : 0 < dt₀) (k : ℕ) :
    Optimization.InteriorPoint.compMeasure
      (pfmtrlpSeq A b c z₀ dt₀ k).point.x (pfmtrlpSeq A b c z₀ dt₀ k).point.s ≤
      Optimization.InteriorPoint.compMeasure z₀.x z₀.s := by
  simpa only [pfmtrlpSeq_zero] using
    compMeasure_pfmtrlpSeq_antitone hn hA b c hz hdt (Nat.zero_le k)

/-- Orthogonality of primal and dual-slack differences `(z.x - z₀.x) ⬝ᵥ (z.s - z₀.s) = 0` for any
two strictly feasible primal–dual points. -/
theorem dotProduct_sub_eq_zero_of_strictlyFeasible {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {c : Fin n → ℝ}
    {z z₀ : PrimalDualPoint m n}
    (hz : StrictlyFeasiblePoint A b c z) (hz₀ : StrictlyFeasiblePoint A b c z₀) :
    (z.x - z₀.x) ⬝ᵥ (z.s - z₀.s) = 0 := by
  have hAx : A *ᵥ (z.x - z₀.x) = 0 := by
    rw [Matrix.mulVec_sub, hz.primal_eq, hz₀.primal_eq, sub_self]
  have hds : z.s - z₀.s = -(Aᵀ *ᵥ (z.y - z₀.y)) := by
    ext j
    have hj1 := congrFun hz.dual_eq j
    have hj0 := congrFun hz₀.dual_eq j
    simp only [Matrix.mulVec_sub, Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at hj1 hj0 ⊢
    linarith
  calc
    (z.x - z₀.x) ⬝ᵥ (z.s - z₀.s)
        = (z.x - z₀.x) ⬝ᵥ (-(Aᵀ *ᵥ (z.y - z₀.y))) := by rw [hds]
    _ = -((z.x - z₀.x) ⬝ᵥ (Aᵀ *ᵥ (z.y - z₀.y))) := dotProduct_neg _ _
    _ = -(((z.x - z₀.x) ᵥ* Aᵀ) ⬝ᵥ (z.y - z₀.y)) := by rw [Matrix.dotProduct_mulVec]
    _ = -((A *ᵥ (z.x - z₀.x)) ⬝ᵥ (z.y - z₀.y)) := by
          rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    _ = -(0 ⬝ᵥ (z.y - z₀.y)) := by rw [hAx]
    _ = 0 := by simp only [zero_dotProduct, neg_zero]

/-- Uniform positive lower and upper coordinate bounds for `(x_k, s_k)` along `pfmtrlpSeq` whenever
all iterates lie in `OneSidedNbhd A b c γ` and `compMeasure` is bounded below by `C_μ > 0`. -/
theorem exists_coord_bounds_of_oneSidedNbhd {m n : ℕ} {γ C_μ : ℝ}
    (hγ : 0 < γ) (hn : 0 < n) {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.HasFullRowRank)
    (b : Fin m → ℝ) (c : Fin n → ℝ) {z₀ : PrimalDualPoint m n}
    (hz₀ : StrictlyFeasiblePoint A b c z₀) {dt₀ : ℝ} (hdt : 0 < dt₀) (hCμ : 0 < C_μ)
    (hk : ∀ k : ℕ,
      (pfmtrlpSeq A b c z₀ dt₀ k).point ∈ OneSidedNbhd A b c γ ∧
        C_μ ≤ Optimization.InteriorPoint.compMeasure
          (pfmtrlpSeq A b c z₀ dt₀ k).point.x (pfmtrlpSeq A b c z₀ dt₀ k).point.s) :
    ∃ C_min > 0, ∃ C_max > 0, ∀ (k : ℕ) (j : Fin n),
      C_min ≤ (pfmtrlpSeq A b c z₀ dt₀ k).point.x j ∧
        (pfmtrlpSeq A b c z₀ dt₀ k).point.x j ≤ C_max ∧
        C_min ≤ (pfmtrlpSeq A b c z₀ dt₀ k).point.s j ∧
        (pfmtrlpSeq A b c z₀ dt₀ k).point.s j ≤ C_max := by
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set s₀_min := Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ z₀.s
  set x₀_min := Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ z₀.x
  have hs₀_min_pos : 0 < s₀_min := by
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ z₀.s
    change 0 < Finset.univ.inf' _ z₀.s
    rw [hj]
    exact hz₀.s_pos j
  have hx₀_min_pos : 0 < x₀_min := by
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ z₀.x
    change 0 < Finset.univ.inf' _ z₀.x
    rw [hj]
    exact hz₀.x_pos j
  have hdot₀_pos : 0 < z₀.x ⬝ᵥ z₀.s :=
    Finset.sum_pos (fun j _ ↦ mul_pos (hz₀.x_pos j) (hz₀.s_pos j)) Finset.univ_nonempty
  set C_max := max (2 * (z₀.x ⬝ᵥ z₀.s) / s₀_min) (2 * (z₀.x ⬝ᵥ z₀.s) / x₀_min)
  have hC_max_pos : 0 < C_max :=
    lt_max_of_lt_left (div_pos (mul_pos two_pos hdot₀_pos) hs₀_min_pos)
  set C_min := γ * C_μ / C_max
  have hC_min_pos : 0 < C_min := div_pos (mul_pos hγ hCμ) hC_max_pos
  refine ⟨C_min, hC_min_pos, C_max, hC_max_pos, fun k j ↦ ?_⟩
  set z_k := (pfmtrlpSeq A b c z₀ dt₀ k).point
  have hz_k : StrictlyFeasiblePoint A b c z_k := OneSidedNbhd.strictlyFeasible (hk k).1
  have horth : (z_k.x - z₀.x) ⬝ᵥ (z_k.s - z₀.s) = 0 :=
    dotProduct_sub_eq_zero_of_strictlyFeasible hz_k hz₀
  have hcross_eq : z_k.x ⬝ᵥ z₀.s + z_k.s ⬝ᵥ z₀.x = z_k.x ⬝ᵥ z_k.s + z₀.x ⬝ᵥ z₀.s := by
    have hexp : (z_k.x - z₀.x) ⬝ᵥ (z_k.s - z₀.s) =
        z_k.x ⬝ᵥ z_k.s - z_k.x ⬝ᵥ z₀.s - z_k.s ⬝ᵥ z₀.x + z₀.x ⬝ᵥ z₀.s := by
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm z₀.x z_k.s]
      ring
    linarith
  have hdot_le : z_k.x ⬝ᵥ z_k.s ≤ z₀.x ⬝ᵥ z₀.s := by
    have hcomp_le := compMeasure_pfmtrlpSeq_le_init hn hA b c hz₀ hdt k
    have h1 : z_k.x ⬝ᵥ z_k.s =
        (n : ℝ) * Optimization.InteriorPoint.compMeasure z_k.x z_k.s := by
      rw [Optimization.InteriorPoint.compMeasure_def, Fintype.card_fin, ite_eq_right hn.ne']
      field_simp
    have h0 : z₀.x ⬝ᵥ z₀.s = (n : ℝ) * Optimization.InteriorPoint.compMeasure z₀.x z₀.s := by
      rw [Optimization.InteriorPoint.compMeasure_def, Fintype.card_fin, ite_eq_right hn.ne']
      field_simp
    rw [h1, h0]
    exact mul_le_mul_of_nonneg_left hcomp_le (Nat.cast_nonneg n)
  have hxs₀_nonneg : 0 ≤ z_k.x ⬝ᵥ z₀.s :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hz_k.x_pos i).le (hz₀.s_pos i).le
  have hsx₀_nonneg : 0 ≤ z_k.s ⬝ᵥ z₀.x :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hz_k.s_pos i).le (hz₀.x_pos i).le
  have hxj_le : z_k.x j ≤ C_max := by
    have hterm : z_k.x j * z₀.s j ≤ z_k.x ⬝ᵥ z₀.s :=
      Finset.single_le_sum (fun i _ ↦ mul_nonneg (hz_k.x_pos i).le (hz₀.s_pos i).le)
        (Finset.mem_univ j)
    have hprod_le : z_k.x j * s₀_min ≤ 2 * (z₀.x ⬝ᵥ z₀.s) := by
      have hsmin_le : z_k.x j * s₀_min ≤ z_k.x j * z₀.s j :=
        mul_le_mul_of_nonneg_left (Finset.inf'_le z₀.s (Finset.mem_univ j)) (hz_k.x_pos j).le
      linarith
    exact ((le_div_iff₀ hs₀_min_pos).mpr hprod_le).trans (le_max_left _ _)
  have hsj_le : z_k.s j ≤ C_max := by
    have hterm : z_k.s j * z₀.x j ≤ z_k.s ⬝ᵥ z₀.x :=
      Finset.single_le_sum (fun i _ ↦ mul_nonneg (hz_k.s_pos i).le (hz₀.x_pos i).le)
        (Finset.mem_univ j)
    have hprod_le : z_k.s j * x₀_min ≤ 2 * (z₀.x ⬝ᵥ z₀.s) := by
      have hxmin_le : z_k.s j * x₀_min ≤ z_k.s j * z₀.x j :=
        mul_le_mul_of_nonneg_left (Finset.inf'_le z₀.x (Finset.mem_univ j)) (hz_k.s_pos j).le
      linarith
    exact ((le_div_iff₀ hx₀_min_pos).mpr hprod_le).trans (le_max_right _ _)
  have hcomp_prod : γ * C_μ ≤ z_k.x j * z_k.s j := by
    have h1 := OneSidedNbhd.comp_lower (hk k).1 j
    have h2 := mul_le_mul_of_nonneg_left (hk k).2 hγ.le
    exact h2.trans h1
  have hxj_ge : C_min ≤ z_k.x j := by
    rw [div_le_iff₀ hC_max_pos]
    exact hcomp_prod.trans (mul_le_mul_of_nonneg_left hsj_le (hz_k.x_pos j).le)
  have hsj_ge : C_min ≤ z_k.s j := by
    rw [div_le_iff₀ hC_max_pos]
    have hmul := mul_le_mul_of_nonneg_right hxj_le (hz_k.s_pos j).le
    rw [mul_comm C_max (z_k.s j)] at hmul
    exact hcomp_prod.trans hmul
  exact ⟨hxj_ge, hxj_le, hsj_ge, hsj_le⟩

end UniformCoordinateBounds

/-! ### 4. Uniform Newton Step Norm Bounds -/

section UniformNewtonStepBounds

private lemma euclid_norm_sq_toLp {k : ℕ} (v : Fin k → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, abs_mul_abs_self, dotProduct, sq]

/-- Extremal singular-value bounds for a full-row-rank matrix `A : Matrix (Fin m) (Fin n) ℝ` with
`0 < m`: there exist `0 < lamMin ≤ lamMax` such that
`lamMin ^ 2 * (w ⬝ᵥ w) ≤ (Aᵀ *ᵥ w) ⬝ᵥ (Aᵀ *ᵥ w) ≤ lamMax ^ 2 * (w ⬝ᵥ w)` for all `w`. -/
theorem exists_singularValue_bounds_of_hasFullRowRank {m n : ℕ} (hm : 0 < m)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.HasFullRowRank) :
    ∃ lamMin > 0, ∃ lamMax ≥ lamMin, ∀ w : Fin m → ℝ,
      lamMin ^ 2 * (w ⬝ᵥ w) ≤ (Aᵀ *ᵥ w) ⬝ᵥ (Aᵀ *ᵥ w) ∧
        (Aᵀ *ᵥ w) ⬝ᵥ (Aᵀ *ᵥ w) ≤ lamMax ^ 2 * (w ⬝ᵥ w) := by
  let _ : Nontrivial (EuclideanSpace ℝ (Fin m)) := ⟨⟨WithLp.toLp 2 (fun _ ↦ 0),
    WithLp.toLp 2 (fun _ ↦ 1), fun h ↦
      zero_ne_one (congrFun (congrArg WithLp.ofLp h) ⟨0, hm⟩)⟩⟩
  set S : Set (EuclideanSpace ℝ (Fin m)) := Metric.sphere 0 1
  have hS_ne : S.Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  have hS_cpt : IsCompact S := isCompact_sphere 0 1
  let T : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun w ↦ WithLp.toLp 2 (Aᵀ *ᵥ w.ofLp)
      map_add' := fun u v ↦ by
        ext j
        simp [Matrix.mulVec_add]
      map_smul' := fun r w ↦ by
        ext j
        simp [Matrix.mulVec_smul] }
  set f : EuclideanSpace ℝ (Fin m) → ℝ := fun w ↦ ‖T w‖
  have hf_cont : Continuous f := T.toContinuousLinearMap.continuous.norm
  obtain ⟨wMin, hwMin_mem, hwMin_isMin⟩ := hS_cpt.exists_isMinOn hS_ne hf_cont.continuousOn
  obtain ⟨wMax, _, hwMax_isMax⟩ := hS_cpt.exists_isMaxOn hS_ne hf_cont.continuousOn
  set lamMin := f wMin
  set lamMax := f wMax
  have hlamMin_pos : 0 < lamMin := by
    refine lt_of_le_of_ne (norm_nonneg _) (fun h0 ↦ ?_)
    have hker : Aᵀ *ᵥ wMin.ofLp = 0 := by
      have hlp : T wMin = 0 := norm_eq_zero.mp h0.symm
      exact congrArg WithLp.ofLp hlp
    have hwMin_zero : wMin = 0 := by
      have hw_ofLp : wMin.ofLp = 0 := by
        ext i
        obtain ⟨u, hu⟩ := hA.surjective_mulVec (Pi.single i 1)
        calc
          wMin.ofLp i = (Pi.single i (1 : ℝ)) ⬝ᵥ wMin.ofLp := by
            simp only [dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          _ = (A *ᵥ u) ⬝ᵥ wMin.ofLp := by rw [hu]
          _ = wMin.ofLp ⬝ᵥ (A *ᵥ u) := dotProduct_comm _ _
          _ = (wMin.ofLp ᵥ* A) ⬝ᵥ u := by rw [Matrix.dotProduct_mulVec]
          _ = (Aᵀ *ᵥ wMin.ofLp) ⬝ᵥ u := by rw [← Matrix.mulVec_transpose]
          _ = 0 ⬝ᵥ u := by rw [hker]
          _ = 0 := zero_dotProduct u
      exact (WithLp.equiv 2 (Fin m → ℝ)).injective hw_ofLp
    have hnorm1 : ‖wMin‖ = 1 := mem_sphere_zero_iff_norm.mp hwMin_mem
    rw [hwMin_zero, norm_zero] at hnorm1
    exact zero_ne_one hnorm1
  have hlamMin_le_lamMax : lamMin ≤ lamMax := hwMax_isMax hwMin_mem
  refine ⟨lamMin, hlamMin_pos, lamMax, hlamMin_le_lamMax, fun w ↦ ?_⟩
  by_cases hw : w = 0
  · subst hw
    simp
  · set u : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 w
    have hu_ne : u ≠ 0 := fun h ↦ hw (congrArg WithLp.ofLp h)
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    set u₀ : EuclideanSpace ℝ (Fin m) := (‖u‖⁻¹) • u
    have hu₀_mem : u₀ ∈ S := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu_pos),
        inv_mul_cancel₀ hu_pos.ne']
    have hscale : f u₀ = ‖u‖⁻¹ * f u := by
      have hvec : Aᵀ *ᵥ u₀.ofLp = (‖u‖⁻¹) • (Aᵀ *ᵥ u.ofLp) :=
        Matrix.mulVec_smul Aᵀ (‖u‖⁻¹) u.ofLp
      have hlp : T u₀ = (‖u‖⁻¹) • T u := by
        apply (WithLp.equiv 2 (Fin n → ℝ)).injective
        exact hvec
      rw [show f u₀ = ‖T u₀‖ from rfl, hlp, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hu_pos)]
    have hmin_le : lamMin * ‖u‖ ≤ f u := by
      have h1 : lamMin ≤ ‖u‖⁻¹ * f u := hscale ▸ hwMin_isMin hu₀_mem
      have h2 := mul_le_mul_of_nonneg_right h1 hu_pos.le
      rwa [mul_right_comm, inv_mul_cancel₀ hu_pos.ne', one_mul] at h2
    have hle_max : f u ≤ lamMax * ‖u‖ := by
      have h1 : ‖u‖⁻¹ * f u ≤ lamMax := hscale ▸ hwMax_isMax hu₀_mem
      have h2 := mul_le_mul_of_nonneg_right h1 hu_pos.le
      rwa [mul_right_comm, inv_mul_cancel₀ hu_pos.ne', one_mul] at h2
    have hdot_u : ‖u‖ ^ 2 = w ⬝ᵥ w := euclid_norm_sq_toLp w
    have hdot_Au : (f u) ^ 2 = (Aᵀ *ᵥ w) ⬝ᵥ (Aᵀ *ᵥ w) := euclid_norm_sq_toLp (Aᵀ *ᵥ w)
    constructor
    · have hsq : (lamMin * ‖u‖) ^ 2 ≤ (f u) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hlamMin_pos.le hu_pos.le) hmin_le 2
      rw [mul_pow, hdot_u, hdot_Au] at hsq
      exact hsq
    · have hsq : (f u) ^ 2 ≤ (lamMax * ‖u‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle_max 2
      rw [mul_pow, hdot_u, hdot_Au] at hsq
      exact hsq

/-- Quadratic form bounds `(C_min * lamMin^2 / C_max) * ‖w‖^2 ≤ wᵀ (A X S⁻¹ Aᵀ) w ≤
(C_max * lamMax^2 / C_min) * ‖w‖^2` for the normal-equations matrix. -/
theorem normalMatrix_quadratic_bounds {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {x s : Fin n → ℝ} {C_min C_max lamMin lamMax : ℝ}
    (hCmin : 0 < C_min) (hCmax : 0 < C_max)
    (hxs : ∀ j, C_min ≤ x j ∧ x j ≤ C_max ∧ C_min ≤ s j ∧ s j ≤ C_max)
    (hlam : ∀ w : Fin m → ℝ,
      lamMin ^ 2 * (w ⬝ᵥ w) ≤ (Aᵀ *ᵥ w) ⬝ᵥ (Aᵀ *ᵥ w) ∧
        (Aᵀ *ᵥ w) ⬝ᵥ (Aᵀ *ᵥ w) ≤ lamMax ^ 2 * (w ⬝ᵥ w))
    (w : Fin m → ℝ) :
    (C_min * lamMin ^ 2 / C_max) * (w ⬝ᵥ w) ≤
      w ⬝ᵥ ((A * Optimization.InteriorPoint.ipmScalingDiag x s * Aᵀ) *ᵥ w) ∧
    w ⬝ᵥ ((A * Optimization.InteriorPoint.ipmScalingDiag x s * Aᵀ) *ᵥ w) ≤
      (C_max * lamMax ^ 2 / C_min) * (w ⬝ᵥ w) := by
  set u := Aᵀ *ᵥ w
  have hquad_eq : w ⬝ᵥ ((A * Optimization.InteriorPoint.ipmScalingDiag x s * Aᵀ) *ᵥ w) =
      ∑ j : Fin n, (x j / s j) * (u j * u j) := by
    calc
      w ⬝ᵥ ((A * Optimization.InteriorPoint.ipmScalingDiag x s * Aᵀ) *ᵥ w)
          = w ⬝ᵥ (A *ᵥ (Optimization.InteriorPoint.ipmScalingDiag x s *ᵥ u)) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = (w ᵥ* A) ⬝ᵥ (Optimization.InteriorPoint.ipmScalingDiag x s *ᵥ u) := by
            rw [Matrix.dotProduct_mulVec]
      _ = u ⬝ᵥ (Optimization.InteriorPoint.ipmScalingDiag x s *ᵥ u) := by
            rw [← Matrix.mulVec_transpose]
      _ = ∑ j : Fin n, (x j / s j) * (u j * u j) := by
            simp only [dotProduct, Optimization.InteriorPoint.ipmScalingDiag_def,
              Matrix.mulVec_diagonal]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
  have hratio : ∀ j : Fin n, C_min / C_max ≤ x j / s j ∧ x j / s j ≤ C_max / C_min := by
    intro j
    have hsj : 0 < s j := lt_of_lt_of_le hCmin (hxs j).2.2.1
    have hxj : 0 ≤ x j := (lt_of_lt_of_le hCmin (hxs j).1).le
    constructor
    · rw [div_le_div_iff₀ hCmax hsj]
      exact mul_le_mul (hxs j).1 (hxs j).2.2.2 hsj.le hxj
    · rw [div_le_div_iff₀ hsj hCmin]
      exact mul_le_mul (hxs j).2.1 (hxs j).2.2.1 hCmin.le hCmax.le
  have hsum_low : (C_min / C_max) * (u ⬝ᵥ u) ≤ ∑ j : Fin n, (x j / s j) * (u j * u j) := by
    rw [dotProduct, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_right (hratio j).1 (mul_self_nonneg (u j))
  have hsum_high : ∑ j : Fin n, (x j / s j) * (u j * u j) ≤ (C_max / C_min) * (u ⬝ᵥ u) := by
    rw [dotProduct, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_right (hratio j).2 (mul_self_nonneg (u j))
  have hCratio_pos : 0 ≤ C_min / C_max := div_nonneg hCmin.le hCmax.le
  have hCratio_pos' : 0 ≤ C_max / C_min := div_nonneg hCmax.le hCmin.le
  rw [hquad_eq]
  constructor
  · have h1 := mul_le_mul_of_nonneg_left (hlam w).1 hCratio_pos
    have h2 : (C_min / C_max) * (lamMin ^ 2 * (w ⬝ᵥ w)) =
        (C_min * lamMin ^ 2 / C_max) * (w ⬝ᵥ w) := by ring
    exact (h2 ▸ h1).trans hsum_low
  · have h1 := mul_le_mul_of_nonneg_left (hlam w).2 hCratio_pos'
    have h2 : (C_max / C_min) * (lamMax ^ 2 * (w ⬝ᵥ w)) =
        (C_max * lamMax ^ 2 / C_min) * (w ⬝ᵥ w) := by ring
    exact hsum_high.trans (h2 ▸ h1)

private lemma vecNorm_sum_sq_le_sq_sum {n : ℕ} {v : Fin n → ℝ} (hv : ∀ j, 0 ≤ v j) :
    Optimization.InteriorPoint.vecNorm v ≤ ∑ j : Fin n, v j := by
  rw [Optimization.InteriorPoint.vecNorm_def, Real.sqrt_le_iff]
  refine ⟨Finset.sum_nonneg fun j _ ↦ hv j, ?_⟩
  simpa only [dotProduct, sq] using Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ hv j

private lemma vecNorm_const_le_mul {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 ≤ a) :
    Optimization.InteriorPoint.vecNorm (fun _ : Fin n ↦ a) ≤ (n : ℝ) * a := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  rw [Optimization.InteriorPoint.vecNorm_def, Real.sqrt_le_iff]
  refine ⟨mul_nonneg (Nat.cast_nonneg n) ha, ?_⟩
  simp only [dotProduct, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  calc
    (n : ℝ) * (a * a) = (n : ℝ) * a ^ 2 := by ring
    _ ≤ (n : ℝ) ^ 2 * a ^ 2 := mul_le_mul_of_nonneg_right hnsq (sq_nonneg a)
    _ = ((n : ℝ) * a) ^ 2 := by ring

private lemma vecNorm_le_of_abs_le {n : ℕ} {u v : Fin n → ℝ} (h : ∀ j, |u j| ≤ |v j|) :
    Optimization.InteriorPoint.vecNorm u ≤ Optimization.InteriorPoint.vecNorm v := by
  rw [Optimization.InteriorPoint.vecNorm_def, Optimization.InteriorPoint.vecNorm_def]
  refine Real.sqrt_le_sqrt ?_
  simp only [dotProduct]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simpa only [← sq, sq_abs] using pow_le_pow_left₀ (abs_nonneg (u j)) (h j) 2

/-- Uniform Euclidean norm bounds on the continuation Newton step components `Δx_k` and `Δs_k`
along `pfmtrlpSeq` whenever all iterates lie in `OneSidedNbhd A b c γ` and `compMeasure` is
bounded below by `C_μ > 0`. -/
theorem exists_newtonDir_norm_bounds {m n : ℕ} {γ C_μ : ℝ}
    (hγ : 0 < γ) (hn : 0 < n) {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.HasFullRowRank)
    (b : Fin m → ℝ) (c : Fin n → ℝ) {z₀ : PrimalDualPoint m n}
    (hz₀ : StrictlyFeasiblePoint A b c z₀) {dt₀ : ℝ} (hdt : 0 < dt₀) (hCμ : 0 < C_μ)
    (hk : ∀ k : ℕ,
      (pfmtrlpSeq A b c z₀ dt₀ k).point ∈ OneSidedNbhd A b c γ ∧
        C_μ ≤ Optimization.InteriorPoint.compMeasure
          (pfmtrlpSeq A b c z₀ dt₀ k).point.x (pfmtrlpSeq A b c z₀ dt₀ k).point.s) :
    ∃ C_dx > 0, ∃ C_ds > 0, ∀ k : ℕ,
      let z_k := (pfmtrlpSeq A b c z₀ dt₀ k).point
      let μ_k := avgResidualMu A b c z_k
      let dz_k := continuationNewtonDir A b c z_k (centeringSigma μ_k) μ_k
      Optimization.InteriorPoint.vecNorm dz_k.x ≤ C_dx ∧
        Optimization.InteriorPoint.vecNorm dz_k.s ≤ C_ds := by
  dsimp only
  obtain ⟨C_min, hCmin, C_max, hCmax, hxs_bound⟩ :=
    exists_coord_bounds_of_oneSidedNbhd hγ hn hA b c hz₀ hdt hCμ hk
  set μ₀ := Optimization.InteriorPoint.compMeasure z₀.x z₀.s
  have hμ₀_pos : 0 < μ₀ := by
    have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact Optimization.InteriorPoint.compMeasure_pos hz₀.x_pos hz₀.s_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hr_bound : ∀ k : ℕ,
      let z_k := (pfmtrlpSeq A b c z₀ dt₀ k).point
      let μ_k := avgResidualMu A b c z_k
      let σ_k := centeringSigma μ_k
      Optimization.InteriorPoint.vecNorm (fun j ↦ z_k.x j * z_k.s j - σ_k * μ_k) ≤
        2 * (n : ℝ) * μ₀ := by
    intro k
    dsimp only
    set z_k := (pfmtrlpSeq A b c z₀ dt₀ k).point
    set μ_k := avgResidualMu A b c z_k
    set σ_k := centeringSigma μ_k
    have hz_k : StrictlyFeasiblePoint A b c z_k := OneSidedNbhd.strictlyFeasible (hk k).1
    have hμ_eq : μ_k = Optimization.InteriorPoint.compMeasure z_k.x z_k.s :=
      avgResidualMu_eq_compMeasure_of_strictlyFeasible hz_k
    have hμ_pos : 0 < μ_k := avgResidualMu_pos_of_strictlyFeasible hn.ne' hz_k
    have hμ_le : μ_k ≤ μ₀ := by
      rw [hμ_eq]
      exact compMeasure_pfmtrlpSeq_le_init hn hA b c hz₀ hdt k
    have hσ_pos : 0 < σ_k := centeringSigma_pos hμ_pos
    have hσ_le : σ_k ≤ 1 := centeringSigma_le_one μ_k
    have hsplit : (fun j : Fin n ↦ z_k.x j * z_k.s j - σ_k * μ_k) =
        (fun j ↦ z_k.x j * z_k.s j) + (fun _ ↦ -(σ_k * μ_k)) := by
      ext j
      simp only [Pi.add_apply, sub_eq_add_neg]
    have h1 : Optimization.InteriorPoint.vecNorm (fun j ↦ z_k.x j * z_k.s j) ≤
        (n : ℝ) * μ_k := by
      have hle := vecNorm_sum_sq_le_sq_sum
        (fun j ↦ mul_nonneg (hz_k.x_pos j).le (hz_k.s_pos j).le)
      have hdot : ∑ j : Fin n, z_k.x j * z_k.s j = (n : ℝ) * μ_k := by
        rw [hμ_eq, Optimization.InteriorPoint.compMeasure_def, Fintype.card_fin,
          ite_eq_right hn.ne']
        field_simp
        rfl
      exact hdot ▸ hle
    have h2 : Optimization.InteriorPoint.vecNorm (fun _ : Fin n ↦ -(σ_k * μ_k)) ≤
        (n : ℝ) * (σ_k * μ_k) := by
      have hneg : (fun _ : Fin n ↦ -(σ_k * μ_k)) = -(fun _ : Fin n ↦ σ_k * μ_k) := rfl
      rw [hneg, Optimization.InteriorPoint.vecNorm_neg]
      exact vecNorm_const_le_mul hn (mul_nonneg hσ_pos.le hμ_pos.le)
    calc
      Optimization.InteriorPoint.vecNorm (fun j ↦ z_k.x j * z_k.s j - σ_k * μ_k)
          ≤ Optimization.InteriorPoint.vecNorm (fun j ↦ z_k.x j * z_k.s j) +
              Optimization.InteriorPoint.vecNorm (fun _ : Fin n ↦ -(σ_k * μ_k)) := by
            rw [hsplit]
            exact Optimization.InteriorPoint.vecNorm_add_le _ _
      _ ≤ (n : ℝ) * μ_k + (n : ℝ) * (σ_k * μ_k) := add_le_add h1 h2
      _ = (1 + σ_k) * (n : ℝ) * μ_k := by ring
      _ ≤ 2 * (n : ℝ) * μ₀ := by
            have h1σ : 1 + σ_k ≤ 2 := by linarith
            have h12 : (1 + σ_k) * (n : ℝ) ≤ 2 * (n : ℝ) :=
              mul_le_mul_of_nonneg_right h1σ (Nat.cast_nonneg n)
            exact mul_le_mul h12 hμ_le hμ_pos.le (by positivity)
  have hdx_of_ds : ∀ {k : ℕ} {C_ds : ℝ}, 0 ≤ C_ds →
      (let z_k := (pfmtrlpSeq A b c z₀ dt₀ k).point
       let μ_k := avgResidualMu A b c z_k
       let dz_k := continuationNewtonDir A b c z_k (centeringSigma μ_k) μ_k
       Optimization.InteriorPoint.vecNorm dz_k.s ≤ C_ds) →
      (let z_k := (pfmtrlpSeq A b c z₀ dt₀ k).point
       let μ_k := avgResidualMu A b c z_k
       let dz_k := continuationNewtonDir A b c z_k (centeringSigma μ_k) μ_k
       Optimization.InteriorPoint.vecNorm dz_k.x ≤
         (2 * (n : ℝ) * μ₀ + C_max * C_ds) / C_min) := by
    intro k C_ds hCds_nonneg hds_le
    dsimp only at hds_le ⊢
    set z_k := (pfmtrlpSeq A b c z₀ dt₀ k).point
    set μ_k := avgResidualMu A b c z_k
    set σ_k := centeringSigma μ_k
    set dz_k := continuationNewtonDir A b c z_k σ_k μ_k
    have hz_k : StrictlyFeasiblePoint A b c z_k := OneSidedNbhd.strictlyFeasible (hk k).1
    have hdz_k : IsContinuationNewtonStep A b c z_k σ_k μ_k dz_k :=
      continuationNewtonDir_spec hA b c (fun j ↦ ⟨hz_k.x_pos j, hz_k.s_pos j⟩) σ_k μ_k
    obtain ⟨_, _, hdx_eq⟩ := (isContinuationNewtonStep_iff_subsystems A b c z_k σ_k μ_k dz_k
      (fun j ↦ (hz_k.s_pos j).ne')).mp hdz_k
    set r : Fin n → ℝ := fun j ↦ z_k.x j * z_k.s j - σ_k * μ_k
    set major : Fin n → ℝ := fun j ↦ (|r j| + C_max * |dz_k.s j|) / C_min
    have habs_le : ∀ j : Fin n, |dz_k.x j| ≤ |major j| := by
      intro j
      have hdxj : dz_k.x j = -(r j + z_k.x j * dz_k.s j) / z_k.s j := by
        rw [hdx_eq]
        simp only [r]
        ring
      have hsj_ge : C_min ≤ |z_k.s j| := by
        rw [abs_of_pos (hz_k.s_pos j)]
        exact (hxs_bound k j).2.2.1
      have hxj_le : |z_k.x j| ≤ C_max := by
        rw [abs_of_pos (hz_k.x_pos j)]
        exact (hxs_bound k j).2.1
      have hnum_le : |-(r j + z_k.x j * dz_k.s j)| ≤ |r j| + C_max * |dz_k.s j| := by
        rw [abs_neg]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul]
        exact add_le_add_right (mul_le_mul_of_nonneg_right hxj_le (abs_nonneg (dz_k.s j))) |r j|
      have hdiv_le : |-(r j + z_k.x j * dz_k.s j)| / |z_k.s j| ≤
          (|r j| + C_max * |dz_k.s j|) / C_min :=
        div_le_div₀ (add_nonneg (abs_nonneg _) (mul_nonneg hCmax.le (abs_nonneg _)))
          hnum_le hCmin hsj_ge
      rw [hdxj, abs_div]
      exact hdiv_le.trans (le_abs_self _)
    have hmajor_eq : major =
        (1 / C_min) • ((fun j ↦ |r j|) + C_max • (fun j ↦ |dz_k.s j|)) := by
      ext j
      simp only [major, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    have hnorm_abs_r : Optimization.InteriorPoint.vecNorm (fun j ↦ |r j|) =
        Optimization.InteriorPoint.vecNorm r := by
      simp only [Optimization.InteriorPoint.vecNorm_def, dotProduct, ← sq, sq_abs]
    have hnorm_abs_ds : Optimization.InteriorPoint.vecNorm (fun j ↦ |dz_k.s j|) =
        Optimization.InteriorPoint.vecNorm dz_k.s := by
      simp only [Optimization.InteriorPoint.vecNorm_def, dotProduct, ← sq, sq_abs]
    calc
      Optimization.InteriorPoint.vecNorm dz_k.x
          ≤ Optimization.InteriorPoint.vecNorm major := vecNorm_le_of_abs_le habs_le
      _ = |1 / C_min| * Optimization.InteriorPoint.vecNorm
            ((fun j ↦ |r j|) + C_max • (fun j ↦ |dz_k.s j|)) := by
            rw [hmajor_eq, Optimization.InteriorPoint.vecNorm_smul]
      _ ≤ (1 / C_min) * (Optimization.InteriorPoint.vecNorm (fun j ↦ |r j|) +
            |C_max| * Optimization.InteriorPoint.vecNorm (fun j ↦ |dz_k.s j|)) := by
            rw [abs_of_pos (one_div_pos.mpr hCmin)]
            refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr hCmin.le)
            exact (Optimization.InteriorPoint.vecNorm_add_le _ _).trans
              (add_le_add_right
                (Optimization.InteriorPoint.vecNorm_smul C_max (fun j ↦ |dz_k.s j|)).le
                (Optimization.InteriorPoint.vecNorm fun j ↦ |r j|))
      _ = (Optimization.InteriorPoint.vecNorm r +
            C_max * Optimization.InteriorPoint.vecNorm dz_k.s) / C_min := by
            rw [hnorm_abs_r, hnorm_abs_ds, abs_of_pos hCmax]
            ring
      _ ≤ (2 * (n : ℝ) * μ₀ + C_max * C_ds) / C_min := by
            refine div_le_div_of_nonneg_right ?_ hCmin.le
            exact add_le_add (hr_bound k) (mul_le_mul_of_nonneg_left hds_le hCmax.le)
  by_cases hm : m = 0
  · subst hm
    set C_ds : ℝ := 1
    set C_dx : ℝ := (2 * (n : ℝ) * μ₀ + C_max * C_ds) / C_min
    have hCdx_pos : 0 < C_dx := div_pos (by positivity) hCmin
    refine ⟨C_dx, hCdx_pos, C_ds, one_pos, fun k ↦ ?_⟩
    set z_k := (pfmtrlpSeq A b c z₀ dt₀ k).point
    set μ_k := avgResidualMu A b c z_k
    set σ_k := centeringSigma μ_k
    set dz_k := continuationNewtonDir A b c z_k σ_k μ_k
    have hz_k : StrictlyFeasiblePoint A b c z_k := OneSidedNbhd.strictlyFeasible (hk k).1
    have hdz_k : IsContinuationNewtonStep A b c z_k σ_k μ_k dz_k :=
      continuationNewtonDir_spec hA b c (fun j ↦ ⟨hz_k.x_pos j, hz_k.s_pos j⟩) σ_k μ_k
    obtain ⟨_, hds_eq, _⟩ := (isContinuationNewtonStep_iff_subsystems A b c z_k σ_k μ_k dz_k
      (fun j ↦ (hz_k.s_pos j).ne')).mp hdz_k
    have hds_zero : dz_k.s = 0 := by
      ext j
      have hdu : (Aᵀ *ᵥ z_k.y + z_k.s - c) j = 0 := by
        have hj := congrFun hz_k.dual_eq j
        simp only [Pi.sub_apply, hj, sub_self]
      have hAT : (Aᵀ *ᵥ dz_k.y) j = 0 := by
        simp only [Matrix.mulVec, dotProduct, Finset.univ_eq_empty, Finset.sum_empty]
      have hj := congrFun hds_eq j
      simp only [Pi.sub_apply, Pi.neg_apply, hdu, hAT, neg_zero, sub_zero, Pi.zero_apply] at hj ⊢
      exact hj
    have hds_le : Optimization.InteriorPoint.vecNorm dz_k.s ≤ C_ds := by
      rw [hds_zero, Optimization.InteriorPoint.vecNorm_zero]
      exact zero_le_one
    exact ⟨hdx_of_ds zero_le_one hds_le, hds_le⟩
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    obtain ⟨lamMin, hlamMin, lamMax, hlamMin_le, hlam⟩ :=
      exists_singularValue_bounds_of_hasFullRowRank hm_pos hA
    have hlamMax : 0 < lamMax := lt_of_lt_of_le hlamMin hlamMin_le
    set C_ds : ℝ := (C_max * lamMax ^ 2 / (C_min ^ 2 * lamMin ^ 2)) * (2 * (n : ℝ) * μ₀)
    have hCds_pos : 0 < C_ds := by positivity
    set C_dx : ℝ := (2 * (n : ℝ) * μ₀ + C_max * C_ds) / C_min
    have hCdx_pos : 0 < C_dx := by positivity
    refine ⟨C_dx, hCdx_pos, C_ds, hCds_pos, fun k ↦ ?_⟩
    set z_k := (pfmtrlpSeq A b c z₀ dt₀ k).point
    set μ_k := avgResidualMu A b c z_k
    set σ_k := centeringSigma μ_k
    set dz_k := continuationNewtonDir A b c z_k σ_k μ_k
    have hz_k : StrictlyFeasiblePoint A b c z_k := OneSidedNbhd.strictlyFeasible (hk k).1
    have hdz_k : IsContinuationNewtonStep A b c z_k σ_k μ_k dz_k :=
      continuationNewtonDir_spec hA b c (fun j ↦ ⟨hz_k.x_pos j, hz_k.s_pos j⟩) σ_k μ_k
    obtain ⟨hy_eq, hds_eq, _⟩ := (isContinuationNewtonStep_iff_subsystems A b c z_k σ_k μ_k dz_k
      (fun j ↦ (hz_k.s_pos j).ne')).mp hdz_k
    set r : Fin n → ℝ := fun j ↦ z_k.x j * z_k.s j - σ_k * μ_k
    set q : Fin n → ℝ := fun j ↦ r j / z_k.s j
    have hy_simpl : (A * Optimization.InteriorPoint.ipmScalingDiag z_k.x z_k.s * Aᵀ) *ᵥ dz_k.y =
        A *ᵥ q := by
      have hdu : ∀ i : Fin n, (Aᵀ *ᵥ z_k.y + z_k.s - c) i = 0 := by
        intro i
        have hi := congrFun hz_k.dual_eq i
        simp only [Pi.sub_apply, hi, sub_self]
      have hvec : (fun i ↦ (z_k.x i * (Aᵀ *ᵥ z_k.y + z_k.s - c) i -
          (z_k.x i * z_k.s i - σ_k * μ_k)) / z_k.s i) = -q := by
        ext i
        simp only [hdu i, mul_zero, zero_sub, Pi.neg_apply, neg_div, q, r]
      rw [hy_eq, hz_k.primal_eq, sub_self, zero_add, hvec, Matrix.mulVec_neg, neg_neg]
    have hq_norm : Optimization.InteriorPoint.vecNorm q ≤
        Optimization.InteriorPoint.vecNorm r / C_min := by
      have hq_eq : q = (fun j ↦ r j / z_k.s j) := rfl
      have habs : ∀ j : Fin n, |q j| ≤ |r j / C_min| := by
        intro j
        have hsj_ge : C_min ≤ |z_k.s j| := by
          rw [abs_of_pos (hz_k.s_pos j)]
          exact (hxs_bound k j).2.2.1
        rw [hq_eq, abs_div, abs_div, abs_of_pos hCmin]
        exact div_le_div_of_nonneg_left (abs_nonneg _) hCmin hsj_ge
      have hscale : (fun j : Fin n ↦ r j / C_min) = (1 / C_min) • r := by
        ext j
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      refine (vecNorm_le_of_abs_le habs).trans ?_
      rw [hscale, Optimization.InteriorPoint.vecNorm_smul, abs_of_pos (one_div_pos.mpr hCmin)]
      ring_nf
      exact le_rfl
    have hAT_norm : ∀ w : Fin m → ℝ,
        Optimization.InteriorPoint.vecNorm (Aᵀ *ᵥ w) ≤
          lamMax * Optimization.InteriorPoint.vecNorm w := by
      intro w
      have hsq : Optimization.InteriorPoint.vecNorm (Aᵀ *ᵥ w) ^ 2 ≤
          (lamMax * Optimization.InteriorPoint.vecNorm w) ^ 2 := by
        rw [Optimization.InteriorPoint.vecNorm_sq, mul_pow, Optimization.InteriorPoint.vecNorm_sq]
        exact (hlam w).2
      exact le_of_sq_le_sq hsq (mul_nonneg hlamMax.le (Optimization.InteriorPoint.vecNorm_nonneg w))
    have hy_norm : Optimization.InteriorPoint.vecNorm dz_k.y ≤
        (C_max * lamMax / (C_min ^ 2 * lamMin ^ 2)) * (2 * (n : ℝ) * μ₀) := by
      set α_lb := C_min * lamMin ^ 2 / C_max
      have hα_lb_pos : 0 < α_lb := by positivity
      have hquad_low := (normalMatrix_quadratic_bounds hCmin hCmax (hxs_bound k) hlam dz_k.y).1
      have hcs : (Aᵀ *ᵥ dz_k.y) ⬝ᵥ q ≤
          Optimization.InteriorPoint.vecNorm (Aᵀ *ᵥ dz_k.y) *
            Optimization.InteriorPoint.vecNorm q := by
        simpa only [dotProduct, Optimization.InteriorPoint.vecNorm_def, sq] using
          Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (Aᵀ *ᵥ dz_k.y) q
      have hchain : α_lb * Optimization.InteriorPoint.vecNorm dz_k.y ^ 2 ≤
          (lamMax * Optimization.InteriorPoint.vecNorm dz_k.y) *
            (Optimization.InteriorPoint.vecNorm r / C_min) := by
        calc
          α_lb * Optimization.InteriorPoint.vecNorm dz_k.y ^ 2
              = α_lb * (dz_k.y ⬝ᵥ dz_k.y) := by rw [Optimization.InteriorPoint.vecNorm_sq]
          _ ≤ dz_k.y ⬝ᵥ ((A * Optimization.InteriorPoint.ipmScalingDiag z_k.x z_k.s * Aᵀ) *ᵥ
                dz_k.y) := hquad_low
          _ = dz_k.y ⬝ᵥ (A *ᵥ q) := by rw [hy_simpl]
          _ = (dz_k.y ᵥ* A) ⬝ᵥ q := by rw [Matrix.dotProduct_mulVec]
          _ = (Aᵀ *ᵥ dz_k.y) ⬝ᵥ q := by rw [← Matrix.mulVec_transpose]
          _ ≤ Optimization.InteriorPoint.vecNorm (Aᵀ *ᵥ dz_k.y) *
                Optimization.InteriorPoint.vecNorm q := hcs
          _ ≤ (lamMax * Optimization.InteriorPoint.vecNorm dz_k.y) *
                (Optimization.InteriorPoint.vecNorm r / C_min) :=
              mul_le_mul (hAT_norm dz_k.y) hq_norm
                (Optimization.InteriorPoint.vecNorm_nonneg q)
                (mul_nonneg hlamMax.le (Optimization.InteriorPoint.vecNorm_nonneg dz_k.y))
      by_cases hy0 : Optimization.InteriorPoint.vecNorm dz_k.y = 0
      · rw [hy0]
        positivity
      · have hy_pos : 0 < Optimization.InteriorPoint.vecNorm dz_k.y :=
          lt_of_le_of_ne (Optimization.InteriorPoint.vecNorm_nonneg dz_k.y) (Ne.symm hy0)
        have hdiv : α_lb * Optimization.InteriorPoint.vecNorm dz_k.y ≤
            lamMax * (Optimization.InteriorPoint.vecNorm r / C_min) := by
          have hmul : (α_lb * Optimization.InteriorPoint.vecNorm dz_k.y) *
              Optimization.InteriorPoint.vecNorm dz_k.y ≤
              (lamMax * (Optimization.InteriorPoint.vecNorm r / C_min)) *
                Optimization.InteriorPoint.vecNorm dz_k.y := by
            linarith [hchain]
          exact le_of_mul_le_mul_right hmul hy_pos
        have hy_le_r : Optimization.InteriorPoint.vecNorm dz_k.y ≤
            (C_max * lamMax / (C_min ^ 2 * lamMin ^ 2)) *
              Optimization.InteriorPoint.vecNorm r := by
          have h1 := (le_div_iff₀' hα_lb_pos).mpr hdiv
          have heq : lamMax * (Optimization.InteriorPoint.vecNorm r / C_min) / α_lb =
              (C_max * lamMax / (C_min ^ 2 * lamMin ^ 2)) *
                Optimization.InteriorPoint.vecNorm r := by
            simp only [α_lb]
            field_simp
          exact h1.trans_eq heq
        exact hy_le_r.trans (mul_le_mul_of_nonneg_left (hr_bound k) (by positivity))
    have hds_eq_neg : dz_k.s = -(Aᵀ *ᵥ dz_k.y) := by
      ext j
      have hdu : (Aᵀ *ᵥ z_k.y + z_k.s - c) j = 0 := by
        have hj := congrFun hz_k.dual_eq j
        simp only [Pi.sub_apply, hj, sub_self]
      have hj := congrFun hds_eq j
      simp only [Pi.sub_apply, Pi.neg_apply, hdu, neg_zero, zero_sub] at hj ⊢
      exact hj
    have hds_le : Optimization.InteriorPoint.vecNorm dz_k.s ≤ C_ds := by
      rw [hds_eq_neg, Optimization.InteriorPoint.vecNorm_neg]
      calc
        Optimization.InteriorPoint.vecNorm (Aᵀ *ᵥ dz_k.y)
            ≤ lamMax * Optimization.InteriorPoint.vecNorm dz_k.y := hAT_norm dz_k.y
        _ ≤ lamMax * ((C_max * lamMax / (C_min ^ 2 * lamMin ^ 2)) *
              (2 * (n : ℝ) * μ₀)) := mul_le_mul_of_nonneg_left hy_norm hlamMax.le
        _ = C_ds := by
              simp only [C_ds]
              ring
    exact ⟨hdx_of_ds hCds_pos.le hds_le, hds_le⟩

end UniformNewtonStepBounds

end Papers.arxiv_2006_07568
