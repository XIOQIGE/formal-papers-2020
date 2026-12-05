module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Thorne, "$\sigma$-Stable Matrices",
   arXiv:2012.04601, https://arxiv.org/abs/2012.04601v1. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_04601.CoeffPolyStructure

/-!
# Coefficient-Polynomial Sign Changes and $\sigma$-Stability Threshold Theorems

Formalization of Theorem 1, Theorem 2, and Corollary 1
of Michael Thorne's preprint *$\sigma$-Stable Matrices* (`arXiv:2012.04601`, lines 84–114):

1. **Positivity of $p_i(\sigma)$ above the stability threshold and leading coefficient sign**:
   `charpolyCoeffPoly_eval_pos_of_gt_threshold`, `charpolyCoeffPoly_ne_zero_of_isSigmaStable`,
   and `charpolyCoeffPoly_leadingCoeff_pos_of_isSigmaStable`.
2. **Theorem 1 ( — sign changes and largest real root positivity)**:
   - `charpolyCoeffPoly_eval_pos_of_forall_isRoot_lt`,
     `charpolyCoeffPoly_eval_pos_of_max_root_lt`, and `charpolyCoeffPoly_eval_pos_of_no_isRoot`:
     every $p_i(\sigma)$ ($i \le n$) of a $\sigma$-stable matrix is strictly positive for all real
     $\sigma$ strictly above all real roots of $p_i$ (in particular, above its largest real root).
   - `charpolyCoeffPoly_sign_change_at_odd_root` and
     `charpolyCoeffPoly_no_sign_change_at_even_root`: across any real root $r$ of $p_i$, the sign of
     $p_i(\sigma)$ alternates if and only if `rootMultiplicity r (charpolyCoeffPoly M i)` is odd,
     and `charpolyCoeffPoly_neg_below_max_odd_root` proves that when the largest real root has odd
     multiplicity, $p_i(\sigma)$ transitions from strictly negative immediately below $r_{\max}$ to
     strictly positive for all $\sigma > r_{\max}$.
3. **Obrechkoff positive-coefficient real-root exclusion**:
   `obrechkoff_no_nonneg_real_root_of_coeff_pos` proves that any nonzero real polynomial with all
   coefficients strictly positive has no root in $[0, \infty)$.
4. **Theorem 2 and Corollary 1 ($\max(\Omega) = \sigma$ vs.
   $\max(\Omega) \le \sigma$)**:
   - `isSigmaStable_zero_mem_coeffRealRoots`: $0 \in \Omega$ for every $\sigma$-stable matrix on a
     nonempty index type, so $\Omega$ is always nonempty.
   - `max'_coeffRealRoots_le_of_isSigmaStable` and
     `max'_coeffRealRoots_le_of_isSigmaStable_of_imag_leading_eigenvalue` (**Corollary 1**): at the
     stability threshold $\sigma_0 > 0$, $\max(\Omega) \le \sigma_0$.
   - `max'_coeffRealRoots_eq_of_isSigmaStable_of_zero_eigenvalue` (**Theorem 2**, )
     and `not_zero_mem_spectrum_of_max'_coeffRealRoots_lt`: when $0$ is an eigenvalue of
     $M_{\sigma_0}$ (real leading eigenvalue $\lambda_{\max}(M_{\sigma_0}) = 0$),
     $\max(\Omega) = \sigma_0$.

## Main declarations

* `Papers.arxiv_2012_04601.charpolyCoeffPoly_eval_pos_of_gt_threshold`
* `Papers.arxiv_2012_04601.charpolyCoeffPoly_eval_pos_of_forall_isRoot_lt`
* `Papers.arxiv_2012_04601.charpolyCoeffPoly_eval_pos_of_max_root_lt`
* `Papers.arxiv_2012_04601.charpolyCoeffPoly_sign_change_at_odd_root`
* `Papers.arxiv_2012_04601.charpolyCoeffPoly_no_sign_change_at_even_root`
* `Papers.arxiv_2012_04601.charpolyCoeffPoly_neg_below_max_odd_root`
* `Papers.arxiv_2012_04601.obrechkoff_no_nonneg_real_root_of_coeff_pos`
* `Papers.arxiv_2012_04601.max'_coeffRealRoots_eq_of_isSigmaStable_of_zero_eigenvalue`
* `Papers.arxiv_2012_04601.max'_coeffRealRoots_le_of_isSigmaStable_of_imag_leading_eigenvalue`

## Source correspondence

* `main.tex` (lines 86–93, ):
  `charpolyCoeffPoly_eval_pos_of_forall_isRoot_lt`, `charpolyCoeffPoly_eval_pos_of_max_root_lt`,
  `charpolyCoeffPoly_sign_change_at_odd_root`, `charpolyCoeffPoly_no_sign_change_at_even_root`,
  `charpolyCoeffPoly_neg_below_max_odd_root`.
* `main.tex` (lines 98–106, ,
  citing Obrechkoff [3]): `obrechkoff_no_nonneg_real_root_of_coeff_pos`,
  `max'_coeffRealRoots_eq_of_isSigmaStable_of_zero_eigenvalue`,
  `not_zero_mem_spectrum_of_max'_coeffRealRoots_lt`.
* `main.tex` (lines 108–114, Corollary 1):
  `max'_coeffRealRoots_le_of_isSigmaStable`,
  `max'_coeffRealRoots_le_of_isSigmaStable_of_imag_leading_eigenvalue`.

## Formalization Notes

* Theorem 1 states that real roots indicate points of coefficient sign change;
  as formalized in `charpolyCoeffPoly_sign_change_at_odd_root` and
  `charpolyCoeffPoly_no_sign_change_at_even_root`, strict sign change occurs precisely at roots of
  odd multiplicity (see `README.md#formalization-notes`).
-/

public section

open Filter Finset Matrix Polynomial Topology

namespace Papers.arxiv_2012_04601

/-! ### 1. Positivity Above the Stability Threshold and Leading Coefficient Sign -/

section ThresholdPositivity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Above a stability threshold `σ₀`, every coefficient polynomial $p_i(\sigma)$ ($i \le n$)
evaluates strictly positively at every real $\sigma > \sigma_0$ by Stodola's criterion. -/
theorem charpolyCoeffPoly_eval_pos_of_gt_threshold {M : Matrix ι ι ℝ} {σ₀ : ℝ}
    (hgt : ∀ w : ℝ, σ₀ < w → (diagScale M w).IsHurwitzStable)
    {i : ℕ} (hi : i ≤ Fintype.card ι) {σ : ℝ} (hσ : σ₀ < σ) :
    0 < (charpolyCoeffPoly M i).eval σ := by
  rw [eval_charpolyCoeffPoly]
  exact (hgt σ hσ).charpoly_coeff_pos_of_le hi

/-- For a $\sigma$-stable matrix `M`, every coefficient polynomial $p_i$
($i \le \mathrm{card}\,\iota$) is nonzero. -/
theorem charpolyCoeffPoly_ne_zero_of_isSigmaStable {M : Matrix ι ι ℝ} (hM : IsSigmaStable M)
    {i : ℕ} (hi : i ≤ Fintype.card ι) :
    charpolyCoeffPoly M i ≠ 0 := by
  obtain ⟨σ₀, _, _, hgt⟩ := hM
  have hpos := charpolyCoeffPoly_eval_pos_of_gt_threshold hgt hi (lt_add_one σ₀)
  intro hzero
  simp [hzero] at hpos

/-- For a $\sigma$-stable matrix `M`, every coefficient polynomial $p_i$
($i \le \mathrm{card}\,\iota$) has a strictly positive leading coefficient. -/
theorem charpolyCoeffPoly_leadingCoeff_pos_of_isSigmaStable {M : Matrix ι ι ℝ}
    (hM : IsSigmaStable M) {i : ℕ} (hi : i ≤ Fintype.card ι) :
    0 < (charpolyCoeffPoly M i).leadingCoeff := by
  have hp0 : charpolyCoeffPoly M i ≠ 0 := charpolyCoeffPoly_ne_zero_of_isSigmaStable hM hi
  obtain ⟨σ₀, _, _, hgt⟩ := hM
  by_contra hle
  push Not at hle
  have hlt : (charpolyCoeffPoly M i).leadingCoeff < 0 :=
    lt_of_le_of_ne hle (Polynomial.leadingCoeff_ne_zero.mpr hp0)
  let q : ℝ[X] := -charpolyCoeffPoly M i
  have hq_lead : 0 < q.leadingCoeff := by
    simp [q, hlt]
  by_cases hdeg : q.natDegree = 0
  · have hq_eq := Polynomial.eq_C_of_natDegree_eq_zero hdeg
    have hpos_val : 0 < q.eval (σ₀ + 1) := by
      rw [hq_eq, Polynomial.eval_C]
      rwa [← Polynomial.coeff_natDegree, hdeg] at hq_lead
    have hpos_p := charpolyCoeffPoly_eval_pos_of_gt_threshold hgt hi (lt_add_one σ₀)
    simp only [q, Polynomial.eval_neg] at hpos_val
    linarith
  · have hdeg_pos : 0 < q.degree := by
      rw [Polynomial.degree_eq_natDegree (fun h ↦ hp0 (neg_eq_zero.mp h))]
      exact_mod_cast Nat.pos_of_ne_zero hdeg
    obtain ⟨z, hz⟩ := Filter.Eventually.exists_forall_of_atTop <|
      (q.tendsto_atTop_of_leadingCoeff_nonneg hdeg_pos hq_lead.le).eventually_gt_atTop 0
    let w : ℝ := max (σ₀ + 1) z
    have hw_gt : σ₀ < w := lt_of_lt_of_le (lt_add_one σ₀) (le_max_left _ _)
    have hw_pos : 0 < q.eval w := hz w (le_max_right _ _)
    have hp_pos := charpolyCoeffPoly_eval_pos_of_gt_threshold hgt hi hw_gt
    simp only [q, Polynomial.eval_neg] at hw_pos
    linarith

end ThresholdPositivity

/-! ### 2. Theorem 1: Sign Changes and Largest Real Root Positivity -/

section TheoremOne

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma exists_pow_rootMultiplicity_mul_eval_ne_zero {p : ℝ[X]} (hp0 : p ≠ 0) (r : ℝ) :
    ∃ q : ℝ[X], p = (Polynomial.X - Polynomial.C r) ^ p.rootMultiplicity r * q ∧
      q.eval r ≠ 0 := by
  set m := p.rootMultiplicity r
  obtain ⟨q, hq⟩ := Polynomial.pow_rootMultiplicity_dvd p r
  refine ⟨q, hq, fun hqr ↦ ?_⟩
  obtain ⟨q', hq'⟩ := Polynomial.dvd_iff_isRoot.mpr hqr
  have hdvd : (Polynomial.X - Polynomial.C r) ^ (m + 1) ∣ p :=
    ⟨q', by rw [hq, hq', pow_succ]; ring⟩
  have hle := (Polynomial.le_rootMultiplicity_iff hp0).mpr hdvd
  omega

/-- **Theorem 1 (, positive tail above all real roots)**: for a $\sigma$-stable
matrix `M` and `i ≤ Fintype.card ι`, if `x₀` exceeds every real root of `charpolyCoeffPoly M i`,
then `0 < (charpolyCoeffPoly M i).eval σ` for every real `σ ≥ x₀`. -/
theorem charpolyCoeffPoly_eval_pos_of_forall_isRoot_lt {M : Matrix ι ι ℝ} (hM : IsSigmaStable M)
    {i : ℕ} (hi : i ≤ Fintype.card ι) {x₀ : ℝ}
    (hroots : ∀ r : ℝ, (charpolyCoeffPoly M i).IsRoot r → r < x₀)
    {σ : ℝ} (hσ : x₀ ≤ σ) :
    0 < (charpolyCoeffPoly M i).eval σ :=
  Polynomial.eval_pos_of_forall_isRoot_lt
    (charpolyCoeffPoly_ne_zero_of_isSigmaStable hM hi)
    (charpolyCoeffPoly_leadingCoeff_pos_of_isSigmaStable hM hi)
    hroots hσ

/-- **Theorem 1 (, largest real root threshold)**: if `r_max` is the largest
real root of `charpolyCoeffPoly M i` for a $\sigma$-stable matrix `M`, then
`(charpolyCoeffPoly M i).eval r_max = 0` and `0 < (charpolyCoeffPoly M i).eval σ` for every
real `σ > r_max`. -/
theorem charpolyCoeffPoly_eval_pos_of_max_root_lt {M : Matrix ι ι ℝ} (hM : IsSigmaStable M)
    {i : ℕ} (hi : i ≤ Fintype.card ι)
    (hne : (charpolyCoeffPoly M i).roots.toFinset.Nonempty) :
    let r_max : ℝ := (charpolyCoeffPoly M i).roots.toFinset.max' hne
    (charpolyCoeffPoly M i).eval r_max = 0 ∧
      ∀ σ : ℝ, r_max < σ → 0 < (charpolyCoeffPoly M i).eval σ := by
  intro r_max
  have hp0 := charpolyCoeffPoly_ne_zero_of_isSigmaStable hM hi
  have hmem : r_max ∈ (charpolyCoeffPoly M i).roots.toFinset := Finset.max'_mem _ hne
  have hroot : (charpolyCoeffPoly M i).IsRoot r_max :=
    (Polynomial.mem_roots hp0).mp (Multiset.mem_toFinset.mp hmem)
  refine ⟨hroot, fun σ hσ ↦ ?_⟩
  refine charpolyCoeffPoly_eval_pos_of_forall_isRoot_lt hM hi (x₀ := σ) (fun r hr ↦ ?_) le_rfl
  have hr_mem : r ∈ (charpolyCoeffPoly M i).roots.toFinset :=
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp0).mpr hr)
  exact lt_of_le_of_lt (Finset.le_max' _ r hr_mem) hσ

/-- When `charpolyCoeffPoly M i` has no real roots for a $\sigma$-stable matrix `M`,
`0 < (charpolyCoeffPoly M i).eval σ` holds for every `σ : ℝ`. -/
theorem charpolyCoeffPoly_eval_pos_of_no_isRoot {M : Matrix ι ι ℝ} (hM : IsSigmaStable M)
    {i : ℕ} (hi : i ≤ Fintype.card ι)
    (hroots : ∀ r : ℝ, ¬ (charpolyCoeffPoly M i).IsRoot r) (σ : ℝ) :
    0 < (charpolyCoeffPoly M i).eval σ :=
  Polynomial.eval_pos_of_no_isRoot
    (charpolyCoeffPoly_ne_zero_of_isSigmaStable hM hi)
    (charpolyCoeffPoly_leadingCoeff_pos_of_isSigmaStable hM hi)
    hroots σ

/-- **Theorem 1 (, sign alternation at odd-multiplicity real roots)**:
across any real root `r` of odd multiplicity of `charpolyCoeffPoly M i` (`M` $\sigma$-stable),
there exists `δ > 0` such that `(charpolyCoeffPoly M i).eval σ₁` and
`(charpolyCoeffPoly M i).eval σ₂` have strictly opposite signs for all `σ₁ ∈ (r - δ, r)` and
`σ₂ ∈ (r, r + δ)`. -/
theorem charpolyCoeffPoly_sign_change_at_odd_root {M : Matrix ι ι ℝ} (hM : IsSigmaStable M)
    {i : ℕ} (hi : i ≤ Fintype.card ι) {r : ℝ}
    (hodd : Odd ((charpolyCoeffPoly M i).rootMultiplicity r)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ σ₁ ∈ Set.Ioo (r - δ) r, ∀ σ₂ ∈ Set.Ioo r (r + δ),
      (charpolyCoeffPoly M i).eval σ₁ * (charpolyCoeffPoly M i).eval σ₂ < 0 := by
  have hp0 := charpolyCoeffPoly_ne_zero_of_isSigmaStable hM hi
  obtain ⟨q, hq_eq, hqr⟩ := exists_pow_rootMultiplicity_mul_eval_ne_zero hp0 r
  have hcont : ContinuousAt q.eval r := q.continuous.continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont (|q.eval r| / 2)
    (half_pos (abs_pos.mpr hqr))
  refine ⟨δ, hδ_pos, fun σ₁ hσ₁ σ₂ hσ₂ ↦ ?_⟩
  have hq_same : 0 < q.eval σ₁ * q.eval σ₂ := by
    have hdist1 := @hδ σ₁ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hσ₁.1, hσ₁.2])
    have hdist2 := @hδ σ₂ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hσ₂.1, hσ₂.2])
    rw [Real.dist_eq] at hdist1 hdist2
    rcases lt_or_gt_of_ne hqr with hneg | hpos
    · rw [abs_of_neg hneg] at hdist1 hdist2
      have h1 : q.eval σ₁ < 0 := by linarith [(abs_lt.mp hdist1).2]
      have h2 : q.eval σ₂ < 0 := by linarith [(abs_lt.mp hdist2).2]
      exact mul_pos_of_neg_of_neg h1 h2
    · rw [abs_of_pos hpos] at hdist1 hdist2
      have h1 : 0 < q.eval σ₁ := by linarith [(abs_lt.mp hdist1).1]
      have h2 : 0 < q.eval σ₂ := by linarith [(abs_lt.mp hdist2).1]
      exact mul_pos h1 h2
  have hp1 : (charpolyCoeffPoly M i).eval σ₁ =
      (σ₁ - r) ^ (charpolyCoeffPoly M i).rootMultiplicity r * q.eval σ₁ := by
    conv_lhs => rw [hq_eq]
    simp
  have hp2 : (charpolyCoeffPoly M i).eval σ₂ =
      (σ₂ - r) ^ (charpolyCoeffPoly M i).rootMultiplicity r * q.eval σ₂ := by
    conv_lhs => rw [hq_eq]
    simp
  rw [hp1, hp2]
  have hpow1 : (σ₁ - r) ^ (charpolyCoeffPoly M i).rootMultiplicity r < 0 := by
    have hsub : σ₁ - r = -(r - σ₁) := by ring
    rw [hsub, hodd.neg_pow]
    exact neg_lt_zero.mpr (pow_pos (by linarith [hσ₁.2]) _)
  have hpow2 : 0 < (σ₂ - r) ^ (charpolyCoeffPoly M i).rootMultiplicity r :=
    pow_pos (by linarith [hσ₂.1]) _
  calc ((σ₁ - r) ^ (charpolyCoeffPoly M i).rootMultiplicity r * q.eval σ₁) *
        ((σ₂ - r) ^ (charpolyCoeffPoly M i).rootMultiplicity r * q.eval σ₂)
      = ((σ₁ - r) ^ (charpolyCoeffPoly M i).rootMultiplicity r *
          (σ₂ - r) ^ (charpolyCoeffPoly M i).rootMultiplicity r) * (q.eval σ₁ * q.eval σ₂) := by
        ring
    _ < 0 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hpow1 hpow2) hq_same

/-- **Even-multiplicity real roots preserve coefficient sign**: across any real root `r` of even
multiplicity of `charpolyCoeffPoly M i` (`M` $\sigma$-stable), `(charpolyCoeffPoly M i).eval σ₁`
and `(charpolyCoeffPoly M i).eval σ₂` have strictly the same sign on a punctured neighborhood of
`r`. -/
theorem charpolyCoeffPoly_no_sign_change_at_even_root {M : Matrix ι ι ℝ} (hM : IsSigmaStable M)
    {i : ℕ} (hi : i ≤ Fintype.card ι) {r : ℝ}
    (heven : Even ((charpolyCoeffPoly M i).rootMultiplicity r)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ σ₁ ∈ Set.Ioo (r - δ) r, ∀ σ₂ ∈ Set.Ioo r (r + δ),
      0 < (charpolyCoeffPoly M i).eval σ₁ * (charpolyCoeffPoly M i).eval σ₂ := by
  have hp0 := charpolyCoeffPoly_ne_zero_of_isSigmaStable hM hi
  obtain ⟨q, hq_eq, hqr⟩ := exists_pow_rootMultiplicity_mul_eval_ne_zero hp0 r
  have hcont : ContinuousAt q.eval r := q.continuous.continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont (|q.eval r| / 2)
    (half_pos (abs_pos.mpr hqr))
  refine ⟨δ, hδ_pos, fun σ₁ hσ₁ σ₂ hσ₂ ↦ ?_⟩
  have hq_same : 0 < q.eval σ₁ * q.eval σ₂ := by
    have hdist1 := @hδ σ₁ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hσ₁.1, hσ₁.2])
    have hdist2 := @hδ σ₂ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hσ₂.1, hσ₂.2])
    rw [Real.dist_eq] at hdist1 hdist2
    rcases lt_or_gt_of_ne hqr with hneg | hpos
    · rw [abs_of_neg hneg] at hdist1 hdist2
      have h1 : q.eval σ₁ < 0 := by linarith [(abs_lt.mp hdist1).2]
      have h2 : q.eval σ₂ < 0 := by linarith [(abs_lt.mp hdist2).2]
      exact mul_pos_of_neg_of_neg h1 h2
    · rw [abs_of_pos hpos] at hdist1 hdist2
      have h1 : 0 < q.eval σ₁ := by linarith [(abs_lt.mp hdist1).1]
      have h2 : 0 < q.eval σ₂ := by linarith [(abs_lt.mp hdist2).1]
      exact mul_pos h1 h2
  have hp1 : (charpolyCoeffPoly M i).eval σ₁ =
      (σ₁ - r) ^ (charpolyCoeffPoly M i).rootMultiplicity r * q.eval σ₁ := by
    conv_lhs => rw [hq_eq]
    simp
  have hp2 : (charpolyCoeffPoly M i).eval σ₂ =
      (σ₂ - r) ^ (charpolyCoeffPoly M i).rootMultiplicity r * q.eval σ₂ := by
    conv_lhs => rw [hq_eq]
    simp
  rw [hp1, hp2]
  obtain ⟨k, hk⟩ := heven
  have hpow1 : 0 < (σ₁ - r) ^ (charpolyCoeffPoly M i).rootMultiplicity r := by
    rw [hk, ← two_mul, pow_mul]
    exact pow_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hσ₁.2.ne)) k
  have hpow2 : 0 < (σ₂ - r) ^ (charpolyCoeffPoly M i).rootMultiplicity r :=
    pow_pos (by linarith [hσ₂.1]) _
  calc ((σ₁ - r) ^ (charpolyCoeffPoly M i).rootMultiplicity r * q.eval σ₁) *
        ((σ₂ - r) ^ (charpolyCoeffPoly M i).rootMultiplicity r * q.eval σ₂)
      = ((σ₁ - r) ^ (charpolyCoeffPoly M i).rootMultiplicity r *
          (σ₂ - r) ^ (charpolyCoeffPoly M i).rootMultiplicity r) * (q.eval σ₁ * q.eval σ₂) := by
        ring
    _ > 0 := mul_pos (mul_pos hpow1 hpow2) hq_same

/-- When the largest real root `r_max` of `charpolyCoeffPoly M i` (`M` $\sigma$-stable) has odd
multiplicity, `(charpolyCoeffPoly M i).eval σ` is strictly negative immediately below `r_max` and
strictly positive for all `σ > r_max`. -/
theorem charpolyCoeffPoly_neg_below_max_odd_root {M : Matrix ι ι ℝ} (hM : IsSigmaStable M)
    {i : ℕ} (hi : i ≤ Fintype.card ι)
    (hne : (charpolyCoeffPoly M i).roots.toFinset.Nonempty)
    (hodd : Odd ((charpolyCoeffPoly M i).rootMultiplicity
      ((charpolyCoeffPoly M i).roots.toFinset.max' hne))) :
    let r_max : ℝ := (charpolyCoeffPoly M i).roots.toFinset.max' hne
    ∃ δ : ℝ, 0 < δ ∧
      (∀ σ ∈ Set.Ioo (r_max - δ) r_max, (charpolyCoeffPoly M i).eval σ < 0) ∧
      (∀ σ : ℝ, r_max < σ → 0 < (charpolyCoeffPoly M i).eval σ) := by
  intro r_max
  obtain ⟨_, hpos_above⟩ := charpolyCoeffPoly_eval_pos_of_max_root_lt hM hi hne
  obtain ⟨δ, hδ_pos, hchange⟩ := charpolyCoeffPoly_sign_change_at_odd_root hM hi hodd
  refine ⟨δ, hδ_pos, fun σ hσ ↦ ?_, hpos_above⟩
  have hprod := hchange σ hσ (r_max + δ / 2) ⟨by linarith, by linarith⟩
  have h2 : 0 < (charpolyCoeffPoly M i).eval (r_max + δ / 2) :=
    hpos_above (r_max + δ / 2) (by linarith)
  nlinarith

end TheoremOne

/-! ### 3. Obrechkoff Exclusion, Theorem 2, and Corollary 1 -/

section TheoremTwoAndCorollary

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Obrechkoff positive-coefficient real-root exclusion**: if every coefficient of `p : ℝ[X]`
for `k ≤ p.natDegree` is strictly positive, then `p` has no real root in `[0, ∞)` (in particular,
`p.eval 0 ≠ 0`). -/
theorem obrechkoff_no_nonneg_real_root_of_coeff_pos {p : ℝ[X]}
    (hpos : ∀ k ≤ p.natDegree, 0 < p.coeff k) {x : ℝ} (hx : 0 ≤ x) :
    p.eval x ≠ 0 := by
  have hnn : ∀ k : ℕ, 0 ≤ p.coeff k := fun k ↦ by
    by_cases hk : k ≤ p.natDegree
    · exact (hpos k hk).le
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hk)]
  have h0 : 0 < p.coeff 0 := hpos 0 (Nat.zero_le _)
  exact ne_of_gt (Polynomial.eval_pos_of_nonneg_coeff_of_coeff_zero_pos hnn h0 hx)

/-- For a $\sigma$-stable matrix `M` on a nonempty index type `ι`, `0` is always a real root of
`charpolyCoeffPoly M (Fintype.card ι - 1)`, so `0 ∈ coeffRealRoots M` and
`(coeffRealRoots M).Nonempty`. -/
theorem isSigmaStable_zero_mem_coeffRealRoots [Nonempty ι] {M : Matrix ι ι ℝ}
    (hM : IsSigmaStable M) :
    (0 : ℝ) ∈ coeffRealRoots M := by
  have hne : ∀ i < Fintype.card ι, charpolyCoeffPoly M i ≠ 0 := fun i hi ↦
    charpolyCoeffPoly_ne_zero_of_isSigmaStable hM hi.le
  rw [mem_coeffRealRoots_iff hne]
  exact ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos,
    charpolyCoeffPoly_pred_isRoot_zero M⟩

/-- Every real root `r ∈ coeffRealRoots M` of the coefficient polynomials is bounded above by the
$\sigma$-stability threshold `σ₀`. -/
theorem coeffRealRoots_le_threshold_of_isSigmaStable {M : Matrix ι ι ℝ} {σ₀ : ℝ}
    (hσ₀ : 0 < σ₀) (hspec0 : (diagScale M σ₀).spectralAbscissa = 0)
    (hgt : ∀ w : ℝ, σ₀ < w → (diagScale M w).IsHurwitzStable)
    {r : ℝ} (hr : r ∈ coeffRealRoots M) :
    r ≤ σ₀ := by
  have hM : IsSigmaStable M := ⟨σ₀, hσ₀, hspec0, hgt⟩
  have hne : ∀ i < Fintype.card ι, charpolyCoeffPoly M i ≠ 0 := fun i hi ↦
    charpolyCoeffPoly_ne_zero_of_isSigmaStable hM hi.le
  obtain ⟨i, hi, hroot⟩ := (mem_coeffRealRoots_iff hne r).mp hr
  by_contra hlt
  push Not at hlt
  have hpos := charpolyCoeffPoly_eval_pos_of_gt_threshold hgt hi.le hlt
  rw [Polynomial.IsRoot.def] at hroot
  linarith

/-- **Upper bound $\max(\Omega) \le \sigma_0$ (Corollary 1 general form)**: at the stability
threshold `σ₀ > 0` of a $\sigma$-stable matrix `M`, the largest element of `coeffRealRoots M` is
at most `σ₀`. -/
theorem max'_coeffRealRoots_le_of_isSigmaStable {M : Matrix ι ι ℝ} {σ₀ : ℝ}
    (hσ₀ : 0 < σ₀) (hspec0 : (diagScale M σ₀).spectralAbscissa = 0)
    (hgt : ∀ w : ℝ, σ₀ < w → (diagScale M w).IsHurwitzStable)
    (hne : (coeffRealRoots M).Nonempty) :
    (coeffRealRoots M).max' hne ≤ σ₀ :=
  (Finset.max'_le_iff _ hne).mpr fun _ hr ↦
    coeffRealRoots_le_threshold_of_isSigmaStable hσ₀ hspec0 hgt hr

/-- **Corollary 1**: if at the stability threshold `σ₀ > 0` of a $\sigma$-stable matrix `M` the
leading eigenvalue of $M_{\sigma_0}$ has zero real part and nonzero imaginary part
($\mathrm{Re}(\lambda_{\max}(M_{\sigma_0})) = 0$,
$\mathrm{Im}(\lambda_{\max}(M_{\sigma_0})) \neq 0$), then $\max(\Omega) \le \sigma_0$. -/
theorem max'_coeffRealRoots_le_of_isSigmaStable_of_imag_leading_eigenvalue
    {M : Matrix ι ι ℝ} {σ₀ : ℝ}
    (hσ₀ : 0 < σ₀) (hspec0 : (diagScale M σ₀).spectralAbscissa = 0)
    (hgt : ∀ w : ℝ, σ₀ < w → (diagScale M w).IsHurwitzStable)
    (_himag : ∃ lam ∈ spectrum ℂ (diagScale M σ₀).toComplex, lam.re = 0 ∧ lam.im ≠ 0)
    (hne : (coeffRealRoots M).Nonempty) :
    (coeffRealRoots M).max' hne ≤ σ₀ :=
  max'_coeffRealRoots_le_of_isSigmaStable hσ₀ hspec0 hgt hne

/-- **Theorem 2**: if at the stability threshold `σ₀ > 0` of a
$\sigma$-stable matrix `M`, the leading eigenvalue of $M_{\sigma_0}$ is `0`
($\lambda_{\max}(M_{\sigma_0}) = 0 \in \mathbb{R}$, i.e.,
`(0 : ℂ) ∈ spectrum ℂ (diagScale M σ₀).toComplex` with `spectralAbscissa (diagScale M σ₀) = 0`),
then $\max(\Omega) = \sigma_0$. -/
theorem max'_coeffRealRoots_eq_of_isSigmaStable_of_zero_eigenvalue [Nonempty ι]
    {M : Matrix ι ι ℝ} {σ₀ : ℝ}
    (hσ₀ : 0 < σ₀) (hspec0 : (diagScale M σ₀).spectralAbscissa = 0)
    (hgt : ∀ w : ℝ, σ₀ < w → (diagScale M w).IsHurwitzStable)
    (hzero : (0 : ℂ) ∈ spectrum ℂ (diagScale M σ₀).toComplex)
    (hne : (coeffRealRoots M).Nonempty) :
    (coeffRealRoots M).max' hne = σ₀ := by
  refine le_antisymm (max'_coeffRealRoots_le_of_isSigmaStable hσ₀ hspec0 hgt hne) ?_
  have hM : IsSigmaStable M := ⟨σ₀, hσ₀, hspec0, hgt⟩
  have hnz : ∀ i < Fintype.card ι, charpolyCoeffPoly M i ≠ 0 := fun i hi ↦
    charpolyCoeffPoly_ne_zero_of_isSigmaStable hM hi.le
  have haeval : Polynomial.aeval (algebraMap ℝ ℂ 0) (diagScale M σ₀).charpoly = 0 := by
    simpa using (Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero _ 0).mp hzero
  have heval0 : (diagScale M σ₀).charpoly.eval 0 = 0 := by
    rw [Polynomial.aeval_algebraMap_apply, Complex.coe_algebraMap, Complex.ofReal_eq_zero] at haeval
    exact haeval
  have hroot0 : (charpolyCoeffPoly M 0).IsRoot σ₀ := by
    rw [Polynomial.IsRoot.def, eval_charpolyCoeffPoly, Polynomial.coeff_zero_eq_eval_zero]
    exact heval0
  have hmem : σ₀ ∈ coeffRealRoots M :=
    (mem_coeffRealRoots_iff hnz σ₀).mpr ⟨0, Fintype.card_pos, hroot0⟩
  exact Finset.le_max' _ σ₀ hmem

/-- **Obrechkoff contrapositive at the stability threshold (line 105)**: if
$\max(\Omega) < \sigma_0$ for a $\sigma$-stable matrix `M`, then every coefficient
$p_i(\sigma_0)$ is strictly positive by Theorem 1 and Obrechkoff's positive-coefficient
exclusion forces `0` not to be an eigenvalue of $M_{\sigma_0}$. -/
theorem not_zero_mem_spectrum_of_max'_coeffRealRoots_lt
    {M : Matrix ι ι ℝ} (hM : IsSigmaStable M) {σ₀ : ℝ}
    (hne : (coeffRealRoots M).Nonempty)
    (hlt : (coeffRealRoots M).max' hne < σ₀) :
    (0 : ℂ) ∉ spectrum ℂ (diagScale M σ₀).toComplex := by
  have hnz : ∀ i < Fintype.card ι, charpolyCoeffPoly M i ≠ 0 := fun i hi ↦
    charpolyCoeffPoly_ne_zero_of_isSigmaStable hM hi.le
  have hcoeff_pos : ∀ k ≤ (diagScale M σ₀).charpoly.natDegree,
      0 < (diagScale M σ₀).charpoly.coeff k := by
    intro k hk
    rw [Matrix.charpoly_natDegree_eq_dim] at hk
    rw [← eval_charpolyCoeffPoly]
    refine charpolyCoeffPoly_eval_pos_of_forall_isRoot_lt hM hk (x₀ := σ₀) (fun r hr ↦ ?_) le_rfl
    rcases eq_or_lt_of_le hk with rfl | hk_lt
    · rw [charpolyCoeffPoly_card, Polynomial.IsRoot.def, Polynomial.eval_one] at hr
      norm_num at hr
    · have hr_mem : r ∈ coeffRealRoots M := (mem_coeffRealRoots_iff hnz r).mpr ⟨k, hk_lt, hr⟩
      exact lt_of_le_of_lt (Finset.le_max' _ r hr_mem) hlt
  intro hzero
  have haeval : Polynomial.aeval (algebraMap ℝ ℂ 0) (diagScale M σ₀).charpoly = 0 := by
    simpa using (Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero _ 0).mp hzero
  have heval0 : (diagScale M σ₀).charpoly.eval 0 = 0 := by
    rw [Polynomial.aeval_algebraMap_apply, Complex.coe_algebraMap, Complex.ofReal_eq_zero] at haeval
    exact haeval
  exact obrechkoff_no_nonneg_real_root_of_coeff_pos hcoeff_pos le_rfl heval0

end TheoremTwoAndCorollary

end Papers.arxiv_2012_04601
