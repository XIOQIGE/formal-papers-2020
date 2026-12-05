module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dor Elboim, Ofir Gorodetsky, "Uniform
   estimates for almost primes over finite fields", arXiv:2008.05778,
   https://arxiv.org/abs/2008.05778, DOI: https://doi.org/10.1090/proc/15870. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2008_05778.Defs
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
public import TauCeti.Analysis.Complex.ParameterSeries
public import TauCeti.Analysis.Complex.UniformLimit

/-!
# Generating Functions and Euler Product Bounds (Section 2.2)

Formalization of Section 2.2 of Elboim and Gorodetsky (`arXiv:2008.05778`):
Lemma 2.1 (uniform convergence and analyticity of $H_q(u, z)$ on $B$), Lemma 2.2
($F(u, z) = (1 - u)^{-z}$, $F_q(u, z) = (1 - u)^{-z} H_q(u, z)$, and Taylor coefficients),
Lemma 2.3 (derivative bounds on $H_q$), Lemma 2.4 (lower bounds on $h_q(x)$), and the small-$n$
$O_n(1/q)$ total variation bound (Remark 1.5 / eq. (1.7)).
-/

public section

namespace Papers.arxiv_2008_05778

open scoped BigOperators NNReal Polynomial Topology
open Complex Filter Metric Polynomial Set

/-! ### Section 1: Lemma 2.1 — Convergence and analyticity of $H_q(u, z)$ on $B$ -/

/-- The logarithmic sum $\log H_q(u, z) := \sum_{P \in \mathcal{P}_q} g_P(u, z)$. -/
noncomputable def logHFunc (Fq : Type*) [Field Fq] [Fintype Fq] (u z : ℂ) : ℂ :=
  ∑' P : MonicIrreducible Fq, logHFactor Fq P u z

/-- Definitional unfolding of `logHFunc`. -/
lemma logHFunc_def (Fq : Type*) [Field Fq] [Fintype Fq] (u z : ℂ) :
    logHFunc Fq u z = ∑' P : MonicIrreducible Fq, logHFactor Fq P u z := by rfl

/-- The finite set of monic irreducible polynomials over `Fq` of degree at most $N$. -/
noncomputable def monicIrrLe (Fq : Type*) [Field Fq] [Fintype Fq] (N : ℕ) :
    Finset (MonicIrreducible Fq) :=
  let _ : DecidableEq Fq := Classical.decEq Fq
  (Finset.Icc 1 N).biUnion fun d ↦
    (monicIrreduciblesFinset Fq d).attach.image fun f ↦
      ⟨f.1, (mem_monicIrreduciblesFinset.mp f.2).1,
        (mem_monicIrreduciblesFinset.mp f.2).2.1⟩

/-- Definitional unfolding of `monicIrrLe`. -/
lemma monicIrrLe_def (Fq : Type*) [Field Fq] [Fintype Fq] (N : ℕ) :
    monicIrrLe Fq N =
      (let _ : DecidableEq Fq := Classical.decEq Fq
      (Finset.Icc 1 N).biUnion fun d ↦
        (monicIrreduciblesFinset Fq d).attach.image fun f ↦
          ⟨f.1, (mem_monicIrreduciblesFinset.mp f.2).1,
            (mem_monicIrreduciblesFinset.mp f.2).2.1⟩) := by rfl

/-- Membership in `monicIrrLe Fq N` is equivalent to having degree at most $N$. -/
@[simp]
lemma mem_monicIrrLe_iff {Fq : Type*} [Field Fq] [Fintype Fq] {N : ℕ}
    {P : MonicIrreducible Fq} : P ∈ monicIrrLe Fq N ↔ P.1.natDegree ≤ N := by
  classical
  rw [monicIrrLe_def, Finset.mem_biUnion]
  exact ⟨fun ⟨_, hd, hP⟩ ↦ by
      rcases Finset.mem_image.mp hP with ⟨f, -, rfl⟩
      exact (mem_monicIrreduciblesFinset.mp f.2).2.2.le.trans (Finset.mem_Icc.mp hd).2,
    fun hle ↦ ⟨P.1.natDegree, Finset.mem_Icc.mpr ⟨P.one_le_natDegree, hle⟩,
      Finset.mem_image.mpr ⟨⟨P.1, mem_monicIrreduciblesFinset.mpr ⟨P.2.1, P.2.2, rfl⟩⟩,
        Finset.mem_attach _ _, Subtype.ext rfl⟩⟩⟩

/-- The finite partial Euler product $\prod_{\deg P \le N} h_P(u, z)$. -/
noncomputable def HFuncPartial (Fq : Type*) [Field Fq] [Fintype Fq] (N : ℕ) (u z : ℂ) : ℂ :=
  ∏ P ∈ monicIrrLe Fq N, hFactor Fq P u z

/-- Definitional unfolding of `HFuncPartial`. -/
lemma HFuncPartial_def (Fq : Type*) [Field Fq] [Fintype Fq] (N : ℕ) (u z : ℂ) :
    HFuncPartial Fq N u z = ∏ P ∈ monicIrrLe Fq N, hFactor Fq P u z := by rfl

private lemma card_fq_ge_two (Fq : Type*) [Field Fq] [Fintype Fq] :
    (2 : ℝ) ≤ (Fintype.card Fq : ℝ) := by exact_mod_cast Fintype.one_lt_card

private lemma card_fq_pos (Fq : Type*) [Field Fq] [Fintype Fq] :
    (0 : ℝ) < (Fintype.card Fq : ℝ) := by linarith [card_fq_ge_two Fq]

private lemma one_lt_sqrt_card_fq (Fq : Type*) [Field Fq] [Fintype Fq] :
    (1 : ℝ) < Real.sqrt (Fintype.card Fq) := by
  rw [Real.lt_sqrt zero_le_one]; linarith [card_fq_ge_two Fq]

private lemma sqrt_card_fq_lt_card_fq (Fq : Type*) [Field Fq] [Fintype Fq] :
    Real.sqrt (Fintype.card Fq) < (Fintype.card Fq : ℝ) := by
  have hq := card_fq_pos Fq
  nlinarith [one_lt_sqrt_card_fq Fq, Real.mul_self_sqrt hq.le, Real.sqrt_pos.mpr hq]

private lemma norm_u_div_q_lt_one {Fq : Type*} [Field Fq] [Fintype Fq] {u z : ℂ}
    (hp : (u, z) ∈ domainB Fq) : ‖u / (Fintype.card Fq : ℂ)‖ < 1 := by
  rw [norm_div, Complex.norm_natCast, div_lt_one (card_fq_pos Fq)]
  exact (mem_domainB_iff.mp hp).1.trans (sqrt_card_fq_lt_card_fq Fq)

private lemma norm_u_div_q_pow_lt_one {Fq : Type*} [Field Fq] [Fintype Fq]
    (P : MonicIrreducible Fq) {u z : ℂ} (hp : (u, z) ∈ domainB Fq) :
    ‖(u / (Fintype.card Fq : ℂ)) ^ P.1.natDegree‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (norm_u_div_q_lt_one hp)
    (Nat.pos_iff_ne_zero.mp P.one_le_natDegree)

private lemma norm_z_mul_u_div_q_pow_lt_one {Fq : Type*} [Field Fq] [Fintype Fq]
    (P : MonicIrreducible Fq) {u z : ℂ} (hp : (u, z) ∈ domainB Fq) :
    ‖z * (u / (Fintype.card Fq : ℂ)) ^ P.1.natDegree‖ < 1 := by
  have hq := card_fq_pos Fq
  rw [show z * (u / (Fintype.card Fq : ℂ)) ^ P.1.natDegree =
      (u * z / (Fintype.card Fq : ℂ)) * (u / (Fintype.card Fq : ℂ)) ^ (P.1.natDegree - 1) by
    conv_lhs => rw [← Nat.sub_add_cancel P.one_le_natDegree, pow_succ']
    ring, norm_mul, norm_div, Complex.norm_natCast, norm_pow]
  exact (mul_le_of_le_one_right (div_nonneg (norm_nonneg _) hq.le)
    (pow_le_one₀ (norm_nonneg _) (norm_u_div_q_lt_one hp).le)).trans_lt
    ((div_lt_one hq).mpr (mem_domainB_iff.mp hp).2)

private lemma one_sub_mem_slitPlane {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr
    (Or.inl (by simp only [sub_re, one_re]; linarith [Complex.re_le_norm w]))

private lemma analyticAt_log_one_sub {w : ℂ} (hw : ‖w‖ < 1) :
    AnalyticAt ℂ (fun v : ℂ ↦ Complex.log (1 - v)) w :=
  DifferentiableOn.analyticAt (fun _ hv ↦ (DifferentiableAt.clog (by fun_prop)
    (one_sub_mem_slitPlane (mem_ball_zero_iff.mp hv))).differentiableWithinAt)
    (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hw))

/-- On $B$, $\exp(g_P(u, z)) = h_P(u, z)$ for every monic irreducible polynomial $P$. -/
theorem exp_logHFactor_eq_hFactor {Fq : Type*} [Field Fq] [Fintype Fq]
    (P : MonicIrreducible Fq) {u z : ℂ} (hp : (u, z) ∈ domainB Fq) :
    Complex.exp (logHFactor Fq P u z) = hFactor Fq P u z := by
  rw [logHFactor_def, hFactor_def, Complex.exp_sub, Complex.exp_log]
  intro h0; have h := norm_z_mul_u_div_q_pow_lt_one P hp; simp [← sub_eq_zero.mp h0] at h

/-- Logarithmic series expansion (`eq:sum gP` in the proof of Lemma 2.1): for $(u, z) \in B$,
$\log h_P(u, z) = \sum_{i \ge 2} \frac{(u/q)^{i \deg P}}{i} (z^i - z)$. -/
theorem hasSum_logHFactor {Fq : Type*} [Field Fq] [Fintype Fq]
    (P : MonicIrreducible Fq) {u z : ℂ} (hp : (u, z) ∈ domainB Fq) :
    HasSum (fun i : ℕ ↦ ((u / (Fintype.card Fq : ℂ)) ^ (P.1.natDegree * (i + 2))) /
        ((i + 2 : ℕ) : ℂ) * (z ^ (i + 2) - z)) (logHFactor Fq P u z) := by
  set w : ℂ := (u / (Fintype.card Fq : ℂ)) ^ P.1.natDegree
  have hsum := (Complex.hasSum_taylorSeries_neg_log' (norm_z_mul_u_div_q_pow_lt_one P hp)).add
    ((Complex.hasSum_taylorSeries_neg_log' (norm_u_div_q_pow_lt_one P hp)).mul_left (-z))
  rw [show -Complex.log (1 - z * w) + -z * -Complex.log (1 - w) = logHFactor Fq P u z by
    rw [logHFactor_def]; ring] at hsum
  have hshift := (hasSum_nat_add_iff' 1).mpr hsum
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, pow_one, div_one,
    neg_mul, add_neg_cancel, sub_zero] at hshift
  refine hshift.congr_fun fun i ↦ ?_
  rw [show (u / (Fintype.card Fq : ℂ)) ^ (P.1.natDegree * (i + 2)) = w ^ (i + 2) by
    simp [w, pow_mul], mul_pow]; push_cast; ring

private lemma norm_logHFactor_le {Fq : Type*} [Field Fq] [Fintype Fq]
    (P : MonicIrreducible Fq) {u z : ℂ} {R θ : ℝ}
    (huR : ‖u‖ ≤ R) (hRq : R < Real.sqrt (Fintype.card Fq))
    (huz : ‖u * z‖ ≤ θ * (Fintype.card Fq : ℝ)) (hθ : θ < 1) :
    ‖logHFactor Fq P u z‖ ≤
      (1 / 2 : ℝ) * (‖z‖ ^ 2 / (1 - θ) + ‖z‖ / (1 - R / (Fintype.card Fq : ℝ))) *
        ((‖u‖ / (Fintype.card Fq : ℝ)) ^ 2) ^ P.1.natDegree := by
  have hq := card_fq_pos Fq; set q : ℝ := (Fintype.card Fq : ℝ)
  have hRq1 : R / q < 1 := (div_lt_one hq).mpr (hRq.trans (sqrt_card_fq_lt_card_fq Fq))
  set w : ℂ := (u / (Fintype.card Fq : ℂ)) ^ P.1.natDegree
  set a : ℝ := ‖u‖ / q; set b : ℝ := ‖z‖; set d : ℕ := P.1.natDegree
  have hw_norm : ‖w‖ = a ^ d := by simp [w, a, q, d]
  have ha0 : 0 ≤ a := div_nonneg (norm_nonneg u) hq.le
  have haR : a ≤ R / q := div_le_div_of_nonneg_right huR hq.le
  have ha1 : a < 1 := haR.trans_lt hRq1
  have hab : a * b ≤ θ := by
    rw [show a * b = ‖u * z‖ / q by simp [a, b, div_mul_eq_mul_div], div_le_iff₀ hq]; exact huz
  have had_le : a ^ d ≤ R / q :=
    (pow_le_of_le_one ha0 ha1.le (Nat.pos_iff_ne_zero.mp P.one_le_natDegree)).trans haR
  have hadb_le : a ^ d * b ≤ θ := by
    rw [show a ^ d * b = (a * b) * a ^ (d - 1) by
      conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ d from P.one_le_natDegree), pow_succ']
      ring]
    exact (mul_le_of_le_one_right (mul_nonneg ha0 (norm_nonneg z))
      (pow_le_one₀ ha0 ha1.le)).trans hab
  have hlog1 := Complex.norm_log_one_add_sub_self_le (z := -w)
    (by rw [norm_neg, hw_norm]; exact had_le.trans_lt hRq1)
  have hlog2 := Complex.norm_log_one_add_sub_self_le (z := -(z * w))
    (by rw [norm_neg, norm_mul, hw_norm, mul_comm]; exact hadb_le.trans_lt hθ)
  simp only [norm_neg, norm_mul, hw_norm, ← sub_eq_add_neg, sub_neg_eq_add] at hlog1 hlog2
  have htri : ‖logHFactor Fq P u z‖ ≤
      b * ((a ^ d) ^ 2 * (1 - a ^ d)⁻¹ / 2) + (b * a ^ d) ^ 2 * (1 - b * a ^ d)⁻¹ / 2 := by
    rw [show logHFactor Fq P u z = z * (Complex.log (1 - w) + w) - (Complex.log (1 - z * w) + z * w)
      by rw [logHFactor_def]; ring]
    exact (norm_sub_le _ _).trans (add_le_add
      (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left hlog1 (norm_nonneg z)) hlog2)
  have hsq : (a ^ d) ^ 2 = (a ^ 2) ^ d := by rw [← pow_mul, ← pow_mul, mul_comm d 2]
  have h1 : (b * a ^ d) ^ 2 * (1 - b * a ^ d)⁻¹ ≤ (b ^ 2 / (1 - θ)) * (a ^ 2) ^ d := by
    rw [mul_pow, hsq, div_eq_mul_inv, mul_comm b (a ^ d), show b ^ 2 * (a ^ 2) ^ d *
      (1 - a ^ d * b)⁻¹ = b ^ 2 * (1 - a ^ d * b)⁻¹ * (a ^ 2) ^ d by ring]; gcongr
  have h2 : b * ((a ^ d) ^ 2 * (1 - a ^ d)⁻¹) ≤ (b / (1 - R / q)) * (a ^ 2) ^ d := by
    rw [hsq, div_eq_mul_inv, show b * ((a ^ 2) ^ d * (1 - a ^ d)⁻¹) =
      b * (1 - a ^ d)⁻¹ * (a ^ 2) ^ d by ring]; gcongr
  linarith

private lemma sum_finset_pow_div_card_le (Fq : Type*) [Field Fq] [Fintype Fq]
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (s : Finset (MonicIrreducible Fq)) :
    ∑ P ∈ s, (t / (Fintype.card Fq : ℝ)) ^ P.1.natDegree ≤ t / (1 - t) := by
  classical
  have hq := card_fq_pos Fq; let N := s.sup (fun P : MonicIrreducible Fq ↦ P.1.natDegree)
  have h1 : ∑ P ∈ s, (t / (Fintype.card Fq : ℝ)) ^ P.1.natDegree ≤
      ∑ P ∈ monicIrrLe Fq N, (t / (Fintype.card Fq : ℝ)) ^ P.1.natDegree :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun P hP ↦ mem_monicIrrLe_iff.mpr
      (Finset.le_sup (f := fun P : MonicIrreducible Fq ↦ P.1.natDegree) hP))
      fun _ _ _ ↦ pow_nonneg (div_nonneg ht0 hq.le) _
  have h2 : ∑ P ∈ monicIrrLe Fq N, (t / (Fintype.card Fq : ℝ)) ^ P.1.natDegree =
      ∑ d ∈ Finset.Icc 1 N,
        (monicIrreducibleCount Fq d : ℝ) * (t / (Fintype.card Fq : ℝ)) ^ d := by
    rw [monicIrrLe_def, Finset.sum_biUnion fun _ _ _ _ hne ↦ by
      simp only [Function.onFun, Finset.disjoint_left, Finset.mem_image]
      rintro P ⟨f₁, -, rfl⟩ ⟨f₂, -, hf₂⟩
      exact hne ((mem_monicIrreduciblesFinset.mp f₁.2).2.2.symm.trans
        ((congrArg Subtype.val hf₂) ▸ (mem_monicIrreduciblesFinset.mp f₂.2).2.2))]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.sum_image (by
        rintro _ _ _ _ h; exact Subtype.ext (congrArg (fun P : MonicIrreducible Fq ↦ P.1) h)),
      Finset.sum_congr rfl (fun f _ ↦ by rw [(mem_monicIrreduciblesFinset.mp f.2).2.2]),
      Finset.sum_const, Finset.card_attach, card_monicIrreduciblesFinset, nsmul_eq_mul]
  have h3 : ∑ d ∈ Finset.Icc 1 N, (monicIrreducibleCount Fq d : ℝ) *
      (t / (Fintype.card Fq : ℝ)) ^ d ≤ ∑ d ∈ Finset.Icc 1 N, t ^ d :=
    Finset.sum_le_sum fun d hd ↦ by
      have hdpos : 0 < d := (Finset.mem_Icc.mp hd).1
      have hcnt : (monicIrreducibleCount Fq d : ℝ) ≤ (Fintype.card Fq : ℝ) ^ d := by
        have h := mul_monicIrreducibleCount_le_card_pow Fq hdpos
        exact_mod_cast le_trans (Nat.le_mul_of_pos_left _ hdpos) h
      exact (mul_le_mul_of_nonneg_right hcnt (pow_nonneg (div_nonneg ht0 hq.le) d)).trans_eq
        (by rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero d hq.ne')])
  have h4 : ∑ d ∈ Finset.Icc 1 N, t ^ d ≤ t / (1 - t) := by
    have hsum : HasSum (fun k : ℕ ↦ t ^ (k + 1)) (t / (1 - t)) := by
      rw [div_eq_mul_inv]
      exact ((hasSum_geometric_of_lt_one ht0 ht1).mul_left t).congr_fun fun _ ↦ by rw [pow_succ']
    have hshift : ∑ d ∈ Finset.Icc 1 N, t ^ d = ∑ k ∈ Finset.range N, t ^ (k + 1) := by
      change ∑ d ∈ Finset.Ico 1 (N + 1), t ^ d = _
      rw [Finset.sum_Ico_eq_sum_range]; simp [add_comm]
    rw [hshift]; exact (hsum.summable.sum_le_tsum (Finset.range N)
      fun _ _ ↦ pow_nonneg ht0 _).trans_eq hsum.tsum_eq
  exact (h1.trans_eq h2).trans (h3.trans h4)

private lemma summable_pow_div_card_monicIrreducible (Fq : Type*) [Field Fq] [Fintype Fq]
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Summable (fun P : MonicIrreducible Fq ↦ (t / (Fintype.card Fq : ℝ)) ^ P.1.natDegree) :=
  summable_of_sum_le (fun _ ↦ pow_nonneg (div_nonneg ht0 (card_fq_pos Fq).le) _)
    (sum_finset_pow_div_card_le Fq ht0 ht1)

/-- Absolute summability of $\sum_{P \in \mathcal{P}_q} g_P(u, z)$ on $B$. -/
theorem summable_norm_logHFactor {Fq : Type*} [Field Fq] [Fintype Fq]
    {p : ℂ × ℂ} (hp : p ∈ domainB Fq) :
    Summable (fun P : MonicIrreducible Fq ↦ ‖logHFactor Fq P p.1 p.2‖) := by
  have hq := card_fq_pos Fq; rw [mem_domainB_iff] at hp; set q : ℝ := (Fintype.card Fq : ℝ)
  set t : ℝ := ‖p.1‖ ^ 2 / q
  have ht1 : t < 1 := (div_lt_one hq).mpr
    (by simpa [sq, Real.mul_self_sqrt hq.le] using mul_self_lt_mul_self (norm_nonneg p.1) hp.1)
  set C : ℝ := (1 / 2 : ℝ) * (‖p.2‖ ^ 2 / (1 - ‖p.1 * p.2‖ / q) + ‖p.2‖ / (1 - ‖p.1‖ / q))
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun P ↦ ?_)
    ((summable_pow_div_card_monicIrreducible Fq (div_nonneg (sq_nonneg _) hq.le) ht1).mul_left C)
  simpa only [C, q, show ((‖p.1‖ / q) ^ 2) ^ P.1.natDegree = (t / q) ^ P.1.natDegree by
    congr 1; simp [t]; ring] using
      norm_logHFactor_le P le_rfl hp.1 (by rw [div_mul_cancel₀ _ hq.ne']) ((div_lt_one hq).mpr hp.2)

private lemma norm_logHFunc_le {Fq : Type*} [Field Fq] [Fintype Fq]
    {u z : ℂ} {R θ : ℝ} (huR : ‖u‖ ≤ R) (hRq : R < Real.sqrt (Fintype.card Fq))
    (huz : ‖u * z‖ ≤ θ * (Fintype.card Fq : ℝ)) (hθ : θ < 1) :
    ‖logHFunc Fq u z‖ ≤
      (1 / 2 : ℝ) * (‖z‖ ^ 2 / (1 - θ) + ‖z‖ / (1 - R / (Fintype.card Fq : ℝ))) *
        ((‖u‖ ^ 2 / (Fintype.card Fq : ℝ)) / (1 - ‖u‖ ^ 2 / (Fintype.card Fq : ℝ))) := by
  have hq := card_fq_pos Fq; set q : ℝ := (Fintype.card Fq : ℝ)
  have hp : (u, z) ∈ domainB Fq :=
    mem_domainB_iff.mpr ⟨huR.trans_lt hRq, huz.trans_lt ((mul_lt_iff_lt_one_left hq).mpr hθ)⟩
  set t : ℝ := ‖u‖ ^ 2 / q; have ht0 : 0 ≤ t := div_nonneg (sq_nonneg _) hq.le
  have ht1 : t < 1 := (div_lt_one hq).mpr (by
    simpa [sq, Real.mul_self_sqrt hq.le] using
      mul_self_lt_mul_self (norm_nonneg u) (huR.trans_lt hRq))
  set C : ℝ := (1 / 2 : ℝ) * (‖z‖ ^ 2 / (1 - θ) + ‖z‖ / (1 - R / q))
  have hRq1 : R / q < 1 := (div_lt_one hq).mpr (hRq.trans (sqrt_card_fq_lt_card_fq Fq))
  have hst := summable_pow_div_card_monicIrreducible Fq ht0 ht1
  refine ((norm_tsum_le_tsum_norm (summable_norm_logHFactor hp)).trans
    ((summable_norm_logHFactor hp).tsum_le_tsum (fun P ↦ by
      simpa only [C, q, show ((‖u‖ / q) ^ 2) ^ P.1.natDegree = (t / q) ^ P.1.natDegree by
        congr 1; simp [t]; ring] using norm_logHFactor_le P huR hRq huz hθ)
      (hst.mul_left C))).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (hst.tsum_le_of_sum_le (sum_finset_pow_div_card_le Fq ht0 ht1))
    (by positivity)

/-- The Euler product $\prod_{P \in \mathcal{P}_q} h_P(u, z)$ converges to
$\exp(\log H_q(u, z))$ on $B$. -/
theorem hasProd_hFactor {Fq : Type*} [Field Fq] [Fintype Fq] {p : ℂ × ℂ} (hp : p ∈ domainB Fq) :
    HasProd (fun P : MonicIrreducible Fq ↦ hFactor Fq P p.1 p.2)
      (Complex.exp (logHFunc Fq p.1 p.2)) :=
  (summable_norm_logHFactor hp).of_norm.hasSum.cexp.congr_fun fun P ↦
    (exp_logHFactor_eq_hFactor P hp).symm

/-- On $B$, $H_q(u, z) = \exp(\log H_q(u, z))$. -/
theorem HFunc_eq_exp_logHFunc {Fq : Type*} [Field Fq] [Fintype Fq]
    {p : ℂ × ℂ} (hp : p ∈ domainB Fq) :
    HFunc Fq p.1 p.2 = Complex.exp (logHFunc Fq p.1 p.2) := by
  rw [HFunc_def]; exact (hasProd_hFactor hp).tprod_eq

private lemma tendsto_monicIrrLe_atTop (Fq : Type*) [Field Fq] [Fintype Fq] :
    Tendsto (fun N : ℕ ↦ monicIrrLe Fq N) atTop atTop :=
  tendsto_atTop_atTop.mpr fun s ↦ ⟨s.sup (fun P : MonicIrreducible Fq ↦ P.1.natDegree),
    fun _ hN _ hP ↦ mem_monicIrrLe_iff.mpr
      ((Finset.le_sup (f := fun P : MonicIrreducible Fq ↦ P.1.natDegree) hP).trans hN)⟩

private lemma tendstoUniformlyOn_logHFunc_of_isCompact (Fq : Type*) [Field Fq] [Fintype Fq]
    {K : Set (ℂ × ℂ)} (hK : IsCompact K) (hKB : K ⊆ domainB Fq) :
    TendstoUniformlyOn (fun N (p : ℂ × ℂ) ↦ ∑ P ∈ monicIrrLe Fq N, logHFactor Fq P p.1 p.2)
      (fun p ↦ logHFunc Fq p.1 p.2) atTop K := by
  rcases K.eq_empty_or_nonempty with rfl | hKne; · simp [TendstoUniformlyOn]
  have hq := card_fq_pos Fq; set q : ℝ := (Fintype.card Fq : ℝ)
  obtain ⟨pR, hpR, hRmax⟩ :=
    hK.exists_isMaxOn hKne (continuous_norm.comp continuous_fst).continuousOn
  obtain ⟨pZ, hpZ, hZmax⟩ :=
    hK.exists_isMaxOn hKne (continuous_norm.comp continuous_snd).continuousOn
  obtain ⟨pθ, hpθ, hθmax⟩ := hK.exists_isMaxOn hKne
    ((continuous_norm.comp (continuous_fst.mul continuous_snd)).div_const _).continuousOn
  set R := ‖pR.1‖; set Z := ‖pZ.2‖; set θ := ‖pθ.1 * pθ.2‖ / q; set t : ℝ := R ^ 2 / q
  have hRq : R < Real.sqrt q := (mem_domainB_iff.mp (hKB hpR)).1
  have hθ1 : θ < 1 := (div_lt_one hq).mpr (mem_domainB_iff.mp (hKB hpθ)).2
  have hRq1 : R / q < 1 := (div_lt_one hq).mpr (hRq.trans (sqrt_card_fq_lt_card_fq Fq))
  have ht1 : t < 1 := (div_lt_one hq).mpr
    (by simpa [R, sq, Real.mul_self_sqrt hq.le] using mul_self_lt_mul_self (norm_nonneg pR.1) hRq)
  set M : ℝ := (1 / 2 : ℝ) * (Z ^ 2 / (1 - θ) + Z / (1 - R / q))
  have htsum := tendstoUniformlyOn_tsum (f := fun P (p : ℂ × ℂ) ↦ logHFactor Fq P p.1 p.2) (s := K)
    ((summable_pow_div_card_monicIrreducible Fq (div_nonneg (sq_nonneg _) hq.le) ht1).mul_left M)
    fun P p hp ↦ by
      have h1 := norm_logHFactor_le P (hRmax hp) hRq ((div_le_iff₀ hq).mp (hθmax hp)) hθ1
      have h2 : (1 / 2 : ℝ) * (‖p.2‖ ^ 2 / (1 - θ) + ‖p.2‖ / (1 - R / q)) ≤ M := by
        have hzZ : ‖p.2‖ ≤ Z := hZmax hp; dsimp only [M]; gcongr
      have h3 : ((‖p.1‖ / q) ^ 2) ^ P.1.natDegree ≤ (t / q) ^ P.1.natDegree :=
        pow_le_pow_left₀ (sq_nonneg _) (by
          have huR : ‖p.1‖ ≤ R := hRmax hp
          rw [show t / q = (R / q) ^ 2 by simp [t]; ring]; gcongr) _
      exact h1.trans (mul_le_mul h2 h3 (pow_nonneg (sq_nonneg _) _) (by positivity))
  rw [Metric.tendstoUniformlyOn_iff] at htsum ⊢
  intro ε hε; exact (tendsto_monicIrrLe_atTop Fq).eventually (htsum ε hε)

private lemma isOpen_domainB (Fq : Type*) [Fintype Fq] : IsOpen (domainB Fq) := by
  rw [show domainB Fq = {p : ℂ × ℂ | ‖p.1‖ < Real.sqrt (Fintype.card Fq)} ∩
      {p : ℂ × ℂ | ‖p.1 * p.2‖ < (Fintype.card Fq : ℝ)} by ext p; simp [mem_domainB_iff]]
  exact (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
    (isOpen_lt (continuous_norm.comp (continuous_fst.mul continuous_snd)) continuous_const)

private lemma differentiableOn_logHFactor (Fq : Type*) [Field Fq] [Fintype Fq]
    (P : MonicIrreducible Fq) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ logHFactor Fq P p.1 p.2) (domainB Fq) := fun p hp ↦ by
  have h1 : DifferentiableAt ℂ (fun q : ℂ × ℂ ↦
      Complex.log (1 - (q.1 / (Fintype.card Fq : ℂ)) ^ P.1.natDegree)) p :=
    DifferentiableAt.clog (by fun_prop) (one_sub_mem_slitPlane (norm_u_div_q_pow_lt_one P hp))
  have h2 : DifferentiableAt ℂ (fun q : ℂ × ℂ ↦
      Complex.log (1 - q.2 * (q.1 / (Fintype.card Fq : ℂ)) ^ P.1.natDegree)) p :=
    DifferentiableAt.clog (by fun_prop) (one_sub_mem_slitPlane (norm_z_mul_u_div_q_pow_lt_one P hp))
  exact (((differentiableAt_snd.mul h1).sub h2).congr_of_eventuallyEq
    (Eventually.of_forall fun q ↦ logHFactor_def Fq P q.1 q.2)).differentiableWithinAt

/-- Lemma 2.1 (`lem:hq convergence`): the finite partial products `HFuncPartial Fq N` converge
uniformly to `HFunc Fq` on every compact subset $K \subseteq B$. -/
theorem tendstoUniformlyOn_HFunc_of_isCompact (Fq : Type*) [Field Fq] [Fintype Fq]
    {K : Set (ℂ × ℂ)} (hK : IsCompact K) (hKB : K ⊆ domainB Fq) :
    TendstoUniformlyOn (fun N (p : ℂ × ℂ) ↦ HFuncPartial Fq N p.1 p.2)
      (fun p ↦ HFunc Fq p.1 p.2) atTop K := by
  have hlog := tendstoUniformlyOn_logHFunc_of_isCompact Fq hK hKB
  have hcont_log : ContinuousOn (fun p : ℂ × ℂ ↦ logHFunc Fq p.1 p.2) K :=
    hlog.continuousOn (Eventually.of_forall fun N ↦ (DifferentiableOn.fun_sum fun P _ ↦
      (differentiableOn_logHFactor Fq P).mono hKB).continuousOn).frequently
  refine ((hlog.comp_cexp (hK.image_of_continuousOn
      (Complex.continuous_re.comp_continuousOn hcont_log)).bddAbove).congr_right
    fun p hp ↦ (HFunc_eq_exp_logHFunc (hKB hp)).symm).congr (Eventually.of_forall fun N p hp ↦ ?_)
  change Complex.exp (∑ P ∈ monicIrrLe Fq N, logHFactor Fq P p.1 p.2) = HFuncPartial Fq N p.1 p.2
  rw [HFuncPartial_def, Complex.exp_sum]
  exact Finset.prod_congr rfl fun P _ ↦ exp_logHFactor_eq_hFactor P (hKB hp)

private lemma analyticOnNhd_logHFunc (Fq : Type*) [Field Fq] [Fintype Fq] :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ logHFunc Fq p.1 p.2) (domainB Fq) := by
  have hopen := isOpen_domainB Fq
  refine DifferentiableOn.analyticOnNhd_of_finiteDimensional (fun p hp ↦ ?_) hopen
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen p hp
  have hsub : closedBall p (r / 2) ⊆ domainB Fq :=
    (closedBall_subset_ball (by linarith)).trans hball
  exact (((((tendstoUniformlyOn_logHFunc_of_isCompact Fq (isCompact_closedBall p (r / 2)) hsub).mono
    ball_subset_closedBall).differentiableOn (Eventually.of_forall fun N ↦ DifferentiableOn.fun_sum
      fun P _ ↦ (differentiableOn_logHFactor Fq P).mono (ball_subset_closedBall.trans hsub))
    isOpen_ball).differentiableAt
    (isOpen_ball.mem_nhds (mem_ball_self (by linarith)))).differentiableWithinAt)

/-- Lemma 2.1 (`lem:hq convergence`): $H_q(u, z)$ is analytic on $B \subseteq \mathbb{C} \times
\mathbb{C}$. -/
theorem analyticOnNhd_HFunc (Fq : Type*) [Field Fq] [Fintype Fq] :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ HFunc Fq p.1 p.2) (domainB Fq) :=
  (show AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ Complex.exp (logHFunc Fq p.1 p.2)) (domainB Fq) from
    fun p hp ↦ (analyticOnNhd_logHFunc Fq p hp).cexp).congr (isOpen_domainB Fq) fun _ hp ↦
    (HFunc_eq_exp_logHFunc hp).symm

/-- For fixed $z \in \mathbb{C}$, $u \mapsto H_q(u, z)$ is analytic on $\{u : (u, z) \in B\}$. -/
theorem analyticOnNhd_HFunc_left (Fq : Type*) [Field Fq] [Fintype Fq] {z : ℂ} :
    AnalyticOnNhd ℂ (fun u ↦ HFunc Fq u z) {u | (u, z) ∈ domainB Fq} :=
  fun u hu ↦ AnalyticAt.comp (g := fun p : ℂ × ℂ ↦ HFunc Fq p.1 p.2) (f := fun w : ℂ ↦ (w, z))
    (analyticOnNhd_HFunc Fq (u, z) hu) (analyticAt_id.prod analyticAt_const)

/-- For fixed $u \in \mathbb{C}$, $z \mapsto H_q(u, z)$ is analytic on $\{z : (u, z) \in B\}$. -/
theorem analyticOnNhd_HFunc_right (Fq : Type*) [Field Fq] [Fintype Fq] {u : ℂ} :
    AnalyticOnNhd ℂ (fun z ↦ HFunc Fq u z) {z | (u, z) ∈ domainB Fq} :=
  fun z hz ↦ AnalyticAt.comp (g := fun p : ℂ × ℂ ↦ HFunc Fq p.1 p.2) (f := fun w : ℂ ↦ (u, w))
    (analyticOnNhd_HFunc Fq (u, z) hz) (analyticAt_const.prod analyticAt_id)

private lemma hFunc_eq_exp_re (Fq : Type*) [Field Fq] [Fintype Fq]
    {x : ℝ} (hx : |x| < (Fintype.card Fq : ℝ)) :
    hFunc Fq x = Real.exp (logHFunc Fq 1 (x : ℂ)).re ∧ HFunc Fq 1 (x : ℂ) = (hFunc Fq x : ℂ) := by
  have hq := card_fq_pos Fq; set q : ℝ := (Fintype.card Fq : ℝ)
  have hp : ((1 : ℂ), (x : ℂ)) ∈ domainB Fq := mem_domainB_iff.mpr
    ⟨by simpa using one_lt_sqrt_card_fq Fq, by simpa [Complex.norm_real, Real.norm_eq_abs] using hx⟩
  have hpos : ∀ P : MonicIrreducible Fq,
      0 < 1 - 1 / q ^ P.1.natDegree ∧ 0 < 1 - x / q ^ P.1.natDegree := fun P ↦ by
    have hge : q ≤ q ^ P.1.natDegree :=
      le_self_pow₀ (by linarith [card_fq_ge_two Fq]) (Nat.pos_iff_ne_zero.mp P.one_le_natDegree)
    exact ⟨by rw [sub_pos, div_lt_one (pow_pos hq _)]; linarith [card_fq_ge_two Fq],
      by rw [sub_pos, div_lt_one (pow_pos hq _)]; exact (le_abs_self x).trans_lt (hx.trans_le hge)⟩
  have hreal_log : ∀ P : MonicIrreducible Fq, logHFactor Fq P 1 (x : ℂ) =
      ((x * Real.log (1 - 1 / q ^ P.1.natDegree) -
        Real.log (1 - x / q ^ P.1.natDegree) : ℝ) : ℂ) := fun P ↦ by
    rw [logHFactor_def, show (1 - (1 / (Fintype.card Fq : ℂ)) ^ P.1.natDegree) =
        ((1 - 1 / q ^ P.1.natDegree : ℝ) : ℂ) by push_cast [q]; rw [one_div, inv_pow, one_div],
      show (1 - (x : ℂ) * (1 / (Fintype.card Fq : ℂ)) ^ P.1.natDegree) =
        ((1 - x / q ^ P.1.natDegree : ℝ) : ℂ) by
          push_cast [q]; rw [one_div, inv_pow, div_eq_mul_inv],
      ← Complex.ofReal_log (hpos P).1.le, ← Complex.ofReal_log (hpos P).2.le]; push_cast; rfl
  have hexp_eq : ∀ P : MonicIrreducible Fq,
      Real.exp (x * Real.log (1 - 1 / q ^ P.1.natDegree) - Real.log (1 - x / q ^ P.1.natDegree)) =
        (1 - x / q ^ P.1.natDegree)⁻¹ * (1 - 1 / q ^ P.1.natDegree) ^ x := fun P ↦ by
    rw [Real.exp_sub, Real.exp_log (hpos P).2, Real.rpow_def_of_pos (hpos P).1,
      mul_comm x (Real.log _), div_eq_inv_mul]
  have hprod_r : HasProd (fun P : MonicIrreducible Fq ↦
      (1 - x / q ^ P.1.natDegree)⁻¹ * (1 - 1 / q ^ P.1.natDegree) ^ x)
      (Real.exp (logHFunc Fq 1 (x : ℂ)).re) :=
    ((Complex.reCLM.hasSum (summable_norm_logHFactor hp).of_norm.hasSum).congr_fun
      fun P ↦ by simp [hreal_log P]).rexp.congr_fun fun P ↦ (hexp_eq P).symm
  have hprod_c : HasProd (fun P : MonicIrreducible Fq ↦ hFactor Fq P 1 (x : ℂ))
      ((Real.exp (logHFunc Fq 1 (x : ℂ)).re : ℝ) : ℂ) :=
    (hprod_r.map Complex.ofRealHom Complex.continuous_ofReal).congr_fun fun P ↦ by
      rw [← exp_logHFactor_eq_hFactor P hp, hreal_log P, ← Complex.ofReal_exp, hexp_eq P]; rfl
  exact ⟨by rw [hFunc_def, hprod_r.tprod_eq],
    by rw [HFunc_def, hFunc_def, hprod_r.tprod_eq, hprod_c.tprod_eq]⟩

/-- Specialization $H_q(1, x) = h_q(x)$ for real $|x| < q$. -/
theorem HFunc_one_ofReal (Fq : Type*) [Field Fq] [Fintype Fq]
    {x : ℝ} (hx : |x| < (Fintype.card Fq : ℝ)) : HFunc Fq 1 (x : ℂ) = (hFunc Fq x : ℂ) :=
  (hFunc_eq_exp_re Fq hx).2

/-- $H_q(0, z) = 1$ for every $z \in \mathbb{C}$. -/
@[simp]
theorem HFunc_zero_left (Fq : Type*) [Field Fq] [Fintype Fq] (z : ℂ) : HFunc Fq 0 z = 1 := by
  rw [HFunc_def, show (fun P : MonicIrreducible Fq ↦ hFactor Fq P 0 z) = fun _ ↦ 1 from
    funext fun P ↦ by
      rw [hFactor_def, zero_div, zero_pow (Nat.pos_iff_ne_zero.mp P.one_le_natDegree)]; simp]
  exact tprod_one

/-- $H_q(u, 1) = 1$ for $|u| < \sqrt{q}$. -/
theorem HFunc_one_right (Fq : Type*) [Field Fq] [Fintype Fq]
    {u : ℂ} (hu : ‖u‖ < Real.sqrt (Fintype.card Fq)) : HFunc Fq u 1 = 1 := by
  have hp : (u, (1 : ℂ)) ∈ domainB Fq :=
    mem_domainB_iff.mpr ⟨hu, by rw [mul_one]; exact hu.trans (sqrt_card_fq_lt_card_fq Fq)⟩
  rw [HFunc_eq_exp_logHFunc hp, logHFunc_def]; simp [logHFactor_def]

/-! ### Section 2: Lemma 2.2 — Generating function identities on $A$ -/

private lemma genBinom_eq_ring_choose (n : ℕ) (z : ℂ) :
    genBinom n z = Ring.choose (z + (n : ℂ) - 1) n := by
  rw [← Ring.multichoose_eq, genBinom_def]
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer z n
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at h
  exact (div_eq_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))).mpr (by rw [mul_comm, h])

/-- The generalized binomial series $\sum_{n \ge 0} \binom{n + z - 1}{n} u^n = (1 - u)^{-z}$
for $|u| < 1$. -/
theorem hasSum_genBinom_mul_pow {u : ℂ} (hu : ‖u‖ < 1) (z : ℂ) :
    HasSum (fun n : ℕ ↦ genBinom n z * u ^ n) (Complex.exp (-z * Complex.log (1 - u))) := by
  have hsum := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero z).hasSum
    (by rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]; exact ENNReal.ofReal_lt_one.mpr hu)
  have hne : (1 - u : ℂ) ≠ 0 := fun h0 ↦ by simp [← sub_eq_zero.mp h0] at hu
  rw [zero_add, show 1 / (1 - u) ^ z = Complex.exp (-z * Complex.log (1 - u)) by
    rw [Complex.cpow_def_of_ne_zero hne, one_div, ← Complex.exp_neg]; congr 1; ring] at hsum
  exact hsum.congr_fun fun n ↦ by
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, genBinom_eq_ring_choose]

private lemma sum_perm_z_pow_totalCycleCount (n : ℕ) (z : ℂ) :
    ∑ σ : Equiv.Perm (Fin n), z ^ TauCeti.orbitCount σ = (ascPochhammer ℂ n).eval z := by
  induction n with
  | zero =>
    rw [show (Finset.univ : Finset (Equiv.Perm (Fin 0))) = {1} by
        ext σ; simp [Subsingleton.elim σ 1],
      Finset.sum_singleton, TauCeti.orbitCount_one, Nat.card_eq_fintype_card, Fintype.card_fin,
      pow_zero, ascPochhammer_zero, eval_one]
  | succ m ih =>
    rw [ascPochhammer_succ_eval, ← ih, ← Equiv.sum_comp Equiv.Perm.decomposeFin.symm,
      Fintype.sum_prod_type_right, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    set τ : Equiv.Perm (Fin (m + 1)) := Equiv.Perm.decomposeFin.symm (0, e)
    have hτ0 : τ 0 = 0 := Equiv.Perm.decomposeFin_symm_apply_zero 0 e
    have hτs : ∀ x : Fin m, τ x.succ = (e x).succ := fun x ↦ by
      simp [τ, Equiv.Perm.decomposeFin_symm_apply_succ]
    have hdecomp : ∀ p : Fin (m + 1),
        Equiv.Perm.decomposeFin.symm (p, e) = Equiv.swap 0 p * τ := fun p ↦ by
      ext x; exact Fin.cases (by simp [hτ0]) (fun _ ↦ by
        simp [Equiv.Perm.decomposeFin_symm_apply_succ, hτs]) x
    have hτ_cnt : TauCeti.orbitCount τ = TauCeti.orbitCount e + 1 :=
      (TauCeti.orbitCount_add_one_eq_of_semiconj (f := Fin.succ) (p := (0 : Fin (m + 1)))
        (Fin.succ_injective m) (fun x ↦ Fin.succ_ne_zero x)
        (fun y hy ↦ ⟨y.pred hy, Fin.succ_pred y hy⟩) (fun x ↦ (hτs x).symm)).symm
    have hcnt_p : ∀ p : Fin (m + 1),
        z ^ TauCeti.orbitCount (Equiv.Perm.decomposeFin.symm (p, e)) =
          if p = 0 then z ^ (TauCeti.orbitCount e + 1) else z ^ TauCeti.orbitCount e := fun p ↦ by
      rw [hdecomp p]; by_cases hp : p = 0
      · subst hp; rw [Equiv.swap_self, show Equiv.refl _ = (1 : Equiv.Perm (Fin (m + 1))) from rfl,
          one_mul, hτ_cnt]; simp
      · simp only [hp, ↓reduceIte]; have horb := TauCeti.orbitCount_mul_swap_add_one hτ0 hp
        rw [TauCeti.orbitCount_mul_comm, hτ_cnt, Equiv.swap_comm] at horb; congr 1; omega
    simp_rw [hcnt_p, Finset.sum_ite, Finset.sum_const]
    have h1 : (Finset.univ.filter fun p : Fin (m + 1) ↦ p = 0).card = 1 := by
      rw [Finset.filter_eq' _ 0]; simp
    have h2 : (Finset.univ.filter fun p : Fin (m + 1) ↦ ¬ p = 0).card = m := by
      have hp := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun p : Fin (m + 1) ↦ p = 0)
      rw [h1, Finset.card_univ, Fintype.card_fin] at hp; omega
    rw [h1, h2, one_nsmul, nsmul_eq_mul, pow_succ]; ring

private lemma sum_probPermCycleCount_mul_pow (n : ℕ) (z : ℂ) :
    ∑ k ∈ Finset.range (n + 1), (probPermCycleCount n k : ℂ) * z ^ k = genBinom n z := by
  simp_rw [probPermCycleCount_eq_card_div_factorial, Complex.ofReal_div,
    Complex.ofReal_natCast, div_mul_eq_mul_div, ← Finset.sum_div, genBinom_def]
  congr 1; rw [← sum_perm_z_pow_totalCycleCount n z,
    ← Finset.sum_fiberwise_of_maps_to (fun σ (_ : σ ∈ Finset.univ) ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (by simpa [Nat.card_eq_fintype_card, Fintype.card_fin] using
        σ.orbitCount_le_card)))]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Finset.sum_congr rfl (fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]),
      Finset.sum_const, nsmul_eq_mul]

private lemma probPermCycleCount_eq_zero_of_gt {n k : ℕ} (hgt : n < k) :
    probPermCycleCount n k = 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [probPermCycleCount_eq_card_div_factorial, Finset.filter_eq_empty_iff.mpr fun σ _ heq ↦ by
      rw [Subsingleton.elim σ 1, TauCeti.orbitCount_one, Nat.card_eq_fintype_card,
        Fintype.card_fin] at heq; omega]
    simp
  · exact probPermCycleCount_eq_zero_of_not_mem_Icc (Nat.pos_of_ne_zero hn)
      (by simp [Finset.mem_Icc]; omega)

private lemma probPolyPrimeFactors_eq_zero_of_gt (Fq : Type*) [Field Fq] [Fintype Fq]
    {n k : ℕ} (hgt : n < k) : probPolyPrimeFactors Fq n k = 0 := by
  classical
  rcases eq_or_ne n 0 with rfl | hn
  · rw [probPolyPrimeFactors_eq_card_div_pow, monicOfDegree_zero,
      Finset.filter_eq_empty_iff.mpr fun f hf ↦ by
        rw [Finset.mem_singleton.mp hf, omegaPoly_one]; omega]; simp
  · exact probPolyPrimeFactors_eq_zero_of_not_mem_Icc (Nat.pos_of_ne_zero hn)
      (by simp [Finset.mem_Icc]; omega)

/-- Lemma 2.2 (permutations): $F(u, z) = (1 - u)^{-z}$ for $(u, z) \in A$. -/
theorem permGenFun_eq_one_sub_cpow {p : ℂ × ℂ} (hp : p ∈ domainA) :
    permGenFun p.1 p.2 = Complex.exp (-p.2 * Complex.log (1 - p.1)) := by
  rw [mem_domainA_iff] at hp; rw [permGenFun_def]
  simp_rw [show ∀ n : ℕ, (∑' k : ℕ, (probPermCycleCount n k : ℂ) * p.1 ^ n * p.2 ^ k) =
      genBinom n p.2 * p.1 ^ n from fun n ↦ by
    rw [tsum_eq_sum (s := Finset.range (n + 1)) (fun k hk ↦ by
      simp [probPermCycleCount_eq_zero_of_gt (by simpa [Finset.mem_range] using hk)]),
      ← sum_probPermCycleCount_mul_pow, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  exact (hasSum_genBinom_mul_pow hp.1 p.2).tsum_eq

private lemma normalizedFactors_prod_monicIrr {Fq : Type*} [Field Fq] [DecidableEq Fq]
    (S : Finset (MonicIrreducible Fq)) (e : MonicIrreducible Fq → ℕ) :
    UniqueFactorizationMonoid.normalizedFactors (∏ P ∈ S, P.1 ^ e P) =
      ∑ P ∈ S, e P • ({P.1} : Multiset Fq[X]) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert Q s hQs ih =>
    rw [Finset.prod_insert hQs, Finset.sum_insert hQs,
      UniqueFactorizationMonoid.normalizedFactors_mul (pow_ne_zero _ Q.2.1.ne_zero)
        (Finset.prod_ne_zero_iff.mpr fun P _ ↦ pow_ne_zero _ P.2.1.ne_zero), ih,
      UniqueFactorizationMonoid.normalizedFactors_pow,
      UniqueFactorizationMonoid.normalizedFactors_irreducible Q.2.2, Q.2.1.normalize_eq_self]

private lemma summable_neg_log_one_sub_monicIrr (Fq : Type*) [Field Fq] [Fintype Fq]
    {u z : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hz0 : 0 < z) (hz1 : z ≤ 1) :
    Summable (fun P : MonicIrreducible Fq ↦
      -Real.log (1 - z * (u / (Fintype.card Fq : ℝ)) ^ P.1.natDegree)) ∧
    HasProd (fun P : MonicIrreducible Fq ↦
      (1 - z * (u / (Fintype.card Fq : ℝ)) ^ P.1.natDegree)⁻¹)
      (Real.exp (∑' P : MonicIrreducible Fq,
        -Real.log (1 - z * (u / (Fintype.card Fq : ℝ)) ^ P.1.natDegree))) := by
  have hq := card_fq_pos Fq; set q : ℝ := (Fintype.card Fq : ℝ)
  set w : MonicIrreducible Fq → ℝ := fun P ↦ z * (u / q) ^ P.1.natDegree
  have huq1 : u / q < 1 := (div_lt_one hq).mpr (hu1.trans (by linarith [card_fq_ge_two Fq]))
  have hw0 : ∀ P, 0 < w P := fun P ↦ mul_pos hz0 (pow_pos (div_pos hu0 hq) _)
  have hw_le : ∀ P, w P ≤ (u / q) ^ P.1.natDegree := fun P ↦
    mul_le_of_le_one_left (pow_nonneg (div_nonneg hu0.le hq.le) _) hz1
  have hw_lt1 : ∀ P, w P < 1 := fun P ↦ (hw_le P).trans_lt
    (pow_lt_one₀ (div_nonneg hu0.le hq.le) huq1 (Nat.pos_iff_ne_zero.mp P.one_le_natDegree))
  have hsum : Summable (fun P : MonicIrreducible Fq ↦ -Real.log (1 - w P)) :=
    Summable.of_nonneg_of_le (fun P ↦ neg_nonneg.mpr (Real.log_nonpos (by linarith [hw_lt1 P])
      (by linarith [hw0 P]))) (fun P ↦ by
        have hpos : 0 < 1 - w P := by linarith [hw_lt1 P]
        have hle := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos); rw [Real.log_inv] at hle
        have h1 : (1 - w P)⁻¹ - 1 = (1 - w P)⁻¹ * w P := by field_simp; ring
        have h2 : w P ≤ u / q := (hw_le P).trans (pow_le_of_le_one (div_nonneg hu0.le hq.le)
          huq1.le (Nat.pos_iff_ne_zero.mp P.one_le_natDegree))
        exact (by linarith : -Real.log (1 - w P) ≤ (1 - w P)⁻¹ * w P).trans
          (mul_le_mul (inv_anti₀ (by linarith) (by linarith)) (hw_le P) (hw0 P).le
            (inv_nonneg.mpr (by linarith))))
      ((summable_pow_div_card_monicIrreducible Fq hu0.le hu1).mul_left (1 - u / q)⁻¹)
  exact ⟨hsum, hsum.hasSum.rexp.congr_fun fun P ↦ by
    change (1 - w P)⁻¹ = Real.exp (-Real.log (1 - w P))
    rw [Real.exp_neg, Real.exp_log (by linarith [hw_lt1 P])]⟩

/-- Unified real Euler product identity for monic polynomials over $\mathbb{F}_q$. -/
private lemma eulerProduct_real_poly (Fq : Type*) [Field Fq] [Fintype Fq]
    {u z : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hz0 : 0 < z) (hz1 : z ≤ 1) :
    ∑' n : ℕ, (∑ k ∈ Finset.range (n + 1), probPolyPrimeFactors Fq n k * z ^ k) * u ^ n =
      ∏' P : MonicIrreducible Fq,
        (1 - z * (u / (Fintype.card Fq : ℝ)) ^ P.1.natDegree)⁻¹ := by
  classical
  have hq := card_fq_pos Fq; set q : ℝ := (Fintype.card Fq : ℝ)
  set a : ℕ → ℝ := fun n ↦ (∑ k ∈ Finset.range (n + 1), probPolyPrimeFactors Fq n k * z ^ k) * u ^ n
  have ha_poly : ∀ n : ℕ,
      a n = ∑ f ∈ monicOfDegree Fq n, (u / q) ^ f.natDegree * z ^ omegaPoly f := fun n ↦ by
    rw [← Finset.sum_fiberwise_of_maps_to (fun f hf ↦ by
      rw [mem_monicOfDegree_iff] at hf
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hf.2 ▸ omegaPoly_le_natDegree hf.1)))]
    dsimp only [a]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hf_eq : ∑ f ∈ (monicOfDegree Fq n).filter (fun f ↦ omegaPoly f = k),
        (u / q) ^ f.natDegree * z ^ omegaPoly f =
        ∑ _f ∈ (monicOfDegree Fq n).filter (fun f ↦ omegaPoly f = k), (u / q) ^ n * z ^ k :=
      Finset.sum_congr rfl fun f hf ↦ by
        rw [Finset.mem_filter, mem_monicOfDegree_iff] at hf; rw [hf.1.2, hf.2]
    rw [hf_eq, probPolyPrimeFactors_eq_card_div_pow, Finset.sum_const, nsmul_eq_mul, div_pow]; ring
  have ha_nonneg : ∀ n, 0 ≤ a n := fun n ↦ ha_poly n ▸ Finset.sum_nonneg fun _ _ ↦ by positivity
  have ha_sum : Summable a := Summable.of_nonneg_of_le ha_nonneg (fun n ↦ by
    rw [ha_poly n]
    refine (Finset.sum_le_sum (g := fun _ ↦ (u / q) ^ n) fun f hf ↦ ?_).trans_eq (by
      rw [Finset.sum_const, card_monicOfDegree, nsmul_eq_mul, Nat.cast_pow, div_pow]
      exact mul_div_cancel₀ _ (pow_ne_zero n hq.ne'))
    rw [(mem_monicOfDegree_iff.mp hf).2]
    exact mul_le_of_le_one_right (pow_nonneg (div_nonneg hu0.le hq.le) _) (pow_le_one₀ hz0.le hz1))
    (summable_geometric_of_lt_one hu0.le hu1)
  set w : MonicIrreducible Fq → ℝ := fun P ↦ z * (u / q) ^ P.1.natDegree
  have hw0 : ∀ P, 0 < w P := fun P ↦ mul_pos hz0 (pow_pos (div_pos hu0 hq) _)
  have hw_lt1 : ∀ P, w P < 1 := fun P ↦
    (mul_le_of_le_one_left (pow_nonneg (div_nonneg hu0.le hq.le) _) hz1).trans_lt
      (pow_lt_one₀ (div_nonneg hu0.le hq.le)
        ((div_lt_one hq).mpr (hu1.trans (by linarith [card_fq_ge_two Fq])))
        (Nat.pos_iff_ne_zero.mp P.one_le_natDegree))
  obtain ⟨hlog_sum, hprod_pos⟩ := summable_neg_log_one_sub_monicIrr Fq hu0 hu1 hz0 hz1
  let Φ : ∀ (N M : ℕ), (monicIrrLe Fq N → Fin (M + 1)) → Fq[X] :=
    fun N M e ↦ ∏ P ∈ (monicIrrLe Fq N).attach, P.1.1 ^ (e P : ℕ)
  have hmon : ∀ N M e, (Φ N M e).Monic :=
    fun _ _ _ ↦ monic_prod_of_monic _ _ fun P _ ↦ P.1.2.1.pow _
  have hnf : ∀ N M e, UniqueFactorizationMonoid.normalizedFactors (Φ N M e) =
      ∑ P ∈ (monicIrrLe Fq N).attach, (e P : ℕ) • ({P.1.1} : Multiset Fq[X]) := fun N M e ↦ by
    let S := monicIrrLe Fq N
    rw [show Φ N M e = ∏ P ∈ S, P.1 ^ (if hP : P ∈ S then (e ⟨P, hP⟩ : ℕ) else 0) by
      dsimp only [Φ, S]; rw [← Finset.prod_attach (s := monicIrrLe Fq N)]
      exact Finset.prod_congr rfl fun P _ ↦ by simp [P.2],
      normalizedFactors_prod_monicIrr, ← Finset.sum_attach (s := S)]
    exact Finset.sum_congr rfl fun P _ ↦ by simp [P.2]
  have hdeg : ∀ N M e, (Φ N M e).natDegree =
      ∑ P ∈ (monicIrrLe Fq N).attach, (e P : ℕ) * P.1.1.natDegree := fun N M e ↦ by
    dsimp only [Φ]; rw [Polynomial.natDegree_prod_of_monic _ _ (fun P _ ↦ P.1.2.1.pow _)]
    exact Finset.sum_congr rfl fun _ _ ↦ Polynomial.natDegree_pow _ _
  have hexp : ∀ N M : ℕ, (∏ P ∈ monicIrrLe Fq N, ∑ m ∈ Finset.range (M + 1), (w P) ^ m) =
      ∑ f ∈ Finset.univ.image (Φ N M), (u / q) ^ f.natDegree * z ^ omegaPoly f := fun N M ↦ by
    set S := monicIrrLe Fq N
    have hinj : Function.Injective (Φ N M) := fun e₁ e₂ hEq ↦ funext fun P ↦ Fin.ext <| by
      have hc := congrArg (fun p ↦ (UniqueFactorizationMonoid.normalizedFactors p).count P.1.1) hEq
      simp only [hnf, Multiset.count_sum', Multiset.count_nsmul, Multiset.count_singleton] at hc
      have hev : ∀ e : S → Fin (M + 1),
          ∑ Q ∈ S.attach, (e Q : ℕ) * (if P.1.1 = Q.1.1 then 1 else 0) = (e P : ℕ) := fun e ↦ by
        rw [Finset.sum_eq_single P (fun Q _ hQP ↦ by
          simp [show P.1.1 ≠ Q.1.1 from fun h ↦ hQP (Subtype.ext (Subtype.ext h.symm))])
          (fun h ↦ absurd (Finset.mem_attach _ _) h)]; simp
      rwa [hev e₁, hev e₂] at hc
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h),
      show (∏ P ∈ S, ∑ m ∈ Finset.range (M + 1), (w P) ^ m) =
        ∏ P : S, ∑ m : Fin (M + 1), (w P.1) ^ (m : ℕ) by
          rw [← Finset.prod_attach (s := S)]
          exact Finset.prod_congr rfl fun _ _ ↦ (Fin.sum_univ_eq_sum_range _ (M + 1)).symm,
      Fintype.prod_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have homega : omegaPoly (Φ N M e) = ∑ P ∈ S.attach, (e P : ℕ) := by
      rw [omegaPoly_def]; change (UniqueFactorizationMonoid.normalizedFactors (Φ N M e)).card = _
      rw [hnf, Multiset.card_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
    rw [hdeg, homega, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun P _ ↦ by
      dsimp only [w]; rw [mul_pow, ← pow_mul, mul_comm P.1.1.natDegree, mul_comm]
  have hsum_biU : ∀ K : ℕ, ∑ n ∈ Finset.range (K + 1), a n =
      ∑ f ∈ (Finset.range (K + 1)).biUnion (monicOfDegree Fq),
        (u / q) ^ f.natDegree * z ^ omegaPoly f := fun K ↦ by
    rw [Finset.sum_biUnion fun _ _ _ _ hne ↦ by
      simp only [Function.onFun, Finset.disjoint_left, mem_monicOfDegree_iff]
      rintro f ⟨-, h1⟩ ⟨-, h2⟩; exact hne (h1.symm.trans h2)]
    exact Finset.sum_congr rfl fun n _ ↦ ha_poly n
  refine le_antisymm ?_ ?_
  · refine le_of_tendsto ((ha_sum.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1))
      (Eventually.of_forall fun N ↦ ?_)
    set S := monicIrrLe Fq N
    have hsub : (Finset.range (N + 1)).biUnion (monicOfDegree Fq) ⊆ Finset.univ.image (Φ N N) := by
      intro f hf; rcases Finset.mem_biUnion.mp hf with ⟨n, hn, hfn⟩
      rw [Finset.mem_range] at hn; rw [mem_monicOfDegree_iff] at hfn
      let e0 : S → Fin (N + 1) := fun P ↦
        ⟨(UniqueFactorizationMonoid.normalizedFactors f).count P.1.1, by
          have := Multiset.count_le_card P.1.1 (UniqueFactorizationMonoid.normalizedFactors f)
          have : (UniqueFactorizationMonoid.normalizedFactors f).card ≤ f.natDegree := by
            simpa [omegaPoly_def] using omegaPoly_le_natDegree hfn.1
          omega⟩
      refine Finset.mem_image.mpr ⟨e0, Finset.mem_univ _, Polynomial.eq_of_monic_of_associated
        (hmon N N e0) hfn.1 ?_⟩
      have hnf_eq : UniqueFactorizationMonoid.normalizedFactors (Φ N N e0) =
          UniqueFactorizationMonoid.normalizedFactors f := by
        rw [hnf]; ext Q; rw [Multiset.count_sum']
        by_cases hQ : Q ∈ UniqueFactorizationMonoid.normalizedFactors f
        · obtain ⟨hQirr, hQmon, hQdvd⟩ := (Polynomial.mem_normalizedFactors_iff hfn.1.ne_zero).mp hQ
          let Q' : MonicIrreducible Fq := ⟨Q, hQmon, hQirr⟩
          have hQ'mem : Q' ∈ S := mem_monicIrrLe_iff.mpr
            (by have := Polynomial.natDegree_le_of_dvd hQdvd hfn.1.ne_zero; dsimp [Q']; omega)
          rw [Finset.sum_eq_single ⟨Q', hQ'mem⟩ (fun P _ hPQ ↦ by
            simp [show Q ≠ P.1.1 from fun h ↦ hPQ (Subtype.ext (Subtype.ext h.symm))])
            (fun h ↦ absurd (Finset.mem_attach _ _) h)]; simp [e0, Q']
        · rw [Multiset.count_eq_zero.mpr hQ]; refine Finset.sum_eq_zero fun P _ ↦ ?_
          by_cases hQP : Q = P.1.1
          · subst hQP; simp [e0, Multiset.count_eq_zero.mpr hQ]
          · simp [hQP]
      exact (hnf_eq ▸ UniqueFactorizationMonoid.prod_normalizedFactors
        (hmon N N e0).ne_zero).symm.trans
        (UniqueFactorizationMonoid.prod_normalizedFactors hfn.1.ne_zero)
    have hle1 : ∑ n ∈ Finset.range (N + 1), a n ≤
        ∏ P ∈ S, ∑ m ∈ Finset.range (N + 1), (w P) ^ m := by
      rw [hsum_biU N, hexp N N]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    refine (hle1.trans (Finset.prod_le_prod₀
      (fun P _ ↦ Finset.sum_nonneg fun _ _ ↦ pow_nonneg (hw0 P).le _) fun P _ ↦ by
        have hg := hasSum_geometric_of_lt_one (hw0 P).le (hw_lt1 P)
        exact (hg.summable.sum_le_tsum _
          fun _ _ ↦ pow_nonneg (hw0 P).le _).trans_eq hg.tsum_eq)).trans ?_
    rw [hprod_pos.tprod_eq, show ∏ P ∈ S, (1 - w P)⁻¹ = Real.exp (∑ P ∈ S, -Real.log (1 - w P)) by
      rw [Real.exp_sum]; exact Finset.prod_congr rfl fun P _ ↦ by
        rw [Real.exp_neg, Real.exp_log (by linarith [hw_lt1 P])]]
    exact Real.exp_le_exp.mpr (hlog_sum.sum_le_tsum S fun P _ ↦
      neg_nonneg.mpr (Real.log_nonpos (by linarith [hw_lt1 P]) (by linarith [hw0 P])))
  · refine le_of_tendsto
      (by rw [hprod_pos.tprod_eq]; exact hprod_pos.comp (tendsto_monicIrrLe_atTop Fq))
      (Eventually.of_forall fun N ↦ ?_)
    refine le_of_tendsto (show Tendsto
        (fun M : ℕ ↦ ∏ P ∈ monicIrrLe Fq N, ∑ m ∈ Finset.range (M + 1), (w P) ^ m) atTop
        (𝓝 (∏ P ∈ monicIrrLe Fq N, (1 - w P)⁻¹)) by
      induction (monicIrrLe Fq N) using Finset.induction_on with
      | empty => simp
      | insert Q s hQs ih =>
        simp_rw [Finset.prod_insert hQs]
        exact (((hasSum_geometric_of_lt_one (hw0 Q).le (hw_lt1 Q)).tendsto_sum_nat).comp
          (tendsto_add_atTop_nat 1)).mul ih) (Eventually.of_forall fun M ↦ ?_)
    set D : ℕ := M * ∑ P ∈ (monicIrrLe Fq N).attach, P.1.1.natDegree
    have hsub_D :
        Finset.univ.image (Φ N M) ⊆ (Finset.range (D + 1)).biUnion (monicOfDegree Fq) := by
      intro f hf; rcases Finset.mem_image.mp hf with ⟨e, -, rfl⟩
      refine Finset.mem_biUnion.mpr ⟨(Φ N M e).natDegree, Finset.mem_range.mpr ?_,
        mem_monicOfDegree_iff.mpr ⟨hmon N M e, rfl⟩⟩
      rw [hdeg N M e, Nat.lt_succ_iff]; dsimp only [D]; rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun P _ ↦ Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp (e P).isLt)
    have hle1 : ∑ f ∈ Finset.univ.image (Φ N M), (u / q) ^ f.natDegree * z ^ omegaPoly f ≤
        ∑ n ∈ Finset.range (D + 1), a n := by
      rw [hsum_biU D]; exact Finset.sum_le_sum_of_subset_of_nonneg hsub_D fun _ _ _ ↦ by positivity
    exact (hexp N M ▸ hle1).trans (ha_sum.sum_le_tsum _ fun _ _ ↦ ha_nonneg _)

private lemma polyGenFun_eq_tsum_range (Fq : Type*) [Field Fq] [Fintype Fq] (u z : ℂ) :
    polyGenFun Fq u z =
      ∑' n : ℕ, (∑ k ∈ Finset.range (n + 1),
        (probPolyPrimeFactors Fq n k : ℂ) * z ^ k) * u ^ n := by
  rw [polyGenFun_def]; refine tsum_congr fun n ↦ ?_
  rw [tsum_eq_sum (s := Finset.range (n + 1)) (fun k hk ↦ by
    simp [probPolyPrimeFactors_eq_zero_of_gt Fq (by simpa [Finset.mem_range] using hk)]),
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_probPolyPrimeFactors_range (Fq : Type*) [Field Fq] [Fintype Fq] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), probPolyPrimeFactors Fq n k = 1 := by
  classical
  simp_rw [probPolyPrimeFactors_eq_card_div_pow, ← Finset.sum_div]
  rw [div_eq_one_iff_eq (pow_ne_zero n (card_fq_pos Fq).ne'), ← Nat.cast_sum,
    show (∑ k ∈ Finset.range (n + 1), ((monicOfDegree Fq n).filter fun f ↦ omegaPoly f = k).card) =
        (monicOfDegree Fq n).card by
      simpa [Finset.sum_const, smul_eq_mul] using
        Finset.sum_fiberwise_of_maps_to (s := monicOfDegree Fq n) (t := Finset.range (n + 1))
          (g := omegaPoly) (fun f hf ↦ by
            rw [mem_monicOfDegree_iff] at hf
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hf.2 ▸ omegaPoly_le_natDegree hf.1)))
          (fun _ ↦ (1 : ℕ)),
    card_monicOfDegree, Nat.cast_pow]

private lemma frequently_real_pos_nhdsWithin :
    ∃ᶠ w in 𝓝[≠] ((1 / 2 : ℝ) : ℂ), ∃ x : ℝ, (0 < x ∧ x < 1) ∧ w = (x : ℂ) := by
  rw [Filter.frequently_iff]; intro U hU
  rcases mem_nhdsWithin.mp hU with ⟨V, hVopen, hVmem, hVU⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hVopen ((1 / 2 : ℝ) : ℂ) hVmem
  let d : ℝ := min (r / 2) (1 / 4); have hd0 : 0 < d := lt_min (by linarith) (by norm_num)
  have hmem : ((1 / 2 + d : ℝ) : ℂ) ∈ ball ((1 / 2 : ℝ) : ℂ) r := by
    rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      show (1 / 2 + d) - 1 / 2 = d by ring, abs_of_pos hd0]; linarith [min_le_left (r / 2) (1 / 4)]
  exact ⟨_, hVU ⟨hball hmem, fun h ↦ by have := Complex.ofReal_injective h; linarith⟩,
    1 / 2 + d, ⟨by linarith, by linarith [min_le_right (r / 2) (1 / 4)]⟩, rfl⟩

private lemma norm_polyGenFun_coeff_le_one (Fq : Type*) [Field Fq] [Fintype Fq]
    (n : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖∑ k ∈ Finset.range (n + 1), (probPolyPrimeFactors Fq n k : ℂ) * z ^ k‖ ≤ 1 :=
  ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (probPolyPrimeFactors_nonneg _ _ _), norm_pow]
    exact mul_le_of_le_one_right (probPolyPrimeFactors_nonneg _ _ _)
      (pow_le_one₀ (norm_nonneg _) hz.le))).trans_eq (sum_probPolyPrimeFactors_range Fq n)

private lemma hasFPowerSeriesOnBall_polyGenFun (Fq : Type*) [Field Fq] [Fintype Fq]
    {z : ℂ} (hz : ‖z‖ < 1) :
    HasFPowerSeriesOnBall (fun u ↦ polyGenFun Fq u z)
      (FormalMultilinearSeries.ofScalars ℂ fun m ↦
        ∑ k ∈ Finset.range (m + 1), (probPolyPrimeFactors Fq m k : ℂ) * z ^ k) 0 1 := by
  refine ⟨FormalMultilinearSeries.le_radius_of_bound _ 1 fun m ↦ by
    rw [FormalMultilinearSeries.ofScalars_norm]; simpa using norm_polyGenFun_coeff_le_one Fq m hz,
    zero_lt_one, fun {y} hy ↦ ?_⟩
  have hy1 : ‖y‖ < 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm] at hy; exact ENNReal.ofReal_lt_one.mp hy
  rw [zero_add, polyGenFun_eq_tsum_range]
  exact (Summable.of_norm_bounded (g := fun m ↦ ‖y‖ ^ m)
    (summable_geometric_of_lt_one (norm_nonneg y) hy1) fun m ↦ by
      rw [norm_mul, norm_pow]
      exact (mul_le_mul_of_nonneg_right (norm_polyGenFun_coeff_le_one Fq m hz)
        (pow_nonneg (norm_nonneg y) m)).trans (by simp)).hasSum.congr_fun fun m ↦ by
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

private lemma analyticOnNhd_polyGenFun_right (Fq : Type*) [Field Fq] [Fintype Fq]
    {u : ℂ} (hu : ‖u‖ < 1) : AnalyticOnNhd ℂ (fun z ↦ polyGenFun Fq u z) (ball (0 : ℂ) 1) :=
  DifferentiableOn.analyticOnNhd (((tendstoUniformlyOn_tsum_nat
    (summable_geometric_of_lt_one (norm_nonneg u) hu) fun n z hz ↦ by
      rw [norm_mul, norm_pow]
      exact (mul_le_mul_of_nonneg_right
        (norm_polyGenFun_coeff_le_one Fq n (mem_ball_zero_iff.mp hz))
        (pow_nonneg (norm_nonneg u) n)).trans (by simp)).congr_right
    fun z _ ↦ (polyGenFun_eq_tsum_range Fq u z).symm).differentiableOn
    (Eventually.of_forall fun N ↦ DifferentiableOn.fun_sum fun _ _ ↦
      (DifferentiableOn.fun_sum fun _ _ ↦ by fun_prop).mul_const _) isOpen_ball) isOpen_ball

/-- Lemma 2.2 (polynomials): $F_q(u, z) = (1 - u)^{-z} H_q(u, z)$ for $(u, z) \in A$. -/
theorem polyGenFun_eq_one_sub_cpow_mul_HFunc {Fq : Type*} [Field Fq] [Fintype Fq]
    {p : ℂ × ℂ} (hp : p ∈ domainA) :
    polyGenFun Fq p.1 p.2 = Complex.exp (-p.2 * Complex.log (1 - p.1)) * HFunc Fq p.1 p.2 := by
  have hq := card_fq_pos Fq; set q : ℝ := (Fintype.card Fq : ℝ)
  have hreal : ∀ u z : ℝ, 0 < u → u < 1 → 0 < z → z < 1 →
      polyGenFun Fq (u : ℂ) (z : ℂ) =
        Complex.exp (-(z : ℂ) * Complex.log (1 - (u : ℂ))) * HFunc Fq (u : ℂ) (z : ℂ) := by
    intro u z hu0 hu1 hz0 hz1
    have hE1 := eulerProduct_real_poly Fq hu0 hu1 zero_lt_one le_rfl
    have hEz := eulerProduct_real_poly Fq hu0 hu1 hz0 hz1.le
    rw [show ∑' n : ℕ, (∑ k ∈ Finset.range (n + 1), probPolyPrimeFactors Fq n k * (1 : ℝ) ^ k) *
        u ^ n = (1 - u)⁻¹ by
      simp_rw [one_pow, mul_one, sum_probPolyPrimeFactors_range, one_mul]
      exact (hasSum_geometric_of_lt_one hu0.le hu1).tsum_eq] at hE1
    have hpB : ((u : ℂ), (z : ℂ)) ∈ domainB Fq := mem_domainB_iff.mpr
      ⟨by simpa [Complex.norm_real, abs_of_pos hu0] using hu1.trans (one_lt_sqrt_card_fq Fq),
       by simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0, abs_of_pos hz0]
          nlinarith [card_fq_ge_two Fq]⟩
    have huq_lt : ∀ P : MonicIrreducible Fq, (u / q) ^ P.1.natDegree < 1 := fun P ↦
      pow_lt_one₀ (div_nonneg hu0.le hq.le)
        ((div_lt_one hq).mpr (hu1.trans (by linarith [card_fq_ge_two Fq])))
        (Nat.pos_iff_ne_zero.mp P.one_le_natDegree)
    have hzuq_lt : ∀ P : MonicIrreducible Fq, z * (u / q) ^ P.1.natDegree < 1 := fun P ↦
      (mul_le_of_le_one_left (pow_nonneg (div_nonneg hu0.le hq.le) _) hz1.le).trans_lt (huq_lt P)
    have hreal_logP : ∀ P : MonicIrreducible Fq, logHFactor Fq P (u : ℂ) (z : ℂ) =
        ((z * Real.log (1 - (u / q) ^ P.1.natDegree) -
          Real.log (1 - z * (u / q) ^ P.1.natDegree) : ℝ) : ℂ) := fun P ↦ by
      rw [logHFactor_def, show 1 - ((u : ℂ) / (Fintype.card Fq : ℂ)) ^ P.1.natDegree =
          ((1 - (u / q) ^ P.1.natDegree : ℝ) : ℂ) by push_cast [q]; rfl,
        show 1 - (z : ℂ) * ((u : ℂ) / (Fintype.card Fq : ℂ)) ^ P.1.natDegree =
          ((1 - z * (u / q) ^ P.1.natDegree : ℝ) : ℂ) by push_cast [q]; rfl,
        ← Complex.ofReal_log (by linarith [huq_lt P]),
        ← Complex.ofReal_log (by linarith [hzuq_lt P])]; push_cast; rfl
    obtain ⟨hsum_log1, hprod1⟩ := summable_neg_log_one_sub_monicIrr Fq hu0 hu1 zero_lt_one le_rfl
    have hlog1_eq : (∑' P : MonicIrreducible Fq, -Real.log (1 - (u / q) ^ P.1.natDegree)) =
        -Real.log (1 - u) := Real.exp_injective (by
      have h1 := hprod1.tprod_eq; simp only [one_mul] at h1 hE1
      rw [← h1, Real.exp_neg, Real.exp_log (by linarith)]; exact hE1.symm)
    have hsum_logz :
        HasSum (fun P : MonicIrreducible Fq ↦ -Real.log (1 - z * (u / q) ^ P.1.natDegree))
          (-z * Real.log (1 - u) + (logHFunc Fq (u : ℂ) (z : ℂ)).re) := by
      have hre : HasSum (fun P : MonicIrreducible Fq ↦
          z * Real.log (1 - (u / q) ^ P.1.natDegree) -
            Real.log (1 - z * (u / q) ^ P.1.natDegree)) (logHFunc Fq (u : ℂ) (z : ℂ)).re :=
        (Complex.reCLM.hasSum (summable_norm_logHFactor hpB).of_norm.hasSum).congr_fun
          fun P ↦ by simp [hreal_logP P]
      have h1 := (hsum_log1.hasSum.mul_left z).add hre; simp only [one_mul] at h1
      rw [hlog1_eq, show z * -Real.log (1 - u) = -z * Real.log (1 - u) by ring] at h1
      exact h1.congr_fun fun _ ↦ by ring
    have hprodz : HasProd (fun P : MonicIrreducible Fq ↦ (1 - z * (u / q) ^ P.1.natDegree)⁻¹)
        (Real.exp (-z * Real.log (1 - u) + (logHFunc Fq (u : ℂ) (z : ℂ)).re)) :=
      hsum_logz.rexp.congr_fun fun P ↦ by
        change (1 - z * (u / q) ^ P.1.natDegree)⁻¹ =
          Real.exp (-Real.log (1 - z * (u / q) ^ P.1.natDegree))
        rw [Real.exp_neg, Real.exp_log (by linarith [hzuq_lt P])]
    have him_zero : (logHFunc Fq (u : ℂ) (z : ℂ)).im = 0 := by
      have h := (Complex.imCLM.hasSum (summable_norm_logHFactor hpB).of_norm.hasSum).tsum_eq
      change (∑' P : MonicIrreducible Fq, (logHFactor Fq P (u : ℂ) (z : ℂ)).im) =
        (logHFunc Fq (u : ℂ) (z : ℂ)).im at h
      rw [← h]; simp [hreal_logP]
    rw [polyGenFun_eq_tsum_range, HFunc_eq_exp_logHFunc hpB,
      show logHFunc Fq (u : ℂ) (z : ℂ) = ((logHFunc Fq (u : ℂ) (z : ℂ)).re : ℂ) from
        Complex.ext rfl (by simp [him_zero]),
      show (1 - (u : ℂ)) = ((1 - u : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log (by linarith), ← Complex.ofReal_neg, ← Complex.ofReal_mul,
      ← Complex.ofReal_exp, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Real.exp_add,
      ← hprodz.tprod_eq, ← hEz, Complex.ofReal_tsum]
    exact tsum_congr fun _ ↦ by push_cast; rfl
  have hstep1 : ∀ (u : ℝ), 0 < u → u < 1 → ∀ z : ℂ, ‖z‖ < 1 →
      polyGenFun Fq (u : ℂ) z = Complex.exp (-z * Complex.log (1 - (u : ℂ))) * HFunc Fq (u : ℂ) z :=
    fun u hu0 hu1 z hz ↦ by
      have hu1' : ‖(u : ℂ)‖ < 1 := by simpa [Complex.norm_real, abs_of_pos hu0] using hu1
      exact ((analyticOnNhd_polyGenFun_right Fq hu1').eqOn_of_preconnected_of_frequently_eq
        (((analyticOnNhd_id.neg.mul analyticOnNhd_const).cexp).mul
          ((analyticOnNhd_HFunc_right Fq).mono fun w hw ↦ mem_domainB_iff.mpr
            ⟨hu1'.trans (one_lt_sqrt_card_fq Fq), by
              change ‖(u : ℂ) * w‖ < q; rw [norm_mul]
              nlinarith [norm_nonneg (u : ℂ), norm_nonneg w, mem_ball_zero_iff.mp hw,
                card_fq_ge_two Fq]⟩))
        (convex_ball (0 : ℂ) 1).isPreconnected
        (mem_ball_zero_iff.mpr (by norm_num : ‖((1 / 2 : ℝ) : ℂ)‖ < 1))
        (frequently_real_pos_nhdsWithin.mono fun _ ⟨x, ⟨hx0, hx1⟩, hwx⟩ ↦
          hwx ▸ hreal u x hu0 hu1 hx0 hx1)) (mem_ball_zero_iff.mpr hz)
  rw [mem_domainA_iff] at hp
  have hLHS_u : AnalyticOnNhd ℂ (fun u ↦ polyGenFun Fq u p.2) (ball (0 : ℂ) 1) :=
    (hasFPowerSeriesOnBall_polyGenFun Fq hp.2).analyticOnNhd.mono fun u hu ↦ by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
      exact ENNReal.ofReal_lt_one.mpr (mem_ball_zero_iff.mp hu)
  exact (hLHS_u.eqOn_of_preconnected_of_frequently_eq
    (fun u hu ↦ ((analyticAt_const.mul (analyticAt_log_one_sub (mem_ball_zero_iff.mp hu))).cexp).mul
      (analyticOnNhd_HFunc_left Fq u (mem_domainB_iff.mpr
        ⟨(mem_ball_zero_iff.mp hu).trans (one_lt_sqrt_card_fq Fq), by
          rw [norm_mul]; nlinarith [norm_nonneg u, norm_nonneg p.2, mem_ball_zero_iff.mp hu,
            card_fq_ge_two Fq]⟩)))
    (convex_ball (0 : ℂ) 1).isPreconnected
    (mem_ball_zero_iff.mpr (by norm_num : ‖((1 / 2 : ℝ) : ℂ)‖ < 1))
    (frequently_real_pos_nhdsWithin.mono fun _ ⟨x, ⟨hx0, hx1⟩, hwx⟩ ↦
      hwx ▸ hstep1 x hx0 hx1 p.2 hp.2)) (mem_ball_zero_iff.mpr hp.1)

private lemma cauchyPowerSeries_apply_one_eq_iteratedDeriv {f : ℂ → ℂ} {R : ℝ≥0} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (closedBall (0 : ℂ) R)) (n : ℕ) :
    cauchyPowerSeries f 0 R n (fun _ ↦ 1) = iteratedDeriv n f 0 / (n.factorial : ℂ) := by
  have h1 := (hf.hasFPowerSeriesOnBall hR).hasFPowerSeriesAt
  simpa [FormalMultilinearSeries.ofScalars_apply_eq] using
    congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p n (fun _ ↦ 1))
      (h1.eq_formalMultilinearSeries h1.analyticAt.hasFPowerSeriesAt)

/-- Taylor coefficient identity at $u = 0$: for every $n \in \mathbb{N}$ and $z \in \mathbb{C}$,
the $n$-th Taylor coefficient of $(1 - u)^{-z} H_q(u, z)$ at $u = 0$ is
$\sum_{k=0}^n \mathbb{P}(\Omega(f_n) = k) z^k$. -/
theorem iteratedDeriv_polyGenFun_zero (Fq : Type*) [Field Fq] [Fintype Fq] (n : ℕ) (z : ℂ) :
    iteratedDeriv n (fun u ↦ Complex.exp (-z * Complex.log (1 - u)) * HFunc Fq u z) 0 /
        (n.factorial : ℂ) =
      ∑ k ∈ Finset.range (n + 1), (probPolyPrimeFactors Fq n k : ℂ) * z ^ k := by
  have hq := card_fq_pos Fq
  set G : ℂ → ℂ := fun w ↦
    iteratedDeriv n (fun u ↦ Complex.exp (-w * Complex.log (1 - u)) * HFunc Fq u w) 0 /
      (n.factorial : ℂ)
  set P : ℂ → ℂ := fun w ↦ ∑ k ∈ Finset.range (n + 1), (probPolyPrimeFactors Fq n k : ℂ) * w ^ k
  have hG_ana : AnalyticOnNhd ℂ G Set.univ := fun z₀ _ ↦ by
    let rℝ : ℝ := min (1 / 2) ((Fintype.card Fq : ℝ) / (2 * (‖z₀‖ + 2)))
    have hr_pos : 0 < rℝ := lt_min (by norm_num) (div_pos hq (by positivity))
    let R : ℝ≥0 := ⟨rℝ, hr_pos.le⟩
    have hja : AnalyticOnNhd ℂ
        (fun p : ℂ × ℂ ↦ Complex.exp (-p.1 * Complex.log (1 - p.2)) * HFunc Fq p.2 p.1)
        (ball z₀ 1 ×ˢ closedBall (0 : ℂ) R) := fun p hp ↦ by
      have hp2 : ‖p.2‖ ≤ rℝ := mem_closedBall_zero_iff.mp hp.2
      have hu_lt1 : ‖p.2‖ < 1 := hp2.trans_lt ((min_le_left _ _).trans_lt (by norm_num))
      have hz_le : ‖p.1‖ ≤ ‖z₀‖ + 1 := by
        linarith [sub_add_cancel p.1 z₀ ▸ norm_add_le (p.1 - z₀) z₀, mem_ball_iff_norm.mp hp.1]
      have hpB : (p.2, p.1) ∈ domainB Fq := mem_domainB_iff.mpr
        ⟨hu_lt1.trans (one_lt_sqrt_card_fq Fq), by
          rw [norm_mul]; exact (mul_le_mul (hp2.trans (min_le_right _ _)) hz_le (norm_nonneg _)
            (by positivity)).trans_lt (by
              rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [norm_nonneg z₀])⟩
      exact ((analyticAt_fst.neg.mul
        ((analyticAt_log_one_sub hu_lt1).comp analyticAt_snd)).cexp).mul
        (AnalyticAt.comp (g := fun q : ℂ × ℂ ↦ HFunc Fq q.1 q.2) (f := fun q : ℂ × ℂ ↦ (q.2, q.1))
          (analyticOnNhd_HFunc Fq (p.2, p.1) hpB) (analyticAt_snd.prod analyticAt_fst))
    refine ((TauCeti.analyticOnNhd_cauchyPowerSeries_apply_one (S := ball z₀ 1) (c := (0 : ℂ))
      (R := (R : ℝ)) hr_pos (hja.mono (Set.prod_mono Subset.rfl sphere_subset_closedBall)) n)
      z₀ (mem_ball_self zero_lt_one)).congr ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with w hw
    exact cauchyPowerSeries_apply_one_eq_iteratedDeriv hr_pos (fun u hu ↦
      ((hja (w, u) ⟨hw, hu⟩).comp
        (analyticAt_const.prod analyticAt_id)).differentiableAt.differentiableWithinAt) n
  have hagree : ∀ w ∈ ball (0 : ℂ) 1, G w = P w := fun w hw ↦ by
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hfps1 := (hasFPowerSeriesOnBall_polyGenFun Fq hw1).hasFPowerSeriesAt.congr
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) fun u hu ↦
        polyGenFun_eq_one_sub_cpow_mul_HFunc (p := (u, w))
          (mem_domainA_iff.mpr ⟨mem_ball_zero_iff.mp hu, hw1⟩))
    simpa [G, P, FormalMultilinearSeries.ofScalars_apply_eq] using
      congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p n (fun _ ↦ 1))
        (hfps1.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries hfps1)
  exact (hG_ana.eqOn_of_preconnected_of_eventuallyEq
    ((Differentiable.differentiableOn (Differentiable.fun_sum fun _ _ ↦ by fun_prop)).analyticOnNhd
      isOpen_univ) isPreconnected_univ (mem_univ (0 : ℂ))
    (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) hagree))
    (mem_univ z)

/-- Power series expansion of $(1 - u)^{-z} H_q(u, z)$ in $u$ for $\|u\| < 1$ and $\|u z\| < q$. -/
theorem hasSum_polyGenFun_coeff {Fq : Type*} [Field Fq] [Fintype Fq]
    {u z : ℂ} (hu : ‖u‖ < 1) (hz : ‖u * z‖ < (Fintype.card Fq : ℝ)) :
    HasSum
      (fun n : ℕ ↦ (∑ k ∈ Finset.range (n + 1), (probPolyPrimeFactors Fq n k : ℂ) * z ^ k) * u ^ n)
      (Complex.exp (-z * Complex.log (1 - u)) * HFunc Fq u z) := by
  have hq := card_fq_pos Fq
  have hR_ex : ∃ R : ℝ≥0, ‖u‖ < (R : ℝ) ∧ (R : ℝ) < 1 ∧ (R : ℝ) * ‖z‖ < (Fintype.card Fq : ℝ) := by
    by_cases hz0 : ‖z‖ = 0
    · obtain ⟨R, h1, h2⟩ := exists_between hu
      exact ⟨⟨R, (norm_nonneg u).trans h1.le⟩, h1, h2, by simp [hz0, hq]⟩
    · have hz_pos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz0)
      obtain ⟨R, h1, h2⟩ :=
        exists_between (lt_min hu ((lt_div_iff₀ hz_pos).mpr (by simpa [norm_mul] using hz)))
      exact ⟨⟨R, (norm_nonneg u).trans h1.le⟩, h1, h2.trans_le (min_le_left _ _),
        (lt_div_iff₀ hz_pos).mp (h2.trans_le (min_le_right _ _))⟩
  obtain ⟨R, huR, hR1, hRz⟩ := hR_ex
  have hRpos : (0 : ℝ≥0) < R := by exact_mod_cast (norm_nonneg u).trans_lt huR
  set f : ℂ → ℂ := fun w ↦ Complex.exp (-z * Complex.log (1 - w)) * HFunc Fq w z
  have hdiff : DifferentiableOn ℂ f (closedBall (0 : ℂ) R) := fun w hw ↦ by
    have hwR : ‖w‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hw
    have hw1 : ‖w‖ < 1 := hwR.trans_lt hR1
    have hwB : (w, z) ∈ domainB Fq := mem_domainB_iff.mpr ⟨hw1.trans (one_lt_sqrt_card_fq Fq), by
      rw [norm_mul]; exact (mul_le_mul_of_nonneg_right hwR (norm_nonneg z)).trans_lt hRz⟩
    exact (((analyticAt_log_one_sub hw1).differentiableAt.const_mul (-z)).cexp.mul
      (analyticOnNhd_HFunc_left Fq w hwB).differentiableAt).differentiableWithinAt
  have hsum := (hdiff.hasFPowerSeriesOnBall hRpos).hasSum (by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg u)).mpr huR)
  rw [zero_add] at hsum; refine hsum.congr_fun fun n ↦ ?_
  have hscale : cauchyPowerSeries f 0 R n (fun _ ↦ u) =
      u ^ n * cauchyPowerSeries f 0 R n (fun _ ↦ 1) := by
    have h := (cauchyPowerSeries f 0 R n).map_smul_univ
      (fun _ : Fin n ↦ u) (fun _ : Fin n ↦ (1 : ℂ))
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
    exact h
  rw [hscale, cauchyPowerSeries_apply_one_eq_iteratedDeriv hRpos hdiff n,
    iteratedDeriv_polyGenFun_zero Fq n z, mul_comm]

/-! ### Section 3: Lemma 2.3 — Derivative bounds on $H_q(u, z)$ -/

/-- Helper for Lemma 2.3: uniform bound on `‖logHFunc Fq u z‖` in the enlarged region. -/
private lemma norm_logHFunc_le_enlarged {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ K₀ > 0, ∀ (Fq : Type*) [Field Fq] [Fintype Fq] (u z : ℂ),
      (1 - δ) ^ (-2 : ℝ) ≤ (Fintype.card Fq : ℝ) → ‖u‖ ≤ (1 - δ) ^ (-(3 / 4 : ℝ)) →
      ‖z‖ ≤ (1 - δ) ^ (7 / 8 : ℝ) * (Fintype.card Fq : ℝ) →
      (u, z) ∈ domainB Fq ∧ ‖logHFunc Fq u z‖ ≤ K₀ * (‖z‖ ^ 2 + ‖z‖) / (Fintype.card Fq : ℝ) := by
  set a : ℝ := 1 - δ; have ha0 : 0 < a := sub_pos.mpr hδ1; have ha1 : a < 1 := by linarith
  set R₁ : ℝ := a ^ (-(3 / 4 : ℝ)); set θ₁ : ℝ := a ^ (1 / 8 : ℝ)
  have hθ₁ : θ₁ < 1 := Real.rpow_lt_one ha0.le ha1 (by norm_num)
  have ha12 : a ^ (1 / 2 : ℝ) < 1 := Real.rpow_lt_one ha0.le ha1 (by norm_num)
  have ha54 : a ^ (5 / 4 : ℝ) < 1 := Real.rpow_lt_one ha0.le ha1 (by norm_num)
  have hR₁_pos : 0 < R₁ := Real.rpow_pos_of_pos ha0 _
  set K₀ : ℝ := (1 / 2 : ℝ) * (1 / (1 - θ₁) + 1 / (1 - a ^ (5 / 4 : ℝ))) *
    (R₁ ^ 2 / (1 - a ^ (1 / 2 : ℝ)))
  refine ⟨K₀, by have := sub_pos.mpr hθ₁; have := sub_pos.mpr ha54
                 have := sub_pos.mpr ha12; positivity, fun Fq _ _ u z hq_ge huR hzR ↦ ?_⟩
  have hq := card_fq_pos Fq; set q : ℝ := (Fintype.card Fq : ℝ)
  have hR₁_sqrt : R₁ < Real.sqrt q :=
    (Real.rpow_lt_rpow_of_exponent_gt ha0 ha1 (by norm_num : -(3 / 4 : ℝ) > -1)).trans_le (by
      rw [Real.le_sqrt (Real.rpow_nonneg ha0.le _) hq.le, ← Real.rpow_two, ← Real.rpow_mul ha0.le]
      simpa [show (-1 : ℝ) * 2 = -2 by norm_num] using hq_ge)
  have huz : ‖u * z‖ ≤ θ₁ * q := by
    rw [norm_mul]; exact (mul_le_mul huR hzR (norm_nonneg z) hR₁_pos.le).trans_eq
      (by rw [← mul_assoc, ← Real.rpow_add ha0]; norm_num [θ₁])
  refine ⟨mem_domainB_iff.mpr ⟨huR.trans_lt hR₁_sqrt,
    huz.trans_lt ((mul_lt_iff_lt_one_left hq).mpr hθ₁)⟩, ?_⟩
  have hR₁q : R₁ / q ≤ a ^ (5 / 4 : ℝ) :=
    (div_le_div_of_nonneg_left hR₁_pos.le (Real.rpow_pos_of_pos ha0 _) hq_ge).trans_eq
      (by rw [← Real.rpow_sub ha0]; norm_num)
  have ht_le : ‖u‖ ^ 2 / q ≤ a ^ (1 / 2 : ℝ) :=
    (div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) huR 2)
      (Real.rpow_pos_of_pos ha0 _) hq_ge).trans_eq
      (by rw [← Real.rpow_two, ← Real.rpow_mul ha0.le, ← Real.rpow_sub ha0]; norm_num)
  have hterm1 : ‖z‖ ^ 2 / (1 - θ₁) + ‖z‖ / (1 - R₁ / q) ≤
      (1 / (1 - θ₁) + 1 / (1 - a ^ (5 / 4 : ℝ))) * (‖z‖ ^ 2 + ‖z‖) := by
    have h3 : ‖z‖ / (1 - R₁ / q) ≤ (1 / (1 - a ^ (5 / 4 : ℝ))) * ‖z‖ := by
      rw [div_eq_mul_inv, mul_comm, ← one_div]
      exact mul_le_mul_of_nonneg_right
        (one_div_le_one_div_of_le (sub_pos.mpr ha54) (by linarith)) (norm_nonneg z)
    nlinarith [div_nonneg zero_le_one (sub_pos.mpr hθ₁).le,
      div_nonneg zero_le_one (sub_pos.mpr ha54).le,
      show ‖z‖ ^ 2 / (1 - θ₁) = (1 / (1 - θ₁)) * ‖z‖ ^ 2 by ring, sq_nonneg ‖z‖, norm_nonneg z]
  have hterm2 : (‖u‖ ^ 2 / q) / (1 - ‖u‖ ^ 2 / q) ≤ (R₁ ^ 2 / (1 - a ^ (1 / 2 : ℝ))) / q := by
    rw [show (R₁ ^ 2 / (1 - a ^ (1 / 2 : ℝ))) / q = (R₁ ^ 2 / q) / (1 - a ^ (1 / 2 : ℝ)) by ring]
    exact div_le_div₀ (div_nonneg (sq_nonneg _) hq.le)
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) huR 2) hq.le)
      (by linarith) (by linarith)
  exact ((norm_logHFunc_le huR hR₁_sqrt huz hθ₁).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hterm1 (by norm_num)) hterm2
      (div_nonneg (div_nonneg (sq_nonneg _) hq.le) (by linarith))
      (by have := sub_pos.mpr hθ₁; have := sub_pos.mpr ha54; positivity))).trans_eq
    (by simp only [K₀]; ring)

private lemma diffContOnCl_of_analytic_closedBall {f : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : ∀ z ∈ closedBall c r, AnalyticAt ℂ f z) : DiffContOnCl ℂ f (ball c r) :=
  have ho : DifferentiableOn ℂ f (closedBall c r) :=
    fun z hz ↦ (hf z hz).differentiableAt.differentiableWithinAt
  ⟨ho.mono ball_subset_closedBall, by rw [closure_ball c hr.ne']; exact ho.continuousOn⟩

/-- Lemma 2.3 (`lem:deriv2`): uniform bounds on $\partial_u H_q$, $\partial_z H_q$, and
$\partial_z^2 H_q$ for $q \ge (1 - \delta)^{-2}$, $|u_0| \le (1 - \delta)^{-1/2}$, and
$|z_0| \le (1 - \delta) q$. -/
theorem lemma_deriv2 {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C > 0, ∀ (Fq : Type*) [Field Fq] [Fintype Fq] (u₀ z₀ : ℂ),
      (1 - δ) ^ (-2 : ℝ) ≤ (Fintype.card Fq : ℝ) →
      ‖u₀‖ ≤ (1 - δ) ^ (-(1 / 2 : ℝ)) →
      ‖z₀‖ ≤ (1 - δ) * (Fintype.card Fq : ℝ) →
      ‖deriv (fun u ↦ HFunc Fq u z₀) u₀‖ ≤
          C * ((‖z₀‖ ^ 2 + 1) / (Fintype.card Fq : ℝ)) *
            Real.exp (C * ‖z₀‖ ^ 2 / (Fintype.card Fq : ℝ)) ∧
      ‖deriv (fun z ↦ HFunc Fq u₀ z) z₀‖ ≤
          C * ((‖z₀‖ ^ 2 + 1) / (Fintype.card Fq : ℝ)) *
            Real.exp (C * ‖z₀‖ ^ 2 / (Fintype.card Fq : ℝ)) ∧
      ‖iteratedDeriv 2 (fun z ↦ HFunc Fq u₀ z) z₀‖ ≤
          C * ((‖z₀‖ ^ 2 + 1) / (Fintype.card Fq : ℝ)) *
            Real.exp (C * ‖z₀‖ ^ 2 / (Fintype.card Fq : ℝ)) := by
  obtain ⟨K₀, hK₀_pos, hlog_dom⟩ := norm_logHFunc_le_enlarged hδ0 hδ1
  set a : ℝ := 1 - δ; have ha0 : 0 < a := sub_pos.mpr hδ1; have ha1 : a < 1 := by linarith
  set R₁ : ℝ := a ^ (-(3 / 4 : ℝ)); set ru : ℝ := (R₁ - a ^ (-(1 / 2 : ℝ))) / 2
  set rz : ℝ := (a ^ (7 / 8 : ℝ) - a) * a ^ (-2 : ℝ) / 2
  have hru_pos : 0 < ru := by
    dsimp only [ru]
    linarith [Real.rpow_lt_rpow_of_exponent_gt ha0 ha1 (by norm_num : -(1 / 2 : ℝ) > -(3 / 4 : ℝ))]
  have ha78_gt : a < a ^ (7 / 8 : ℝ) := by
    simpa [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_gt ha0 ha1 (by norm_num : (7 / 8 : ℝ) < 1)
  have hrz_pos : 0 < rz := div_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos ha0 _)) two_pos
  set Mz : ℝ := 2 * (1 + rz) ^ 2 + 2; set B₁ : ℝ := K₀ * Mz
  set Du : ℝ := B₁ / ru; set Dz : ℝ := B₁ / rz; set Dzz : ℝ := 2 * B₁ / rz ^ 2
  set C₀ : ℝ := max (max Du Dz) (Dzz + Dz ^ 2) * Real.exp (2 * K₀)
  set C : ℝ := max (max C₀ (2 * K₀ + 1)) 1
  refine ⟨C, lt_of_lt_of_le one_pos (le_max_right _ _), fun Fq _ _ u₀ z₀ hq_ge hu₀ hz₀ ↦ ?_⟩
  have hq_pos := card_fq_pos Fq; set q : ℝ := (Fintype.card Fq : ℝ)
  have hu_ball : ∀ u ∈ closedBall u₀ ru, ‖u‖ ≤ R₁ := fun u hu ↦ by
    linarith [sub_add_cancel u u₀ ▸ norm_add_le (u - u₀) u₀, mem_closedBall_iff_norm.mp hu,
      show 2 * ru = R₁ - a ^ (-(1 / 2 : ℝ)) by dsimp only [ru]; ring]
  have hz_ball : ∀ z ∈ closedBall z₀ rz, ‖z‖ ≤ a ^ (7 / 8 : ℝ) * q ∧
      ‖z‖ ^ 2 + ‖z‖ ≤ Mz * (‖z₀‖ ^ 2 + 1) := fun z hz ↦ by
    have hzn : ‖z‖ ≤ ‖z₀‖ + rz := by
      linarith [sub_add_cancel z z₀ ▸ norm_add_le (z - z₀) z₀, mem_closedBall_iff_norm.mp hz]
    exact ⟨by dsimp only [rz] at hzn ⊢; nlinarith [hq_ge, ha78_gt], by
      dsimp only [Mz]; nlinarith [sq_nonneg (‖z₀‖ - rz), sq_nonneg (‖z₀‖ - 1),
        sq_nonneg ‖z₀‖, sq_nonneg rz, norm_nonneg z, norm_nonneg z₀, hrz_pos]⟩
  have hz₀_mem := mem_closedBall_self hrz_pos.le (x := z₀)
  have hu₀_mem := mem_closedBall_self hru_pos.le (x := u₀)
  set t : ℝ := (‖z₀‖ ^ 2 + 1) / q; have ht_nn : 0 ≤ t := by positivity
  have hdom : ∀ u ∈ closedBall u₀ ru, ∀ z ∈ closedBall z₀ rz,
      (u, z) ∈ domainB Fq ∧ ‖logHFunc Fq u z‖ ≤ B₁ * t := fun u hu z hz ↦
    ⟨(hlog_dom Fq u z hq_ge (hu_ball u hu) (hz_ball z hz).1).1,
     ((hlog_dom Fq u z hq_ge (hu_ball u hu) (hz_ball z hz).1).2.trans
       (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hz_ball z hz).2 hK₀_pos.le)
         hq_pos.le)).trans_eq (by dsimp only [B₁, t]; ring)⟩
  have hdiff_u : DiffContOnCl ℂ (fun u ↦ logHFunc Fq u z₀) (ball u₀ ru) :=
    diffContOnCl_of_analytic_closedBall hru_pos fun u hu ↦
      AnalyticAt.comp (g := fun p : ℂ × ℂ ↦ logHFunc Fq p.1 p.2) (f := fun w : ℂ ↦ (w, z₀))
        (analyticOnNhd_logHFunc Fq (u, z₀) (hdom u hu z₀ hz₀_mem).1)
        (analyticAt_id.prod analyticAt_const)
  have hdiff_z : DiffContOnCl ℂ (fun z ↦ logHFunc Fq u₀ z) (ball z₀ rz) :=
    diffContOnCl_of_analytic_closedBall hrz_pos fun z hz ↦
      AnalyticAt.comp (g := fun p : ℂ × ℂ ↦ logHFunc Fq p.1 p.2) (f := fun w : ℂ ↦ (u₀, w))
        (analyticOnNhd_logHFunc Fq (u₀, z) (hdom u₀ hu₀_mem z hz).1)
        (analyticAt_const.prod analyticAt_id)
  have hdu : ‖deriv (fun u ↦ logHFunc Fq u z₀) u₀‖ ≤ Du * t :=
    (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hru_pos hdiff_u (C := B₁ * t) fun u hu ↦
      (hdom u (sphere_subset_closedBall hu) z₀ hz₀_mem).2).trans_eq (by dsimp only [Du]; ring)
  have hdz : ‖deriv (fun z ↦ logHFunc Fq u₀ z) z₀‖ ≤ Dz * t :=
    (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hrz_pos hdiff_z (C := B₁ * t) fun z hz ↦
      (hdom u₀ hu₀_mem z (sphere_subset_closedBall hz)).2).trans_eq (by dsimp only [Dz]; ring)
  have hdzz : ‖iteratedDeriv 2 (fun z ↦ logHFunc Fq u₀ z) z₀‖ ≤ Dzz * t := by
    have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hrz_pos hdiff_z
      (C := B₁ * t) fun z hz ↦ (hdom u₀ hu₀_mem z (sphere_subset_closedBall hz)).2
    rw [show ((Nat.factorial 2 : ℕ) : ℝ) = 2 by norm_num] at h
    exact h.trans_eq (by dsimp [Dzz]; ring)
  have hB₀ := (hdom u₀ hu₀_mem z₀ hz₀_mem).1
  have hH_norm : ‖HFunc Fq u₀ z₀‖ ≤ Real.exp (2 * K₀) * Real.exp (2 * K₀ * ‖z₀‖ ^ 2 / q) := by
    rw [HFunc_eq_exp_logHFunc hB₀, Complex.norm_exp, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 := (Complex.re_le_norm _).trans
      (hlog_dom Fq u₀ z₀ hq_ge (hu_ball u₀ hu₀_mem) (hz_ball z₀ hz₀_mem).1).2
    have h2 : K₀ * (‖z₀‖ ^ 2 + ‖z₀‖) / q ≤ 2 * K₀ * ‖z₀‖ ^ 2 / q + K₀ / q := by
      rw [← add_div]; exact div_le_div_of_nonneg_right
        (by nlinarith [sq_nonneg (‖z₀‖ - 1)]) hq_pos.le
    linarith [div_le_div_of_nonneg_left hK₀_pos.le one_pos
      (by linarith [card_fq_ge_two Fq] : (1 : ℝ) ≤ q)]
  have hH_eq_u : (fun u ↦ HFunc Fq u z₀) =ᶠ[𝓝 u₀] (fun u ↦ Complex.exp (logHFunc Fq u z₀)) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hru_pos)) fun u hu ↦
      HFunc_eq_exp_logHFunc (hdom u (ball_subset_closedBall hu) z₀ hz₀_mem).1
  have hH_eq_z : (fun z ↦ HFunc Fq u₀ z) =ᶠ[𝓝 z₀] (fun z ↦ Complex.exp (logHFunc Fq u₀ z)) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hrz_pos)) fun z hz ↦
      HFunc_eq_exp_logHFunc (hdom u₀ hu₀_mem z (ball_subset_closedBall hz)).1
  have hdiffAt_u :=
    hdiff_u.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hru_pos))
  have hdiffAt_z :=
    hdiff_z.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hrz_pos))
  have hC_ge_C₀ : C₀ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hC_ge_2K : 2 * K₀ + 1 ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hmul_fin : ∀ {D s : ℝ} {x : ℂ}, 0 ≤ D → D * Real.exp (2 * K₀) ≤ C →
      s + 2 * K₀ ≤ C → ‖x‖ ≤ D * t * Real.exp (s * ‖z₀‖ ^ 2 / q) →
      ‖x * HFunc Fq u₀ z₀‖ ≤ C * t * Real.exp (C * ‖z₀‖ ^ 2 / q) := fun {D s x} hD hDC hsC hx ↦ by
    have hexp : Real.exp (s * ‖z₀‖ ^ 2 / q) * Real.exp (2 * K₀ * ‖z₀‖ ^ 2 / q) ≤
        Real.exp (C * ‖z₀‖ ^ 2 / q) := by
      rw [← Real.exp_add, show s * ‖z₀‖ ^ 2 / q + 2 * K₀ * ‖z₀‖ ^ 2 / q =
        (s + 2 * K₀) * ‖z₀‖ ^ 2 / q by ring]
      exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hsC (sq_nonneg _)) hq_pos.le)
    rw [norm_mul]
    exact ((mul_le_mul hx hH_norm (norm_nonneg _) (by positivity)).trans_eq (by ring)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_right hDC ht_nn) hexp (by positivity) (by positivity))
  refine ⟨?_, ?_, ?_⟩
  · rw [hH_eq_u.deriv_eq, (hdiffAt_u.hasDerivAt.cexp).deriv, mul_comm, ← HFunc_eq_exp_logHFunc hB₀]
    exact hmul_fin (s := 0) (by dsimp only [Du, B₁, Mz]; positivity)
      ((mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _))
        (Real.exp_pos _).le).trans hC_ge_C₀) (by linarith) (by simpa using hdu)
  · rw [hH_eq_z.deriv_eq, (hdiffAt_z.hasDerivAt.cexp).deriv, mul_comm, ← HFunc_eq_exp_logHFunc hB₀]
    exact hmul_fin (s := 0) (by dsimp only [Dz, B₁, Mz]; positivity)
      ((mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _))
        (Real.exp_pos _).le).trans hC_ge_C₀) (by linarith) (by simpa using hdz)
  · have h2 : deriv (fun z ↦ Complex.exp (logHFunc Fq u₀ z)) =ᶠ[𝓝 z₀]
        (fun z ↦ Complex.exp (logHFunc Fq u₀ z) * deriv (fun w ↦ logHFunc Fq u₀ w) z) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hrz_pos)) fun z hz ↦
        ((hdiff_z.differentiableOn.differentiableAt
          (isOpen_ball.mem_nhds hz)).hasDerivAt.cexp).deriv
    have hprod_d := ((hdiffAt_z.hasDerivAt.cexp).mul
      ((hdiff_z.differentiableOn.deriv isOpen_ball).differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self hrz_pos))).hasDerivAt).deriv
    rw [show iteratedDeriv 2 (fun z ↦ HFunc Fq u₀ z) z₀ =
        (iteratedDeriv 2 (fun z ↦ logHFunc Fq u₀ z) z₀ + deriv (fun z ↦ logHFunc Fq u₀ z) z₀ ^ 2) *
          HFunc Fq u₀ z₀ by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hH_eq_z.deriv.deriv_eq, h2.deriv_eq,
        show (fun z ↦ Complex.exp (logHFunc Fq u₀ z) * deriv (fun w ↦ logHFunc Fq u₀ w) z) =
          (fun z ↦ Complex.exp (logHFunc Fq u₀ z)) * deriv (fun w ↦ logHFunc Fq u₀ w) from rfl,
        hprod_d, HFunc_eq_exp_logHFunc hB₀, iteratedDeriv_succ, iteratedDeriv_one]; ring]
    have ht_le_exp : t ≤ Real.exp (‖z₀‖ ^ 2 / q) := by
      linarith [(div_le_one hq_pos).mpr (by linarith [card_fq_ge_two Fq] : (1 : ℝ) ≤ q),
        add_div (‖z₀‖ ^ 2) 1 q, Real.add_one_le_exp (‖z₀‖ ^ 2 / q)]
    refine hmul_fin (s := 1) (by dsimp only [Dzz, Dz, B₁, Mz]; positivity)
      ((mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le).trans hC_ge_C₀)
      (by linarith) ?_
    rw [one_mul]
    have hstep1 := ((norm_add_le (iteratedDeriv 2 (fun z ↦ logHFunc Fq u₀ z) z₀)
        (deriv (fun z ↦ logHFunc Fq u₀ z) z₀ ^ 2)).trans (by rw [norm_pow])).trans
      (add_le_add hdzz (pow_le_pow_left₀ (norm_nonneg _) hdz 2))
    linarith [le_mul_of_one_le_right (show 0 ≤ Dzz * t by dsimp only [Dzz, B₁, Mz]; positivity)
        (Real.one_le_exp (show 0 ≤ ‖z₀‖ ^ 2 / q by positivity)),
      le_of_eq_of_le (by ring : (Dz * t) ^ 2 = Dz ^ 2 * t * t)
        (mul_le_mul_of_nonneg_left ht_le_exp (by positivity))]

/-- Log bound on $[0, 1]$: $\|\log H_q(1, x)\| \le C x / q$ uniformly in $q$ and $x \in [0, 1]$. -/
theorem abs_logHFunc_one_le :
    ∃ C > 0, ∀ (Fq : Type*) [Field Fq] [Fintype Fq] (x : ℝ),
      0 ≤ x → x ≤ 1 → ‖logHFunc Fq 1 (x : ℂ)‖ ≤ C * x / (Fintype.card Fq : ℝ) := by
  refine ⟨4, by norm_num, fun Fq _ _ x hx0 hx1 ↦ ?_⟩
  have hq2 := card_fq_ge_two Fq; have hq := card_fq_pos Fq; set q : ℝ := (Fintype.card Fq : ℝ)
  have hle := norm_logHFunc_le (Fq := Fq) (u := (1 : ℂ)) (z := (x : ℂ)) (R := 1) (θ := 1 / 2)
    (by simp) (one_lt_sqrt_card_fq Fq)
    (by simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0]; linarith) (by norm_num)
  simp only [norm_one, one_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0] at hle
  have h1q : 1 / q ≤ 1 / 2 := (one_div_le_one_div hq two_pos).mpr hq2
  have h1 : x ^ 2 / (1 - 1 / 2) + x / (1 - 1 / q) ≤ 4 * x := by
    have : x / (1 - 1 / q) ≤ 2 * x := by rw [div_le_iff₀ (by linarith)]; nlinarith
    nlinarith [show x ^ 2 / (1 - 1 / 2 : ℝ) = 2 * x ^ 2 by ring]
  have h2 : (1 / q) / (1 - 1 / q) ≤ 2 / q := by
    rw [div_le_div_iff₀ (by linarith) hq]; linarith [one_div_mul_cancel hq.ne']
  exact (hle.trans (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2
    (div_nonneg (div_nonneg one_pos.le hq.le) (by linarith)) (by linarith))).trans_eq (by ring)

/-! ### Section 4: Lemma 2.4 — Lower bounds on $h_q(x)$ -/

/-- Lemma 2.4 (`lem:h size`, first bound): for $1 \le x < q$,
$h_q(x) \ge 1 + \frac{x - 1}{2 q}$. -/
theorem lemma_h_size_ge_one (Fq : Type*) [Field Fq] [Fintype Fq]
    {x : ℝ} (hx1 : 1 ≤ x) (hxq : x < (Fintype.card Fq : ℝ)) :
    1 + (x - 1) / (2 * (Fintype.card Fq : ℝ)) ≤ hFunc Fq x := by
  classical
  have hq := card_fq_pos Fq; set q : ℝ := (Fintype.card Fq : ℝ); have hx0 : 0 ≤ x := by linarith
  have hp : ((1 : ℂ), (x : ℂ)) ∈ domainB Fq := mem_domainB_iff.mpr
    ⟨by simpa using one_lt_sqrt_card_fq Fq,
     by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0] using hxq⟩
  rw [(hFunc_eq_exp_re Fq (by rw [abs_of_nonneg hx0]; exact hxq)).1]
  have hre_sum := Complex.reCLM.hasSum (summable_norm_logHFactor hp).of_norm.hasSum
  have hP_series : ∀ P : MonicIrreducible Fq,
      HasSum (fun i : ℕ ↦ (1 / q) ^ (P.1.natDegree * (i + 2)) / ((i + 2 : ℕ) : ℝ) *
        (x ^ (i + 2) - x)) (logHFactor Fq P 1 (x : ℂ)).re := fun P ↦
    (Complex.reCLM.hasSum (hasSum_logHFactor P hp)).congr_fun fun i ↦ by
      have hcast : ((1 / (Fintype.card Fq : ℂ)) ^ (P.1.natDegree * (i + 2))) / ((i + 2 : ℕ) : ℂ) *
          ((x : ℂ) ^ (i + 2) - (x : ℂ)) = (((1 / q) ^ (P.1.natDegree * (i + 2)) /
            ((i + 2 : ℕ) : ℝ) * (x ^ (i + 2) - x) : ℝ) : ℂ) := by push_cast [q]; rfl
      change _ = (_ : ℂ).re; rw [hcast, Complex.ofReal_re]
  have hterm_nn : ∀ (P : MonicIrreducible Fq) (i : ℕ), 0 ≤ (1 / q) ^ (P.1.natDegree * (i + 2)) /
      ((i + 2 : ℕ) : ℝ) * (x ^ (i + 2) - x) := fun P i ↦
    mul_nonneg (div_nonneg (pow_nonneg (div_nonneg one_pos.le hq.le) _) (by positivity))
      (sub_nonneg.mpr (by simpa using pow_le_pow_right₀ hx1 (by omega : 1 ≤ i + 2)))
  have hP_deg1 : ∀ P ∈ monicIrrLe Fq 1,
      (x ^ 2 - x) / (2 * q ^ 2) ≤ (logHFactor Fq P 1 (x : ℂ)).re := fun P hP ↦ by
    have h0 := (hP_series P).summable.le_tsum 0 (fun i _ ↦ hterm_nn P i)
    rw [(hP_series P).tsum_eq, le_antisymm (mem_monicIrrLe_iff.mp hP) P.one_le_natDegree] at h0
    refine le_trans ?_ h0; simp only [zero_add, one_mul, Nat.cast_ofNat]
    rw [one_div, inv_pow]; ring_nf; exact le_rfl
  have hcard1 : (monicIrrLe Fq 1).card = Fintype.card Fq := by
    rw [Finset.card_bij (fun P _ ↦ P.1)
        (fun P hP ↦ mem_monicIrreduciblesFinset.mpr
          ⟨P.2.1, P.2.2, le_antisymm (mem_monicIrrLe_iff.mp hP) P.one_le_natDegree⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun f hf ↦ let ⟨hm, hi, hd⟩ := mem_monicIrreduciblesFinset.mp hf
          ⟨⟨f, hm, hi⟩, mem_monicIrrLe_iff.mpr hd.le, rfl⟩),
      card_monicIrreduciblesFinset, monicIrreducibleCount_one]
  have hlog_ge : (x - 1) / (2 * q) ≤ (logHFunc Fq 1 (x : ℂ)).re :=
    ((div_le_div_of_nonneg_right (by nlinarith : x - 1 ≤ x ^ 2 - x) (by positivity)).trans_eq (by
      rw [show (x ^ 2 - x) / (2 * q) = ∑ _P ∈ monicIrrLe Fq 1, (x ^ 2 - x) / (2 * q ^ 2) by
        rw [Finset.sum_const, hcard1, nsmul_eq_mul]; change _ = q * _; field_simp])).trans
      ((Finset.sum_le_sum hP_deg1).trans ((hre_sum.summable.sum_le_tsum (monicIrrLe Fq 1)
        fun P _ ↦ (hP_series P).nonneg (hterm_nn P)).trans_eq hre_sum.tsum_eq))
  linarith [Real.add_one_le_exp (logHFunc Fq 1 (x : ℂ)).re]

/-- Lemma 2.4 (`lem:h size`, second bound): there exists an absolute constant $c > 0$ such that
$h_q(x) \ge c$ for all $q$ and all $x \in [0, 1]$. -/
theorem lemma_h_size_unit_interval :
    ∃ c > 0, ∀ (Fq : Type*) [Field Fq] [Fintype Fq] (x : ℝ), 0 ≤ x → x ≤ 1 → c ≤ hFunc Fq x := by
  obtain ⟨C, hC0, hC⟩ := abs_logHFunc_one_le
  refine ⟨Real.exp (-C / 2), Real.exp_pos _, fun Fq _ _ x hx0 hx1 ↦ ?_⟩
  have hq2 := card_fq_ge_two Fq
  rw [(hFunc_eq_exp_re Fq (by rw [abs_of_nonneg hx0]; linarith)).1]
  refine Real.exp_le_exp.mpr ?_
  have hre := neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans (hC Fq x hx0 hx1))
  have hcx := (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hx1 hC0.le) two_pos
    hq2).trans_eq (by ring : C * 1 / 2 = C / 2)
  linarith

/-! ### Section 5: Small-$n$ $O_n(1/q)$ total variation bound (Remark 1.5 / eq. (1.7)) -/

private lemma iteratedDeriv_finset_sum_pow_zero (n k : ℕ) (hk : k ≤ n) (c : ℕ → ℂ) :
    iteratedDeriv k (fun z : ℂ ↦ ∑ j ∈ Finset.range (n + 1), c j * z ^ j) 0 =
      (k.factorial : ℂ) * c k := by
  rw [iteratedDeriv_fun_sum (fun j _ ↦ (contDiff_const.mul (contDiff_id.pow j)).contDiffAt),
    Finset.sum_eq_single k (fun j _ hjk ↦ by
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]; simp [Ne.symm hjk])
      (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) h),
    iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]; simp [mul_comm]

/-- Remark 1.5 / eq. (1.7) pointwise bound: for each fixed $n$,
$|\mathbb{P}(\Omega(f_n) = k) - \mathbb{P}(K(\pi_n) = k)| \le C_n / q$ uniformly in $q, k$. -/
theorem probPolyPrimeFactors_sub_probPermCycleCount_le_div_q (n : ℕ) :
    ∃ C > 0, ∀ (Fq : Type*) [Field Fq] [Fintype Fq] (k : ℕ),
      |probPolyPrimeFactors Fq n k - probPermCycleCount n k| ≤ C / (Fintype.card Fq : ℝ) := by
  refine ⟨2 ^ (n + 1) * Real.exp 1, by positivity, fun Fq _ _ k ↦ ?_⟩
  have hq2 := card_fq_ge_two Fq; have hq := card_fq_pos Fq; set q : ℝ := (Fintype.card Fq : ℝ)
  by_cases hk : k ≤ n
  · set c : ℕ → ℂ := fun j ↦ ((probPolyPrimeFactors Fq n j - probPermCycleCount n j : ℝ) : ℂ)
    set D : ℂ → ℂ := fun z ↦ ∑ j ∈ Finset.range (n + 1), c j * z ^ j
    have hD_bound : ∀ z ∈ sphere (0 : ℂ) 1, ‖D z‖ ≤ 2 ^ (n + 1) * Real.exp 1 / q := fun z hz ↦ by
      have hz1 : ‖z‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hz
      set f : ℂ → ℂ := fun u ↦ Complex.exp (-z * Complex.log (1 - u)) * (HFunc Fq u z - 1)
      have hD_eq : D z = iteratedDeriv n f 0 / (n.factorial : ℂ) := by
        have hperm : iteratedDeriv n (fun u ↦ Complex.exp (-z * Complex.log (1 - u))) 0 /
            (n.factorial : ℂ) =
              ∑ j ∈ Finset.range (n + 1), (probPermCycleCount n j : ℂ) * z ^ j := by
          rw [sum_probPermCycleCount_mul_pow, genBinom_eq_ring_choose]
          have hfps1 : HasFPowerSeriesAt (fun u ↦ Complex.exp (-z * Complex.log (1 - u)))
              (FormalMultilinearSeries.ofScalars ℂ fun m ↦ Ring.choose (z + (m : ℂ) - 1) m) 0 :=
            (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero z).hasFPowerSeriesAt.congr
              (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
                fun u hu ↦ by
                  have hne : (1 - u : ℂ) ≠ 0 := fun h0 ↦ by
                    have hu1 := mem_ball_zero_iff.mp hu; simp [← sub_eq_zero.mp h0] at hu1
                  change 1 / (1 - u) ^ z = Complex.exp (-z * Complex.log (1 - u))
                  rw [Complex.cpow_def_of_ne_zero hne, one_div, ← Complex.exp_neg]; congr 1; ring)
          simpa [FormalMultilinearSeries.ofScalars_apply_eq] using
            congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p n (fun _ ↦ 1))
              (hfps1.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries hfps1)
        have hana1 : AnalyticAt ℂ (fun u ↦ Complex.exp (-z * Complex.log (1 - u))) 0 :=
          (analyticAt_const.mul (analyticAt_log_one_sub (by simp))).cexp
        have hana2 : AnalyticAt ℂ (fun u ↦ HFunc Fq u z) 0 := analyticOnNhd_HFunc_left Fq 0
          (mem_domainB_iff.mpr ⟨by simp [Fintype.card_pos], by simp [Fintype.card_pos]⟩)
        have hsub_d : iteratedDeriv n f 0 =
            iteratedDeriv n (fun u ↦ Complex.exp (-z * Complex.log (1 - u)) * HFunc Fq u z) 0 -
              iteratedDeriv n (fun u ↦ Complex.exp (-z * Complex.log (1 - u))) 0 := by
          rw [show f = (fun u ↦ Complex.exp (-z * Complex.log (1 - u)) * HFunc Fq u z) -
              (fun u ↦ Complex.exp (-z * Complex.log (1 - u))) by ext u; dsimp [f]; ring]
          exact iteratedDeriv_sub (hana1.mul hana2).contDiffAt hana1.contDiffAt
        rw [hsub_d, sub_div, iteratedDeriv_polyGenFun_zero Fq n z, hperm, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [c]; push_cast; ring
      have hf_diff : DiffContOnCl ℂ f (ball (0 : ℂ) (1 / 2)) :=
        diffContOnCl_of_analytic_closedBall (by norm_num) fun u hu ↦ by
          have hu1 : ‖u‖ < 1 :=
            (by simpa [mem_closedBall_zero_iff] using hu : ‖u‖ ≤ 1 / 2).trans_lt (by norm_num)
          exact ((analyticAt_const.mul (analyticAt_log_one_sub hu1)).cexp).mul
            ((analyticOnNhd_HFunc_left Fq u (mem_domainB_iff.mpr
              ⟨hu1.trans (one_lt_sqrt_card_fq Fq),
               by rw [norm_mul, hz1, mul_one]; linarith⟩)).sub analyticAt_const)
      have hf_sphere : ∀ u ∈ sphere (0 : ℂ) (1 / 2), ‖f u‖ ≤ 2 * Real.exp 1 / q := fun u hu ↦ by
        have hu12 : ‖u‖ = 1 / 2 := by simpa [mem_sphere_zero_iff_norm] using hu
        have hexp_le : ‖Complex.exp (-z * Complex.log (1 - u))‖ ≤ Real.exp 1 := by
          have h := Complex.norm_log_one_add_half_le_self (z := -u) (by simp [hu12])
          rw [norm_neg, hu12, ← sub_eq_add_neg] at h
          rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
          rw [norm_mul, norm_neg, hz1, one_mul]; linarith
        have huB : (u, z) ∈ domainB Fq := mem_domainB_iff.mpr
          ⟨(by linarith : ‖u‖ < 1).trans (one_lt_sqrt_card_fq Fq),
           by rw [norm_mul, hu12, hz1, mul_one]; linarith⟩
        have hlogH_le : ‖logHFunc Fq u z‖ ≤ 1 / q := by
          have hle := norm_logHFunc_le (Fq := Fq) (u := u) (z := z) (R := 1 / 2) (θ := 1 / 4)
            hu12.le ((by norm_num : (1 / 2 : ℝ) < 1).trans (one_lt_sqrt_card_fq Fq))
            (by rw [norm_mul, hu12, hz1, mul_one]; linarith) (by norm_num)
          rw [hu12, hz1] at hle
          have h1 : (1 / 2 : ℝ) / q ≤ 1 / 4 := by rw [div_le_div_iff₀ hq (by norm_num)]; linarith
          have h2 : (1 / 4 : ℝ) / q ≤ 1 / 8 := by rw [div_le_div_iff₀ hq (by norm_num)]; linarith
          have ha : (1 : ℝ) ^ 2 / (1 - 1 / 4) + 1 / (1 - (1 / 2 : ℝ) / q) ≤ 8 / 3 := by
            linarith [(div_le_div_iff₀ (by linarith) (by norm_num)).mpr
              (by linarith : (1 : ℝ) * 3 ≤ 4 * (1 - (1 / 2 : ℝ) / q))]
          have hb : ((1 / 2 : ℝ) ^ 2 / q) / (1 - (1 / 2 : ℝ) ^ 2 / q) ≤ (2 / 7 : ℝ) / q := by
            rw [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num, div_le_div_iff₀ (by linarith) hq,
              div_mul_cancel₀ _ hq.ne']; nlinarith
          exact (hle.trans (mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num)) hb
            (div_nonneg (div_nonneg (by norm_num) hq.le) (by linarith)) (by norm_num))).trans
            (by rw [show (1 / 2 : ℝ) * (8 / 3) * ((2 / 7 : ℝ) / q) = (8 / 21 : ℝ) / q by ring]
                exact div_le_div_of_nonneg_right (by norm_num) hq.le)
        have hH_sub : ‖HFunc Fq u z - 1‖ ≤ 2 / q := by
          rw [HFunc_eq_exp_logHFunc huB]
          exact (Complex.norm_exp_sub_one_le (hlogH_le.trans
            (by rw [div_le_one hq]; linarith))).trans
            ((mul_le_mul_of_nonneg_left hlogH_le two_pos.le).trans_eq (by ring))
        dsimp only [f]; rw [norm_mul]
        exact (mul_le_mul hexp_le hH_sub (norm_nonneg _) (Real.exp_pos _).le).trans_eq (by ring)
      have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
        (by norm_num : (0 : ℝ) < 1 / 2) hf_diff hf_sphere
      rw [hD_eq, norm_div, Complex.norm_natCast,
        div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))]
      exact hcauchy.trans_eq (by rw [one_div, inv_pow, div_inv_eq_mul, pow_succ]; ring)
    have hcauchy_k := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k zero_lt_one
      ((Differentiable.fun_sum fun _ _ ↦ by fun_prop).differentiableOn.diffContOnCl) hD_bound
    rw [iteratedDeriv_finset_sum_pow_zero n k hk c, norm_mul, Complex.norm_natCast,
      one_pow, div_one, show ‖c k‖ = |probPolyPrimeFactors Fq n k - probPermCycleCount n k| by
        dsimp only [c]; rw [Complex.norm_real, Real.norm_eq_abs]] at hcauchy_k
    exact le_of_mul_le_mul_left hcauchy_k (Nat.cast_pos.mpr (Nat.factorial_pos k))
  · have hgt : n < k := Nat.lt_of_not_ge hk
    rw [probPolyPrimeFactors_eq_zero_of_gt Fq hgt, probPermCycleCount_eq_zero_of_gt hgt,
      sub_self, abs_zero]; positivity

/-- Remark 1.5 / eq. (1.7) total variation bound: for each fixed $n$,
$d_{\mathrm{TV}}(\mu_{K,n}, \mu_{\Omega,n}) \le C_n / q$ uniformly in $q$. -/
theorem tvDistCyclePrime_le_div_q (n : ℕ) :
    ∃ C > 0, ∀ (Fq : Type*) [Field Fq] [Fintype Fq],
      tvDistCyclePrime Fq n ≤ C / (Fintype.card Fq : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := probPolyPrimeFactors_sub_probPermCycleCount_le_div_q n
  refine ⟨max ((1 / 2 : ℝ) * n * C) 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun Fq _ _ ↦ ?_⟩
  rw [tvDistCyclePrime_def]
  have hsum : ∑ k ∈ Finset.Icc 1 n, |probPermCycleCount n k - probPolyPrimeFactors Fq n k| ≤
      ∑ _k ∈ Finset.Icc 1 n, C / (Fintype.card Fq : ℝ) :=
    Finset.sum_le_sum fun k _ ↦ by rw [abs_sub_comm]; exact hC Fq k
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hsum
  exact ((mul_le_mul_of_nonneg_left hsum (by norm_num)).trans_eq (by ring)).trans
    (div_le_div_of_nonneg_right (le_max_left _ _) (card_fq_pos Fq).le)

end Papers.arxiv_2008_05778

end
