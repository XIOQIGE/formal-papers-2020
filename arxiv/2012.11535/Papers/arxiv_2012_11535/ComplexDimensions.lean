module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel L. Lapidus, Hùng Lũ', Machiel van
   Frankenhuijsen, "$p$-adic fractal strings of arbitrary rational dimensions and Cantor
   strings", arXiv:2012.11535 (v1), https://arxiv.org/abs/2012.11535v1. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson
public import Mathlib.Analysis.Meromorphic.Order
public import Papers.arxiv_2012_11535.PadicFractalStrings

/-!
# Complex Dimensions, Geometric Zeta Functions, and Self-Similar $p$-Adic Strings

This module defines the complex dimensions (poles) of meromorphic geometric zeta functions attached
to $p$-adic fractal strings, proves the absence of complex dimensions in the closed half-plane
$\mathrm{Re}(s) \ge 1$ and the strict dimension bound $D_L < 1$ in the presence of an oscillatory
period, characterizes contracting similarities on $\mathbb{Z}_p$ as maps onto closed $p$-adic balls
of radius $p^{-k}$ ($k \ge 1$), and establishes $0 < D_L < 1$ for every self-similar $p$-adic
fractal string in $\mathbb{Z}_p$.

## Main declarations

* `Papers.arxiv_2012_11535.complexDimensions`,
  `Papers.arxiv_2012_11535.mem_complexDimensions_iff`,
  `Papers.arxiv_2012_11535.BallFamily.zetaSeries`,
  `Papers.arxiv_2012_11535.BallFamily.IsGeometricZeta`: Dirichlet-type geometric series,
  meromorphic geometric zeta functions, and complex dimensions.
* `Papers.arxiv_2012_11535.BallFamily.not_mem_complexDimensions_of_re_ge_one`,
  `Papers.arxiv_2012_11535.BallFamily.HasOscillatoryPeriod`,
  `Papers.arxiv_2012_11535.BallFamily.minkowskiDim_lt_one_of_hasOscillatoryPeriod`: absence of
  poles on $\mathrm{Re}(s) \ge 1$ and strict bound $D_L < 1$ under an oscillatory period.
* `Papers.arxiv_2012_11535.existsUnique_pow_of_isContractingSimilarity`,
  `Papers.arxiv_2012_11535.range_eq_closedBall_of_isContractingSimilarity`,
  `Papers.arxiv_2012_11535.toReal_localAddHaar_image_range_of_isContractingSimilarity`:
  contracting similarities on $\mathbb{Z}_p$ have ratio $p^{-k}$ ($k \ge 1$) and closed-ball
  ranges of Haar measure $p^{-k}$.
* `Papers.arxiv_2012_11535.BallFamily.IsSelfSimilar`,
  `Papers.arxiv_2012_11535.BallFamily.IsSelfSimilar.minkowskiDim_pos_and_lt_one`: self-similar
  $p$-adic fractal strings in $\mathbb{Z}_p$ and strict inequalities $0 < D_L < 1$.

## Source correspondence

* `arXiv:2012.11535v1`, Section 3, pp. 5--9 (geometric zeta functions, complex dimensions,
  oscillatory periods, and self-similar $p$-adic fractal strings in $\mathbb{Z}_p$) and
  Section 4, pp. 9--15 (Hutchinson iterated function systems on $\mathbb{Z}_p$).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2012_11535

/-! ### Geometric Zeta Functions, Complex Dimensions, and Oscillatory Period -/

/-- The set of complex dimensions (poles)
$\{\omega \in \mathbb{C} \mid \mathrm{ord}_\omega(\zeta) < 0\}$ of $\zeta : \mathbb{C} \to
\mathbb{C}$. -/
def complexDimensions (ζ : ℂ → ℂ) : Set ℂ := {ω : ℂ | meromorphicOrderAt ζ ω < 0}

theorem complexDimensions_def (ζ : ℂ → ℂ) :
    complexDimensions ζ = {ω : ℂ | meromorphicOrderAt ζ ω < 0} := rfl

@[simp, grind =] theorem mem_complexDimensions_iff {ζ : ℂ → ℂ} {ω : ℂ} :
    ω ∈ complexDimensions ζ ↔ meromorphicOrderAt ζ ω < 0 := Iff.rfl

namespace BallFamily

section ZetaAndComplexDimensions

variable {p : ℕ} [hp : Fact p.Prime]

/-- The Dirichlet-type geometric series $\sum_{i=0}^\infty \mu_p(B_i)^s$ of $L$ at $s \in
\mathbb{C}$. -/
noncomputable def zetaSeries (L : BallFamily p) (s : ℂ) : ℂ :=
  ∑' i : ℕ, (L.ballVolume i : ℂ) ^ s

theorem zetaSeries_def (L : BallFamily p) (s : ℂ) :
    L.zetaSeries s = ∑' i : ℕ, (L.ballVolume i : ℂ) ^ s := rfl

/-- Absolute convergence of `L.zetaSeries s` on $\mathrm{Re}(s) > D_L$. -/
theorem summable_norm_zetaSeries_term {L : BallFamily p} (hL : L.IsFractalString) {s : ℂ}
    (hs : L.minkowskiDim < s.re) : Summable (fun i : ℕ ↦ ‖(L.ballVolume i : ℂ) ^ s‖) := by
  rw [show (fun i : ℕ ↦ ‖(L.ballVolume i : ℂ) ^ s‖) = fun i ↦ L.ballVolume i ^ s.re from
    funext fun i ↦ Complex.norm_cpow_eq_rpow_re_of_pos (L.ballVolume_pos i) s]
  exact summable_rpow_of_minkowskiDim_lt hL hs

/-- Convergence of `L.zetaSeries s` in $\mathbb{C}$ for $\mathrm{Re}(s) > D_L$. -/
theorem summable_zetaSeries_term {L : BallFamily p} (hL : L.IsFractalString) {s : ℂ}
    (hs : L.minkowskiDim < s.re) : Summable (fun i : ℕ ↦ (L.ballVolume i : ℂ) ^ s) :=
  (summable_norm_zetaSeries_term hL hs).of_norm

/-- Uniform norm bound $\lVert \zeta_L(s) \rVert \le \sum_i \mu_p(B_i)$ on
$\{\mathrm{Re}(s) \ge 1\}$ whenever every ball of $L$ has volume at most $1$. -/
theorem norm_zetaSeries_le_tsum_ballVolume {L : BallFamily p} (hL : L.IsFractalString)
    (hle : ∀ i : ℕ, L.ballVolume i ≤ 1) {s : ℂ} (hs : 1 ≤ s.re) :
    ‖L.zetaSeries s‖ ≤ ∑' i : ℕ, L.ballVolume i := by
  have hterm (i : ℕ) : ‖(L.ballVolume i : ℂ) ^ s‖ ≤ L.ballVolume i := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (L.ballVolume_pos i) s]
    exact (Real.rpow_le_rpow_of_exponent_ge (L.ballVolume_pos i) (hle i) hs).trans_eq
      (Real.rpow_one _)
  have hsum_norm : Summable (fun i : ℕ ↦ ‖(L.ballVolume i : ℂ) ^ s‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hL.summable_ballVolume
  rw [zetaSeries_def]
  exact (norm_tsum_le_tsum_norm hsum_norm).trans
    (Summable.tsum_le_tsum hterm hsum_norm hL.summable_ballVolume)

/-- Uniform norm bound $\lVert \zeta_L(s) \rVert \le \sum_i \mu_p(B_i)$ on
$\{\mathrm{Re}(s) \ge 1\}$ for any $p$-adic fractal string in $\mathbb{Z}_p$. -/
theorem norm_zetaSeries_le_of_support_subset_unitBall {L : BallFamily p} (hL : L.IsFractalString)
    (hsub : L.support ⊆ Metric.closedBall 0 1) {s : ℂ} (hs : 1 ≤ s.re) :
    ‖L.zetaSeries s‖ ≤ ∑' i : ℕ, L.ballVolume i := by
  refine norm_zetaSeries_le_tsum_ballVolume hL (fun i ↦ ?_) hs
  have hbi : L.ball i ⊆ Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (-(0 : ℤ))) := by
    simpa using (subset_iUnion L.ball i).trans hsub
  have hmeas := measure_mono (μ := TauCeti.localAddHaar ℚ_[p]) hbi
  rw [localAddHaar_closedBall_padic, neg_zero, zpow_zero] at hmeas
  rw [ballVolume_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one hmeas

/-- A function $\zeta : \mathbb{C} \to \mathbb{C}$ is a geometric zeta function for $L$ if $\zeta$
is meromorphic on all of $\mathbb{C}$ and agrees with `L.zetaSeries` on $\mathrm{Re}(s) > D_L$. -/
def IsGeometricZeta (L : BallFamily p) (ζ : ℂ → ℂ) : Prop :=
  (∀ z : ℂ, MeromorphicAt ζ z) ∧ ∀ s : ℂ, L.minkowskiDim < s.re → ζ s = L.zetaSeries s

theorem isGeometricZeta_def (L : BallFamily p) (ζ : ℂ → ℂ) :
    L.IsGeometricZeta ζ =
      ((∀ z : ℂ, MeromorphicAt ζ z) ∧ ∀ s : ℂ, L.minkowskiDim < s.re → ζ s = L.zetaSeries s) := rfl

@[simp, grind =] theorem isGeometricZeta_iff {L : BallFamily p} {ζ : ℂ → ℂ} :
    L.IsGeometricZeta ζ ↔
      (∀ z : ℂ, MeromorphicAt ζ z) ∧ ∀ s : ℂ, L.minkowskiDim < s.re → ζ s = L.zetaSeries s :=
  Iff.rfl

/-- No $\omega \in \mathbb{C}$ with $\mathrm{Re}(\omega) \ge 1$ (in particular, neither $\omega = 1$
nor any $\omega$ with $\mathrm{Re}(\omega) > 1$) lies in `complexDimensions ζ` for a $p$-adic
fractal string $L$. -/
theorem not_mem_complexDimensions_of_re_ge_one {L : BallFamily p} {ζ : ℂ → ℂ} {ω : ℂ}
    (hL : L.IsFractalString) (hζ : L.IsGeometricZeta ζ) (hω : 1 ≤ ω.re) :
    ω ∉ complexDimensions ζ := by
  intro hmem
  have hcob := (tendsto_cobounded_iff_meromorphicOrderAt_neg (hζ.1 ω)).mpr hmem
  let R : ℝ := ω.re + 1
  let B : ℕ → ℝ := fun i ↦ max (L.ballVolume i) (L.ballVolume i ^ R)
  have hB_sum : Summable B := by
    have hev : ∀ᶠ i : ℕ in atTop, L.ballVolume i < 1 :=
      hL.summable_ballVolume.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one)
    refine hL.summable_ballVolume.congr_atTop ?_
    filter_upwards [hev] with i hi
    have hle : L.ballVolume i ^ R ≤ L.ballVolume i :=
      (Real.rpow_le_rpow_of_exponent_ge (L.ballVolume_pos i) hi.le
        (by change 1 ≤ ω.re + 1; linarith)).trans_eq (Real.rpow_one _)
    exact (max_eq_left hle).symm
  let z : ℕ → ℂ := fun n ↦ ω + Complex.ofReal (((n : ℝ) + 2)⁻¹)
  have hz_tend : Tendsto z atTop (𝓝[≠] ω) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within z ?_ ?_
    · have hr : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h0 : Tendsto (fun n : ℕ ↦ Complex.ofReal (((n : ℝ) + 2)⁻¹)) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hr
      simpa [z, add_zero] using tendsto_const_nhds.add h0
    · refine Eventually.of_forall fun n ↦ ?_
      simp only [z, Set.mem_compl_iff, Set.mem_singleton_iff, add_eq_left,
        Complex.ofReal_eq_zero, inv_eq_zero]; positivity
  obtain ⟨n, hn⟩ := ((tendsto_norm_cobounded_atTop.comp (hcob.comp hz_tend)).eventually
    (eventually_gt_atTop (∑' i : ℕ, B i))).exists
  have hre_gt : 1 < (z n).re := by
    simp only [z, Complex.add_re, Complex.ofReal_re]
    linarith [inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
  have hre_le : (z n).re ≤ R := by
    simp only [z, R, Complex.add_re, Complex.ofReal_re]
    linarith [inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ (n : ℝ) + 2)]
  have hterm_le (i : ℕ) : ‖(L.ballVolume i : ℂ) ^ (z n)‖ ≤ B i := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (L.ballVolume_pos i) (z n)]; dsimp [B]
    by_cases hle1 : L.ballVolume i ≤ 1
    · exact ((Real.rpow_le_rpow_of_exponent_ge (L.ballVolume_pos i) hle1 hre_gt.le).trans_eq
        (Real.rpow_one _)).trans (le_max_left _ _)
    · push Not at hle1
      exact (Real.rpow_le_rpow_of_exponent_le hle1.le hre_le).trans (le_max_right _ _)
  have hsum_zn := summable_norm_zetaSeries_term hL (hL.minkowskiDim_le_one.trans_lt hre_gt)
  have hbound : ‖ζ (z n)‖ ≤ ∑' i : ℕ, B i := by
    rw [hζ.2 (z n) (hL.minkowskiDim_le_one.trans_lt hre_gt), zetaSeries_def]
    exact (norm_tsum_le_tsum_norm hsum_zn).trans (Summable.tsum_le_tsum hterm_le hsum_zn hB_sum)
  change ∑' i : ℕ, B i < ‖ζ (z n)‖ at hn
  linarith

/-- A $p$-adic ball family $L$ has oscillatory period $\mathbf{p} > 0$ if $L$ admits a geometric
zeta function $\zeta$ whose poles are all simple and form $D_L + i n \mathbf{p}$ ($n \in
\mathbb{Z}$). -/
def HasOscillatoryPeriod (L : BallFamily p) (p_osc : ℝ) : Prop :=
  0 < p_osc ∧ ∃ ζ : ℂ → ℂ, L.IsGeometricZeta ζ ∧
    complexDimensions ζ =
      {ω : ℂ | ∃ n : ℤ, ω = (L.minkowskiDim : ℂ) + Complex.I * (n : ℂ) * (p_osc : ℂ)} ∧
    ∀ ω ∈ complexDimensions ζ, meromorphicOrderAt ζ ω = -1

theorem hasOscillatoryPeriod_def (L : BallFamily p) (p_osc : ℝ) :
    L.HasOscillatoryPeriod p_osc = (0 < p_osc ∧ ∃ ζ : ℂ → ℂ, L.IsGeometricZeta ζ ∧
      complexDimensions ζ =
        {ω : ℂ | ∃ n : ℤ, ω = (L.minkowskiDim : ℂ) + Complex.I * (n : ℂ) * (p_osc : ℂ)} ∧
      ∀ ω ∈ complexDimensions ζ, meromorphicOrderAt ζ ω = -1) := rfl

@[simp, grind =] theorem hasOscillatoryPeriod_iff {L : BallFamily p} {p_osc : ℝ} :
    L.HasOscillatoryPeriod p_osc ↔ 0 < p_osc ∧ ∃ ζ : ℂ → ℂ, L.IsGeometricZeta ζ ∧
      complexDimensions ζ =
        {ω : ℂ | ∃ n : ℤ, ω = (L.minkowskiDim : ℂ) + Complex.I * (n : ℂ) * (p_osc : ℂ)} ∧
      ∀ ω ∈ complexDimensions ζ, meromorphicOrderAt ζ ω = -1 := Iff.rfl

/-- Every $p$-adic fractal string admitting an oscillatory period satisfies $D_L < 1$. -/
theorem minkowskiDim_lt_one_of_hasOscillatoryPeriod {L : BallFamily p} {p_osc : ℝ}
    (hL : L.IsFractalString) (hosc : L.HasOscillatoryPeriod p_osc) : L.minkowskiDim < 1 := by
  obtain ⟨_, ζ, hζ, hdims, _⟩ := hosc
  refine lt_of_le_of_ne hL.minkowskiDim_le_one fun heq ↦ ?_
  exact not_mem_complexDimensions_of_re_ge_one hL hζ
    (by simp [heq] : 1 ≤ ((L.minkowskiDim : ℂ)).re) (hdims ▸ ⟨0, by simp⟩)

end ZetaAndComplexDimensions

end BallFamily

/-! ### Ultrametric Contracting Similarities on $\mathbb{Z}_p$ and Self-Similar Strings -/

section ContractingSimilarity

variable {p : ℕ} [hp : Fact p.Prime]

private lemma surjective_of_isometry (ι : ℤ_[p] → ℤ_[p]) (hι : Isometry ι) :
    Function.Surjective ι := by
  have hclosed : IsClosed (Set.range ι) := (isCompact_range hι.continuous).isClosed
  suffices hdense : DenseRange ι by
    rw [← Set.range_eq_univ, ← hclosed.closure_eq]; exact hdense.closure_eq
  rw [Metric.denseRange_iff]
  intro y ε hε
  obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p hε
  let F : ZMod (p ^ n) → ZMod (p ^ n) := fun a ↦ PadicInt.toZModPow n (ι (a.val : ℤ_[p]))
  have hF_inj : Function.Injective F := by
    intro a b hab
    have hker : ι (a.val : ℤ_[p]) - ι (b.val : ℤ_[p]) ∈ RingHom.ker (PadicInt.toZModPow n) := by
      rw [RingHom.mem_ker, map_sub, sub_eq_zero]; exact hab
    rw [PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow] at hker
    have hdist : ‖(a.val : ℤ_[p]) - (b.val : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
      rw [← dist_eq_norm, ← hι.dist_eq, dist_eq_norm]; exact hker
    rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub,
      map_natCast, map_natCast, sub_eq_zero] at hdist
    have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
    simpa [ZMod.natCast_zmod_val] using hdist
  obtain ⟨a, ha⟩ := Finite.surjective_of_injective hF_inj (PadicInt.toZModPow n y)
  refine ⟨(a.val : ℤ_[p]), ?_⟩
  rw [dist_comm, dist_eq_norm]
  refine lt_of_le_of_lt ?_ hn
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub,
    sub_eq_zero]
  exact ha

/-- Every contracting similarity $\varphi : \mathbb{Z}_p \to \mathbb{Z}_p$ with ratio $r$ satisfies
$r = p^{-k}$ for a unique integer $k \ge 1$. -/
theorem existsUnique_pow_of_isContractingSimilarity {r : ℝ} {φ : ℤ_[p] → ℤ_[p]}
    (hφ : Dynamics.IsContractingSimilarity r φ) :
    ∃! k : ℕ, 1 ≤ k ∧ r = (p : ℝ) ^ (-(k : ℤ)) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hdist10 : dist (φ 1) (φ 0) = r := by rw [hφ.dist_eq, dist_zero_right, norm_one, mul_one]
  let z : ℚ_[p] := (φ 1 : ℚ_[p]) - (φ 0 : ℚ_[p])
  have hz_norm : ‖z‖ = r := by rw [← hdist10]; rfl
  have hz_ne : z ≠ 0 := fun h0 ↦ hφ.pos.ne' (by rw [← hz_norm, h0, norm_zero])
  have hr_eq : r = (p : ℝ) ^ (-z.valuation) := by
    rw [← hz_norm, Padic.norm_eq_zpow_neg_valuation hz_ne]
  have hval_pos : 1 ≤ z.valuation := by
    have hlt : (p : ℝ) ^ (-z.valuation) < (p : ℝ) ^ (0 : ℤ) := by simpa [hr_eq] using hφ.lt_one
    have hneg : -z.valuation < 0 := (zpow_lt_zpow_iff_right₀ hp1).mp hlt
    omega
  refine ⟨z.valuation.toNat, ⟨by omega, by rw [hr_eq, Int.toNat_of_nonneg (by omega)]⟩, ?_⟩
  rintro k ⟨_, rfl⟩
  have hinj := (zpow_right_inj₀ (zero_lt_one.trans hp1) hp1.ne').mp hr_eq
  omega

/-- The range of any contracting similarity $\varphi : \mathbb{Z}_p \to \mathbb{Z}_p$ with ratio $r$
is the closed metric ball $\overline{B}(\varphi(0), r) \subseteq \mathbb{Z}_p$. -/
theorem range_eq_closedBall_of_isContractingSimilarity {r : ℝ} {φ : ℤ_[p] → ℤ_[p]}
    (hφ : Dynamics.IsContractingSimilarity r φ) :
    Set.range φ = Metric.closedBall (φ 0) r := by
  obtain ⟨k, ⟨_, rfl⟩, _⟩ := existsUnique_pow_of_isContractingSimilarity hφ
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hsub : Set.range φ ⊆ Metric.closedBall (φ 0) ((p : ℝ) ^ (-(k : ℤ))) := by
    rintro _ ⟨x, rfl⟩; rw [Metric.mem_closedBall, hφ.dist_eq, dist_zero_right]
    exact mul_le_of_le_one_right (zpow_pos hp0 _).le (PadicInt.norm_le_one x)
  have hdvd (x : ℤ_[p]) : ∃ u : ℤ_[p], (p : ℤ_[p]) ^ k * u = φ x - φ 0 := by
    have hmem : φ x ∈ Metric.closedBall (φ 0) ((p : ℝ) ^ (-(k : ℤ))) := hsub ⟨x, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow,
      Ideal.mem_span_singleton] at hmem
    obtain ⟨u, hu⟩ := hmem; exact ⟨u, hu.symm⟩
  choose ι hι using hdvd
  have hpk_norm : ‖((p : ℤ_[p]) ^ k)‖ = (p : ℝ) ^ (-(k : ℤ)) := by
    rw [norm_pow, PadicInt.norm_p, inv_pow, zpow_neg, zpow_natCast]
  have hι_isom : Isometry ι := Isometry.of_dist_eq fun x y ↦ by
    refine mul_left_cancel₀ (zpow_pos hp0 (-k : ℤ)).ne' ?_
    calc (p : ℝ) ^ (-(k : ℤ)) * dist (ι x) (ι y)
        = ‖(p : ℤ_[p]) ^ k * (ι x - ι y)‖ := by rw [dist_eq_norm, norm_mul, hpk_norm]
      _ = ‖(φ x - φ 0) - (φ y - φ 0)‖ := by rw [mul_sub, hι x, hι y]
      _ = dist (φ x) (φ y) := by rw [sub_sub_sub_cancel_right, dist_eq_norm]
      _ = (p : ℝ) ^ (-(k : ℤ)) * dist x y := hφ.dist_eq x y
  refine Subset.antisymm hsub fun y hy ↦ ?_
  rw [Metric.mem_closedBall, dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow,
    Ideal.mem_span_singleton] at hy
  obtain ⟨v, hv⟩ := hy; obtain ⟨x, hx⟩ := surjective_of_isometry ι hι_isom v
  exact ⟨x, sub_left_inj.mp (by rw [← hι x, hx, ← hv])⟩

/-- Coercing $\overline{B}(a, r) \subseteq \mathbb{Z}_p$ ($r \le 1$) to $\mathbb{Q}_p$ gives
$\overline{B}(a, r) \subseteq \mathbb{Q}_p$. -/
theorem image_coe_closedBall {a : ℤ_[p]} {r : ℝ} (hr : r ≤ 1) :
    (fun x : ℤ_[p] ↦ (x : ℚ_[p])) '' Metric.closedBall a r = Metric.closedBall (a : ℚ_[p]) r := by
  ext z; simp only [Set.mem_image, Metric.mem_closedBall]
  refine ⟨fun ⟨x, hx, hxz⟩ ↦ hxz ▸ hx, fun hz ↦ ?_⟩
  have hz1 : ‖z‖ ≤ 1 := by
    have htri := IsUltrametricDist.dist_triangle_max z (a : ℚ_[p]) 0
    rw [dist_zero_right, dist_zero_right] at htri
    exact htri.trans (max_le (hz.trans hr) (PadicInt.norm_le_one a))
  exact ⟨⟨z, hz1⟩, hz, rfl⟩

/-- The normalized additive Haar measure on $\mathbb{Q}_p$ of the embedded image of any contracting
similarity $\varphi : \mathbb{Z}_p \to \mathbb{Z}_p$ with ratio $r$ equals $r$. -/
theorem toReal_localAddHaar_image_range_of_isContractingSimilarity {r : ℝ} {φ : ℤ_[p] → ℤ_[p]}
    (hφ : Dynamics.IsContractingSimilarity r φ) :
    (TauCeti.localAddHaar ℚ_[p] (((↑) : ℤ_[p] → ℚ_[p]) '' Set.range φ)).toReal = r := by
  obtain ⟨k, ⟨_, hr_eq⟩, _⟩ := existsUnique_pow_of_isContractingSimilarity hφ
  let coeZ : ℤ_[p] → ℚ_[p] := fun x ↦ (x : ℚ_[p])
  change (TauCeti.localAddHaar ℚ_[p] (coeZ '' Set.range φ)).toReal = r
  rw [range_eq_closedBall_of_isContractingSimilarity hφ, image_coe_closedBall hφ.lt_one.le,
    hr_eq, localAddHaar_closedBall_padic, ENNReal.toReal_ofReal (hr_eq ▸ hφ.pos.le)]

end ContractingSimilarity

namespace BallFamily

section SelfSimilar

variable {p : ℕ} [hp : Fact p.Prime]

private lemma prime_one_lt_real_ss : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
private lemma prime_pos_real_ss : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans (prime_one_lt_real_ss)

/-- A $p$-adic ball family $L$ is a self-similar $p$-adic fractal string in $\mathbb{Z}_p$ if $L$ is
a $p$-adic fractal string supported in $\overline{B}(0, 1) = \mathbb{Z}_p$ and there exists an
iterated function system of $N \ge 2$ contracting similarities $\varphi_j : \mathbb{Z}_p \to
\mathbb{Z}_p$ with pairwise disjoint ranges, nonempty complement in $\mathbb{Z}_p$, Hutchinson
attractor equal to the complement of $L$ in $\mathbb{Z}_p$, and Moran summability threshold
$\sum_i \mu_p(B_i)^\sigma < \infty \iff \sum_{j=1}^N r_j^\sigma < 1$ for all $\sigma \ge 0$. -/
def IsSelfSimilar (L : BallFamily p) : Prop :=
  L.IsFractalString ∧ L.support ⊆ Metric.closedBall 0 1 ∧
    ∃ (N : ℕ) (hN : 2 ≤ N) (r : Fin N → ℝ) (φ : Fin N → ℤ_[p] → ℤ_[p])
      (hsim : ∀ j, Dynamics.IsContractingSimilarity (r j) (φ j)),
      have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
      Pairwise (fun j₁ j₂ ↦ Disjoint (Set.range (φ j₁)) (Set.range (φ j₂))) ∧
      (Set.univ \ ⋃ j, Set.range (φ j)).Nonempty ∧
      (((↑) : ℤ_[p] → ℚ_[p]) ⁻¹' L.support)ᶜ =
        ((Dynamics.isHyperbolicIFS_of_isContractingSimilarity hsim).attractor : Set ℤ_[p]) ∧
      ∀ σ : ℝ, 0 ≤ σ → (Summable (fun i ↦ L.ballVolume i ^ σ) ↔ ∑ j : Fin N, r j ^ σ < 1)

theorem isSelfSimilar_def (L : BallFamily p) :
    L.IsSelfSimilar = (L.IsFractalString ∧ L.support ⊆ Metric.closedBall 0 1 ∧
      ∃ (N : ℕ) (hN : 2 ≤ N) (r : Fin N → ℝ) (φ : Fin N → ℤ_[p] → ℤ_[p])
        (hsim : ∀ j, Dynamics.IsContractingSimilarity (r j) (φ j)),
        have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
        Pairwise (fun j₁ j₂ ↦ Disjoint (Set.range (φ j₁)) (Set.range (φ j₂))) ∧
        (Set.univ \ ⋃ j, Set.range (φ j)).Nonempty ∧
        (((↑) : ℤ_[p] → ℚ_[p]) ⁻¹' L.support)ᶜ =
          ((Dynamics.isHyperbolicIFS_of_isContractingSimilarity hsim).attractor : Set ℤ_[p]) ∧
        ∀ σ : ℝ, 0 ≤ σ →
          (Summable (fun i ↦ L.ballVolume i ^ σ) ↔ ∑ j : Fin N, r j ^ σ < 1)) := rfl

@[simp, grind =] theorem isSelfSimilar_iff {L : BallFamily p} :
    L.IsSelfSimilar ↔ L.IsFractalString ∧ L.support ⊆ Metric.closedBall 0 1 ∧
      ∃ (N : ℕ) (hN : 2 ≤ N) (r : Fin N → ℝ) (φ : Fin N → ℤ_[p] → ℤ_[p])
        (hsim : ∀ j, Dynamics.IsContractingSimilarity (r j) (φ j)),
        have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
        Pairwise (fun j₁ j₂ ↦ Disjoint (Set.range (φ j₁)) (Set.range (φ j₂))) ∧
        (Set.univ \ ⋃ j, Set.range (φ j)).Nonempty ∧
        (((↑) : ℤ_[p] → ℚ_[p]) ⁻¹' L.support)ᶜ =
          ((Dynamics.isHyperbolicIFS_of_isContractingSimilarity hsim).attractor : Set ℤ_[p]) ∧
        ∀ σ : ℝ, 0 ≤ σ →
          (Summable (fun i ↦ L.ballVolume i ^ σ) ↔ ∑ j : Fin N, r j ^ σ < 1) := Iff.rfl

/-- Every self-similar $p$-adic fractal string in $\mathbb{Z}_p$ satisfies $0 < D_L < 1$. -/
theorem IsSelfSimilar.minkowskiDim_pos_and_lt_one {L : BallFamily p} (hL : L.IsSelfSimilar) :
    0 < L.minkowskiDim ∧ L.minkowskiDim < 1 := by
  obtain ⟨hfs, _, N, hN, r, φ, hsim, hdisj, hgap, _, hcrit⟩ := hL
  let F : ℝ → ℝ := fun σ ↦ ∑ j : Fin N, r j ^ σ
  have hr_ne (j : Fin N) : r j ≠ 0 := (hsim j).pos.ne'
  have hF_cont : Continuous F := by dsimp only [F]; fun_prop (disch := exact hr_ne _)
  constructor
  · have hF0 : (1 : ℝ) < F 0 := by
      simp only [F, Real.rpow_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      exact_mod_cast lt_of_lt_of_le one_lt_two hN
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousAt_iff.mp hF_cont.continuousAt ((F 0 - 1) / 2) (by linarith)
    refine lt_of_lt_of_le (half_pos hδ_pos) ?_
    by_contra! hlt
    have hsum := summable_rpow_of_minkowskiDim_lt hfs hlt
    have hFσ := hδ (by rw [Real.dist_eq, sub_zero, abs_of_nonneg (half_pos hδ_pos).le]; linarith)
    rw [Real.dist_eq] at hFσ
    exact (by linarith [abs_lt.mp hFσ] : 1 ≤ F (δ / 2)).not_gt
      ((hcrit (δ / 2) (half_pos hδ_pos).le).mp hsum)
  · obtain ⟨x₀, -, hx₀⟩ := hgap
    have hclosed : IsClosed (⋃ j : Fin N, Set.range (φ j)) := isClosed_iUnion_of_finite fun j ↦
      (range_eq_closedBall_of_isContractingSimilarity (hsim j)) ▸ Metric.isClosed_closedBall
    obtain ⟨ε, hε, hball_sub⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl x₀ hx₀
    obtain ⟨m, hm⟩ := PadicInt.exists_pow_neg_lt p hε
    let coeZ : ℤ_[p] → ℚ_[p] := fun x ↦ (x : ℚ_[p])
    let B₀ : Set ℚ_[p] := Metric.closedBall (coeZ x₀) ((p : ℝ) ^ (-((m + 1 : ℕ) : ℤ)))
    let E : Fin N → Set ℚ_[p] := fun j ↦ coeZ '' Set.range (φ j)
    have hE_eq (j : Fin N) : E j = Metric.closedBall (coeZ (φ j 0)) (r j) := by
      dsimp [E, coeZ]
      rw [range_eq_closedBall_of_isContractingSimilarity (hsim j),
        image_coe_closedBall (hsim j).lt_one.le]
    have hE_meas (j : Fin N) : MeasurableSet (E j) :=
      hE_eq j ▸ Metric.isClosed_closedBall.measurableSet
    have hE_disj : Pairwise (fun j₁ j₂ ↦ Disjoint (E j₁) (E j₂)) :=
      fun j₁ j₂ hj ↦ Disjoint.image (hdisj hj) (fun _ _ _ _ h ↦ PadicInt.coe_inj.mp h)
        (subset_univ _) (subset_univ _)
    have hEB₀_disj : Disjoint (⋃ j : Fin N, E j) B₀ := by
      rw [Set.disjoint_left]; rintro z hz hB₀; obtain ⟨j, y, hy, rfl⟩ := Set.mem_iUnion.mp hz
      have hy_ball : y ∈ Metric.ball x₀ ε := by
        rw [Metric.mem_ball]
        have hle : dist y x₀ ≤ (p : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) := hB₀
        have hmono : (p : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) ≤ (p : ℝ) ^ (-(m : ℤ)) :=
          zpow_le_zpow_right₀ prime_one_lt_real_ss.le (by omega)
        exact (hle.trans hmono).trans_lt hm
      exact hball_sub hy_ball (Set.mem_iUnion.mpr ⟨j, hy⟩)
    have hB₀_sub : B₀ ⊆ Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (-(0 : ℤ))) := by
      have hr_le : (p : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) ≤ 1 :=
        zpow_le_one_of_nonpos₀ prime_one_lt_real_ss.le (by omega)
      change Metric.closedBall (x₀ : ℚ_[p]) ((p : ℝ) ^ (-((m + 1 : ℕ) : ℤ))) ⊆ _
      rw [← image_coe_closedBall (a := x₀) hr_le]
      rintro _ ⟨y, _, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, neg_zero, zpow_zero]
      exact PadicInt.norm_le_one y
    have hE_sub (j : Fin N) : E j ⊆ Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (-(0 : ℤ))) := by
      rintro _ ⟨y, _, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, neg_zero, zpow_zero]; exact PadicInt.norm_le_one y
    have hmeas_le := measure_mono (μ := TauCeti.localAddHaar ℚ_[p])
      (union_subset (iUnion_subset hE_sub) hB₀_sub)
    rw [measure_union hEB₀_disj Metric.isClosed_closedBall.measurableSet,
      measure_iUnion hE_disj hE_meas, localAddHaar_closedBall_padic,
      localAddHaar_closedBall_padic, neg_zero, zpow_zero, ENNReal.ofReal_one,
      tsum_fintype] at hmeas_le
    have hE_vol (j : Fin N) : TauCeti.localAddHaar ℚ_[p] (E j) = ENNReal.ofReal (r j) := by
      have hfin : TauCeti.localAddHaar ℚ_[p] (E j) ≠ ⊤ := by
        rw [hE_eq]
        obtain ⟨k, ⟨_, hrek⟩, _⟩ := existsUnique_pow_of_isContractingSimilarity (hsim j)
        rw [hrek, localAddHaar_closedBall_padic]; exact ENNReal.ofReal_ne_top
      rw [← ENNReal.ofReal_toReal hfin]
      exact congrArg ENNReal.ofReal
        (toReal_localAddHaar_image_range_of_isContractingSimilarity (hsim j))
    simp_rw [hE_vol] at hmeas_le
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ (hsim j).pos.le),
      ← ENNReal.ofReal_add (Finset.sum_nonneg fun j _ ↦ (hsim j).pos.le)
        (zpow_pos prime_pos_real_ss _).le, ← ENNReal.ofReal_one] at hmeas_le
    have hreal_le := (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hmeas_le
    have hpos_m : 0 < (p : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) := zpow_pos prime_pos_real_ss _
    have hF1 : F 1 < 1 := by simp only [F, Real.rpow_one]; linarith
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousAt_iff.mp (hF_cont.continuousAt (x := 1)) ((1 - F 1) / 2) (by linarith)
    let σ₀ : ℝ := max (1 / 2) (1 - δ / 2)
    have hσ₀_pos : 0 < σ₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hσ₀_lt : σ₀ < 1 := max_lt (by norm_num) (by linarith)
    have hdist_lt : dist σ₀ 1 < δ := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      linarith [le_max_right (1 / 2) (1 - δ / 2)]
    have hFσ₀ := hδ hdist_lt
    rw [Real.dist_eq] at hFσ₀
    have hFσ₀_lt : F σ₀ < 1 := by
      have := (abs_lt.mp hFσ₀).2
      linarith
    have hsum₀ := (hcrit σ₀ hσ₀_pos.le).mpr hFσ₀_lt
    have hle_σ₀ : L.minkowskiDim ≤ σ₀ := by
      by_contra! hgt
      exact not_summable_rpow_of_lt_minkowskiDim hσ₀_pos.le hgt hsum₀
    exact hle_σ₀.trans_lt hσ₀_lt

end SelfSimilar

end BallFamily

end Papers.arxiv_2012_11535
