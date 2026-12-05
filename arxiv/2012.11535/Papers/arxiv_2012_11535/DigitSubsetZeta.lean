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

public import Papers.arxiv_2012_11535.ArchimedeanCantorSmith
public import Papers.arxiv_2012_11535.DigitSubsetString
public import TauCeti.Analysis.Contour.Residue.SimplePole

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Geometric Zeta Functions, Rational-Dimension $p$-Adic Strings, and Cantor Correspondences

This module establishes meromorphic geometric zeta functions, vertical-line simple complex
dimensions, simple-pole residues, and density in $\mathbb{Z}_p$ for `digitSubsetString`,
specializes them to `diagonalHalfString`, constructs the norm-shell string `unitDimShellString` of
dimension $1$, proves rational and logarithmic dimension realizations across $[0, 1]$ with boundary
counterexamples, and develops the $p$-adic Cantor strings $\mathcal{CS}_p$, sets $\mathcal{C}_p$,
and correspondences with $\mathcal{C}_p^*$ and $\mathcal{CS}_p^*$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2012_11535.isGeometricZeta_digitSubsetString`,
  `Papers.arxiv_2012_11535.complexDimensions_digitSubsetZeta`,
  `Papers.arxiv_2012_11535.residue_digitSubsetZeta_of_mem_complexDimensions`,
  `Papers.arxiv_2012_11535.residue_digitSubsetZeta_eq_cpow_form`,
  `Papers.arxiv_2012_11535.dense_preimage_coe_support_digitSubsetString`: zeta series, poles,
  simple-pole residues, and density in $\mathbb{Z}_p$.
* `Papers.arxiv_2012_11535.diagonalHalfZeta_eq`,
  `Papers.arxiv_2012_11535.exists_selfSimilar_half_dim`,
  `Papers.arxiv_2012_11535.unitDimShellString`,
  `Papers.arxiv_2012_11535.exists_fractalString_half_log_dim_iff`,
  `Papers.arxiv_2012_11535.exists_selfSimilar_rat_dim`,
  `Papers.arxiv_2012_11535.exists_fractalString_rat_dim`: dimension-$1/2$ diagonal string,
  dimension-$1$ shell string, and rational/logarithmic dimension realizations.
* `Papers.arxiv_2012_11535.support_twoAdicCantorString_eq_iUnion`,
  `Papers.arxiv_2012_11535.cantorZeta_eq_of_two_lt`,
  `Papers.arxiv_2012_11535.mem_padicCantorSet_iff_exists_even_hasSum`,
  `Papers.arxiv_2012_11535.archimedeanCantorHomeomorphPadic`,
  `Papers.arxiv_2012_11535.cantorComponentEquivBall`,
  `Papers.arxiv_2012_11535.symmetricCantorString`: $p$-adic Cantor strings and archimedean
  homeomorphic and length-spectrum correspondences.

## Source correspondence and errata

* `arXiv:2012.11535v1`, Section 3 (, Corollary 3.2, ,
  Remark 3.4, lines 285--434) and Section 4--Section 4.2 (Lemma 4.1, Remark 4.2, Theorem 4.3,
  , Remark 4.5, Lemmas 4.6--4.7, lines 486--596 and 687--749).
* In Corollary 3.2 (line 339), dimension $\frac{1}{2}\log_p v$ is realizable iff $v \le p^2$
  (`exists_fractalString_half_log_dim_iff`), and oscillatory period $\pi / \log p$ via two-digit
  blocks requires $1 \le v < p^2$. In  (lines 388--391), every $k / m \in
  [0, 1]$ is realized (`exists_fractalString_rat_dim`), while oscillatory period requires $k < m$
  and self-similarity requires $1 \le k < m$.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2012_11535

private lemma prime_one_lt_real_z (p : ℕ) [hp : Fact p.Prime] : (1 : ℝ) < (p : ℝ) := by
  exact_mod_cast hp.out.one_lt

private lemma prime_pos_real_z (p : ℕ) [Fact p.Prime] : (0 : ℝ) < (p : ℝ) :=
  zero_lt_one.trans (prime_one_lt_real_z p)

/-! ### Part 1: Meromorphic Geometric Zeta Functions, Complex Dimensions, Residues, and Density -/

section GeneralDigitSubsetZeta

variable (p m : ℕ) [hp : Fact p.Prime]

private lemma cpow_mul_eq_exp_log (s : ℂ) :
    (p : ℂ) ^ ((m : ℂ) * s) = Complex.exp ((((m : ℝ) * Real.log (p : ℝ) : ℝ) : ℂ) * s) := by
  rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hp.out.ne_zero),
    ← Complex.ofReal_natCast p, ← Complex.ofReal_log (prime_pos_real_z p).le]
  congr 1; push_cast; ring

private lemma analyticAt_digitSubsetDen (v : ℕ) (z : ℂ) :
    AnalyticAt ℂ (fun s : ℂ ↦ (p : ℂ) ^ ((m : ℂ) * s) - (v : ℂ)) z := by
  rw [show (fun s : ℂ ↦ (p : ℂ) ^ ((m : ℂ) * s) - (v : ℂ)) =
      fun s ↦ Complex.exp ((((m : ℝ) * Real.log (p : ℝ) : ℝ) : ℂ) * s) - (v : ℂ) from
    funext fun s ↦ by rw [cpow_mul_eq_exp_log p m s]]
  fun_prop

/-- `digitSubsetZeta p m v` is meromorphic at every point $z \in \mathbb{C}$. -/
theorem meromorphicAt_digitSubsetZeta (v : ℕ) (z : ℂ) :
    MeromorphicAt (digitSubsetZeta p m v) z := by
  rw [show digitSubsetZeta p m v =
      fun s ↦ ((p ^ m : ℂ) - (v : ℂ)) / ((p : ℂ) ^ ((m : ℂ) * s) - (v : ℂ)) from
    funext (digitSubsetZeta_def p m v)]
  exact analyticAt_const.meromorphicAt.div (analyticAt_digitSubsetDen p m v z).meromorphicAt

/-- `digitSubsetZeta p m S.card` is the geometric zeta function of `digitSubsetString`. -/
theorem isGeometricZeta_digitSubsetString (S : Finset (Fin (p ^ m)))
    (hS_ne : S.Nonempty) (hS_lt : S.card < p ^ m) :
    (digitSubsetString p m S hS_ne hS_lt).IsGeometricZeta (digitSubsetZeta p m S.card) := by
  refine ⟨meromorphicAt_digitSubsetZeta p m S.card, fun s hs ↦ ?_⟩
  have hfs := isFractalString_digitSubsetString p m S hS_ne hS_lt
  rw [BallFamily.zetaSeries_def, tsum_digitSubsetString_of_level p m S hS_ne hS_lt
    (fun v : ℝ ↦ (v : ℂ) ^ s) (BallFamily.summable_zetaSeries_term hfs hs)]
  let w_p : ℂ := (p : ℂ) ^ (-((m : ℂ) * s))
  have hwp_inv : w_p = ((p : ℂ) ^ ((m : ℂ) * s))⁻¹ := Complex.cpow_neg _ _
  have hlevel : (fun n : ℕ ↦ (S.card ^ n * (p ^ m - S.card)) •
        ((((p : ℝ) ^ (-(m : ℤ))) ^ (n + 1) : ℝ) : ℂ) ^ s) =
      fun n : ℕ ↦ (((p ^ m : ℂ) - (S.card : ℂ)) * w_p) * ((S.card : ℂ) * w_p) ^ n := by
    ext n
    have hr_pos : 0 < ((p : ℝ) ^ (-(m : ℤ))) ^ (n + 1) :=
      pow_pos (zpow_pos (prime_pos_real_z p) _) _
    have hpow_c : ((((p : ℝ) ^ (-(m : ℤ))) ^ (n + 1) : ℝ) : ℂ) ^ s = w_p ^ (n + 1) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne'),
        ← Complex.ofReal_log hr_pos.le, Real.log_pow, Real.log_zpow]; dsimp [w_p]
      rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hp.out.ne_zero),
        ← Complex.exp_nat_mul, ← Complex.ofReal_natCast p,
        ← Complex.ofReal_log (prime_pos_real_z p).le]
      congr 1; push_cast; ring
    rw [hpow_c, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hS_lt.le, Nat.cast_pow,
      pow_succ', mul_pow]; ring
  have hnorm_lt : ‖(S.card : ℂ) * w_p‖ < 1 := by
    rw [norm_mul, Complex.norm_natCast]; dsimp [w_p]
    rw [← Complex.ofReal_natCast p, Complex.norm_cpow_eq_rpow_re_of_pos (prime_pos_real_z p)]
    have hlt := (summable_digitSubsetString_rpow_iff p m S hS_ne hS_lt s.re).mp
      (BallFamily.summable_rpow_of_minkowskiDim_lt hfs hs)
    have heq_r : ((p : ℝ) ^ (-(m : ℤ))) ^ s.re = (p : ℝ) ^ (-((m : ℂ) * s)).re := by
      simp only [Complex.neg_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul,
        sub_zero]
      rw [zpow_neg, zpow_natCast, Real.inv_rpow (pow_pos (prime_pos_real_z p) m).le,
        ← Real.rpow_natCast, ← Real.rpow_mul (prime_pos_real_z p).le,
        Real.rpow_neg (prime_pos_real_z p).le]
    rwa [← heq_r]
  rw [hlevel, tsum_mul_left, tsum_geometric_of_norm_lt_one hnorm_lt, digitSubsetZeta_def, hwp_inv]
  have hpms_ne : (p : ℂ) ^ ((m : ℂ) * s) ≠ 0 :=
    cpow_mul_eq_exp_log p m s ▸ Complex.exp_ne_zero _
  have hden_ne : (p : ℂ) ^ ((m : ℂ) * s) - (S.card : ℂ) ≠ 0 := fun h0 ↦ hnorm_lt.ne <| by
    rw [hwp_inv, ← sub_eq_zero.mp h0, mul_inv_cancel₀ hpms_ne, norm_one]
  field_simp [hpms_ne, hden_ne]

private lemma digitSubsetDen_eq_zero_iff (S : Finset (Fin (p ^ m)))
    (hS_ne : S.Nonempty) (hS_lt : S.card < p ^ m) (ω : ℂ) :
    (p : ℂ) ^ ((m : ℂ) * ω) - (S.card : ℂ) = 0 ↔
      ∃ n : ℤ, ω = ((digitSubsetString p m S hS_ne hS_lt).minkowskiDim : ℂ) +
        Complex.I * (n : ℂ) * ((2 * Real.pi / ((m : ℝ) * Real.log (p : ℝ)) : ℝ) : ℂ) := by
  have hm : 0 < m := pos_of_nonempty_of_card_lt p m hS_ne hS_lt
  let lam_r : ℝ := (m : ℝ) * Real.log (p : ℝ)
  have hlam_pos : 0 < lam_r :=
    mul_pos (Nat.cast_pos.mpr hm) (Real.log_pos (prime_one_lt_real_z p))
  have hlam_ne : (lam_r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam_pos.ne'
  let D : ℝ := (digitSubsetString p m S hS_ne hS_lt).minkowskiDim
  have hv_exp : (S.card : ℂ) = Complex.exp ((lam_r : ℂ) * (D : ℂ)) := by
    have h1 : lam_r * D = Real.log (S.card : ℝ) := by
      dsimp [D, lam_r]; rw [minkowskiDim_digitSubsetString, mul_div_cancel₀ _ hlam_pos.ne']
    rw [← Complex.ofReal_natCast S.card, ← Real.exp_log (Nat.cast_pos.mpr hS_ne.card_pos),
      Complex.ofReal_exp, ← h1, Complex.ofReal_mul]
  rw [sub_eq_zero, cpow_mul_eq_exp_log p m ω, hv_exp, Complex.exp_eq_exp_iff_exists_int]
  have hdiv : (lam_r : ℂ) * ((2 * Real.pi / lam_r : ℝ) : ℂ) = (2 * Real.pi : ℂ) := by
    push_cast; exact mul_div_cancel₀ _ hlam_ne
  refine exists_congr fun n ↦ ⟨fun h ↦ mul_left_cancel₀ hlam_ne ?_, fun h ↦ ?_⟩
  · rw [h]; linear_combination (Complex.I * (n : ℂ)) * hdiv.symm
  · rw [h]; linear_combination (Complex.I * (n : ℂ)) * hdiv

private lemma tendsto_sub_mul_digitSubsetZeta_of_den_eq_zero {S : Finset (Fin (p ^ m))}
    (hS_ne : S.Nonempty) (hS_lt : S.card < p ^ m) {ω : ℂ}
    (hden0 : (p : ℂ) ^ ((m : ℂ) * ω) - (S.card : ℂ) = 0) :
    Tendsto (fun z : ℂ ↦ (z - ω) * digitSubsetZeta p m S.card z) (𝓝[≠] ω)
      (𝓝 ((((p ^ m : ℝ) / (S.card : ℝ) - 1 : ℝ) : ℂ) /
        (((m : ℝ) * Real.log (p : ℝ) : ℝ) : ℂ))) := by
  have hm : 0 < m := pos_of_nonempty_of_card_lt p m hS_ne hS_lt
  let lam : ℂ := (((m : ℝ) * Real.log (p : ℝ) : ℝ) : ℂ)
  have hlam_ne : lam ≠ 0 := Complex.ofReal_ne_zero.mpr
    (mul_pos (Nat.cast_pos.mpr hm) (Real.log_pos (prime_one_lt_real_z p))).ne'
  have hv_ne : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hS_ne.card_pos.ne'
  have hexp_ω : Complex.exp (lam * ω) = (S.card : ℂ) :=
    (cpow_mul_eq_exp_log p m ω).symm.trans (sub_eq_zero.mp hden0)
  let den : ℂ → ℂ := fun z ↦ Complex.exp (lam * z) - (S.card : ℂ)
  have hderiv : HasDerivAt den (lam * (S.card : ℂ)) ω := by
    have hd1 : HasDerivAt (fun z : ℂ ↦ lam * z) lam ω := by
      simpa using (hasDerivAt_id ω).const_mul lam
    have h2 := hd1.cexp.sub_const (S.card : ℂ)
    rw [hexp_ω, mul_comm] at h2; exact h2
  have hslope : Tendsto (fun z : ℂ ↦ (z - ω)⁻¹ * den z) (𝓝[≠] ω) (𝓝 (lam * (S.card : ℂ))) :=
    hderiv.tendsto_slope.congr fun z ↦ by simp [den, hexp_ω, slope_def_field, div_eq_inv_mul]
  have hinv := (hslope.inv₀ (mul_ne_zero hlam_ne hv_ne)).const_mul ((p ^ m : ℂ) - (S.card : ℂ))
  rw [show ((p ^ m : ℂ) - (S.card : ℂ)) * (lam * (S.card : ℂ))⁻¹ =
      (((p ^ m : ℝ) / (S.card : ℝ) - 1 : ℝ) : ℂ) / lam by push_cast; field_simp [hlam_ne, hv_ne]]
    at hinv
  refine hinv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ ω)
  rw [digitSubsetZeta_def, cpow_mul_eq_exp_log p m z]; dsimp [den, lam]
  field_simp [sub_ne_zero.mpr hz]

private lemma meromorphicOrderAt_digitSubsetZeta_of_den_eq_zero {S : Finset (Fin (p ^ m))}
    (hS_ne : S.Nonempty) (hS_lt : S.card < p ^ m) {ω : ℂ}
    (hden0 : (p : ℂ) ^ ((m : ℂ) * ω) - (S.card : ℂ) = 0) :
    meromorphicOrderAt (digitSubsetZeta p m S.card) ω = -1 := by
  have hm : 0 < m := pos_of_nonempty_of_card_lt p m hS_ne hS_lt
  have htend := tendsto_sub_mul_digitSubsetZeta_of_den_eq_zero p m hS_ne hS_lt hden0
  have hge := TauCeti.Contour.neg_one_le_meromorphicOrderAt_of_tendsto_sub_mul htend
  have hres := TauCeti.Contour.residue_eq_of_tendsto_sub_mul
    (meromorphicAt_digitSubsetZeta p m S.card ω) htend
  have hres_ne : TauCeti.Contour.residue (digitSubsetZeta p m S.card) ω ≠ 0 := by
    rw [hres]
    refine div_ne_zero (Complex.ofReal_ne_zero.mpr ?_) (Complex.ofReal_ne_zero.mpr
      (mul_pos (Nat.cast_pos.mpr hm) (Real.log_pos (prime_one_lt_real_z p))).ne')
    linarith [(one_lt_div (Nat.cast_pos.mpr hS_ne.card_pos)).mpr
      (by exact_mod_cast hS_lt : (S.card : ℝ) < (p ^ m : ℝ))]
  have hlt0 : meromorphicOrderAt (digitSubsetZeta p m S.card) ω < 0 := by
    by_contra! hnn
    exact hres_ne (TauCeti.Contour.residue_eq_zero_of_meromorphicOrderAt_nonneg hnn)
  rcases eq_or_ne (meromorphicOrderAt (digitSubsetZeta p m S.card) ω) ⊤ with htop | hntop
  · exact absurd le_top (htop ▸ hlt0).not_ge
  · lift meromorphicOrderAt (digitSubsetZeta p m S.card) ω to ℤ using hntop with k
    have hk_ge : (-1 : ℤ) ≤ k := by exact_mod_cast hge
    have hk_lt : k < (0 : ℤ) := by exact_mod_cast hlt0
    rw [show k = -1 by omega]; rfl

/-- Exact vertical-line complex dimensions of `digitSubsetZeta p m S.card`. -/
theorem complexDimensions_digitSubsetZeta (S : Finset (Fin (p ^ m)))
    (hS_ne : S.Nonempty) (hS_lt : S.card < p ^ m) :
    complexDimensions (digitSubsetZeta p m S.card) =
      {ω : ℂ | ∃ n : ℤ, ω = ((digitSubsetString p m S hS_ne hS_lt).minkowskiDim : ℂ) +
        Complex.I * (n : ℂ) * ((2 * Real.pi / ((m : ℝ) * Real.log (p : ℝ)) : ℝ) : ℂ)} := by
  ext ω; rw [mem_complexDimensions_iff, Set.mem_ofPred_eq,
    ← digitSubsetDen_eq_zero_iff p m S hS_ne hS_lt]
  refine ⟨fun hlt ↦ ?_, fun h0 ↦ ?_⟩
  · by_contra hne0
    rw [show digitSubsetZeta p m S.card =
        fun s ↦ ((p ^ m : ℂ) - (S.card : ℂ)) / ((p : ℂ) ^ ((m : ℂ) * s) - (S.card : ℂ)) from
      funext (digitSubsetZeta_def p m S.card)] at hlt
    exact hlt.not_ge (analyticAt_const.div (analyticAt_digitSubsetDen p m S.card ω)
      hne0).meromorphicOrderAt_nonneg
  · rw [meromorphicOrderAt_digitSubsetZeta_of_den_eq_zero p m hS_ne hS_lt h0]; decide

/-- Intersecting `complexDimensions (digitSubsetZeta p m S.card)` with the vertical line
$\mathrm{Re}(\omega) = D$ leaves the set of complex dimensions unchanged. -/
theorem filter_re_eq_complexDimensions_digitSubsetZeta (S : Finset (Fin (p ^ m)))
    (hS_ne : S.Nonempty) (hS_lt : S.card < p ^ m) :
    {ω ∈ complexDimensions (digitSubsetZeta p m S.card) |
        ω.re = (digitSubsetString p m S hS_ne hS_lt).minkowskiDim} =
      complexDimensions (digitSubsetZeta p m S.card) := by
  ext ω; simp only [Set.mem_sep_iff, and_iff_left_iff_imp]; intro hω
  rw [complexDimensions_digitSubsetZeta p m S hS_ne hS_lt] at hω; obtain ⟨n, rfl⟩ := hω
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.intCast_re, Complex.intCast_im]; ring

/-- Every pole in `complexDimensions (digitSubsetZeta p m S.card)` has meromorphic order $-1$. -/
theorem meromorphicOrderAt_digitSubsetZeta_of_mem_complexDimensions {S : Finset (Fin (p ^ m))}
    (hS_ne : S.Nonempty) (hS_lt : S.card < p ^ m) {ω : ℂ}
    (hω : ω ∈ complexDimensions (digitSubsetZeta p m S.card)) :
    meromorphicOrderAt (digitSubsetZeta p m S.card) ω = -1 := by
  rw [complexDimensions_digitSubsetZeta p m S hS_ne hS_lt, Set.mem_ofPred_eq,
    ← digitSubsetDen_eq_zero_iff p m S hS_ne hS_lt] at hω
  exact meromorphicOrderAt_digitSubsetZeta_of_den_eq_zero p m hS_ne hS_lt hω

/-- `digitSubsetString p m S hS_ne hS_lt` has oscillatory period $\frac{2\pi}{m \log p}$. -/
theorem hasOscillatoryPeriod_digitSubsetString (S : Finset (Fin (p ^ m)))
    (hS_ne : S.Nonempty) (hS_lt : S.card < p ^ m) :
    (digitSubsetString p m S hS_ne hS_lt).HasOscillatoryPeriod
      (2 * Real.pi / ((m : ℝ) * Real.log (p : ℝ))) :=
  ⟨div_pos (by positivity [Real.pi_pos])
      (mul_pos (Nat.cast_pos.mpr (pos_of_nonempty_of_card_lt p m hS_ne hS_lt))
        (Real.log_pos (prime_one_lt_real_z p))),
    digitSubsetZeta p m S.card, isGeometricZeta_digitSubsetString p m S hS_ne hS_lt,
    complexDimensions_digitSubsetZeta p m S hS_ne hS_lt, fun _ hω ↦
      meromorphicOrderAt_digitSubsetZeta_of_mem_complexDimensions p m hS_ne hS_lt hω⟩

/-- At every complex dimension $\omega$, the residue of `digitSubsetZeta p m S.card` equals
$\frac{p^m / |S| - 1}{m \log p}$. -/
theorem residue_digitSubsetZeta_of_mem_complexDimensions {S : Finset (Fin (p ^ m))}
    (hS_ne : S.Nonempty) (hS_lt : S.card < p ^ m) {ω : ℂ}
    (hω : ω ∈ complexDimensions (digitSubsetZeta p m S.card)) :
    TauCeti.Contour.residue (digitSubsetZeta p m S.card) ω =
      (((p ^ m : ℝ) / (S.card : ℝ) - 1 : ℝ) : ℂ) / (((m : ℝ) * Real.log (p : ℝ) : ℝ) : ℂ) := by
  rw [complexDimensions_digitSubsetZeta p m S hS_ne hS_lt, Set.mem_ofPred_eq,
    ← digitSubsetDen_eq_zero_iff p m S hS_ne hS_lt] at hω
  exact TauCeti.Contour.residue_eq_of_tendsto_sub_mul
    (meromorphicAt_digitSubsetZeta p m S.card ω)
    (tendsto_sub_mul_digitSubsetZeta_of_den_eq_zero p m hS_ne hS_lt hω)

/-- Dimension-exponent form $\frac{p^{m(1 - D)} - 1}{m \log p}$ of the simple-pole residue. -/
theorem residue_digitSubsetZeta_eq_cpow_form {S : Finset (Fin (p ^ m))}
    (hS_ne : S.Nonempty) (hS_lt : S.card < p ^ m) {ω : ℂ}
    (hω : ω ∈ complexDimensions (digitSubsetZeta p m S.card)) :
    TauCeti.Contour.residue (digitSubsetZeta p m S.card) ω =
      ((p : ℂ) ^ ((m : ℂ) * (1 - ((digitSubsetString p m S hS_ne hS_lt).minkowskiDim : ℂ))) - 1) /
        ((m : ℂ) * Real.log (p : ℝ)) := by
  rw [residue_digitSubsetZeta_of_mem_complexDimensions p m hS_ne hS_lt hω]
  have hm : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (pos_of_nonempty_of_card_lt p m hS_ne hS_lt)
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (prime_one_lt_real_z p)
  let D : ℝ := (digitSubsetString p m S hS_ne hS_lt).minkowskiDim
  have hD_pow : (p : ℝ) ^ ((m : ℝ) * D) = (S.card : ℝ) := by
    dsimp [D]; rw [minkowskiDim_digitSubsetString, Real.rpow_def_of_pos (prime_pos_real_z p),
      show Real.log (p : ℝ) * ((m : ℝ) * (Real.log (S.card : ℝ) / ((m : ℝ) * Real.log (p : ℝ)))) =
        Real.log (S.card : ℝ) by field_simp [hm.ne', hlogp.ne'],
      Real.exp_log (Nat.cast_pos.mpr hS_ne.card_pos)]
  have hp_rpow : (p : ℝ) ^ ((m : ℝ) * (1 - D)) = (p ^ m : ℝ) / (S.card : ℝ) := by
    rw [mul_sub, mul_one, Real.rpow_sub (prime_pos_real_z p), Real.rpow_natCast, hD_pow]
  have hcpow : (p : ℂ) ^ ((m : ℂ) * (1 - (D : ℂ))) = (((p ^ m : ℝ) / (S.card : ℝ) : ℝ) : ℂ) := by
    rw [← hp_rpow, ← Complex.ofReal_natCast p,
      show ((m : ℂ) * (1 - (D : ℂ))) = (((m : ℝ) * (1 - D) : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_cpow (prime_pos_real_z p).le]
  rw [hcpow]; push_cast; rfl

private lemma exists_notMem_digitSubsetCompact_dist_le {S : Finset (Fin (p ^ m))}
    (hm : 0 < m) (hS_lt : S.card < p ^ m) :
    ∀ (N : ℕ) (x : ℤ_[p]), ∃ y : ℤ_[p],
      y ∉ digitSubsetCompact p m S ∧ dist y x ≤ ((p : ℝ) ^ (-(m : ℤ))) ^ N
  | 0, x => by
    obtain ⟨c, hc⟩ := (nonempty_compl_digitBlock p m hS_lt).some
    refine ⟨(c.1 : ℤ_[p]), fun hall ↦ hc ?_,
      by rw [pow_zero, dist_eq_norm]; exact PadicInt.norm_le_one _⟩
    exact (by simpa using blockDigit_add_pow_mul_zero p m c 0 :
      blockDigit p m (c.1 : ℤ_[p]) 0 = c) ▸ hall 0
  | N + 1, x => by
    obtain ⟨y', hy'_out, hy'_dist⟩ := exists_notMem_digitSubsetCompact_dist_le hm hS_lt N
      ((PadicInt.digitShift (p := p))^[m] x)
    let y : ℤ_[p] := ((blockDigit p m x 0).1 : ℤ_[p]) + (p : ℤ_[p]) ^ m * y'
    refine ⟨y, fun hall ↦ hy'_out fun k ↦ ?_, ?_⟩
    · have hk := hall (k + 1)
      rwa [show y = ((blockDigit p m x 0).1 : ℤ_[p]) + (p : ℤ_[p]) ^ m * y' from rfl,
        blockDigit_add_pow_mul_succ] at hk
    · have hdiff : y - x = (p : ℤ_[p]) ^ m * (y' - (PadicInt.digitShift (p := p))^[m] x) := by
        dsimp only [y]; linear_combination -(eq_blockDigit_zero_add_pow_mul_shift p m x)
      rw [dist_eq_norm, hdiff, norm_mul, norm_pow, PadicInt.norm_p, inv_pow,
        show ((p : ℝ) ^ m)⁻¹ = (p : ℝ) ^ (-(m : ℤ)) by rw [zpow_neg, zpow_natCast],
        ← dist_eq_norm, pow_succ']
      exact mul_le_mul_of_nonneg_left hy'_dist (zpow_pos (prime_pos_real_z p) _).le

/-- The pullback support of `digitSubsetString p m S hS_ne hS_lt` is dense in $\mathbb{Z}_p$. -/
theorem dense_preimage_coe_support_digitSubsetString (S : Finset (Fin (p ^ m)))
    (hS_ne : S.Nonempty) (hS_lt : S.card < p ^ m) :
    Dense (((↑) : ℤ_[p] → ℚ_[p]) ⁻¹' (digitSubsetString p m S hS_ne hS_lt).support) := by
  have hm : 0 < m := pos_of_nonempty_of_card_lt p m hS_ne hS_lt
  rw [Metric.dense_iff]; intro x ε hε
  obtain ⟨N, hN⟩ := PadicInt.exists_pow_neg_lt p hε
  obtain ⟨y, hy_out, hy_dist⟩ := exists_notMem_digitSubsetCompact_dist_le p m hm hS_lt N x
  refine ⟨y, Metric.mem_ball.mpr ((hy_dist.trans ?_).trans_lt hN),
    (Set.ext_iff.mp (preimage_coe_support_digitSubsetString p m S hS_ne hS_lt) y).mpr hy_out⟩
  rw [← zpow_natCast, ← zpow_mul]
  exact zpow_le_zpow_right₀ (prime_one_lt_real_z p).le (by nlinarith)

end GeneralDigitSubsetZeta

/-! ### Part 2: Diagonal Dimension-$1/2$ String, Norm-Shell String, and Rational Dimensions -/

section PrimeStringsAndCantor

variable (p : ℕ) [hp : Fact p.Prime]

/-- `diagonalHalfString p` is a $p$-adic fractal string. -/
theorem isFractalString_diagonalHalfString : (diagonalHalfString p).IsFractalString :=
  isFractalString_digitSubsetString p 2 (diagonalDigitSet p)
    (nonempty_diagonalDigitSet p) (card_diagonalDigitSet_lt p)

/-- `diagonalHalfString p` is a self-similar $p$-adic fractal string in $\mathbb{Z}_p$. -/
theorem isSelfSimilar_diagonalHalfString : (diagonalHalfString p).IsSelfSimilar := by
  rw [diagonalHalfString_def, isSelfSimilar_digitSubsetString_iff, card_diagonalDigitSet]
  exact hp.out.two_le

/-- `diagonalHalfString p` has Minkowski--Bouligand dimension $1 / 2$. -/
theorem minkowskiDim_diagonalHalfString : (diagonalHalfString p).minkowskiDim = 1 / 2 := by
  rw [diagonalHalfString_def, minkowskiDim_digitSubsetString, card_diagonalDigitSet]
  push_cast; field_simp [(Real.log_pos (prime_one_lt_real_z p)).ne']

/-- `diagonalHalfString p` has oscillatory period $\pi / \log p$. -/
theorem hasOscillatoryPeriod_diagonalHalfString :
    (diagonalHalfString p).HasOscillatoryPeriod (Real.pi / Real.log (p : ℝ)) := by
  have hosc := hasOscillatoryPeriod_digitSubsetString p 2 (diagonalDigitSet p)
    (nonempty_diagonalDigitSet p) (card_diagonalDigitSet_lt p)
  rwa [← diagonalHalfString_def,
    show 2 * Real.pi / (((2 : ℕ) : ℝ) * Real.log (p : ℝ)) = Real.pi / Real.log (p : ℝ) by
      push_cast; ring] at hosc

/-- Closed-form identity $\zeta_{\mathcal{L}_p}(s) = \frac{p - 1}{p^{2(s - 1/2)} - 1}$ for all
$s \in \mathbb{C}$. -/
theorem diagonalHalfZeta_eq (s : ℂ) :
    digitSubsetZeta p 2 p s = ((p : ℂ) - 1) / ((p : ℂ) ^ (2 * (s - 1 / 2)) - 1) := by
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hmul : (p : ℂ) * (p : ℂ) ^ (2 * (s - 1 / 2)) = (p : ℂ) ^ ((2 : ℂ) * s) := by
    rw [Complex.cpow_def_of_ne_zero hp_ne, Complex.cpow_def_of_ne_zero hp_ne]
    conv_lhs => arg 1; rw [← Complex.exp_log hp_ne]
    rw [← Complex.exp_add]; congr 1; ring
  rw [digitSubsetZeta_def, ← mul_div_mul_left ((p : ℂ) - 1) _ hp_ne]
  congr 1; · ring
  · linear_combination -hmul

/-- `digitSubsetZeta p 2 p` is the geometric zeta function of `diagonalHalfString p`. -/
theorem isGeometricZeta_diagonalHalfString :
    (diagonalHalfString p).IsGeometricZeta (digitSubsetZeta p 2 p) := by
  have h := isGeometricZeta_digitSubsetString p 2 (diagonalDigitSet p)
    (nonempty_diagonalDigitSet p) (card_diagonalDigitSet_lt p)
  rwa [← diagonalHalfString_def, card_diagonalDigitSet] at h

/-- Complex dimensions $\frac{1}{2} + i n \frac{\pi}{\log p}$ ($n \in \mathbb{Z}$) of
`diagonalHalfString p`. -/
theorem complexDimensions_diagonalHalfZeta :
    complexDimensions (digitSubsetZeta p 2 p) =
      {ω : ℂ | ∃ n : ℤ, ω = (1 / 2 : ℂ) +
        Complex.I * (n : ℂ) * ((Real.pi / Real.log (p : ℝ) : ℝ) : ℂ)} := by
  have h := complexDimensions_digitSubsetZeta p 2 (diagonalDigitSet p)
    (nonempty_diagonalDigitSet p) (card_diagonalDigitSet_lt p)
  rw [← diagonalHalfString_def, card_diagonalDigitSet, minkowskiDim_diagonalHalfString] at h
  rw [h]; ext ω; simp only [Set.mem_ofPred_eq]; refine exists_congr fun n ↦ ?_
  rw [show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by push_cast; rfl,
    show 2 * Real.pi / (((2 : ℕ) : ℝ) * Real.log (p : ℝ)) = Real.pi / Real.log (p : ℝ) by
      push_cast; ring]

/-- At every complex dimension $\omega$ of `digitSubsetZeta p 2 p`, the residue equals
$\frac{p - 1}{2 \log p}$. -/
theorem residue_diagonalHalfZeta_of_mem_complexDimensions {ω : ℂ}
    (hω : ω ∈ complexDimensions (digitSubsetZeta p 2 p)) :
    TauCeti.Contour.residue (digitSubsetZeta p 2 p) ω =
      (((p : ℝ) - 1) / (2 * Real.log (p : ℝ)) : ℂ) := by
  have h := residue_digitSubsetZeta_of_mem_complexDimensions p 2
    (nonempty_diagonalDigitSet p) (card_diagonalDigitSet_lt p)
    (by rwa [card_diagonalDigitSet] : ω ∈ _)
  rw [card_diagonalDigitSet] at h; rw [h]; push_cast
  have hp_c : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hlog_c : (Real.log (p : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos (prime_one_lt_real_z p)).ne'
  field_simp [hp_c, hlog_c]

/-- Existence of a self-similar $p$-adic fractal string of dimension $1 / 2$ and oscillatory
period $\pi / \log p$. -/
theorem exists_selfSimilar_half_dim :
    ∃ L : BallFamily p,
      L.IsSelfSimilar ∧ L.minkowskiDim = 1 / 2 ∧
        L.HasOscillatoryPeriod (Real.pi / Real.log (p : ℝ)) :=
  ⟨diagonalHalfString p, isSelfSimilar_diagonalHalfString p, minkowskiDim_diagonalHalfString p,
    hasOscillatoryPeriod_diagonalHalfString p⟩

private abbrev ShellIndex : Type := Σ k : ℕ, Fin (p ^ ((k + 1) ^ 2))

private noncomputable def shellIndexEquiv : ℕ ≃ ShellIndex p :=
  have hinf : Infinite (ShellIndex p) :=
    Infinite.of_injective (fun k : ℕ ↦ (⟨k, ⟨0, pow_pos hp.out.pos _⟩⟩ : ShellIndex p))
      fun _ _ h ↦ congrArg Sigma.fst h
  (@Denumerable.eqv (ShellIndex p)
    (@Denumerable.ofEncodableOfInfinite (ShellIndex p) inferInstance hinf)).symm

private noncomputable def shellCenter (t : ShellIndex p) : ℚ_[p] :=
  (p : ℚ_[p]) ^ (t.1 + 1) * (1 + (t.2.1 : ℚ_[p]) * (p : ℚ_[p]))

private def shellLevel (t : ShellIndex p) : ℤ := (((t.1 + 1) ^ 2 + (t.1 + 1) + 1 : ℕ) : ℤ)

private lemma norm_eq_of_dist_lt_norm {x c : ℚ_[p]} (h : dist x c < ‖c‖) : ‖x‖ = ‖c‖ := by
  have hmax := IsUltrametricDist.dist_eq_max_of_dist_ne_dist x c 0
    (by rw [dist_zero_right]; exact h.ne)
  rw [dist_zero_right, dist_zero_right] at hmax; exact hmax.trans (max_eq_right h.le)

private lemma norm_shellCenter (t : ShellIndex p) :
    ‖shellCenter p t‖ = (p : ℝ) ^ (-((t.1 + 1 : ℕ) : ℤ)) := by
  have hlt : dist ((1 : ℚ_[p]) + (t.2.1 : ℚ_[p]) * (p : ℚ_[p])) 1 < ‖(1 : ℚ_[p])‖ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_one, norm_mul, Padic.norm_p]
    exact (mul_le_of_le_one_left (by positivity)
      (PadicInt.norm_le_one (t.2.1 : ℤ_[p]))).trans_lt
      (inv_lt_one_of_one_lt₀ (prime_one_lt_real_z p))
  rw [shellCenter, norm_mul, (norm_eq_of_dist_lt_norm p hlt).trans norm_one, mul_one, norm_pow,
    Padic.norm_p, inv_pow, zpow_neg, zpow_natCast]

/-- Explicit concentric norm-shell $p$-adic fractal string in $\mathbb{Z}_p$ of dimension $1$. -/
noncomputable def unitDimShellString : BallFamily p where
  center i := shellCenter p (shellIndexEquiv p i)
  level i := shellLevel p (shellIndexEquiv p i)

private lemma norm_eq_of_mem_unitDimShellString_ball {i : ℕ} {z : ℚ_[p]}
    (hz : z ∈ (unitDimShellString p).ball i) :
    ‖z‖ = (p : ℝ) ^ (-(((shellIndexEquiv p i).1 + 1 : ℕ) : ℤ)) := by
  let t := shellIndexEquiv p i
  have hlt : dist z (shellCenter p t) < ‖shellCenter p t‖ :=
    (BallFamily.mem_ball_iff.mp hz).trans_lt <| by
      rw [BallFamily.scale_def, norm_shellCenter]
      exact zpow_lt_zpow_right₀ (prime_one_lt_real_z p) (by
        change -(((t.1 + 1) ^ 2 + (t.1 + 1) + 1 : ℕ) : ℤ) < -((t.1 + 1 : ℕ) : ℤ)
        push_cast; nlinarith)
  exact (norm_eq_of_dist_lt_norm p hlt).trans (norm_shellCenter p t)

/-- `unitDimShellString p` is supported inside $\overline{B}(0, 1) = \mathbb{Z}_p$. -/
theorem support_unitDimShellString_subset_unitBall :
    (unitDimShellString p).support ⊆ Metric.closedBall 0 1 := by
  rintro z hz; obtain ⟨i, hzi⟩ := BallFamily.mem_support_iff.mp hz
  rw [Metric.mem_closedBall, dist_zero_right, norm_eq_of_mem_unitDimShellString_ball p hzi]
  exact zpow_le_one_of_nonpos₀ (prime_one_lt_real_z p).le (by omega)

/-- `unitDimShellString p` is a $p$-adic fractal string. -/
theorem isFractalString_unitDimShellString : (unitDimShellString p).IsFractalString := by
  have hp1 := prime_one_lt_real_z p; have hp0 := prime_pos_real_z p
  refine ⟨fun i j hij ↦ ?_,
    Metric.isBounded_closedBall.subset (support_unitDimShellString_subset_unitBall p)⟩
  dsimp only; rw [Set.disjoint_left]; intro z hzi hzj
  have hbd {idx : ℕ} (hz : z ∈ (unitDimShellString p).ball idx) :
      dist z (shellCenter p (shellIndexEquiv p idx)) ≤
        (p : ℝ) ^ (-shellLevel p (shellIndexEquiv p idx)) := by
    rw [BallFamily.mem_ball_iff, BallFamily.scale_def] at hz
    exact hz
  have hzi' := hbd hzi; have hzj' := hbd hzj
  have hnorm_eq := (norm_eq_of_mem_unitDimShellString_ball p hzi).symm.trans
    (norm_eq_of_mem_unitDimShellString_ball p hzj)
  set ti := shellIndexEquiv p i with hti; set tj := shellIndexEquiv p j with htj
  have hk_eq : ti.1 = tj.1 := by have := (zpow_right_inj₀ hp0 hp1.ne').mp hnorm_eq; omega
  rcases ti with ⟨ki, ji⟩; rcases tj with ⟨kj, jj⟩; dsimp at hk_eq; subst hk_eq
  have hj_ne : ji ≠ jj := fun h ↦ hij ((shellIndexEquiv p).injective (by rw [← hti, ← htj, h]))
  let k' : ℕ := ki + 1
  have hdiff_gt : (p : ℝ) ^ (-((k' ^ 2 : ℕ) : ℤ)) < ‖(ji.1 : ℚ_[p]) - (jj.1 : ℚ_[p])‖ := by
    by_contra! hle
    have happr := (PadicInt.appr_eq_iff_norm_sub_le (ji.1 : ℤ_[p]) jj.2).mpr hle
    rw [PadicInt.appr_natCast, Nat.mod_eq_of_lt ji.2] at happr; exact hj_ne (Fin.ext happr)
  have hcenter_gt : (p : ℝ) ^ (-((k' ^ 2 + k' + 1 : ℕ) : ℤ)) <
      dist (shellCenter p ⟨ki, ji⟩) (shellCenter p ⟨ki, jj⟩) := by
    rw [dist_eq_norm, show shellCenter p ⟨ki, ji⟩ - shellCenter p ⟨ki, jj⟩ =
        (p : ℚ_[p]) ^ (k' + 1) * ((ji.1 : ℚ_[p]) - (jj.1 : ℚ_[p])) by
          dsimp [shellCenter, k']; rw [pow_succ]; ring,
      norm_mul, norm_pow, Padic.norm_p, inv_pow,
      show ((p : ℝ) ^ (k' + 1))⁻¹ = (p : ℝ) ^ (-((k' + 1 : ℕ) : ℤ)) by
        rw [zpow_neg, zpow_natCast],
      show (-((k' ^ 2 + k' + 1 : ℕ) : ℤ)) = (-((k' + 1 : ℕ) : ℤ)) + (-((k' ^ 2 : ℕ) : ℤ)) by
        push_cast; ring, zpow_add₀ hp0.ne']
    exact mul_lt_mul_of_pos_left hdiff_gt (zpow_pos hp0 _)
  have htri := IsUltrametricDist.dist_triangle_max (shellCenter p ⟨ki, ji⟩) z
    (shellCenter p ⟨ki, jj⟩)
  rw [dist_comm _ z] at htri
  exact hcenter_gt.not_ge (htri.trans (max_le hzi' hzj'))

/-- `unitDimShellString p` has Minkowski--Bouligand dimension $1$. -/
theorem minkowskiDim_unitDimShellString : (unitDimShellString p).minkowskiDim = 1 := by
  have hp1 := prime_one_lt_real_z p; have hp0 := prime_pos_real_z p
  have hfs := isFractalString_unitDimShellString p
  refine le_antisymm hfs.minkowskiDim_le_one ?_; by_contra! hlt
  let σ : ℝ := ((unitDimShellString p).minkowskiDim + 1) / 2
  have h1σ : 0 < 1 - σ := by dsimp [σ]; linarith
  have hsum_t := (shellIndexEquiv p).symm.summable_iff.mpr
    (BallFamily.summable_rpow_of_minkowskiDim_lt hfs (show _ < σ by dsimp [σ]; linarith))
  have hsum_k : Summable (fun k : ℕ ↦ ∑' j : Fin (p ^ ((k + 1) ^ 2)),
      (unitDimShellString p).ballVolume ((shellIndexEquiv p).symm ⟨k, j⟩) ^ σ) :=
    ((summable_sigma_of_nonneg fun t : ShellIndex p ↦
      Real.rpow_nonneg ((unitDimShellString p).ballVolume_pos _).le _).mp hsum_t).2
  let K₀ : ℕ := ⌈2 / (1 - σ)⌉₊
  have hge_one : ∀ k ≥ K₀, 1 ≤ ∑' j : Fin (p ^ ((k + 1) ^ 2)),
      (unitDimShellString p).ballVolume ((shellIndexEquiv p).symm ⟨k, j⟩) ^ σ := fun k hk ↦ by
    have hbv : ∀ j : Fin (p ^ ((k + 1) ^ 2)),
        (unitDimShellString p).ballVolume ((shellIndexEquiv p).symm ⟨k, j⟩) ^ σ =
          (p : ℝ) ^ (-((((k + 1) ^ 2 + (k + 1) + 1 : ℕ) : ℝ) * σ)) := fun j ↦ by
      rw [BallFamily.ballVolume_eq_scale, BallFamily.scale_def]
      change ((p : ℝ) ^ (-shellLevel p
        (shellIndexEquiv p ((shellIndexEquiv p).symm ⟨k, j⟩)))) ^ σ = _
      rw [Equiv.apply_symm_apply, shellLevel, ← Real.rpow_intCast, ← Real.rpow_mul hp0.le]
      congr 1; push_cast; ring
    simp_rw [hbv]; rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) ((k + 1) ^ 2), ← Real.rpow_add hp0]
    refine Real.one_le_rpow hp1.le ?_
    have hmul2 : 2 < ((k + 1 : ℕ) : ℝ) * (1 - σ) := (div_lt_iff₀ h1σ).mp
      ((Nat.le_ceil _).trans_lt (by exact_mod_cast (by omega : K₀ < k + 1)))
    have hk'1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
    push_cast at hmul2 hk'1 ⊢; nlinarith
  have hev := (hsum_k.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one)).and
    (eventually_ge_atTop K₀)
  obtain ⟨k, hk_lt, hk_ge⟩ := hev.exists; exact hk_lt.not_ge (hge_one k hk_ge)

/-- For $1 \le v < p^2$, there exists a $p$-adic fractal string in $\mathbb{Z}_p$ of dimension
$\frac{\log v}{2 \log p}$ and oscillatory period $\pi / \log p$. -/
theorem exists_fractalString_half_log_dim {v : ℕ} (hv : 1 ≤ v) (hv_lt : v < p ^ 2) :
    ∃ L : BallFamily p,
      L.IsFractalString ∧ L.support ⊆ Metric.closedBall 0 1 ∧
        L.minkowskiDim = Real.log (v : ℝ) / (2 * Real.log (p : ℝ)) ∧
        L.HasOscillatoryPeriod (Real.pi / Real.log (p : ℝ)) := by
  let S : Finset (Fin (p ^ 2)) := Finset.Iio ⟨v, hv_lt⟩
  have hcard : S.card = v := Fin.card_Iio ⟨v, hv_lt⟩
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hS_lt : S.card < p ^ 2 := hcard ▸ hv_lt
  refine ⟨digitSubsetString p 2 S hS_ne hS_lt,
    isFractalString_digitSubsetString p 2 S hS_ne hS_lt,
    support_digitSubsetString_subset_unitBall p 2 S hS_ne hS_lt,
    by simpa [hcard] using minkowskiDim_digitSubsetString p 2 S hS_ne hS_lt, ?_⟩
  have hosc := hasOscillatoryPeriod_digitSubsetString p 2 S hS_ne hS_lt
  rwa [show 2 * Real.pi / (((2 : ℕ) : ℝ) * Real.log (p : ℝ)) = Real.pi / Real.log (p : ℝ) by
    push_cast; ring] at hosc

/-- For $v > p^2$, no $p$-adic fractal string has dimension $\frac{\log v}{2 \log p} > 1$. -/
theorem not_exists_fractalString_half_log_dim_of_gt {v : ℕ} (hv_gt : p ^ 2 < v) :
    ¬ ∃ L : BallFamily p,
      L.IsFractalString ∧ L.minkowskiDim = Real.log (v : ℝ) / (2 * Real.log (p : ℝ)) := by
  rintro ⟨L, hL, hdim⟩
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (prime_one_lt_real_z p)
  have hlt_log : Real.log ((p ^ 2 : ℕ) : ℝ) < Real.log (v : ℝ) :=
    Real.log_lt_log (Nat.cast_pos.mpr (pow_pos hp.out.pos 2)) (by exact_mod_cast hv_gt)
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at hlt_log
  linarith [hL.minkowskiDim_le_one, (one_lt_div (by positivity)).mpr hlt_log]

/-- For $v \ge 1$, a $p$-adic fractal string of dimension $\frac{\log v}{2 \log p}$ exists if and
only if $v \le p^2$. -/
theorem exists_fractalString_half_log_dim_iff {v : ℕ} (hv : 1 ≤ v) :
    (∃ L : BallFamily p,
      L.IsFractalString ∧ L.minkowskiDim = Real.log (v : ℝ) / (2 * Real.log (p : ℝ))) ↔
      v ≤ p ^ 2 := by
  refine ⟨fun hex ↦ ?_, fun hle ↦ ?_⟩
  · by_contra! hgt; exact not_exists_fractalString_half_log_dim_of_gt p hgt hex
  · rcases lt_or_eq_of_le hle with hlt | rfl
    · obtain ⟨L, hL, -, hdim, -⟩ := exists_fractalString_half_log_dim p hv hlt
      exact ⟨L, hL, hdim⟩
    · refine ⟨unitDimShellString p, isFractalString_unitDimShellString p, ?_⟩
      rw [minkowskiDim_unitDimShellString, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat,
        div_self (mul_ne_zero two_ne_zero (Real.log_pos (prime_one_lt_real_z p)).ne')]

private def ratDimSet {k m : ℕ} (hkm : k < m) : Finset (Fin (p ^ m)) :=
  Finset.Iio ⟨p ^ k, Nat.pow_lt_pow_right hp.out.one_lt hkm⟩

private lemma minkowskiDim_ratDimSet {k m : ℕ} (hkm : k < m) (hS_ne : (ratDimSet p hkm).Nonempty)
    (hS_lt : (ratDimSet p hkm).card < p ^ m) :
    (digitSubsetString p m (ratDimSet p hkm) hS_ne hS_lt).minkowskiDim = (k : ℝ) / (m : ℝ) := by
  have hcard : (ratDimSet p hkm).card = p ^ k := Fin.card_Iio _
  rw [minkowskiDim_digitSubsetString, hcard, Nat.cast_pow, Real.log_pow]
  field_simp [(Real.log_pos (prime_one_lt_real_z p)).ne',
    (Nat.cast_ne_zero.mpr (by omega) : (m : ℝ) ≠ 0)]

/-- For $1 \le k < m$, there exists a self-similar $p$-adic fractal string in $\mathbb{Z}_p$ of
rational dimension $k / m$ and oscillatory period $\frac{2\pi}{m \log p}$. -/
theorem exists_selfSimilar_rat_dim {k m : ℕ} (hk : 1 ≤ k) (hkm : k < m) :
    ∃ L : BallFamily p,
      L.IsSelfSimilar ∧ L.minkowskiDim = (k : ℝ) / (m : ℝ) ∧
        L.HasOscillatoryPeriod (2 * Real.pi / ((m : ℝ) * Real.log (p : ℝ))) := by
  have hcard : (ratDimSet p hkm).card = p ^ k := Fin.card_Iio _
  have hcard2 : 2 ≤ (ratDimSet p hkm).card := hcard ▸
    (by simpa using hp.out.two_le : 2 ≤ p ^ 1).trans (Nat.pow_le_pow_right hp.out.pos hk)
  have hS_ne : (ratDimSet p hkm).Nonempty := Finset.card_pos.mp (by omega)
  have hS_lt : (ratDimSet p hkm).card < p ^ m := hcard ▸ Nat.pow_lt_pow_right hp.out.one_lt hkm
  exact ⟨digitSubsetString p m (ratDimSet p hkm) hS_ne hS_lt,
    (isSelfSimilar_digitSubsetString_iff p m _ hS_ne hS_lt).mpr hcard2,
    minkowskiDim_ratDimSet p hkm hS_ne hS_lt,
    hasOscillatoryPeriod_digitSubsetString p m _ hS_ne hS_lt⟩

/-- For $0 \le k < m$, there exists a $p$-adic fractal string in $\mathbb{Z}_p$ of rational
dimension $k / m$ and oscillatory period $\frac{2\pi}{m \log p}$. -/
theorem exists_fractalString_rat_dim_lt_one {k m : ℕ} (hkm : k < m) :
    ∃ L : BallFamily p,
      L.IsFractalString ∧ L.support ⊆ Metric.closedBall 0 1 ∧
        L.minkowskiDim = (k : ℝ) / (m : ℝ) ∧
        L.HasOscillatoryPeriod (2 * Real.pi / ((m : ℝ) * Real.log (p : ℝ))) := by
  have hcard : (ratDimSet p hkm).card = p ^ k := Fin.card_Iio _
  have hS_ne : (ratDimSet p hkm).Nonempty := Finset.card_pos.mp (hcard ▸ pow_pos hp.out.pos k)
  have hS_lt : (ratDimSet p hkm).card < p ^ m := hcard ▸ Nat.pow_lt_pow_right hp.out.one_lt hkm
  exact ⟨digitSubsetString p m (ratDimSet p hkm) hS_ne hS_lt,
    isFractalString_digitSubsetString p m _ hS_ne hS_lt,
    support_digitSubsetString_subset_unitBall p m _ hS_ne hS_lt,
    minkowskiDim_ratDimSet p hkm hS_ne hS_lt,
    hasOscillatoryPeriod_digitSubsetString p m _ hS_ne hS_lt⟩

/-- For $0 \le k \le m$ with $m \ge 1$, there exists a $p$-adic fractal string in $\mathbb{Z}_p$
of rational dimension $k / m \in [0, 1]$. -/
theorem exists_fractalString_rat_dim {k m : ℕ} (hkm : k ≤ m) (hm : 1 ≤ m) :
    ∃ L : BallFamily p,
      L.IsFractalString ∧ L.support ⊆ Metric.closedBall 0 1 ∧
        L.minkowskiDim = (k : ℝ) / (m : ℝ) := by
  rcases lt_or_eq_of_le hkm with hlt | rfl
  · obtain ⟨L, hL, hsub, hdim, -⟩ := exists_fractalString_rat_dim_lt_one p hlt
    exact ⟨L, hL, hsub, hdim⟩
  · refine ⟨unitDimShellString p, isFractalString_unitDimShellString p,
      support_unitDimShellString_subset_unitBall p, ?_⟩
    rw [minkowskiDim_unitDimShellString, div_self (Nat.cast_ne_zero.mpr (by omega))]

/-- No self-similar $p$-adic fractal string in $\mathbb{Z}_p$ has dimension $0$. -/
theorem not_exists_selfSimilar_minkowskiDim_zero :
    ¬ ∃ L : BallFamily p, L.IsSelfSimilar ∧ L.minkowskiDim = 0 :=
  fun ⟨_, hss, h0⟩ ↦ (hss.minkowskiDim_pos_and_lt_one.1.trans_eq h0).false

/-- No self-similar $p$-adic fractal string in $\mathbb{Z}_p$ has dimension $1$. -/
theorem not_exists_selfSimilar_minkowskiDim_one :
    ¬ ∃ L : BallFamily p, L.IsSelfSimilar ∧ L.minkowskiDim = 1 :=
  fun ⟨_, hss, h1⟩ ↦ hss.minkowskiDim_pos_and_lt_one.2.ne h1

/-- No $p$-adic fractal string of dimension $1$ admits an oscillatory period. -/
theorem not_exists_hasOscillatoryPeriod_minkowskiDim_one (p_osc : ℝ) :
    ¬ ∃ L : BallFamily p,
      L.IsFractalString ∧ L.minkowskiDim = 1 ∧ L.HasOscillatoryPeriod p_osc :=
  fun ⟨_, hL, h1, hosc⟩ ↦ (BallFamily.minkowskiDim_lt_one_of_hasOscillatoryPeriod hL hosc).ne h1

/-! ### Part 3: Odd-Prime $p$-Adic Cantor Strings and Archimedean Correspondence -/

private lemma cast_card_cantorDigitSet_of_two_lt {K : Type*} [Field K] [CharZero K]
    (hp2 : 2 < p) : (((cantorDigitSet p).card : ℕ) : K) = ((p : K) + 1) / 2 := by
  rw [card_cantorDigitSet_of_two_lt p hp2]
  rcases hp.out.odd_of_ne_two (by omega) with ⟨k, hk⟩
  rw [show (p + 1) / 2 = k + 1 by omega, hk]; push_cast; ring

/-- For every odd prime $p > 2$, `cantorString p` is self-similar in $\mathbb{Z}_p$. -/
theorem isSelfSimilar_cantorString_of_two_lt (hp2 : 2 < p) : (cantorString p).IsSelfSimilar := by
  rw [cantorString_def, isSelfSimilar_digitSubsetString_iff, card_cantorDigitSet_of_two_lt p hp2]
  omega

/-- For every odd prime $p > 2$, `cantorString p` has dimension
$\frac{\log((p + 1) / 2)}{\log p}$. -/
theorem minkowskiDim_cantorString_of_two_lt (hp2 : 2 < p) :
    (cantorString p).minkowskiDim = Real.log (((p : ℝ) + 1) / 2) / Real.log (p : ℝ) := by
  rw [cantorString_def, minkowskiDim_digitSubsetString,
    cast_card_cantorDigitSet_of_two_lt (K := ℝ) p hp2]; simp

/-- For every prime $p$, `cantorString p` has oscillatory period $2\pi / \log p$. -/
theorem hasOscillatoryPeriod_cantorString :
    (cantorString p).HasOscillatoryPeriod (2 * Real.pi / Real.log (p : ℝ)) := by
  simpa [cantorString_def] using hasOscillatoryPeriod_digitSubsetString p 1 (cantorDigitSet p)
    (nonempty_cantorDigitSet p) (card_cantorDigitSet_lt p)

/-- Closed-form geometric zeta function $\zeta_{\mathcal{CS}_p}(s) = \frac{p - 1}{2 p^s - p - 1}$
for $p > 2$ and all $s \in \mathbb{C}$. -/
theorem cantorZeta_eq_of_two_lt (hp2 : 2 < p) (s : ℂ) :
    digitSubsetZeta p 1 (cantorDigitSet p).card s =
      ((p : ℂ) - 1) / (2 * (p : ℂ) ^ s - (p : ℂ) - 1) := by
  rw [digitSubsetZeta_def, cast_card_cantorDigitSet_of_two_lt (K := ℂ) p hp2, pow_one,
    Nat.cast_one, one_mul, ← mul_div_mul_left _ _ (two_ne_zero : (2 : ℂ) ≠ 0)]
  congr 1 <;> ring

/-- Simple-pole residue $\frac{p - 1}{(p + 1) \log p}$ at every complex dimension of
$\zeta_{\mathcal{CS}_p}$ for $p > 2$. -/
theorem residue_cantorZeta_of_two_lt (hp2 : 2 < p) {ω : ℂ}
    (hω : ω ∈ complexDimensions (digitSubsetZeta p 1 (cantorDigitSet p).card)) :
    TauCeti.Contour.residue (digitSubsetZeta p 1 (cantorDigitSet p).card) ω =
      (((p : ℝ) - 1) : ℂ) / ((((p : ℝ) + 1) * Real.log (p : ℝ) : ℝ) : ℂ) := by
  have h := residue_digitSubsetZeta_of_mem_complexDimensions p 1
    (nonempty_cantorDigitSet p) (card_cantorDigitSet_lt p) hω
  rw [h, cast_card_cantorDigitSet_of_two_lt (K := ℝ) p hp2]
  have hp1_ne : (p : ℝ) + 1 ≠ 0 := by positivity
  have hlog_ne := (Real.log_pos (prime_one_lt_real_z p)).ne'
  have hreal : ((p : ℝ) ^ (1 : ℕ) / (((p : ℝ) + 1) / 2) - 1) / ((1 : ℕ) * Real.log (p : ℝ)) =
      ((p : ℝ) - 1) / (((p : ℝ) + 1) * Real.log (p : ℝ)) := by
    rw [pow_one, Nat.cast_one, one_mul]; field_simp [hp1_ne, hlog_ne]; ring
  have hc := congrArg Complex.ofReal hreal; push_cast at hc; simpa using hc

/-- Existence and uniqueness of the nonempty compact fixed point of the even-digit Hutchinson
operator on $\mathbb{Z}_p$. -/
theorem existsUnique_fixedPoint_hutchinsonOp_cantorIFS :
    have : Nonempty (cantorDigitSet p) := (nonempty_cantorDigitSet p).to_subtype
    ∃! K : TopologicalSpace.NonemptyCompacts ℤ_[p],
      Dynamics.hutchinsonOp (digitSubsetIFS p 1 (cantorDigitSet p))
        (fun s ↦ (isContractingSimilarity_digitSubsetIFS p 1 Nat.one_pos
          (cantorDigitSet p) s).continuous) K = K := by
  let _ : Nonempty (cantorDigitSet p) := (nonempty_cantorDigitSet p).to_subtype
  exact Dynamics.existsUnique_fixedPoint_hutchinsonOp
    (Dynamics.isHyperbolicIFS_of_isContractingSimilarity
      (isContractingSimilarity_digitSubsetIFS p 1 Nat.one_pos (cantorDigitSet p)))

/-- A nonempty compact subset $K \subseteq \mathbb{Z}_p$ is fixed by the even-digit Hutchinson
operator if and only if its underlying set equals `padicCantorSet p`. -/
theorem hutchinsonOp_cantorIFS_eq_self_iff (K : TopologicalSpace.NonemptyCompacts ℤ_[p]) :
    have : Nonempty (cantorDigitSet p) := (nonempty_cantorDigitSet p).to_subtype
    Dynamics.hutchinsonOp (digitSubsetIFS p 1 (cantorDigitSet p))
      (fun s ↦ (isContractingSimilarity_digitSubsetIFS p 1 Nat.one_pos
        (cantorDigitSet p) s).continuous) K = K ↔
      (K : Set ℤ_[p]) = padicCantorSet p := by
  let _ : Nonempty (cantorDigitSet p) := (nonempty_cantorDigitSet p).to_subtype
  let hw := Dynamics.isHyperbolicIFS_of_isContractingSimilarity
    (isContractingSimilarity_digitSubsetIFS p 1 Nat.one_pos (cantorDigitSet p))
  have hattr : (hw.attractor : Set ℤ_[p]) = padicCantorSet p := attractor_padicCantorSet p
  refine ⟨fun hfix ↦ ?_, fun hset ↦ ?_⟩
  · rw [(Dynamics.existsUnique_fixedPoint_hutchinsonOp hw).unique hfix
      (Dynamics.hutchinsonOp_attractor hw), hattr]
  · rw [TopologicalSpace.NonemptyCompacts.ext (hset.trans hattr.symm)]
    exact Dynamics.hutchinsonOp_attractor hw

/-- Elements of `padicCantorSet p` are precisely those $p$-adic integers with a convergent
base-$p$ expansion $\sum_{i=0}^\infty a_i p^i$ whose digits $a_i < p$ are all even. -/
theorem mem_padicCantorSet_iff_exists_even_hasSum {x : ℤ_[p]} :
    x ∈ padicCantorSet p ↔
      ∃ a : ℕ → ℕ, (∀ i : ℕ, a i < p ∧ Even (a i)) ∧
        HasSum (fun i : ℕ ↦ (a i : ℤ_[p]) * (p : ℤ_[p]) ^ i) x := by
  rw [mem_padicCantorSet_iff_even_digit]; simp_rw [← PadicInt.digit_def]
  refine ⟨fun heven ↦ ⟨x.digit, fun i ↦ ⟨x.digit_lt i, heven i⟩, PadicInt.hasSum_digit_mul_pow x⟩,
    fun ⟨a, ha, hsum⟩ i ↦ ?_⟩
  rw [← hsum.tsum_eq, PadicInt.digit_tsum_natCast_mul_pow (fun j ↦ (ha j).1)]; exact (ha i).2

/-- A $p$-adic integer belongs to the pullback support of `cantorString p` if and only if at least
one canonical base-$p$ digit of $x$ is odd. -/
theorem mem_preimage_coe_support_cantorString_iff_exists_odd_digit {x : ℤ_[p]} :
    x ∈ ((↑) : ℤ_[p] → ℚ_[p]) ⁻¹' (cantorString p).support ↔ ∃ i : ℕ, Odd (x.digit i) := by
  have hpre : (((↑) : ℤ_[p] → ℚ_[p]) ⁻¹' (cantorString p).support : Set ℤ_[p]) =
      (padicCantorSet p)ᶜ := preimage_coe_support_cantorString p
  change (x ∈ (((↑) : ℤ_[p] → ℚ_[p]) ⁻¹' (cantorString p).support : Set ℤ_[p])) ↔ _
  rw [hpre, Set.mem_compl_iff, mem_padicCantorSet_iff_even_digit p]
  simp_rw [← PadicInt.digit_def]; push Not; rfl

/-- For any even base-$p$ digit sequence $a$, $\sum_{i=0}^\infty a_i p^i \in \mathcal{C}_p$. -/
theorem tsum_evenDigit_mem_padicCantorSet (a : ℕ → {c : Fin p // Even c.1}) :
    (∑' i : ℕ, (((a i).1 : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ i) ∈ padicCantorSet p := by
  rw [mem_padicCantorSet_iff_even_digit p]; intro i
  rw [← PadicInt.digit_def, PadicInt.digit_tsum_natCast_mul_pow (fun j ↦ (a j).1.2)]
  exact (a i).2

private lemma continuous_evenDigitPadicEval :
    Continuous (fun a : ℕ → {c : Fin p // Even c.1} ↦
      (∑' i : ℕ, (((a i).1 : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ i : ℤ_[p])) := by
  let g (i : ℕ) (c : {c : Fin p // Even c.1}) : ℤ_[p] := ((c.1 : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ i
  refine continuous_tsum (fun i ↦ (continuous_of_discreteTopology (f := g i)).comp
      (continuous_apply i))
    (summable_geometric_of_lt_one (by positivity [prime_pos_real_z p])
      (inv_lt_one_of_one_lt₀ (prime_one_lt_real_z p))) fun i a ↦ ?_
  rw [norm_mul, norm_pow, PadicInt.norm_p]
  exact mul_le_of_le_one_left (by positivity [prime_pos_real_z p]) (PadicInt.norm_le_one _)

/-- Homeomorphism between even base-$p$ digit sequences and `padicCantorSet p` given by
$a \mapsto \sum_{i=0}^\infty a_i p^i$. -/
noncomputable def padicCantorHomeomorphSeq :
    (ℕ → {c : Fin p // Even c.1}) ≃ₜ padicCantorSet p := by
  have : Finite {c : Fin p // Even c.1} := Subtype.finite
  refine Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun a ↦ ⟨_, tsum_evenDigit_mem_padicCantorSet p a⟩)
      ⟨fun a b hab ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩)
    ((continuous_evenDigitPadicEval p).subtype_mk _)
  · funext i; apply Subtype.ext; apply Fin.ext
    simpa [PadicInt.digit_tsum_natCast_mul_pow (fun j ↦ (a j).1.2),
      PadicInt.digit_tsum_natCast_mul_pow (fun j ↦ (b j).1.2)] using
        congrArg (fun z : ℤ_[p] ↦ z.digit i) (Subtype.ext_iff.mp hab)
  · have heven : ∀ i : ℕ, Even (x.digit i) := by
      simpa [← PadicInt.digit_def] using (mem_padicCantorSet_iff_even_digit p).mp hx
    exact ⟨fun i ↦ ⟨⟨x.digit i, x.digit_lt i⟩, heven i⟩,
      Subtype.ext (PadicInt.tsum_digit_mul_pow x)⟩

@[simp] theorem coe_padicCantorHomeomorphSeq_apply (a : ℕ → {c : Fin p // Even c.1}) :
    (padicCantorHomeomorphSeq p a : ℤ_[p]) =
      ∑' i : ℕ, (((a i).1 : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ i := by rfl

/-- Homeomorphism $\mathcal{C}_p^* \simeq \mathcal{C}_p$ mapping
$\sum_{i=0}^\infty a_i p^{-(i+1)}$ to $\sum_{i=0}^\infty a_i p^i$. -/
noncomputable def archimedeanCantorHomeomorphPadic :
    archimedeanCantorSet p ≃ₜ padicCantorSet p :=
  (archimedeanCantorHomeomorphSeq p).symm.trans (padicCantorHomeomorphSeq p)

theorem archimedeanCantorHomeomorphPadic_def :
    archimedeanCantorHomeomorphPadic p =
      (archimedeanCantorHomeomorphSeq p).symm.trans (padicCantorHomeomorphSeq p) := by rfl

@[simp] theorem archimedeanCantorHomeomorphPadic_apply_evenDigitRealEval
    (a : ℕ → {c : Fin p // Even c.1}) (ha : evenDigitRealEval p a ∈ archimedeanCantorSet p) :
    archimedeanCantorHomeomorphPadic p ⟨evenDigitRealEval p a, ha⟩ =
      ⟨∑' i : ℕ, (((a i).1 : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ i,
        tsum_evenDigit_mem_padicCantorSet p a⟩ := by
  have hmk : (⟨evenDigitRealEval p a, ha⟩ : archimedeanCantorSet p) =
      archimedeanCantorHomeomorphSeq p a := Subtype.ext rfl
  rw [archimedeanCantorHomeomorphPadic_def, hmk, Homeomorph.trans_apply,
    Homeomorph.symm_apply_apply]; exact Subtype.ext rfl

private def evenDigitEquivCantorDigit : {c : Fin p // Even c.1} ≃ cantorDigitSet p where
  toFun c := ⟨Fin.cast (pow_one p).symm c.1, mem_cantorDigitSet_iff.mpr c.2⟩
  invFun c := ⟨Fin.cast (pow_one p) c.1, mem_cantorDigitSet_iff.mp c.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def oddDigitEquivComplCantorDigit :
    {c : Fin p // Odd c.1} ≃ {c : Fin (p ^ 1) // c ∉ cantorDigitSet p} where
  toFun c := ⟨Fin.cast (pow_one p).symm c.1,
    by rw [mem_cantorDigitSet_iff]; exact Nat.not_even_iff_odd.mpr c.2⟩
  invFun c := ⟨Fin.cast (pow_one p) c.1,
    Nat.not_even_iff_odd.mp (by simpa [mem_cantorDigitSet_iff] using c.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Explicit bijection between the connected-component index set of $\mathcal{CS}_p^*$ ($p > 2$)
and the ball index set $\mathbb{N}$ of $\mathcal{CS}_p$. -/
noncomputable def cantorComponentEquivBall (hp2 : 2 < p) :
    (Σ n : ℕ, (Fin n → {c : Fin p // Even c.1}) × {c : Fin p // Odd c.1}) ≃ ℕ :=
  (Equiv.sigmaCongrRight fun _ ↦
    Equiv.prodCongr (Equiv.piCongrRight fun _ ↦ evenDigitEquivCantorDigit p)
      (oddDigitEquivComplCantorDigit p)).trans
    (digitSubsetIndexEquiv p 1 (cantorDigitSet p) (nonempty_cantorDigitSet p)
      (by rw [card_cantorDigitSet_of_two_lt p hp2, pow_one]; omega)).symm

/-- Agreement between the Lebesgue measure of every deleted open component of $\mathcal{CS}_p^*$
and the Haar volume of the corresponding ball of $\mathcal{CS}_p$ ($p > 2$). -/
theorem volume_archimedeanCantorComponent_eq_ballVolume (hp2 : 2 < p)
    (idx : Σ n : ℕ, (Fin n → {c : Fin p // Even c.1}) × {c : Fin p // Odd c.1}) :
    (volume (archimedeanCantorComponent p idx.1 idx.2.1 idx.2.2)).toReal =
      (cantorString p).ballVolume (cantorComponentEquivBall p hp2 idx) := by
  have hp0 := prime_pos_real_z p
  rw [(properties_archimedeanCantorComponent p idx.1 idx.2.1 idx.2.2).2.2.1,
    ENNReal.toReal_ofReal (by positivity), cantorString_def, BallFamily.ballVolume_eq_scale,
    BallFamily.scale_def, digitSubsetString_def]
  let t : DigitSubsetIndex p 1 (cantorDigitSet p) :=
    ⟨idx.1, (fun k ↦ evenDigitEquivCantorDigit p (idx.2.1 k),
      oddDigitEquivComplCantorDigit p idx.2.2)⟩
  have heq : digitSubsetIndexEquiv p 1 (cantorDigitSet p) (nonempty_cantorDigitSet p)
      (card_cantorDigitSet_lt p) (cantorComponentEquivBall p hp2 idx) = t :=
    Equiv.apply_symm_apply _ t
  change ((p : ℝ)⁻¹) ^ (idx.1 + 1) =
    (p : ℝ) ^ (-((((digitSubsetIndexEquiv p 1 (cantorDigitSet p) (nonempty_cantorDigitSet p)
      (card_cantorDigitSet_lt p) (cantorComponentEquivBall p hp2 idx)).1 + 1) * 1 : ℕ) : ℤ))
  rw [heq, mul_one, zpow_neg, zpow_natCast, inv_pow]

/-- The archimedean--nonarchimedean symmetric Cantor string
$\mathcal{CS}_p^* \times \mathcal{CS}_p \subseteq \mathbb{R} \times \mathbb{Q}_p$. -/
noncomputable def symmetricCantorString : Set (ℝ × ℚ_[p]) :=
  archimedeanCantorString p ×ˢ (cantorString p).support

theorem symmetricCantorString_def :
    symmetricCantorString p = archimedeanCantorString p ×ˢ (cantorString p).support := by rfl

@[simp, grind =] theorem mem_symmetricCantorString_iff {z : ℝ × ℚ_[p]} :
    z ∈ symmetricCantorString p ↔
      z.1 ∈ archimedeanCantorString p ∧ z.2 ∈ (cantorString p).support := by exact Set.mem_prod

end PrimeStringsAndCantor

/-! ### Part 4: Specializations to $p = 2$, $p = 3$, and $p = 5$ -/

/-- The $2$-adic Cantor string $\mathcal{CS}_2$ is a $2$-adic fractal string. -/
theorem isFractalString_twoAdicCantorString : (cantorString 2).IsFractalString :=
  isFractalString_digitSubsetString 2 1 (cantorDigitSet 2)
    (nonempty_cantorDigitSet 2) (card_cantorDigitSet_lt 2)

/-- The $2$-adic Cantor string $\mathcal{CS}_2$ has Minkowski--Bouligand dimension $0$. -/
theorem minkowskiDim_twoAdicCantorString : (cantorString 2).minkowskiDim = 0 := by
  rw [cantorString_def, minkowskiDim_digitSubsetString, card_cantorDigitSet_two]; simp

/-- The $2$-adic Cantor string $\mathcal{CS}_2$ has oscillatory period $2\pi / \log 2$. -/
theorem hasOscillatoryPeriod_twoAdicCantorString :
    (cantorString 2).HasOscillatoryPeriod (2 * Real.pi / Real.log 2) := by
  simpa using hasOscillatoryPeriod_cantorString 2

/-- Closed-form geometric zeta function $\zeta_{\mathcal{CS}_2}(s) = \frac{1}{2^s - 1}$. -/
theorem twoAdicCantorZeta_eq (s : ℂ) :
    digitSubsetZeta 2 1 (cantorDigitSet 2).card s = 1 / ((2 : ℂ) ^ s - 1) := by
  rw [digitSubsetZeta_def, card_cantorDigitSet_two]; norm_num

/-- Simple-pole residue $1 / \log 2$ at every complex dimension of $\zeta_{\mathcal{CS}_2}$. -/
theorem residue_twoAdicCantorZeta {ω : ℂ}
    (hω : ω ∈ complexDimensions (digitSubsetZeta 2 1 (cantorDigitSet 2).card)) :
    TauCeti.Contour.residue (digitSubsetZeta 2 1 (cantorDigitSet 2).card) ω =
      (1 : ℂ) / (Real.log 2 : ℂ) := by
  have h := residue_digitSubsetZeta_of_mem_complexDimensions 2 1
    (nonempty_cantorDigitSet 2) (card_cantorDigitSet_lt 2) hω
  rw [card_cantorDigitSet_two] at h ⊢; rw [h]; push_cast; norm_num

/-- The $2$-adic Cantor string $\mathcal{CS}_2$ is not self-similar. -/
theorem not_isSelfSimilar_twoAdicCantorString : ¬ (cantorString 2).IsSelfSimilar := by
  rw [cantorString_def, isSelfSimilar_digitSubsetString_iff, card_cantorDigitSet_two]; decide

/-- The $2$-adic Cantor set $\mathcal{C}_2 \subseteq \mathbb{Z}_2$ equals $\{0\}$. -/
theorem padicCantorSet_two_eq_singleton_zero : padicCantorSet 2 = {0} := by
  ext x
  simp only [Set.mem_singleton_iff, mem_padicCantorSet_iff_even_digit, ← PadicInt.digit_def]
  refine ⟨fun h ↦ PadicInt.ext_digit fun n ↦ ?_, fun hx n ↦ by rw [hx, PadicInt.zero_digit]; simp⟩
  have hlt : x.digit n < 2 := x.digit_lt n
  rcases h n with ⟨k, hk⟩; rw [PadicInt.zero_digit]; omega

private lemma digitSubsetCenterZ_twoAdicCantor :
    ∀ (n : ℕ) (w : Fin n → cantorDigitSet 2)
      (c : {c : Fin (2 ^ 1) // c ∉ cantorDigitSet 2}),
      digitSubsetCenterZ 2 1 (cantorDigitSet 2) n w c.1 = (2 : ℤ_[2]) ^ n
  | 0, _, c => by
    have hc1 : (c.1 : ℕ) = 1 := by
      have hlt : (c.1 : ℕ) < 2 := by simpa using c.1.2
      have hne0 : (c.1 : ℕ) ≠ 0 := fun h0 ↦ c.2 (mem_cantorDigitSet_iff.mpr (by simp [h0]))
      omega
    change ((c.1 : ℕ) : ℤ_[2]) = (2 : ℤ_[2]) ^ 0; rw [hc1]; simp
  | n + 1, w, c => by
    have hw0 : ((w 0).1 : ℕ) = 0 := by
      have hlt : ((w 0).1 : ℕ) < 2 := by simpa using (w 0).1.2
      rcases mem_cantorDigitSet_iff.mp (w 0).2 with ⟨k, hk⟩; omega
    change digitSubsetIFS 2 1 (cantorDigitSet 2) (w 0)
      (digitSubsetCenterZ 2 1 (cantorDigitSet 2) n (w ∘ Fin.succ) c.1) = (2 : ℤ_[2]) ^ (n + 1)
    rw [digitSubsetIFS_apply, digitSubsetCenterZ_twoAdicCantor n (w ∘ Fin.succ) c, hw0]
    simp [pow_succ']

/-- Explicit ball-union decomposition $\mathcal{CS}_2 = \bigcup_{n=0}^\infty (2^n + 2^{n+1}
\mathbb{Z}_2)$. -/
theorem support_twoAdicCantorString_eq_iUnion :
    (cantorString 2).support =
      ⋃ n : ℕ, Metric.closedBall ((2 : ℚ_[2]) ^ n) ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))) := by
  let e := digitSubsetIndexEquiv 2 1 (cantorDigitSet 2)
    (nonempty_cantorDigitSet 2) (card_cantorDigitSet_lt 2)
  have hball : ∀ t : DigitSubsetIndex 2 1 (cantorDigitSet 2),
      (cantorString 2).ball (e.symm t) =
        Metric.closedBall ((2 : ℚ_[2]) ^ t.1) ((2 : ℝ) ^ (-((t.1 + 1 : ℕ) : ℤ))) := fun t ↦ by
    rw [cantorString_def, BallFamily.ball_def, BallFamily.scale_def, digitSubsetString_def]
    dsimp only [e]
    rw [Equiv.apply_symm_apply, digitSubsetCenterZ_twoAdicCantor t.1 t.2.1 t.2.2, mul_one]
    push_cast; rfl
  rw [BallFamily.support_def, ← e.symm.surjective.iUnion_comp]
  ext z; simp only [Set.mem_iUnion, hball]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t.1, ht⟩, fun ⟨n, hn⟩ ↦
    ⟨⟨n, (fun _ ↦ ⟨⟨0, by decide⟩, zero_mem_cantorDigitSet 2⟩,
      ⟨⟨1, by decide⟩, one_not_mem_cantorDigitSet 2⟩)⟩, hn⟩⟩

scoped instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The $3$-adic Cantor string $\mathcal{CS}_3$ has dimension $\log 2 / \log 3$. -/
theorem minkowskiDim_threeAdicCantorString :
    (cantorString 3).minkowskiDim = Real.log 2 / Real.log 3 := by
  rw [minkowskiDim_cantorString_of_two_lt 3 (by decide)]; norm_num

/-- Closed-form geometric zeta function $\zeta_{\mathcal{CS}_3}(s) = \frac{1}{3^s - 2}$. -/
theorem threeAdicCantorZeta_eq (s : ℂ) :
    digitSubsetZeta 3 1 (cantorDigitSet 3).card s = 1 / ((3 : ℂ) ^ s - 2) := by
  rw [digitSubsetZeta_def, show (cantorDigitSet 3).card = 2 by decide]; norm_num

/-- The $5$-adic Cantor string $\mathcal{CS}_5$ has dimension $\log 3 / \log 5$. -/
theorem minkowskiDim_fiveAdicCantorString :
    (cantorString 5).minkowskiDim = Real.log 3 / Real.log 5 := by
  rw [minkowskiDim_cantorString_of_two_lt 5 (by decide)]; norm_num

/-- Closed-form geometric zeta function $\zeta_{\mathcal{CS}_5}(s) = \frac{2}{5^s - 3}$. -/
theorem fiveAdicCantorZeta_eq (s : ℂ) :
    digitSubsetZeta 5 1 (cantorDigitSet 5).card s = 2 / ((5 : ℂ) ^ s - 3) := by
  rw [digitSubsetZeta_def, show (cantorDigitSet 5).card = 3 by decide]; norm_num

end Papers.arxiv_2012_11535
