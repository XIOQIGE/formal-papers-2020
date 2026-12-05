module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hideto Nakashima, Piotr Graczyk, "Analysis
   on Lambert-Tsallis functions", arXiv:2011.06199 (v1), https://arxiv.org/abs/2011.06199. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Topology.Order.IntermediateValue

/-!
# Core Carriers and Complex Domains for Lambert-Tsallis Functions

Foundational complex carriers, holomorphy domains, complex derivatives, real and imaginary part
formulas, off-axis implicit boundary function, connected principal domain $\Omega_{\kappa,\gamma}$,
real cut $\mathcal{S}$, slit-complement domain $\mathbb{C} \setminus \overline{\mathcal{S}}$, and
main-branch inverse predicates for Hideto Nakashima and Piotr Graczyk, *Analysis on
Lambert-Tsallis functions* (`arXiv:2011.06199v1`), formalized under standard Lean axioms.

## Main declarations

* `tsallisExp`, `domainF`, `tsallisFun`: deformed exponential $\exp_\kappa(z)$, holomorphy domain
  $\mathcal{D}(f_{\kappa,\gamma})$, and generalized Tsallis function $f_{\kappa,\gamma}(z)$.
* `implicitFOffAxis`, `HasPositiveF`, `omegaDomain`: off-axis boundary function $F(x,y)$, its
  real-axis positivity extension, and the connected principal domain $\Omega_{\kappa,\gamma}$.
* `cutSetS`, `slitComplement`, `isConnected_slitComplement`: real cut $\mathcal{S}$ and connected
  slit-complement domain $\mathbb{C} \setminus \overline{\mathcal{S}}$.
* `localBranchW`, `IsMainBranchOn`, `HasMainBranch`, `tsallisFun_comp_isMainBranchOn`: local
  inverse $w_{\kappa,\gamma}$ at $0$, main-branch predicates, and global right-inverse/injectivity.

## Source correspondence

* Section 1.1–1.2 (`Analysis_of_Lambert_Tsallis_functions.tex`, lines 165–298): equations (1)–(5),
  the unnumbered defining display for $\Omega_{\kappa,\gamma}$ (line 276), and Definition 1.1.
-/

@[expose] public section

namespace Papers.arxiv_2011_06199

open Filter Set
open scoped Topology ComplexConjugate

private lemma re_im_ofReal_add_I (a b : ℝ) :
    ((a : ℂ) + (b : ℂ) * Complex.I).re = a ∧ ((a : ℂ) + (b : ℂ) * Complex.I).im = b := by
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add,
    and_self]

/-! ### Tsallis Exponential, Domain, and Generalized Tsallis Function -/

/-- Tsallis deformed exponential $\exp_\kappa(z)$, equal to $(1 + z/\kappa)^\kappa$ for finite
$\kappa$ and $e^z$ at $\kappa = \infty$. -/
noncomputable def tsallisExp (κ : WithTop ℝ) (z : ℂ) : ℂ :=
  match κ with | (k : ℝ) => (1 + z / (k : ℂ)) ^ (k : ℂ) | ⊤ => Complex.exp z
theorem tsallisExp_def (κ : WithTop ℝ) (z : ℂ) :
    tsallisExp κ z = match κ with | (k : ℝ) => (1 + z / (k : ℂ)) ^ (k : ℂ) | ⊤ => Complex.exp z :=
  rfl
@[simp] theorem tsallisExp_coe (k : ℝ) (z : ℂ) :
    tsallisExp (k : WithTop ℝ) z = (1 + z / (k : ℂ)) ^ (k : ℂ) := rfl
@[simp] theorem tsallisExp_top (z : ℂ) : tsallisExp ⊤ z = Complex.exp z := rfl
@[simp] theorem tsallisExp_zero (κ : WithTop ℝ) : tsallisExp κ 0 = 1 := by cases κ <;> simp

/-- As $\kappa \to +\infty$, $(1 + z/\kappa)^\kappa$ converges pointwise to $e^z$. -/
theorem tendsto_tsallisExp_atTop (z : ℂ) :
    Tendsto (fun k : ℝ ↦ tsallisExp (k : WithTop ℝ) z) atTop (𝓝 (Complex.exp z)) := by
  rcases eq_or_ne z 0 with rfl | hz; · simp
  have hdiv : Tendsto (fun k : ℝ ↦ z / (k : ℂ)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| ((tendsto_const_nhds (x := ‖z‖)).div_atTop
      tendsto_id).congr' <| (eventually_gt_atTop (0 : ℝ)).mono fun k hk ↦ by
        dsimp; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hk.le]
  have hdiv_nhds : Tendsto (fun k : ℝ ↦ z / (k : ℂ)) atTop (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hdiv, (eventually_gt_atTop (0 : ℝ)).mono fun _ hk ↦
      div_ne_zero hz (Complex.ofReal_ne_zero.mpr hk.ne')⟩
  have hslope : Tendsto (fun w : ℂ ↦ w⁻¹ * Complex.log (1 + w)) (𝓝[≠] 0) (𝓝 1) := by
    simpa [slope_def_field] using
      (((hasDerivAt_id (0 : ℂ)).const_add 1).clog (by simp)).tendsto_slope_zero
  have hprod : Tendsto (fun k : ℝ ↦ Complex.log (1 + z / (k : ℂ)) * (k : ℂ)) atTop (𝓝 z) :=
    (one_mul z ▸ (hslope.comp hdiv_nhds).mul_const z).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun k hk ↦ by
        have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'; dsimp; field_simp [hz, hkC])
  refine ((Complex.continuous_exp.tendsto z).comp hprod).congr' ?_
  filter_upwards [(by simpa using hdiv.const_add 1 : Tendsto (fun k : ℝ ↦ 1 + z / (k : ℂ))
    atTop (𝓝 1)).eventually (isOpen_compl_singleton.mem_nhds one_ne_zero)] with k hk
  exact (Complex.cpow_def_of_ne_zero hk (k : ℂ)).symm

/-- Complex domain of holomorphy $\mathcal{D}(f_{\kappa,\gamma})$ of the generalized Tsallis
function, removing $1 + \gamma z = 0$, the pole $1 + z/\kappa = 0$ for negative integers $\kappa$,
and $1 + z/\kappa \notin \mathbb{C} \setminus (-\infty, 0]$ for non-integer finite $\kappa$. -/
def domainF (κ : WithTop ℝ) (γ : ℝ) : Set ℂ :=
  match κ with
  | ⊤ => {z : ℂ | 1 + (γ : ℂ) * z ≠ 0}
  | (k : ℝ) => {z : ℂ | k ≠ 0 ∧ 1 + (γ : ℂ) * z ≠ 0 ∧
      ((∃ n : ℤ, k = n) → k < 0 → 1 + z / (k : ℂ) ≠ 0) ∧
      ((¬ ∃ n : ℤ, k = n) → 1 + z / (k : ℂ) ∈ Complex.slitPlane)}
@[simp] theorem domainF_top (γ : ℝ) : domainF ⊤ γ = {z : ℂ | 1 + (γ : ℂ) * z ≠ 0} := rfl
@[simp] theorem domainF_zero (γ : ℝ) : domainF 0 γ = ∅ := by
  ext; change _ ∈ domainF ((0 : ℝ) : WithTop ℝ) γ ↔ _; simp [domainF]
theorem domainF_coe_zero (γ : ℝ) : domainF ((0 : ℝ) : WithTop ℝ) γ = ∅ := domainF_zero γ
/-- For positive integer $\kappa$, $\mathcal{D}(f_{\kappa,\gamma})$ removes $1 + \gamma z = 0$. -/
theorem domainF_of_pos_int {k : ℝ} (hk : 0 < k) (hint : ∃ n : ℤ, k = n) (γ : ℝ) :
    domainF (k : WithTop ℝ) γ = {z : ℂ | 1 + (γ : ℂ) * z ≠ 0} := by
  ext; simp [domainF, hk.ne', hint, not_lt.mpr hk.le]
/-- For negative integer $\kappa$, $\mathcal{D}(f_{\kappa,\gamma})$ removes $1 + \gamma z = 0$ and
$1 + z/\kappa = 0$. -/
theorem domainF_of_neg_int {k : ℝ} (hk : k < 0) (hint : ∃ n : ℤ, k = n) (γ : ℝ) :
    domainF (k : WithTop ℝ) γ = {z : ℂ | 1 + (γ : ℂ) * z ≠ 0 ∧ 1 + z / (k : ℂ) ≠ 0} := by
  ext; simp [domainF, hk.ne, hint, hk]
/-- For nonzero non-integer finite $\kappa$, $\mathcal{D}(f_{\kappa,\gamma})$ requires
$1 + \gamma z \neq 0$ and $1 + z/\kappa \in \mathbb{C} \setminus (-\infty, 0]$. -/
theorem domainF_of_not_int {k : ℝ} (hk0 : k ≠ 0) (hnint : ¬ ∃ n : ℤ, k = n) (γ : ℝ) :
    domainF (k : WithTop ℝ) γ =
      {z : ℂ | 1 + (γ : ℂ) * z ≠ 0 ∧ 1 + z / (k : ℂ) ∈ Complex.slitPlane} := by
  ext; simp [domainF, hk0, hnint]
/-- The domain $\mathcal{D}(f_{\kappa,\gamma})$ is an open subset of $\mathbb{C}$. -/
theorem isOpen_domainF (κ : WithTop ℝ) (γ : ℝ) : IsOpen (domainF κ γ) := by
  have hlin : IsOpen {z : ℂ | 1 + (γ : ℂ) * z ≠ 0} :=
    isOpen_ne_fun (continuous_const.add (continuous_const.mul continuous_id)) continuous_const
  cases κ with
  | top => exact hlin
  | coe k =>
    rcases eq_or_ne k 0 with rfl | hk0; · exact domainF_coe_zero γ ▸ isOpen_empty
    by_cases hint : ∃ n : ℤ, k = n
    · rcases lt_or_ge k 0 with hkneg | hkpos
      · exact (domainF_of_neg_int hkneg hint γ) ▸ hlin.inter
          (isOpen_ne_fun (continuous_const.add (continuous_id.div_const _)) continuous_const)
      · exact (domainF_of_pos_int (lt_of_le_of_ne hkpos hk0.symm) hint γ) ▸ hlin
    · exact (domainF_of_not_int hk0 hint γ) ▸ hlin.inter
        (Complex.isOpen_slitPlane.preimage (continuous_const.add (continuous_id.div_const _)))
/-- The origin belongs to $\mathcal{D}(f_{\kappa,\gamma})$ whenever $\kappa \neq 0$. -/
theorem zero_mem_domainF {κ : WithTop ℝ} (hκ : κ ≠ 0) (γ : ℝ) : (0 : ℂ) ∈ domainF κ γ := by
  cases κ with | top => simp | coe k => simp [domainF, show k ≠ 0 from fun h ↦ hκ (by simp [h])]
/-- The domain $\mathcal{D}(f_{\kappa,\gamma})$ is stable under complex conjugation. -/
theorem conj_mem_domainF {κ : WithTop ℝ} {γ : ℝ} {z : ℂ} (hz : z ∈ domainF κ γ) :
    conj z ∈ domainF κ γ := by
  cases κ with
  | top => exact fun h0 ↦ hz (by simpa using congr_arg conj h0)
  | coe k =>
    refine ⟨hz.1, fun h0 ↦ hz.2.1 (by simpa using congr_arg conj h0),
      fun hi hn h0 ↦ hz.2.2.1 hi hn (by simpa using congr_arg conj h0), fun hni ↦ ?_⟩
    rw [show 1 + conj z / (k : ℂ) = conj (1 + z / (k : ℂ)) by simp, Complex.mem_slitPlane_iff]
    exact (Complex.mem_slitPlane_iff.mp (hz.2.2.2 hni)).imp (by simp) (by simp)

/-- Generalized Tsallis function $f_{\kappa,\gamma}(z) = \frac{z}{1 + \gamma z}\exp_\kappa(z)$. -/
noncomputable def tsallisFun (κ : WithTop ℝ) (γ : ℝ) (z : ℂ) : ℂ :=
  z / (1 + (γ : ℂ) * z) * tsallisExp κ z
theorem tsallisFun_def (κ : WithTop ℝ) (γ : ℝ) (z : ℂ) :
    tsallisFun κ γ z = z / (1 + (γ : ℂ) * z) * tsallisExp κ z := rfl
theorem tsallisFun_coe (k γ : ℝ) (z : ℂ) :
    tsallisFun (k : WithTop ℝ) γ z = z / (1 + (γ : ℂ) * z) * (1 + z / (k : ℂ)) ^ (k : ℂ) := rfl
theorem tsallisFun_top (γ : ℝ) (z : ℂ) :
    tsallisFun ⊤ γ z = z / (1 + (γ : ℂ) * z) * Complex.exp z := rfl
@[simp] theorem tsallisFun_zero (κ : WithTop ℝ) (γ : ℝ) : tsallisFun κ γ 0 = 0 := by
  simp [tsallisFun]
/-- At $(\kappa, \gamma) = (\infty, 0)$, $f_{\infty, 0}(z)$ equals the Lambert map $z e^z$. -/
theorem tsallisFun_infty_zero (z : ℂ) : tsallisFun ⊤ 0 z = z * Complex.exp z := by simp [tsallisFun]
/-- On $\mathcal{D}(f_{\kappa,\gamma})$, $f_{\kappa,\gamma}$ commutes with complex conjugation. -/
theorem tsallisFun_conj {κ : WithTop ℝ} {γ : ℝ} {z : ℂ} (hz : z ∈ domainF κ γ) :
    tsallisFun κ γ (conj z) = conj (tsallisFun κ γ z) := by
  cases κ with
  | top => simp [tsallisFun, Complex.exp_conj]
  | coe k =>
    by_cases hint : ∃ n : ℤ, k = n
    · rcases hint with ⟨n, rfl⟩; simp [tsallisFun, Complex.cpow_intCast]
    · have hconj_pow : (1 + conj z / (k : ℂ)) ^ (k : ℂ) = conj ((1 + z / (k : ℂ)) ^ (k : ℂ)) := by
        rw [show 1 + conj z / (k : ℂ) = conj (1 + z / (k : ℂ)) by simp,
          Complex.conj_cpow _ _ (Complex.slitPlane_arg_ne_pi (hz.2.2.2 hint))]; simp
      simp [tsallisFun, hconj_pow]
/-- For real $x \in \mathcal{D}(f_{\kappa,\gamma})$, $f_{\kappa,\gamma}(x)$ has zero imaginary
part. -/
theorem tsallisFun_ofReal_im_eq_zero {κ : WithTop ℝ} {γ x : ℝ} (hx : (x : ℂ) ∈ domainF κ γ) :
    (tsallisFun κ γ x).im = 0 :=
  Complex.conj_eq_iff_im.mp (by simpa using (tsallisFun_conj hx).symm)
private lemma hasStrictDerivAt_rat {γ : ℝ} {z : ℂ} (hγz : 1 + (γ : ℂ) * z ≠ 0) :
    HasStrictDerivAt (fun w : ℂ ↦ w / (1 + (γ : ℂ) * w)) (1 / (1 + (γ : ℂ) * z) ^ 2) z :=
  ((hasStrictDerivAt_id z).div
    (by simpa using ((hasStrictDerivAt_id z).const_mul (γ : ℂ)).const_add 1) hγz).congr_deriv
    (by simp; ring)
private lemma hasStrictDerivAt_tsallisExp_coe {k γ : ℝ} {z : ℂ}
    (hz : z ∈ domainF (k : WithTop ℝ) γ) :
    HasStrictDerivAt (fun w : ℂ ↦ (1 + w / (k : ℂ)) ^ (k : ℂ))
      ((1 + z / (k : ℂ)) ^ ((k : ℂ) - 1)) z ∧
      (1 + z / (k : ℂ)) ^ (k : ℂ) = (1 + z / (k : ℂ)) * (1 + z / (k : ℂ)) ^ ((k : ℂ) - 1) := by
  have haff : HasStrictDerivAt (fun w : ℂ ↦ 1 + w / (k : ℂ)) (1 / (k : ℂ)) z := by
    simpa [div_eq_mul_inv] using ((hasStrictDerivAt_id z).div_const (k : ℂ)).const_add 1
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.1
  by_cases hint : ∃ n : ℤ, k = n
  · obtain ⟨n, rfl⟩ := hint; have hn0 : n ≠ 0 := by exact_mod_cast hz.1
    have hzpow : 1 + z / ((n : ℝ) : ℂ) ≠ 0 ∨ 0 ≤ n :=
      (lt_or_ge n 0).imp (fun hn ↦ hz.2.2.1 ⟨n, rfl⟩ (by exact_mod_cast hn)) id
    have hfun : (fun w : ℂ ↦ (1 + w / ((n : ℝ) : ℂ)) ^ (((n : ℝ) : ℂ))) =
        fun w : ℂ ↦ (1 + w / ((n : ℝ) : ℂ)) ^ n := by
      ext w; rw [Complex.ofReal_intCast, Complex.cpow_intCast]
    have hsub : (((n : ℝ) : ℂ) - 1) = ((n - 1 : ℤ) : ℂ) := by push_cast; ring
    refine ⟨?_, ?_⟩
    · rw [hfun, hsub, Complex.cpow_intCast]
      refine ((hasStrictDerivAt_zpow n _ hzpow).comp z haff).congr_deriv ?_
      simp only [Complex.ofReal_intCast]
      rw [mul_comm (n : ℂ), mul_assoc, mul_one_div_cancel (by exact_mod_cast hn0), mul_one]
    · rw [hsub, Complex.cpow_intCast, Complex.ofReal_intCast, Complex.cpow_intCast]
      rcases hzpow with hne | hnonneg
      · have hne' : 1 + z / (n : ℂ) ≠ 0 := by simpa using hne
        rw [zpow_sub_one₀ hne', mul_comm, inv_mul_cancel_right₀ hne']
      · lift n to ℕ using hnonneg
        rw [show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega, zpow_natCast, zpow_natCast,
          ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero (by exact_mod_cast hn0))]
  · have hslit := hz.2.2.2 hint
    have hcomp := (Complex.hasStrictDerivAt_cpow_const (c := (k : ℂ)) hslit).comp z haff
    exact ⟨hcomp.congr_deriv (by rw [mul_comm (k : ℂ), mul_assoc, mul_one_div_cancel hkC, mul_one]),
      by simpa [add_sub_cancel] using
        Complex.cpow_add (1 : ℂ) ((k : ℂ) - 1) (Complex.slitPlane_ne_zero hslit)⟩

/-- Strict complex derivative of $f_{\kappa,\gamma}$ on $\mathcal{D}(f_{\kappa,\gamma})$ for
finite $\kappa$. -/
theorem hasStrictDerivAt_tsallisFun_coe {k γ : ℝ} {z : ℂ} (hz : z ∈ domainF (k : WithTop ℝ) γ) :
    HasStrictDerivAt (tsallisFun (k : WithTop ℝ) γ)
      ((((γ : ℂ) * z ^ 2 + (1 + 1 / (k : ℂ)) * z + 1) / (1 + (γ : ℂ) * z) ^ 2) *
        (1 + z / (k : ℂ)) ^ ((k : ℂ) - 1)) z := by
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.1
  obtain ⟨hexp, hsplit⟩ := hasStrictDerivAt_tsallisExp_coe hz
  refine ((hasStrictDerivAt_rat hz.2.1).mul hexp).congr_deriv ?_
  rw [hsplit]; field_simp [hz.2.1, hkC]; ring
/-- Complex derivative formula for $f_{\kappa,\gamma}$ at finite $\kappa$. -/
theorem deriv_tsallisFun_coe {k γ : ℝ} {z : ℂ} (hz : z ∈ domainF (k : WithTop ℝ) γ) :
    deriv (tsallisFun (k : WithTop ℝ) γ) z =
      (((γ : ℂ) * z ^ 2 + (1 + 1 / (k : ℂ)) * z + 1) / (1 + (γ : ℂ) * z) ^ 2) *
        (1 + z / (k : ℂ)) ^ ((k : ℂ) - 1) := (hasStrictDerivAt_tsallisFun_coe hz).hasDerivAt.deriv
/-- Strict complex derivative of $f_{\infty,\gamma}$ on $\mathcal{D}(f_{\infty,\gamma})$. -/
theorem hasStrictDerivAt_tsallisFun_top {γ : ℝ} {z : ℂ} (hz : z ∈ domainF ⊤ γ) :
    HasStrictDerivAt (tsallisFun ⊤ γ)
      ((((γ : ℂ) * z ^ 2 + z + 1) / (1 + (γ : ℂ) * z) ^ 2) * Complex.exp z) z := by
  have hγz : 1 + (γ : ℂ) * z ≠ 0 := hz
  refine ((hasStrictDerivAt_rat hγz).mul (Complex.hasStrictDerivAt_exp z)).congr_deriv ?_
  field_simp [hγz]; ring
/-- Complex derivative formula for $f_{\infty,\gamma}$ on $\mathcal{D}(f_{\infty,\gamma})$. -/
theorem deriv_tsallisFun_top {γ : ℝ} {z : ℂ} (hz : z ∈ domainF ⊤ γ) :
    deriv (tsallisFun ⊤ γ) z =
      (((γ : ℂ) * z ^ 2 + z + 1) / (1 + (γ : ℂ) * z) ^ 2) * Complex.exp z :=
  (hasStrictDerivAt_tsallisFun_top hz).hasDerivAt.deriv
/-- Holomorphy of $f_{\kappa,\gamma}$ on $\mathcal{D}(f_{\kappa,\gamma})$. -/
theorem differentiableOn_tsallisFun (κ : WithTop ℝ) (γ : ℝ) :
    DifferentiableOn ℂ (tsallisFun κ γ) (domainF κ γ) := fun _ hz ↦ match κ with
  | ⊤ => (hasStrictDerivAt_tsallisFun_top hz).hasDerivAt.differentiableAt.differentiableWithinAt
  | (_ : ℝ) =>
    (hasStrictDerivAt_tsallisFun_coe hz).hasDerivAt.differentiableAt.differentiableWithinAt
/-- At $z = 0$, $f_{\kappa,\gamma}$ has strict complex derivative $1$ whenever $\kappa \neq 0$. -/
theorem hasStrictDerivAt_tsallisFun_zero {κ : WithTop ℝ} (hκ : κ ≠ 0) (γ : ℝ) :
    HasStrictDerivAt (tsallisFun κ γ) 1 0 := by
  have hz := zero_mem_domainF hκ γ
  cases κ with
  | top => simpa using hasStrictDerivAt_tsallisFun_top hz
  | coe k => simpa using hasStrictDerivAt_tsallisFun_coe hz

/-! ### Argument Shift, Implicit Function, Principal Domain, and Main Branch -/

/-- Principal argument $\theta(x,y) = \mathrm{Arg}(1 + (x + i y)/\kappa)$ for finite $\kappa$. -/
noncomputable def argShift (k x y : ℝ) : ℝ :=
  Complex.arg (1 + ((x : ℂ) + (y : ℂ) * Complex.I) / (k : ℂ))
theorem argShift_def (k x y : ℝ) :
    argShift k x y = Complex.arg (1 + ((x : ℂ) + (y : ℂ) * Complex.I) / (k : ℂ)) := rfl

private lemma rat_re_im_div {γ x y : ℝ}
    (hγ : 1 + (γ : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) ≠ 0) :
    (((x : ℂ) + (y : ℂ) * Complex.I) / (1 + (γ : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I))) =
      (((x + γ * x ^ 2 + γ * y ^ 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) /
        (((1 + γ * x) ^ 2 + γ ^ 2 * y ^ 2 : ℝ) : ℂ) := by
  let z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I; let d : ℝ := (1 + γ * x) ^ 2 + γ ^ 2 * y ^ 2
  have hd : Complex.normSq (1 + (γ : ℂ) * z) = d := by simp [z, d, Complex.normSq_apply]; ring
  have hd0 : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hd ▸ (Complex.normSq_pos.mpr hγ).ne')
  rw [div_eq_div_iff hγ hd0]; simp only [d]; push_cast
  linear_combination -(γ : ℂ) * (y : ℂ) ^ 2 * Complex.I_sq
private lemma tsallisFun_coe_re_im {k γ x y : ℝ}
    (hw : 1 + ((x : ℂ) + (y : ℂ) * Complex.I) / (k : ℂ) ≠ 0)
    (hγ : 1 + (γ : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) ≠ 0) :
    let z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
    let c := ((1 + x / k) ^ 2 + (y / k) ^ 2) ^ (k / 2) / ((1 + γ * x) ^ 2 + γ ^ 2 * y ^ 2)
    (tsallisFun (k : WithTop ℝ) γ z).re =
        c * ((x + γ * x ^ 2 + γ * y ^ 2) * Real.cos (k * argShift k x y) -
          y * Real.sin (k * argShift k x y)) ∧
      (tsallisFun (k : WithTop ℝ) γ z).im =
        c * ((x + γ * x ^ 2 + γ * y ^ 2) * Real.sin (k * argShift k x y) +
          y * Real.cos (k * argShift k x y)) := by
  intro z c; let w : ℂ := 1 + z / (k : ℂ); let d : ℝ := (1 + γ * x) ^ 2 + γ ^ 2 * y ^ 2
  let r : ℝ := ((1 + x / k) ^ 2 + (y / k) ^ 2) ^ (k / 2)
  have hsq : ‖w‖ ^ 2 = (1 + x / k) ^ 2 + (y / k) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply,
      show w.re = 1 + x / k by simp [w, z, Complex.div_ofReal_re],
      show w.im = y / k by simp [w, z, Complex.div_ofReal_im]]; ring
  have hrpow : Real.exp (Real.log ‖w‖ * k) = r := by
    dsimp only [r]
    rw [Real.rpow_def_of_pos (hsq ▸ pow_pos (norm_pos_iff.mpr hw) 2), ← hsq, Real.log_pow]
    push_cast; ring_nf
  have hlog : Complex.log w * (k : ℂ) =
      ((Real.log ‖w‖ * k : ℝ) : ℂ) + ((k * argShift k x y : ℝ) : ℂ) * Complex.I := by
    rw [Complex.log, argShift, Complex.ofReal_mul, Complex.ofReal_mul]; ring
  have hpow : w ^ (k : ℂ) = (r : ℂ) *
      ((Real.cos (k * argShift k x y) : ℂ) + (Real.sin (k * argShift k x y) : ℂ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero hw, hlog, Complex.exp_add_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, ← Complex.ofReal_exp, hrpow]
  have hf : tsallisFun (k : WithTop ℝ) γ z =
      ((c * ((x + γ * x ^ 2 + γ * y ^ 2) * Real.cos (k * argShift k x y) -
        y * Real.sin (k * argShift k x y)) : ℝ) : ℂ) +
      ((c * ((x + γ * x ^ 2 + γ * y ^ 2) * Real.sin (k * argShift k x y) +
        y * Real.cos (k * argShift k x y)) : ℝ) : ℂ) * Complex.I := by
    rw [tsallisFun_coe, rat_re_im_div hγ, hpow,
      show (((1 + γ * x) ^ 2 + γ ^ 2 * y ^ 2 : ℝ) : ℂ) = (d : ℂ) from rfl, show c = r / d from rfl]
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_div]
    linear_combination
      ((r : ℂ) / (d : ℂ)) * (y : ℂ) * (Real.sin (k * argShift k x y) : ℂ) * Complex.I_sq
  rw [hf]; exact re_im_ofReal_add_I _ _
/-- Explicit real part formula for $f_{\kappa,\gamma}(x + i y)$ at finite $\kappa$. -/
theorem tsallisFun_re_eq {k γ x y : ℝ}
    (hw : 1 + ((x : ℂ) + (y : ℂ) * Complex.I) / (k : ℂ) ≠ 0)
    (hγ : 1 + (γ : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) ≠ 0) :
    (tsallisFun (k : WithTop ℝ) γ ((x : ℂ) + (y : ℂ) * Complex.I)).re =
      (((1 + x / k) ^ 2 + (y / k) ^ 2) ^ (k / 2) / ((1 + γ * x) ^ 2 + γ ^ 2 * y ^ 2)) *
        ((x + γ * x ^ 2 + γ * y ^ 2) * Real.cos (k * argShift k x y) -
          y * Real.sin (k * argShift k x y)) := (tsallisFun_coe_re_im hw hγ).1
/-- Explicit imaginary part formula for $f_{\kappa,\gamma}(x + i y)$ at finite $\kappa$. -/
theorem tsallisFun_im_eq {k γ x y : ℝ}
    (hw : 1 + ((x : ℂ) + (y : ℂ) * Complex.I) / (k : ℂ) ≠ 0)
    (hγ : 1 + (γ : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) ≠ 0) :
    (tsallisFun (k : WithTop ℝ) γ ((x : ℂ) + (y : ℂ) * Complex.I)).im =
      (((1 + x / k) ^ 2 + (y / k) ^ 2) ^ (k / 2) / ((1 + γ * x) ^ 2 + γ ^ 2 * y ^ 2)) *
        ((x + γ * x ^ 2 + γ * y ^ 2) * Real.sin (k * argShift k x y) +
          y * Real.cos (k * argShift k x y)) := (tsallisFun_coe_re_im hw hγ).2
private lemma tsallisFun_top_re_im {γ x y : ℝ}
    (hγ : 1 + (γ : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) ≠ 0) :
    let z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
    let c := Real.exp x / ((1 + γ * x) ^ 2 + γ ^ 2 * y ^ 2)
    (tsallisFun ⊤ γ z).re =
        c * ((x + γ * x ^ 2 + γ * y ^ 2) * Real.cos y - y * Real.sin y) ∧
      (tsallisFun ⊤ γ z).im =
        c * ((x + γ * x ^ 2 + γ * y ^ 2) * Real.sin y + y * Real.cos y) := by
  intro z c; let d : ℝ := (1 + γ * x) ^ 2 + γ ^ 2 * y ^ 2
  have hexp : Complex.exp z =
      (Real.exp x : ℂ) * ((Real.cos y : ℂ) + (Real.sin y : ℂ) * Complex.I) := by
    rw [show z = (x : ℂ) + (y : ℂ) * Complex.I from rfl, Complex.exp_add_mul_I,
      ← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hf : tsallisFun ⊤ γ z =
      ((c * ((x + γ * x ^ 2 + γ * y ^ 2) * Real.cos y - y * Real.sin y) : ℝ) : ℂ) +
      ((c * ((x + γ * x ^ 2 + γ * y ^ 2) * Real.sin y + y * Real.cos y) : ℝ) : ℂ) *
        Complex.I := by
    rw [tsallisFun_top, rat_re_im_div hγ, hexp,
      show (((1 + γ * x) ^ 2 + γ ^ 2 * y ^ 2 : ℝ) : ℂ) = (d : ℂ) from rfl,
      show c = Real.exp x / d from rfl]
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_div]
    linear_combination ((Real.exp x : ℂ) / (d : ℂ)) * (y : ℂ) * (Real.sin y : ℂ) * Complex.I_sq
  rw [hf]; exact re_im_ofReal_add_I _ _
/-- Explicit real part formula for $f_{\infty,\gamma}(x + i y)$. -/
theorem tsallisFun_top_re_eq {γ x y : ℝ}
    (hγ : 1 + (γ : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) ≠ 0) :
    (tsallisFun ⊤ γ ((x : ℂ) + (y : ℂ) * Complex.I)).re =
      (Real.exp x / ((1 + γ * x) ^ 2 + γ ^ 2 * y ^ 2)) *
        ((x + γ * x ^ 2 + γ * y ^ 2) * Real.cos y - y * Real.sin y) := (tsallisFun_top_re_im hγ).1
/-- Explicit imaginary part formula for $f_{\infty,\gamma}(x + i y)$. -/
theorem tsallisFun_top_im_eq {γ x y : ℝ}
    (hγ : 1 + (γ : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) ≠ 0) :
    (tsallisFun ⊤ γ ((x : ℂ) + (y : ℂ) * Complex.I)).im =
      (Real.exp x / ((1 + γ * x) ^ 2 + γ ^ 2 * y ^ 2)) *
        ((x + γ * x ^ 2 + γ * y ^ 2) * Real.sin y + y * Real.cos y) := (tsallisFun_top_re_im hγ).2

/-- Off-axis implicit boundary function $F(x,y) = (x + \gamma x^2 + \gamma y^2) +
y \cot(\kappa \theta(x,y))$ (with $\kappa \theta(x,y)$ replaced by $y$ at $\kappa = \infty$). -/
noncomputable def implicitFOffAxis (κ : WithTop ℝ) (γ x y : ℝ) : ℝ :=
  match κ with
  | (k : ℝ) => (x + γ * x ^ 2 + γ * y ^ 2) +
      y * (Real.cos (k * argShift k x y) / Real.sin (k * argShift k x y))
  | ⊤ => (x + γ * x ^ 2 + γ * y ^ 2) + y * (Real.cos y / Real.sin y)
@[simp] theorem implicitFOffAxis_coe (k γ x y : ℝ) :
    implicitFOffAxis (k : WithTop ℝ) γ x y = (x + γ * x ^ 2 + γ * y ^ 2) +
      y * (Real.cos (k * argShift k x y) / Real.sin (k * argShift k x y)) := rfl
@[simp] theorem implicitFOffAxis_top (γ x y : ℝ) :
    implicitFOffAxis ⊤ γ x y = (x + γ * x ^ 2 + γ * y ^ 2) + y * (Real.cos y / Real.sin y) := rfl
/-- Nonvanishing predicate for the sine denominator in the cotangent term of $F(x,y)$. -/
def implicitFAngleValid (κ : WithTop ℝ) (x y : ℝ) : Prop :=
  match κ with | (k : ℝ) => Real.sin (k * argShift k x y) ≠ 0 | ⊤ => Real.sin y ≠ 0
@[simp] theorem implicitFAngleValid_coe (k x y : ℝ) :
    implicitFAngleValid (k : WithTop ℝ) x y ↔ Real.sin (k * argShift k x y) ≠ 0 := Iff.rfl
@[simp] theorem implicitFAngleValid_top (x y : ℝ) :
    implicitFAngleValid ⊤ x y ↔ Real.sin y ≠ 0 := Iff.rfl
private lemma argShift_neg_of_ne_zero {k x y : ℝ} (hk : k ≠ 0) (hy : y ≠ 0) :
    argShift k x (-y) = -argShift k x y := by
  let w : ℂ := 1 + ((x : ℂ) + (y : ℂ) * Complex.I) / (k : ℂ)
  have hw_im : w.im ≠ 0 :=
    (show w.im = y / k by simp [w, Complex.div_ofReal_im]) ▸ div_ne_zero hy hk
  rw [argShift, show 1 + ((x : ℂ) + ((-y : ℝ) : ℂ) * Complex.I) / (k : ℂ) = conj w by simp [w],
    Complex.arg_conj]
  split_ifs with h; · exact absurd h (Complex.slitPlane_arg_ne_pi (Or.inr hw_im))
  rfl
/-- The off-axis implicit function $F(x,y)$ is even in $y$. -/
@[simp] theorem implicitFOffAxis_neg_y (κ : WithTop ℝ) (γ x y : ℝ) :
    implicitFOffAxis κ γ x (-y) = implicitFOffAxis κ γ x y := by
  rcases eq_or_ne y 0 with rfl | hy; · simp
  cases κ with
  | top => simp [even_two.neg_pow, Real.cos_neg, Real.sin_neg, div_neg, mul_neg, neg_mul, neg_neg]
  | coe k =>
    rcases eq_or_ne k 0 with rfl | hk; · simp [implicitFOffAxis]
    simp only [implicitFOffAxis_coe, even_two.neg_pow, argShift_neg_of_ne_zero hk hy, mul_neg,
      Real.cos_neg, Real.sin_neg, div_neg, neg_mul, neg_neg]
/-- Nonvanishing of the sine denominator in $F(x,y)$ is invariant under $y \mapsto -y$. -/
@[simp] theorem implicitFAngleValid_neg_y (κ : WithTop ℝ) (x y : ℝ) :
    implicitFAngleValid κ x (-y) ↔ implicitFAngleValid κ x y := by
  rcases eq_or_ne y 0 with rfl | hy; · simp
  cases κ with
  | top => simp [Real.sin_neg]
  | coe k =>
    rcases eq_or_ne k 0 with rfl | hk <;>
      simp [implicitFAngleValid, *, argShift_neg_of_ne_zero, mul_neg, Real.sin_neg]
/-- Positivity condition $F(x,y) > 0$, evaluated off the real axis where the cotangent denominator
is nonzero and extended across $y = 0$ via deleted vertical limits $y \to 0$. -/
def HasPositiveF (κ : WithTop ℝ) (γ : ℝ) (z : ℂ) : Prop :=
  (z.im ≠ 0 ∧ implicitFAngleValid κ z.re z.im ∧ 0 < implicitFOffAxis κ γ z.re z.im) ∨
    (z.im = 0 ∧ (∀ᶠ y in 𝓝[≠] (0 : ℝ), implicitFAngleValid κ z.re y) ∧
      ∃ L : ℝ, 0 < L ∧ Tendsto (fun y : ℝ ↦ implicitFOffAxis κ γ z.re y) (𝓝[≠] (0 : ℝ)) (𝓝 L))
theorem hasPositiveF_def (κ : WithTop ℝ) (γ : ℝ) (z : ℂ) : HasPositiveF κ γ z ↔
    (z.im ≠ 0 ∧ implicitFAngleValid κ z.re z.im ∧ 0 < implicitFOffAxis κ γ z.re z.im) ∨
      (z.im = 0 ∧ (∀ᶠ y in 𝓝[≠] (0 : ℝ), implicitFAngleValid κ z.re y) ∧
        ∃ L : ℝ, 0 < L ∧ Tendsto (fun y : ℝ ↦ implicitFOffAxis κ γ z.re y) (𝓝[≠] (0 : ℝ)) (𝓝 L)) :=
  Iff.rfl
/-- Positivity of $F$ is preserved under complex conjugation. -/
theorem HasPositiveF.conj {κ : WithTop ℝ} {γ : ℝ} {z : ℂ} (hz : HasPositiveF κ γ z) :
    HasPositiveF κ γ (conj z) :=
  hz.imp (fun ⟨h1, h2, h3⟩ ↦ by simpa [h1] using ⟨h2, h3⟩)
    (fun ⟨h1, h2, L, hL, ht⟩ ↦ by simpa [h1] using ⟨h2, L, hL, ht⟩)

private lemma mul_sinc (t : ℝ) : t * Real.sinc t = Real.sin t := by
  rcases eq_or_ne t 0 with rfl | ht; · simp
  rw [Real.sinc_of_ne_zero ht, mul_div_cancel₀ _ ht]
private lemma sin_ne_zero_of_Ioo_pi {t : ℝ} (ht : t ≠ 0) (hpi : t ∈ Ioo (-Real.pi) Real.pi) :
    Real.sin t ≠ 0 :=
  mul_sinc t ▸ mul_ne_zero ht (Real.sinc_pos (abs_lt.mpr ⟨hpi.1, hpi.2⟩)).ne'
private def realAxisValid (κ : WithTop ℝ) (x : ℝ) : Prop :=
  match κ with | ⊤ => True | (k : ℝ) => k ≠ 0 ∧ 0 < 1 + x / k
private noncomputable def implicitFExt (κ : WithTop ℝ) (γ : ℝ) (z : ℂ) : ℝ :=
  (z.re + γ * z.re ^ 2 + γ * z.im ^ 2) + match κ with
    | ⊤ => Real.cos z.im / Real.sinc z.im
    | (k : ℝ) => ‖1 + z / (k : ℂ)‖ * Real.sinc (1 + z / (k : ℂ)).arg *
        Real.cos (k * (1 + z / (k : ℂ)).arg) / Real.sinc (k * (1 + z / (k : ℂ)).arg)

private lemma nhds_implicitFExt {κ : WithTop ℝ} {x : ℝ} (hx : realAxisValid κ x) (γ : ℝ) :
    ContinuousAt (implicitFExt κ γ) (x : ℂ) ∧
      implicitFExt κ γ (x : ℂ) =
        γ * x ^ 2 + (match κ with | ⊤ => 1 | (k : ℝ) => 1 + 1 / k) * x + 1 ∧
      ∀ᶠ z : ℂ in 𝓝 (x : ℂ), realAxisValid κ z.re ∧
        (z.im ≠ 0 → implicitFAngleValid κ z.re z.im ∧
          implicitFOffAxis κ γ z.re z.im = implicitFExt κ γ z) := by
  cases κ with
  | top =>
    refine ⟨ContinuousAt.add (Continuous.continuousAt (by fun_prop))
      ((Real.continuous_cos.comp Complex.continuous_im).continuousAt.div
        (Real.continuous_sinc.comp Complex.continuous_im).continuousAt (by simp)),
      by simp [implicitFExt]; ring, ?_⟩
    have him : Tendsto Complex.im (𝓝 (x : ℂ)) (𝓝 0) := by
      simpa using (Complex.continuous_im.continuousAt (x := (x : ℂ))).tendsto
    filter_upwards [him.eventually (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos)]
      with z hz
    refine ⟨trivial, fun hy ↦ ?_⟩; have hsin := sin_ne_zero_of_Ioo_pi hy hz
    have hsinc : Real.sinc z.im ≠ 0 := (Real.sinc_pos (abs_lt.mpr ⟨hz.1, hz.2⟩)).ne'
    refine ⟨hsin, ?_⟩; dsimp only [implicitFOffAxis, implicitFExt]; congr 1
    rw [← mul_sinc z.im]; field_simp [hy, hsinc]
  | coe k =>
    obtain ⟨hk, hkx⟩ := hx; let w : ℂ → ℂ := fun z ↦ 1 + z / (k : ℂ)
    have hw_cont : Continuous w := by fun_prop
    have hw_x : w (x : ℂ) = ((1 + x / k : ℝ) : ℂ) := by simp [w]
    have harg : ContinuousAt (fun z : ℂ ↦ (w z).arg) (x : ℂ) :=
      (Complex.continuousAt_arg (hw_x ▸ Complex.ofReal_mem_slitPlane.mpr hkx)).comp
        hw_cont.continuousAt
    have harg0 : (w (x : ℂ)).arg = 0 := by rw [hw_x, Complex.arg_ofReal_of_nonneg hkx.le]
    have hcont : ContinuousAt (implicitFExt (k : WithTop ℝ) γ) (x : ℂ) := by
      refine ContinuousAt.add (Continuous.continuousAt (by fun_prop)) ?_
      have hden0 : Real.sinc (k * (1 + (x : ℂ) / (k : ℂ)).arg) ≠ 0 := by
        change Real.sinc (k * (w (x : ℂ)).arg) ≠ 0; rw [harg0, mul_zero, Real.sinc_zero]
        exact one_ne_zero
      exact (((hw_cont.norm.continuousAt.mul (Real.continuous_sinc.continuousAt.comp harg)).mul
        (Real.continuous_cos.continuousAt.comp (harg.const_mul k)))).div
        (Real.continuous_sinc.continuousAt.comp (harg.const_mul k)) hden0
    have hval : implicitFExt (k : WithTop ℝ) γ (x : ℂ) = γ * x ^ 2 + (1 + 1 / k) * x + 1 := by
      have hnorm : ‖w (x : ℂ)‖ = 1 + x / k := by
        rw [hw_x, Complex.norm_real, Real.norm_of_nonneg hkx.le]
      change (x + γ * x ^ 2 + γ * (0 : ℝ) ^ 2) + ‖w (x : ℂ)‖ * Real.sinc (w (x : ℂ)).arg *
        Real.cos (k * (w (x : ℂ)).arg) / Real.sinc (k * (w (x : ℂ)).arg) = _
      rw [harg0, hnorm, mul_zero, Real.sinc_zero, Real.cos_zero]; ring
    have hkθ : Tendsto (fun z : ℂ ↦ k * (w z).arg) (𝓝 (x : ℂ)) (𝓝 0) := by
      simpa [harg0] using (harg.const_mul k).tendsto
    have hx_ev : ∀ᶠ z : ℂ in 𝓝 (x : ℂ), 0 < 1 + z.re / k :=
      (continuous_const.add (Complex.continuous_re.div_const k)).continuousAt.eventually
        (lt_mem_nhds (by simpa using hkx))
    refine ⟨hcont, hval, ?_⟩
    filter_upwards [hx_ev, hkθ.eventually (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos)]
      with z hzx hpi
    refine ⟨⟨hk, hzx⟩, fun hy ↦ ?_⟩
    have hw_eq : 1 + ((z.re : ℂ) + (z.im : ℂ) * Complex.I) / (k : ℂ) = w z := by
      simp [w, Complex.re_add_im]
    have hθ_eq : argShift k z.re z.im = (w z).arg := by rw [argShift, hw_eq]
    have hw_im : (w z).im = z.im / k := by rw [← hw_eq]; simp [Complex.div_ofReal_im]
    have hθ_ne : (w z).arg ≠ 0 := fun h0 ↦ div_ne_zero hy hk
      (by simpa [h0, hw_im] using (Complex.norm_mul_sin_arg (w z)).symm)
    have hsin := sin_ne_zero_of_Ioo_pi (mul_ne_zero hk hθ_ne) hpi
    have hsinc : Real.sinc (k * (w z).arg) ≠ 0 := (Real.sinc_pos (abs_lt.mpr ⟨hpi.1, hpi.2⟩)).ne'
    have hy_eq : z.im = k * ‖w z‖ * ((w z).arg * Real.sinc (w z).arg) := by
      rw [mul_sinc, mul_assoc, Complex.norm_mul_sin_arg, hw_im, mul_div_cancel₀ _ hk]
    refine ⟨by rwa [implicitFAngleValid_coe, hθ_eq], ?_⟩
    dsimp only [implicitFOffAxis, implicitFExt]; rw [hθ_eq]; congr 1
    change z.im * _ = ‖w z‖ * Real.sinc (w z).arg * Real.cos (k * (w z).arg) /
      Real.sinc (k * (w z).arg)
    rw [hy_eq, ← mul_sinc (k * (w z).arg)]; field_simp [hk, hθ_ne, hsinc]
private lemma realAxis_limit_aux {κ : WithTop ℝ} {x : ℝ} (hx : realAxisValid κ x) (γ : ℝ) :
    let L := γ * x ^ 2 + (match κ with | ⊤ => 1 | (k : ℝ) => 1 + 1 / k) * x + 1
    Tendsto (fun y : ℝ ↦ implicitFOffAxis κ γ x y) (𝓝[≠] (0 : ℝ)) (𝓝 L) ∧
      (HasPositiveF κ γ (x : ℂ) ↔ 0 < L) := by
  intro L; obtain ⟨hcont, hval, hev⟩ := nhds_implicitFExt hx γ
  have hvl : Tendsto (fun y : ℝ ↦ (x : ℂ) + (y : ℂ) * Complex.I) (𝓝 0) (𝓝 (x : ℂ)) := by
    simpa using ((by fun_prop : Continuous fun y : ℝ ↦ (x : ℂ) + (y : ℂ) * Complex.I).continuousAt
      (x := 0)).tendsto
  have htend : Tendsto (fun y : ℝ ↦ implicitFOffAxis κ γ x y) (𝓝[≠] (0 : ℝ)) (𝓝 L) := by
    rw [show L = implicitFExt κ γ (x : ℂ) from hval.symm]
    refine ((hcont.tendsto.comp hvl).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hvl.eventually hev)] with y hy hzy
    simpa using (hzy.2 (by simpa using hy)).2.symm
  have hang : ∀ᶠ y in 𝓝[≠] (0 : ℝ), implicitFAngleValid κ x y := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hvl.eventually hev)] with y hy hzy
    simpa using (hzy.2 (by simpa using hy)).1
  refine ⟨htend, ⟨fun h ↦ ?_, fun hpos ↦ Or.inr ⟨Complex.ofReal_im x, hang, _, hpos, htend⟩⟩⟩
  rcases h with ⟨him, -⟩ | ⟨-, -, M, hM, hM_tend⟩; · simp at him
  rwa [← tendsto_nhds_unique hM_tend htend]
/-- Deleted vertical limit $\lim_{y \to 0} F(x,y) = \gamma x^2 + x + 1$ at $\kappa = \infty$. -/
theorem tendsto_implicitFOffAxis_top (γ x : ℝ) :
    Tendsto (fun y : ℝ ↦ implicitFOffAxis ⊤ γ x y) (𝓝[≠] (0 : ℝ)) (𝓝 (γ * x ^ 2 + x + 1)) := by
  simpa using (realAxis_limit_aux (κ := ⊤) (x := x) trivial γ).1
/-- Deleted vertical limit $\lim_{y \to 0} F(x,y) = \gamma x^2 + (1 + 1/\kappa) x + 1$ for finite
$\kappa \neq 0$ with $1 + x/\kappa > 0$. -/
theorem tendsto_implicitFOffAxis_coe {k γ x : ℝ} (hk : k ≠ 0) (hx : 0 < 1 + x / k) :
    Tendsto (fun y : ℝ ↦ implicitFOffAxis (k : WithTop ℝ) γ x y) (𝓝[≠] (0 : ℝ))
      (𝓝 (γ * x ^ 2 + (1 + 1 / k) * x + 1)) := (realAxis_limit_aux (κ := k) ⟨hk, hx⟩ γ).1
/-- At $x = 0$, $\lim_{y \to 0} F(0,y) = 1$ whenever $\kappa \neq 0$. -/
theorem tendsto_implicitFOffAxis_zero_zero {κ : WithTop ℝ} (hκ : κ ≠ 0) (γ : ℝ) :
    Tendsto (fun y : ℝ ↦ implicitFOffAxis κ γ 0 y) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
  cases κ with
  | top => simpa using tendsto_implicitFOffAxis_top γ 0
  | coe k =>
    simpa using tendsto_implicitFOffAxis_coe (γ := γ) (x := 0)
      (fun h ↦ hκ (by simp [h])) (by simp)
/-- At $\kappa = \infty$, $F(x,0) > 0$ holds iff $\gamma x^2 + x + 1 > 0$. -/
theorem hasPositiveF_ofReal_top_iff (γ x : ℝ) :
    HasPositiveF ⊤ γ (x : ℂ) ↔ 0 < γ * x ^ 2 + x + 1 := by
  simpa using (realAxis_limit_aux (κ := ⊤) (x := x) trivial γ).2
/-- Real-axis positivity criterion for finite $\kappa \neq 0$ with $1 + x/\kappa > 0$. -/
theorem hasPositiveF_ofReal_coe_iff {k γ x : ℝ} (hk : k ≠ 0) (hx : 0 < 1 + x / k) :
    HasPositiveF (k : WithTop ℝ) γ (x : ℂ) ↔ 0 < γ * x ^ 2 + (1 + 1 / k) * x + 1 :=
  (realAxis_limit_aux (κ := (k : WithTop ℝ)) ⟨hk, hx⟩ γ).2

/-- Open interior of $\{z \in \mathcal{D}(f_{\kappa,\gamma}) \mid F(\mathrm{Re}\,z,
\mathrm{Im}\,z) > 0\}$. -/
noncomputable def omegaPosSet (κ : WithTop ℝ) (γ : ℝ) : Set ℂ :=
  interior {z ∈ domainF κ γ | HasPositiveF κ γ z}
theorem omegaPosSet_def (κ : WithTop ℝ) (γ : ℝ) :
    omegaPosSet κ γ = interior {z ∈ domainF κ γ | HasPositiveF κ γ z} := rfl
/-- Connected component $\Omega_{\kappa,\gamma}$ containing $0$ of `omegaPosSet κ γ`. -/
noncomputable def omegaDomain (κ : WithTop ℝ) (γ : ℝ) : Set ℂ :=
  connectedComponentIn (omegaPosSet κ γ) 0
theorem omegaDomain_def (κ : WithTop ℝ) (γ : ℝ) :
    omegaDomain κ γ = connectedComponentIn (omegaPosSet κ γ) 0 := rfl
/-- The principal domain $\Omega_{\kappa,\gamma}$ is open in $\mathbb{C}$. -/
theorem isOpen_omegaDomain (κ : WithTop ℝ) (γ : ℝ) : IsOpen (omegaDomain κ γ) :=
  isOpen_interior.connectedComponentIn
/-- Every point of $\Omega_{\kappa,\gamma}$ lies in $\mathcal{D}(f_{\kappa,\gamma})$. -/
theorem omegaDomain_subset_domainF (κ : WithTop ℝ) (γ : ℝ) : omegaDomain κ γ ⊆ domainF κ γ :=
  (connectedComponentIn_subset _ _).trans (interior_subset.trans fun _ hz ↦ hz.1)
/-- The origin belongs to `omegaPosSet κ γ` whenever $\kappa \neq 0$. -/
theorem zero_mem_omegaPosSet {κ : WithTop ℝ} (hκ : κ ≠ 0) (γ : ℝ) :
    (0 : ℂ) ∈ omegaPosSet κ γ := by
  rw [omegaPosSet, mem_interior_iff_mem_nhds]
  have hv0 : realAxisValid κ 0 := by
    cases κ with | top => trivial | coe k => exact ⟨fun h ↦ hκ (by simp [h]), by simp⟩
  obtain ⟨hcont, hval, hev⟩ := nhds_implicitFExt hv0 γ
  rw [Complex.ofReal_zero] at hcont hval hev
  have hpos : 0 < implicitFExt κ γ 0 := by rw [hval]; norm_num
  filter_upwards [(isOpen_domainF κ γ).mem_nhds (zero_mem_domainF hκ γ),
    hcont.eventually (lt_mem_nhds hpos), hev] with z hzdom hGz hz_off
  refine ⟨hzdom, ?_⟩; by_cases him : z.im = 0
  · have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simpa using him)
    rwa [hz_eq, (realAxis_limit_aux hz_off.1 γ).2, ← (nhds_implicitFExt hz_off.1 γ).2.1, ← hz_eq]
  · exact Or.inl ⟨him, (hz_off.2 him).1, (hz_off.2 him).2 ▸ hGz⟩
/-- The origin belongs to $\Omega_{\kappa,\gamma}$ whenever $\kappa \neq 0$. -/
theorem zero_mem_omegaDomain {κ : WithTop ℝ} (hκ : κ ≠ 0) (γ : ℝ) :
    (0 : ℂ) ∈ omegaDomain κ γ := mem_connectedComponentIn (zero_mem_omegaPosSet hκ γ)
/-- The principal domain $\Omega_{\kappa,\gamma}$ is nonempty and connected for $\kappa \neq 0$. -/
theorem isConnected_omegaDomain {κ : WithTop ℝ} (hκ : κ ≠ 0) (γ : ℝ) :
    IsConnected (omegaDomain κ γ) :=
  isConnected_connectedComponentIn_iff.mpr (zero_mem_omegaPosSet hκ γ)
/-- The principal domain $\Omega_{\kappa,\gamma}$ is symmetric with respect to the real axis. -/
theorem conj_mem_omegaDomain {κ : WithTop ℝ} {γ : ℝ} {z : ℂ} (hz : z ∈ omegaDomain κ γ) :
    conj z ∈ omegaDomain κ γ := by
  have h0 : (0 : ℂ) ∈ omegaPosSet κ γ := connectedComponentIn_nonempty_iff.mp ⟨z, hz⟩
  have hpre : IsPreconnected ((conj : ℂ → ℂ) '' omegaDomain κ γ) :=
    isPreconnected_connectedComponentIn.image _ Complex.continuous_conj.continuousOn
  have hsub : (conj : ℂ → ℂ) '' omegaDomain κ γ ⊆ omegaPosSet κ γ := by
    rintro _ ⟨w, hw, rfl⟩; have hw' : w ∈ omegaPosSet κ γ := connectedComponentIn_subset _ _ hw
    rw [omegaPosSet, mem_interior_iff_mem_nhds] at hw' ⊢
    have hnhds : Tendsto (conj : ℂ → ℂ) (𝓝 (conj w)) (𝓝 w) := by
      simpa using (Complex.continuous_conj.continuousAt (x := conj w)).tendsto
    filter_upwards [hnhds.eventually hw'] with u hu
    rw [← Complex.conj_conj u]; exact ⟨conj_mem_domainF hu.1, hu.2.conj⟩
  exact hpre.subset_connectedComponentIn ⟨0, mem_connectedComponentIn h0, map_zero _⟩ hsub
    ⟨z, hz, rfl⟩

/-- Real branch-cut set $\mathcal{S} = \mathbb{R} \setminus
f_{\kappa,\gamma}(\Omega_{\kappa,\gamma} \cap \mathbb{R})$. -/
noncomputable def cutSetS (κ : WithTop ℝ) (γ : ℝ) : Set ℝ :=
  Set.univ \ ((fun z : ℂ ↦ (tsallisFun κ γ z).re) '' {z ∈ omegaDomain κ γ | z.im = 0})
theorem cutSetS_def (κ : WithTop ℝ) (γ : ℝ) : cutSetS κ γ =
    Set.univ \ ((fun z : ℂ ↦ (tsallisFun κ γ z).re) '' {z ∈ omegaDomain κ γ | z.im = 0}) := rfl
/-- Membership in $\mathcal{S}$: $y \in \mathcal{S}$ iff no real $x \in \Omega_{\kappa,\gamma}$
satisfies $f_{\kappa,\gamma}(x) = y$. -/
theorem mem_cutSetS_iff (κ : WithTop ℝ) (γ y : ℝ) :
    y ∈ cutSetS κ γ ↔ ¬ ∃ x : ℝ, (x : ℂ) ∈ omegaDomain κ γ ∧ tsallisFun κ γ x = (y : ℂ) := by
  constructor
  · rintro ⟨-, hnot⟩ ⟨x, hx, hfx⟩
    exact hnot ⟨(x : ℂ), ⟨hx, Complex.ofReal_im x⟩, by simpa using congr_arg Complex.re hfx⟩
  · rintro h; refine ⟨trivial, fun ⟨z, ⟨hz, hzim⟩, hre⟩ ↦ ?_⟩
    have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simpa using hzim); rw [hz_eq] at hz hre
    exact h ⟨z.re, hz,
      Complex.ext hre (tsallisFun_ofReal_im_eq_zero (omegaDomain_subset_domainF κ γ hz))⟩
/-- Set equality expressing $\mathcal{S}$ as the real values omitted on
$\Omega_{\kappa,\gamma} \cap \mathbb{R}$. -/
theorem cutSetS_eq (κ : WithTop ℝ) (γ : ℝ) :
    cutSetS κ γ = {y : ℝ | ¬ ∃ x : ℝ, (x : ℂ) ∈ omegaDomain κ γ ∧ tsallisFun κ γ x = (y : ℂ)} :=
  Set.ext (mem_cutSetS_iff κ γ)

/-- Slit-complement target domain $\mathbb{C} \setminus \overline{\mathcal{S}}$ for the main
branch $W_{\kappa,\gamma}$. -/
noncomputable def slitComplement (κ : WithTop ℝ) (γ : ℝ) : Set ℂ :=
  Set.univ \ closure (((↑) : ℝ → ℂ) '' cutSetS κ γ)
theorem slitComplement_def (κ : WithTop ℝ) (γ : ℝ) :
    slitComplement κ γ = Set.univ \ closure (((↑) : ℝ → ℂ) '' cutSetS κ γ) := rfl
/-- The slit-complement domain $\mathbb{C} \setminus \overline{\mathcal{S}}$ is open in
$\mathbb{C}$. -/
theorem isOpen_slitComplement (κ : WithTop ℝ) (γ : ℝ) : IsOpen (slitComplement κ γ) :=
  isOpen_univ.sdiff isClosed_closure
/-- The origin belongs to $\mathbb{C} \setminus \overline{\mathcal{S}}$ whenever $\kappa \neq 0$. -/
theorem zero_mem_slitComplement {κ : WithTop ℝ} (hκ : κ ≠ 0) (γ : ℝ) :
    (0 : ℂ) ∈ slitComplement κ γ := by
  let g : ℝ → ℝ := fun x ↦ (tsallisFun κ γ (x : ℂ)).re
  have hg : HasStrictDerivAt g 1 0 := by
    have hf : HasStrictFDerivAt (tsallisFun κ γ) ((1 : ℂ) • (1 : ℂ →L[ℝ] ℂ))
        (Complex.ofRealCLM 0) := by
      simpa using (hasStrictDerivAt_tsallisFun_zero hκ γ).complexToReal_fderiv
    simpa using (Complex.reCLM.hasStrictFDerivAt.comp (0 : ℝ)
      (hf.comp (0 : ℝ) Complex.ofRealCLM.hasStrictFDerivAt)).hasStrictDerivAt
  have hS_re : {x : ℝ | (x : ℂ) ∈ omegaDomain κ γ} ∈ 𝓝 (0 : ℝ) :=
    ((isOpen_omegaDomain κ γ).preimage Complex.continuous_ofReal).mem_nhds
      (by simpa using zero_mem_omegaDomain hκ γ)
  have himg : g '' {x : ℝ | (x : ℂ) ∈ omegaDomain κ γ} ∈ 𝓝 (0 : ℝ) :=
    (by simpa [g] using hg.map_nhds_eq one_ne_zero : Filter.map g (𝓝 0) = 𝓝 0) ▸
      image_mem_map hS_re
  have hV : Complex.re ⁻¹' (g '' {x : ℝ | (x : ℂ) ∈ omegaDomain κ γ}) ∈ 𝓝 (0 : ℂ) :=
    Complex.continuous_re.continuousAt.preimage_mem_nhds (by simpa using himg)
  refine ⟨trivial, fun hcl ↦ ?_⟩
  obtain ⟨_, ⟨x, hx, hgx⟩, y, hyS, rfl⟩ := mem_closure_iff_nhds.mp hcl _ hV
  exact hyS.2 ⟨(x : ℂ), ⟨hx, Complex.ofReal_im x⟩, by simpa [g] using hgx⟩
/-- The slit-complement domain $\mathbb{C} \setminus \overline{\mathcal{S}}$ is nonempty and
connected whenever $\kappa \neq 0$. -/
theorem isConnected_slitComplement {κ : WithTop ℝ} (hκ : κ ≠ 0) (γ : ℝ) :
    IsConnected (slitComplement κ γ) := by
  have h0 : (0 : ℂ) ∈ slitComplement κ γ := zero_mem_slitComplement hκ γ
  have hcl_im : closure (((↑) : ℝ → ℂ) '' cutSetS κ γ) ⊆ {w : ℂ | w.im = 0} :=
    closure_minimal (by rintro _ ⟨y, -, rfl⟩; exact Complex.ofReal_im y)
      (isClosed_eq Complex.continuous_im continuous_const)
  have hoff : ∀ w : ℂ, w.im ≠ 0 → w ∈ slitComplement κ γ := fun w hw ↦ ⟨trivial, hw ∘ @hcl_im w⟩
  let φ : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  have hφ : Continuous φ := by fun_prop
  have hpre (s : Set ℝ) (hs : IsPreconnected s) : IsPreconnected {w : ℂ | w.im ∈ s} := by
    have heq : φ '' (Set.univ ×ˢ s) = {w : ℂ | w.im ∈ s} := by
      ext w; simp only [mem_image, mem_prod, mem_univ, true_and, Set.mem_ofPred_eq, φ]
      exact ⟨fun ⟨⟨a, b⟩, hb, hw⟩ ↦ hw ▸ (re_im_ofReal_add_I a b).2.symm ▸ hb,
        fun hw ↦ ⟨⟨w.re, w.im⟩, hw, Complex.re_add_im w⟩⟩
    exact heq ▸ (isPreconnected_univ.prod hs).image φ hφ.continuousOn
  have hcl_pos : ∀ w : ℂ, 0 ≤ w.im → w ∈ closure {z : ℂ | 0 < z.im} := fun w hw ↦
    Metric.mem_closure_iff.mpr fun ε hε ↦ ⟨w + ((ε / 2 : ℝ) : ℂ) * Complex.I,
      by simp only [Set.mem_ofPred_eq, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]; linarith,
      by rw [dist_eq_norm, show w - (w + ((ε / 2 : ℝ) : ℂ) * Complex.I) =
          -((ε / 2 : ℝ) : ℂ) * Complex.I by ring, norm_mul, norm_neg, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith⟩
  have h0_cl_neg : (0 : ℂ) ∈ closure {z : ℂ | z.im < 0} :=
    Metric.mem_closure_iff.mpr fun ε hε ↦ ⟨-((ε / 2 : ℝ) : ℂ) * Complex.I,
      by simp only [Set.mem_ofPred_eq, neg_mul, Complex.neg_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]; linarith,
      by rw [dist_zero_left, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]; linarith⟩
  have hU_pos : IsPreconnected (insert (0 : ℂ) {w : ℂ | 0 < w.im}) :=
    (hpre (Ioi 0) isPreconnected_Ioi).subset_closure (subset_insert _ _)
      (insert_subset (hcl_pos 0 (by simp)) subset_closure)
  have hU_neg : IsPreconnected (insert (0 : ℂ) {w : ℂ | w.im < 0}) :=
    (hpre (Iio 0) isPreconnected_Iio).subset_closure (subset_insert _ _)
      (insert_subset h0_cl_neg subset_closure)
  let U₀ : Set ℂ := insert (0 : ℂ) {w : ℂ | 0 < w.im} ∪ insert (0 : ℂ) {w : ℂ | w.im < 0}
  have hU₀ : IsPreconnected U₀ := hU_pos.union 0 (mem_insert _ _) (mem_insert _ _) hU_neg
  have hU₀_sub : U₀ ⊆ slitComplement κ γ := union_subset
    (insert_subset h0 fun _ hw ↦ hoff _ hw.ne') (insert_subset h0 fun _ hw ↦ hoff _ hw.ne)
  refine ⟨⟨0, h0⟩, hU₀.subset_closure hU₀_sub fun w _ ↦ (lt_or_ge w.im 0).elim
    (fun hw ↦ subset_closure (Or.inr (mem_insert_of_mem _ hw)))
    (fun hw ↦ closure_mono (subset_union_left.trans' (subset_insert _ _)) (hcl_pos w hw))⟩

/-- Local holomorphic inverse $w_{\kappa,\gamma}$ of $f_{\kappa,\gamma}$ near $0$ when
$\kappa \neq 0$. -/
noncomputable def localBranchW (κ : WithTop ℝ) (γ : ℝ) : ℂ → ℂ :=
  if hκ : κ = 0 then 0
  else (hasStrictDerivAt_tsallisFun_zero hκ γ).localInverse (tsallisFun κ γ) 1 0 one_ne_zero
private lemma localBranchW_eq {κ : WithTop ℝ} (hκ : κ ≠ 0) (γ : ℝ) :
    localBranchW κ γ =
      (hasStrictDerivAt_tsallisFun_zero hκ γ).localInverse (tsallisFun κ γ) 1 0 one_ne_zero := by
  unfold localBranchW; split_ifs with h; · exact absurd h hκ
  rfl
@[simp] theorem localBranchW_zero (κ : WithTop ℝ) (γ : ℝ) : localBranchW κ γ 0 = 0 := by
  by_cases hκ : κ = 0; · unfold localBranchW; split_ifs; rfl
  rw [localBranchW_eq hκ]; simpa [HasStrictDerivAt.localInverse] using
    ((hasStrictDerivAt_tsallisFun_zero hκ γ).hasStrictFDerivAt_equiv
      one_ne_zero).localInverse_apply_image
/-- Near $0$, $w_{\kappa,\gamma}$ is a local left inverse to $f_{\kappa,\gamma}$. -/
theorem eventually_left_inv_localBranchW {κ : WithTop ℝ} (hκ : κ ≠ 0) (γ : ℝ) :
    ∀ᶠ z in 𝓝 (0 : ℂ), localBranchW κ γ (tsallisFun κ γ z) = z := by
  rw [localBranchW_eq hκ]
  exact (hasStrictDerivAt_tsallisFun_zero hκ γ).eventually_left_inverse one_ne_zero
/-- Near $0$, $w_{\kappa,\gamma}$ is a local right inverse to $f_{\kappa,\gamma}$. -/
theorem eventually_right_inv_localBranchW {κ : WithTop ℝ} (hκ : κ ≠ 0) (γ : ℝ) :
    ∀ᶠ w in 𝓝 (0 : ℂ), tsallisFun κ γ (localBranchW κ γ w) = w := by
  rw [localBranchW_eq hκ]
  simpa using (hasStrictDerivAt_tsallisFun_zero hκ γ).eventually_right_inverse one_ne_zero
/-- At $0$, $w_{\kappa,\gamma}$ has strict complex derivative $1$ whenever $\kappa \neq 0$. -/
theorem hasStrictDerivAt_localBranchW_zero {κ : WithTop ℝ} (hκ : κ ≠ 0) (γ : ℝ) :
    HasStrictDerivAt (localBranchW κ γ) 1 0 := by
  rw [localBranchW_eq hκ]
  simpa using (hasStrictDerivAt_tsallisFun_zero hκ γ).to_localInverse one_ne_zero

/-- Predicate that $W$ is a holomorphic extension of $w_{\kappa,\gamma}$ near $0$ to
$\mathbb{C} \setminus \overline{\mathcal{S}}$ with values in $\mathcal{D}(f_{\kappa,\gamma})$. -/
def IsMainBranchOn (κ : WithTop ℝ) (γ : ℝ) (W : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ W (slitComplement κ γ) ∧
    Set.MapsTo W (slitComplement κ γ) (domainF κ γ) ∧ W =ᶠ[𝓝 (0 : ℂ)] localBranchW κ γ
theorem isMainBranchOn_def (κ : WithTop ℝ) (γ : ℝ) (W : ℂ → ℂ) :
    IsMainBranchOn κ γ W ↔ DifferentiableOn ℂ W (slitComplement κ γ) ∧
      Set.MapsTo W (slitComplement κ γ) (domainF κ γ) ∧ W =ᶠ[𝓝 (0 : ℂ)] localBranchW κ γ := Iff.rfl
/-- Existence of a unique holomorphic extension $W_{\kappa,\gamma}$ of $w_{\kappa,\gamma}$ to
$\mathbb{C} \setminus \overline{\mathcal{S}}$ with values in $\mathcal{D}(f_{\kappa,\gamma})$. -/
def HasMainBranch (κ : WithTop ℝ) (γ : ℝ) : Prop :=
  ∃ W : ℂ → ℂ, IsMainBranchOn κ γ W ∧
    ∀ W' : ℂ → ℂ, IsMainBranchOn κ γ W' → Set.EqOn W' W (slitComplement κ γ)
theorem hasMainBranch_def (κ : WithTop ℝ) (γ : ℝ) :
    HasMainBranch κ γ ↔ ∃ W : ℂ → ℂ, IsMainBranchOn κ γ W ∧
      ∀ W' : ℂ → ℂ, IsMainBranchOn κ γ W' → Set.EqOn W' W (slitComplement κ γ) := Iff.rfl

/-- By analytic continuation on $\mathbb{C} \setminus \overline{\mathcal{S}}$, any main branch $W$
satisfies $f_{\kappa,\gamma}(W(w)) = w$ and is injective on
$\mathbb{C} \setminus \overline{\mathcal{S}}$. -/
theorem tsallisFun_comp_isMainBranchOn {κ : WithTop ℝ} {γ : ℝ} {W : ℂ → ℂ} (hκ : κ ≠ 0)
    (hW : IsMainBranchOn κ γ W) :
    (∀ w ∈ slitComplement κ γ, tsallisFun κ γ (W w) = w) ∧ Set.InjOn W (slitComplement κ γ) := by
  obtain ⟨hW_diff, hW_maps, hW_ev⟩ := hW
  have hcomp_an : AnalyticOnNhd ℂ (tsallisFun κ γ ∘ W) (slitComplement κ γ) :=
    ((differentiableOn_tsallisFun κ γ).comp hW_diff hW_maps).analyticOnNhd
      (isOpen_slitComplement κ γ)
  have hev : (tsallisFun κ γ ∘ W) =ᶠ[𝓝 (0 : ℂ)] id := by
    filter_upwards [hW_ev, eventually_right_inv_localBranchW hκ γ] with w hw hinv
    simp [Function.comp_apply, hw, hinv]
  have heq : Set.EqOn (tsallisFun κ γ ∘ W) id (slitComplement κ γ) :=
    hcomp_an.eqOn_of_preconnected_of_eventuallyEq
      (differentiableOn_id.analyticOnNhd (isOpen_slitComplement κ γ))
      (isConnected_slitComplement hκ γ).isPreconnected (zero_mem_slitComplement hκ γ) hev
  exact ⟨fun w hw ↦ heq hw, fun w₁ hw₁ w₂ hw₂ h12 ↦
    (heq hw₁).symm.trans ((congr_arg (tsallisFun κ γ) h12).trans (heq hw₂))⟩

end Papers.arxiv_2011_06199
