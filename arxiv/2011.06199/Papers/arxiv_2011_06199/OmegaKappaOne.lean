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

public import Papers.arxiv_2011_06199.PolarDefs
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Principal Domain at Unit Deformation Parameter

Explicit Cartesian descriptions and boundedness criterion for the connected principal domain
$\Omega_{1,\gamma}$ in Hideto Nakashima and Piotr Graczyk, *Analysis on Lambert-Tsallis
functions* (`arXiv:2011.06199v1`), formalized under standard Lean axioms.

## Main declarations

* `omegaDomain_eq_of_isPreconnected_clopen`: topological clopen-in-`omegaPosSet` criterion for
  identifying `omegaDomain κ γ`.
* `implicitFOffAxis_one_of_ne_zero`, `hasPositiveF_one_iff`, `omegaPosSet_one_eq`,
  `omegaDomain_one_of_gt_one`, `omegaDomain_one_of_pos_le_one`, `omegaDomain_one_zero`,
  `omegaDomain_one_of_neg`, `isBounded_omegaDomain_one_iff`: algebraic reduction, explicit domain
  formulas, and boundedness criterion for $\Omega_{1,\gamma}$.

## Source correspondence

* Section 2, Proposition 2.1 (lines 982–1025).
-/

public section

namespace Papers.arxiv_2011_06199

open Filter Set
open scoped Topology ComplexConjugate

/-- Clopen-in-`omegaPosSet` characterization of the connected component `omegaDomain κ γ`. -/
theorem omegaDomain_eq_of_isPreconnected_clopen {κ : WithTop ℝ} {γ : ℝ} {S : Set ℂ}
    (h0 : (0 : ℂ) ∈ S) (hpre : IsPreconnected S) (hopen : IsOpen S)
    (hsub : S ⊆ omegaPosSet κ γ) (hcl : closure S ∩ omegaPosSet κ γ ⊆ S) :
    omegaDomain κ γ = S := by
  apply Subset.antisymm
  · have hdisj : Disjoint S (closure S)ᶜ := disjoint_compl_right.mono_left subset_closure
    have hcov : omegaDomain κ γ ⊆ S ∪ (closure S)ᶜ :=
      (connectedComponentIn_subset _ _).trans fun z hz ↦
        (Classical.em (z ∈ closure S)).imp (fun h ↦ hcl ⟨h, hz⟩) id
    exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hopen
      isClosed_closure.isOpen_compl hdisj hcov ⟨0, mem_connectedComponentIn (hsub h0), h0⟩
  · exact hpre.subset_connectedComponentIn h0 hsub

private lemma norm_sq_sub_ofReal (z : ℂ) (a : ℝ) :
    ‖z - (a : ℂ)‖ ^ 2 = (z.re - a) ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]

private lemma isPreconnected_norm_sq_mem (a : ℝ) {J : Set ℝ} (hJ : IsPreconnected J)
    (hJ0 : J ⊆ Ioi 0) : IsPreconnected {z : ℂ | (z.re - a) ^ 2 + z.im ^ 2 ∈ J} := by
  let ψ : ℝ × ℝ → ℂ := fun p ↦
    (a : ℂ) + (Real.sqrt p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)
  have hcont : Continuous ψ := by fun_prop
  have himg : ψ '' (J ×ˢ univ) = {z : ℂ | (z.re - a) ^ 2 + z.im ^ 2 ∈ J} := by
    ext z; simp only [mem_image, mem_prod, mem_univ, and_true, Set.mem_ofPred_eq,
      ← norm_sq_sub_ofReal]
    refine ⟨fun ⟨⟨r, θ⟩, hr, hz⟩ ↦ ?_, fun hz ↦ ⟨⟨‖z - (a : ℂ)‖ ^ 2, (z - (a : ℂ)).arg⟩, hz, ?_⟩⟩
    · rw [← hz]; simp only [ψ, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg r), Complex.norm_exp_ofReal_mul_I, mul_one,
        Real.sq_sqrt (hJ0 hr).le]; exact hr
    · simp only [ψ, Real.sqrt_sq (norm_nonneg _), Complex.norm_mul_exp_arg_mul_I, add_sub_cancel]
  exact himg ▸ (hJ.prod isPreconnected_univ).image ψ hcont.continuousOn

/-- At $\kappa = 1$ or $\kappa = \infty$, membership in $\mathcal{D}(f_{\kappa,\gamma})$ for
$\gamma \neq 0$ reduces to $z \neq -1/\gamma$. -/
theorem mem_domainF_iff_ne_pole {κ : WithTop ℝ} {γ : ℝ} (hκ : κ = 1 ∨ κ = ⊤) (hγ : γ ≠ 0)
    (z : ℂ) : z ∈ domainF κ γ ↔ z ≠ -1 / (γ : ℂ) := by
  have hγC : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ
  have hdom : domainF κ γ = {w : ℂ | 1 + (γ : ℂ) * w ≠ 0} :=
    hκ.elim (fun h ↦ h ▸ domainF_of_pos_int zero_lt_one ⟨1, by norm_num⟩ γ) (fun h ↦ by simp [h])
  rw [hdom, Set.mem_ofPred_eq]
  exact not_iff_not.mpr ⟨fun h ↦ mul_left_cancel₀ hγC (by field_simp [hγC]; linear_combination h),
    fun h ↦ by rw [h]; field_simp [hγC]; ring⟩

private lemma ne_pole_iff_norm_sq_pos (γ : ℝ) (z : ℂ) :
    z ≠ -1 / (γ : ℂ) ↔ 0 < (z.re + 1 / γ) ^ 2 + z.im ^ 2 := by
  rw [show -1 / (γ : ℂ) = ((-1 / γ : ℝ) : ℂ) by push_cast; ring,
    show (z.re + 1 / γ) ^ 2 + z.im ^ 2 = (z.re - (-1 / γ)) ^ 2 + z.im ^ 2 by ring,
    ← norm_sq_sub_ofReal]
  exact ⟨fun h ↦ sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h)),
    fun h heq ↦ by simp [heq] at h⟩

/-! ### Part 1: Principal Domain at $\kappa = 1$ -/

/-- At $\kappa = 1$, the holomorphy domain $\mathcal{D}(f_{1,\gamma})$ is
$\{z \in \mathbb{C} \mid 1 + \gamma z \neq 0\}$. -/
theorem domainF_one (γ : ℝ) :
    domainF (1 : WithTop ℝ) γ = {z : ℂ | 1 + (γ : ℂ) * z ≠ 0} :=
  domainF_of_pos_int zero_lt_one ⟨1, by norm_num⟩ γ

/-- Off the real axis, the angle denominator $\sin(\theta(x,y))$ at $\kappa = 1$ never vanishes. -/
theorem implicitFAngleValid_one_of_ne_zero {x y : ℝ} (hy : y ≠ 0) :
    implicitFAngleValid (1 : WithTop ℝ) x y := by
  change Real.sin (1 * argShift 1 x y) ≠ 0
  let w : ℂ := 1 + ((x : ℂ) + (y : ℂ) * Complex.I) / ((1 : ℝ) : ℂ)
  have hw_im : w.im = y := by simp [w]
  have hw0 : w ≠ 0 := fun h ↦ hy (by simpa [h] using hw_im.symm)
  rw [one_mul, argShift_def, show 1 + ((x : ℂ) + (y : ℂ) * Complex.I) / ((1 : ℝ) : ℂ) = w from rfl,
    Complex.sin_arg, hw_im]
  exact div_ne_zero hy (norm_ne_zero_iff.mpr hw0)

/-- Off the real axis ($y \neq 0$), the implicit boundary function at $\kappa = 1$ simplifies
identically to $1 + 2x + \gamma x^2 + \gamma y^2$. -/
theorem implicitFOffAxis_one_of_ne_zero (γ x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    implicitFOffAxis (1 : WithTop ℝ) γ x y = 1 + 2 * x + γ * x ^ 2 + γ * y ^ 2 := by
  change (x + γ * x ^ 2 + γ * y ^ 2) + y * (Real.cos (1 * argShift 1 x y) /
    Real.sin (1 * argShift 1 x y)) = _
  let w : ℂ := 1 + ((x : ℂ) + (y : ℂ) * Complex.I) / ((1 : ℝ) : ℂ)
  have hw_re : w.re = 1 + x := by simp [w]
  have hw_im : w.im = y := by simp [w]
  have hw0 : w ≠ 0 := fun h ↦ hy (by simpa [h] using hw_im.symm)
  have hw_norm : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
  rw [one_mul, argShift_def, show 1 + ((x : ℂ) + (y : ℂ) * Complex.I) / ((1 : ℝ) : ℂ) = w from rfl,
    Complex.cos_arg hw0, Complex.sin_arg, hw_re, hw_im]
  field_simp [hy, hw_norm]; ring

/-- At $\kappa = 1$, $F(x,y) > 0$ holds at $z \in \mathbb{C}$ if and only if
$1 + 2\,\mathrm{Re}\,z + \gamma (\mathrm{Re}\,z)^2 + \gamma (\mathrm{Im}\,z)^2 > 0$. -/
theorem hasPositiveF_one_iff (γ : ℝ) (z : ℂ) :
    HasPositiveF (1 : WithTop ℝ) γ z ↔ 0 < 1 + 2 * z.re + γ * z.re ^ 2 + γ * z.im ^ 2 := by
  by_cases hy : z.im = 0
  · have htend : Tendsto (fun y : ℝ ↦ implicitFOffAxis (1 : WithTop ℝ) γ z.re y)
        (𝓝[≠] (0 : ℝ)) (𝓝 (1 + 2 * z.re + γ * z.re ^ 2 + γ * z.im ^ 2)) := by
      have hcont : Continuous fun y : ℝ ↦ 1 + 2 * z.re + γ * z.re ^ 2 + γ * y ^ 2 := by fun_prop
      have ht0 : Tendsto (fun y : ℝ ↦ 1 + 2 * z.re + γ * z.re ^ 2 + γ * y ^ 2) (𝓝[≠] (0 : ℝ))
          (𝓝 (1 + 2 * z.re + γ * z.re ^ 2 + γ * (0 : ℝ) ^ 2)) :=
        hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rw [hy]; refine ht0.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy0
      exact (implicitFOffAxis_one_of_ne_zero γ z.re hy0).symm
    have hang : ∀ᶠ y in 𝓝[≠] (0 : ℝ), implicitFAngleValid (1 : WithTop ℝ) z.re y := by
      filter_upwards [self_mem_nhdsWithin] with _ hy0
      exact implicitFAngleValid_one_of_ne_zero hy0
    rw [hasPositiveF_def]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ absurd hy h1.1)
      (fun ⟨_, _, L, hL, hLt⟩ ↦ tendsto_nhds_unique hLt htend ▸ hL),
      fun hpos ↦ Or.inr ⟨hy, hang, _, hpos, htend⟩⟩
  · rw [hasPositiveF_def, implicitFOffAxis_one_of_ne_zero γ z.re hy]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.2.2) (fun h2 ↦ absurd h2.1 hy),
      fun hpos ↦ Or.inl ⟨hy, implicitFAngleValid_one_of_ne_zero hy, hpos⟩⟩

/-- At $\kappa = 1$, the open positivity set `omegaPosSet 1 γ` equals
$\{z \in \mathcal{D}(f_{1,\gamma}) \mid 1 + 2\,\mathrm{Re}\,z + \gamma (\mathrm{Re}\,z)^2 +
\gamma (\mathrm{Im}\,z)^2 > 0\}$. -/
theorem omegaPosSet_one_eq (γ : ℝ) :
    omegaPosSet (1 : WithTop ℝ) γ =
      {z ∈ domainF (1 : WithTop ℝ) γ | 0 < 1 + 2 * z.re + γ * z.re ^ 2 + γ * z.im ^ 2} := by
  have heq : {z ∈ domainF (1 : WithTop ℝ) γ | HasPositiveF (1 : WithTop ℝ) γ z} =
      {z ∈ domainF (1 : WithTop ℝ) γ | 0 < 1 + 2 * z.re + γ * z.re ^ 2 + γ * z.im ^ 2} := by
    ext z; simp [hasPositiveF_one_iff]
  have hpoly : Continuous fun z : ℂ ↦ 1 + 2 * z.re + γ * z.re ^ 2 + γ * z.im ^ 2 := by fun_prop
  have hopen : IsOpen (domainF (1 : WithTop ℝ) γ ∩
      {z : ℂ | 0 < 1 + 2 * z.re + γ * z.re ^ 2 + γ * z.im ^ 2}) :=
    (isOpen_domainF _ _).inter (isOpen_lt continuous_const hpoly)
  rw [omegaPosSet_def, heq]; exact hopen.interior_eq

/-- When $\kappa = 1$ and $\gamma > 1$, the principal domain is
$\Omega_{1,\gamma} = \mathbb{C} \setminus \{-1/\gamma\}$. -/
theorem omegaDomain_one_of_gt_one {γ : ℝ} (hγ : 1 < γ) :
    omegaDomain (1 : WithTop ℝ) γ = {z : ℂ | z ≠ -1 / (γ : ℂ)} := by
  have hγ0 : γ ≠ 0 := by linarith
  have hpos (z : ℂ) : 0 < 1 + 2 * z.re + γ * z.re ^ 2 + γ * z.im ^ 2 := by
    have : γ * (1 + 2 * z.re + γ * z.re ^ 2 + γ * z.im ^ 2) =
        (γ - 1) + (γ * z.re + 1) ^ 2 + γ ^ 2 * z.im ^ 2 := by ring
    nlinarith [sq_nonneg (γ * z.re + 1), sq_nonneg z.im, sq_nonneg γ]
  have hS : omegaPosSet (1 : WithTop ℝ) γ = {z : ℂ | z ≠ -1 / (γ : ℂ)} := by
    ext z; rw [omegaPosSet_one_eq, Set.mem_ofPred_eq, mem_domainF_iff_ne_pole (Or.inl rfl) hγ0,
      Set.mem_ofPred_eq]; exact and_iff_left (hpos z)
  have hpre : IsPreconnected {z : ℂ | z ≠ -1 / (γ : ℂ)} := by
    convert isPreconnected_norm_sq_mem (-1 / γ) isPreconnected_Ioi Subset.rfl using 1
    ext z; simp only [Set.mem_ofPred_eq, mem_Ioi, ne_pole_iff_norm_sq_pos]
    rw [show z.re - -1 / γ = z.re + 1 / γ by ring]
  have h0ne : (0 : ℂ) ∈ {z : ℂ | z ≠ -1 / (γ : ℂ)} :=
    (ne_pole_iff_norm_sq_pos γ 0).mpr
      (by simp only [Complex.zero_re, Complex.zero_im, zero_add]; positivity)
  exact omegaDomain_eq_of_isPreconnected_clopen h0ne hpre isOpen_ne hS.symm.subset
    (by rw [hS]; exact inter_subset_right)

/-- When $\kappa = 1$ and $0 < \gamma \le 1$, the principal domain is the exterior of the closed
disk centered at $-1/\gamma$ of radius $\sqrt{1 - \gamma}/\gamma$. -/
theorem omegaDomain_one_of_pos_le_one {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    omegaDomain (1 : WithTop ℝ) γ =
      {z ∈ domainF (1 : WithTop ℝ) γ | (1 - γ) / γ ^ 2 < (z.re + 1 / γ) ^ 2 + z.im ^ 2} := by
  let S : Set ℂ :=
    {z ∈ domainF (1 : WithTop ℝ) γ | (1 - γ) / γ ^ 2 < (z.re + 1 / γ) ^ 2 + z.im ^ 2}
  have hid (z : ℂ) : 1 + 2 * z.re + γ * z.re ^ 2 + γ * z.im ^ 2 =
      γ * ((z.re + 1 / γ) ^ 2 + z.im ^ 2 - (1 - γ) / γ ^ 2) := by field_simp [hγ0.ne']; ring
  have hS_pos : omegaPosSet (1 : WithTop ℝ) γ = S := by
    ext z; simp only [omegaPosSet_one_eq, S, Set.mem_ofPred_eq, hid]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ sub_pos.mp (pos_of_mul_pos_right h hγ0.le),
      fun h ↦ mul_pos hγ0 (sub_pos.mpr h)⟩
  have hnn : 0 ≤ (1 - γ) / γ ^ 2 := div_nonneg (by linarith) (sq_nonneg γ)
  have hpre : IsPreconnected S := by
    convert isPreconnected_norm_sq_mem (-1 / γ) (isPreconnected_Ioi (a := (1 - γ) / γ ^ 2))
      (fun _ hx ↦ lt_of_le_of_lt hnn hx) using 1
    ext z; simp only [S, Set.mem_ofPred_eq, mem_Ioi, mem_domainF_iff_ne_pole (Or.inl rfl) hγ0.ne',
      ne_pole_iff_norm_sq_pos]
    rw [show z.re - -1 / γ = z.re + 1 / γ by ring]
    exact ⟨And.right, fun h ↦ ⟨lt_of_le_of_lt hnn h, h⟩⟩
  have h0S : (0 : ℂ) ∈ S := by
    refine ⟨zero_mem_domainF one_ne_zero γ, ?_⟩
    simp only [Complex.zero_re, Complex.zero_im, zero_add]
    have : (1 / γ) ^ 2 - (1 - γ) / γ ^ 2 = γ / γ ^ 2 := by ring
    linarith [div_pos hγ0 (sq_pos_of_pos hγ0)]
  have hopen_S : IsOpen S := by rw [← hS_pos]; exact isOpen_interior
  exact omegaDomain_eq_of_isPreconnected_clopen h0S hpre hopen_S
    hS_pos.symm.subset (by rw [hS_pos]; exact inter_subset_right)

/-- When $\kappa = 1$ and $\gamma = 0$, the principal domain is the open right half-plane
$\{z \in \mathcal{D}(f_{1,0}) \mid 1 + 2\,\mathrm{Re}\,z > 0\}$. -/
theorem omegaDomain_one_zero :
    omegaDomain (1 : WithTop ℝ) 0 =
      {z ∈ domainF (1 : WithTop ℝ) 0 | 0 < 1 + 2 * z.re} := by
  let S : Set ℂ := {z ∈ domainF (1 : WithTop ℝ) 0 | 0 < 1 + 2 * z.re}
  have hS_pos : omegaPosSet (1 : WithTop ℝ) 0 = S := by ext z; simp [omegaPosSet_one_eq, S]
  have hS_eq : S = Complex.re ⁻¹' Ioi (-1 / 2 : ℝ) := by
    ext z; simp only [S, domainF_one, Complex.ofReal_zero, zero_mul, add_zero, ne_eq,
      one_ne_zero, not_false_eq_true, Set.mem_ofPred_eq, true_and, mem_preimage, mem_Ioi]
    constructor <;> intro h <;> linarith
  have hpre : IsPreconnected S := by
    rw [hS_eq]; exact ((convex_Ioi (-1 / 2 : ℝ)).linear_preimage
      Complex.reCLM.toLinearMap).isPreconnected
  have h0S : (0 : ℂ) ∈ S := by rw [hS_eq]; norm_num
  have hopen_S : IsOpen S := by rw [← hS_pos]; exact isOpen_interior
  exact omegaDomain_eq_of_isPreconnected_clopen h0S hpre hopen_S
    hS_pos.symm.subset (by rw [hS_pos]; exact inter_subset_right)

/-- When $\kappa = 1$ and $\gamma < 0$, the principal domain is the punctured open disk
$\{z \in \mathcal{D}(f_{1,\gamma}) \mid (\mathrm{Re}\,z + 1/\gamma)^2 + (\mathrm{Im}\,z)^2 <
(1 - \gamma)/\gamma^2\}$. -/
theorem omegaDomain_one_of_neg {γ : ℝ} (hγ : γ < 0) :
    omegaDomain (1 : WithTop ℝ) γ =
      {z ∈ domainF (1 : WithTop ℝ) γ | (z.re + 1 / γ) ^ 2 + z.im ^ 2 < (1 - γ) / γ ^ 2} := by
  let S : Set ℂ :=
    {z ∈ domainF (1 : WithTop ℝ) γ | (z.re + 1 / γ) ^ 2 + z.im ^ 2 < (1 - γ) / γ ^ 2}
  have hid (z : ℂ) : 1 + 2 * z.re + γ * z.re ^ 2 + γ * z.im ^ 2 =
      (-γ) * ((1 - γ) / γ ^ 2 - ((z.re + 1 / γ) ^ 2 + z.im ^ 2)) := by field_simp [hγ.ne]; ring
  have hS_pos : omegaPosSet (1 : WithTop ℝ) γ = S := by
    ext z; simp only [omegaPosSet_one_eq, S, Set.mem_ofPred_eq, hid]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ sub_pos.mp (pos_of_mul_pos_right h (by linarith)),
      fun h ↦ mul_pos (by linarith) (sub_pos.mpr h)⟩
  have hpre : IsPreconnected S := by
    convert isPreconnected_norm_sq_mem (-1 / γ) (isPreconnected_Ioo (a := 0)
      (b := (1 - γ) / γ ^ 2)) (fun _ hx ↦ hx.1) using 1
    ext z; simp only [S, Set.mem_ofPred_eq, mem_Ioo, mem_domainF_iff_ne_pole (Or.inl rfl) hγ.ne,
      ne_pole_iff_norm_sq_pos]
    rw [show z.re - -1 / γ = z.re + 1 / γ by ring]
  have h0S : (0 : ℂ) ∈ S := by
    refine ⟨zero_mem_domainF one_ne_zero γ, ?_⟩
    simp only [Complex.zero_re, Complex.zero_im, zero_add]
    have : (1 - γ) / γ ^ 2 - (1 / γ) ^ 2 = (-γ) / γ ^ 2 := by ring
    linarith [div_pos (neg_pos.mpr hγ) (sq_pos_of_ne_zero hγ.ne)]
  have hopen_S : IsOpen S := by rw [← hS_pos]; exact isOpen_interior
  exact omegaDomain_eq_of_isPreconnected_clopen h0S hpre hopen_S
    hS_pos.symm.subset (by rw [hS_pos]; exact inter_subset_right)

/-- When $\kappa = 1$ and $\gamma < 0$, the principal domain $\Omega_{1,\gamma}$ is bounded. -/
theorem isBounded_omegaDomain_one_of_neg {γ : ℝ} (hγ : γ < 0) :
    Bornology.IsBounded (omegaDomain (1 : WithTop ℝ) γ) := by
  rw [omegaDomain_one_of_neg hγ]
  refine Metric.isBounded_ball (x := ((-1 / γ : ℝ) : ℂ))
    (r := Real.sqrt ((1 - γ) / γ ^ 2)) |>.subset fun z hz ↦ ?_
  have hr_pos : 0 < Real.sqrt ((1 - γ) / γ ^ 2) :=
    Real.sqrt_pos.mpr (div_pos (by linarith) (sq_pos_of_ne_zero hγ.ne))
  rw [Metric.mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hr_pos.le, norm_sq_sub_ofReal,
    Real.sq_sqrt (div_nonneg (by linarith) (sq_nonneg γ)),
    show z.re - -1 / γ = z.re + 1 / γ by ring]
  exact hz.2

/-- At $\kappa = 1$, $\Omega_{1,\gamma}$ is bounded if and only if $\gamma < 0$. -/
theorem isBounded_omegaDomain_one_iff (γ : ℝ) :
    Bornology.IsBounded (omegaDomain (1 : WithTop ℝ) γ) ↔ γ < 0 := by
  refine ⟨fun hb ↦ ?_, isBounded_omegaDomain_one_of_neg⟩
  by_contra hγ; push Not at hγ
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hb
  let x : ℝ := max M 0 + 1
  have hx_pos : 0 < x := by positivity
  have hx_mem : (x : ℂ) ∈ omegaDomain (1 : WithTop ℝ) γ := by
    have hdom : (x : ℂ) ∈ domainF (1 : WithTop ℝ) γ := by
      rw [domainF_one, Set.mem_ofPred_eq, ← Complex.ofReal_mul, ← Complex.ofReal_one,
        ← Complex.ofReal_add, Complex.ofReal_ne_zero]; nlinarith
    rcases eq_or_lt_of_le hγ with rfl | hγ0
    · rw [omegaDomain_one_zero]; exact ⟨hdom, by simp; linarith⟩
    · rcases le_or_gt γ 1 with hγ1 | hγ1
      · rw [omegaDomain_one_of_pos_le_one hγ0 hγ1]; refine ⟨hdom, ?_⟩
        simp only [Complex.ofReal_re, Complex.ofReal_im]
        have : (1 / γ) ^ 2 - (1 - γ) / γ ^ 2 = γ / γ ^ 2 := by ring
        nlinarith [div_pos hγ0 (sq_pos_of_pos hγ0), div_pos zero_lt_one hγ0]
      · rw [omegaDomain_one_of_gt_one hγ1]
        exact (mem_domainF_iff_ne_pole (Or.inl rfl) hγ0.ne' _).mp hdom
  have hnorm := hM (x : ℂ) hx_mem
  rw [Complex.norm_real, Real.norm_of_nonneg hx_pos.le] at hnorm
  linarith [le_max_left M 0]


end Papers.arxiv_2011_06199
