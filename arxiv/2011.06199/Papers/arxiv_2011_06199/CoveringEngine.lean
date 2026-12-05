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
public import TauCeti.Analysis.Contour.Argument.Cycle
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.Analysis.Complex.Conformal.EntireInjection
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Topology.Covering.Proper
import TauCeti.Topology.Homotopy.Covering

/-!
# Argument Principle, Implicit Level-Curve Regularity, and Proper-Covering Bijectivity Engine

Complex-analytic contour, level-curve, and proper-covering bijectivity infrastructure for Hideto
Nakashima and Piotr Graczyk, *Analysis on Lambert-Tsallis functions* (`arXiv:2011.06199v1`),
formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2011_06199.argument_principle_nullHomologous`: null-homologous cycle argument
  principle relating $\frac{1}{2\pi i}\int_\gamma \frac{f'(z)}{f(z)}\,dz$ to winding-weighted
  meromorphic orders.
* `Papers.arxiv_2011_06199.lemma_implicit_curve_deriv`,
  `Papers.arxiv_2011_06199.lemma_implicit_transverse_intersection`,
  `Papers.arxiv_2011_06199.lemma_implicit_local_arc`,
  `Papers.arxiv_2011_06199.strictMonoOn_re_comp_of_im_zero`: critical-point necessity along
  $\mathrm{Im}\,f = 0$ curves and transverse intersections, local homeomorphic parameterization of
  $\mathrm{Im}\,f = 0$ by $\mathrm{Re}\,f$, and strict monotonicity of $\mathrm{Re}(f \circ p)$ on
  compact parameter intervals.
* `Papers.arxiv_2011_06199.omegaUpper`,
  `Papers.arxiv_2011_06199.deriv_tsallisFun_eq_zero_iff`,
  `Papers.arxiv_2011_06199.deriv_tsallisFun_ne_zero_of_disc_nonneg`,
  `Papers.arxiv_2011_06199.bijOn_omegaUpper_of_proper`: upper-half-plane slice
  $D = \Omega_{\kappa,\gamma} \cap \mathbb{C}^+$, off-axis critical-point equivalence with
  $q_{\kappa,\gamma}(z) = 0$, and global bijectivity $f_{\kappa,\gamma} : D \to \mathbb{C}^+$ from
  properness and local conformality.
* `Papers.arxiv_2011_06199.bijOn_omegaDomain_and_hasMainBranch`,
  `Papers.arxiv_2011_06199.not_exists_isMainBranchOn_of_cutSetS_empty`: Schwarz-reflection
  upgrade from $D \to \mathbb{C}^+$ to
  $\Omega_{\kappa,\gamma} \to \mathbb{C} \setminus \overline{\mathcal{S}}$ yielding
  `HasMainBranch`, and Liouville/entire-injection obstruction when $\mathcal{S} = \emptyset$.

## Source correspondence

* Section 4 preamble (`Analysis_of_Lambert_Tsallis_functions.tex`, lines 1730–1793): Theorem 4.1
  (Argument Principle, lines 1741–1751, citing Ahlfors, Theorem 18, p. 152) and Lemma 4.2
  (lines 1755–1792).
* Section 4.1–4.2 (`Analysis_of_Lambert_Tsallis_functions.tex`, lines 1868–2264): upper-half-plane
  bijectivity on $D = \Omega \cap \mathbb{C}^+$, Schwarz reflection across
  $\Omega \cap \mathbb{R}$, main-branch existence, and non-existence when
  $\mathcal{S} = \emptyset$.
-/

@[expose] public section

namespace Papers.arxiv_2011_06199

open Filter Function Set
open scoped Interval Topology ComplexConjugate UpperHalfPlane

/-! ### Null-Homologous Argument Principle -/

/-- For a function $f$ analytic and nonvanishing on $U \setminus S$ and meromorphic of order
$\mathrm{ord}(s)$ at each $s \in S \cap U$ on an open set $U \subseteq \mathbb{C}$, the normalized
logarithmic derivative integral along any closed piecewise-$C^1$ curve $\gamma$ in $U \setminus S$
that is null-homologous in $U$ equals the winding-weighted sum of meromorphic orders. -/
theorem argument_principle_nullHomologous {f : ℂ → ℂ} {U : Set ℂ} {S : Finset ℂ} {ord : ℂ → ℤ}
    (hU : IsOpen U) (hoff : ∀ z ∈ U, z ∉ S → AnalyticAt ℂ f z ∧ f z ≠ 0)
    (hmero : ∀ s ∈ S, s ∈ U → MeromorphicAt f s)
    (hord : ∀ s ∈ S, s ∈ U → meromorphicOrderAt f s = (ord s : WithTop ℤ))
    {γ : ℝ → ℂ} {a b : ℝ} (hγ : TauCeti.IsPiecewiseC1On γ a b)
    (hγU : ∀ t ∈ uIcc a b, γ t ∈ U) (hclosed : γ a = γ b)
    (hγoff : ∀ t ∈ uIcc a b, γ t ∉ (↑S : Set ℂ))
    (hnull : ∀ z ∉ U, TauCeti.Contour.windingNumber γ a b z = 0) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (∫ t in a..b, logDeriv f (γ t) * deriv γ t) =
      ∑ s ∈ S, (ord s : ℂ) * TauCeti.Contour.windingNumber γ a b s := by
  have h2pi : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hint : (∫ t in a..b, logDeriv f (γ t) * deriv γ t) =
      ∫ t in a..b, deriv γ t • logDeriv f (γ t) :=
    intervalIntegral.integral_congr fun _ _ ↦ by rw [smul_eq_mul, mul_comm]
  rw [hint, TauCeti.Contour.argumentPrinciple_nullHomologous hU hoff hmero hord hγ hγU hclosed
    hγoff (TauCeti.Contour.isNullHomologous_iff.mpr hnull), inv_mul_cancel_left₀ h2pi]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-! ### Implicit Level-Curve Regularity and Monotonicity -/

private lemma hasDerivAt_re_im_comp {f : ℂ → ℂ} {p : ℝ → ℂ} {t₀ : ℝ} {p' : ℂ}
    (hf : DifferentiableAt ℂ f (p t₀)) (hp : HasDerivAt p p' t₀) :
    HasDerivAt (fun t ↦ (f (p t)).re) (deriv f (p t₀) * p').re t₀ ∧
      HasDerivAt (fun t ↦ (f (p t)).im) (deriv f (p t₀) * p').im t₀ := by
  have hcomp := hf.hasDerivAt.complexToReal_fderiv.comp t₀ hp.hasFDerivAt
  exact ⟨(Complex.reCLM.hasFDerivAt.comp t₀ hcomp).hasDerivAt.congr_deriv (by simp),
    (Complex.imCLM.hasFDerivAt.comp t₀ hcomp).hasDerivAt.congr_deriv (by simp)⟩

/-- Along a differentiable curve $p : \mathbb{R} \to \mathbb{C}$ with $p'(t_0) \neq 0$ on which
$\mathrm{Im}(f(p(t))) = 0$ near $t_0$, vanishing of the real-part derivative
$\frac{d}{dt}\mathrm{Re}(f(p(t)))\big|_{t_0} = 0$ forces $f'(p(t_0)) = 0$. -/
theorem lemma_implicit_curve_deriv {f : ℂ → ℂ} {p : ℝ → ℂ} {t₀ : ℝ} {p' : ℂ}
    (hf : DifferentiableAt ℂ f (p t₀)) (hp : HasDerivAt p p' t₀) (hp' : p' ≠ 0)
    (him : (fun t ↦ (f (p t)).im) =ᶠ[𝓝 t₀] 0)
    (hre : deriv (fun t ↦ (f (p t)).re) t₀ = 0) :
    deriv f (p t₀) = 0 := by
  obtain ⟨hd_re, hd_im⟩ := hasDerivAt_re_im_comp hf hp
  have him0 : (deriv f (p t₀) * p').im = 0 :=
    hd_im.unique ((hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq him)
  have hre0 : (deriv f (p t₀) * p').re = 0 := hd_re.deriv.symm.trans hre
  have hprod : deriv f (p t₀) * p' = 0 := Complex.ext hre0 him0
  exact (mul_eq_zero.mp hprod).resolve_right hp'

/-- If two curves $p_1, p_2 : \mathbb{R} \to \mathbb{C}$ meet at $z_0 = p_1(t_1) = p_2(t_2)$ with
$\mathbb{R}$-linearly independent tangent vectors $v_1, v_2$ and $\mathrm{Im}(f(p_j(t))) = 0$ near
$t_j$ for $j = 1, 2$, then $z_0$ is a critical point of $f$, i.e., $f'(z_0) = 0$. -/
theorem lemma_implicit_transverse_intersection {f : ℂ → ℂ} {z₀ v₁ v₂ : ℂ} {p₁ p₂ : ℝ → ℂ}
    {t₁ t₂ : ℝ} (hf : DifferentiableAt ℂ f z₀) (hz₁ : p₁ t₁ = z₀) (hz₂ : p₂ t₂ = z₀)
    (hp₁ : HasDerivAt p₁ v₁ t₁) (hp₂ : HasDerivAt p₂ v₂ t₂)
    (htrans : (v₁ * conj v₂).im ≠ 0)
    (him₁ : (fun t ↦ (f (p₁ t)).im) =ᶠ[𝓝 t₁] 0)
    (him₂ : (fun t ↦ (f (p₂ t)).im) =ᶠ[𝓝 t₂] 0) :
    deriv f z₀ = 0 := by
  have hd₁ : (deriv f z₀ * v₁).im = 0 := by
    have h := (hasDerivAt_re_im_comp (hz₁ ▸ hf) hp₁).2
    rw [hz₁] at h
    exact h.unique ((hasDerivAt_const t₁ (0 : ℝ)).congr_of_eventuallyEq him₁)
  have hd₂ : (deriv f z₀ * v₂).im = 0 := by
    have h := (hasDerivAt_re_im_comp (hz₂ ▸ hf) hp₂).2
    rw [hz₂] at h
    exact h.unique ((hasDerivAt_const t₂ (0 : ℝ)).congr_of_eventuallyEq him₂)
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at hd₁ hd₂ htrans
  have hre : (deriv f z₀).re * (v₁.im * v₂.re - v₁.re * v₂.im) = 0 := by
    linear_combination v₂.re * hd₁ - v₁.re * hd₂
  have him : (deriv f z₀).im * (v₁.im * v₂.re - v₁.re * v₂.im) = 0 := by
    linear_combination v₁.im * hd₂ - v₂.im * hd₁
  have hdet : v₁.im * v₂.re - v₁.re * v₂.im ≠ 0 := by
    intro h0; exact htrans (by linarith)
  exact Complex.ext ((mul_eq_zero.mp hre).resolve_right hdet)
    ((mul_eq_zero.mp him).resolve_right hdet)

/-- At any regular point $z_0 \in U$ of a holomorphic map $f$ on an open set
$U \subseteq \mathbb{C}$ satisfying $\mathrm{Im}\,f(z_0) = 0$ and $f'(z_0) \neq 0$, there is an
open partial homeomorphism $e$ agreeing with $f$ on an open neighborhood
$e.\mathrm{source} \subseteq U$ of $z_0$ such that $z \mapsto \mathrm{Re}\,f(z)$ maps
$\{z \in e.\mathrm{source} \mid \mathrm{Im}\,f(z) = 0\}$ homeomorphically onto the open real
neighborhood $\{t \in \mathbb{R} \mid (t : \mathbb{C}) \in e.\mathrm{target}\}$ of
$\mathrm{Re}\,f(z_0)$. -/
theorem lemma_implicit_local_arc {f : ℂ → ℂ} {U : Set ℂ} {z₀ : ℂ}
    (hf : DifferentiableOn ℂ f U) (hU : IsOpen U) (hz₀ : z₀ ∈ U)
    (him₀ : (f z₀).im = 0) (hd₀ : deriv f z₀ ≠ 0) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, z₀ ∈ e.source ∧ e.source ⊆ U ∧ Set.EqOn e f e.source ∧
      IsOpen {t : ℝ | (t : ℂ) ∈ e.target} ∧ (f z₀).re ∈ {t : ℝ | (t : ℂ) ∈ e.target} ∧
      ∃ h : {z ∈ e.source | (f z).im = 0} ≃ₜ {t : ℝ | (t : ℂ) ∈ e.target},
        ∀ z : {z ∈ e.source | (f z).im = 0}, (h z : ℝ) = (f z.1).re := by
  have han : AnalyticAt ℂ f z₀ := hf.analyticOnNhd hU z₀ hz₀
  have hsd := han.hasStrictDerivAt.hasStrictFDerivAt_equiv hd₀
  let e₀ : OpenPartialHomeomorph ℂ ℂ := hsd.toOpenPartialHomeomorph f
  let e : OpenPartialHomeomorph ℂ ℂ := e₀.restrOpen U hU
  have he_coe : (e : ℂ → ℂ) = f := rfl
  have hz₀_src : z₀ ∈ e.source := ⟨hsd.mem_toOpenPartialHomeomorph_source, hz₀⟩
  have hsrc_sub : e.source ⊆ U := inter_subset_right
  have ht_open : IsOpen {t : ℝ | (t : ℂ) ∈ e.target} :=
    e.open_target.preimage Complex.continuous_ofReal
  have hf_re_eq : ∀ z : ℂ, (f z).im = 0 → ((f z).re : ℂ) = f z :=
    fun z hz ↦ Complex.ext rfl (by simpa using hz.symm)
  have ht₀_mem : (f z₀).re ∈ {t : ℝ | (t : ℂ) ∈ e.target} := by
    change ((f z₀).re : ℂ) ∈ e.target
    rw [hf_re_eq z₀ him₀, ← he_coe]
    exact e.map_source hz₀_src
  let toFun : {z ∈ e.source | (f z).im = 0} → {t : ℝ | (t : ℂ) ∈ e.target} :=
    fun z ↦ ⟨(f z.1).re, by
      change ((f z.1).re : ℂ) ∈ e.target
      rw [hf_re_eq z.1 z.2.2]
      exact e.map_source z.2.1⟩
  let invFun : {t : ℝ | (t : ℂ) ∈ e.target} → {z ∈ e.source | (f z).im = 0} :=
    fun t ↦ ⟨e.symm (t.1 : ℂ), e.map_target t.2, by
      change (e (e.symm (t.1 : ℂ))).im = 0
      rw [e.right_inv t.2, Complex.ofReal_im]⟩
  have hcont_to : Continuous toFun :=
    (Complex.continuous_re.comp
      (e.continuousOn.comp_continuous continuous_subtype_val fun z ↦ z.2.1)).subtype_mk _
  have hcont_inv : Continuous invFun :=
    (e.continuousOn_symm.comp_continuous
      (Complex.continuous_ofReal.comp continuous_subtype_val) fun t ↦ t.2).subtype_mk _
  refine ⟨e, hz₀_src, hsrc_sub, fun _ _ ↦ rfl, ht_open, ht₀_mem,
    ⟨⟨toFun, invFun, fun z ↦ Subtype.ext ?_, fun t ↦ Subtype.ext ?_⟩, hcont_to, hcont_inv⟩,
    fun _ ↦ rfl⟩
  · change e.symm ((f z.1).re : ℂ) = z.1
    rw [hf_re_eq z.1 z.2.2]
    exact e.left_inv z.2.1
  · change (e (e.symm (t.1 : ℂ))).re = t.1
    rw [e.right_inv t.2, Complex.ofReal_re]

private lemma strictMonoOn_of_injOn_Icc {g : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn g (Icc a b)) (hinj : InjOn g (Icc a b)) (hab_lt : g a < g b) :
    StrictMonoOn g (Icc a b) := by
  intro x hx y hy hxy
  by_contra! hge
  have hgt : g y < g x := lt_of_le_of_ne hge fun h ↦ hxy.ne (hinj hx hy h.symm)
  rcases le_or_gt (g a) (g y) with hgay | hgya
  · have hax : a ≤ x := hx.1
    have hgy_mem : g y ∈ Icc (g a) (g x) := ⟨hgay, hgt.le⟩
    obtain ⟨z, hz, hgz⟩ := intermediate_value_Icc hax
      (hcont.mono (Icc_subset_Icc_right (hxy.le.trans hy.2))) hgy_mem
    exact (hz.2.trans_lt hxy).ne (hinj ⟨hz.1, hz.2.trans (hxy.le.trans hy.2)⟩ hy hgz)
  · have hyb : y ≤ b := hy.2
    have hga_mem : g a ∈ Icc (g y) (g b) := ⟨hgya.le, hab_lt.le⟩
    obtain ⟨z, hz, hgz⟩ := intermediate_value_Icc hyb
      (hcont.mono (Icc_subset_Icc_left (hx.1.trans hxy.le))) hga_mem
    exact (lt_of_le_of_lt hx.1 (lt_of_lt_of_le hxy hz.1)).ne
      (hinj ⟨le_rfl, hx.1.trans (hxy.le.trans hy.2)⟩
        ⟨(hx.1.trans hxy.le).trans hz.1, hz.2⟩ hgz.symm)

/-- If $a < b$, $t \mapsto \mathrm{Re}(f(p(t)))$ is continuous on $[a, b]$, $p$ is differentiable
with nonvanishing derivative on $(a, b)$, $f$ is complex-differentiable with nonvanishing
derivative along $p((a, b))$, $\mathrm{Im}(f(p(t))) = 0$ on $(a, b)$, and
$\mathrm{Re}(f(p(a))) < \mathrm{Re}(f(p(b)))$, then $t \mapsto \mathrm{Re}(f(p(t)))$ is strictly
increasing on $[a, b]$ with image $[\mathrm{Re}(f(p(a))), \mathrm{Re}(f(p(b)))]$. -/
theorem strictMonoOn_re_comp_of_im_zero {f : ℂ → ℂ} {p : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn (fun t ↦ (f (p t)).re) (Icc a b))
    (hp_diff : ∀ t ∈ Ioo a b, HasDerivAt p (deriv p t) t)
    (hp_ne : ∀ t ∈ Ioo a b, deriv p t ≠ 0)
    (hf_diff : ∀ t ∈ Ioo a b, DifferentiableAt ℂ f (p t))
    (hf_ne : ∀ t ∈ Ioo a b, deriv f (p t) ≠ 0)
    (him : ∀ t ∈ Ioo a b, (f (p t)).im = 0)
    (hab_re : (f (p a)).re < (f (p b)).re) :
    StrictMonoOn (fun t ↦ (f (p t)).re) (Icc a b) ∧
      (fun t ↦ (f (p t)).re) '' Icc a b = Icc (f (p a)).re (f (p b)).re := by
  let g : ℝ → ℝ := fun t ↦ (f (p t)).re
  have hg_deriv_ne : ∀ t ∈ Ioo a b, deriv g t ≠ 0 := by
    intro t ht hd0
    have hev : (fun s ↦ (f (p s)).im) =ᶠ[𝓝 t] 0 :=
      Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ him s hs
    exact hf_ne t ht
      (lemma_implicit_curve_deriv (hf_diff t ht) (hp_diff t ht) (hp_ne t ht) hev hd0)
  have hinj : InjOn g (Icc a b) := by
    intro x hx y hy hxy
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · obtain ⟨c, hc, hdc⟩ := exists_deriv_eq_zero hlt
        (hcont.mono (Icc_subset_Icc hx.1 hy.2)) hxy
      exact absurd hdc (hg_deriv_ne c ⟨lt_of_le_of_lt hx.1 hc.1, lt_of_lt_of_le hc.2 hy.2⟩)
    · rfl
    · obtain ⟨c, hc, hdc⟩ := exists_deriv_eq_zero hgt
        (hcont.mono (Icc_subset_Icc hy.1 hx.2)) hxy.symm
      exact absurd hdc (hg_deriv_ne c ⟨lt_of_le_of_lt hy.1 hc.1, lt_of_lt_of_le hc.2 hx.2⟩)
  have hmono : StrictMonoOn g (Icc a b) := strictMonoOn_of_injOn_Icc hcont hinj hab_re
  refine ⟨hmono, Subset.antisymm ?_ (intermediate_value_Icc hab.le hcont)⟩
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨hmono.monotoneOn ⟨le_rfl, hab.le⟩ ht ht.1, hmono.monotoneOn ht ⟨hab.le, le_rfl⟩ ht.2⟩

/-! ### Upper-Half-Plane Slice and Critical-Point Analysis -/

/-- Upper-half-plane slice $D = \Omega_{\kappa,\gamma} \cap \mathbb{C}^+$ of the principal domain
$\Omega_{\kappa,\gamma}$. -/
noncomputable def omegaUpper (κ : WithTop ℝ) (γ : ℝ) : Set ℂ :=
  {z ∈ omegaDomain κ γ | 0 < z.im}

/-- Explicit set definition of `omegaUpper κ γ`. -/
theorem omegaUpper_def (κ : WithTop ℝ) (γ : ℝ) :
    omegaUpper κ γ = {z ∈ omegaDomain κ γ | 0 < z.im} := rfl

/-- Membership characterization for `omegaUpper κ γ`. -/
@[simp] theorem mem_omegaUpper_iff (κ : WithTop ℝ) (γ : ℝ) (z : ℂ) :
    z ∈ omegaUpper κ γ ↔ z ∈ omegaDomain κ γ ∧ 0 < z.im := Iff.rfl

/-- The upper-half-plane slice $\Omega_{\kappa,\gamma} \cap \mathbb{C}^+$ is open in
$\mathbb{C}$. -/
theorem isOpen_omegaUpper (κ : WithTop ℝ) (γ : ℝ) : IsOpen (omegaUpper κ γ) :=
  (isOpen_omegaDomain κ γ).inter (isOpen_lt continuous_const Complex.continuous_im)

/-- Every point of $\Omega_{\kappa,\gamma} \cap \mathbb{C}^+$ belongs to
$\mathcal{D}(f_{\kappa,\gamma})$. -/
theorem omegaUpper_subset_domainF (κ : WithTop ℝ) (γ : ℝ) :
    omegaUpper κ γ ⊆ domainF κ γ :=
  fun _ hz ↦ omegaDomain_subset_domainF κ γ hz.1

private lemma mem_domainF_coe_parts {k γ : ℝ} {z : ℂ} (hz : z ∈ domainF (k : WithTop ℝ) γ) :
    k ≠ 0 ∧ 1 + (γ : ℂ) * z ≠ 0 := by
  have hk : k ≠ 0 := by
    rintro rfl; rw [domainF_coe_zero] at hz; exact hz
  by_cases hint : ∃ n : ℤ, k = n
  · rcases lt_or_gt_of_ne hk with hkneg | hkpos
    · rw [domainF_of_neg_int hkneg hint] at hz; exact ⟨hk, hz.1⟩
    · rw [domainF_of_pos_int hkpos hint] at hz; exact ⟨hk, hz⟩
  · rw [domainF_of_not_int hk hint] at hz; exact ⟨hk, hz.1⟩

/-- At any off-real point $z \in \mathcal{D}(f_{\kappa,\gamma})$ with $\mathrm{Im}\,z \neq 0$, the
complex derivative $f_{\kappa,\gamma}'(z)$ vanishes if and only if the characteristic quadratic
$q_{\kappa,\gamma}(z)$ vanishes. -/
theorem deriv_tsallisFun_eq_zero_iff {κ : WithTop ℝ} {γ : ℝ} {z : ℂ}
    (hz : z ∈ domainF κ γ) (him : z.im ≠ 0) :
    deriv (tsallisFun κ γ) z = 0 ↔ quadPoly κ γ z = 0 := by
  cases κ with
  | top =>
    have hγz : 1 + (γ : ℂ) * z ≠ 0 := by rwa [domainF_top] at hz
    rw [deriv_tsallisFun_top hz, ← quadPoly_top γ z, mul_eq_zero,
      div_eq_zero_iff]
    simp [pow_ne_zero 2 hγz, Complex.exp_ne_zero z]
  | coe k =>
    obtain ⟨hk, hγz⟩ := mem_domainF_coe_parts hz
    have hw_im : (1 + z / (k : ℂ)).im ≠ 0 := by
      rw [Complex.add_im, Complex.one_im, zero_add, Complex.div_ofReal_im]
      exact div_ne_zero him hk
    have hw_ne : 1 + z / (k : ℂ) ≠ 0 := fun h0 ↦ hw_im (by simp [h0])
    have hpow_ne : (1 + z / (k : ℂ)) ^ ((k : ℂ) - 1) ≠ 0 := by
      rw [ne_eq, Complex.cpow_eq_zero_iff]
      exact fun h ↦ hw_ne h.1
    rw [deriv_tsallisFun_coe hz, ← quadPoly_coe k γ z, mul_eq_zero, div_eq_zero_iff]
    simp [pow_ne_zero 2 hγz, hpow_ne]

/-- Whenever $\Delta_{\kappa,\gamma} \ge 0$, the derivative $f_{\kappa,\gamma}'(z)$ is nonzero at
every off-real point $z \in \mathcal{D}(f_{\kappa,\gamma})$. -/
theorem deriv_tsallisFun_ne_zero_of_disc_nonneg {κ : WithTop ℝ} {γ : ℝ}
    (hΔ : 0 ≤ quadDisc κ γ) {z : ℂ} (hz : z ∈ domainF κ γ) (him : z.im ≠ 0) :
    deriv (tsallisFun κ γ) z ≠ 0 := by
  rw [ne_eq, deriv_tsallisFun_eq_zero_iff hz him]
  intro hq
  rcases eq_or_ne γ 0 with rfl | hγ
  · rw [quadPoly_eq_linCoeff, Complex.ofReal_zero, zero_mul, zero_add] at hq
    rcases eq_or_ne (quadLinCoeff κ) 0 with hc0 | hc
    · rw [hc0, Complex.ofReal_zero, zero_mul, zero_add] at hq
      exact one_ne_zero hq
    · have him_eq := congr_arg Complex.im hq
      simp only [Complex.add_im, Complex.im_ofReal_mul, Complex.one_im, add_zero,
        Complex.zero_im] at him_eq
      exact absurd him_eq (mul_ne_zero hc him)
  · rw [quadPoly_eq_mul_roots κ hγ, mul_eq_zero, mul_eq_zero] at hq
    obtain ⟨him1, him2⟩ := quadAlpha_im_eq_zero_of_disc_nonneg hΔ
    rcases hq with (hγ0 | h1) | h2
    · exact Complex.ofReal_ne_zero.mpr hγ hγ0
    · exact him (by rw [sub_eq_zero.mp h1, him1])
    · exact him (by rw [sub_eq_zero.mp h2, him2])

/-- Whenever $\gamma \le 0$, the derivative $f_{\kappa,\gamma}'(z)$ is nonzero at every off-real
point $z \in \mathcal{D}(f_{\kappa,\gamma})$. -/
theorem deriv_tsallisFun_ne_zero_of_gamma_nonpos {κ : WithTop ℝ} {γ : ℝ}
    (hγ : γ ≤ 0) {z : ℂ} (hz : z ∈ domainF κ γ) (him : z.im ≠ 0) :
    deriv (tsallisFun κ γ) z ≠ 0 :=
  deriv_tsallisFun_ne_zero_of_disc_nonneg
    (by rw [quadDisc_def]; nlinarith [sq_nonneg (quadLinCoeff κ)]) hz him

/-- If $z_0 \in \mathcal{D}(f_{\kappa,\gamma})$ is a critical point with
$f_{\kappa,\gamma}'(z_0) = 0$, then $f_{\kappa,\gamma}$ fails to be injective on any neighborhood
$V \in \mathcal{N}(z_0)$. -/
theorem not_injOn_tsallisFun_of_deriv_eq_zero {κ : WithTop ℝ} {γ : ℝ} {z₀ : ℂ}
    (hz₀ : z₀ ∈ domainF κ γ) (hd₀ : deriv (tsallisFun κ γ) z₀ = 0) {V : Set ℂ} (hV : V ∈ 𝓝 z₀) :
    ¬ Set.InjOn (tsallisFun κ γ) V :=
  TauCeti.not_injOn_of_deriv_eq_zero
    ((differentiableOn_tsallisFun κ γ).analyticOnNhd (isOpen_domainF κ γ) z₀ hz₀) hd₀ hV

/-! ### Proper-Covering Bijectivity on the Upper Half-Plane -/

/-- Global bijectivity criterion on $D = \Omega_{\kappa,\gamma} \cap \mathbb{C}^+$: if $D$ is
nonempty and preconnected, $f_{\kappa,\gamma}$ maps $D$ into $\mathbb{C}^+$ with nonvanishing
complex derivative on $D$, and every sublevel strip
$\{z \in D \mid \varepsilon \le \mathrm{Im}\,f_{\kappa,\gamma}(z) \text{ and }
\|f_{\kappa,\gamma}(z)\| \le M\}$ ($\varepsilon, M > 0$) is bounded with closure contained in $D$,
then $f_{\kappa,\gamma}$ maps $D$ bijectively onto $\mathbb{C}^+$. -/
theorem bijOn_omegaUpper_of_proper {κ : WithTop ℝ} {γ : ℝ}
    (hne : (omegaUpper κ γ).Nonempty)
    (hpre : IsPreconnected (omegaUpper κ γ))
    (hmaps : Set.MapsTo (tsallisFun κ γ) (omegaUpper κ γ) {w : ℂ | 0 < w.im})
    (hderiv : ∀ z ∈ omegaUpper κ γ, deriv (tsallisFun κ γ) z ≠ 0)
    (hproper : ∀ ε > 0, ∀ M > 0,
      let S := {z ∈ omegaUpper κ γ | ε ≤ (tsallisFun κ γ z).im ∧ ‖tsallisFun κ γ z‖ ≤ M}
      Bornology.IsBounded S ∧ closure S ⊆ omegaUpper κ γ) :
    Set.BijOn (tsallisFun κ γ) (omegaUpper κ γ) {w : ℂ | 0 < w.im} := by
  have hconn : IsConnected (omegaUpper κ γ) := ⟨hne, hpre⟩
  have hpath : IsPathConnected (omegaUpper κ γ) :=
    ((isOpen_omegaUpper κ γ).isConnected_iff_isPathConnected).mp hconn
  let _ : PathConnectedSpace (omegaUpper κ γ) :=
    isPathConnected_iff_pathConnectedSpace.mp hpath
  let p : omegaUpper κ γ → ℍ := fun z ↦ ⟨tsallisFun κ γ z.1, hmaps z.2⟩
  have hf_cont : Continuous (fun z : omegaUpper κ γ ↦ tsallisFun κ γ z.1) :=
    ((differentiableOn_tsallisFun κ γ).continuousOn.mono
      (omegaUpper_subset_domainF κ γ)).comp_continuous continuous_subtype_val fun z ↦ z.2
  have hp_cont : Continuous p := hf_cont.upperHalfPlaneMk fun z ↦ hmaps z.2
  have hloc_f : IsLocalHomeomorphOn (tsallisFun κ γ) (omegaUpper κ γ) := by
    intro z hz
    have han : AnalyticAt ℂ (tsallisFun κ γ) z :=
      (differentiableOn_tsallisFun κ γ).analyticOnNhd (isOpen_domainF κ γ) z
        (omegaUpper_subset_domainF κ γ hz)
    have hsd := han.hasStrictDerivAt.hasStrictFDerivAt_equiv (hderiv z hz)
    exact ⟨hsd.toOpenPartialHomeomorph (tsallisFun κ γ), hsd.mem_toOpenPartialHomeomorph_source,
      rfl⟩
  have hloc_comp : IsLocalHomeomorph (UpperHalfPlane.coe ∘ p) :=
    isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
      (hloc_f.comp
        (isOpen_omegaUpper κ γ).isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
        fun z _ ↦ z.2)
  have hloc : IsLocalHomeomorph p :=
    hloc_comp.of_comp UpperHalfPlane.isOpenEmbedding_coe.isLocalHomeomorph hp_cont
  have hcomp : ∀ K : Set ℍ, IsCompact K → IsCompact (p ⁻¹' K) := by
    intro K hK
    obtain ⟨_, ε, hε, hstrip⟩ := UpperHalfPlane.subset_verticalStrip_of_isCompact hK
    obtain ⟨M, hM, hnorm⟩ :=
      (hK.image UpperHalfPlane.continuous_coe).isBounded.exists_pos_norm_le
    let S : Set ℂ := {z ∈ omegaUpper κ γ | ε ≤ (tsallisFun κ γ z).im ∧ ‖tsallisFun κ γ z‖ ≤ M}
    obtain ⟨hS_bdd, hS_cl⟩ := hproper ε hε M hM
    have hcl_comp : IsCompact (closure S) :=
      Metric.isCompact_of_isClosed_isBounded isClosed_closure hS_bdd.closure
    have hpre_comp : IsCompact ((Subtype.val : omegaUpper κ γ → ℂ) ⁻¹' closure S) := by
      rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
        inter_eq_right.mpr hS_cl]
      exact hcl_comp
    exact hpre_comp.of_isClosed_subset (hK.isClosed.preimage hp_cont) fun z hz ↦ subset_closure
      ⟨z.2, (UpperHalfPlane.mem_verticalStrip_iff _ _ (p z)).mp (hstrip hz) |>.2,
        hnorm (tsallisFun κ γ z.1) ⟨p z, hz, rfl⟩⟩
  have hprop : IsProperMap p :=
    isProperMap_iff_isCompact_preimage.mpr ⟨hp_cont, hcomp⟩
  have hcov : IsCoveringMap p := hloc.isCoveringMap_of_isProperMap hprop
  have hinj_p : Function.Injective p := hcov.injective
  have hsurj_p : Function.Surjective p :=
    Set.range_eq_univ.mp <|
      IsClopen.eq_univ ⟨hprop.isClosed_range, hloc.isOpenMap.isOpen_range⟩ (Set.range_nonempty p)
  refine ⟨hmaps, fun z₁ hz₁ z₂ hz₂ h12 ↦ ?_, fun w hw ↦ ?_⟩
  · have hp12 : p ⟨z₁, hz₁⟩ = p ⟨z₂, hz₂⟩ := UpperHalfPlane.ext h12
    exact congr_arg Subtype.val (hinj_p hp12)
  · obtain ⟨z, hz⟩ := hsurj_p ⟨w, hw⟩
    exact ⟨z.1, z.2, congr_arg UpperHalfPlane.coe hz⟩

/-! ### Reflection Upgrade to Principal Domain and Main Branch -/

/-- When the real cut $\mathcal{S}$ is closed in $\mathbb{R}$, membership in
$\mathbb{C} \setminus \overline{\mathcal{S}}$ is equivalent to not lying on the real cut
$\mathcal{S}$. -/
theorem mem_slitComplement_iff_of_isClosed {κ : WithTop ℝ} {γ : ℝ}
    (hS : IsClosed (cutSetS κ γ)) (w : ℂ) :
    w ∈ slitComplement κ γ ↔ ¬ (w.im = 0 ∧ w.re ∈ cutSetS κ γ) := by
  have himg_eq : (((↑) : ℝ → ℂ) '' cutSetS κ γ) =
      {z : ℂ | z.im = 0} ∩ Complex.re ⁻¹' cutSetS κ γ := by
    ext z; simp only [mem_image, mem_inter_iff, Set.mem_ofPred_eq, mem_preimage]
    exact ⟨fun ⟨y, hy, hzy⟩ ↦ ⟨hzy ▸ Complex.ofReal_im y, hzy ▸ Complex.ofReal_re y ▸ hy⟩,
      fun ⟨him, hre⟩ ↦ ⟨z.re, hre, Complex.ext rfl (by simpa using him.symm)⟩⟩
  have hcl : closure (((↑) : ℝ → ℂ) '' cutSetS κ γ) = ((↑) : ℝ → ℂ) '' cutSetS κ γ := by
    rw [himg_eq]
    exact ((isClosed_eq Complex.continuous_im continuous_const).inter
      (hS.preimage Complex.continuous_re)).closure_eq
  rw [slitComplement_def, hcl, himg_eq]
  simp

/-- Uniqueness of the main branch: for $\kappa \neq 0$, any two functions satisfying
`IsMainBranchOn κ γ` agree on $\mathbb{C} \setminus \overline{\mathcal{S}}$ by analytic
continuation from $0$. -/
theorem eqOn_of_isMainBranchOn {κ : WithTop ℝ} {γ : ℝ} (hκ : κ ≠ 0) {W₁ W₂ : ℂ → ℂ}
    (hW₁ : IsMainBranchOn κ γ W₁) (hW₂ : IsMainBranchOn κ γ W₂) :
    Set.EqOn W₁ W₂ (slitComplement κ γ) := by
  rw [isMainBranchOn_def] at hW₁ hW₂
  exact (hW₁.1.analyticOnNhd (isOpen_slitComplement κ γ)).eqOn_of_preconnected_of_eventuallyEq
    (hW₂.1.analyticOnNhd (isOpen_slitComplement κ γ))
    (isConnected_slitComplement hκ γ).isPreconnected (zero_mem_slitComplement hκ γ)
    (hW₁.2.2.trans hW₂.2.2.symm)

/-- If $\kappa \neq 0$, the real cut $\mathcal{S}$ is closed in $\mathbb{R}$, $f_{\kappa,\gamma}$
is injective on $\Omega_{\kappa,\gamma} \cap \mathbb{R}$, and $f_{\kappa,\gamma}$ maps
$\Omega_{\kappa,\gamma} \cap \mathbb{C}^+$ bijectively onto $\mathbb{C}^+$, then
$f_{\kappa,\gamma}$ maps $\Omega_{\kappa,\gamma}$ bijectively onto
$\mathbb{C} \setminus \overline{\mathcal{S}}$, `HasMainBranch κ γ` holds, and
`Function.invFunOn (tsallisFun κ γ) (omegaDomain κ γ)` is the main branch mapping
$\mathbb{C} \setminus \overline{\mathcal{S}}$ into $\Omega_{\kappa,\gamma}$. -/
theorem bijOn_omegaDomain_and_hasMainBranch {κ : WithTop ℝ} {γ : ℝ} (hκ : κ ≠ 0)
    (hS_closed : IsClosed (cutSetS κ γ))
    (hinj_real : Set.InjOn (tsallisFun κ γ) {z ∈ omegaDomain κ γ | z.im = 0})
    (hbij_upper : Set.BijOn (tsallisFun κ γ) (omegaUpper κ γ) {w : ℂ | 0 < w.im}) :
    Set.BijOn (tsallisFun κ γ) (omegaDomain κ γ) (slitComplement κ γ) ∧
      HasMainBranch κ γ ∧
      IsMainBranchOn κ γ (Function.invFunOn (tsallisFun κ γ) (omegaDomain κ γ)) ∧
      Set.MapsTo (Function.invFunOn (tsallisFun κ γ) (omegaDomain κ γ))
        (slitComplement κ γ) (omegaDomain κ γ) := by
  have him_tri : ∀ z ∈ omegaDomain κ γ,
      (0 < z.im → 0 < (tsallisFun κ γ z).im) ∧
      (z.im = 0 → (tsallisFun κ γ z).im = 0) ∧
      (z.im < 0 → (tsallisFun κ γ z).im < 0) := by
    intro z hz
    have hzF : z ∈ domainF κ γ := omegaDomain_subset_domainF κ γ hz
    refine ⟨fun hpos ↦ hbij_upper.mapsTo (by simp [hz, hpos]), fun hzero ↦ ?_, fun hneg ↦ ?_⟩
    · have hzeq : z = (z.re : ℂ) := Complex.ext rfl (by simpa using hzero)
      rw [hzeq]; exact tsallisFun_ofReal_im_eq_zero (hzeq ▸ hzF)
    · have hconj_up : conj z ∈ omegaUpper κ γ := by
        simp [conj_mem_omegaDomain hz, neg_pos.mpr hneg]
      have hpos : 0 < (tsallisFun κ γ (conj z)).im := hbij_upper.mapsTo hconj_up
      rw [tsallisFun_conj hzF, Complex.conj_im] at hpos
      linarith
  have hmaps : Set.MapsTo (tsallisFun κ γ) (omegaDomain κ γ) (slitComplement κ γ) := by
    intro z hz
    rw [mem_slitComplement_iff_of_isClosed hS_closed]
    rintro ⟨hfim, hfre⟩
    rcases lt_trichotomy z.im 0 with hneg | hzero | hpos
    · exact absurd hfim ((him_tri z hz).2.2 hneg).ne
    · have hzeq : z = (z.re : ℂ) := Complex.ext rfl (by simpa using hzero)
      refine (mem_cutSetS_iff κ γ (tsallisFun κ γ z).re).mp hfre ⟨z.re, hzeq ▸ hz, ?_⟩
      rw [← hzeq]; exact Complex.ext rfl hfim
    · exact absurd hfim ((him_tri z hz).1 hpos).ne'
  have hinj : Set.InjOn (tsallisFun κ γ) (omegaDomain κ γ) := by
    intro z₁ hz₁ z₂ hz₂ h12
    rcases lt_trichotomy z₁.im 0 with hneg₁ | hzero₁ | hpos₁
    · have hfim : (tsallisFun κ γ z₂).im < 0 := h12 ▸ (him_tri z₁ hz₁).2.2 hneg₁
      have hneg₂ : z₂.im < 0 := by
        rcases lt_trichotomy z₂.im 0 with h | h | h
        · exact h
        · exact absurd ((him_tri z₂ hz₂).2.1 h) hfim.ne
        · exact absurd ((him_tri z₂ hz₂).1 h) (not_lt.mpr hfim.le)
      have hc₁ : conj z₁ ∈ omegaUpper κ γ := by simp [conj_mem_omegaDomain hz₁, neg_pos.mpr hneg₁]
      have hc₂ : conj z₂ ∈ omegaUpper κ γ := by simp [conj_mem_omegaDomain hz₂, neg_pos.mpr hneg₂]
      have hfc : tsallisFun κ γ (conj z₁) = tsallisFun κ γ (conj z₂) := by
        rw [tsallisFun_conj (omegaDomain_subset_domainF κ γ hz₁),
          tsallisFun_conj (omegaDomain_subset_domainF κ γ hz₂), h12]
      exact star_injective (hbij_upper.injOn hc₁ hc₂ hfc)
    · have hfim : (tsallisFun κ γ z₂).im = 0 := h12 ▸ (him_tri z₁ hz₁).2.1 hzero₁
      have hzero₂ : z₂.im = 0 := by
        rcases lt_trichotomy z₂.im 0 with h | h | h
        · exact absurd hfim ((him_tri z₂ hz₂).2.2 h).ne
        · exact h
        · exact absurd hfim ((him_tri z₂ hz₂).1 h).ne'
      exact hinj_real ⟨hz₁, hzero₁⟩ ⟨hz₂, hzero₂⟩ h12
    · have hfim : 0 < (tsallisFun κ γ z₂).im := h12 ▸ (him_tri z₁ hz₁).1 hpos₁
      have hpos₂ : 0 < z₂.im := by
        rcases lt_trichotomy z₂.im 0 with h | h | h
        · exact absurd hfim (not_lt.mpr ((him_tri z₂ hz₂).2.2 h).le)
        · exact absurd ((him_tri z₂ hz₂).2.1 h) hfim.ne'
        · exact h
      exact hbij_upper.injOn (by simp [hz₁, hpos₁]) (by simp [hz₂, hpos₂]) h12
  have hsurj : Set.SurjOn (tsallisFun κ γ) (omegaDomain κ γ) (slitComplement κ γ) := by
    intro w hw
    rcases lt_trichotomy w.im 0 with hneg | hzero | hpos
    · have hpos_conj : 0 < (conj w).im := by simp [neg_pos.mpr hneg]
      obtain ⟨z, hz, hfz⟩ := hbij_upper.surjOn hpos_conj
      refine ⟨conj z, conj_mem_omegaDomain hz.1, ?_⟩
      rw [tsallisFun_conj (omegaDomain_subset_domainF κ γ hz.1), hfz, Complex.conj_conj]
    · have hnotS : w.re ∉ cutSetS κ γ := fun hre ↦
        ((mem_slitComplement_iff_of_isClosed hS_closed w).mp hw) ⟨hzero, hre⟩
      rw [mem_cutSetS_iff, not_not] at hnotS
      obtain ⟨x, hx, hfx⟩ := hnotS
      exact ⟨(x : ℂ), hx, hfx.trans (Complex.ext rfl (by simpa using hzero.symm))⟩
    · obtain ⟨z, hz, hfz⟩ := hbij_upper.surjOn hpos
      exact ⟨z, hz.1, hfz⟩
  have hbij : Set.BijOn (tsallisFun κ γ) (omegaDomain κ γ) (slitComplement κ γ) :=
    ⟨hmaps, hinj, hsurj⟩
  let W : ℂ → ℂ := Function.invFunOn (tsallisFun κ γ) (omegaDomain κ γ)
  have hW_maps : Set.MapsTo W (slitComplement κ γ) (omegaDomain κ γ) :=
    fun w hw ↦ Function.invFunOn_mem (hsurj hw)
  have hW_diff : DifferentiableOn ℂ W (slitComplement κ γ) := by
    rw [← hbij.image_eq]
    exact ((differentiableOn_tsallisFun κ γ).mono (omegaDomain_subset_domainF κ γ)).invFunOn
      (isOpen_omegaDomain κ γ) hinj
  have hW_ev : W =ᶠ[𝓝 (0 : ℂ)] localBranchW κ γ := by
    have htend : Tendsto (localBranchW κ γ) (𝓝 0) (𝓝 0) := by
      simpa [localBranchW_zero κ γ] using
        (hasStrictDerivAt_localBranchW_zero hκ γ).hasDerivAt.continuousAt.tendsto
    have hmem_ev : ∀ᶠ w in 𝓝 (0 : ℂ), localBranchW κ γ w ∈ omegaDomain κ γ :=
      htend.eventually ((isOpen_omegaDomain κ γ).mem_nhds (zero_mem_omegaDomain hκ γ))
    filter_upwards [hmem_ev, eventually_right_inv_localBranchW hκ γ] with w hw_mem hw_inv
    calc W w = W (tsallisFun κ γ (localBranchW κ γ w)) := by rw [hw_inv]
      _ = localBranchW κ γ w := hinj.leftInvOn_invFunOn hw_mem
  have hW_main : IsMainBranchOn κ γ W :=
    (isMainBranchOn_def κ γ W).mpr
      ⟨hW_diff, hW_maps.mono_right (omegaDomain_subset_domainF κ γ), hW_ev⟩
  have hhas : HasMainBranch κ γ :=
    (hasMainBranch_def κ γ).mpr ⟨W, hW_main, fun W' hW' ↦ eqOn_of_isMainBranchOn hκ hW' hW_main⟩
  exact ⟨hbij, hhas, hW_main, hW_maps⟩

/-! ### Non-Existence Criterion When the Cut Set Is Empty -/

/-- Whenever $\gamma \neq 0$, the pole $-1/\gamma$ does not belong to
$\mathcal{D}(f_{\kappa,\gamma})$. -/
theorem neg_inv_gamma_notMem_domainF (κ : WithTop ℝ) {γ : ℝ} (hγ : γ ≠ 0) :
    (-1 / (γ : ℂ)) ∉ domainF κ γ := by
  have hγC : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ
  have hzero : 1 + (γ : ℂ) * (-1 / (γ : ℂ)) = 0 := by field_simp [hγC]; ring
  intro hz
  cases κ with
  | top => rw [domainF_top] at hz; exact hz hzero
  | coe k => exact (mem_domainF_coe_parts hz).2 hzero

/-- If $\kappa \neq 0$, the real cut $\mathcal{S}$ is empty, and $\mathcal{D}(f_{\kappa,\gamma})$
omits at least one complex point $z_0 \in \mathbb{C}$, then no holomorphic function $W$ can
satisfy `IsMainBranchOn κ γ W`. -/
theorem not_exists_isMainBranchOn_of_cutSetS_empty {κ : WithTop ℝ} {γ : ℝ} (hκ : κ ≠ 0)
    (hempty : cutSetS κ γ = ∅) (hex : ∃ z₀ : ℂ, z₀ ∉ domainF κ γ) :
    ¬ ∃ W : ℂ → ℂ, IsMainBranchOn κ γ W := by
  have hslit : slitComplement κ γ = Set.univ := by
    rw [slitComplement_def, hempty, image_empty, closure_empty, sdiff_empty]
  rintro ⟨W, hW⟩
  obtain ⟨_, hW_injOn⟩ := tsallisFun_comp_isMainBranchOn hκ hW
  obtain ⟨hW_diffOn, hW_maps, hW_ev⟩ := (isMainBranchOn_def κ γ W).mp hW
  have hW_diff : Differentiable ℂ W := differentiableOn_univ.mp (hslit ▸ hW_diffOn)
  have hW_inj : Function.Injective W := injOn_univ.mp (hslit ▸ hW_injOn)
  obtain ⟨a, b, -, hW_eq⟩ := hW_diff.exists_eq_mul_add_of_injective hW_inj
  have hW0 : W 0 = 0 := hW_ev.self_of_nhds.trans (localBranchW_zero κ γ)
  have hb : b = 0 := by have h0 := hW_eq 0; rw [hW0, mul_zero, zero_add] at h0; exact h0.symm
  have hd_aff : HasDerivAt W a 0 := by
    have hfun : W = fun w : ℂ ↦ a * w + b := funext hW_eq
    rw [hfun]
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul a).add_const b
  have hd_loc : HasDerivAt W 1 0 :=
    (hasStrictDerivAt_localBranchW_zero hκ γ).hasDerivAt.congr_of_eventuallyEq hW_ev
  have ha : a = 1 := hd_aff.unique hd_loc
  obtain ⟨z₀, hz₀⟩ := hex
  have hz₀_mem : W z₀ ∈ domainF κ γ := hW_maps (hslit ▸ mem_univ z₀)
  rw [hW_eq z₀, ha, hb, one_mul, add_zero] at hz₀_mem
  exact hz₀ hz₀_mem

/-- Under the hypotheses of `not_exists_isMainBranchOn_of_cutSetS_empty`, `HasMainBranch κ γ`
fails to hold. -/
theorem not_hasMainBranch_of_cutSetS_empty {κ : WithTop ℝ} {γ : ℝ} (hκ : κ ≠ 0)
    (hempty : cutSetS κ γ = ∅) (hex : ∃ z₀ : ℂ, z₀ ∉ domainF κ γ) :
    ¬ HasMainBranch κ γ := by
  rw [hasMainBranch_def]
  rintro ⟨W, hW, -⟩
  exact not_exists_isMainBranchOn_of_cutSetS_empty hκ hempty hex ⟨W, hW⟩

end Papers.arxiv_2011_06199
