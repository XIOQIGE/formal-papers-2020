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

public import Papers.arxiv_2011_06199.OmegaKappaOne
public import Papers.arxiv_2011_06199.OmegaKappaInftyAux
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Topology.Order.IntermediateValue

/-!
# Principal Domain at Infinite Deformation Parameter

Explicit horizontal-slice descriptions, boundedness criterion, and real-pole boundary notes for the
connected principal domain $\Omega_{\infty,\gamma}$ in Hideto Nakashima and Piotr Graczyk,
*Analysis on Lambert-Tsallis functions* (`arXiv:2011.06199v1`), formalized under standard Lean
axioms.

## Main declarations

* `omegaDomain_top_zero`, `omegaDomain_top_of_gt_quarter`, `omegaDomain_top_of_pos_le_quarter`,
  `omegaDomain_top_of_pos_le_quarter_domainF`, `omegaDomain_top_of_neg`,
  `isBounded_omegaDomain_top_iff`: explicit domain formulas and boundedness for
  $\Omega_{\infty,\gamma}$.
* `prop_Omega_top_gt_quarter_pole_counterexample`, `prop_Omega_top_neg_pole_counterexample`:
  witnesses at $z = -1/\gamma$ for the omitted $\mathcal{D}(f_{\infty,\gamma})$ guard in
  Proposition 3.1(2) and (4).

## Source correspondence

* Section 3, Proposition 3.1 (lines 1701–1728).

## Formalization notes

* In `arXiv:2011.06199v1`, Proposition 3.1(2) (line 1711, $\gamma > 1/4$) and Proposition 3.1(4)
  (line 1723, $\gamma < 0$) write $z \in \mathbb{C}$ instead of
  $z \in \mathcal{D}(f_{\infty,\gamma}) = \mathbb{C} \setminus \{-1/\gamma\}$. At the real pole
  $z = -1/\gamma$, $|\mathrm{Im}\,z| = 0 < y_0$ satisfies the horizontal-slice inequalities while
  $-1/\gamma \notin \mathcal{D}(f_{\infty,\gamma})$ and hence $-1/\gamma \notin
  \Omega_{\infty,\gamma}$. See `prop_Omega_top_gt_quarter_pole_counterexample` and
  `prop_Omega_top_neg_pole_counterexample`.
-/

public section

namespace Papers.arxiv_2011_06199

open Filter Set
open scoped Topology ComplexConjugate

private lemma mul_sinc (t : ℝ) : t * Real.sinc t = Real.sin t := by
  rcases eq_or_ne t 0 with rfl | ht; · simp
  rw [Real.sinc_of_ne_zero ht, mul_div_cancel₀ _ ht]

private lemma sin_ne_zero_of_abs_lt_pi {y : ℝ} (hy0 : y ≠ 0) (hy : |y| < Real.pi) :
    Real.sin y ≠ 0 := by
  rw [abs_lt] at hy; rcases lt_or_gt_of_ne hy0 with hn | hp
  · exact fun h ↦ (Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hn) (by linarith)).ne'
      (by simp [Real.sin_neg, h])
  · exact (Real.sin_pos_of_pos_of_lt_pi hp hy.2).ne'

private lemma abs_im_ne_pi_of_hasPositiveF_top {γ : ℝ} {z : ℂ} (h : HasPositiveF ⊤ γ z) :
    |z.im| ≠ Real.pi := fun habs ↦ by
  have him0 : z.im ≠ 0 := fun h0 ↦ Real.pi_pos.ne (by simpa [h0] using habs)
  have hsin0 : Real.sin z.im = 0 :=
    (eq_or_eq_neg_of_abs_eq habs).elim (fun hp ↦ by simp [hp]) (fun hn ↦ by simp [hn])
  exact h.elim (fun h1 ↦ h1.2.1 hsin0) (fun h2 ↦ him0 h2.1)

private lemma omegaPosStrip_top_props (γ : ℝ) :
    let U := {z ∈ domainF ⊤ γ | |z.im| < Real.pi ∧ HasPositiveF ⊤ γ z}
    IsOpen U ∧ U ⊆ omegaPosSet ⊤ γ ∧ closure U ∩ omegaPosSet ⊤ γ ⊆ U := by
  intro U
  let G : ℂ → ℝ := fun z ↦ z.re + γ * z.re ^ 2 + γ * z.im ^ 2 + Real.cos z.im / Real.sinc z.im
  have hG_iff (z : ℂ) (hz : |z.im| < Real.pi) : HasPositiveF ⊤ γ z ↔ 0 < G z := by
    by_cases hy : z.im = 0
    · have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simpa using hy)
      rw [hz_eq, hasPositiveF_ofReal_top_iff]; dsimp only [G]
      rw [Complex.ofReal_re, Complex.ofReal_im, Real.cos_zero, Real.sinc_zero]
      exact eq_iff_iff.mp (congr_arg (0 < ·) (by ring))
    · have hsin := sin_ne_zero_of_abs_lt_pi hy hz
      have hsinc : Real.sinc z.im ≠ 0 := (Real.sinc_pos hz).ne'
      have heq : implicitFOffAxis ⊤ γ z.re z.im = G z := by
        rw [implicitFOffAxis_top]; dsimp only [G]; congr 1
        rw [← mul_sinc z.im]; field_simp [hy, hsinc]
      rw [hasPositiveF_def, implicitFAngleValid_top, heq]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.2.2) (fun h2 ↦ absurd h2.1 hy),
        fun hp ↦ Or.inl ⟨hy, hsin, hp⟩⟩
  have hopen : IsOpen U := by
    have hstrip : IsOpen (domainF ⊤ γ ∩ {z : ℂ | |z.im| < Real.pi}) :=
      (isOpen_domainF ⊤ γ).inter (isOpen_lt (continuous_abs.comp Complex.continuous_im)
        continuous_const)
    have hcont : ContinuousOn G (domainF ⊤ γ ∩ {z : ℂ | |z.im| < Real.pi}) :=
      (Continuous.continuousOn (by fun_prop)).add
        ((Real.continuous_cos.comp Complex.continuous_im).continuousOn.div
          (Real.continuous_sinc.comp Complex.continuous_im).continuousOn
          fun (_ : ℂ) hz ↦ (Real.sinc_pos hz.2).ne')
    have heq : U = (domainF ⊤ γ ∩ {z : ℂ | |z.im| < Real.pi}) ∩ G ⁻¹' Ioi 0 := by
      ext z; simp only [U, Set.mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioi]
      exact ⟨fun ⟨hd, hi, hf⟩ ↦ ⟨⟨hd, hi⟩, (hG_iff z hi).mp hf⟩,
        fun ⟨⟨hd, hi⟩, hp⟩ ↦ ⟨hd, hi, (hG_iff z hi).mpr hp⟩⟩
    exact heq ▸ hcont.isOpen_inter_preimage hstrip isOpen_Ioi
  refine ⟨hopen, hopen.subset_interior_iff.mpr fun z hz ↦ ⟨hz.1, hz.2.2⟩, fun z ⟨hzc, hzo⟩ ↦ ?_⟩
  have hle : |z.im| ≤ Real.pi := closure_minimal (fun (_ : ℂ) (hw : _ ∈ U) ↦ hw.2.1.le)
    (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const) hzc
  exact ⟨(interior_subset hzo).1, lt_of_le_of_ne hle
    (abs_im_ne_pi_of_hasPositiveF_top (interior_subset hzo).2), (interior_subset hzo).2⟩

private lemma hasPositiveF_top_of_abs_lt_pi {γ : ℝ} (hγ : γ ≠ 0) {z : ℂ}
    (him : |z.im| < Real.pi) :
    HasPositiveF ⊤ γ z ↔ 0 < γ * ((z.re + 1 / (2 * γ)) ^ 2 - inftyH γ z.im) := by
  by_cases hy : z.im = 0
  · have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simpa using hy)
    rw [hz_eq, hasPositiveF_ofReal_top_iff, Complex.ofReal_re, Complex.ofReal_im, inftyH_zero]
    exact eq_iff_iff.mp (congr_arg (0 < ·) (by field_simp [hγ]; ring))
  · have hsin := sin_ne_zero_of_abs_lt_pi hy him
    rw [hasPositiveF_def, implicitFAngleValid_top, implicitFOffAxis_top, inftyH_of_ne_zero hy]
    have hid : z.re + γ * z.re ^ 2 + γ * z.im ^ 2 + z.im * (Real.cos z.im / Real.sin z.im) =
        γ * ((z.re + 1 / (2 * γ)) ^ 2 -
          (1 / (4 * γ ^ 2) - z.im ^ 2 - z.im * (Real.cos z.im / Real.sin z.im) / γ)) := by
      field_simp [hγ]; ring
    rw [hid]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.2.2) (fun h2 ↦ absurd h2.1 hy),
      fun hp ↦ Or.inl ⟨hy, hsin, hp⟩⟩

private lemma sq_sub_inftyH_eq_mul {γ x y : ℝ} (hH : 0 ≤ inftyH γ y) :
    (x + 1 / (2 * γ)) ^ 2 - inftyH γ y = (x - inftyX1 γ y) * (x - inftyX2 γ y) := by
  rw [inftyX1_def, inftyX2_def]
  calc (x + 1 / (2 * γ)) ^ 2 - inftyH γ y
      = (x + 1 / (2 * γ)) ^ 2 - Real.sqrt (inftyH γ y) ^ 2 := by rw [Real.sq_sqrt hH]
    _ = (x - (-1 / (2 * γ) - Real.sqrt (inftyH γ y))) *
          (x - (-1 / (2 * γ) + Real.sqrt (inftyH γ y))) := by ring

private lemma isPreconnected_re_gt_strip {J : Set ℝ} {φ : ℝ → ℝ} (hJ : IsPreconnected J)
    (hφ : ContinuousOn φ J) : IsPreconnected {z : ℂ | z.im ∈ J ∧ φ z.im < z.re} := by
  let ψ : ℝ × ℝ → ℂ := fun p ↦ ((φ p.2 + p.1 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I
  have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ φ p.2 + p.1) (Ioi 0 ×ˢ J) :=
    (hφ.comp continuous_snd.continuousOn fun (_ : ℝ × ℝ) (hp : _ ∈ Ioi (0 : ℝ) ×ˢ J) ↦ hp.2).add
      continuous_fst.continuousOn
  have hcont : ContinuousOn ψ (Ioi 0 ×ˢ J) :=
    (Complex.continuous_ofReal.comp_continuousOn h1).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const).continuousOn
  have himg : ψ '' (Ioi 0 ×ˢ J) = {z : ℂ | z.im ∈ J ∧ φ z.im < z.re} := by
    ext z; simp only [mem_image, mem_prod, mem_Ioi, Set.mem_ofPred_eq, ψ]
    refine ⟨fun ⟨⟨t, y⟩, ⟨ht, hy⟩, hz⟩ ↦ ?_, fun ⟨hy, hx⟩ ↦
      ⟨⟨z.re - φ z.im, z.im⟩, ⟨sub_pos.mpr hx, hy⟩, by simp [Complex.re_add_im]⟩⟩
    rw [← hz]; simp [ht, hy]
  exact himg ▸ (isPreconnected_Ioi.prod hJ).image ψ hcont

private lemma isPreconnected_open_of_conj {S : Set ℂ} (hopen : IsOpen S) (h0 : (0 : ℂ) ∈ S)
    (hconj : ∀ z ∈ S, conj z ∈ S) (hup : IsPreconnected (S ∩ {z : ℂ | 0 < z.im})) :
    IsPreconnected S := by
  have hdn : IsPreconnected (S ∩ {z : ℂ | z.im < 0}) := by
    have heq : (conj : ℂ → ℂ) '' (S ∩ {z : ℂ | 0 < z.im}) = S ∩ {z : ℂ | z.im < 0} := by
      ext z; simp only [mem_image, mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨w, ⟨hw, hi⟩, hz⟩ ↦ hz ▸ ⟨hconj w hw, by simpa using hi⟩,
        fun ⟨hz, hi⟩ ↦ ⟨conj z, ⟨hconj z hz, by simpa using hi⟩, Complex.conj_conj z⟩⟩
    exact heq ▸ hup.image _ Complex.continuous_conj.continuousOn
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hopen 0 h0
  let p_up : ℂ := ((δ / 2 : ℝ) : ℂ) * Complex.I
  let p_dn : ℂ := ((-(δ / 2) : ℝ) : ℂ) * Complex.I
  have hp_pos : p_up ∈ Metric.ball (0 : ℂ) δ := by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
  have hp_neg : p_dn ∈ Metric.ball (0 : ℂ) δ := by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonpos (by linarith)]; linarith
  have hp_upS : p_up ∈ S ∩ {z : ℂ | 0 < z.im} := ⟨hδ_sub hp_pos, by simp [p_up]; linarith⟩
  have hp_dnS : p_dn ∈ S ∩ {z : ℂ | z.im < 0} := ⟨hδ_sub hp_neg, by simp [p_dn]; linarith⟩
  let U0 : Set ℂ := ((S ∩ {z : ℂ | 0 < z.im}) ∪ Metric.ball 0 δ) ∪ (S ∩ {z : ℂ | z.im < 0})
  have hpre_U0 : IsPreconnected U0 :=
    (hup.union p_up hp_upS hp_pos (convex_ball 0 δ).isPreconnected).union p_dn
      (Or.inr hp_neg) hp_dnS hdn
  have hU0_sub : U0 ⊆ S := union_subset (union_subset inter_subset_left hδ_sub) inter_subset_left
  refine hpre_U0.subset_closure hU0_sub fun z hz ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  rcases lt_or_ge z.im 0 with hneg | hnn
  · exact ⟨z, Or.inr ⟨hz, hneg⟩, by simp [hε]⟩
  · obtain ⟨η, hη, hηb⟩ := Metric.isOpen_iff.mp hopen z hz
    let t : ℝ := min (ε / 2) (η / 2)
    have ht : 0 < t := lt_min (by linarith) (by linarith)
    have hdist : dist (z + (t : ℂ) * Complex.I) z = t := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg ht.le]
    refine ⟨z + (t : ℂ) * Complex.I, Or.inl (Or.inl ⟨hηb (Metric.mem_ball.mpr (by
      rw [hdist]; linarith [min_le_right (ε / 2) (η / 2)])), by simp; linarith⟩), ?_⟩
    rw [dist_comm, hdist]; linarith [min_le_left (ε / 2) (η / 2)]

/-- At $(\kappa, \gamma) = (\infty, 0)$ (the classical Lambert map $z e^z$),
$\Omega_{\infty,0} = \{z \in \mathbb{C} \mid |\mathrm{Im}\,z| < \pi \text{ and }
\mathrm{Re}\,z > x_0(\mathrm{Im}\,z)\}$. -/
theorem omegaDomain_top_zero :
    omegaDomain ⊤ 0 = {z : ℂ | |z.im| < Real.pi ∧ inftyXZero z.im < z.re} := by
  obtain ⟨hopen, hsub, hcl⟩ := omegaPosStrip_top_props 0
  have heq : {z ∈ domainF ⊤ 0 | |z.im| < Real.pi ∧ HasPositiveF ⊤ 0 z} =
      {z : ℂ | |z.im| < Real.pi ∧ inftyXZero z.im < z.re} := by
    ext z; simp only [domainF_top, Complex.ofReal_zero, zero_mul, add_zero, ne_eq, one_ne_zero,
      not_false_eq_true, Set.mem_ofPred_eq, true_and]
    refine and_congr_right fun hz ↦ ?_
    by_cases hy : z.im = 0
    · have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simpa using hy)
      rw [hz_eq, hasPositiveF_ofReal_top_iff]
      simp only [zero_mul, zero_add, Complex.ofReal_im, inftyXZero_zero, Complex.ofReal_re]
      constructor <;> intro h <;> linarith
    · rw [hasPositiveF_def, implicitFAngleValid_top, implicitFOffAxis_top, inftyXZero_of_ne_zero hy]
      simp only [zero_mul, add_zero, neg_mul]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ by linarith [h1.2.2]) (fun h2 ↦ absurd h2.1 hy),
        fun h ↦ Or.inl ⟨hy, sin_ne_zero_of_abs_lt_pi hy hz, by linarith⟩⟩
  rw [heq] at hopen hsub hcl
  have hpre : IsPreconnected {z : ℂ | |z.im| < Real.pi ∧ inftyXZero z.im < z.re} := by
    convert isPreconnected_re_gt_strip isPreconnected_Ioo continuousOn_inftyXZero using 1
    ext z; simp [abs_lt]
  exact omegaDomain_eq_of_isPreconnected_clopen ⟨by simp [Real.pi_pos], by simp⟩ hpre hopen hsub hcl

/-- When $\kappa = \infty$ and $\gamma > 1/4$, the principal domain is
$\Omega_{\infty,\gamma} = \{z \in \mathcal{D}(f_{\infty,\gamma}) \mid |\mathrm{Im}\,z| < \pi
\text{ and } (|\mathrm{Im}\,z| \ge y_0 \implies \mathrm{Re}\,z < x_1(\mathrm{Im}\,z) \text{ or }
\mathrm{Re}\,z > x_2(\mathrm{Im}\,z))\}$, where $y_0 = \mathrm{inftyY0Pos}\,\gamma$. -/
theorem omegaDomain_top_of_gt_quarter {γ : ℝ} (hγ : 1 / 4 < γ) :
    omegaDomain ⊤ γ = {z ∈ domainF ⊤ γ | |z.im| < Real.pi ∧
      (inftyY0Pos γ ≤ |z.im| → z.re < inftyX1 γ z.im ∨ inftyX2 γ z.im < z.re)} := by
  have hγ0 : 0 < γ := by linarith
  obtain ⟨hy₀, -, hH₀, -, hlt, hgt, -⟩ := inftyY0Pos_spec hγ
  obtain ⟨hopen, hsub, hcl⟩ := omegaPosStrip_top_props γ
  let y₀ := inftyY0Pos γ
  let S : Set ℂ := {z ∈ domainF ⊤ γ | |z.im| < Real.pi ∧
    (y₀ ≤ |z.im| → z.re < inftyX1 γ z.im ∨ inftyX2 γ z.im < z.re)}
  have hS_F : {z ∈ domainF ⊤ γ | |z.im| < Real.pi ∧ HasPositiveF ⊤ γ z} = S := by
    ext z; simp only [S, Set.mem_ofPred_eq]
    refine and_congr_right fun _ ↦ and_congr_right fun him ↦ ?_
    rw [hasPositiveF_top_of_abs_lt_pi hγ0.ne' him]
    rcases lt_or_ge |z.im| y₀ with h1 | h1
    · have hHn : inftyH γ z.im < 0 := by
        rcases eq_or_ne z.im 0 with hy0 | hy0
        · rw [hy0, inftyH_zero]; exact div_neg_of_neg_of_pos (by linarith) (by positivity)
        · have := (hlt |z.im| ⟨abs_pos.mpr hy0, h1⟩).2
          rcases abs_cases z.im with ⟨he, -⟩ | ⟨he, -⟩ <;> simpa [he] using this
      exact ⟨fun _ hge ↦ absurd h1 (not_lt.mpr hge),
        fun _ ↦ mul_pos hγ0 (by nlinarith [sq_nonneg (z.re + 1 / (2 * γ))])⟩
    · have hHnn : 0 ≤ inftyH γ z.im := by
        have : 0 ≤ inftyH γ |z.im| := (eq_or_lt_of_le h1).elim (fun h ↦ h ▸ hH₀.ge)
          (fun h ↦ (hgt |z.im| ⟨h, him⟩).2.le)
        rcases abs_cases z.im with ⟨he, -⟩ | ⟨he, -⟩ <;> simpa [he] using this
      rw [sq_sub_inftyH_eq_mul hHnn]
      have hle : inftyX1 γ z.im ≤ inftyX2 γ z.im := by
        rw [inftyX1_def, inftyX2_def]; linarith [Real.sqrt_nonneg (inftyH γ z.im)]
      refine ⟨fun h _ ↦ ?_, fun h ↦ mul_pos hγ0 (by rcases h h1 with hl | hr <;> nlinarith)⟩
      have hp := pos_of_mul_pos_right h hγ0.le
      by_contra hc; push Not at hc; nlinarith
  have hS_conj : ∀ z ∈ S, conj z ∈ S := by
    rw [← hS_F]; exact fun _ ⟨hd, hi, hf⟩ ↦ ⟨conj_mem_domainF hd, by simpa using hi, hf.conj⟩
  rw [hS_F] at hopen hsub hcl
  have hIo : Ioo 0 Real.pi ⊆ Ioo (-Real.pi) Real.pi :=
    fun _ hy ↦ ⟨by linarith [Real.pi_pos, hy.1], hy.2⟩
  have hHc : ContinuousOn (fun y ↦ Real.sqrt (inftyH γ y)) (Ioo 0 Real.pi) :=
    Real.continuous_sqrt.comp_continuousOn ((continuousOn_inftyH hγ0.ne').mono hIo)
  let B0 : Set ℂ := Complex.im ⁻¹' Ioo 0 y₀
  let UL : Set ℂ := {z : ℂ | z.im ∈ Ioo 0 Real.pi ∧ z.re < inftyX1 γ z.im}
  let UR : Set ℂ := {z : ℂ | z.im ∈ Ioo 0 Real.pi ∧ inftyX2 γ z.im < z.re}
  have hUL : IsPreconnected UL := by
    have himg : (fun w : ℂ ↦ -conj w) '' {w : ℂ | w.im ∈ Ioo 0 Real.pi ∧ -inftyX1 γ w.im < w.re} =
        UL := by
      ext z; simp only [UL, mem_image, Set.mem_ofPred_eq]
      refine ⟨fun ⟨w, ⟨hw, hre⟩, hz⟩ ↦ ?_, fun ⟨hy, hx⟩ ↦
        ⟨-conj z, ⟨by simpa using hy, by simp; linarith⟩, by simp⟩⟩
      rw [← hz]; simp only [Complex.neg_im, Complex.conj_im, neg_neg, Complex.neg_re,
        Complex.conj_re]; exact ⟨hw, by linarith⟩
    exact himg ▸ (isPreconnected_re_gt_strip isPreconnected_Ioo
      (continuousOn_const.sub hHc).neg).image _
      (by fun_prop : Continuous fun w : ℂ ↦ -conj w).continuousOn
  have hUR : IsPreconnected UR :=
    isPreconnected_re_gt_strip isPreconnected_Ioo (continuousOn_const.add hHc)
  have hB0 : IsPreconnected B0 :=
    ((convex_Ioo 0 y₀).linear_preimage Complex.imCLM.toLinearMap).isPreconnected
  let ym : ℝ := y₀ / 2
  have hym : ym ∈ Ioo 0 y₀ := ⟨half_pos hy₀.1, half_lt_self hy₀.1⟩
  have hym_pi : ym ∈ Ioo 0 Real.pi := ⟨hym.1, hym.2.trans hy₀.2⟩
  have hup_union : S ∩ {z : ℂ | 0 < z.im} = (B0 ∪ UL) ∪ UR := by
    ext z; constructor
    · rintro ⟨⟨_, hi, hc⟩, hp⟩
      rcases lt_or_ge z.im y₀ with h1 | h1
      · exact Or.inl (Or.inl ⟨hp, h1⟩)
      · have hge : y₀ ≤ |z.im| := by rwa [abs_of_pos hp]
        exact (hc hge).elim (fun hx ↦ Or.inl (Or.inr ⟨⟨hp, (abs_lt.mp hi).2⟩, hx⟩))
          (fun hx ↦ Or.inr ⟨⟨hp, (abs_lt.mp hi).2⟩, hx⟩)
    · have hdom (z : ℂ) (hp : 0 < z.im) : z ∈ domainF ⊤ γ :=
        (mem_domainF_iff_ne_pole (Or.inr rfl) hγ0.ne' z).mpr fun h ↦ hp.ne' <| by
          rw [h, show -1 / (γ : ℂ) = ((-1 / γ : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_im]
      rintro ((⟨hp, h1⟩ | ⟨⟨hp, h2⟩, hx⟩) | ⟨⟨hp, h2⟩, hx⟩)
      · exact ⟨⟨hdom z hp, abs_lt.mpr ⟨by linarith [Real.pi_pos], h1.trans hy₀.2⟩,
          fun hge ↦ absurd (by rwa [abs_of_pos hp] at hge) (not_le.mpr h1)⟩, hp⟩
      · exact ⟨⟨hdom z hp, abs_lt.mpr ⟨by linarith [Real.pi_pos], h2⟩, fun _ ↦ Or.inl hx⟩, hp⟩
      · exact ⟨⟨hdom z hp, abs_lt.mpr ⟨by linarith [Real.pi_pos], h2⟩, fun _ ↦ Or.inr hx⟩, hp⟩
  have hup : IsPreconnected (S ∩ {z : ℂ | 0 < z.im}) := by
    rw [hup_union]
    let z_l : ℂ := ((inftyX1 γ ym - 1 : ℝ) : ℂ) + (ym : ℂ) * Complex.I
    let z_r : ℂ := ((inftyX2 γ ym + 1 : ℝ) : ℂ) + (ym : ℂ) * Complex.I
    have hzl_B : z_l ∈ B0 := by simp [B0, z_l, hym.1, hym.2]
    have hzr_B : z_r ∈ B0 := by simp [B0, z_r, hym.1, hym.2]
    have hzl_UL : z_l ∈ UL := ⟨by simp [z_l, hym_pi.1, hym_pi.2], by simp [z_l]⟩
    have hzr_UR : z_r ∈ UR := ⟨by simp [z_r, hym_pi.1, hym_pi.2], by simp [z_r]⟩
    exact (hB0.union z_l hzl_B hzl_UL hUL).union z_r (Or.inl hzr_B) hzr_UR hUR
  have h0S : (0 : ℂ) ∈ S := ⟨zero_mem_domainF (by simp) γ, by simp [Real.pi_pos],
    fun h ↦ absurd (by simpa using h : y₀ ≤ 0) (not_le.mpr hy₀.1)⟩
  exact omegaDomain_eq_of_isPreconnected_clopen h0S
    (isPreconnected_open_of_conj hopen h0S hS_conj hup) hopen hsub hcl

/-- When $\kappa = \infty$ and $0 < \gamma \le 1/4$, the principal domain is
$\Omega_{\infty,\gamma} = \{z \in \mathbb{C} \mid |\mathrm{Im}\,z| < \pi \text{ and }
\mathrm{Re}\,z > x_2(\mathrm{Im}\,z)\}$. -/
theorem omegaDomain_top_of_pos_le_quarter {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ 1 / 4) :
    omegaDomain ⊤ γ = {z : ℂ | |z.im| < Real.pi ∧ inftyX2 γ z.im < z.re} := by
  obtain ⟨hpos_Ioo, hH0⟩ := inftyG_inftyH_of_pos_le_quarter hγ0 hγ
  obtain ⟨hU_open, hU_sub, hU_cl⟩ := omegaPosStrip_top_props γ
  let U := {z ∈ domainF ⊤ γ | |z.im| < Real.pi ∧ HasPositiveF ⊤ γ z}
  have hH_nn {y : ℝ} (hy : |y| < Real.pi) : 0 ≤ inftyH γ y := by
    rcases eq_or_ne y 0 with rfl | hy0; · exact hH0
    have := (hpos_Ioo |y| ⟨abs_pos.mpr hy0, hy⟩).2.2.le
    rcases abs_cases y with ⟨he, -⟩ | ⟨he, -⟩ <;> simpa [he] using this
  let S : Set ℂ := {z : ℂ | |z.im| < Real.pi ∧ inftyX2 γ z.im < z.re}
  have hS_eq : S = U ∩ {z : ℂ | -1 / (2 * γ) < z.re} := by
    ext z; simp only [S, U, Set.mem_ofPred_eq, mem_inter_iff]
    refine ⟨fun ⟨hi, hx2⟩ ↦ ?_, fun ⟨⟨_, hi, hf⟩, hre⟩ ↦ ⟨hi, ?_⟩⟩
    · have hre : -1 / (2 * γ) < z.re := by
        rw [inftyX2_def] at hx2; linarith [Real.sqrt_nonneg (inftyH γ z.im)]
      have hdom : z ∈ domainF ⊤ γ :=
        (mem_domainF_iff_ne_pole (Or.inr rfl) hγ0.ne' z).mpr fun hp ↦ by
          rw [hp, show -1 / (γ : ℂ) = ((-1 / γ : ℝ) : ℂ) by push_cast; ring,
            Complex.ofReal_re] at hre
          have : -1 / (2 * γ) - (-1 / γ) = 1 / (2 * γ) := by ring
          linarith [div_pos zero_lt_one (by linarith : 0 < 2 * γ)]
      refine ⟨⟨hdom, hi, (hasPositiveF_top_of_abs_lt_pi hγ0.ne' hi).mpr ?_⟩, hre⟩
      rw [sq_sub_inftyH_eq_mul (hH_nn hi)]
      have hle : inftyX1 γ z.im ≤ inftyX2 γ z.im := by
        rw [inftyX1_def, inftyX2_def]; linarith [Real.sqrt_nonneg (inftyH γ z.im)]
      exact mul_pos hγ0 (mul_pos (by linarith) (by linarith))
    · have hp := pos_of_mul_pos_right ((hasPositiveF_top_of_abs_lt_pi hγ0.ne' hi).mp hf) hγ0.le
      rw [sq_sub_inftyH_eq_mul (hH_nn hi)] at hp
      have hx1 : 0 < z.re - inftyX1 γ z.im := by
        rw [inftyX1_def]; linarith [Real.sqrt_nonneg (inftyH γ z.im)]
      nlinarith
  have hopen : IsOpen S :=
    hS_eq ▸ hU_open.inter (isOpen_lt continuous_const Complex.continuous_re)
  have hsub : S ⊆ omegaPosSet ⊤ γ := hS_eq ▸ inter_subset_left.trans hU_sub
  have hcl : closure S ∩ omegaPosSet ⊤ γ ⊆ S := fun z ⟨hzc, hzo⟩ ↦ by
    have hzU : z ∈ U := hU_cl ⟨closure_mono (hS_eq ▸ inter_subset_left) hzc, hzo⟩
    have hre_ge : -1 / (2 * γ) ≤ z.re := closure_minimal
      (fun (_ : ℂ) hw ↦ ((hS_eq ▸ hw).2).le)
      (isClosed_le continuous_const Complex.continuous_re) hzc
    have hre_ne : z.re ≠ -1 / (2 * γ) := fun heq ↦ by
      have hp := (hasPositiveF_top_of_abs_lt_pi hγ0.ne' hzU.2.1).mp hzU.2.2
      rw [heq, show -1 / (2 * γ) + 1 / (2 * γ) = 0 by ring] at hp
      nlinarith [hH_nn hzU.2.1]
    rw [hS_eq]; exact ⟨hzU, lt_of_le_of_ne hre_ge hre_ne.symm⟩
  have h0S : (0 : ℂ) ∈ S := by
    refine ⟨by simp [Real.pi_pos], ?_⟩
    simp only [Complex.zero_im, Complex.zero_re, inftyX2_def, inftyH_zero]
    have hpos_div : 0 < 1 / (2 * γ) := by positivity
    have hsq : Real.sqrt ((1 - 4 * γ) / (4 * γ ^ 2)) < 1 / (2 * γ) := by
      rw [← Real.sqrt_sq hpos_div.le]
      exact Real.sqrt_lt_sqrt (div_nonneg (by linarith) (by positivity))
        (by rw [show (1 / (2 * γ)) ^ 2 = 1 / (4 * γ ^ 2) by ring]
            exact div_lt_div_of_pos_right (by linarith) (by positivity))
    have : -1 / (2 * γ) = -(1 / (2 * γ)) := by ring
    linarith
  have hpre : IsPreconnected S := by
    convert isPreconnected_re_gt_strip (φ := inftyX2 γ) isPreconnected_Ioo
      (continuousOn_const.add (Real.continuous_sqrt.comp_continuousOn
        (continuousOn_inftyH hγ0.ne'))) using 1
    ext z; simp [S, abs_lt]
  exact omegaDomain_eq_of_isPreconnected_clopen h0S hpre hopen hsub hcl

/-- Equivalent $\mathcal{D}(f_{\infty,\gamma})$-restricted form of $\Omega_{\infty,\gamma}$ for
$0 < \gamma \le 1/4$. -/
theorem omegaDomain_top_of_pos_le_quarter_domainF {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ 1 / 4) :
    omegaDomain ⊤ γ = {z ∈ domainF ⊤ γ | |z.im| < Real.pi ∧ inftyX2 γ z.im < z.re} := by
  have heq := omegaDomain_top_of_pos_le_quarter hγ0 hγ
  refine Subset.antisymm (fun z hz ↦ ⟨omegaDomain_subset_domainF ⊤ γ hz, ?_⟩) ?_
  · rw [heq] at hz; exact hz
  · rw [heq]; exact fun _ hz ↦ hz.2

/-- When $\kappa = \infty$ and $\gamma < 0$, the principal domain is
$\Omega_{\infty,\gamma} = \{z \in \mathcal{D}(f_{\infty,\gamma}) \mid |\mathrm{Im}\,z| < y_0
\text{ and } x_1(\mathrm{Im}\,z) < \mathrm{Re}\,z < x_2(\mathrm{Im}\,z)\}$, where
$y_0 = \mathrm{inftyY0Neg}\,\gamma$. -/
theorem omegaDomain_top_of_neg {γ : ℝ} (hγ : γ < 0) :
    omegaDomain ⊤ γ = {z ∈ domainF ⊤ γ | |z.im| < inftyY0Neg γ ∧
      inftyX1 γ z.im < z.re ∧ z.re < inftyX2 γ z.im} := by
  obtain ⟨hy₀, -, hH₀, -, hlt, hgt, -⟩ := inftyY0Neg_spec hγ
  obtain ⟨hopen, hsub, hcl⟩ := omegaPosStrip_top_props γ
  let y₀ := inftyY0Neg γ
  let S : Set ℂ := {z ∈ domainF ⊤ γ | |z.im| < y₀ ∧
    inftyX1 γ z.im < z.re ∧ z.re < inftyX2 γ z.im}
  have hH_pos {y : ℝ} (hy : |y| < y₀) : 0 < inftyH γ y := by
    rcases eq_or_ne y 0 with rfl | hy0
    · rw [inftyH_zero]; exact div_pos (by linarith)
        (mul_pos (by norm_num) (sq_pos_of_ne_zero hγ.ne))
    · have := (hlt |y| ⟨abs_pos.mpr hy0, hy⟩).2
      rcases abs_cases y with ⟨he, -⟩ | ⟨he, -⟩ <;> simpa [he] using this
  have hS_F : {z ∈ domainF ⊤ γ | |z.im| < Real.pi ∧ HasPositiveF ⊤ γ z} = S := by
    ext z; simp only [S, Set.mem_ofPred_eq]
    refine and_congr_right fun _ ↦ ⟨fun ⟨hi, hf⟩ ↦ ?_, fun ⟨hy, hx1, hx2⟩ ↦ ⟨hy.trans hy₀.2, ?_⟩⟩
    · rw [hasPositiveF_top_of_abs_lt_pi hγ.ne hi] at hf
      have hsq_lt : (z.re + 1 / (2 * γ)) ^ 2 < inftyH γ z.im := by
        have := neg_of_mul_pos_right hf hγ.le; linarith
      have hy_lt : |z.im| < y₀ := by
        by_contra hge; push Not at hge
        have hnp : inftyH γ z.im ≤ 0 := by
          have : inftyH γ |z.im| ≤ 0 := (eq_or_lt_of_le hge).elim (fun h ↦ h ▸ hH₀.le)
            (fun h ↦ (hgt |z.im| ⟨h, hi⟩).2.le)
          rcases abs_cases z.im with ⟨he, -⟩ | ⟨he, -⟩ <;> simpa [he] using this
        linarith [sq_nonneg (z.re + 1 / (2 * γ))]
      rw [← Real.sq_sqrt (hH_pos hy_lt).le, sq_lt_sq,
        abs_of_nonneg (Real.sqrt_nonneg _), abs_lt] at hsq_lt
      have hdiv_neg : -1 / (2 * γ) = -(1 / (2 * γ)) := by ring
      exact ⟨hy_lt, by rw [inftyX1_def, hdiv_neg]; linarith [hsq_lt.1],
        by rw [inftyX2_def, hdiv_neg]; linarith [hsq_lt.2]⟩
    · rw [hasPositiveF_top_of_abs_lt_pi hγ.ne (hy.trans hy₀.2),
        sq_sub_inftyH_eq_mul (hH_pos hy).le]
      exact mul_pos_of_neg_of_neg hγ (mul_neg_of_pos_of_neg (by linarith) (by linarith))
  have hS_conj : ∀ z ∈ S, conj z ∈ S := by
    rw [← hS_F]; exact fun _ ⟨hd, hi, hf⟩ ↦ ⟨conj_mem_domainF hd, by simpa using hi, hf.conj⟩
  rw [hS_F] at hopen hsub hcl
  have hup : IsPreconnected (S ∩ {z : ℂ | 0 < z.im}) := by
    let ψ : ℝ × ℝ → ℂ := fun p ↦
      (((1 - p.1) * inftyX1 γ p.2 + p.1 * inftyX2 γ p.2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I
    have hJp : Ioo 0 y₀ ⊆ Ioo (-Real.pi) Real.pi :=
      fun _ hy ↦ ⟨by linarith [Real.pi_pos, hy.1], hy.2.trans hy₀.2⟩
    have hHJ : ContinuousOn (fun p : ℝ × ℝ ↦ Real.sqrt (inftyH γ p.2)) (Ioo 0 1 ×ˢ Ioo 0 y₀) :=
      Real.continuous_sqrt.comp_continuousOn (((continuousOn_inftyH hγ.ne).mono hJp).comp
        continuous_snd.continuousOn fun (_ : ℝ × ℝ) hp ↦ hp.2)
    have hre_c : ContinuousOn (fun p : ℝ × ℝ ↦ (1 - p.1) * inftyX1 γ p.2 + p.1 * inftyX2 γ p.2)
        (Ioo 0 1 ×ˢ Ioo 0 y₀) :=
      ((continuousOn_const.sub continuous_fst.continuousOn).mul (continuousOn_const.sub hHJ)).add
        (continuous_fst.continuousOn.mul (continuousOn_const.add hHJ))
    have hcont : ContinuousOn ψ (Ioo 0 1 ×ˢ Ioo 0 y₀) :=
      (Complex.continuous_ofReal.comp_continuousOn hre_c).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const).continuousOn
    have himg : ψ '' (Ioo 0 1 ×ˢ Ioo 0 y₀) = S ∩ {z : ℂ | 0 < z.im} := by
      ext z; simp only [mem_image, mem_prod, mem_Ioo, mem_inter_iff, Set.mem_ofPred_eq, ψ, S]
      refine ⟨fun ⟨⟨t, y⟩, ⟨⟨ht0, ht1⟩, ⟨hy1, hy2⟩⟩, hz⟩ ↦ ?_,
        fun ⟨⟨_, hy, hx1, hx2⟩, hp⟩ ↦ ?_⟩
      · have hlt_x : inftyX1 γ y < inftyX2 γ y := by
          have hsp := Real.sqrt_pos.mpr (hH_pos (by rw [abs_of_pos hy1]; exact hy2))
          rw [inftyX1_def, inftyX2_def]; linarith
        rw [← hz]; simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add, Complex.add_re,
          Complex.mul_re, sub_zero]
        have hdom : (((1 - t) * inftyX1 γ y + t * inftyX2 γ y : ℝ) : ℂ) + (y : ℂ) * Complex.I ∈
            domainF ⊤ γ :=
          (mem_domainF_iff_ne_pole (Or.inr rfl) hγ.ne _).mpr fun h ↦ hy1.ne' <| by
            have him := congr_arg Complex.im h
            rw [show -1 / (γ : ℂ) = ((-1 / γ : ℝ) : ℂ) by push_cast; ring,
              Complex.ofReal_im] at him
            simpa using him
        exact ⟨⟨hdom, by rw [abs_of_pos hy1]; exact hy2, by nlinarith, by nlinarith⟩, hy1⟩
      · have hd : 0 < inftyX2 γ z.im - inftyX1 γ z.im := by linarith
        refine ⟨⟨(z.re - inftyX1 γ z.im) / (inftyX2 γ z.im - inftyX1 γ z.im), z.im⟩,
          ⟨⟨div_pos (by linarith) hd, (div_lt_one hd).mpr (by linarith)⟩,
            ⟨hp, by rwa [abs_of_pos hp] at hy⟩⟩, ?_⟩
        have hlin : (1 - (z.re - inftyX1 γ z.im) / (inftyX2 γ z.im - inftyX1 γ z.im)) *
            inftyX1 γ z.im + (z.re - inftyX1 γ z.im) / (inftyX2 γ z.im - inftyX1 γ z.im) *
            inftyX2 γ z.im = z.re := by field_simp [hd.ne']; ring
        rw [hlin]; exact Complex.re_add_im z
    exact himg ▸ (isPreconnected_Ioo.prod isPreconnected_Ioo).image ψ hcont
  have h0S : (0 : ℂ) ∈ S := by
    have hpos_div : 0 < -1 / (2 * γ) := by
      rw [show -1 / (2 * γ) = 1 / (-2 * γ) by ring]; exact div_pos zero_lt_one (by linarith)
    have hsq : -1 / (2 * γ) < Real.sqrt (inftyH γ 0) := by
      rw [inftyH_zero, ← Real.sqrt_sq hpos_div.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg _)
        (by rw [show (-1 / (2 * γ)) ^ 2 = 1 / (4 * γ ^ 2) by ring]
            exact div_lt_div_of_pos_right (by linarith)
              (mul_pos (by norm_num) (sq_pos_of_ne_zero hγ.ne)))
    refine ⟨zero_mem_domainF (by simp) γ, by simpa using hy₀.1, ?_, ?_⟩ <;>
      simp only [Complex.zero_im, Complex.zero_re, inftyX1_def, inftyX2_def] <;> linarith
  exact omegaDomain_eq_of_isPreconnected_clopen h0S
    (isPreconnected_open_of_conj hopen h0S hS_conj hup) hopen hsub hcl

/-- When $\kappa = \infty$ and $\gamma < 0$, the principal domain $\Omega_{\infty,\gamma}$ is
bounded. -/
theorem isBounded_omegaDomain_top_of_neg {γ : ℝ} (hγ : γ < 0) :
    Bornology.IsBounded (omegaDomain ⊤ γ) := by
  obtain ⟨hy₀, -⟩ := inftyY0Neg_spec hγ
  let y₀ := inftyY0Neg γ
  have hsub_pi : Icc (-y₀) y₀ ⊆ Ioo (-Real.pi) Real.pi :=
    fun _ hy ↦ ⟨by linarith [hy₀.2, hy.1], lt_of_le_of_lt hy.2 hy₀.2⟩
  have hcont : ContinuousOn (fun y ↦ |(-1 / (2 * γ))| + Real.sqrt (inftyH γ y)) (Icc (-y₀) y₀) :=
    continuousOn_const.add (Real.continuous_sqrt.comp_continuousOn
      ((continuousOn_inftyH hγ.ne).mono hsub_pi))
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hcont
  rw [omegaDomain_top_of_neg hγ, isBounded_iff_forall_norm_le]
  refine ⟨max M 0 + y₀, fun z ⟨_, hy, hx1, hx2⟩ ↦ ?_⟩
  have hb : |(-1 / (2 * γ))| + Real.sqrt (inftyH γ z.im) ≤ M :=
    hM ⟨z.im, ⟨(abs_lt.mp hy).1.le, (abs_lt.mp hy).2.le⟩, rfl⟩
  have hre : |z.re| ≤ M := abs_le.mpr (by
    rw [inftyX1_def] at hx1; rw [inftyX2_def] at hx2
    exact ⟨by linarith [neg_abs_le (-1 / (2 * γ))], by linarith [le_abs_self (-1 / (2 * γ))]⟩)
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith [le_max_left M 0, hy.le])

/-- At $\kappa = \infty$, $\Omega_{\infty,\gamma}$ is bounded if and only if $\gamma < 0$. -/
theorem isBounded_omegaDomain_top_iff (γ : ℝ) :
    Bornology.IsBounded (omegaDomain ⊤ γ) ↔ γ < 0 := by
  refine ⟨fun hb ↦ ?_, isBounded_omegaDomain_top_of_neg⟩
  by_contra hγ; push Not at hγ
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hb
  let x : ℝ := max M 0 + 1
  have hx_pos : 0 < x := by positivity
  have hx_mem : (x : ℂ) ∈ omegaDomain ⊤ γ := by
    have hdom : (x : ℂ) ∈ domainF ⊤ γ := by
      rw [domainF_top, Set.mem_ofPred_eq, ← Complex.ofReal_mul, ← Complex.ofReal_one,
        ← Complex.ofReal_add, Complex.ofReal_ne_zero]; nlinarith
    rcases eq_or_lt_of_le hγ with rfl | hγ0
    · rw [omegaDomain_top_zero]
      refine ⟨by simp [Real.pi_pos], ?_⟩
      simp only [Complex.ofReal_im, inftyXZero_zero, Complex.ofReal_re]; linarith
    · rcases le_or_gt γ (1 / 4) with hle | hgt
      · rw [omegaDomain_top_of_pos_le_quarter hγ0 hle]
        refine ⟨by simp [Real.pi_pos], ?_⟩
        simp only [Complex.ofReal_im, Complex.ofReal_re, inftyX2_def, inftyH_zero]
        have hsq : Real.sqrt ((1 - 4 * γ) / (4 * γ ^ 2)) ≤ 1 / (2 * γ) := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / (2 * γ))]
          exact Real.sqrt_le_sqrt (by
            rw [show (1 / (2 * γ)) ^ 2 = 1 / (4 * γ ^ 2) by ring]
            exact div_le_div_of_nonneg_right (by linarith) (by positivity))
        have : -1 / (2 * γ) = -(1 / (2 * γ)) := by ring
        linarith
      · rw [omegaDomain_top_of_gt_quarter hgt]
        exact ⟨hdom, by simp [Real.pi_pos],
          fun h ↦ absurd (by simpa using h : inftyY0Pos γ ≤ 0)
            (not_le.mpr (inftyY0Pos_spec hgt).1.1)⟩
  have hnorm := hM (x : ℂ) hx_mem
  rw [Complex.norm_real, Real.norm_of_nonneg hx_pos.le] at hnorm
  linarith [le_max_left M 0]

/-- Counterexample to the literal $\mathbb{C}$ ambient domain at $\gamma = 1 > 1/4$: the pole
$z = -1$ satisfies $|\mathrm{Im}\,z| < \pi$ and vacuously $|\mathrm{Im}\,z| \ge y_0 \implies \dots$,
yet $-1 \notin \Omega_{\infty,1}$. -/
theorem prop_Omega_top_gt_quarter_pole_counterexample :
    (1 / 4 : ℝ) < 1 ∧
      (|(-1 : ℂ).im| < Real.pi ∧
        (inftyY0Pos 1 ≤ |(-1 : ℂ).im| →
          (-1 : ℂ).re < inftyX1 1 (-1 : ℂ).im ∨ inftyX2 1 (-1 : ℂ).im < (-1 : ℂ).re)) ∧
      (-1 : ℂ) ∉ omegaDomain ⊤ 1 := by
  refine ⟨by norm_num, ⟨by simp [Real.pi_pos], fun h ↦ ?_⟩, fun hmem ↦ ?_⟩
  · exact absurd (by simpa using h : inftyY0Pos 1 ≤ 0)
      (not_le.mpr (inftyY0Pos_spec (by norm_num : (1 / 4 : ℝ) < 1)).1.1)
  · have hdom := omegaDomain_subset_domainF ⊤ 1 hmem; simp [domainF_top] at hdom

/-- Counterexample to the literal $\mathbb{C}$ ambient domain at $\gamma = -1 < 0$: the pole
$z = 1$ satisfies $|\mathrm{Im}\,z| < y_0$ and $x_1(\mathrm{Im}\,z) < \mathrm{Re}\,z <
x_2(\mathrm{Im}\,z)$, yet $1 \notin \Omega_{\infty,-1}$. -/
theorem prop_Omega_top_neg_pole_counterexample :
    (-1 : ℝ) < 0 ∧
      (|(1 : ℂ).im| < inftyY0Neg (-1) ∧
        inftyX1 (-1) (1 : ℂ).im < (1 : ℂ).re ∧ (1 : ℂ).re < inftyX2 (-1) (1 : ℂ).im) ∧
      (1 : ℂ) ∉ omegaDomain ⊤ (-1) := by
  have hy0 := (inftyY0Neg_spec (by norm_num : (-1 : ℝ) < 0)).1.1
  have hsq : (1 / 2 : ℝ) < Real.sqrt (5 / 4) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨by norm_num, ⟨by simpa using hy0, ?_, ?_⟩, fun hmem ↦ ?_⟩
  · simp only [Complex.one_im, Complex.one_re, inftyX1_def, inftyH_zero]
    norm_num at hsq ⊢; linarith
  · simp only [Complex.one_im, Complex.one_re, inftyX2_def, inftyH_zero]
    norm_num at hsq ⊢; linarith
  · have hdom := omegaDomain_subset_domainF ⊤ (-1) hmem; simp [domainF_top] at hdom


end Papers.arxiv_2011_06199
