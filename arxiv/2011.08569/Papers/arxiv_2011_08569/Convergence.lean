module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Min Meng and Xiuxian Li, "Aug-PDG: Linear Convergence of Convex Optimization with Inequality
Constraints", arXiv:2011.08569 (v1), https://arxiv.org/abs/2011.08569. Original paper copyright
(c) 2020 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2011_08569.Algorithm
public import Papers.arxiv_2011_08569.Assumptions
public import Papers.arxiv_2011_08569.GradientBounds

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Positivity

/-!
# Semi-Global Linear Convergence of Discrete-Time Aug-PDG (Theorem 1)

Formalization of Section 3.1–3.2 (Theorem 1, proof inequalities (17)–(52), and the
per-radius semi-global linear stability corollary) for the discrete-time augmented primal-dual
gradient algorithm `augPdgSeq` under Assumptions 1–3:

1. **One-step Lyapunov contraction**: `Papers.arxiv_2011_08569.lyapunovVal_succ_le`.
2. **Main linear convergence theorem (Theorem 1)**:
   `Papers.arxiv_2011_08569.augPdgSeq_linear_convergence`.
3. **Per-radius semi-global linear stability corollary**:
   `Papers.arxiv_2011_08569.augPdgMap_semiGlobal_radius`.

## Main declarations

- `Papers.arxiv_2011_08569.lyapunovVal_succ_le`.
- `Papers.arxiv_2011_08569.augPdgSeq_linear_convergence`.
- `Papers.arxiv_2011_08569.augPdgMap_semiGlobal_radius`.

## Source correspondence

Anchored to `Linear_Convergence_Nonlinear_Constriants.tex` (`arXiv:2011.08569v1`):

- Section 3.2, equations (45), (47), (51)–(52): `lyapunovVal_succ_le`.
- Section 3.1, Theorem 1, equations (15)–(16): `augPdgSeq_linear_convergence`.
- Section 3.1, Definition 1 + Theorem 1: `augPdgMap_semiGlobal_radius`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for full details:
- Incorporates the repaired parameters from `Assumptions.lean` (`HasActiveLICQ`, `paramA1`,
  `theta1Tilde`, `rateC3`, `ValidDelta`, `ValidAlpha`), adds the standing nonemptiness hypothesis
  `(activeSet g x*).Nonempty` (needed for `κ > 0`), handles `(x₀, λ₀) = (x*, λ*)` cleanly,
  and applies `quLi_diag_gram_nonneg` (with `B_g^2` instead of `L_g^2`).
- `augPdgMap_semiGlobal_radius` proves per-radius stepsize existence (`∀ h > 0, ∃ α > 0, ...`)
  rather than fixed-`α` `IsSemiGlobalLinearStableOn` (Definition 1), reflecting Theorem 1's
  `d₀`-dependent stepsize bound in equation (13) (via `π*` and `theta1Tilde`).
-/

@[expose] public section

noncomputable section

open Filter Matrix Set
open scoped BigOperators Gradient InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2011_08569

section MainTheorem

variable {n m : ℕ}

/-- Under `HasActiveLICQ g x*`, `(activeSet g x*).Nonempty`, `HasQuadraticGradGrowth f x* μ`,
and `l`-smoothness of `f`, we automatically have `μ ≤ l` and `0 < l`. -/
private lemma mu_le_l_of_activeLICQ
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {μ l : ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hI : (activeSet g xStar).Nonempty) (hlicq : HasActiveLICQ g xStar)
    (hgrowth : HasQuadraticGradGrowth f xStar μ)
    (hfLip : TauCeti.HasLipschitzGrad l f (∇ f)) :
    μ ≤ l ∧ 0 < l := by
  have hn_nt : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    obtain ⟨i₀, hi₀⟩ := hI
    have hgrad_ne : ∇ (g i₀) xStar ≠ 0 :=
      hlicq.ne_zero (⟨i₀, hi₀⟩ : {i : Fin m // g i xStar = 0})
    exact ⟨⟨∇ (g i₀) xStar, 0, hgrad_ne⟩⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin n))
  have hvpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have h1 := hgrowth.2 (xStar + v)
  rw [add_sub_cancel_left] at h1
  have h2 := real_inner_le_norm (∇ f (xStar + v) - ∇ f xStar) v
  have h3 := hfLip.lipschitz (xStar + v) xStar
  rw [add_sub_cancel_left] at h3
  have hmul : ‖∇ f (xStar + v) - ∇ f xStar‖ * ‖v‖ ≤ l * ‖v‖ ^ 2 := by
    nlinarith only [h3, norm_nonneg v]
  have hml : μ * ‖v‖ ^ 2 ≤ l * ‖v‖ ^ 2 := h1.trans (h2.trans hmul)
  have hμl : μ ≤ l := le_of_mul_le_mul_right hml hvpos
  exact ⟨hμl, hgrowth.1.trans_le hμl⟩

private lemma paramA3_ge_lower {Bg l θ₁ κ ρ : ℝ} (hκ : 0 < κ) (hκBg : κ ≤ Bg ^ 2) (hρ : 0 < ρ) :
    Real.sqrt 2 * Bg ^ 2 ≤ 2 * Bg ^ 2 / (κ * ρ ^ 2) + κ * Bg ^ 2 * ρ ^ 2 / 4 ∧
      2 * l ^ 2 + 2 * θ₁ ^ 2 + Real.sqrt 2 * Bg ^ 2 ≤ paramA3 Bg l θ₁ κ ρ ∧
      4 * Bg ^ 2 * l / (κ * ρ) ≤ paramA3 Bg l θ₁ κ ρ := by
  have hsq1 : 0 ≤ (Real.sqrt 2 * Bg / (Real.sqrt κ * ρ) - Real.sqrt κ * Bg * ρ / 2) ^ 2 :=
    sq_nonneg _
  have hk_ne : Real.sqrt κ ≠ 0 := (Real.sqrt_pos.mpr hκ).ne'
  have hsqrt_k : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt hκ.le
  have hrho : Real.sqrt 2 * Bg ^ 2 ≤
      2 * Bg ^ 2 / (κ * ρ ^ 2) + κ * Bg ^ 2 * ρ ^ 2 / 4 := by
    have hid : (Real.sqrt 2 * Bg / (Real.sqrt κ * ρ) - Real.sqrt κ * Bg * ρ / 2) ^ 2 =
        2 * Bg ^ 2 / (κ * ρ ^ 2) + κ * Bg ^ 2 * ρ ^ 2 / 4 - Real.sqrt 2 * Bg ^ 2 := by
      have h1 : (Real.sqrt 2 * Bg / (Real.sqrt κ * ρ)) ^ 2 = 2 * Bg ^ 2 / (κ * ρ ^ 2) := by
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two, hsqrt_k]
      have h2 : (Real.sqrt κ * Bg * ρ / 2) ^ 2 = κ * Bg ^ 2 * ρ ^ 2 / 4 := by
        rw [div_pow, mul_pow, mul_pow, hsqrt_k]; ring
      have h3 : 2 * (Real.sqrt 2 * Bg / (Real.sqrt κ * ρ)) * (Real.sqrt κ * Bg * ρ / 2) =
          Real.sqrt 2 * Bg ^ 2 := by
        field_simp [hρ.ne', hk_ne]
      rw [sub_sq, h1, h2, h3]; ring
    linarith only [hid, hsq1]
  have hl2 : 2 * l ^ 2 ≤ 2 * Bg ^ 2 * l ^ 2 / κ := by
    rw [le_div_iff₀ hκ]; nlinarith only [sq_nonneg l, hκBg]
  have hth2 : 2 * θ₁ ^ 2 ≤ 2 * Bg ^ 2 * θ₁ ^ 2 / κ := by
    rw [le_div_iff₀ hκ]; nlinarith only [sq_nonneg θ₁, hκBg]
  have hlower : 2 * l ^ 2 + 2 * θ₁ ^ 2 + Real.sqrt 2 * Bg ^ 2 ≤ paramA3 Bg l θ₁ κ ρ := by
    rw [paramA3_def]; linarith only [hrho, hl2, hth2]
  have hlrho : 4 * Bg ^ 2 * l / (κ * ρ) ≤ paramA3 Bg l θ₁ κ ρ := by
    have hsq2 : 0 ≤
        (Real.sqrt 2 * Bg * l / Real.sqrt κ - Real.sqrt 2 * Bg / (Real.sqrt κ * ρ)) ^ 2 :=
      sq_nonneg _
    have hid2 : (Real.sqrt 2 * Bg * l / Real.sqrt κ -
          Real.sqrt 2 * Bg / (Real.sqrt κ * ρ)) ^ 2 =
        2 * Bg ^ 2 * l ^ 2 / κ + 2 * Bg ^ 2 / (κ * ρ ^ 2) - 4 * Bg ^ 2 * l / (κ * ρ) := by
      have h1 : (Real.sqrt 2 * Bg * l / Real.sqrt κ) ^ 2 = 2 * Bg ^ 2 * l ^ 2 / κ := by
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two, hsqrt_k]
      have h2 : (Real.sqrt 2 * Bg / (Real.sqrt κ * ρ)) ^ 2 = 2 * Bg ^ 2 / (κ * ρ ^ 2) := by
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two, hsqrt_k]
      have h3 : 2 * (Real.sqrt 2 * Bg * l / Real.sqrt κ) *
            (Real.sqrt 2 * Bg / (Real.sqrt κ * ρ)) = 4 * Bg ^ 2 * l / (κ * ρ) := by
        calc 2 * (Real.sqrt 2 * Bg * l / Real.sqrt κ) *
              (Real.sqrt 2 * Bg / (Real.sqrt κ * ρ))
            = 2 * (Real.sqrt 2 * Real.sqrt 2) * Bg ^ 2 * l /
                ((Real.sqrt κ * Real.sqrt κ) * ρ) := by ring
          _ = 2 * 2 * Bg ^ 2 * l / (κ * ρ) := by
              rw [Real.mul_self_sqrt zero_le_two, Real.mul_self_sqrt hκ.le]
          _ = 4 * Bg ^ 2 * l / (κ * ρ) := by ring
      rw [sub_sq, h1, h2, h3]; ring
    have hpos1 : 0 ≤ 2 * Bg ^ 2 * θ₁ ^ 2 / κ := by positivity
    have hpos2 : 0 ≤ κ * Bg ^ 2 * ρ ^ 2 / 4 := by positivity
    rw [paramA3_def]; linarith only [hsq2, hid2, hpos1, hpos2]
  exact ⟨hrho, hlower, hlrho⟩

private lemma delta_lt_rho_div_eight {μ l θ₁ Bg κ ρ piStar δ : ℝ}
    (hμ : 0 < μ) (hμl : μ ≤ l) (hBg : 0 < Bg) (hκ : 0 < κ) (hκBg : κ ≤ Bg ^ 2)
    (hρ : 0 < ρ) (hδ : ValidDelta μ l θ₁ Bg κ ρ piStar δ) :
    δ < ρ / 8 ∧ δ * Bg < 1 := by
  have hlpos : 0 < l := hμ.trans_le hμl
  have ha3_pos : 0 < paramA3 Bg l θ₁ κ ρ := paramA3_pos hBg hκ hρ
  have hδ_lt_a3 : δ * paramA3 Bg l θ₁ κ ρ < μ / 2 := by
    have h1 := (lt_div_iff₀ (mul_pos two_pos ha3_pos)).mp hδ.2.1
    linarith only [h1]
  have hlrho := (paramA3_ge_lower (l := l) (θ₁ := θ₁) hκ hκBg hρ).2.2
  have hδ_rho : δ < ρ / 8 := by
    have hmul : δ * (4 * Bg ^ 2 * l / (κ * ρ)) < μ / 2 :=
      (mul_le_mul_of_nonneg_left hlrho hδ.1.le).trans_lt hδ_lt_a3
    have hmul_eq : δ * (4 * Bg ^ 2 * l / (κ * ρ)) = (4 * Bg ^ 2 * l * δ) / (κ * ρ) := by ring
    rw [hmul_eq] at hmul
    have h1 : 4 * Bg ^ 2 * l * δ < μ / 2 * (κ * ρ) :=
      (div_lt_iff₀ (mul_pos hκ hρ)).mp hmul
    have h2 : μ / 2 * (κ * ρ) ≤ l / 2 * (κ * ρ) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hμl two_pos.le)
        (mul_nonneg hκ.le hρ.le)
    have h3 : 4 * κ * l * δ ≤ 4 * Bg ^ 2 * l * δ := by
      have hnn : 0 ≤ 4 * l * δ := mul_nonneg (mul_nonneg four_pos.le hlpos.le) hδ.1.le
      nlinarith only [hκBg, hnn]
    have h4 : 4 * l * κ * δ < 4 * l * κ * (ρ / 8) := by linarith only [h1, h2, h3]
    have hlk : 0 < 4 * l * κ := mul_pos (mul_pos four_pos hlpos) hκ
    exact lt_of_mul_lt_mul_left h4 hlk.le
  have hδBg : δ * Bg < 1 := by
    have h1 := mul_lt_mul_of_pos_right hδ.2.2.2 hBg
    rwa [inv_mul_cancel₀ hBg.ne'] at h1
  exact ⟨hδ_rho, hδBg⟩

private lemma young_mul_inv_le {a b c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    2 * (a * b) ≤ r ^ 2 / c * a ^ 2 + c / r ^ 2 * b ^ 2 := by
  have hsq : 0 ≤ (r / Real.sqrt c * a - Real.sqrt c / r * b) ^ 2 := sq_nonneg _
  have h1 : (r / Real.sqrt c * a) ^ 2 = r ^ 2 / c * a ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt hc.le]
  have h2 : (Real.sqrt c / r * b) ^ 2 = c / r ^ 2 * b ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt hc.le]
  have h3 : 2 * (r / Real.sqrt c * a) * (Real.sqrt c / r * b) = 2 * (a * b) := by
    have hne : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
    field_simp [hr.ne', hne]
  rw [sub_sq, h1, h2, h3] at hsq
  linarith only [hsq]

private lemma young_cross_signed {n m : ℕ} {J : Matrix (Fin m) (Fin n) ℝ} {Bg s c r : ℝ}
    (hJ : ‖J‖ ≤ Bg) (hc : 0 < c) (hr : 0 < r)
    (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    s * ⟪WithLp.toLp 2 (J *ᵥ u.ofLp), v⟫_ℝ ≤
      |s| / 2 * (r ^ 2 / c * (Bg ^ 2 * ‖u‖ ^ 2) + c / r ^ 2 * ‖v‖ ^ 2) := by
  have hJu : ‖(WithLp.toLp 2 (J *ᵥ u.ofLp) : EuclideanSpace ℝ (Fin m))‖ ≤ Bg * ‖u‖ :=
    (Matrix.l2_opNorm_mulVec J u).trans (mul_le_mul_of_nonneg_right hJ (norm_nonneg u))
  have hcs : |⟪WithLp.toLp 2 (J *ᵥ u.ofLp), v⟫_ℝ| ≤ Bg * ‖u‖ * ‖v‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hJu (norm_nonneg v))
  have h1 : s * ⟪WithLp.toLp 2 (J *ᵥ u.ofLp), v⟫_ℝ ≤ |s| * (Bg * ‖u‖ * ‖v‖) := by
    calc s * ⟪WithLp.toLp 2 (J *ᵥ u.ofLp), v⟫_ℝ
        ≤ |s * ⟪WithLp.toLp 2 (J *ᵥ u.ofLp), v⟫_ℝ| := le_abs_self _
      _ = |s| * |⟪WithLp.toLp 2 (J *ᵥ u.ofLp), v⟫_ℝ| := abs_mul _ _
      _ ≤ |s| * (Bg * ‖u‖ * ‖v‖) := mul_le_mul_of_nonneg_left hcs (abs_nonneg s)
  have hy := young_mul_inv_le (a := Bg * ‖u‖) (b := ‖v‖) hc hr
  have hy' : 2 * (Bg * ‖u‖ * ‖v‖) ≤ r ^ 2 / c * (Bg ^ 2 * ‖u‖ ^ 2) + c / r ^ 2 * ‖v‖ ^ 2 := by
    simpa only [mul_pow, mul_assoc] using hy
  have hmul := mul_le_mul_of_nonneg_left hy' (div_nonneg (abs_nonneg s) two_pos.le)
  linarith only [h1, hmul]

private lemma quad_step_primal_dual_xy {l θ₁ Bg ρ δ nx nl nf nUx nUl : ℝ}
    (hBg : 0 < Bg) (hl : 0 ≤ l) (hθ : 0 ≤ θ₁) (hρ : 0 < ρ)
    (hδ_pos : 0 ≤ δ) (hδ_rho : δ ≤ ρ / 8) (hδBg : δ * Bg ≤ 1)
    (hnx : 0 ≤ nx) (hnl : 0 ≤ nl) (hnf_nn : 0 ≤ nf) (hnUx_nn : 0 ≤ nUx) (hnUl : 0 ≤ nUl)
    (hnf : nf ≤ l * nx) (hnUx : nUx ≤ θ₁ * nx + Bg * nl)
    (hnUl_sq : nUl ^ 2 ≤ 2 * Bg ^ 2 * nx ^ 2 + 2 / ρ ^ 2 * nl ^ 2) :
    (nf + nUx) ^ 2 + nUl ^ 2 + 2 * δ * Bg * (nf + nUx) * nUl ≤
      (8 * l ^ 2 + 8 * θ₁ ^ 2 + 7 * Bg ^ 2) * nx ^ 2 +
        (paramB2 Bg ρ + 2 * paramA5 Bg ρ * δ) * nl ^ 2 := by
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by
    nlinarith only [Real.sq_sqrt (zero_le_two : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hnUl_lin : nUl ≤ Real.sqrt 2 * Bg * nx + Real.sqrt 2 / ρ * nl := by
    have hsq : nUl ^ 2 ≤ (Real.sqrt 2 * Bg * nx + Real.sqrt 2 / ρ * nl) ^ 2 := by
      have hid : (Real.sqrt 2 * Bg * nx) ^ 2 + (Real.sqrt 2 / ρ * nl) ^ 2 =
          2 * Bg ^ 2 * nx ^ 2 + 2 / ρ ^ 2 * nl ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, div_pow, Real.sq_sqrt zero_le_two]
      have hcross : 0 ≤ 2 * (Real.sqrt 2 * Bg * nx) * (Real.sqrt 2 / ρ * nl) := by
        have : 0 ≤ Real.sqrt 2 / ρ := div_nonneg (Real.sqrt_nonneg 2) hρ.le
        positivity
      rw [add_sq]
      linarith only [hnUl_sq, hid, hcross]
    exact (sq_le_sq₀ hnUl (by positivity)).mp hsq
  set L := l + θ₁
  have hL_nn : 0 ≤ L := add_nonneg hl hθ
  have hnfUx : nf + nUx ≤ L * nx + Bg * nl := by dsimp [L]; linarith only [hnf, hnUx]
  have hsq1 : (nf + nUx) ^ 2 ≤ (L * nx + Bg * nl) ^ 2 :=
    pow_le_pow_left₀ (add_nonneg hnf_nn hnUx_nn) hnfUx 2
  have hcross_prod : (nf + nUx) * nUl ≤
      (L * nx + Bg * nl) * (Real.sqrt 2 * Bg * nx + Real.sqrt 2 / ρ * nl) :=
    mul_le_mul hnfUx hnUl_lin hnUl (by positivity)
  have hcross_term : 2 * δ * Bg * (nf + nUx) * nUl ≤
      2 * δ * Bg * (L * nx + Bg * nl) * (Real.sqrt 2 * Bg * nx + Real.sqrt 2 / ρ * nl) := by
    have h2dB : 0 ≤ 2 * δ * Bg := mul_nonneg (mul_nonneg two_pos.le hδ_pos) hBg.le
    calc 2 * δ * Bg * (nf + nUx) * nUl = (2 * δ * Bg) * ((nf + nUx) * nUl) := by ring
      _ ≤ (2 * δ * Bg) * ((L * nx + Bg * nl) * (Real.sqrt 2 * Bg * nx + Real.sqrt 2 / ρ * nl)) :=
          mul_le_mul_of_nonneg_left hcross_prod h2dB
      _ = _ := by ring
  have hprod_expand : 2 * δ * Bg * (L * nx + Bg * nl) *
        (Real.sqrt 2 * Bg * nx + Real.sqrt 2 / ρ * nl) =
      2 * Real.sqrt 2 * δ * Bg ^ 2 * L * nx ^ 2 +
      (2 * Real.sqrt 2 * δ * Bg / ρ * L + 2 * Real.sqrt 2 * δ * Bg ^ 3) * (nx * nl) +
      2 * Real.sqrt 2 * δ * Bg ^ 2 / ρ * nl ^ 2 := by
    field_simp [hρ.ne']; ring
  have hlam_cross_bound : 2 * Real.sqrt 2 * δ * Bg ^ 2 / ρ * nl ^ 2 ≤ 1 / 2 * Bg ^ 2 * nl ^ 2 := by
    have h1 : 2 * Real.sqrt 2 * δ / ρ ≤ 1 / 2 := by
      rw [div_le_iff₀ hρ]; nlinarith only [hsqrt2_lt, hδ_pos, hδ_rho, hρ]
    have h2 : 2 * Real.sqrt 2 * δ * Bg ^ 2 / ρ = (2 * Real.sqrt 2 * δ / ρ) * Bg ^ 2 := by ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (sq_nonneg Bg)) (sq_nonneg nl)
  have hterm_nx_nl : 2 * Real.sqrt 2 * δ * Bg / ρ * L + 2 * Real.sqrt 2 * δ * Bg ^ 3 ≤
      Bg * (3 / 8 * L + 3 * Bg) := by
    have hA : 2 * Real.sqrt 2 * δ / ρ ≤ 3 / 8 := by
      rw [div_le_iff₀ hρ]; nlinarith only [hsqrt2_lt, hδ_pos, hδ_rho, hρ]
    have hA' : 2 * Real.sqrt 2 * δ * Bg / ρ * L ≤ 3 / 8 * L * Bg := by
      have hmul := mul_le_mul_of_nonneg_right hA (mul_nonneg hBg.le hL_nn)
      have heq1 : 2 * Real.sqrt 2 * δ / ρ * (Bg * L) = 2 * Real.sqrt 2 * δ * Bg / ρ * L := by
        ring
      linarith only [hmul, heq1]
    have hB : 2 * Real.sqrt 2 * δ * Bg ^ 3 ≤ 3 * Bg ^ 2 := by
      have h3 : 2 * Real.sqrt 2 * (δ * Bg) ≤ 3 := by
        nlinarith only [hsqrt2_lt, Real.sqrt_nonneg 2, hδ_pos, hBg, hδBg]
      have hmul := mul_le_mul_of_nonneg_right h3 (sq_nonneg Bg)
      linarith only [hmul]
    linarith only [hA', hB]
  have hterm_nx2 : 2 * Real.sqrt 2 * δ * Bg ^ 2 * L * nx ^ 2 ≤
      (L ^ 2 + 9 / 4 * Bg ^ 2) * nx ^ 2 := by
    have h3 : 2 * Real.sqrt 2 * (δ * Bg) ≤ 3 := by
      nlinarith only [hsqrt2_lt, Real.sqrt_nonneg 2, hδ_pos, hBg, hδBg]
    have h1 : 2 * Real.sqrt 2 * δ * Bg ^ 2 * L ≤ 3 * Bg * L := by
      have hmul := mul_le_mul_of_nonneg_right h3 (mul_nonneg hBg.le hL_nn)
      linarith only [hmul]
    have h2 : 3 * Bg * L ≤ L ^ 2 + 9 / 4 * Bg ^ 2 := by
      nlinarith only [sq_nonneg (L - 3 / 2 * Bg)]
    exact mul_le_mul_of_nonneg_right (h1.trans h2) (sq_nonneg nx)
  have hcomb_nx_nl : Bg * (19 / 8 * L + 3 * Bg) * (nx * nl) ≤
      5 / 2 * Bg ^ 2 * nl ^ 2 + 1 / 10 * (19 / 8 * L + 3 * Bg) ^ 2 * nx ^ 2 := by
    nlinarith only [sq_nonneg (5 * Bg * nl - (19 / 8 * L + 3 * Bg) * nx)]
  have hpoly_x : L ^ 2 + 2 * Bg ^ 2 + (L ^ 2 + 9 / 4 * Bg ^ 2) +
        1 / 10 * (19 / 8 * L + 3 * Bg) ^ 2 ≤ 8 * l ^ 2 + 8 * θ₁ ^ 2 + 7 * Bg ^ 2 := by
    have hL2 : L ^ 2 ≤ 2 * l ^ 2 + 2 * θ₁ ^ 2 := by
      dsimp [L]; nlinarith only [sq_nonneg (l - θ₁)]
    have hsq_mix : (19 / 8 * L + 3 * Bg) ^ 2 ≤ 2 * (19 / 8 * L) ^ 2 + 2 * (3 * Bg) ^ 2 := by
      nlinarith only [sq_nonneg (19 / 8 * L - 3 * Bg)]
    linarith only [hL2, hsq_mix, sq_nonneg l, sq_nonneg θ₁, sq_nonneg Bg]
  have hb2a5 : 4 * Bg ^ 2 + 2 / ρ ^ 2 ≤ paramB2 Bg ρ + 2 * paramA5 Bg ρ * δ := by
    rw [paramB2_def, paramA2_def, paramA5_def]
    have hpa5 : 0 ≤ 2 * (Bg ^ 2 + 2 / ρ ^ 2) * δ := by positivity
    linarith only [hpa5]
  have hcross_mul : (2 * Real.sqrt 2 * δ * Bg / ρ * L + 2 * Real.sqrt 2 * δ * Bg ^ 3) * (nx * nl) ≤
      Bg * (3 / 8 * L + 3 * Bg) * (nx * nl) :=
    mul_le_mul_of_nonneg_right hterm_nx_nl (mul_nonneg hnx hnl)
  have hcomb_all : (nf + nUx) ^ 2 + nUl ^ 2 + 2 * δ * Bg * (nf + nUx) * nUl ≤
      (L ^ 2 + 2 * Bg ^ 2 + (L ^ 2 + 9 / 4 * Bg ^ 2) +
        1 / 10 * (19 / 8 * L + 3 * Bg) ^ 2) * nx ^ 2 +
      (4 * Bg ^ 2 + 2 / ρ ^ 2) * nl ^ 2 := by
    linarith only [hsq1, hnUl_sq, hcross_term, hprod_expand, hlam_cross_bound,
      hcross_mul, hterm_nx2, hcomb_nx_nl]
  have hx_fin : (L ^ 2 + 2 * Bg ^ 2 + (L ^ 2 + 9 / 4 * Bg ^ 2) +
        1 / 10 * (19 / 8 * L + 3 * Bg) ^ 2) * nx ^ 2 ≤
      (8 * l ^ 2 + 8 * θ₁ ^ 2 + 7 * Bg ^ 2) * nx ^ 2 :=
    mul_le_mul_of_nonneg_right hpoly_x (sq_nonneg nx)
  have hl_fin : (4 * Bg ^ 2 + 2 / ρ ^ 2) * nl ^ 2 ≤
      (paramB2 Bg ρ + 2 * paramA5 Bg ρ * δ) * nl ^ 2 :=
    mul_le_mul_of_nonneg_right hb2a5 (sq_nonneg nl)
  linarith only [hcomb_all, hx_fin, hl_fin]

private lemma quad_alpha_sq_primal_dual_bound
    {μ l θ₁ Bg κ ρ piStar δ α γ : ℝ} (hμ : 0 < μ) (hμl : μ ≤ l) (hBg : 0 < Bg)
    (hκ : 0 < κ) (hκBg : κ ≤ Bg ^ 2) (hρ : 0 < ρ) (hθ : 0 ≤ θ₁)
    (hδ : ValidDelta μ l θ₁ Bg κ ρ piStar δ) (hα : ValidAlpha μ l θ₁ Bg κ ρ piStar δ α)
    (hγc2 : γ ≤ rateC2 Bg κ ρ δ α)
    {nx nl nf nUx nUl : ℝ}
    (hnx : 0 ≤ nx) (hnl : 0 ≤ nl) (hnf_nn : 0 ≤ nf) (hnUx_nn : 0 ≤ nUx)
    (hnf : nf ≤ l * nx) (hnUx : nUx ≤ θ₁ * nx + Bg * nl)
    (hnUl_sq : nUl ^ 2 ≤ 2 * Bg ^ 2 * nx ^ 2 + 2 / ρ ^ 2 * nl ^ 2) (hnUl : 0 ≤ nUl) :
    α ^ 2 * ((nf + nUx) ^ 2 + nUl ^ 2 + 2 * δ * Bg * (nf + nUx) * nUl) ≤
      (2 * μ * α - 2 * paramA3 Bg l θ₁ κ ρ * δ * α - 2 * γ) * nx ^ 2 +
        (paramB2 Bg ρ + 2 * paramA5 Bg ρ * δ) * α ^ 2 * nl ^ 2 := by
  have hlpos : 0 < l := hμ.trans_le hμl
  have ha3_pos : 0 < paramA3 Bg l θ₁ κ ρ := paramA3_pos hBg hκ hρ
  obtain ⟨hδ_rho, hδBg⟩ := delta_lt_rho_div_eight hμ hμl hBg hκ hκBg hρ hδ
  obtain ⟨ha3_rho, ha3_lower, _⟩ := paramA3_ge_lower (l := l) (θ₁ := θ₁) hκ hκBg hρ
  have hquad_step := quad_step_primal_dual_xy hBg hlpos.le hθ hρ hδ.1.le hδ_rho.le hδBg.le
    hnx hnl hnf_nn hnUx_nn hnUl hnf hnUx hnUl_sq
  have hδ_lt_a3 : paramA3 Bg l θ₁ κ ρ * δ < μ / 2 := by
    have h1 := (lt_div_iff₀ (mul_pos two_pos ha3_pos)).mp hδ.2.1
    linarith only [h1]
  have hκ_a3 : κ ≤ paramA3 Bg l θ₁ κ ρ / Real.sqrt 2 := by
    have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    rw [le_div_iff₀ hsqrt2_pos]
    have h1 : Real.sqrt 2 * κ ≤ Real.sqrt 2 * Bg ^ 2 :=
      mul_le_mul_of_nonneg_left hκBg hsqrt2_pos.le
    have hpos1 : 0 ≤ 2 * Bg ^ 2 * l ^ 2 / κ := by positivity
    have hpos2 : 0 ≤ 2 * Bg ^ 2 * θ₁ ^ 2 / κ := by positivity
    rw [paramA3_def]; linarith only [h1, ha3_rho, hpos1, hpos2]
  have hκδ_mu : κ * δ < μ / (2 * Real.sqrt 2) := by
    have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    have hmul : κ * δ ≤ (paramA3 Bg l θ₁ κ ρ / Real.sqrt 2) * δ :=
      mul_le_mul_of_nonneg_right hκ_a3 hδ.1.le
    have hmul' : (paramA3 Bg l θ₁ κ ρ / Real.sqrt 2) * δ =
        (paramA3 Bg l θ₁ κ ρ * δ) / Real.sqrt 2 := by ring
    have hdiv : (paramA3 Bg l θ₁ κ ρ * δ) / Real.sqrt 2 < (μ / 2) / Real.sqrt 2 :=
      div_lt_div_of_pos_right hδ_lt_a3 hsqrt2_pos
    calc κ * δ ≤ (paramA3 Bg l θ₁ κ ρ / Real.sqrt 2) * δ := hmul
      _ = (paramA3 Bg l θ₁ κ ρ * δ) / Real.sqrt 2 := hmul'
      _ < (μ / 2) / Real.sqrt 2 := hdiv
      _ = μ / (2 * Real.sqrt 2) := by ring
  have hγ_le_κδ : 2 * γ ≤ κ * δ * α / 2 := by
    rw [rateC2_def] at hγc2
    have hb2p := paramB2_pos hBg hρ
    have ha5p := paramA5_pos hBg hρ
    have hα2 : 0 ≤ paramB2 Bg ρ * α ^ 2 / 2 + paramA5 Bg ρ * δ * α ^ 2 := by
      have : 0 ≤ δ := hδ.1.le
      positivity
    linarith only [hγc2, hα2]
  have hbudget_x : 1 / 2 * μ * α ≤ 2 * μ * α - 2 * paramA3 Bg l θ₁ κ ρ * δ * α - 2 * γ := by
    have hsqrt2_ge : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have h1 : 2 * paramA3 Bg l θ₁ κ ρ * δ * α ≤ μ * α := by nlinarith only [hδ_lt_a3, hα.1]
    have h2 : κ * δ * α ≤ μ * α := by
      have hdiv : μ / (2 * Real.sqrt 2) ≤ μ / 2 :=
        div_le_div_of_nonneg_left hμ.le two_pos (by linarith only [hsqrt2_ge])
      have hκδ_le : κ * δ ≤ μ := by linarith only [hκδ_mu, hdiv, hμ]
      exact mul_le_mul_of_nonneg_right hκδ_le hα.1.le
    linarith only [h1, h2, hγ_le_κδ]
  have hα_lt_κδ : α < κ * δ / (8 * Bg ^ 2) := by
    have hb2_ge : 4 * Bg ^ 2 ≤ paramB2 Bg ρ := by
      rw [paramB2_def, paramA2_def]; linarith only [show 0 < 2 / ρ ^ 2 by positivity]
    have ha5p := paramA5_pos hBg hρ
    have hden : 8 * Bg ^ 2 < 2 * paramB2 Bg ρ + 4 * paramA5 Bg ρ * δ := by
      nlinarith only [hb2_ge, ha5p, hδ.1]
    have hquot : κ * δ / (2 * paramB2 Bg ρ + 4 * paramA5 Bg ρ * δ) ≤ κ * δ / (8 * Bg ^ 2) :=
      div_le_div_of_nonneg_left (mul_nonneg hκ.le hδ.1.le) (by positivity) hden.le
    exact hα.2.2.2.2.1.trans_le hquot
  have hα_a3 : α * (16 * (Bg ^ 2 / κ) * paramA3 Bg l θ₁ κ ρ) < μ := by
    have h1 : α * (8 * Bg ^ 2) < κ * δ := (lt_div_iff₀ (by positivity)).mp hα_lt_κδ
    have hmul : α * (8 * Bg ^ 2) * paramA3 Bg l θ₁ κ ρ < κ * δ * paramA3 Bg l θ₁ κ ρ :=
      mul_lt_mul_of_pos_right h1 ha3_pos
    have hmul2 : κ * (δ * paramA3 Bg l θ₁ κ ρ) < κ * (μ / 2) :=
      mul_lt_mul_of_pos_left (by linarith only [hδ_lt_a3]) hκ
    have hcomb : α * (8 * Bg ^ 2) * paramA3 Bg l θ₁ κ ρ < κ * (μ / 2) := by
      linarith only [hmul, hmul2]
    have heq : α * (16 * (Bg ^ 2 / κ) * paramA3 Bg l θ₁ κ ρ) =
        2 / κ * (α * (8 * Bg ^ 2) * paramA3 Bg l θ₁ κ ρ) := by field_simp [hκ.ne']; ring
    rw [heq]
    have hres := mul_lt_mul_of_pos_left hcomb (by positivity : 0 < 2 / κ)
    have hrhs : 2 / κ * (κ * (μ / 2)) = μ := by field_simp [hκ.ne']
    linarith only [hres, hrhs]
  have hcoef_x_le : 8 * l ^ 2 + 8 * θ₁ ^ 2 + 7 * Bg ^ 2 ≤
      8 * (Bg ^ 2 / κ) * paramA3 Bg l θ₁ κ ρ := by
    have hBgκ : 1 ≤ Bg ^ 2 / κ := (one_le_div hκ).mpr hκBg
    have hsqrt2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have h1 : 8 * l ^ 2 + 8 * θ₁ ^ 2 + 7 * Bg ^ 2 ≤
        8 * (2 * l ^ 2 + 2 * θ₁ ^ 2 + Real.sqrt 2 * Bg ^ 2) := by
      nlinarith only [sq_nonneg l, sq_nonneg θ₁, sq_nonneg Bg, hsqrt2_ge1]
    have h2 : 8 * (2 * l ^ 2 + 2 * θ₁ ^ 2 + Real.sqrt 2 * Bg ^ 2) ≤
        8 * paramA3 Bg l θ₁ κ ρ := by linarith only [ha3_lower]
    have h3 : 8 * paramA3 Bg l θ₁ κ ρ ≤ 8 * (Bg ^ 2 / κ) * paramA3 Bg l θ₁ κ ρ := by
      have hmul := mul_le_mul_of_nonneg_right hBgκ ha3_pos.le
      linarith only [hmul]
    exact h1.trans (h2.trans h3)
  have hα_x : α ^ 2 * (8 * l ^ 2 + 8 * θ₁ ^ 2 + 7 * Bg ^ 2) ≤
      2 * μ * α - 2 * paramA3 Bg l θ₁ κ ρ * δ * α - 2 * γ := by
    have h1 : α * (8 * l ^ 2 + 8 * θ₁ ^ 2 + 7 * Bg ^ 2) ≤
        α * (8 * (Bg ^ 2 / κ) * paramA3 Bg l θ₁ κ ρ) :=
      mul_le_mul_of_nonneg_left hcoef_x_le hα.1.le
    have h2 : α * (8 * (Bg ^ 2 / κ) * paramA3 Bg l θ₁ κ ρ) ≤ 1 / 2 * μ := by
      linarith only [hα_a3]
    have h3 : α ^ 2 * (8 * l ^ 2 + 8 * θ₁ ^ 2 + 7 * Bg ^ 2) ≤ 1 / 2 * μ * α := by
      have hmul := mul_le_mul_of_nonneg_left (h1.trans h2) hα.1.le
      linarith only [hmul]
    exact h3.trans hbudget_x
  have hstep1 := mul_le_mul_of_nonneg_left hquad_step (sq_nonneg α)
  have hnx_mul : α ^ 2 * ((8 * l ^ 2 + 8 * θ₁ ^ 2 + 7 * Bg ^ 2) * nx ^ 2) ≤
      (2 * μ * α - 2 * paramA3 Bg l θ₁ κ ρ * δ * α - 2 * γ) * nx ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hα_x (sq_nonneg nx)
    linarith only [hmul]
  have hrew1 : α ^ 2 * ((8 * l ^ 2 + 8 * θ₁ ^ 2 + 7 * Bg ^ 2) * nx ^ 2 +
        (paramB2 Bg ρ + 2 * paramA5 Bg ρ * δ) * nl ^ 2) =
      α ^ 2 * ((8 * l ^ 2 + 8 * θ₁ ^ 2 + 7 * Bg ^ 2) * nx ^ 2) +
        (paramB2 Bg ρ + 2 * paramA5 Bg ρ * δ) * α ^ 2 * nl ^ 2 := by ring
  linarith only [hstep1, hrew1, hnx_mul]

private lemma dual_quadratic_step_nonpos
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {ρ Bg κ piStar δ α γ : ℝ}
    (hBg : 0 < Bg) (hκ : 0 < κ) (hρ : 0 < ρ) (hpi : piStar < 1)
    {xStar : EuclideanSpace ℝ (Fin n)} (hI : (activeSet g xStar).Nonempty)
    (hJ : ‖jacobianMat g xStar‖ ≤ Bg)
    (hκ_eq : kappaParam g xStar = κ)
    {lam lamStar : EuclideanSpace ℝ (Fin m)}
    (hδ : 0 < δ)
    (hδ_pi : δ < (1 - piStar) / (2 * ρ * (κ + 8 * Bg ^ 2 + Bg ^ 2 * (1 - piStar))))
    (hγc2 : γ ≤ rateC2 Bg κ ρ δ α) (hγc3 : γ ≤ rateC3 Bg κ ρ piStar δ α)
    (hα : 0 < α)
    (hxi_mem : ∀ i : Fin m, xiLamCoord g ρ xStar lam lamStar i ∈ Set.Icc (0 : ℝ) 1)
    (htilde_le_xi : ∀ i : Fin m, i ∉ activeSet g xStar →
      tildeXiCoord g ρ xStar lam i ≤ xiLamCoord g ρ xStar lam lamStar i)
    (htilde_le_pi : ∀ i : Fin m, i ∉ activeSet g xStar →
      tildeXiCoord g ρ xStar lam i ≤ piStar)
    (htilde_act : ∀ i : Fin m, i ∈ activeSet g xStar → tildeXiCoord g ρ xStar lam i = 1)
    (hxi_act : ∀ i : Fin m, i ∈ activeSet g xStar → xiLamCoord g ρ xStar lam lamStar i = 1) :
    (2 * γ + δ * α * κ + paramB2 Bg ρ * α ^ 2 + 2 * paramA5 Bg ρ * δ * α ^ 2) *
        ‖lam - lamStar‖ ^ 2 +
      α / ρ * ∑ i : Fin m, (tildeXiCoord g ρ xStar lam i - 1) * (lam i - lamStar i) ^ 2 -
      2 * α * δ * ⟪WithLp.toLp 2 (jacobianMat g xStar *ᵥ
        (WithLp.toLp 2 ((jacobianMat g xStar)ᵀ *ᵥ
          (fun i ↦ xiLamCoord g ρ xStar lam lamStar i * (lam i - lamStar i)))).ofLp),
        lam - lamStar⟫_ℝ ≤ 0 := by
  classical
  set J := jacobianMat g xStar
  set w := lam - lamStar
  set ξ := xiLamCoord g ρ xStar lam lamStar
  set tξ := tildeXiCoord g ρ xStar lam
  let wI : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 (fun i ↦ if i ∈ activeSet g xStar then w i else 0)
  let wIc : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 (fun i ↦ if i ∈ activeSet g xStar then 0 else w i)
  have hw_split : w = wI + wIc := by
    ext i; simp only [wI, wIc, WithLp.ofLp_add, Pi.add_apply]; split_ifs <;> simp
  have hw_sq : ‖w‖ ^ 2 = ‖wI‖ ^ 2 + ‖wIc‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [wI, wIc, Real.norm_eq_abs, sq_abs]
    split_ifs <;> ring
  let pI : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Jᵀ *ᵥ wI.ofLp)
  let pIc : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Jᵀ *ᵥ wIc.ofLp)
  let qIc : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Jᵀ *ᵥ (fun i ↦ ξ i * wIc i))
  have hcross_eq : ⟪WithLp.toLp 2 (J *ᵥ (WithLp.toLp 2 (Jᵀ *ᵥ
        (fun i ↦ ξ i * w i))).ofLp), w⟫_ℝ =
      ‖pI‖ ^ 2 + ⟪pI, pIc + qIc⟫_ℝ + ⟪qIc, pIc⟫_ℝ := by
    have hξw : (fun i ↦ ξ i * w i) = wI.ofLp + (fun i ↦ ξ i * wIc i) := by
      ext i; simp only [Pi.add_apply, wI, wIc]
      by_cases hi : i ∈ activeSet g xStar <;> simp [hi, hxi_act]
    have hL : WithLp.toLp 2 (Jᵀ *ᵥ (fun i ↦ ξ i * w i)) = pI + qIc := by
      ext j
      change (Jᵀ *ᵥ (fun i ↦ ξ i * w i)) j = (Jᵀ *ᵥ wI.ofLp) j + (Jᵀ *ᵥ (fun i ↦ ξ i * wIc i)) j
      rw [hξw, mulVec_add, Pi.add_apply]
    have hR : WithLp.toLp 2 (Jᵀ *ᵥ w.ofLp) = pI + pIc := by
      ext j
      change (Jᵀ *ᵥ w.ofLp) j = (Jᵀ *ᵥ wI.ofLp) j + (Jᵀ *ᵥ wIc.ofLp) j
      have hw_of : w.ofLp = wI.ofLp + wIc.ofLp := congrArg WithLp.ofLp hw_split
      rw [hw_of, mulVec_add, Pi.add_apply]
    have hdot : ⟪WithLp.toLp 2 (J *ᵥ (WithLp.toLp 2 (Jᵀ *ᵥ (fun i ↦ ξ i * w i))).ofLp), w⟫_ℝ =
        ⟪pI + qIc, pI + pIc⟫_ℝ := by
      have hleft : (WithLp.toLp 2 (Jᵀ *ᵥ (fun i ↦ ξ i * w i))).ofLp =
          Jᵀ *ᵥ (fun i ↦ ξ i * w i) := rfl
      rw [hleft, ← hL, ← hR, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      rw [dotProduct_comm _ (J *ᵥ (Jᵀ *ᵥ (fun i ↦ ξ i * w i))),
        dotProduct_comm (Jᵀ *ᵥ w.ofLp) (Jᵀ *ᵥ (fun i ↦ ξ i * w i))]
      have heq1 : (Jᵀ *ᵥ (fun i ↦ ξ i * w i)) ⬝ᵥ (Jᵀ *ᵥ w.ofLp) =
          (J *ᵥ (Jᵀ *ᵥ (fun i ↦ ξ i * w i))) ⬝ᵥ w.ofLp := by
        rw [dotProduct_mulVec, ← mulVec_transpose Jᵀ, transpose_transpose]
      exact heq1.symm
    rw [hdot, inner_add_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
      inner_add_right, real_inner_comm qIc pI]
    ring
  have hpI_lb : κ * ‖wI‖ ^ 2 ≤ ‖pI‖ ^ 2 := by
    let wI_sub : {i : Fin m // g i xStar = 0} → ℝ := fun i ↦ w i.1
    have hsub_eq : (activeJacobianMat g xStar)ᵀ *ᵥ wI_sub = Jᵀ *ᵥ wI.ofLp := by
      ext j
      simp only [mulVec, transpose_apply, activeJacobianMat_apply, jacobianMat_apply, dotProduct,
        J, wI, wI_sub]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m ↦ g i xStar = 0)]
      have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬g i xStar = 0),
          (∇ (g i) xStar) j * (if i ∈ activeSet g xStar then w i else 0) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hnot : i ∉ activeSet g xStar := (Finset.mem_filter.mp hi).2
          simp [hnot]
      have hact_sum : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g i xStar = 0),
          (∇ (g i) xStar) j * (if i ∈ activeSet g xStar then w i else 0) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g i xStar = 0), (∇ (g i) xStar) j * w i :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hact : i ∈ activeSet g xStar := (Finset.mem_filter.mp hi).2
          simp [hact]
      rw [hzero, add_zero, hact_sum]
      exact (Finset.sum_subtype (Finset.univ.filter (fun i : Fin m ↦ g i xStar = 0))
        (p := fun i : Fin m ↦ g i xStar = 0) (fun _ ↦ by simp)
        (fun i ↦ (∇ (g i) xStar) j * w i)).symm
    have hw_sub_dot : wI_sub ⬝ᵥ wI_sub = ‖wI‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [dotProduct, wI, wI_sub, Real.norm_eq_abs, sq_abs]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m ↦ g i xStar = 0)]
      have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬g i xStar = 0),
          (if i ∈ activeSet g xStar then w i else 0) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hnot : i ∉ activeSet g xStar := (Finset.mem_filter.mp hi).2
          simp [hnot]
      have hact_sum : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g i xStar = 0),
          (if i ∈ activeSet g xStar then w i else 0) ^ 2 =
          ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g i xStar = 0), w i * w i :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hact : i ∈ activeSet g xStar := (Finset.mem_filter.mp hi).2
          simp [hact, sq]
      rw [hzero, add_zero, hact_sum]
      exact (Finset.sum_subtype (Finset.univ.filter (fun i : Fin m ↦ g i xStar = 0))
        (p := fun i : Fin m ↦ g i xStar = 0) (fun _ ↦ by simp)
        (fun i ↦ w i * w i)).symm
    have hpI_dot : ‖pI‖ ^ 2 =
        wI_sub ⬝ᵥ ((activeJacobianMat g xStar * (activeJacobianMat g xStar)ᵀ) *ᵥ wI_sub) := by
      rw [EuclideanSpace.norm_sq_eq]
      have h1 : ∑ j : Fin n, ‖pI j‖ ^ 2 = (Jᵀ *ᵥ wI.ofLp) ⬝ᵥ (Jᵀ *ᵥ wI.ofLp) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [pI, Real.norm_eq_abs, sq]
      rw [h1, ← hsub_eq, ← mulVec_mulVec, dotProduct_mulVec,
        ← mulVec_transpose (activeJacobianMat g xStar)ᵀ, transpose_transpose, dotProduct_comm]
    obtain ⟨i₀, hi₀⟩ := hI
    let _ : Nonempty {i : Fin m // g i xStar = 0} := ⟨⟨i₀, hi₀⟩⟩
    have hmin := (isHermitian_activeGram g xStar).minEigenvalue_mul_dotProduct_le wI_sub
    rw [← @kappaParam_eq_minEigenvalue n m g xStar ⟨⟨i₀, hi₀⟩⟩, hκ_eq, hw_sub_dot,
      ← hpI_dot] at hmin
    exact hmin
  have hcomplete : -(1 / 2 : ℝ) * ‖pI‖ ^ 2 - 2 * ⟪pI, pIc + qIc⟫_ℝ ≤ 2 * ‖pIc + qIc‖ ^ 2 := by
    have hexp : 0 ≤ ‖(1 / Real.sqrt 2 : ℝ) • pI + (Real.sqrt 2 : ℝ) • (pIc + qIc)‖ ^ 2 :=
      sq_nonneg _
    rw [norm_add_sq_real, norm_smul, norm_smul,
      Real.norm_of_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg 2)),
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), real_inner_smul_left, real_inner_smul_right,
      mul_pow, div_pow, mul_pow, one_pow, Real.sq_sqrt zero_le_two] at hexp
    have hmul1 : 2 * ((1 / Real.sqrt 2) * (Real.sqrt 2 * ⟪pI, pIc + qIc⟫_ℝ)) =
        2 * ⟪pI, pIc + qIc⟫_ℝ := by
      have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      field_simp [hne]
    linarith only [hexp, hmul1]
  have hpq_ub : ‖pIc + qIc‖ ^ 2 ≤ 4 * Bg ^ 2 * ‖wIc‖ ^ 2 := by
    let vIc : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i ↦ (1 + ξ i) * wIc i)
    have hpq_eq : pIc + qIc = WithLp.toLp 2 (Jᵀ *ᵥ vIc.ofLp) := by
      ext j
      change (Jᵀ *ᵥ wIc.ofLp) j + (Jᵀ *ᵥ (fun i ↦ ξ i * wIc i)) j = (Jᵀ *ᵥ vIc.ofLp) j
      have hadd : (Jᵀ *ᵥ (wIc.ofLp + fun i ↦ ξ i * wIc i)) j = (Jᵀ *ᵥ vIc.ofLp) j := by
        congr 2; ext i; simp only [Pi.add_apply, vIc]; ring
      simpa only [mulVec_add, Pi.add_apply] using hadd
    have hT : ‖Jᵀ‖ ≤ Bg := by
      have hnorm_t : ‖Jᵀ‖ = ‖J‖ := by
        rw [← conjTranspose_eq_transpose_of_trivial]; exact Matrix.l2_opNorm_conjTranspose J
      rwa [hnorm_t]
    have hmv : ‖pIc + qIc‖ ≤ Bg * ‖vIc‖ := by
      rw [hpq_eq]
      exact (Matrix.l2_opNorm_mulVec Jᵀ vIc).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
    have hv_sq : ‖vIc‖ ^ 2 ≤ 4 * ‖wIc‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hxi := hxi_mem i
      have hcoef : (1 + ξ i) ^ 2 ≤ 4 := by nlinarith only [hxi.1, hxi.2]
      simp only [vIc, Real.norm_eq_abs, mul_pow, sq_abs]
      exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
    have hsq := pow_le_pow_left₀ (norm_nonneg (pIc + qIc)) hmv 2
    rw [mul_pow] at hsq
    have hfin := hsq.trans (mul_le_mul_of_nonneg_left hv_sq (sq_nonneg Bg))
    linarith only [hfin]
  have hquLi : -2 * ⟪qIc, pIc⟫_ℝ ≤ Bg ^ 2 * ∑ i : Fin m, (1 - tξ i) * w i ^ 2 := by
    let d : Fin m → ℝ := fun i ↦ if i ∈ activeSet g xStar then 0 else ξ i
    have hd : ∀ i, d i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
      dsimp [d]; split_ifs
      · exact ⟨le_rfl, zero_le_one⟩
      · exact hxi_mem i
    have hq := quLi_diag_gram_nonneg J hJ d hd wIc
    have hdot_eq : ∑ i : Fin m, d i * wIc i * ((J * Jᵀ) *ᵥ wIc.ofLp) i = ⟪qIc, pIc⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      have h1 : (fun i ↦ d i * wIc i) = (fun i ↦ ξ i * wIc i) := by
        ext i; dsimp [d, wIc]; split_ifs <;> simp
      have h2 : (fun i ↦ d i * wIc i) ⬝ᵥ ((J * Jᵀ) *ᵥ wIc.ofLp) =
          (Jᵀ *ᵥ (fun i ↦ ξ i * wIc i)) ⬝ᵥ (Jᵀ *ᵥ wIc.ofLp) := by
        rw [h1, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose J (fun i ↦ ξ i * wIc i)]
      exact h2
    have hsum_le : ∑ i : Fin m, (1 - d i) * wIc i ^ 2 ≤ ∑ i : Fin m, (1 - tξ i) * w i ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hi : i ∈ activeSet g xStar
      · simp [d, wIc, hi, htilde_act i hi]
      · simp only [d, wIc, hi, ↓reduceIte]
        have hle := htilde_le_xi i hi
        nlinarith only [hle, sq_nonneg (w i)]
    have hBg_le := mul_le_mul_of_nonneg_left hsum_le (sq_nonneg Bg)
    linarith only [hq, hdot_eq, hBg_le]
  have h1pi : 0 < 1 - piStar := sub_pos.mpr hpi
  have hδρBg : 0 ≤ 1 / ρ - δ * Bg ^ 2 := by
    have hden : 0 < 2 * ρ * (κ + 8 * Bg ^ 2 + Bg ^ 2 * (1 - piStar)) := by positivity
    have hlt := (lt_div_iff₀ hden).mp hδ_pi
    have h2 : δ * (2 * ρ * Bg ^ 2 * (1 - piStar)) < 1 - piStar := by
      have hpos : 0 < δ * (2 * ρ * (κ + 8 * Bg ^ 2)) := by positivity
      linarith only [hlt, hpos]
    have h3 : δ * ρ * Bg ^ 2 < 1 / 2 := by
      have hmul : 2 * (1 - piStar) * (δ * ρ * Bg ^ 2) < 2 * (1 - piStar) * (1 / 2) := by
        linarith only [h2]
      exact lt_of_mul_lt_mul_left hmul (by positivity)
    have h4 : δ * Bg ^ 2 < 1 / ρ := by rw [lt_div_iff₀ hρ]; linarith only [h3]
    linarith only [h4]
  have hsum_tilde_lb : (1 - piStar) * ‖wIc‖ ^ 2 ≤ ∑ i : Fin m, (1 - tξ i) * w i ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : i ∈ activeSet g xStar
    · simp [wIc, hi, htilde_act i hi]
    · simp only [wIc, hi, ↓reduceIte, Real.norm_eq_abs, sq_abs]
      have hle := htilde_le_pi i hi
      nlinarith only [hle, sq_nonneg (w i)]
  have hcomb_tilde : α / ρ * ∑ i : Fin m, (tξ i - 1) * w i ^ 2 +
        α * δ * Bg ^ 2 * ∑ i : Fin m, (1 - tξ i) * w i ^ 2 ≤
      -(α * (1 / ρ - δ * Bg ^ 2) * (1 - piStar)) * ‖wIc‖ ^ 2 := by
    have hrew : α / ρ * ∑ i : Fin m, (tξ i - 1) * w i ^ 2 +
          α * δ * Bg ^ 2 * ∑ i : Fin m, (1 - tξ i) * w i ^ 2 =
        -(α * (1 / ρ - δ * Bg ^ 2)) * ∑ i : Fin m, (1 - tξ i) * w i ^ 2 := by
      have hneg : ∑ i : Fin m, (tξ i - 1) * w i ^ 2 = -∑ i : Fin m, (1 - tξ i) * w i ^ 2 := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hneg]; ring
    rw [hrew]
    have hmul := mul_le_mul_of_nonneg_left hsum_tilde_lb (mul_nonneg hα.le hδρBg)
    linarith only [hmul]
  have hαδ_nn : 0 ≤ α * δ := mul_nonneg hα.le hδ.le
  have h_cross_bound : -2 * α * δ * (‖pI‖ ^ 2 + ⟪pI, pIc + qIc⟫_ℝ + ⟪qIc, pIc⟫_ℝ) ≤
      -(3 / 2) * α * δ * κ * ‖wI‖ ^ 2 + 8 * α * δ * Bg ^ 2 * ‖wIc‖ ^ 2 +
        α * δ * Bg ^ 2 * ∑ i : Fin m, (1 - tξ i) * w i ^ 2 := by
    have h1 : -(3 / 2 : ℝ) * α * δ * ‖pI‖ ^ 2 ≤ -(3 / 2) * α * δ * κ * ‖wI‖ ^ 2 := by
      have h32 : (0 : ℝ) ≤ 3 / 2 := by norm_num
      have hmul := mul_le_mul_of_nonneg_left hpI_lb (mul_nonneg h32 hαδ_nn)
      linarith only [hmul]
    have h2 : α * δ * (-(1 / 2) * ‖pI‖ ^ 2 - 2 * ⟪pI, pIc + qIc⟫_ℝ) ≤
        8 * α * δ * Bg ^ 2 * ‖wIc‖ ^ 2 := by
      have hmul1 := mul_le_mul_of_nonneg_left hcomplete hαδ_nn
      have hmul2 := mul_le_mul_of_nonneg_left hpq_ub (mul_nonneg two_pos.le hαδ_nn)
      linarith only [hmul1, hmul2]
    have h3 : α * δ * (-2 * ⟪qIc, pIc⟫_ℝ) ≤
        α * δ * Bg ^ 2 * ∑ i : Fin m, (1 - tξ i) * w i ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hquLi hαδ_nn
      linarith only [hmul]
    linarith only [h1, h2, h3]
  have hrate2 : (2 * γ + δ * α * κ + paramB2 Bg ρ * α ^ 2 + 2 * paramA5 Bg ρ * δ * α ^ 2) -
      3 / 2 * α * δ * κ ≤ 0 := by
    rw [rateC2_def] at hγc2; linarith only [hγc2]
  have hrate3 : (2 * γ + δ * α * κ + paramB2 Bg ρ * α ^ 2 + 2 * paramA5 Bg ρ * δ * α ^ 2) +
      8 * α * δ * Bg ^ 2 - α * (1 / ρ - δ * Bg ^ 2) * (1 - piStar) ≤ 0 := by
    rw [rateC3_def] at hγc3
    have hid1 : 2 * (α / (2 * ρ) * (1 - piStar)) = α / ρ * (1 - piStar) := by
      field_simp [hρ.ne']
    have hid2 : α * (1 / ρ - δ * Bg ^ 2) * (1 - piStar) =
        α / ρ * (1 - piStar) - α * δ * Bg ^ 2 * (1 - piStar) := by ring
    linarith only [hγc3, hid1, hid2]
  have hI_le : ((2 * γ + δ * α * κ + paramB2 Bg ρ * α ^ 2 + 2 * paramA5 Bg ρ * δ * α ^ 2) -
      3 / 2 * α * δ * κ) * ‖wI‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hrate2 (sq_nonneg _)
  have hIc_le : ((2 * γ + δ * α * κ + paramB2 Bg ρ * α ^ 2 + 2 * paramA5 Bg ρ * δ * α ^ 2) +
      8 * α * δ * Bg ^ 2 - α * (1 / ρ - δ * Bg ^ 2) * (1 - piStar)) * ‖wIc‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hrate3 (sq_nonneg _)
  change (2 * γ + δ * α * κ + paramB2 Bg ρ * α ^ 2 + 2 * paramA5 Bg ρ * δ * α ^ 2) *
      ‖w‖ ^ 2 +
    α / ρ * ∑ i : Fin m, (tξ i - 1) * w i ^ 2 -
    2 * α * δ * ⟪WithLp.toLp 2 (J *ᵥ (WithLp.toLp 2 (Jᵀ *ᵥ (fun i ↦ ξ i * w i))).ofLp), w⟫_ℝ ≤ 0
  rw [hcross_eq, hw_sq]
  have hfinal_ident : α * (1 / ρ - δ * Bg ^ 2) * (1 - piStar) =
      α / ρ * (1 - piStar) - α * δ * Bg ^ 2 * (1 - piStar) := by ring
  linarith only [h_cross_bound, hcomb_tilde, hI_le, hIc_le, hfinal_ident]

/-- **One-step Lyapunov contraction** (cf. equations (45), (47), (51)):
when `(x, lam)` has `lam ≥ 0` and `‖lam - lam*‖ ≤ √C * d₀`, one step
`(x', lam') = augPdgStep ... (x, lam)` under `ValidDelta`, `ValidAlpha`, and
`0 ≤ γ ≤ min c₁ (min c₂ c₃)` satisfies `V_δ(x', lam') ≤ (1 - γ) * V_δ(x, lam)`. -/
theorem lyapunovVal_succ_le
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {ρ μ l : ℝ} {LgVec BgVec : Fin m → ℝ}
    (hρ : 0 < ρ)
    (hfLip : TauCeti.HasLipschitzGrad l f (∇ f))
    {x xStar : EuclideanSpace ℝ (Fin n)} {lam lamStar : EuclideanSpace ℝ (Fin m)}
    (hgrowth : HasQuadraticGradGrowth f xStar μ)
    (hgConv : ∀ i : Fin m, ConvexOn ℝ univ (g i))
    (hgLip : ∀ i : Fin m, TauCeti.HasLipschitzGrad (LgVec i) (g i) (∇ (g i)))
    (hgBound : ∀ i : Fin m, ∀ z : EuclideanSpace ℝ (Fin n), ‖∇ (g i) z‖ ≤ BgVec i)
    (hkkt : IsKKT f g xStar lamStar)
    (hI : (activeSet g xStar).Nonempty)
    (hlicq : HasActiveLICQ g xStar)
    (hlam : ∀ i : Fin m, 0 ≤ lam i)
    {d₀ δ α γ : ℝ}
    (hlam_bound : ‖lam - lamStar‖ ≤ Real.sqrt (condQDelta (jacobianMat g xStar) δ) * d₀)
    (hδ : ValidDelta μ l (theta1Tilde ρ (bgParam BgVec) (lgParam LgVec) ‖lamStar‖
        (condQDelta (jacobianMat g xStar) δ) d₀)
      (bgParam BgVec) (kappaParam g xStar) ρ
      (piStarVal g xStar ρ (condQDelta (jacobianMat g xStar) δ) d₀) δ)
    (hα : ValidAlpha μ l (theta1Tilde ρ (bgParam BgVec) (lgParam LgVec) ‖lamStar‖
        (condQDelta (jacobianMat g xStar) δ) d₀)
      (bgParam BgVec) (kappaParam g xStar) ρ
      (piStarVal g xStar ρ (condQDelta (jacobianMat g xStar) δ) d₀) δ α)
    (hγ_nn : 0 ≤ γ)
    (hγ_le : γ ≤ min
      (rateC1 μ l (theta1Tilde ρ (bgParam BgVec) (lgParam LgVec) ‖lamStar‖
          (condQDelta (jacobianMat g xStar) δ) d₀)
        (bgParam BgVec) (kappaParam g xStar) ρ δ α)
      (min
        (rateC2 (bgParam BgVec) (kappaParam g xStar) ρ δ α)
        (rateC3 (bgParam BgVec) (kappaParam g xStar) ρ
          (piStarVal g xStar ρ (condQDelta (jacobianMat g xStar) δ) d₀) δ α))) :
    lyapunovVal (jacobianMat g xStar) δ
        (augPdgStep f g ρ α (x, lam)).1 xStar
        (augPdgStep f g ρ α (x, lam)).2 lamStar ≤
      (1 - γ) * lyapunovVal (jacobianMat g xStar) δ x xStar lam lamStar := by
  set J := jacobianMat g xStar
  set Bg := bgParam BgVec
  set Lg := lgParam LgVec
  set κ := kappaParam g xStar
  set C := condQDelta J δ
  set piStar := piStarVal g xStar ρ C d₀
  set θ₁ := theta1Tilde ρ Bg Lg ‖lamStar‖ C d₀
  have hfDiff : ∀ z, DifferentiableAt ℝ f z := fun z ↦ (hfLip.hasFDerivAt z).differentiableAt
  have hgDiff : ∀ i : Fin m, ∀ z, DifferentiableAt ℝ (g i) z := fun i z ↦
    ((hgLip i).hasFDerivAt z).differentiableAt
  have hκ_pos : 0 < κ := kappaParam_pos hI hlicq
  have hκBg : κ ≤ Bg ^ 2 := kappaParam_le_bgParam_sq hI (fun i ↦ hgBound i xStar)
  have hBg_pos : 0 < Bg :=
    lt_of_le_of_ne (bgParam_nonneg BgVec) fun h ↦ by
      have h0 : Bg ^ 2 = 0 := by rw [← h]; norm_num
      linarith only [hκ_pos, hκBg, h0]
  have hJ : ‖J‖ ≤ Bg := l2_opNorm_jacobianMat_le fun i ↦ hgBound i xStar
  have ⟨hμl, hl_pos⟩ := mu_le_l_of_activeLICQ hI hlicq hgrowth hfLip
  obtain ⟨_, hδBg⟩ := delta_lt_rho_div_eight hgrowth.1 hμl hBg_pos hκ_pos hκBg hρ hδ
  have hC_pos : 0 < C := by
    have hδBg_abs : |δ| * Bg < 1 := by rwa [abs_of_pos hδ.1]
    exact lt_of_lt_of_le zero_lt_one (one_le_condQDelta hJ hδBg_abs)
  have hd₀_nn : 0 ≤ d₀ := by
    have h0 : 0 ≤ Real.sqrt C * d₀ := (norm_nonneg _).trans hlam_bound
    exact (mul_nonneg_iff_of_pos_left (Real.sqrt_pos.mpr hC_pos)).mp h0
  have hpi_or_lam : piStar < 1 ∨ lam = lamStar := by
    by_cases hd₀ : 0 < d₀
    · exact Or.inl (piStarVal_lt_one hkkt.1 hρ hC_pos hd₀)
    · have hd₀_zero : d₀ = 0 := le_antisymm (not_lt.mp hd₀) hd₀_nn
      rw [hd₀_zero, mul_zero] at hlam_bound
      exact Or.inr (sub_eq_zero.mp (norm_le_zero_iff.mp hlam_bound))
  have hθ_nn : 0 ≤ θ₁ := by
    dsimp only [θ₁]
    rw [theta1Tilde_def]
    have hcd : 0 ≤ Real.sqrt C * d₀ := (norm_nonneg _).trans hlam_bound
    have hlg := lgParam_nonneg LgVec
    have hbg := bgParam_nonneg BgVec
    have hlam_nn : 0 ≤ ‖lamStar‖ := norm_nonneg _
    have hsum_nn : 0 ≤ ‖lamStar‖ + Real.sqrt C * d₀ := add_nonneg hlam_nn hcd
    exact add_nonneg (mul_nonneg hρ.le (sq_nonneg _)) (mul_nonneg hlg hsum_nn)
  let dx := x - xStar
  let dl := lam - lamStar
  let df := ∇ f x - ∇ f xStar
  let dUx := ∇ (fun y ↦ augPenalty g ρ y lam) x - ∇ (fun y ↦ augPenalty g ρ y lamStar) xStar
  let dUxSame := ∇ (fun y ↦ augPenalty g ρ y lam) x - ∇ (fun y ↦ augPenalty g ρ y lam) xStar
  let dUxDual := ∇ (fun y ↦ augPenalty g ρ y lam) xStar -
    ∇ (fun y ↦ augPenalty g ρ y lamStar) xStar
  let dUl := ∇ (fun l ↦ augPenalty g ρ x l) lam - ∇ (fun l ↦ augPenalty g ρ xStar l) lamStar
  have hdUx_split : dUx = dUxSame + dUxDual := by dsimp [dUx, dUxSame, dUxDual]; abel
  have hstep_x : (augPdgStep f g ρ α (x, lam)).1 - xStar = dx - α • (df + dUx) := by
    rw [augPdgStep_fst]
    have hgrad_x : ∑ i : Fin m, max (ρ * g i x + lam i) 0 • ∇ (g i) x =
        ∇ (fun y ↦ augPenalty g ρ y lam) x :=
      (gradient_augPenalty_primal hρ lam fun i ↦ hgDiff i x).symm
    have hgrad_star : ∇ f xStar + ∇ (fun y ↦ augPenalty g ρ y lamStar) xStar = 0 := by
      rw [gradient_augPenalty_primal hρ lamStar fun i ↦ hgDiff i xStar]
      have hfix := (isFixedPoint_augPdgStep_iff_isKKT f g hρ hα.1 xStar lamStar).mpr hkkt
      have hfst := congrArg Prod.fst hfix
      rw [augPdgStep_fst] at hfst
      exact (smul_eq_zero.mp (sub_eq_self.mp hfst)).resolve_left hα.1.ne'
    rw [hgrad_x]
    dsimp [dx, df, dUx]
    calc x - α • (∇ f x + ∇ (fun y ↦ augPenalty g ρ y lam) x) - xStar
        = (x - xStar) - α • ((∇ f x + ∇ (fun y ↦ augPenalty g ρ y lam) x) -
            (∇ f xStar + ∇ (fun y ↦ augPenalty g ρ y lamStar) xStar)) := by
          rw [hgrad_star, sub_zero]; abel
      _ = (x - xStar) - α • ((∇ f x - ∇ f xStar) +
            (∇ (fun y ↦ augPenalty g ρ y lam) x - ∇ (fun y ↦ augPenalty g ρ y lamStar) xStar)) := by
          congr 2; abel
  have hdUl_eq : dUl = ∇ (fun l ↦ augPenalty g ρ x l) lam := by
    change ∇ (fun l ↦ augPenalty g ρ x l) lam - ∇ (fun l ↦ augPenalty g ρ xStar l) lamStar =
      ∇ (fun l ↦ augPenalty g ρ x l) lam
    rw [gradient_augPenalty_dual_eq_zero_of_isKKT hρ hkkt, sub_zero]
  have hstep_lam : (augPdgStep f g ρ α (x, lam)).2 - lamStar = dl + α • dUl := by
    rw [augPdgStep_snd, ← gradient_augPenalty_dual g hρ x lam, ← hdUl_eq]
    dsimp [dl]; abel
  have hx_exp : ‖(augPdgStep f g ρ α (x, lam)).1 - xStar‖ ^ 2 =
      ‖dx‖ ^ 2 - 2 * α * ⟪df + dUx, dx⟫_ℝ + α ^ 2 * ‖df + dUx‖ ^ 2 := by
    rw [hstep_x, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hα.1.le,
      real_inner_smul_right, real_inner_comm, mul_pow]
    ring
  have hlam_exp : ‖(augPdgStep f g ρ α (x, lam)).2 - lamStar‖ ^ 2 =
      ‖dl‖ ^ 2 + 2 * α * ⟪dUl, dl⟫_ℝ + α ^ 2 * ‖dUl‖ ^ 2 := by
    rw [hstep_lam, norm_add_sq_real, norm_smul, Real.norm_of_nonneg hα.1.le,
      real_inner_smul_right, real_inner_comm, mul_pow]
    ring
  have hgrowth_x : μ * ‖dx‖ ^ 2 ≤ ⟪df, dx⟫_ℝ := hgrowth.2 x
  have hconv_Ux1 : -⟪∇ (fun y ↦ augPenalty g ρ y lam) x, dx⟫_ℝ ≤
      augPenalty g ρ xStar lam - augPenalty g ρ x lam := by
    have h := augPenalty_sub_le_inner_primal hρ hgConv hgDiff lam xStar x
    have hneg : xStar - x = -dx := by dsimp [dx]; abel
    rw [hneg, inner_neg_right] at h
    linarith only [h]
  have hconv_Ux2 : ⟪∇ (fun y ↦ augPenalty g ρ y lamStar) xStar, dx⟫_ℝ ≤
      augPenalty g ρ x lamStar - augPenalty g ρ xStar lamStar :=
    augPenalty_sub_le_inner_primal hρ hgConv hgDiff lamStar x xStar
  have hconc_Ul : ⟪dUl, dl⟫_ℝ ≤ augPenalty g ρ x lam - augPenalty g ρ x lamStar := by
    rw [hdUl_eq]
    exact inner_dual_le_augPenalty_sub g hρ x lam lamStar
  have hU_diff : augPenalty g ρ xStar lam - augPenalty g ρ xStar lamStar =
      1 / (2 * ρ) * ∑ i : Fin m, (tildeXiCoord g ρ xStar lam i - 1) * dl i ^ 2 :=
    augPenalty_dual_diff_eq hρ hkkt hlam
  have hprimal_dual_lin : -2 * α * ⟪df + dUx, dx⟫_ℝ + 2 * α * ⟪dUl, dl⟫_ℝ ≤
      -2 * μ * α * ‖dx‖ ^ 2 +
        α / ρ * ∑ i : Fin m, (tildeXiCoord g ρ xStar lam i - 1) * dl i ^ 2 := by
    have hinner : ⟪df + dUx, dx⟫_ℝ = ⟪df, dx⟫_ℝ +
        ⟪∇ (fun y ↦ augPenalty g ρ y lam) x, dx⟫_ℝ -
        ⟪∇ (fun y ↦ augPenalty g ρ y lamStar) xStar, dx⟫_ℝ := by
      dsimp only [df, dUx]
      rw [inner_add_left, inner_sub_left, inner_sub_left]
      ring
    have h1 : -⟪df + dUx, dx⟫_ℝ + ⟪dUl, dl⟫_ℝ ≤
        -μ * ‖dx‖ ^ 2 + (augPenalty g ρ xStar lam - augPenalty g ρ xStar lamStar) := by
      linarith only [hinner, hgrowth_x, hconv_Ux1, hconv_Ux2, hconc_Ul]
    have hmul := mul_le_mul_of_nonneg_left h1 (mul_nonneg two_pos.le hα.1.le)
    rw [hU_diff] at hmul
    have hrhs : 2 * α * (-μ * ‖dx‖ ^ 2 + 1 / (2 * ρ) *
          ∑ i : Fin m, (tildeXiCoord g ρ xStar lam i - 1) * dl i ^ 2) =
        -2 * μ * α * ‖dx‖ ^ 2 +
          α / ρ * ∑ i : Fin m, (tildeXiCoord g ρ xStar lam i - 1) * dl i ^ 2 := by
      field_simp [hρ.ne']
    linarith only [hmul, hrhs]
  let Jv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) :=
    fun v ↦ WithLp.toLp 2 (J *ᵥ v.ofLp)
  have hJv_sub : ∀ u v, Jv (u - v) = Jv u - Jv v := fun u v ↦ by
    ext i; dsimp [Jv]; simp [mulVec_sub]
  have hJv_add : ∀ u v, Jv (u + v) = Jv u + Jv v := fun u v ↦ by
    ext i; dsimp [Jv]; simp [mulVec_add]
  have hJv_smul : ∀ (r : ℝ) u, Jv (r • u) = r • Jv u := fun r u ↦ by
    ext i; dsimp [Jv]; simp [mulVec_smul]
  have hJv_norm : ∀ u, ‖Jv u‖ ≤ Bg * ‖u‖ := fun u ↦
    (Matrix.l2_opNorm_mulVec J u).trans (mul_le_mul_of_nonneg_right hJ (norm_nonneg _))
  have hcross_exp : 2 * δ * ⟪Jv ((augPdgStep f g ρ α (x, lam)).1 - xStar),
        (augPdgStep f g ρ α (x, lam)).2 - lamStar⟫_ℝ =
      2 * δ * ⟪Jv dx, dl⟫_ℝ - 2 * α * δ * ⟪Jv df, dl⟫_ℝ -
      2 * α * δ * ⟪Jv dUxSame, dl⟫_ℝ - 2 * α * δ * ⟪Jv dUxDual, dl⟫_ℝ +
      2 * α * δ * ⟪Jv dx, dUl⟫_ℝ - 2 * α ^ 2 * δ * ⟪Jv (df + dUx), dUl⟫_ℝ := by
    rw [hstep_x, hstep_lam, hJv_sub, hJv_smul]
    simp only [inner_sub_left, inner_add_right, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial]
    have hsplit_J : Jv (df + dUx) = Jv df + Jv dUxSame + Jv dUxDual := by
      rw [hdUx_split, hJv_add, hJv_add, add_assoc]
    have hinner1 : ⟪Jv (df + dUx), dl⟫_ℝ = ⟪Jv df, dl⟫_ℝ + ⟪Jv dUxSame, dl⟫_ℝ +
        ⟪Jv dUxDual, dl⟫_ℝ := by
      rw [hsplit_J, inner_add_left, inner_add_left]
    rw [hinner1]; ring
  have hnf_le : ‖df‖ ≤ l * ‖dx‖ := hfLip.lipschitz x xStar
  have hnUxSame_le : ‖dUxSame‖ ≤ θ₁ * ‖dx‖ :=
    norm_augPenalty_grad_primal_same_dual_le hρ hgLip hgBound hkkt.1 hlam hlam_bound
  have hnUx_le : ‖dUx‖ ≤ θ₁ * ‖dx‖ + Bg * ‖dl‖ := by
    have h0 := norm_augPenalty_grad_primal_sub_le hρ hgLip hgBound hkkt (x := x) (lam := lam)
    have hle : ρ * Bg ^ 2 + Lg * ‖lamStar‖ ≤ θ₁ := by
      dsimp only [θ₁]
      rw [theta1Tilde_def]
      have h1 : 0 ≤ Lg * (Real.sqrt C * d₀) :=
        mul_nonneg (lgParam_nonneg LgVec) ((norm_nonneg _).trans hlam_bound)
      linarith only [h1]
    have hmul := mul_le_mul_of_nonneg_right hle (norm_nonneg dx)
    exact h0.trans (by linarith only [hmul])
  have hnUl_sq : ‖dUl‖ ^ 2 ≤ 2 * Bg ^ 2 * ‖dx‖ ^ 2 + 2 / ρ ^ 2 * ‖dl‖ ^ 2 :=
    norm_augPenalty_grad_dual_sq_le hρ hgDiff hgBound x xStar lam lamStar
  have hαδ_nn : 0 ≤ α * δ := mul_nonneg hα.1.le hδ.1.le
  have hY1 : -2 * α * δ * ⟪Jv df, dl⟫_ℝ ≤
      4 * Bg ^ 2 * l ^ 2 / κ * δ * α * ‖dx‖ ^ 2 + κ / 4 * δ * α * ‖dl‖ ^ 2 := by
    have hy := young_cross_signed (s := -2 * α * δ) (c := κ) (r := (2 : ℝ)) hJ hκ_pos
      zero_lt_two df dl
    rw [abs_of_nonpos (by nlinarith only [hαδ_nn])] at hy
    have h3 : ‖df‖ ^ 2 ≤ l ^ 2 * ‖dx‖ ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hnf_le 2
    have h4 : α * δ * (4 / κ * (Bg ^ 2 * ‖df‖ ^ 2) + κ / 4 * ‖dl‖ ^ 2) ≤
        4 * Bg ^ 2 * l ^ 2 / κ * δ * α * ‖dx‖ ^ 2 + κ / 4 * δ * α * ‖dl‖ ^ 2 := by
      have hc_nn : 0 ≤ α * δ * (4 / κ) * Bg ^ 2 :=
        mul_nonneg (mul_nonneg hαδ_nn (div_nonneg four_pos.le hκ_pos.le)) (sq_nonneg Bg)
      have hmul := mul_le_mul_of_nonneg_left h3 hc_nn
      have heq1 : α * δ * (4 / κ * (Bg ^ 2 * ‖df‖ ^ 2)) =
          α * δ * (4 / κ) * Bg ^ 2 * ‖df‖ ^ 2 := by ring
      have heq2 : α * δ * (4 / κ) * Bg ^ 2 * (l ^ 2 * ‖dx‖ ^ 2) =
          4 * Bg ^ 2 * l ^ 2 / κ * δ * α * ‖dx‖ ^ 2 := by ring
      have heq3 : α * δ * (4 / κ * (Bg ^ 2 * ‖df‖ ^ 2) + κ / 4 * ‖dl‖ ^ 2) =
          α * δ * (4 / κ * (Bg ^ 2 * ‖df‖ ^ 2)) + κ / 4 * δ * α * ‖dl‖ ^ 2 := by ring
      linarith only [hmul, heq1, heq2, heq3]
    linarith only [hy, h4]
  have hY2 : -2 * α * δ * ⟪Jv dUxSame, dl⟫_ℝ ≤
      4 * Bg ^ 2 * θ₁ ^ 2 / κ * δ * α * ‖dx‖ ^ 2 + κ / 4 * δ * α * ‖dl‖ ^ 2 := by
    have hy := young_cross_signed (s := -2 * α * δ) (c := κ) (r := (2 : ℝ)) hJ hκ_pos
      zero_lt_two dUxSame dl
    rw [abs_of_nonpos (by nlinarith only [hαδ_nn])] at hy
    have h3 : ‖dUxSame‖ ^ 2 ≤ θ₁ ^ 2 * ‖dx‖ ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hnUxSame_le 2
    have h4 : α * δ * (4 / κ * (Bg ^ 2 * ‖dUxSame‖ ^ 2) + κ / 4 * ‖dl‖ ^ 2) ≤
        4 * Bg ^ 2 * θ₁ ^ 2 / κ * δ * α * ‖dx‖ ^ 2 + κ / 4 * δ * α * ‖dl‖ ^ 2 := by
      have hc_nn : 0 ≤ α * δ * (4 / κ) * Bg ^ 2 :=
        mul_nonneg (mul_nonneg hαδ_nn (div_nonneg four_pos.le hκ_pos.le)) (sq_nonneg Bg)
      have hmul := mul_le_mul_of_nonneg_left h3 hc_nn
      have heq1 : α * δ * (4 / κ * (Bg ^ 2 * ‖dUxSame‖ ^ 2)) =
          α * δ * (4 / κ) * Bg ^ 2 * ‖dUxSame‖ ^ 2 := by ring
      have heq2 : α * δ * (4 / κ) * Bg ^ 2 * (θ₁ ^ 2 * ‖dx‖ ^ 2) =
          4 * Bg ^ 2 * θ₁ ^ 2 / κ * δ * α * ‖dx‖ ^ 2 := by ring
      have heq3 : α * δ * (4 / κ * (Bg ^ 2 * ‖dUxSame‖ ^ 2) + κ / 4 * ‖dl‖ ^ 2) =
          α * δ * (4 / κ * (Bg ^ 2 * ‖dUxSame‖ ^ 2)) + κ / 4 * δ * α * ‖dl‖ ^ 2 := by ring
      linarith only [hmul, heq1, heq2, heq3]
    linarith only [hy, h4]
  have hY3 : 2 * α * δ * ⟪Jv dx, dUl⟫_ℝ ≤
      (4 * Bg ^ 2 / (κ * ρ ^ 2) + κ * Bg ^ 2 * ρ ^ 2 / 2) * δ * α * ‖dx‖ ^ 2 +
        κ / 2 * δ * α * ‖dl‖ ^ 2 := by
    have hκρ2_pos : 0 < κ * ρ ^ 2 := mul_pos hκ_pos (sq_pos_of_pos hρ)
    have hy := young_cross_signed (s := 2 * α * δ) (c := κ * ρ ^ 2) (r := (2 : ℝ)) hJ
      hκρ2_pos zero_lt_two dx dUl
    rw [abs_of_nonneg (by nlinarith only [hαδ_nn] : 0 ≤ 2 * α * δ)] at hy
    have hc_nn : 0 ≤ α * δ * (κ * ρ ^ 2 / 4) :=
      mul_nonneg hαδ_nn (div_nonneg hκρ2_pos.le four_pos.le)
    have hmul := mul_le_mul_of_nonneg_left hnUl_sq hc_nn
    have heq1 : α * δ * (κ * ρ ^ 2 / 4) * (2 * Bg ^ 2 * ‖dx‖ ^ 2 + 2 / ρ ^ 2 * ‖dl‖ ^ 2) =
        κ * Bg ^ 2 * ρ ^ 2 / 2 * δ * α * ‖dx‖ ^ 2 + κ / 2 * δ * α * ‖dl‖ ^ 2 := by
      field_simp [hρ.ne']; ring
    have heq2 : α * δ * ((2 : ℝ) ^ 2 / (κ * ρ ^ 2) * (Bg ^ 2 * ‖dx‖ ^ 2) +
          κ * ρ ^ 2 / (2 : ℝ) ^ 2 * ‖dUl‖ ^ 2) =
        4 * Bg ^ 2 / (κ * ρ ^ 2) * δ * α * ‖dx‖ ^ 2 +
          α * δ * (κ * ρ ^ 2 / 4) * ‖dUl‖ ^ 2 := by
      ring
    linarith only [hy, hmul, heq1, heq2]
  have hα2_terms : α ^ 2 * ‖df + dUx‖ ^ 2 + α ^ 2 * ‖dUl‖ ^ 2 -
        2 * α ^ 2 * δ * ⟪Jv (df + dUx), dUl⟫_ℝ ≤
      (2 * μ * α - 2 * paramA3 Bg l θ₁ κ ρ * δ * α - 2 * γ) * ‖dx‖ ^ 2 +
        (paramB2 Bg ρ + 2 * paramA5 Bg ρ * δ) * α ^ 2 * ‖dl‖ ^ 2 := by
    have hnorm_sum : ‖df + dUx‖ ^ 2 ≤ (‖df‖ + ‖dUx‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    have hcross_uv : -⟪Jv (df + dUx), dUl⟫_ℝ ≤ Bg * (‖df‖ + ‖dUx‖) * ‖dUl‖ := by
      have h1 := (neg_le_abs _).trans (abs_real_inner_le_norm (Jv (df + dUx)) dUl)
      have h2 : ‖Jv (df + dUx)‖ ≤ Bg * (‖df‖ + ‖dUx‖) :=
        (hJv_norm (df + dUx)).trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) hBg_pos.le)
      have h3 := mul_le_mul_of_nonneg_right h2 (norm_nonneg dUl)
      linarith only [h1, h3]
    have hcomb_l : α ^ 2 * ‖df + dUx‖ ^ 2 + α ^ 2 * ‖dUl‖ ^ 2 -
          2 * α ^ 2 * δ * ⟪Jv (df + dUx), dUl⟫_ℝ ≤
        α ^ 2 * ((‖df‖ + ‖dUx‖) ^ 2 + ‖dUl‖ ^ 2 + 2 * δ * Bg * (‖df‖ + ‖dUx‖) * ‖dUl‖) := by
      have hα2δ : 0 ≤ 2 * α ^ 2 * δ := mul_nonneg (mul_nonneg two_pos.le (sq_nonneg α)) hδ.1.le
      have hmul1 := mul_le_mul_of_nonneg_left hnorm_sum (sq_nonneg α)
      have hmul2 := mul_le_mul_of_nonneg_left hcross_uv hα2δ
      linarith only [hmul1, hmul2]
    have hq := quad_alpha_sq_primal_dual_bound hgrowth.1 hμl hBg_pos hκ_pos hκBg hρ hθ_nn
      hδ hα ((min_le_right _ _).trans (min_le_left _ _) |>.trans' hγ_le)
      (norm_nonneg dx) (norm_nonneg dl) (norm_nonneg df) (norm_nonneg dUx)
      hnf_le hnUx_le hnUl_sq (norm_nonneg dUl)
    exact hcomb_l.trans hq
  have hγV : γ * lyapunovVal J δ x xStar lam lamStar ≤
      2 * γ * ‖dx‖ ^ 2 + 2 * γ * ‖dl‖ ^ 2 := by
    rw [lyapunovVal_def]
    have hcs : |2 * δ * ⟪Jv dx, dl⟫_ℝ| ≤ ‖dx‖ ^ 2 + ‖dl‖ ^ 2 := by
      have h1 : |⟪Jv dx, dl⟫_ℝ| ≤ Bg * ‖dx‖ * ‖dl‖ :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hJv_norm dx) (norm_nonneg _))
      have h2 : 2 * δ * |⟪Jv dx, dl⟫_ℝ| ≤ 2 * (δ * Bg) * (‖dx‖ * ‖dl‖) := by
        have hmul := mul_le_mul_of_nonneg_left h1 (mul_nonneg two_pos.le hδ.1.le)
        linarith only [hmul]
      have h3 : 2 * (δ * Bg) * (‖dx‖ * ‖dl‖) ≤ 2 * (‖dx‖ * ‖dl‖) := by
        have hmul := mul_le_mul_of_nonneg_right hδBg.le
          (mul_nonneg (norm_nonneg dx) (norm_nonneg dl))
        linarith only [hmul]
      have h4 : 2 * (‖dx‖ * ‖dl‖) ≤ ‖dx‖ ^ 2 + ‖dl‖ ^ 2 := by
        nlinarith only [sq_nonneg (‖dx‖ - ‖dl‖)]
      rw [abs_mul, abs_mul, abs_of_nonneg two_pos.le, abs_of_nonneg hδ.1.le]
      linarith only [h2, h3, h4]
    have hV_le : ‖dx‖ ^ 2 + ‖dl‖ ^ 2 + 2 * δ * ⟪Jv dx, dl⟫_ℝ ≤
        2 * ‖dx‖ ^ 2 + 2 * ‖dl‖ ^ 2 := by
      linarith only [(le_abs_self _).trans hcs]
    have hmul := mul_le_mul_of_nonneg_left hV_le hγ_nn
    linarith only [hmul]
  have hdUxDual_eq : ⟪Jv dUxDual, dl⟫_ℝ =
      ⟪WithLp.toLp 2 (J *ᵥ (WithLp.toLp 2 (Jᵀ *ᵥ
        (fun i ↦ xiLamCoord g ρ xStar lam lamStar i * dl i))).ofLp), dl⟫_ℝ := by
    have hrepr : dUxDual =
        WithLp.toLp 2 (Jᵀ *ᵥ (fun i ↦ xiLamCoord g ρ xStar lam lamStar i * dl i)) := by
      have heq := grad_augPenalty_primal_dual_diff_eq hρ (fun i ↦ hgDiff i xStar) hkkt hlam
      have hj := jacobianMat_transpose_mulVec g xStar
        (WithLp.toLp 2 (fun i ↦ xiLamCoord g ρ xStar lam lamStar i * dl i))
      exact heq.trans hj.symm
    rw [hrepr]
  have hdual_step : (2 * γ + δ * α * κ + paramB2 Bg ρ * α ^ 2 +
        2 * paramA5 Bg ρ * δ * α ^ 2) * ‖lam - lamStar‖ ^ 2 +
      α / ρ * ∑ i : Fin m, (tildeXiCoord g ρ xStar lam i - 1) * (lam i - lamStar i) ^ 2 -
      2 * α * δ * ⟪WithLp.toLp 2 (J *ᵥ (WithLp.toLp 2 (Jᵀ *ᵥ
        (fun i ↦ xiLamCoord g ρ xStar lam lamStar i * (lam i - lamStar i)))).ofLp),
        lam - lamStar⟫_ℝ ≤ 0 := by
    rcases hpi_or_lam with hpi_lt | rfl
    · exact dual_quadratic_step_nonpos hBg_pos hκ_pos hρ hpi_lt hI hJ rfl
        hδ.1 hδ.2.2.1 ((min_le_right _ _).trans (min_le_left _ _) |>.trans' hγ_le)
        ((min_le_right _ _).trans (min_le_right _ _) |>.trans' hγ_le) hα.1
        (xiLamCoord_mem_Icc g ρ xStar lam lamStar)
        (fun i hi ↦ tildeXiCoord_le_xiLamCoord_of_not_mem_activeSet hρ hkkt hlam hi)
        (fun i hi ↦ tildeXiCoord_le_piStarVal hρ hkkt hlam hlam_bound hi)
        (fun i hi ↦ tildeXiCoord_of_mem_activeSet g ρ lam hi)
        (fun i hi ↦ xiLamCoord_of_mem_activeSet ρ lam lamStar hi)
    · simp
  have hYsum : -2 * α * δ * ⟪Jv df, dl⟫_ℝ + (-2 * α * δ * ⟪Jv dUxSame, dl⟫_ℝ) +
        2 * α * δ * ⟪Jv dx, dUl⟫_ℝ ≤
      2 * paramA3 Bg l θ₁ κ ρ * δ * α * ‖dx‖ ^ 2 + κ * δ * α * ‖dl‖ ^ 2 := by
    have ha3_ident : 4 * Bg ^ 2 * l ^ 2 / κ + 4 * Bg ^ 2 * θ₁ ^ 2 / κ +
        (4 * Bg ^ 2 / (κ * ρ ^ 2) + κ * Bg ^ 2 * ρ ^ 2 / 2) = 2 * paramA3 Bg l θ₁ κ ρ := by
      rw [paramA3_def]; ring
    have ha3_mul : (4 * Bg ^ 2 * l ^ 2 / κ + 4 * Bg ^ 2 * θ₁ ^ 2 / κ +
          (4 * Bg ^ 2 / (κ * ρ ^ 2) + κ * Bg ^ 2 * ρ ^ 2 / 2)) * (δ * α * ‖dx‖ ^ 2) =
        2 * paramA3 Bg l θ₁ κ ρ * δ * α * ‖dx‖ ^ 2 := by
      rw [ha3_ident]; ring
    linarith only [hY1, hY2, hY3, ha3_mul]
  have hV_succ : lyapunovVal J δ (augPdgStep f g ρ α (x, lam)).1 xStar
        (augPdgStep f g ρ α (x, lam)).2 lamStar ≤
      lyapunovVal J δ x xStar lam lamStar - 2 * γ * ‖dx‖ ^ 2 +
        (δ * α * κ + paramB2 Bg ρ * α ^ 2 + 2 * paramA5 Bg ρ * δ * α ^ 2) * ‖dl‖ ^ 2 +
        α / ρ * ∑ i : Fin m, (tildeXiCoord g ρ xStar lam i - 1) * dl i ^ 2 -
        2 * α * δ * ⟪Jv dUxDual, dl⟫_ℝ := by
    rw [lyapunovVal_def, lyapunovVal_def, hx_exp, hlam_exp, hcross_exp]
    linarith only [hprimal_dual_lin, hYsum, hα2_terms]
  have h1γ : (1 - γ) * lyapunovVal J δ x xStar lam lamStar =
      lyapunovVal J δ x xStar lam lamStar - γ * lyapunovVal J δ x xStar lam lamStar := by ring
  dsimp only [dl] at hV_succ hγV hdUxDual_eq
  rw [hdUxDual_eq] at hV_succ
  simp only [WithLp.ofLp_sub, Pi.sub_apply] at hV_succ hdual_step
  rw [h1γ]
  linarith only [hV_succ, hγV, hdual_step]

/-- **Theorem 1 (equation (15))**: Under Assumptions 1–3 (`HasActiveLICQ`,
`(activeSet g x*).Nonempty`, `HasQuadraticGradGrowth`, `l`-smoothness of `f`, convexity/smoothness/
bounded gradients of `g_i`), and admissible parameters `ValidDelta` and `ValidAlpha` for
`d₀ := √(‖x₀ - x*‖^2 + ‖λ₀ - λ*‖^2)`, the `Aug-PDG` sequence `(x_k, λ_k)` initialized at
`(x₀, λ₀)` with `λ₀ ≥ 0` satisfies
`‖x_k - x*‖^2 + ‖λ_k - λ*‖^2 ≤ C * (1 - γ)^k * d₀^2` for all `k : ℕ`,
with `0 < γ < 1` and `γ ≤ min c₁ (min c₂ c₃)`. -/
theorem augPdgSeq_linear_convergence
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {ρ μ l : ℝ} {LgVec BgVec : Fin m → ℝ}
    (hρ : 0 < ρ)
    (hfLip : TauCeti.HasLipschitzGrad l f (∇ f))
    {xStar : EuclideanSpace ℝ (Fin n)} {lamStar : EuclideanSpace ℝ (Fin m)}
    (hgrowth : HasQuadraticGradGrowth f xStar μ)
    (hgConv : ∀ i : Fin m, ConvexOn ℝ univ (g i))
    (hgLip : ∀ i : Fin m, TauCeti.HasLipschitzGrad (LgVec i) (g i) (∇ (g i)))
    (hgBound : ∀ i : Fin m, ∀ z : EuclideanSpace ℝ (Fin n), ‖∇ (g i) z‖ ≤ BgVec i)
    (hkkt : IsKKT f g xStar lamStar)
    (hI : (activeSet g xStar).Nonempty)
    (hlicq : HasActiveLICQ g xStar)
    {x₀ : EuclideanSpace ℝ (Fin n)} {lam₀ : EuclideanSpace ℝ (Fin m)}
    (hlam₀ : ∀ i : Fin m, 0 ≤ lam₀ i)
    {δ α γ : ℝ}
    (hδ : ValidDelta μ l (theta1Tilde ρ (bgParam BgVec) (lgParam LgVec) ‖lamStar‖
        (condQDelta (jacobianMat g xStar) δ)
        (Real.sqrt (‖x₀ - xStar‖ ^ 2 + ‖lam₀ - lamStar‖ ^ 2)))
      (bgParam BgVec) (kappaParam g xStar) ρ
      (piStarVal g xStar ρ (condQDelta (jacobianMat g xStar) δ)
        (Real.sqrt (‖x₀ - xStar‖ ^ 2 + ‖lam₀ - lamStar‖ ^ 2))) δ)
    (hα : ValidAlpha μ l (theta1Tilde ρ (bgParam BgVec) (lgParam LgVec) ‖lamStar‖
        (condQDelta (jacobianMat g xStar) δ)
        (Real.sqrt (‖x₀ - xStar‖ ^ 2 + ‖lam₀ - lamStar‖ ^ 2)))
      (bgParam BgVec) (kappaParam g xStar) ρ
      (piStarVal g xStar ρ (condQDelta (jacobianMat g xStar) δ)
        (Real.sqrt (‖x₀ - xStar‖ ^ 2 + ‖lam₀ - lamStar‖ ^ 2))) δ α)
    (hγ_pos : 0 < γ)
    (hγ_le : γ ≤ min
      (rateC1 μ l (theta1Tilde ρ (bgParam BgVec) (lgParam LgVec) ‖lamStar‖
          (condQDelta (jacobianMat g xStar) δ)
          (Real.sqrt (‖x₀ - xStar‖ ^ 2 + ‖lam₀ - lamStar‖ ^ 2)))
        (bgParam BgVec) (kappaParam g xStar) ρ δ α)
      (min
        (rateC2 (bgParam BgVec) (kappaParam g xStar) ρ δ α)
        (rateC3 (bgParam BgVec) (kappaParam g xStar) ρ
          (piStarVal g xStar ρ (condQDelta (jacobianMat g xStar) δ)
            (Real.sqrt (‖x₀ - xStar‖ ^ 2 + ‖lam₀ - lamStar‖ ^ 2))) δ α)))
    (k : ℕ) :
    ‖(augPdgSeq f g ρ α x₀ lam₀ k).1 - xStar‖ ^ 2 +
        ‖(augPdgSeq f g ρ α x₀ lam₀ k).2 - lamStar‖ ^ 2 ≤
      condQDelta (jacobianMat g xStar) δ * (1 - γ) ^ k *
        (Real.sqrt (‖x₀ - xStar‖ ^ 2 + ‖lam₀ - lamStar‖ ^ 2)) ^ 2 := by
  set d₀ := Real.sqrt (‖x₀ - xStar‖ ^ 2 + ‖lam₀ - lamStar‖ ^ 2)
  set J := jacobianMat g xStar
  set Bg := bgParam BgVec
  set κ := kappaParam g xStar
  set C := condQDelta J δ
  have hκ_pos : 0 < κ := kappaParam_pos hI hlicq
  have hκBg : κ ≤ Bg ^ 2 := kappaParam_le_bgParam_sq hI (fun i ↦ hgBound i xStar)
  have hBg_pos : 0 < Bg :=
    lt_of_le_of_ne (bgParam_nonneg BgVec) fun h ↦ by
      have h0 : Bg ^ 2 = 0 := by rw [← h]; norm_num
      linarith only [hκ_pos, hκBg, h0]
  have hJ : ‖J‖ ≤ Bg := l2_opNorm_jacobianMat_le fun i ↦ hgBound i xStar
  have hδBg : |δ| * Bg < 1 := by
    rw [abs_of_pos hδ.1]
    have h1 := mul_lt_mul_of_pos_right hδ.2.2.2 hBg_pos
    rwa [inv_mul_cancel₀ hBg_pos.ne'] at h1
  have hC_ge : 1 ≤ C := one_le_condQDelta hJ hδBg
  have hγ_lt_one : γ < 1 := rate_min_lt_one hBg_pos hκ_pos hκBg hρ hδ hα
    ((min_le_right _ _).trans (min_le_left _ _) |>.trans' hγ_le)
  have h1γ_nn : 0 ≤ 1 - γ := sub_nonneg.mpr hγ_lt_one.le
  have h1γ_le1 : 1 - γ ≤ 1 := by linarith only [hγ_pos]
  have hd₀_sq : d₀ ^ 2 = ‖x₀ - xStar‖ ^ 2 + ‖lam₀ - lamStar‖ ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hV_ind : ∀ m_k : ℕ,
      lyapunovVal J δ (augPdgSeq f g ρ α x₀ lam₀ m_k).1 xStar
        (augPdgSeq f g ρ α x₀ lam₀ m_k).2 lamStar ≤
      (1 - γ) ^ m_k * lyapunovVal J δ x₀ xStar lam₀ lamStar := by
    intro m_k
    induction m_k with
    | zero => simp
    | succ m_k ih =>
      have hlam_k : ∀ i : Fin m, 0 ≤ (augPdgSeq f g ρ α x₀ lam₀ m_k).2 i :=
        augPdgSeq_dual_nonneg f g hρ hα.1.le hα.2.2.1.le x₀ hlam₀ m_k
      have hnorm_k := norm_sq_le_condQDelta_mul hJ hδBg (pow_nonneg h1γ_nn m_k) ih
      have hpow_le : (1 - γ) ^ m_k ≤ 1 := pow_le_one₀ h1γ_nn h1γ_le1
      have hlam_sq_k : ‖(augPdgSeq f g ρ α x₀ lam₀ m_k).2 - lamStar‖ ^ 2 ≤
          (Real.sqrt C * d₀) ^ 2 := by
        have h1 : ‖(augPdgSeq f g ρ α x₀ lam₀ m_k).2 - lamStar‖ ^ 2 ≤
            C * (1 - γ) ^ m_k * (‖x₀ - xStar‖ ^ 2 + ‖lam₀ - lamStar‖ ^ 2) :=
          le_add_of_nonneg_left (sq_nonneg _) |>.trans hnorm_k
        have h2 : C * (1 - γ) ^ m_k * (‖x₀ - xStar‖ ^ 2 + ‖lam₀ - lamStar‖ ^ 2) ≤
            C * 1 * d₀ ^ 2 := by
          rw [← hd₀_sq]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow_le (by linarith only [hC_ge])) (sq_nonneg d₀)
        rw [mul_pow, Real.sq_sqrt (by linarith only [hC_ge])]
        linarith only [h1, h2]
      have hlam_bound_k : ‖(augPdgSeq f g ρ α x₀ lam₀ m_k).2 - lamStar‖ ≤
          Real.sqrt C * d₀ :=
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg C) (Real.sqrt_nonneg _))).mp
          hlam_sq_k
      have hstep : lyapunovVal J δ (augPdgStep f g ρ α (augPdgSeq f g ρ α x₀ lam₀ m_k)).1 xStar
            (augPdgStep f g ρ α (augPdgSeq f g ρ α x₀ lam₀ m_k)).2 lamStar ≤
          (1 - γ) * lyapunovVal J δ (augPdgSeq f g ρ α x₀ lam₀ m_k).1 xStar
            (augPdgSeq f g ρ α x₀ lam₀ m_k).2 lamStar :=
        lyapunovVal_succ_le hρ hfLip hgrowth hgConv hgLip hgBound hkkt hI hlicq
          hlam_k hlam_bound_k hδ hα hγ_pos.le hγ_le
      rw [augPdgSeq_succ]
      calc lyapunovVal J δ (augPdgStep f g ρ α (augPdgSeq f g ρ α x₀ lam₀ m_k)).1 xStar
            (augPdgStep f g ρ α (augPdgSeq f g ρ α x₀ lam₀ m_k)).2 lamStar
          ≤ (1 - γ) * lyapunovVal J δ (augPdgSeq f g ρ α x₀ lam₀ m_k).1 xStar
              (augPdgSeq f g ρ α x₀ lam₀ m_k).2 lamStar := hstep
        _ ≤ (1 - γ) * ((1 - γ) ^ m_k * lyapunovVal J δ x₀ xStar lam₀ lamStar) :=
            mul_le_mul_of_nonneg_left ih h1γ_nn
        _ = (1 - γ) ^ (m_k + 1) * lyapunovVal J δ x₀ xStar lam₀ lamStar := by
            rw [pow_succ']; ring
  rw [hd₀_sq]
  exact norm_sq_le_condQDelta_mul hJ hδBg (pow_nonneg h1γ_nn k) (hV_ind k)

/-- **Definition 1 semi-global linear stability corollary on nonnegative duals**:
under Assumptions 1–3, for any radius `h > 0`, there exist `δ, α > 0`, `c > 0`, and
`γ_rate ∈ (0, 1)` such that `(x*, λ*)` is a fixed point of `augPdgMap f g ρ α` and every
initial point `z₀ = (x₀, λ₀)` with `λ₀ ≥ 0` and `‖z₀ - (x*, λ*)‖ ≤ h` satisfies
`‖(augPdgMap f g ρ α)^[t] z₀ - (x*, λ*)‖ ≤ c * γ_rate ^ t * ‖z₀ - (x*, λ*)‖` for all `t : ℕ`. -/
theorem augPdgMap_semiGlobal_radius
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {ρ μ l : ℝ} {LgVec BgVec : Fin m → ℝ}
    (hρ : 0 < ρ)
    (hfLip : TauCeti.HasLipschitzGrad l f (∇ f))
    {xStar : EuclideanSpace ℝ (Fin n)} {lamStar : EuclideanSpace ℝ (Fin m)}
    (hgrowth : HasQuadraticGradGrowth f xStar μ)
    (hgConv : ∀ i : Fin m, ConvexOn ℝ univ (g i))
    (hgLip : ∀ i : Fin m, TauCeti.HasLipschitzGrad (LgVec i) (g i) (∇ (g i)))
    (hgBound : ∀ i : Fin m, ∀ z : EuclideanSpace ℝ (Fin n), ‖∇ (g i) z‖ ≤ BgVec i)
    (hkkt : IsKKT f g xStar lamStar)
    (hI : (activeSet g xStar).Nonempty)
    (hlicq : HasActiveLICQ g xStar)
    {h : ℝ} (hh : 0 < h) :
    ∃ α > 0, ∃ c > 0, ∃ γRate ∈ Set.Ioo (0 : ℝ) 1,
      augPdgMap f g ρ α (WithLp.toLp 2 (xStar, lamStar)) = WithLp.toLp 2 (xStar, lamStar) ∧
      ∀ z₀ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)),
        (∀ i : Fin m, 0 ≤ (WithLp.ofLp z₀).2 i) →
        ‖z₀ - WithLp.toLp 2 (xStar, lamStar)‖ ≤ h →
        ∀ t : ℕ,
          ‖(augPdgMap f g ρ α)^[t] z₀ - WithLp.toLp 2 (xStar, lamStar)‖ ≤
            c * γRate ^ t * ‖z₀ - WithLp.toLp 2 (xStar, lamStar)‖ := by
  set J := jacobianMat g xStar
  set Bg := bgParam BgVec
  set Lg := lgParam LgVec
  set κ := kappaParam g xStar
  have hκ_pos : 0 < κ := kappaParam_pos hI hlicq
  have hκBg : κ ≤ Bg ^ 2 := kappaParam_le_bgParam_sq hI (fun i ↦ hgBound i xStar)
  have hBg_pos : 0 < Bg :=
    lt_of_le_of_ne (bgParam_nonneg BgVec) fun h0 ↦ by
      have hsq0 : Bg ^ 2 = 0 := by rw [← h0]; norm_num
      linarith only [hκ_pos, hκBg, hsq0]
  have hJ : ‖J‖ ≤ Bg := l2_opNorm_jacobianMat_le fun i ↦ hgBound i xStar
  obtain ⟨δ, α, γ, hδ, hα, hγ_pos, hγ_lt, hγ_le⟩ := exists_validDelta_validAlpha hkkt.1 J hJ
    hρ hgrowth.1 hBg_pos (lgParam_nonneg LgVec) hκ_pos hκBg (norm_nonneg lamStar) hh
  set C := condQDelta J δ
  have hδBg : |δ| * Bg < 1 := by
    rw [abs_of_pos hδ.1]
    have h1 := mul_lt_mul_of_pos_right hδ.2.2.2 hBg_pos
    rwa [inv_mul_cancel₀ hBg_pos.ne'] at h1
  have hC_ge : 1 ≤ C := one_le_condQDelta hJ hδBg
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC_ge
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ_lt
  have h1γ_lt : 1 - γ < 1 := sub_lt_self 1 hγ_pos
  refine ⟨α, hα.1, Real.sqrt C, Real.sqrt_pos.mpr hC_pos, Real.sqrt (1 - γ),
    ⟨Real.sqrt_pos.mpr h1γ_pos, ?_⟩, ?_, ?_⟩
  · have hlt : Real.sqrt (1 - γ) < Real.sqrt 1 := Real.sqrt_lt_sqrt h1γ_pos.le h1γ_lt
    rwa [Real.sqrt_one] at hlt
  · have hfix := (isFixedPoint_augPdgStep_iff_isKKT f g hρ hα.1 xStar lamStar).mpr hkkt
    exact congrArg (WithLp.toLp 2) hfix
  · intro z₀ hz₀_nn hz₀_h t
    set x₀ := (WithLp.ofLp z₀).1
    set lam₀ := (WithLp.ofLp z₀).2
    have hnorm_sq : ∀ (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)),
        ‖WithLp.toLp 2 (u, v) - WithLp.toLp 2 (xStar, lamStar)‖ ^ 2 =
          ‖u - xStar‖ ^ 2 + ‖v - lamStar‖ ^ 2 := fun u v ↦ by
      have hdiff : WithLp.toLp 2 (u, v) - WithLp.toLp 2 (xStar, lamStar) =
          WithLp.toLp 2 (u - xStar, v - lamStar) := rfl
      rw [hdiff, WithLp.prod_norm_sq_eq_of_L2]
      rfl
    have hV_ind : ∀ m_k : ℕ,
        lyapunovVal J δ (augPdgSeq f g ρ α x₀ lam₀ m_k).1 xStar
          (augPdgSeq f g ρ α x₀ lam₀ m_k).2 lamStar ≤
        (1 - γ) ^ m_k * lyapunovVal J δ x₀ xStar lam₀ lamStar := by
      intro m_k
      induction m_k with
      | zero => simp
      | succ m_k ih =>
        have hlam_k : ∀ i : Fin m, 0 ≤ (augPdgSeq f g ρ α x₀ lam₀ m_k).2 i :=
          augPdgSeq_dual_nonneg f g hρ hα.1.le hα.2.2.1.le x₀ hz₀_nn m_k
        have hnorm_k := norm_sq_le_condQDelta_mul hJ hδBg (pow_nonneg h1γ_pos.le m_k) ih
        have hpow_le : (1 - γ) ^ m_k ≤ 1 := pow_le_one₀ h1γ_pos.le (by linarith only [hγ_pos])
        have hlam_sq_k : ‖(augPdgSeq f g ρ α x₀ lam₀ m_k).2 - lamStar‖ ^ 2 ≤
            (Real.sqrt C * h) ^ 2 := by
          have h1 : ‖(augPdgSeq f g ρ α x₀ lam₀ m_k).2 - lamStar‖ ^ 2 ≤
              C * (1 - γ) ^ m_k * (‖x₀ - xStar‖ ^ 2 + ‖lam₀ - lamStar‖ ^ 2) :=
            le_add_of_nonneg_left (sq_nonneg _) |>.trans hnorm_k
          have hz0_sq : ‖x₀ - xStar‖ ^ 2 + ‖lam₀ - lamStar‖ ^ 2 ≤ h ^ 2 := by
            rw [← hnorm_sq x₀ lam₀]
            exact pow_le_pow_left₀ (norm_nonneg _) hz₀_h 2
          have h2 : C * (1 - γ) ^ m_k * (‖x₀ - xStar‖ ^ 2 + ‖lam₀ - lamStar‖ ^ 2) ≤
              C * 1 * h ^ 2 := by
            have hc1 : C * (1 - γ) ^ m_k ≤ C * 1 :=
              mul_le_mul_of_nonneg_left hpow_le hC_pos.le
            have hc2 : 0 ≤ C * (1 - γ) ^ m_k := mul_nonneg hC_pos.le (pow_nonneg h1γ_pos.le _)
            exact (mul_le_mul_of_nonneg_left hz0_sq hc2).trans
              (mul_le_mul_of_nonneg_right hc1 (sq_nonneg h))
          rw [mul_pow, Real.sq_sqrt hC_pos.le]
          linarith only [h1, h2]
        have hlam_bound_k : ‖(augPdgSeq f g ρ α x₀ lam₀ m_k).2 - lamStar‖ ≤
            Real.sqrt C * h :=
          (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg C) hh.le)).mp hlam_sq_k
        have hstep : lyapunovVal J δ (augPdgStep f g ρ α (augPdgSeq f g ρ α x₀ lam₀ m_k)).1 xStar
              (augPdgStep f g ρ α (augPdgSeq f g ρ α x₀ lam₀ m_k)).2 lamStar ≤
            (1 - γ) * lyapunovVal J δ (augPdgSeq f g ρ α x₀ lam₀ m_k).1 xStar
              (augPdgSeq f g ρ α x₀ lam₀ m_k).2 lamStar :=
          lyapunovVal_succ_le hρ hfLip hgrowth hgConv hgLip hgBound hkkt hI hlicq
            hlam_k hlam_bound_k hδ hα hγ_pos.le hγ_le
        rw [augPdgSeq_succ]
        calc lyapunovVal J δ (augPdgStep f g ρ α (augPdgSeq f g ρ α x₀ lam₀ m_k)).1 xStar
              (augPdgStep f g ρ α (augPdgSeq f g ρ α x₀ lam₀ m_k)).2 lamStar
            ≤ (1 - γ) * lyapunovVal J δ (augPdgSeq f g ρ α x₀ lam₀ m_k).1 xStar
                (augPdgSeq f g ρ α x₀ lam₀ m_k).2 lamStar := hstep
          _ ≤ (1 - γ) * ((1 - γ) ^ m_k * lyapunovVal J δ x₀ xStar lam₀ lamStar) :=
              mul_le_mul_of_nonneg_left ih h1γ_pos.le
          _ = (1 - γ) ^ (m_k + 1) * lyapunovVal J δ x₀ xStar lam₀ lamStar := by
              rw [pow_succ']; ring
    have hnorm_t := norm_sq_le_condQDelta_mul hJ hδBg (pow_nonneg h1γ_pos.le t) (hV_ind t)
    have hit_eq : (augPdgMap f g ρ α)^[t] z₀ = WithLp.toLp 2 (augPdgSeq f g ρ α x₀ lam₀ t) :=
      (augPdgSeq_eq_iterate f g ρ α x₀ lam₀ t).symm
    rw [hit_eq]
    have hsq_final : ‖WithLp.toLp 2 (augPdgSeq f g ρ α x₀ lam₀ t) -
          WithLp.toLp 2 (xStar, lamStar)‖ ^ 2 ≤
        (Real.sqrt C * (Real.sqrt (1 - γ)) ^ t * ‖z₀ - WithLp.toLp 2 (xStar, lamStar)‖) ^ 2 := by
      rw [hnorm_sq, mul_pow, mul_pow, Real.sq_sqrt hC_pos.le, ← pow_mul, mul_comm t 2, pow_mul,
        Real.sq_sqrt h1γ_pos.le, hnorm_sq x₀ lam₀]
      exact hnorm_t
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg (Real.sqrt_nonneg C)
      (pow_nonneg (Real.sqrt_nonneg _) t)) (norm_nonneg _))).mp hsq_final

end MainTheorem

end Papers.arxiv_2011_08569

end
