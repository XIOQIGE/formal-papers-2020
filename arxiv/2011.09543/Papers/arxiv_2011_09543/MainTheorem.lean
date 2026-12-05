module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgueni Dinvay, "Travelling waves in the
   Boussinesq type systems", arXiv:2011.09543, https://arxiv.org/abs/2011.09543, DOI:
   https://doi.org/10.1016/j.matpur.2022.04.006. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_09543.PhiMap

/-!
# Existence, Uniqueness, and KdV Approximation of Solitary Waves

This module establishes continuity of the vertical Fréchet derivative `∂_v Φ(v, ε)` at `(σ, 0)`
and proves the solitary wave existence, local uniqueness, and KdV approximation theorem
(Theorem 1) for the Boussinesq solitary wave equation Eq. (1.3), formalizing Section 4 of
Evgueni Dinvay, *Travelling waves in the Boussinesq type systems*
(`arXiv:2011.09543v2`, `draft_03.tex`).

## Main declarations

- `Papers.arxiv_2011_09543.exists_opNorm_phiVertDeriv_sub_kdv_le`:
  quantitative operator norm estimate for `∂_v Φ(v, ε) - ∂_v Φ(v, 0)`.
- `Papers.arxiv_2011_09543.continuousAt_phiVertDeriv`:
  continuity of `(ε, v) ↦ ∂_v Φ(v, ε)` at `(0, σ)`.
- `Papers.arxiv_2011_09543.main_theorem`:
  Theorem 1 of `draft_03.tex` verbatim under Assumptions 1 and 2 (`V^ε = σ + o_{H^s}(ε)`).
- `Papers.arxiv_2011_09543.main_theorem_unconditional`:
  strictly stronger unconditional bound under Assumptions 1 and 2
  (`‖V^ε - σ‖ ≤ C (|ε|^{(3-2β)/(2-β)} + ε^2 ‖T_ε(σ,σ,σ)‖)`), which implies `main_theorem`.
- `Papers.arxiv_2011_09543.main_theorem_repaired`,
  `Papers.arxiv_2011_09543.main_theorem_of_soliton_bound`:
  quantitative power-law rate refinements when `ε^2 ‖T_ε(σ,σ,σ)‖` satisfies an explicit power-law
  bound or `‖T_ε(σ,σ,σ)‖ = O(1)` (as in Sections 5.1–5.4).

## Source correspondence

- Theorem 1 (`draft_03.tex:773-802`): `Papers.arxiv_2011_09543.main_theorem`,
  `Papers.arxiv_2011_09543.main_theorem_unconditional`,
  `Papers.arxiv_2011_09543.main_theorem_of_soliton_bound`
-/

public section

noncomputable section

open BesselPotentialSpace MeasureTheory Filter Set Topology Metric
open scoped ENNReal BesselPotentialSpace FourierTransform Real

namespace Papers.arxiv_2011_09543

section ContinuityAndMainTheorem

variable {M F G H : ℝ → ℝ} {ξ₁ β sₕ : ℝ}

private lemma norm_inv_smul_trilinear_symm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] E) (Tε : E →L[ℝ] E →L[ℝ] E →L[ℝ] E)
    (hTε : ∀ f g h, ‖Tε f g h‖ ≤ ‖Tε‖ * ‖f‖ * ‖g‖ * ‖h‖)
    {C_inv C_T ε sₜ : ℝ} (hC_inv : 0 ≤ C_inv) (hL : ‖L‖ ≤ C_inv)
    (hTn : ‖Tε‖ ≤ C_T * |ε| ^ (-sₜ)) (hε0 : ε ≠ 0)
    (hrew : ε ^ 2 * |ε| ^ (-sₜ) = |ε| ^ (2 - sₜ)) (v w : E) :
    ‖L ((ε ^ 2) • (Tε v v w + Tε v w v + Tε w v v))‖ ≤
      3 * C_inv * C_T * |ε| ^ (2 - sₜ) * ‖v‖ ^ 2 * ‖w‖ := by
  have _ := hε0
  have hn1 : ‖Tε v v w‖ ≤ C_T * |ε| ^ (-sₜ) * ‖v‖ * ‖v‖ * ‖w‖ :=
    (hTε v v w).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hTn (norm_nonneg _))
        (norm_nonneg _)) (norm_nonneg _))
  have hn2 : ‖Tε v w v‖ ≤ C_T * |ε| ^ (-sₜ) * ‖v‖ * ‖w‖ * ‖v‖ :=
    (hTε v w v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hTn (norm_nonneg _))
        (norm_nonneg _)) (norm_nonneg _))
  have hn3 : ‖Tε w v v‖ ≤ C_T * |ε| ^ (-sₜ) * ‖w‖ * ‖v‖ * ‖v‖ :=
    (hTε w v v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hTn (norm_nonneg _))
        (norm_nonneg _)) (norm_nonneg _))
  have hsum_T : ‖Tε v v w + Tε v w v + Tε w v v‖ ≤ 3 * C_T * |ε| ^ (-sₜ) * ‖v‖ ^ 2 * ‖w‖ := by
    have htri : ‖Tε v v w + Tε v w v + Tε w v v‖ ≤ ‖Tε v v w‖ + ‖Tε v w v‖ + ‖Tε w v v‖ :=
      (norm_add_le (Tε v v w + Tε v w v) (Tε w v v)).trans
        (add_le_add (norm_add_le (Tε v v w) (Tε v w v)) le_rfl)
    exact (htri.trans (add_le_add (add_le_add hn1 hn2) hn3)).trans_eq (by ring)
  have hop := L.le_of_opNorm_le hL ((ε ^ 2) • (Tε v v w + Tε v w v + Tε w v v))
  have hsm : ‖(ε ^ 2) • (Tε v v w + Tε v w v + Tε w v v)‖ =
      ε ^ 2 * ‖Tε v v w + Tε v w v + Tε w v v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_sq]
  rw [hsm] at hop
  have hmul := hop.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hsum_T (sq_nonneg ε)) hC_inv)
  have hrew' : C_inv * (ε ^ 2 * (3 * C_T * |ε| ^ (-sₜ) * ‖v‖ ^ 2 * ‖w‖)) =
      3 * C_inv * C_T * |ε| ^ (2 - sₜ) * ‖v‖ ^ 2 * ‖w‖ := by
    rw [← hrew]; ring
  exact hmul.trans_eq hrew'

private lemma combine_phiVertDeriv_real_bound
    {K₀ K₁ K₂ K_alg C_B C_JB C_inv C_T v_n w_n ε_sq ε_β ε_sh ε_rsh ε_rst
      u_n b_n jb_n inv_T_n q_n : ℝ}
    (hK₀ : 0 ≤ K₀) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hK_alg : 0 ≤ K_alg)
    (hv : 0 ≤ v_n) (hw : 0 ≤ w_n) (hεβ_nn : 0 ≤ ε_β) (hεrsh_nn : 0 ≤ ε_rsh)
    (hεrst_nn : 0 ≤ ε_rst) (hεsq_nn : 0 ≤ ε_sq)
    (hε2_rpow : ε_sq ≤ ε_β) (hε2_sh : ε_sq * ε_sh = ε_rsh)
    (hu : u_n ≤ 2 * K_alg * v_n * w_n) (hb : b_n ≤ 2 * C_B * ε_sh * v_n * w_n)
    (hjb : jb_n ≤ 2 * C_JB * ε_β * v_n * w_n)
    (hinv_T : inv_T_n ≤ 3 * C_inv * C_T * ε_rst * v_n ^ 2 * w_n)
    (hq : q_n ≤ K₀ * ε_sq * (u_n + b_n) + K₁ * ε_β * u_n + K₂ * jb_n) :
    q_n + inv_T_n ≤
      max (K₀ * (2 * K_alg) + K₁ * (2 * K_alg) + K₂ * (2 * C_JB))
          (max (K₀ * (2 * C_B)) (3 * C_inv * C_T)) *
        (ε_β * v_n + ε_rsh * v_n + ε_rst * v_n ^ 2) * w_n := by
  set A₁ := K₀ * (2 * K_alg) + K₁ * (2 * K_alg) + K₂ * (2 * C_JB)
  set A₂ := K₀ * (2 * C_B)
  set A₃ := 3 * C_inv * C_T
  have hK0 : K₀ * ε_sq * (u_n + b_n) ≤
      K₀ * (2 * K_alg) * ε_β * v_n * w_n + K₀ * (2 * C_B) * ε_rsh * v_n * w_n := by
    have h1 := mul_le_mul_of_nonneg_left (add_le_add hu hb) (mul_nonneg hK₀ hεsq_nn)
    have h2 : K₀ * ε_sq * (2 * K_alg * v_n * w_n + 2 * C_B * ε_sh * v_n * w_n) =
        K₀ * (2 * K_alg) * ε_sq * v_n * w_n + K₀ * (2 * C_B) * (ε_sq * ε_sh) * v_n * w_n := by
      ring
    have h3 : K₀ * (2 * K_alg) * ε_sq * v_n * w_n ≤ K₀ * (2 * K_alg) * ε_β * v_n * w_n :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε2_rpow
          (mul_nonneg hK₀ (mul_nonneg two_pos.le hK_alg))) hv) hw
    rw [h2, hε2_sh] at h1
    linarith only [h1, h3]
  have hK1 : K₁ * ε_β * u_n ≤ K₁ * (2 * K_alg) * ε_β * v_n * w_n :=
    (mul_le_mul_of_nonneg_left hu (mul_nonneg hK₁ hεβ_nn)).trans_eq (by ring)
  have hK2 : K₂ * jb_n ≤ K₂ * (2 * C_JB) * ε_β * v_n * w_n :=
    (mul_le_mul_of_nonneg_left hjb hK₂).trans_eq (by ring)
  have hM1 := mul_le_mul_of_nonneg_right (le_max_left A₁ (max A₂ A₃))
    (mul_nonneg (mul_nonneg hεβ_nn hv) hw)
  have hM2 := mul_le_mul_of_nonneg_right
    ((le_max_left A₂ A₃).trans (le_max_right A₁ (max A₂ A₃)))
    (mul_nonneg (mul_nonneg hεrsh_nn hv) hw)
  have hM3 := mul_le_mul_of_nonneg_right
    ((le_max_right A₂ A₃).trans (le_max_right A₁ (max A₂ A₃)))
    (mul_nonneg (mul_nonneg hεrst_nn (sq_nonneg v_n)) hw)
  have hrhs : A₁ * ε_β * v_n * w_n + A₂ * ε_rsh * v_n * w_n + A₃ * ε_rst * v_n ^ 2 * w_n ≤
      max A₁ (max A₂ A₃) * (ε_β * v_n + ε_rsh * v_n + ε_rst * v_n ^ 2) * w_n := by
    linarith only [hM1, hM2, hM3]
  linarith only [hq, hK0, hK1, hK2, hinv_T, hrhs]

private lemma norm_phiVertDeriv_sub_apply_le {M F G H : ℝ → ℝ} {ξ₁ β sₕ : ℝ}
    (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) {s : ℝ} (hs1 : 1 ≤ s) (hs_sh : sₕ / 2 ≤ s)
    (T : EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s →L[ℝ]
      EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s)
    {ε : ℝ} (hε0 : ε ≠ 0) (hε1 : |ε| ≤ 1) (v w : EvenRealBesselSpace s) :
    ‖(phiVertDeriv hA hs1 hs_sh T v ε - phiVertDeriv hA hs1 hs_sh T v 0) w‖ ≤
      ‖invSqDiffScaledOpEps hA s hε0
          ((waveSpeed M ε) • opFEps hA s ε
              ((2 : ℝ) • evenRealAlgMul (by linarith : (1 / 2 : ℝ) < s) v w) +
            (waveSpeed M ε) •
              (bilinearGHEps hA (by linarith : (1 / 2 : ℝ) < s) hs_sh hε0 hε1 v w +
                bilinearGHEps hA (by linarith : (1 / 2 : ℝ) < s) hs_sh hε0 hε1 w v)) -
        (gamma M F G H) • ((physBesselEquiv s 2).symm
          (evenRealInclusion (by linarith : s - 2 ≤ s)
            ((2 : ℝ) • evenRealAlgMul (by linarith : (1 / 2 : ℝ) < s) v w)))‖ +
      ‖invSqDiffScaledOpEps hA s hε0 ((ε ^ 2) •
        (rescaleTrilinear T hε0 v v w + rescaleTrilinear T hε0 v w v +
          rescaleTrilinear T hε0 w v v))‖ := by
  have hs12 : (1 / 2 : ℝ) < s := by linarith
  set u := (2 : ℝ) • evenRealAlgMul hs12 v w
  set b := bilinearGHEps hA hs12 hs_sh hε0 hε1 v w + bilinearGHEps hA hs12 hs_sh hε0 hε1 w v
  set Tε := rescaleTrilinear T hε0
  set q := invSqDiffScaledOpEps hA s hε0 ((waveSpeed M ε) • opFEps hA s ε u + (waveSpeed M ε) • b)
  set r := invSqDiffScaledOpEps hA s hε0 ((ε ^ 2) • (Tε v v w + Tε v w v + Tε w v v))
  set j := (gamma M F G H) • ((physBesselEquiv s 2).symm
    (evenRealInclusion (by linarith : s - 2 ≤ s) u))
  have h1 : phiVertDeriv hA hs1 hs_sh T v ε w = w - (q + r) := by
    rw [phiVertDeriv_of_ne_zero hA hs1 hs_sh T hε0 hε1 v w]
    change w - invSqDiffScaledOpEps hA s hε0
        (((waveSpeed M ε) • opFEps hA s ε u + (waveSpeed M ε) • b) +
          (ε ^ 2) • (Tε v v w + Tε v w v + Tε w v v)) = w - (q + r)
    rw [map_add]
  have h2 : phiVertDeriv hA hs1 hs_sh T v 0 w = w - j := by
    rw [phiVertDeriv_zero]
    change w - (2 * gamma M F G H) • ((physBesselEquiv s 2).symm
      (evenRealInclusion (by linarith : s - 2 ≤ s) (evenRealAlgMul hs12 v w))) = w - j
    congr 1
    dsimp only [j, u]
    rw [map_smul (evenRealInclusion _), map_smul (physBesselEquiv s 2).symm, smul_smul,
      mul_comm (gamma M F G H) 2]
  have heq : (phiVertDeriv hA hs1 hs_sh T v ε - phiVertDeriv hA hs1 hs_sh T v 0) w =
      -(q - j) - r := by
    rw [sub_apply, h1, h2]; abel
  rw [heq]
  exact (norm_sub_le (-(q - j)) r).trans_eq (by rw [norm_neg])

/-- Quantitative operator norm bound for `∂_v Φ(v, ε) - ∂_v Φ(v, 0)` when `1 ≤ s`, `sₕ ≤ 2`, and
`0 < |ε| ≤ 1`. -/
theorem exists_opNorm_phiVertDeriv_sub_kdv_le
    (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) {s : ℝ} (hs1 : 1 ≤ s) (hsₕ2 : sₕ ≤ 2)
    {sₜ : ℝ}
    {T : EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s →L[ℝ]
      EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s}
    (hT : IsAdmissibleTrilinearOp (gamma M F G H) sₜ T) :
    ∃ C ≥ 0, ∀ ε : ℝ, (hε0 : ε ≠ 0) → (hε1 : |ε| ≤ 1) → ∀ v : EvenRealBesselSpace s,
      ‖phiVertDeriv hA hs1 (by linarith : sₕ / 2 ≤ s) T v ε -
          phiVertDeriv hA hs1 (by linarith : sₕ / 2 ≤ s) T v 0‖ ≤
        C * (|ε| ^ ((3 - 2 * β) / (2 - β)) * ‖v‖ + |ε| ^ (2 - sₕ) * ‖v‖ +
          |ε| ^ (2 - sₜ) * ‖v‖ ^ 2) := by
  have hs12 : (1 / 2 : ℝ) < s := by linarith
  have hs_sh : sₕ / 2 ≤ s := by linarith
  obtain ⟨K₀, hK₀, K₁, hK₁, K₂, hK₂, hQ⟩ := exists_quad_approx_const hA s
  obtain ⟨C_B, hC_B, hB⟩ := exists_norm_bilinearGHEps_le hA hs12 hs_sh
  obtain ⟨C_JB, _hC_JB, hJB⟩ := exists_norm_physBessel_inv_two_bilinearGHEps_sub_le hA hs1 hsₕ2
  obtain ⟨C_inv, hC_inv, hinv⟩ := exists_norm_invSqDiffScaledOp_le hA s
  obtain ⟨C_T, hC_T, hTnorm⟩ := hT.exists_opNorm_bound
  set K_alg : ℝ := selbergTesfahunConst s s (-s)
  have hK_alg : 0 ≤ K_alg := selbergTesfahunConst_nonneg _ _ _
  set A₁ : ℝ := K₀ * (2 * K_alg) + K₁ * (2 * K_alg) + K₂ * (2 * C_JB)
  set A₂ : ℝ := K₀ * (2 * C_B)
  set A₃ : ℝ := 3 * C_inv * C_T
  have hC_nn : 0 ≤ max A₁ (max A₂ A₃) :=
    le_max_of_le_right (le_max_of_le_right (mul_nonneg (mul_nonneg (by norm_num) hC_inv) hC_T))
  refine ⟨max A₁ (max A₂ A₃), hC_nn, fun ε hε0 hε1 v ↦ ?_⟩
  have hε_pos : 0 < |ε| := abs_pos.mpr hε0
  have hε2_rpow : ε ^ 2 ≤ |ε| ^ ((3 - 2 * β) / (2 - β)) :=
    abs_rpow_sq_le_of_abs_le_one hA.beta_lt_one hε1
  have hε2_mul_sh : ε ^ 2 * |ε| ^ (-sₕ) = |ε| ^ (2 - sₕ) := by
    rw [← sq_abs ε, ← Real.rpow_natCast |ε| 2, ← Real.rpow_add hε_pos, Nat.cast_ofNat,
      sub_eq_add_neg]
  have hε2_mul_st : ε ^ 2 * |ε| ^ (-sₜ) = |ε| ^ (2 - sₜ) := by
    rw [← sq_abs ε, ← Real.rpow_natCast |ε| 2, ← Real.rpow_add hε_pos, Nat.cast_ofNat,
      sub_eq_add_neg]
  have hB_nonneg : 0 ≤ max A₁ (max A₂ A₃) * (|ε| ^ ((3 - 2 * β) / (2 - β)) * ‖v‖ +
      |ε| ^ (2 - sₕ) * ‖v‖ + |ε| ^ (2 - sₜ) * ‖v‖ ^ 2) :=
    mul_nonneg hC_nn (add_nonneg (add_nonneg (mul_nonneg (Real.rpow_nonneg hε_pos.le _)
      (norm_nonneg v)) (mul_nonneg (Real.rpow_nonneg hε_pos.le _) (norm_nonneg v)))
      (mul_nonneg (Real.rpow_nonneg hε_pos.le _) (sq_nonneg ‖v‖)))
  refine ContinuousLinearMap.opNorm_le_bound _ hB_nonneg fun w ↦ ?_
  set Jinv := (physBesselEquiv s 2).symm.toContinuousLinearMap.comp
    (evenRealInclusion (by linarith : s - 2 ≤ s))
  set u := (2 : ℝ) • evenRealAlgMul hs12 v w
  set b := bilinearGHEps hA hs12 hs_sh hε0 hε1 v w + bilinearGHEps hA hs12 hs_sh hε0 hε1 w v
  set Tε := rescaleTrilinear T hε0
  have hu : ‖u‖ ≤ 2 * K_alg * ‖v‖ * ‖w‖ := by
    dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]
    exact (mul_le_mul_of_nonneg_left (norm_evenRealAlgMul_le hs12 v w) two_pos.le).trans_eq
      (by ring)
  have hb : ‖b‖ ≤ 2 * C_B * |ε| ^ (-sₕ) * ‖v‖ * ‖w‖ := by
    dsimp only [b]
    have h1 := hB ε hε0 hε1 v w
    have h2 := hB ε hε0 hε1 w v
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  have hJb : ‖Jinv b - (G 0 * H 0) • Jinv u‖ ≤
      2 * C_JB * |ε| ^ ((3 - 2 * β) / (2 - β)) * ‖v‖ * ‖w‖ := by
    have hsplit : Jinv b - (G 0 * H 0) • Jinv u =
        (Jinv (bilinearGHEps hA hs12 hs_sh hε0 hε1 v w) -
          (G 0 * H 0) • Jinv (evenRealAlgMul hs12 v w)) +
        (Jinv (bilinearGHEps hA hs12 hs_sh hε0 hε1 w v) -
          (G 0 * H 0) • Jinv (evenRealAlgMul hs12 w v)) := by
      have hs2 : (G 0 * H 0 * 2) • Jinv (evenRealAlgMul hs12 v w) =
          (G 0 * H 0) • Jinv (evenRealAlgMul hs12 v w) +
            (G 0 * H 0) • Jinv (evenRealAlgMul hs12 w v) := by
        rw [evenRealAlgMul_comm hs12 w v, mul_two, add_smul]
      dsimp only [b, u]
      rw [map_add, map_smul, smul_smul, hs2]
      abel
    have h1 := hJB ε hε0 hε1 v w
    have h2 := hJB ε hε0 hε1 w v
    rw [hsplit]
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  have hT_bound := norm_inv_smul_trilinear_symm_le (invSqDiffScaledOpEps hA s hε0) Tε
    (norm_rescaleTrilinear_le T hε0) hC_inv (hinv ε hε0 hε1) (hTnorm ε hε0 hε1) hε0
    hε2_mul_st v w
  have hsub_le := norm_phiVertDeriv_sub_apply_le hA hs1 hs_sh T hε0 hε1 v w
  have hcomb := combine_phiVertDeriv_real_bound hK₀ hK₁ hK₂ hK_alg (norm_nonneg v) (norm_nonneg w)
    (Real.rpow_nonneg (abs_nonneg ε) _) (Real.rpow_nonneg (abs_nonneg ε) _)
    (Real.rpow_nonneg (abs_nonneg ε) _) (sq_nonneg ε) hε2_rpow hε2_mul_sh hu hb hJb hT_bound
    (hQ ε hε0 hε1 u b)
  exact hsub_le.trans hcomb

/-- Continuity of the vertical Fréchet derivative `(ε, v) ↦ ∂_v Φ(v, ε)` at `(0, σ)` when
`1 ≤ s` and `sₕ < 2`. -/
theorem continuousAt_phiVertDeriv
    (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) {s : ℝ} (hs1 : 1 ≤ s) (hsₕ_lt : sₕ < 2)
    {sₜ : ℝ}
    {T : EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s →L[ℝ]
      EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s}
    (hT : IsAdmissibleTrilinearOp (gamma M F G H) sₜ T) :
    ContinuousAt (fun p : ℝ × EvenRealBesselSpace s ↦
      phiVertDeriv hA hs1 (by linarith : sₕ / 2 ≤ s) T p.2 p.1)
      (0, kdvSoliton (gamma M F G H) s) := by
  have hs12 : (1 / 2 : ℝ) < s := by linarith
  have hs_sh : sₕ / 2 ≤ s := by linarith
  set σ := kdvSoliton (gamma M F G H) s
  set Jinv := (physBesselEquiv s 2).symm.toContinuousLinearMap.comp
    (evenRealInclusion (by linarith : s - 2 ≤ s))
  obtain ⟨C, hC, hD⟩ := exists_opNorm_phiVertDeriv_sub_kdv_le hA hs1 hsₕ_lt.le hT
  have hβ_pos : 0 < (3 - 2 * β) / (2 - β) := div_pos (by linarith [hA.beta_lt_one])
    (by linarith [hA.beta_lt_one])
  have hsh_pos : 0 < 2 - sₕ := by linarith
  have hst_pos : 0 < 2 - sₜ := by linarith [hT.st_lt_two]
  set R_v : ℝ := ‖σ‖ + 1
  set K_v : ℝ := |2 * gamma M F G H| * ‖Jinv‖ * ‖evenRealAlgMul hs12‖
  have hbound : ∀ᶠ p : ℝ × EvenRealBesselSpace s in 𝓝 (0, σ),
      ‖phiVertDeriv hA hs1 hs_sh T p.2 p.1 - phiVertDeriv hA hs1 hs_sh T σ 0‖ ≤
        C * (|p.1| ^ ((3 - 2 * β) / (2 - β)) * R_v + |p.1| ^ (2 - sₕ) * R_v +
          |p.1| ^ (2 - sₜ) * R_v ^ 2) + K_v * ‖p.2 - σ‖ := by
    have hnhds : (Metric.ball (0 : ℝ) 1) ×ˢ (Metric.ball σ 1) ∈ 𝓝 (0, σ) :=
      prod_mem_nhds (Metric.ball_mem_nhds 0 zero_lt_one) (Metric.ball_mem_nhds σ zero_lt_one)
    filter_upwards [hnhds] with p hp
    rcases hp with ⟨hp1, hp2⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hp1
    rw [Metric.mem_ball, dist_eq_norm] at hp2
    have hv_norm : ‖p.2‖ ≤ R_v := by
      have := norm_le_norm_sub_add p.2 σ
      dsimp only [R_v]
      linarith only [this, hp2]
    have h0_diff : ‖phiVertDeriv hA hs1 hs_sh T p.2 0 - phiVertDeriv hA hs1 hs_sh T σ 0‖ ≤
        K_v * ‖p.2 - σ‖ := by
      have hEq : phiVertDeriv hA hs1 hs_sh T p.2 0 - phiVertDeriv hA hs1 hs_sh T σ 0 =
          -((2 * gamma M F G H) • Jinv.comp (evenRealAlgMul hs12 (p.2 - σ))) := by
        ext1 w
        simp only [sub_apply, phiVertDeriv_zero, ContinuousLinearMap.id_apply, smul_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, neg_apply]
        have hlin : (physBesselEquiv s 2).symm (evenRealInclusion (by linarith : s - 2 ≤ s)
              (evenRealAlgMul hs12 p.2 w)) -
            (physBesselEquiv s 2).symm (evenRealInclusion (by linarith : s - 2 ≤ s)
              (evenRealAlgMul hs12 σ w)) =
            Jinv (evenRealAlgMul hs12 (p.2 - σ) w) := by
          dsimp only [Jinv]
          rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
            ← map_sub (physBesselEquiv s 2).symm, ← map_sub (evenRealInclusion _),
            ← sub_apply (evenRealAlgMul hs12 p.2) (evenRealAlgMul hs12 σ) w,
            ← map_sub (evenRealAlgMul hs12)]
        have hsub : (w - (2 * gamma M F G H) • ((physBesselEquiv s 2).symm
                (evenRealInclusion (by linarith : s - 2 ≤ s) (evenRealAlgMul hs12 p.2 w)))) -
              (w - (2 * gamma M F G H) • ((physBesselEquiv s 2).symm
                (evenRealInclusion (by linarith : s - 2 ≤ s) (evenRealAlgMul hs12 σ w)))) =
            -((2 * gamma M F G H) •
              ((physBesselEquiv s 2).symm (evenRealInclusion (by linarith : s - 2 ≤ s)
                  (evenRealAlgMul hs12 p.2 w)) -
                (physBesselEquiv s 2).symm (evenRealInclusion (by linarith : s - 2 ≤ s)
                  (evenRealAlgMul hs12 σ w)))) := by
          rw [smul_sub]; abel
        rw [hsub, hlin]
      rw [hEq, norm_neg, norm_smul, Real.norm_eq_abs]
      have h1 : ‖Jinv.comp (evenRealAlgMul hs12 (p.2 - σ))‖ ≤
          ‖Jinv‖ * ‖evenRealAlgMul hs12 (p.2 - σ)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      have h2 : ‖evenRealAlgMul hs12 (p.2 - σ)‖ ≤ ‖evenRealAlgMul hs12‖ * ‖p.2 - σ‖ :=
        (evenRealAlgMul hs12).le_opNorm (p.2 - σ)
      calc |2 * gamma M F G H| * ‖Jinv.comp (evenRealAlgMul hs12 (p.2 - σ))‖
          ≤ |2 * gamma M F G H| * (‖Jinv‖ * (‖evenRealAlgMul hs12‖ * ‖p.2 - σ‖)) := by
            gcongr; exact h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
        _ = K_v * ‖p.2 - σ‖ := by dsimp only [K_v]; ring
    have he_diff : ‖phiVertDeriv hA hs1 hs_sh T p.2 p.1 - phiVertDeriv hA hs1 hs_sh T p.2 0‖ ≤
        C * (|p.1| ^ ((3 - 2 * β) / (2 - β)) * R_v + |p.1| ^ (2 - sₕ) * R_v +
          |p.1| ^ (2 - sₜ) * R_v ^ 2) := by
      by_cases hε0 : p.1 = 0
      · rw [hε0, sub_self, norm_zero, abs_zero, Real.zero_rpow hβ_pos.ne',
          Real.zero_rpow hsh_pos.ne', Real.zero_rpow hst_pos.ne']
        simp
      · have h1 := hD p.1 hε0 hp1.le p.2
        calc _ ≤ C * (|p.1| ^ ((3 - 2 * β) / (2 - β)) * ‖p.2‖ + |p.1| ^ (2 - sₕ) * ‖p.2‖ +
              |p.1| ^ (2 - sₜ) * ‖p.2‖ ^ 2) := h1
          _ ≤ C * (|p.1| ^ ((3 - 2 * β) / (2 - β)) * R_v + |p.1| ^ (2 - sₕ) * R_v +
              |p.1| ^ (2 - sₜ) * R_v ^ 2) := by gcongr
    calc ‖phiVertDeriv hA hs1 hs_sh T p.2 p.1 - phiVertDeriv hA hs1 hs_sh T σ 0‖
        ≤ ‖phiVertDeriv hA hs1 hs_sh T p.2 p.1 - phiVertDeriv hA hs1 hs_sh T p.2 0‖ +
          ‖phiVertDeriv hA hs1 hs_sh T p.2 0 - phiVertDeriv hA hs1 hs_sh T σ 0‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := add_le_add he_diff h0_diff
  have hlim : Tendsto (fun p : ℝ × EvenRealBesselSpace s ↦
      C * (|p.1| ^ ((3 - 2 * β) / (2 - β)) * R_v + |p.1| ^ (2 - sₕ) * R_v +
        |p.1| ^ (2 - sₜ) * R_v ^ 2) + K_v * ‖p.2 - σ‖) (𝓝 (0, σ)) (𝓝 0) := by
    have h1 : Tendsto (fun p : ℝ × EvenRealBesselSpace s ↦ |p.1| ^ ((3 - 2 * β) / (2 - β)))
        (𝓝 (0, σ)) (𝓝 0) := by
      have ht := ((continuous_abs.comp continuous_fst).tendsto (0, σ)).rpow_const
        (Or.inr hβ_pos.le)
      simpa [Real.zero_rpow hβ_pos.ne'] using ht
    have h2 : Tendsto (fun p : ℝ × EvenRealBesselSpace s ↦ |p.1| ^ (2 - sₕ)) (𝓝 (0, σ)) (𝓝 0) := by
      have ht := ((continuous_abs.comp continuous_fst).tendsto (0, σ)).rpow_const
        (Or.inr hsh_pos.le)
      simpa [Real.zero_rpow hsh_pos.ne'] using ht
    have h3 : Tendsto (fun p : ℝ × EvenRealBesselSpace s ↦ |p.1| ^ (2 - sₜ)) (𝓝 (0, σ)) (𝓝 0) := by
      have ht := ((continuous_abs.comp continuous_fst).tendsto (0, σ)).rpow_const
        (Or.inr hst_pos.le)
      simpa [Real.zero_rpow hst_pos.ne'] using ht
    have h4 : Tendsto (fun p : ℝ × EvenRealBesselSpace s ↦ ‖p.2 - σ‖) (𝓝 (0, σ)) (𝓝 0) := by
      have ht : Continuous (fun p : ℝ × EvenRealBesselSpace s ↦ ‖p.2 - σ‖) :=
        (continuous_snd.sub continuous_const).norm
      simpa using ht.tendsto (0, σ)
    simpa using (((((h1.mul_const R_v).add (h2.mul_const R_v)).add
      (h3.mul_const (R_v ^ 2))).const_mul C).add (h4.const_mul K_v))
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hlim

private theorem main_theorem_lt_two
    (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) {s : ℝ} (hs1 : 1 ≤ s) (hsₕ_lt : sₕ < 2)
    {sₜ : ℝ}
    {T : EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s →L[ℝ]
      EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s}
    (hT : IsAdmissibleTrilinearOp (gamma M F G H) sₜ T) :
    ∃ (ε₀ r : ℝ) (V : ℝ → EvenRealBesselSpace s) (C : ℝ),
      0 < ε₀ ∧ ε₀ ≤ 1 ∧ 0 < r ∧ 0 ≤ C ∧
      V 0 = kdvSoliton (gamma M F G H) s ∧
      ContinuousAt V 0 ∧
      (∀ ε ∈ Set.Ioo (-ε₀) ε₀, (hε : ε ≠ 0) →
        SolvesSolitaryEq hA (by linarith) (by linarith) T (waveSpeed M ε)
          ((ε ^ 2) • evenRealDilation s hε (V ε)) ∧
        (∀ V' ∈ Metric.closedBall (kdvSoliton (gamma M F G H) s) r,
          SolvesSolitaryEq hA (by linarith) (by linarith) T (waveSpeed M ε)
            ((ε ^ 2) • evenRealDilation s hε V') → V' = V ε) ∧
        ‖V ε - kdvSoliton (gamma M F G H) s‖ ≤
          C * (|ε| ^ ((3 - 2 * β) / (2 - β)) +
            ε ^ 2 * ‖rescaleTrilinear T hε (kdvSoliton (gamma M F G H) s)
              (kdvSoliton (gamma M F G H) s) (kdvSoliton (gamma M F G H) s)‖)) := by
  have hs_sh : sₕ / 2 ≤ s := by linarith
  set γ := gamma M F G H
  set σ := kdvSoliton γ s
  set Fmap : ℝ × EvenRealBesselSpace s → EvenRealBesselSpace s :=
    fun p ↦ phiMap hA hs1 hs_sh T p.2 p.1
  set D2F : ℝ × EvenRealBesselSpace s → (EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s) :=
    fun p ↦ phiVertDeriv hA hs1 hs_sh T p.2 p.1
  have hL : (kdvLinearizedEquiv s : EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s) =
      D2F (0, σ) := by
    rw [coe_kdvLinearizedEquiv]
    exact (phiVertDeriv_zero_soliton_eq_kdvLinearizedOp hA hs1 hs_sh T).symm
  obtain ⟨ε₀, r, V, hε₀, hballU, hr_pos, -, hV0, hVcont, hVprop⟩ :=
    ImplicitFunction.exists_implicit_function_ball_continuousAt (X := ℝ)
      (Y := EvenRealBesselSpace s) (Z := EvenRealBesselSpace s) (F := Fmap) (D₂F := D2F)
      (Metric.isOpen_ball (x := (0 : ℝ)) (ε := 1)) isOpen_univ
      (Metric.mem_ball_self zero_lt_one) (mem_univ σ)
      (continuousAt_phiMap_soliton hA hs1 hsₕ_lt.le hT)
      (phiMap_soliton_zero hA hs1 hs_sh T)
      (fun p _ ↦ hasFDerivAt_phiMap hA hs1 hs_sh T p.2 p.1)
      (continuousAt_phiVertDeriv hA hs1 hsₕ_lt hT)
      (kdvLinearizedEquiv s) hL
  obtain ⟨C_res, hC_res, hres⟩ := exists_norm_phiMap_soliton_le hA hs1 hsₕ_lt.le hT
  set ε₁ : ℝ := min ε₀ 1
  have hε₁_pos : 0 < ε₁ := lt_min hε₀ zero_lt_one
  refine ⟨ε₁, r, V, 2 * ‖((kdvLinearizedEquiv s).symm :
      EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s)‖ * C_res,
    hε₁_pos, min_le_right ε₀ 1, hr_pos, by positivity, hV0, hVcont, fun ε hε_mem hε0 ↦ ?_⟩
  have hε_ball : ε ∈ Metric.ball (0 : ℝ) ε₀ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_left ε₀ 1)) hε_mem.1,
      lt_of_lt_of_le hε_mem.2 (min_le_left ε₀ 1)⟩
  have hε1 : |ε| ≤ 1 := by
    have h1 : |ε| < ε₁ := abs_lt.mpr hε_mem
    exact (h1.trans_le (min_le_right ε₀ 1)).le
  obtain ⟨_, hFzero, huniq, _, hupper⟩ := hVprop ε hε_ball
  refine ⟨?_, ?_, ?_⟩
  · exact (solvesSolitaryEq_iff_phiMap_zero hA hs1 hs_sh T hε0 hε1 (V ε)).mpr hFzero
  · intro V' hV' hsol
    exact huniq V' hV' ((solvesSolitaryEq_iff_phiMap_zero hA hs1 hs_sh T hε0 hε1 V').mp hsol)
  · have hres_ε := hres ε hε0 hε1
    calc ‖V ε - σ‖ ≤ 2 * ‖((kdvLinearizedEquiv s).symm :
          EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s)‖ * ‖Fmap (ε, σ)‖ := hupper
      _ ≤ 2 * ‖((kdvLinearizedEquiv s).symm :
            EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s)‖ *
          (C_res * (|ε| ^ ((3 - 2 * β) / (2 - β)) +
            ε ^ 2 * ‖rescaleTrilinear T hε0 σ σ σ‖)) := by gcongr
      _ = (2 * ‖((kdvLinearizedEquiv s).symm :
            EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s)‖ * C_res) *
          (|ε| ^ ((3 - 2 * β) / (2 - β)) + ε ^ 2 * ‖rescaleTrilinear T hε0 σ σ σ‖) := by ring

/-- **Main Theorem (Theorem 1, unconditional sharp quantitative form)**:
under Assumptions 1 and 2 with `s ≥ 1`, there exist `ε₀ > 0`, `r > 0`, and a continuous-at-`0`
branch `V : ℝ → H_e^s(ℝ)` with `V 0 = σ` such that for every `ε ∈ (-ε₀, ε₀) \ {0}`,
`v(x) = ε^2 V^ε(ε x)` is the unique solution to Eq. (1.3) with `V^ε ∈ B̄(σ, r)` and satisfies
`‖V^ε - σ‖_{H^s} ≤ C (|ε|^{(3-2β)/(2-β)} + ε^2 ‖T_ε(σ,σ,σ)‖_{H^s})`. -/
theorem main_theorem_unconditional
    (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) {s : ℝ} (hs1 : 1 ≤ s)
    {sₜ : ℝ}
    {T : EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s →L[ℝ]
      EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s}
    (hT : IsAdmissibleTrilinearOp (gamma M F G H) sₜ T) :
    ∃ (ε₀ r : ℝ) (V : ℝ → EvenRealBesselSpace s) (C : ℝ),
      0 < ε₀ ∧ ε₀ ≤ 1 ∧ 0 < r ∧ 0 ≤ C ∧
      V 0 = kdvSoliton (gamma M F G H) s ∧
      ContinuousAt V 0 ∧
      (∀ ε ∈ Set.Ioo (-ε₀) ε₀, (hε : ε ≠ 0) →
        SolvesSolitaryEqGeneral hA hs1 T (waveSpeed M ε)
          ((ε ^ 2) • evenRealDilation s hε (V ε)) ∧
        (∀ V' ∈ Metric.closedBall (kdvSoliton (gamma M F G H) s) r,
          SolvesSolitaryEqGeneral hA hs1 T (waveSpeed M ε)
            ((ε ^ 2) • evenRealDilation s hε V') → V' = V ε) ∧
        ‖V ε - kdvSoliton (gamma M F G H) s‖ ≤
          C * (|ε| ^ ((3 - 2 * β) / (2 - β)) +
            ε ^ 2 * ‖rescaleTrilinear T hε (kdvSoliton (gamma M F G H) s)
              (kdvSoliton (gamma M F G H) s) (kdvSoliton (gamma M F G H) s)‖)) := by
  have hsₕ'_lt := hA.exists_smoothingOrder_lt_two.choose_spec.2.1
  have hA' := hA.exists_smoothingOrder_lt_two.choose_spec.2.2.2
  obtain ⟨ε₀, r, V, C, hε₀, hε₁, hr, hC, hV0, hVcont, hprop⟩ :=
    main_theorem_lt_two hA' hs1 hsₕ'_lt hT
  refine ⟨ε₀, r, V, C, hε₀, hε₁, hr, hC, hV0, hVcont, fun ε hε_mem hε0 ↦ ?_⟩
  obtain ⟨hsol, huniq, hrate⟩ := hprop ε hε_mem hε0
  refine ⟨(solvesSolitaryEqGeneral_iff_lt_two hA hs1 T _ _).mpr hsol,
    fun V' hV' hsol' ↦ huniq V' hV' ((solvesSolitaryEqGeneral_iff_lt_two hA hs1 T _ _).mp hsol'),
    hrate⟩

/-- **Main Theorem (Theorem 1 of `draft_03.tex`, `arXiv:2011.09543v2`)**:
under Assumptions 1 and 2 with `s ≥ 1`, there exist `ε₀ > 0`, `r > 0`, and a continuous-at-`0`
branch `V : ℝ → H_e^s(ℝ)` with `V 0 = σ` such that for every `ε ∈ (-ε₀, ε₀) \ {0}`,
`v(x) = ε^2 V^ε(ε x)` is the unique solution to Eq. (1.3) with `V^ε ∈ B̄(σ, r)` and
`V^ε = σ + o_{H^s}(ε)` (i.e. `‖V ε - σ‖ / |ε| → 0` as `ε → 0`, `ε ≠ 0`). -/
theorem main_theorem
    (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) {s : ℝ} (hs1 : 1 ≤ s)
    {sₜ : ℝ}
    {T : EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s →L[ℝ]
      EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s}
    (hT : IsAdmissibleTrilinearOp (gamma M F G H) sₜ T) :
    ∃ (ε₀ r : ℝ) (V : ℝ → EvenRealBesselSpace s),
      0 < ε₀ ∧ ε₀ ≤ 1 ∧ 0 < r ∧
      V 0 = kdvSoliton (gamma M F G H) s ∧
      ContinuousAt V 0 ∧
      (∀ ε ∈ Set.Ioo (-ε₀) ε₀, (hε : ε ≠ 0) →
        SolvesSolitaryEqGeneral hA hs1 T (waveSpeed M ε)
          ((ε ^ 2) • evenRealDilation s hε (V ε)) ∧
        (∀ V' ∈ Metric.closedBall (kdvSoliton (gamma M F G H) s) r,
          SolvesSolitaryEqGeneral hA hs1 T (waveSpeed M ε)
            ((ε ^ 2) • evenRealDilation s hε V') → V' = V ε)) ∧
      Tendsto (fun ε : ℝ ↦ ‖V ε - kdvSoliton (gamma M F G H) s‖ / |ε|) (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨ε₀, r, V, C, hε₀, hε₁, hr, _hC, hV0, hVcont, hprop⟩ :=
    main_theorem_unconditional hA hs1 hT
  refine ⟨ε₀, r, V, hε₀, hε₁, hr, hV0, hVcont,
    fun ε hε_mem hε0 ↦ ⟨(hprop ε hε_mem hε0).1, (hprop ε hε_mem hε0).2.1⟩, ?_⟩
  set σ := kdvSoliton (gamma M F G H) s
  have hβ : β < 1 := hA.beta_lt_one
  have hden : (0 : ℝ) < 2 - β := by linarith
  have hexp : (3 - 2 * β) / (2 - β) - 1 = (1 - β) / (2 - β) := by
    calc (3 - 2 * β) / (2 - β) - 1
        = (3 - 2 * β) / (2 - β) - (2 - β) / (2 - β) := by rw [div_self hden.ne']
      _ = ((3 - 2 * β) - (2 - β)) / (2 - β) := (sub_div _ _ _).symm
      _ = (1 - β) / (2 - β) := by ring
  have hexp_pos : (0 : ℝ) < (1 - β) / (2 - β) := div_pos (by linarith) hden
  have hlim1 : Tendsto (fun ε : ℝ ↦ |ε| ^ ((1 - β) / (2 - β))) (𝓝[≠] 0) (𝓝 0) := by
    have ht := ((continuous_abs.tendsto (0 : ℝ)).rpow_const
      (Or.inr hexp_pos.le)).mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
    simpa [Real.zero_rpow hexp_pos.ne'] using ht
  have hlim : Tendsto (fun ε : ℝ ↦ C * (|ε| ^ ((1 - β) / (2 - β)) +
      if hε : ε ≠ 0 then |ε| * ‖rescaleTrilinear T hε σ σ σ‖ else 0)) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [add_zero, mul_zero] using (hlim1.add hT.tendsto_soliton).const_mul C
  refine squeeze_zero' (Eventually.of_forall fun ε ↦ div_nonneg (norm_nonneg _) (abs_nonneg ε))
    ?_ hlim
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hε₀),
    self_mem_nhdsWithin] with ε hε_ball hε0
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hε0
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hε_ball
  simp only [dite_eq_left hε0]
  have habs : 0 < |ε| := abs_pos.mpr hε0
  have hrate := (hprop ε hε_ball hε0).2.2
  have h1 : |ε| ^ ((3 - 2 * β) / (2 - β)) / |ε| = |ε| ^ ((1 - β) / (2 - β)) := by
    symm
    rw [← hexp, Real.rpow_sub habs, Real.rpow_one]
  have h2 : ε ^ 2 * ‖rescaleTrilinear T hε0 σ σ σ‖ / |ε| =
      |ε| * ‖rescaleTrilinear T hε0 σ σ σ‖ := by
    rw [← sq_abs ε, pow_two, mul_assoc, mul_div_cancel_left₀ _ habs.ne']
  calc ‖V ε - σ‖ / |ε|
      ≤ C * (|ε| ^ ((3 - 2 * β) / (2 - β)) + ε ^ 2 * ‖rescaleTrilinear T hε0 σ σ σ‖) / |ε| :=
        div_le_div_of_nonneg_right hrate habs.le
    _ = C * (|ε| ^ ((3 - 2 * β) / (2 - β)) / |ε| +
          ε ^ 2 * ‖rescaleTrilinear T hε0 σ σ σ‖ / |ε|) := by
        rw [mul_div_assoc, add_div]
    _ = C * (|ε| ^ ((1 - β) / (2 - β)) + |ε| * ‖rescaleTrilinear T hε0 σ σ σ‖) := by
        rw [h1, h2]

/-- **Quantitative Power-Law Refinement of Theorem 1**: adding the residual hypothesis
`ε^2 ‖T_ε(σ,σ,σ)‖ ≤ C_T (|ε|^{(3-2β)/(2-β)} + |ε|^{4 - 2 max(sₕ, sₜ)})` upgrades the
`o_{H^s}(ε)` approximation of Theorem 1 to the explicit power-law rate
`O_{H^s}(|ε|^{(3-2β)/(2-β)} + |ε|^{4 - 2 max(sₕ, sₜ)})`. -/
theorem main_theorem_repaired
    (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) {s : ℝ} (hs1 : 1 ≤ s)
    {sₜ : ℝ}
    {T : EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s →L[ℝ]
      EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s}
    (hT : IsAdmissibleTrilinearOp (gamma M F G H) sₜ T)
    (hT_rate : ∃ C_T ≥ 0, ∀ ε : ℝ, (hε : ε ≠ 0) → |ε| ≤ 1 →
      ε ^ 2 * ‖rescaleTrilinear T hε (kdvSoliton (gamma M F G H) s)
        (kdvSoliton (gamma M F G H) s) (kdvSoliton (gamma M F G H) s)‖ ≤
        C_T * (|ε| ^ ((3 - 2 * β) / (2 - β)) + |ε| ^ (4 - 2 * max sₕ sₜ))) :
    ∃ (ε₀ r : ℝ) (V : ℝ → EvenRealBesselSpace s) (C : ℝ),
      0 < ε₀ ∧ ε₀ ≤ 1 ∧ 0 < r ∧ 0 ≤ C ∧
      V 0 = kdvSoliton (gamma M F G H) s ∧
      ContinuousAt V 0 ∧
      (∀ ε ∈ Set.Ioo (-ε₀) ε₀, (hε : ε ≠ 0) →
        SolvesSolitaryEqGeneral hA hs1 T (waveSpeed M ε)
          ((ε ^ 2) • evenRealDilation s hε (V ε)) ∧
        (∀ V' ∈ Metric.closedBall (kdvSoliton (gamma M F G H) s) r,
          SolvesSolitaryEqGeneral hA hs1 T (waveSpeed M ε)
            ((ε ^ 2) • evenRealDilation s hε V') → V' = V ε) ∧
        ‖V ε - kdvSoliton (gamma M F G H) s‖ ≤
          C * (|ε| ^ ((3 - 2 * β) / (2 - β)) + |ε| ^ (4 - 2 * max sₕ sₜ))) := by
  obtain ⟨ε₀, r, V, C, hε₀, hε₁, hr, hC, hV0, hVcont, hprop⟩ :=
    main_theorem_unconditional hA hs1 hT
  obtain ⟨C_T, hC_T, hTbound⟩ := hT_rate
  refine ⟨ε₀, r, V, C * (1 + C_T), hε₀, hε₁, hr, by positivity, hV0, hVcont, fun ε hε_mem hε0 ↦ ?_⟩
  obtain ⟨hsol, huniq, hrate⟩ := hprop ε hε_mem hε0
  refine ⟨hsol, huniq, ?_⟩
  have hε_le1 : |ε| ≤ 1 := ((abs_lt.mpr hε_mem).le).trans hε₁
  have hTε := hTbound ε hε0 hε_le1
  have h1 : |ε| ^ ((3 - 2 * β) / (2 - β)) +
      ε ^ 2 * ‖rescaleTrilinear T hε0 (kdvSoliton (gamma M F G H) s)
        (kdvSoliton (gamma M F G H) s) (kdvSoliton (gamma M F G H) s)‖ ≤
      (1 + C_T) * (|ε| ^ ((3 - 2 * β) / (2 - β)) + |ε| ^ (4 - 2 * max sₕ sₜ)) := by
    have hnn1 : 0 ≤ |ε| ^ ((3 - 2 * β) / (2 - β)) := Real.rpow_nonneg (abs_nonneg ε) _
    have hnn2 : 0 ≤ |ε| ^ (4 - 2 * max sₕ sₜ) := Real.rpow_nonneg (abs_nonneg ε) _
    nlinarith
  have h2 : C * (|ε| ^ ((3 - 2 * β) / (2 - β)) +
      ε ^ 2 * ‖rescaleTrilinear T hε0 (kdvSoliton (gamma M F G H) s)
        (kdvSoliton (gamma M F G H) s) (kdvSoliton (gamma M F G H) s)‖) ≤
      C * ((1 + C_T) * (|ε| ^ ((3 - 2 * β) / (2 - β)) + |ε| ^ (4 - 2 * max sₕ sₜ))) :=
    mul_le_mul_of_nonneg_left h1 hC
  exact hrate.trans (h2.trans_eq (by ring))

/-- Concrete-application specialization: when `‖T_ε(σ,σ,σ)‖ ≤ C_T` uniformly for `0 < |ε| ≤ 1`,
`V^ε = σ + O_{H^s}(|ε|^{(3 - 2β)/(2 - β)})`. -/
theorem main_theorem_of_soliton_bound
    (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) {s : ℝ} (hs1 : 1 ≤ s)
    {sₜ : ℝ}
    {T : EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s →L[ℝ]
      EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s}
    (hT : IsAdmissibleTrilinearOp (gamma M F G H) sₜ T)
    (hT_bd : ∃ C_T ≥ 0, ∀ ε : ℝ, (hε : ε ≠ 0) → |ε| ≤ 1 →
      ‖rescaleTrilinear T hε (kdvSoliton (gamma M F G H) s)
        (kdvSoliton (gamma M F G H) s) (kdvSoliton (gamma M F G H) s)‖ ≤ C_T) :
    ∃ (ε₀ r : ℝ) (V : ℝ → EvenRealBesselSpace s) (C : ℝ),
      0 < ε₀ ∧ ε₀ ≤ 1 ∧ 0 < r ∧ 0 ≤ C ∧
      V 0 = kdvSoliton (gamma M F G H) s ∧
      ContinuousAt V 0 ∧
      (∀ ε ∈ Set.Ioo (-ε₀) ε₀, (hε : ε ≠ 0) →
        SolvesSolitaryEqGeneral hA hs1 T (waveSpeed M ε)
          ((ε ^ 2) • evenRealDilation s hε (V ε)) ∧
        (∀ V' ∈ Metric.closedBall (kdvSoliton (gamma M F G H) s) r,
          SolvesSolitaryEqGeneral hA hs1 T (waveSpeed M ε)
            ((ε ^ 2) • evenRealDilation s hε V') → V' = V ε) ∧
        ‖V ε - kdvSoliton (gamma M F G H) s‖ ≤ C * |ε| ^ ((3 - 2 * β) / (2 - β))) := by
  obtain ⟨ε₀, r, V, C, hε₀, hε₁, hr, hC, hV0, hVcont, hprop⟩ :=
    main_theorem_unconditional hA hs1 hT
  obtain ⟨C_T, hC_T, hTbound⟩ := hT_bd
  refine ⟨ε₀, r, V, C * (1 + C_T), hε₀, hε₁, hr, by positivity, hV0, hVcont, fun ε hε_mem hε0 ↦ ?_⟩
  obtain ⟨hsol, huniq, hrate⟩ := hprop ε hε_mem hε0
  refine ⟨hsol, huniq, ?_⟩
  have hε_le1 : |ε| ≤ 1 := ((abs_lt.mpr hε_mem).le).trans hε₁
  have hε_rpow := abs_rpow_sq_le_of_abs_le_one hA.beta_lt_one hε_le1
  have hTε := hTbound ε hε0 hε_le1
  have hbound : |ε| ^ ((3 - 2 * β) / (2 - β)) +
      ε ^ 2 * ‖rescaleTrilinear T hε0 (kdvSoliton (gamma M F G H) s)
        (kdvSoliton (gamma M F G H) s) (kdvSoliton (gamma M F G H) s)‖ ≤
      (1 + C_T) * |ε| ^ ((3 - 2 * β) / (2 - β)) := by
    have h1 : ε ^ 2 * ‖rescaleTrilinear T hε0 (kdvSoliton (gamma M F G H) s)
        (kdvSoliton (gamma M F G H) s) (kdvSoliton (gamma M F G H) s)‖ ≤
        C_T * |ε| ^ ((3 - 2 * β) / (2 - β)) :=
      calc ε ^ 2 * _ ≤ ε ^ 2 * C_T := mul_le_mul_of_nonneg_left hTε (sq_nonneg ε)
        _ ≤ |ε| ^ ((3 - 2 * β) / (2 - β)) * C_T := mul_le_mul_of_nonneg_right hε_rpow hC_T
        _ = C_T * |ε| ^ ((3 - 2 * β) / (2 - β)) := mul_comm _ _
    linarith
  have h2 : C * (|ε| ^ ((3 - 2 * β) / (2 - β)) +
      ε ^ 2 * ‖rescaleTrilinear T hε0 (kdvSoliton (gamma M F G H) s)
        (kdvSoliton (gamma M F G H) s) (kdvSoliton (gamma M F G H) s)‖) ≤
      C * ((1 + C_T) * |ε| ^ ((3 - 2 * β) / (2 - β))) :=
    mul_le_mul_of_nonneg_left hbound hC
  exact hrate.trans (h2.trans_eq (by ring))

end ContinuityAndMainTheorem

end Papers.arxiv_2011_09543

end
