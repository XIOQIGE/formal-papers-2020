module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Coey, Lea Kapelevich, Juan Pablo
   Vielma, "Solving natural conic formulations with Hypatia.jl", arXiv:2005.01136,
   https://arxiv.org/abs/2005.01136. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_01136.LogCones

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Log-Determinant Cones, Dual Cones, and Extended Formulations

This module formalizes under standard Lean axioms the log-determinant cone
($\mathcal{K}_{\mathrm{logdet}}$), its dual cone ($\mathcal{K}_{\mathrm{logdet}}^\ast$),
regularity, exact Hilbert duality, the repaired lower-triangular extended formulation, and the
counterexample to `eq:cones:logdet` with symmetric $\Theta$ from Coey, Kapelevich, and Vielma,
*Solving natural conic formulations with Hypatia.jl* (`arXiv:2005.01136`, Subsection 4.6),
while re-exporting `Papers.arxiv_2005_01136.LogCones` (Subsection 4.5).

## Main declarations

- `Papers.arxiv_2005_01136.logDetConeOpen`, `Papers.arxiv_2005_01136.logDetConeSet`,
  `Papers.arxiv_2005_01136.logDetCone`, `Papers.arxiv_2005_01136.logDetDualConeOpen`,
  `Papers.arxiv_2005_01136.logDetDualConeSet`, `Papers.arxiv_2005_01136.logDetDualCone`,
  `Papers.arxiv_2005_01136.innerDual_logDetCone`,
  `Papers.arxiv_2005_01136.isRegular_logDetCone`,
  `Papers.arxiv_2005_01136.tripleVec_vecSymm_mem_logDetCone_iff_exists_lowerTriangular`,
  `Papers.arxiv_2005_01136.logDetConeEF`,
  `Papers.arxiv_2005_01136.not_logDetCone_symmEF_d_two`.

## Source correspondence

- `sections/cones.tex` (, ,
  , lines 280–321): `logDetConeOpen`, `logDetCone`, `logDetDualCone`,
  `innerDual_logDetCone`, `isRegular_logDetCone`,
  `tripleVec_vecSymm_mem_logDetCone_iff_exists_lowerTriangular`, repaired `logDetConeEF`, and
  counterexample `not_logDetCone_symmEF_d_two`.

## Formalization Notes

- In `sections/cones.tex` (, line 320), the extended formulation of
  $\mathcal{K}_{\mathrm{logdet}}$ inherits the symmetric-matrix error from
   by specifying $\Theta = \mathrm{mat}(\theta) \in \mathbb{S}^d$
  instead of a lower-triangular matrix. As proved in `not_logDetCone_symmEF_d_two`, for $d = 2$,
  $u = 0$, $v = 1$, $W = \frac{1}{8}\begin{bmatrix}17 & 16 \\ 16 & 17\end{bmatrix} \succ 0$
  ($\det W = 33/64 < 1$), and symmetric $\Theta = \begin{bmatrix}1 & 1 \\ 1 & 1\end{bmatrix}$,
  all RHS constraints hold while $(u, v, \mathrm{vec}(W)) \notin \mathcal{K}_{\mathrm{logdet}}$.
  Replacing symmetric $\Theta$ by lower-triangular $\Theta$ restores exact equivalence
  (`tripleVec_vecSymm_mem_logDetCone_iff_exists_lowerTriangular`, `logDetConeEF`).
-/

@[expose] public section

open scoped Matrix MatrixOrder

namespace Papers.arxiv_2005_01136

private lemma matSymm_add {d : ℕ} (x y : EuclideanSpace ℝ (Fin (sdim d))) :
    matSymm (x + y) = matSymm x + matSymm y := (matSymmCLM d).map_add x y

private lemma matSymm_smul {d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin (sdim d))) :
    matSymm (c • x) = c • matSymm x := (matSymmCLM d).map_smul c x

private lemma matSymm_neg {d : ℕ} (x : EuclideanSpace ℝ (Fin (sdim d))) :
    matSymm (-x) = -matSymm x := (matSymmCLM d).map_neg x

private lemma matSymm_zero (d : ℕ) :
    matSymm (0 : EuclideanSpace ℝ (Fin (sdim d))) = 0 := (matSymmCLM d).map_zero

/-! ### 2. Log-determinant cone, dual cone, repaired EF, and symmetric-`Θ` counterexample -/

/-- Open generating set of `logDetCone`:
`{(u, v, w) : 0 < v ∧ (matSymm w).PosDef ∧ u ≤ v * Real.log ((1 / v) • matSymm w).det}`. -/
def logDetConeOpen (d : ℕ) : Set (EuclideanSpace ℝ (Fin (2 + sdim d))) :=
  {z | 0 < sndCoord z ∧ (matSymm (restVec z)).PosDef ∧
    fstCoord z ≤ sndCoord z * Real.log ((1 / sndCoord z) • matSymm (restVec z)).det}

/-- Closed carrier set of `logDetCone`, coinciding with `closure (logDetConeOpen d)`. -/
def logDetConeSet (d : ℕ) : Set (EuclideanSpace ℝ (Fin (2 + sdim d))) :=
  {z | (0 < sndCoord z ∧ (matSymm (restVec z)).PosDef ∧
      fstCoord z ≤ sndCoord z * Real.log ((1 / sndCoord z) • matSymm (restVec z)).det) ∨
    (sndCoord z = 0 ∧ fstCoord z ≤ 0 ∧ (matSymm (restVec z)).PosSemidef)}

theorem isClosed_logDetConeSet (d : ℕ) : IsClosed (logDetConeSet d) := by
  rw [← isSeqClosed_iff_isClosed]
  intro z_seq z hz_seq hz_lim
  have hv_lim : Filter.Tendsto (fun n ↦ sndCoord (z_seq n)) Filter.atTop (nhds (sndCoord z)) :=
    (sndCoordCLM (sdim d)).continuous.continuousAt.tendsto.comp hz_lim
  have hu_lim : Filter.Tendsto (fun n ↦ fstCoord (z_seq n)) Filter.atTop (nhds (fstCoord z)) :=
    (fstCoordCLM (sdim d)).continuous.continuousAt.tendsto.comp hz_lim
  have hw_lim : Filter.Tendsto (fun n ↦ matSymm (restVec (z_seq n))) Filter.atTop
      (nhds (matSymm (restVec z))) :=
    ((matSymmCLM d).continuous.comp (restVecCLM (sdim d)).continuous).continuousAt.tendsto.comp
      hz_lim
  have hv_nn : 0 ≤ sndCoord z :=
    ge_of_tendsto hv_lim (Filter.Eventually.of_forall fun n ↦ by
      rcases hz_seq n with ⟨hv, _⟩ | ⟨hv, _⟩ <;> linarith)
  have hw_psd : (matSymm (restVec z)).PosSemidef :=
    isClosed_setOfPred_posSemidef.mem_of_tendsto hw_lim
      (Filter.Eventually.of_forall fun n ↦ by
        rcases hz_seq n with ⟨_, hw, _⟩ | ⟨_, _, hw⟩
        · exact hw.posSemidef
        · exact hw)
  rcases eq_or_lt_of_le hv_nn with hv0 | hv_pos
  · have hbound : ∀ n : ℕ, fstCoord (z_seq n) ≤
        sndCoord (z_seq n) * ((matSymm (restVec (z_seq n))).det - 1) -
          (d : ℝ) * (sndCoord (z_seq n) * Real.log (sndCoord (z_seq n))) := fun n ↦ by
      rcases hz_seq n with ⟨hv_n, hw_n, hu_n⟩ | ⟨hv_n0, hu_n0, _⟩
      · have hdet : ((1 / sndCoord (z_seq n)) • matSymm (restVec (z_seq n))).det =
            (sndCoord (z_seq n))⁻¹ ^ d * (matSymm (restVec (z_seq n))).det := by
          rw [Matrix.det_smul, Fintype.card_fin, one_div]
        rw [hdet, Real.log_mul (pow_pos (inv_pos.mpr hv_n) d).ne' hw_n.det_pos.ne',
          Real.log_pow, Real.log_inv, mul_add] at hu_n
        have hlog : Real.log (matSymm (restVec (z_seq n))).det ≤
            (matSymm (restVec (z_seq n))).det - 1 := Real.log_le_sub_one_of_pos hw_n.det_pos
        nlinarith [mul_le_mul_of_nonneg_left hlog hv_n.le]
      · simp [hv_n0, hu_n0]
    have hrhs_lim : Filter.Tendsto (fun n ↦
        sndCoord (z_seq n) * ((matSymm (restVec (z_seq n))).det - 1) -
          (d : ℝ) * (sndCoord (z_seq n) * Real.log (sndCoord (z_seq n))))
        Filter.atTop (nhds 0) := by
      have hdet_lim : Filter.Tendsto (fun n ↦ (matSymm (restVec (z_seq n))).det)
          Filter.atTop (nhds (matSymm (restVec z)).det) :=
        (continuous_id.matrix_det.tendsto _).comp hw_lim
      have h1 := hv_lim.mul (hdet_lim.sub (tendsto_const_nhds (x := (1 : ℝ))))
      have h2 := (tendsto_const_nhds (x := (d : ℝ))).mul
        (Real.continuous_mul_log.continuousAt.tendsto.comp hv_lim)
      simpa [← hv0] using h1.sub h2
    exact Or.inr ⟨hv0.symm, le_of_tendsto_of_tendsto' hu_lim hrhs_lim hbound, hw_psd⟩
  · have hev_v : ∀ᶠ n in Filter.atTop, 0 < sndCoord (z_seq n) := hv_lim (Ioi_mem_nhds hv_pos)
    have hev_v_half : ∀ᶠ n in Filter.atTop, sndCoord z / 2 < sndCoord (z_seq n) :=
      hv_lim (Ioi_mem_nhds (by linarith))
    have hpd_seq : ∀ᶠ n in Filter.atTop,
        ((1 / sndCoord (z_seq n)) • matSymm (restVec (z_seq n))).PosDef := by
      filter_upwards [hev_v] with n hv_n
      rcases hz_seq n with ⟨_, hw_n, _⟩ | ⟨hv_n0, _⟩
      · exact hw_n.smul (div_pos one_pos hv_n)
      · linarith
    have hw_pd : (matSymm (restVec z)).PosDef := by
      by_contra hnot_pd
      have hscaled_not : ¬ ((1 / sndCoord z) • matSymm (restVec z)).PosDef := fun h ↦ by
        have h1 : matSymm (restVec z) = sndCoord z • ((1 / sndCoord z) • matSymm (restVec z)) := by
          rw [smul_smul, mul_one_div_cancel hv_pos.ne', one_smul]
        exact hnot_pd (h1 ▸ h.smul hv_pos)
      have hscaled_lim : Filter.Tendsto
          (fun n ↦ (1 / sndCoord (z_seq n)) • matSymm (restVec (z_seq n)))
          Filter.atTop (nhds ((1 / sndCoord z) • matSymm (restVec z))) :=
        (((tendsto_const_nhds (x := (1 : ℝ))).div hv_lim hv_pos.ne').smul hw_lim)
      have hblow : Filter.Tendsto (fun n ↦
          -Real.log ((1 / sndCoord (z_seq n)) • matSymm (restVec (z_seq n))).det)
          Filter.atTop Filter.atTop :=
        Matrix.tendsto_neg_log_det_atTop_of_not_posDef hscaled_lim hpd_seq hscaled_not
      let B : ℝ := |fstCoord z| + 1
      have hev_u : ∀ᶠ n in Filter.atTop, fstCoord z - 1 < fstCoord (z_seq n) :=
        hu_lim (Ioi_mem_nhds (by linarith))
      have hev_log : ∀ᶠ n in Filter.atTop, 2 * B / sndCoord z <
          -Real.log ((1 / sndCoord (z_seq n)) • matSymm (restVec (z_seq n))).det :=
        hblow.eventually_gt_atTop (2 * B / sndCoord z)
      obtain ⟨n, hv_n, hu_n, hlog_n⟩ := (hev_v_half.and (hev_u.and hev_log)).exists
      have hv_pos_n : 0 < sndCoord (z_seq n) := by linarith
      rcases hz_seq n with ⟨_, _, hle_n⟩ | ⟨hv_n0, _⟩
      · have hprod : B < sndCoord (z_seq n) *
            (-Real.log ((1 / sndCoord (z_seq n)) • matSymm (restVec (z_seq n))).det) := by
          have h1 : (sndCoord z / 2) * (2 * B / sndCoord z) <
              sndCoord (z_seq n) *
                (-Real.log ((1 / sndCoord (z_seq n)) • matSymm (restVec (z_seq n))).det) :=
            mul_lt_mul' hv_n.le hlog_n (by positivity) (by linarith)
          have heq : (sndCoord z / 2) * (2 * B / sndCoord z) = B := by
            field_simp [hv_pos.ne']
          linarith
        linarith [neg_abs_le (fstCoord z)]
      · linarith
    have hu_lim_rhs : Filter.Tendsto (fun n ↦ sndCoord (z_seq n) *
          Real.log ((1 / sndCoord (z_seq n)) • matSymm (restVec (z_seq n))).det)
        Filter.atTop (nhds (sndCoord z *
          Real.log ((1 / sndCoord z) • matSymm (restVec z)).det)) := by
      have hscaled_pos : 0 < ((1 / sndCoord z) • matSymm (restVec z)).det :=
        (hw_pd.smul (div_pos one_pos hv_pos)).det_pos
      have hscaled_lim : Filter.Tendsto
          (fun n ↦ ((1 / sndCoord (z_seq n)) • matSymm (restVec (z_seq n))).det)
          Filter.atTop (nhds ((1 / sndCoord z) • matSymm (restVec z)).det) :=
        (continuous_id.matrix_det.tendsto _).comp
          (((tendsto_const_nhds (x := (1 : ℝ))).div hv_lim hv_pos.ne').smul hw_lim)
      exact hv_lim.mul ((Real.continuousAt_log hscaled_pos.ne').tendsto.comp hscaled_lim)
    refine Or.inl ⟨hv_pos, hw_pd, le_of_tendsto_of_tendsto hu_lim hu_lim_rhs ?_⟩
    filter_upwards [hev_v] with n hv_n
    rcases hz_seq n with ⟨_, _, hu_n⟩ | ⟨hv_n0, _⟩
    · exact hu_n
    · linarith

theorem closure_logDetConeOpen_eq (d : ℕ) :
    closure (logDetConeOpen d) = logDetConeSet d := by
  refine subset_antisymm (closure_minimal (fun _ h ↦ Or.inl h) (isClosed_logDetConeSet d)) ?_
  intro z hz
  rcases hz with hz_open | ⟨hv0, hu0, hw0⟩
  · exact subset_closure hz_open
  · rw [mem_closure_iff_seq_limit]
    let seq : ℕ → EuclideanSpace ℝ (Fin (2 + sdim d)) := fun n ↦
      tripleVec (fstCoord z) (1 / ((n : ℝ) + 1))
        (vecSymm (matSymm (restVec z) + (1 / ((n : ℝ) + 1)) • (1 : Matrix (Fin d) (Fin d) ℝ)))
    refine ⟨seq, fun n ↦ ?_, ?_⟩
    · have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hsym : (matSymm (restVec z) + (1 / ((n : ℝ) + 1)) •
          (1 : Matrix (Fin d) (Fin d) ℝ)).IsSymm :=
        (isSymm_matSymm _).add (Matrix.isSymm_one.smul _)
      have hpd : (matSymm (restVec z) + (1 / ((n : ℝ) + 1)) •
          (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
        ((Matrix.PosDef.one).smul hε).posSemidef_add hw0
      refine ⟨by simpa [seq] using hε,
        by dsimp only [seq]; rw [restVec_tripleVec, matSymm_vecSymm hsym]; exact hpd, ?_⟩
      simp only [seq, fstCoord_tripleVec, sndCoord_tripleVec, restVec_tripleVec,
        matSymm_vecSymm hsym]
      have hge1 : (1 : Matrix (Fin d) (Fin d) ℝ) ≤
          (1 / (1 / ((n : ℝ) + 1))) • (matSymm (restVec z) +
            (1 / ((n : ℝ) + 1)) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
        rw [Matrix.le_iff]
        have hEq : (1 / (1 / ((n : ℝ) + 1))) • (matSymm (restVec z) +
            (1 / ((n : ℝ) + 1)) • (1 : Matrix (Fin d) (Fin d) ℝ)) -
            (1 : Matrix (Fin d) (Fin d) ℝ) = ((n : ℝ) + 1) • matSymm (restVec z) := by
          rw [smul_add, smul_smul,
            show (1 / (1 / ((n : ℝ) + 1))) * (1 / ((n : ℝ) + 1)) = 1 by field_simp,
            one_smul, add_sub_cancel_right, one_div_one_div]
        rw [hEq]
        exact hw0.smul (by positivity)
      have hdet_ge1 : 1 ≤ ((1 / (1 / ((n : ℝ) + 1))) • (matSymm (restVec z) +
          (1 / ((n : ℝ) + 1)) • (1 : Matrix (Fin d) (Fin d) ℝ))).det := by
        have h := Matrix.PosSemidef.det_le_det
          (Matrix.PosDef.one : (1 : Matrix (Fin d) (Fin d) ℝ).PosDef).posSemidef hge1
        simpa using h
      exact hu0.trans (mul_nonneg hε.le (Real.log_nonneg hdet_ge1))
    · have hz_eq : z = tripleVec (fstCoord z) 0 (vecSymm (matSymm (restVec z))) := by
        rw [vecSymm_matSymm, ← hv0, tripleVec_eta]
      rw [hz_eq]
      have hmat : Filter.Tendsto (fun n : ℕ ↦ matSymm (restVec z) +
          (1 / ((n : ℝ) + 1)) • (1 : Matrix (Fin d) (Fin d) ℝ))
          Filter.atTop (nhds (matSymm (restVec z))) := by
        have h : Filter.Tendsto (fun n : ℕ ↦ matSymm (restVec z) +
            (1 / ((n : ℝ) + 1)) • (1 : Matrix (Fin d) (Fin d) ℝ))
            Filter.atTop (nhds (matSymm (restVec z) +
              (0 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))) :=
          (tendsto_const_nhds (x := matSymm (restVec z))).add
            (tendsto_one_div_add_atTop_nhds_zero_nat.smul
              (tendsto_const_nhds (x := (1 : Matrix (Fin d) (Fin d) ℝ))))
        simpa using h
      have htriple : Filter.Tendsto (fun n : ℕ ↦ (fstCoord z, 1 / ((n : ℝ) + 1),
          vecSymm (matSymm (restVec z) +
            (1 / ((n : ℝ) + 1)) • (1 : Matrix (Fin d) (Fin d) ℝ))))
          Filter.atTop (nhds (fstCoord z, (0 : ℝ), vecSymm (matSymm (restVec z)))) := by
        rw [nhds_prod_eq, nhds_prod_eq]
        exact (tendsto_const_nhds (x := fstCoord z)).prodMk
          (tendsto_one_div_add_atTop_nhds_zero_nat.prodMk
            ((vecSymmCLM d).continuous.continuousAt.tendsto.comp hmat))
      exact (continuous_tripleVec (sdim d)).continuousAt.tendsto.comp htriple

theorem convex_logDetConeOpen (d : ℕ) : Convex ℝ (logDetConeOpen d) := by
  intro x hx y hy a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; simpa using hy
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · rw [add_zero] at hab; subst hab; simpa using hx
  obtain ⟨hxv, hx_pd, hxu⟩ := hx
  obtain ⟨hyv, hy_pd, hyu⟩ := hy
  have hzv : 0 < sndCoord (a • x + b • y) := by
    change 0 < a * sndCoord x + b * sndCoord y
    exact add_pos (mul_pos ha_pos hxv) (mul_pos hb_pos hyv)
  have hz_pd : (matSymm (restVec (a • x + b • y))).PosDef := by
    rw [restVec_add, restVec_smul, restVec_smul, matSymm_add, matSymm_smul, matSymm_smul]
    exact (hx_pd.smul ha_pos).add (hy_pd.smul hb_pos)
  refine ⟨hzv, hz_pd, ?_⟩
  let va : ℝ := a * sndCoord x
  let vb : ℝ := b * sndCoord y
  have hva_pos : 0 < va := mul_pos ha_pos hxv
  have hvb_pos : 0 < vb := mul_pos hb_pos hyv
  have hv_sum : sndCoord (a • x + b • y) = va + vb := rfl
  let ta : ℝ := va / (va + vb)
  let tb : ℝ := vb / (va + vb)
  have hta_nn : 0 ≤ ta := div_nonneg hva_pos.le (add_pos hva_pos hvb_pos).le
  have htb_nn : 0 ≤ tb := div_nonneg hvb_pos.le (add_pos hva_pos hvb_pos).le
  have htab : ta + tb = 1 := by dsimp [ta, tb]; field_simp [(add_pos hva_pos hvb_pos).ne']
  have hcombo : (1 / sndCoord (a • x + b • y)) • matSymm (restVec (a • x + b • y)) =
      ta • ((1 / sndCoord x) • matSymm (restVec x)) +
        tb • ((1 / sndCoord y) • matSymm (restVec y)) := by
    rw [restVec_add, restVec_smul, restVec_smul, matSymm_add, matSymm_smul, matSymm_smul,
      smul_add, smul_smul, smul_smul, smul_smul, smul_smul, hv_sum]
    congr 2
    · dsimp [ta, va]; field_simp [hxv.ne', (add_pos hva_pos hvb_pos).ne']
    · dsimp [tb, vb]; field_simp [hyv.ne', (add_pos hva_pos hvb_pos).ne']
  have hconc := Matrix.log_det_convex_combination_ge
    (hx_pd.smul (div_pos one_pos hxv)) (hy_pd.smul (div_pos one_pos hyv)) hta_nn htb_nn htab
  rw [← hcombo] at hconc
  have hmul := mul_le_mul_of_nonneg_left hconc (add_pos hva_pos hvb_pos).le
  have hleft : (va + vb) * (ta * Real.log ((1 / sndCoord x) • matSymm (restVec x)).det +
      tb * Real.log ((1 / sndCoord y) • matSymm (restVec y)).det) =
      va * Real.log ((1 / sndCoord x) • matSymm (restVec x)).det +
        vb * Real.log ((1 / sndCoord y) • matSymm (restVec y)).det := by
    dsimp [ta, tb]; field_simp [(add_pos hva_pos hvb_pos).ne']
  rw [hleft, ← hv_sum] at hmul
  have hu1 : a * fstCoord x ≤ va * Real.log ((1 / sndCoord x) • matSymm (restVec x)).det := by
    dsimp [va]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hxu ha
  have hu2 : b * fstCoord y ≤ vb * Real.log ((1 / sndCoord y) • matSymm (restVec y)).det := by
    dsimp [vb]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hyu hb
  change a * fstCoord x + b * fstCoord y ≤ _
  linarith

/-- Log-determinant cone $\mathcal{K}_{\mathrm{logdet}} = \mathrm{cl}\{(u, v, w) \in
\mathbb{R} \times \mathbb{R}_{>} \times \mathbb{R}^{\mathrm{sd}(d)} : \mathrm{mat}(w) \succ 0,\,
u \le v \log\det(\mathrm{mat}(w) / v)\}$ (`eq:logdet`, for $d \ge 1$). -/
noncomputable def logDetCone (d : ℕ) (_hd : 0 < d) :
    ProperCone ℝ (EuclideanSpace ℝ (Fin (2 + sdim d))) where
  carrier := closure (logDetConeOpen d)
  add_mem' {a b} ha hb := by
    have hconv : Convex ℝ (closure (logDetConeOpen d)) := (convex_logDetConeOpen d).closure
    have hmid : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b ∈ closure (logDetConeOpen d) :=
      hconv ha hb (by norm_num) (by norm_num) (by norm_num)
    have hsmul : ∀ {c : ℝ} {x : EuclideanSpace ℝ (Fin (2 + sdim d))},
        0 < c → x ∈ closure (logDetConeOpen d) → c • x ∈ closure (logDetConeOpen d) := by
      intro c x hc hx
      rw [closure_logDetConeOpen_eq d] at hx ⊢
      rcases hx with ⟨hv, hpd, hu⟩ | ⟨hv0, hu0, hpsd⟩
      · refine Or.inl ⟨by change 0 < c * sndCoord x; exact mul_pos hc hv, ?_, ?_⟩
        · rw [restVec_smul, matSymm_smul]; exact hpd.smul hc
        · rw [restVec_smul, matSymm_smul, smul_smul,
            show fstCoord (c • x) = c * fstCoord x from rfl,
            show sndCoord (c • x) = c * sndCoord x from rfl]
          have h1 : (1 / (c * sndCoord x)) * c = 1 / sndCoord x := by field_simp [hc.ne', hv.ne']
          rw [h1, mul_assoc]
          exact mul_le_mul_of_nonneg_left hu hc.le
      · refine Or.inr ⟨by change c * sndCoord x = 0; rw [hv0, mul_zero],
          by change c * fstCoord x ≤ 0; exact mul_nonpos_of_nonneg_of_nonpos hc.le hu0, ?_⟩
        rw [restVec_smul, matSymm_smul]; exact hpsd.smul hc.le
    have h2 : (2 : ℝ) • ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) ∈ closure (logDetConeOpen d) :=
      hsmul (by norm_num) hmid
    simpa [smul_add, smul_smul] using h2
  zero_mem' := by
    rw [closure_logDetConeOpen_eq d]
    refine Or.inr ⟨rfl, le_rfl, ?_⟩
    rw [restVec_zero, matSymm_zero]
    exact Matrix.PosSemidef.zero
  smul_mem' c {a} ha := by
    change c • a ∈ closure (logDetConeOpen d)
    rcases eq_or_lt_of_le c.2 with hc0 | hc_pos
    · have hc0' : (c : ℝ) = 0 := hc0.symm
      rw [show (c • a : EuclideanSpace ℝ (Fin (2 + sdim d))) = (c : ℝ) • a from rfl,
        hc0', zero_smul, closure_logDetConeOpen_eq d]
      refine Or.inr ⟨rfl, le_rfl, ?_⟩
      rw [restVec_zero, matSymm_zero]; exact Matrix.PosSemidef.zero
    · change (c : ℝ) • a ∈ closure (logDetConeOpen d)
      rw [closure_logDetConeOpen_eq d] at ha ⊢
      rcases ha with ⟨hv, hpd, hu⟩ | ⟨hv0, hu0, hpsd⟩
      · refine Or.inl ⟨by change 0 < (c : ℝ) * sndCoord a; exact mul_pos hc_pos hv, ?_, ?_⟩
        · rw [restVec_smul, matSymm_smul]; exact hpd.smul hc_pos
        · rw [restVec_smul, matSymm_smul, smul_smul,
            show fstCoord ((c : ℝ) • a) = (c : ℝ) * fstCoord a from rfl,
            show sndCoord ((c : ℝ) • a) = (c : ℝ) * sndCoord a from rfl]
          have h1 : (1 / ((c : ℝ) * sndCoord a)) * (c : ℝ) = 1 / sndCoord a := by
            field_simp [hc_pos.ne', hv.ne']
          rw [h1, mul_assoc]
          exact mul_le_mul_of_nonneg_left hu hc_pos.le
      · refine Or.inr ⟨by change (c : ℝ) * sndCoord a = 0; rw [hv0, mul_zero],
          by change (c : ℝ) * fstCoord a ≤ 0
             exact mul_nonpos_of_nonneg_of_nonpos hc_pos.le hu0, ?_⟩
        rw [restVec_smul, matSymm_smul]; exact hpsd.smul hc_pos.le
  isClosed' := isClosed_closure

lemma logDetCone_def (d : ℕ) (hd : 0 < d) :
    (logDetCone d hd : Set (EuclideanSpace ℝ (Fin (2 + sdim d)))) =
      closure (logDetConeOpen d) := rfl

lemma logDetCone_coe_eq_logDetConeSet (d : ℕ) (hd : 0 < d) :
    (logDetCone d hd : Set (EuclideanSpace ℝ (Fin (2 + sdim d)))) = logDetConeSet d :=
  closure_logDetConeOpen_eq d

@[simp, grind =] lemma mem_logDetCone_iff {d : ℕ} {hd : 0 < d}
    {z : EuclideanSpace ℝ (Fin (2 + sdim d))} :
    z ∈ logDetCone d hd ↔
      (0 < sndCoord z ∧ (matSymm (restVec z)).PosDef ∧
        fstCoord z ≤ sndCoord z * Real.log ((1 / sndCoord z) • matSymm (restVec z)).det) ∨
      (sndCoord z = 0 ∧ fstCoord z ≤ 0 ∧ (matSymm (restVec z)).PosSemidef) := by
  change z ∈ closure (logDetConeOpen d) ↔ _
  rw [closure_logDetConeOpen_eq d]; rfl

lemma tripleVec_vecSymm_mem_logDetCone_iff {d : ℕ} {hd : 0 < d} (u v : ℝ)
    {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.IsSymm) :
    tripleVec u v (vecSymm W) ∈ logDetCone d hd ↔
      (0 < v ∧ W.PosDef ∧ u ≤ v * Real.log ((1 / v) • W).det) ∨
      (v = 0 ∧ u ≤ 0 ∧ W.PosSemidef) := by
  simp [mem_logDetCone_iff, matSymm_vecSymm hW]

/-- Open generating set of `logDetDualCone`:
`{(u, v, w) : u < 0 ∧ (matSymm w).PosDef ∧ u * (Real.log ((-1 / u) • matSymm w).det + d) ≤ v}`. -/
def logDetDualConeOpen (d : ℕ) : Set (EuclideanSpace ℝ (Fin (2 + sdim d))) :=
  {z | fstCoord z < 0 ∧ (matSymm (restVec z)).PosDef ∧
    fstCoord z * (Real.log ((-1 / fstCoord z) • matSymm (restVec z)).det + d) ≤ sndCoord z}

/-- Closed carrier set of `logDetDualCone`, coinciding with `closure (logDetDualConeOpen d)`. -/
def logDetDualConeSet (d : ℕ) : Set (EuclideanSpace ℝ (Fin (2 + sdim d))) :=
  {z | (fstCoord z < 0 ∧ (matSymm (restVec z)).PosDef ∧
      fstCoord z * (Real.log ((-1 / fstCoord z) • matSymm (restVec z)).det + d) ≤ sndCoord z) ∨
    (fstCoord z = 0 ∧ 0 ≤ sndCoord z ∧ (matSymm (restVec z)).PosSemidef)}

theorem isClosed_logDetDualConeSet (d : ℕ) : IsClosed (logDetDualConeSet d) := by
  rw [← isSeqClosed_iff_isClosed]
  intro z_seq z hz_seq hz_lim
  have hu_lim : Filter.Tendsto (fun n ↦ fstCoord (z_seq n)) Filter.atTop (nhds (fstCoord z)) :=
    (fstCoordCLM (sdim d)).continuous.continuousAt.tendsto.comp hz_lim
  have hv_lim : Filter.Tendsto (fun n ↦ sndCoord (z_seq n)) Filter.atTop (nhds (sndCoord z)) :=
    (sndCoordCLM (sdim d)).continuous.continuousAt.tendsto.comp hz_lim
  have hw_lim : Filter.Tendsto (fun n ↦ matSymm (restVec (z_seq n))) Filter.atTop
      (nhds (matSymm (restVec z))) :=
    ((matSymmCLM d).continuous.comp (restVecCLM (sdim d)).continuous).continuousAt.tendsto.comp
      hz_lim
  have hu_np : fstCoord z ≤ 0 :=
    le_of_tendsto hu_lim (Filter.Eventually.of_forall fun n ↦ by
      rcases hz_seq n with ⟨hu, _⟩ | ⟨hu, _⟩ <;> linarith)
  have hw_psd : (matSymm (restVec z)).PosSemidef :=
    isClosed_setOfPred_posSemidef.mem_of_tendsto hw_lim
      (Filter.Eventually.of_forall fun n ↦ by
        rcases hz_seq n with ⟨_, hw, _⟩ | ⟨_, _, hw⟩
        · exact hw.posSemidef
        · exact hw)
  rcases eq_or_lt_of_le hu_np with hu0 | hu_neg
  · have hbound : ∀ n : ℕ,
        (d : ℝ) * ((-fstCoord (z_seq n)) * Real.log (-fstCoord (z_seq n))) -
          (-fstCoord (z_seq n)) * ((matSymm (restVec (z_seq n))).det - 1 + d) ≤
          sndCoord (z_seq n) := fun n ↦ by
      rcases hz_seq n with ⟨hu_n, hw_n, hv_n⟩ | ⟨hu_n0, hv_n0, _⟩
      · have hpos : 0 < -fstCoord (z_seq n) := neg_pos.mpr hu_n
        have hdet : ((-1 / fstCoord (z_seq n)) • matSymm (restVec (z_seq n))).det =
            (-fstCoord (z_seq n))⁻¹ ^ d * (matSymm (restVec (z_seq n))).det := by
          rw [Matrix.det_smul, Fintype.card_fin]; congr 2; ring
        rw [hdet, Real.log_mul (pow_pos (inv_pos.mpr hpos) d).ne' hw_n.det_pos.ne',
          Real.log_pow, Real.log_inv] at hv_n
        have hlog : Real.log (matSymm (restVec (z_seq n))).det ≤
            (matSymm (restVec (z_seq n))).det - 1 := Real.log_le_sub_one_of_pos hw_n.det_pos
        nlinarith [mul_le_mul_of_nonneg_left hlog hpos.le]
      · simp [hu_n0, hv_n0]
    have hlhs_lim : Filter.Tendsto (fun n ↦
        (d : ℝ) * ((-fstCoord (z_seq n)) * Real.log (-fstCoord (z_seq n))) -
          (-fstCoord (z_seq n)) * ((matSymm (restVec (z_seq n))).det - 1 + d))
        Filter.atTop (nhds 0) := by
      have hdet_lim : Filter.Tendsto (fun n ↦ (matSymm (restVec (z_seq n))).det)
          Filter.atTop (nhds (matSymm (restVec z)).det) :=
        (continuous_id.matrix_det.tendsto _).comp hw_lim
      have h1 := (tendsto_const_nhds (x := (d : ℝ))).mul
        ((Real.continuous_mul_log.continuousAt.tendsto).comp hu_lim.neg)
      have h2 := hu_lim.neg.mul
        ((hdet_lim.sub (tendsto_const_nhds (x := (1 : ℝ)))).add
          (tendsto_const_nhds (x := (d : ℝ))))
      simpa [hu0] using h1.sub h2
    exact Or.inr ⟨hu0, le_of_tendsto_of_tendsto' hlhs_lim hv_lim hbound, hw_psd⟩
  · have hev_u : ∀ᶠ n in Filter.atTop, fstCoord (z_seq n) < 0 := hu_lim (Iio_mem_nhds hu_neg)
    have hev_u_half : ∀ᶠ n in Filter.atTop, fstCoord (z_seq n) < fstCoord z / 2 :=
      hu_lim (Iio_mem_nhds (by linarith))
    have hpd_seq : ∀ᶠ n in Filter.atTop,
        ((-1 / fstCoord (z_seq n)) • matSymm (restVec (z_seq n))).PosDef := by
      filter_upwards [hev_u] with n hu_n
      rcases hz_seq n with ⟨_, hw_n, _⟩ | ⟨hu_n0, _⟩
      · exact hw_n.smul (div_pos_of_neg_of_neg (by norm_num) hu_n)
      · linarith
    have hw_pd : (matSymm (restVec z)).PosDef := by
      by_contra hnot_pd
      have hscaled_not : ¬ ((-1 / fstCoord z) • matSymm (restVec z)).PosDef := fun h ↦ by
        have h1 : matSymm (restVec z) =
            (-fstCoord z) • ((-1 / fstCoord z) • matSymm (restVec z)) := by
          rw [smul_smul]; field_simp [hu_neg.ne]
          exact (one_smul ℝ (matSymm (restVec z))).symm
        exact hnot_pd (h1 ▸ h.smul (neg_pos.mpr hu_neg))
      have hscaled_lim : Filter.Tendsto
          (fun n ↦ (-1 / fstCoord (z_seq n)) • matSymm (restVec (z_seq n)))
          Filter.atTop (nhds ((-1 / fstCoord z) • matSymm (restVec z))) :=
        (((tendsto_const_nhds (x := (-1 : ℝ))).div hu_lim hu_neg.ne).smul hw_lim)
      have hblow : Filter.Tendsto (fun n ↦
          -Real.log ((-1 / fstCoord (z_seq n)) • matSymm (restVec (z_seq n))).det)
          Filter.atTop Filter.atTop :=
        Matrix.tendsto_neg_log_det_atTop_of_not_posDef hscaled_lim hpd_seq hscaled_not
      let B : ℝ := |sndCoord z| + 1
      have hev_v : ∀ᶠ n in Filter.atTop, sndCoord (z_seq n) < sndCoord z + 1 :=
        hv_lim (Iio_mem_nhds (by linarith))
      have hev_log : ∀ᶠ n in Filter.atTop, 2 * B / (-fstCoord z) + d <
          -Real.log ((-1 / fstCoord (z_seq n)) • matSymm (restVec (z_seq n))).det :=
        hblow.eventually_gt_atTop (2 * B / (-fstCoord z) + d)
      obtain ⟨n, hu_n, hv_n, hlog_n⟩ := (hev_u_half.and (hev_v.and hev_log)).exists
      have hu_neg_n : fstCoord (z_seq n) < 0 := by linarith
      rcases hz_seq n with ⟨_, _, hle_n⟩ | ⟨hu_n0, _⟩
      · have hprod : B < (-fstCoord (z_seq n)) *
            (-Real.log ((-1 / fstCoord (z_seq n)) • matSymm (restVec (z_seq n))).det - d) := by
          have hB_nn : 0 ≤ 2 * B / (-fstCoord z) :=
            div_nonneg (mul_nonneg zero_le_two (by dsimp [B]; positivity)) (neg_pos.mpr hu_neg).le
          have h1 : (-fstCoord z / 2) * (2 * B / (-fstCoord z)) < (-fstCoord (z_seq n)) *
              (-Real.log ((-1 / fstCoord (z_seq n)) • matSymm (restVec (z_seq n))).det - d) :=
            mul_lt_mul' (by linarith) (by linarith) hB_nn (neg_pos.mpr hu_neg_n)
          have heq : (-fstCoord z / 2) * (2 * B / (-fstCoord z)) = B := by
            field_simp [hu_neg.ne]
          linarith
        have hpos_eq : (-fstCoord (z_seq n)) *
            (-Real.log ((-1 / fstCoord (z_seq n)) • matSymm (restVec (z_seq n))).det - d) =
            fstCoord (z_seq n) *
              (Real.log ((-1 / fstCoord (z_seq n)) • matSymm (restVec (z_seq n))).det + d) := by
          ring
        linarith [le_abs_self (sndCoord z)]
      · linarith
    have hlhs_lim : Filter.Tendsto (fun n ↦ fstCoord (z_seq n) *
          (Real.log ((-1 / fstCoord (z_seq n)) • matSymm (restVec (z_seq n))).det + d))
        Filter.atTop (nhds (fstCoord z *
          (Real.log ((-1 / fstCoord z) • matSymm (restVec z)).det + d))) := by
      have hscaled_pos : 0 < ((-1 / fstCoord z) • matSymm (restVec z)).det :=
        (hw_pd.smul (div_pos_of_neg_of_neg (by norm_num) hu_neg)).det_pos
      have hscaled_lim : Filter.Tendsto
          (fun n ↦ ((-1 / fstCoord (z_seq n)) • matSymm (restVec (z_seq n))).det)
          Filter.atTop (nhds ((-1 / fstCoord z) • matSymm (restVec z)).det) :=
        (continuous_id.matrix_det.tendsto _).comp
          (((tendsto_const_nhds (x := (-1 : ℝ))).div hu_lim hu_neg.ne).smul hw_lim)
      exact hu_lim.mul (((Real.continuousAt_log hscaled_pos.ne').tendsto.comp
        hscaled_lim).add (tendsto_const_nhds (x := (d : ℝ))))
    refine Or.inl ⟨hu_neg, hw_pd, le_of_tendsto_of_tendsto hlhs_lim hv_lim ?_⟩
    filter_upwards [hev_u] with n hu_n
    rcases hz_seq n with ⟨_, _, hv_n⟩ | ⟨hu_n0, _⟩
    · exact hv_n
    · linarith

theorem closure_logDetDualConeOpen_eq (d : ℕ) :
    closure (logDetDualConeOpen d) = logDetDualConeSet d := by
  refine subset_antisymm
    (closure_minimal (fun _ h ↦ Or.inl h) (isClosed_logDetDualConeSet d)) ?_
  intro z hz
  rcases hz with hz_open | ⟨hu0, hv0, hw0⟩
  · exact subset_closure hz_open
  · rw [mem_closure_iff_seq_limit]
    let seq : ℕ → EuclideanSpace ℝ (Fin (2 + sdim d)) := fun n ↦
      tripleVec (-1 / ((n : ℝ) + 1)) (sndCoord z)
        (vecSymm (matSymm (restVec z) + (1 / ((n : ℝ) + 1)) • (1 : Matrix (Fin d) (Fin d) ℝ)))
    refine ⟨seq, fun n ↦ ?_, ?_⟩
    · have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hneg_eps : (-1 : ℝ) / ((n : ℝ) + 1) < 0 := by
        simpa [neg_div] using neg_lt_zero.mpr hε
      have hsym : (matSymm (restVec z) + (1 / ((n : ℝ) + 1)) •
          (1 : Matrix (Fin d) (Fin d) ℝ)).IsSymm :=
        (isSymm_matSymm _).add (Matrix.isSymm_one.smul _)
      have hpd : (matSymm (restVec z) + (1 / ((n : ℝ) + 1)) •
          (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
        ((Matrix.PosDef.one).smul hε).posSemidef_add hw0
      refine ⟨by simpa [seq] using hneg_eps,
        by dsimp only [seq]; rw [restVec_tripleVec, matSymm_vecSymm hsym]; exact hpd, ?_⟩
      simp only [seq, fstCoord_tripleVec, sndCoord_tripleVec, restVec_tripleVec,
        matSymm_vecSymm hsym]
      have hge1 : (1 : Matrix (Fin d) (Fin d) ℝ) ≤
          (-1 / (-1 / ((n : ℝ) + 1))) • (matSymm (restVec z) +
            (1 / ((n : ℝ) + 1)) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
        rw [Matrix.le_iff]
        have h1 : (-1 / (-1 / ((n : ℝ) + 1))) = ((n : ℝ) + 1) := by field_simp
        rw [h1, smul_add, smul_smul, show ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)) = 1 by field_simp,
          one_smul, add_sub_cancel_right]
        exact hw0.smul (by positivity)
      have hdet_ge1 : 1 ≤ ((-1 / (-1 / ((n : ℝ) + 1))) • (matSymm (restVec z) +
          (1 / ((n : ℝ) + 1)) • (1 : Matrix (Fin d) (Fin d) ℝ))).det := by
        have h := Matrix.PosSemidef.det_le_det
          (Matrix.PosDef.one : (1 : Matrix (Fin d) (Fin d) ℝ).PosDef).posSemidef hge1
        simpa using h
      have hnonneg : 0 ≤ Real.log ((-1 / (-1 / ((n : ℝ) + 1))) • (matSymm (restVec z) +
          (1 / ((n : ℝ) + 1)) • (1 : Matrix (Fin d) (Fin d) ℝ))).det + d :=
        add_nonneg (Real.log_nonneg hdet_ge1) (Nat.cast_nonneg d)
      exact (mul_nonpos_of_nonpos_of_nonneg hneg_eps.le hnonneg).trans hv0
    · have hz_eq : z = tripleVec 0 (sndCoord z) (vecSymm (matSymm (restVec z))) := by
        rw [vecSymm_matSymm, ← hu0, tripleVec_eta]
      rw [hz_eq]
      have hneg : Filter.Tendsto (fun n : ℕ ↦ (-1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) := by
        have h : Filter.Tendsto (fun n : ℕ ↦ -(1 / ((n : ℝ) + 1))) Filter.atTop (nhds (-(0 : ℝ))) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.neg
        simpa [neg_div] using h
      have hmat : Filter.Tendsto (fun n : ℕ ↦ matSymm (restVec z) +
          (1 / ((n : ℝ) + 1)) • (1 : Matrix (Fin d) (Fin d) ℝ))
          Filter.atTop (nhds (matSymm (restVec z))) := by
        have h : Filter.Tendsto (fun n : ℕ ↦ matSymm (restVec z) +
            (1 / ((n : ℝ) + 1)) • (1 : Matrix (Fin d) (Fin d) ℝ))
            Filter.atTop (nhds (matSymm (restVec z) +
              (0 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))) :=
          (tendsto_const_nhds (x := matSymm (restVec z))).add
            (tendsto_one_div_add_atTop_nhds_zero_nat.smul
              (tendsto_const_nhds (x := (1 : Matrix (Fin d) (Fin d) ℝ))))
        simpa using h
      have htriple : Filter.Tendsto (fun n : ℕ ↦ ((-1 : ℝ) / ((n : ℝ) + 1), sndCoord z,
          vecSymm (matSymm (restVec z) +
            (1 / ((n : ℝ) + 1)) • (1 : Matrix (Fin d) (Fin d) ℝ))))
          Filter.atTop (nhds ((0 : ℝ), sndCoord z, vecSymm (matSymm (restVec z)))) := by
        rw [nhds_prod_eq, nhds_prod_eq]
        exact hneg.prodMk ((tendsto_const_nhds (x := sndCoord z)).prodMk
          ((vecSymmCLM d).continuous.continuousAt.tendsto.comp hmat))
      exact (continuous_tripleVec (sdim d)).continuousAt.tendsto.comp htriple

private theorem mem_innerDual_logDetCone_iff_mem_logDetDualConeSet {d : ℕ} {hd : 0 < d}
    {z : EuclideanSpace ℝ (Fin (2 + sdim d))} :
    z ∈ ProperCone.innerDual (logDetCone d hd : Set (EuclideanSpace ℝ (Fin (2 + sdim d)))) ↔
      z ∈ logDetDualConeSet d := by
  rw [ProperCone.mem_innerDual]
  let Z : Matrix (Fin d) (Fin d) ℝ := matSymm (restVec z)
  have hZ_symm : Z.IsSymm := isSymm_matSymm _
  refine ⟨fun hz ↦ ?_, fun hz x hx ↦ ?_⟩
  · have hu : fstCoord z ≤ 0 := by
      have hmem : tripleVec (-1) 0 (0 : EuclideanSpace ℝ (Fin (sdim d))) ∈ logDetCone d hd := by
        rw [mem_logDetCone_iff]
        refine Or.inr ⟨rfl, by norm_num, ?_⟩
        rw [restVec_tripleVec, matSymm_zero]
        exact Matrix.PosSemidef.zero
      have h0 := hz hmem
      rw [← tripleVec_eta z, inner_tripleVec] at h0
      change 0 ≤ -1 * fstCoord z + 0 * sndCoord z + inner ℝ 0 (restVec z) at h0
      rw [zero_mul, inner_zero_left, add_zero, add_zero] at h0
      linarith
    have hZ_psd : Z.PosSemidef := by
      rw [← vecSymm_mem_psdVecCone_iff hZ_symm, ← innerDual_psdVecCone d,
        ProperCone.mem_innerDual]
      intro w hw
      have hmem : tripleVec 0 0 w ∈ logDetCone d hd := by
        rw [mem_logDetCone_iff, restVec_tripleVec]
        exact Or.inr ⟨rfl, le_rfl, mem_psdVecCone_iff.mp hw⟩
      have h0 := hz hmem
      rw [← tripleVec_eta z, inner_tripleVec, zero_mul, zero_mul, zero_add, zero_add,
        ← vecSymm_matSymm (restVec z)] at h0
      exact h0
    rcases eq_or_lt_of_le hu with hu0 | hu_neg
    · have hv : 0 ≤ sndCoord z := by
        by_contra hlt; push Not at hlt
        let ε : ℝ := (-sndCoord z) / (2 * (|Z.trace| + 1))
        have hε_pos : 0 < ε := div_pos (neg_pos.mpr hlt) (by positivity)
        let x : EuclideanSpace ℝ (Fin (2 + sdim d)) :=
          tripleVec (d * Real.log ε) 1 (vecSymm (ε • (1 : Matrix (Fin d) (Fin d) ℝ)))
        have hsym1 : (ε • (1 : Matrix (Fin d) (Fin d) ℝ)).IsSymm := Matrix.isSymm_one.smul ε
        have hx_mem : x ∈ logDetCone d hd := by
          rw [tripleVec_vecSymm_mem_logDetCone_iff _ _ hsym1]
          refine Or.inl ⟨zero_lt_one, Matrix.PosDef.one.smul hε_pos, ?_⟩
          rw [one_div_one, one_smul, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one,
            Real.log_pow, one_mul]
        have h0 := hz hx_mem
        rw [← tripleVec_eta z, inner_tripleVec, hu0, mul_zero, zero_add] at h0
        change 0 ≤ 1 * sndCoord z + inner ℝ (vecSymm (ε • (1 : Matrix (Fin d) (Fin d) ℝ)))
          (restVec z) at h0
        rw [one_mul, ← vecSymm_matSymm (restVec z), inner_vecSymm_eq_trace hsym1 hZ_symm,
          Matrix.transpose_smul, Matrix.transpose_one] at h0
        have htr : (ε • (1 : Matrix (Fin d) (Fin d) ℝ) * Z).trace = ε * Z.trace := by
          rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
        rw [htr] at h0
        have hprod : ε * Z.trace ≤ (-sndCoord z) / 2 := by
          have : Z.trace ≤ |Z.trace| + 1 := by linarith [le_abs_self Z.trace]
          calc ε * Z.trace ≤ ε * (|Z.trace| + 1) := mul_le_mul_of_nonneg_left this hε_pos.le
            _ = (-sndCoord z) / 2 := by dsimp [ε]; field_simp
        linarith
      exact Or.inr ⟨hu0, hv, hZ_psd⟩
    · have hZ_pd : Z.PosDef := by
        by_contra hnot
        have hdet0 : Z.det = 0 := by
          by_contra hne; exact hnot (hZ_psd.posDef_iff_det_ne_zero.mpr hne)
        have hH : Z.IsHermitian := hZ_symm
        let U : Matrix (Fin d) (Fin d) ℝ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
        let μ : Fin d → ℝ := hH.eigenvalues
        have hU_mul : U * Uᵀ = 1 := by
          simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
            using Unitary.coe_mul_star_self hH.eigenvectorUnitary
        have hU_mul' : Uᵀ * U = 1 := by
          simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
            using Unitary.coe_star_mul_self hH.eigenvectorUnitary
        have hspec : Z = U * Matrix.diagonal μ * Uᵀ := by
          simpa [U, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
            Matrix.conjTranspose_eq_transpose_of_trivial] using hH.spectral_theorem
        have hdet_prod : Z.det = ∏ i : Fin d, μ i := by
          simpa [μ] using hH.det_eq_prod_eigenvalues
        rw [hdet0] at hdet_prod
        obtain ⟨i₀, _, hi₀⟩ := Finset.prod_eq_zero_iff.mp hdet_prod.symm
        let T : ℝ := Real.exp ((|Z.trace| + |sndCoord z| + 1) / (-fstCoord z))
        let lam : Fin d → ℝ := fun i ↦ if i = i₀ then T else 1
        have hlam_pos : ∀ i : Fin d, 0 < lam i := fun i ↦ by
          dsimp [lam]; split_ifs <;> [exact Real.exp_pos _; exact zero_lt_one]
        let X : Matrix (Fin d) (Fin d) ℝ := U * Matrix.diagonal lam * Uᵀ
        have hX_symm : X.IsSymm := by
          rw [Matrix.IsSymm]
          simp only [X, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.transpose_transpose,
            Matrix.mul_assoc]
        have hX_pd : X.PosDef := by
          have hU_det : U.det ≠ 0 := by
            intro h0
            have h1 := congrArg Matrix.det hU_mul
            rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
            exact zero_ne_one h1
          have hU_inj : Function.Injective U.vecMul :=
            Matrix.vecMul_injective_of_isUnit
              ((Matrix.isUnit_iff_isUnit_det U).mpr (isUnit_iff_ne_zero.mpr hU_det))
          have hd_pd : (Matrix.diagonal lam).PosDef := Matrix.PosDef.diagonal hlam_pos
          have hmul := hd_pd.mul_mul_conjTranspose_same hU_inj
          simpa [X, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using hmul
        have hX_det : X.det = T := by
          have hUdet : U.det * Uᵀ.det = 1 := by
            rw [← Matrix.det_mul, hU_mul, Matrix.det_one]
          calc X.det = U.det * (Matrix.diagonal lam).det * Uᵀ.det := by
                simp only [X, Matrix.det_mul]
            _ = (U.det * Uᵀ.det) * ∏ i : Fin d, lam i := by rw [Matrix.det_diagonal]; ring
            _ = T := by
                rw [hUdet, one_mul, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
                have h1 : (∏ j ∈ Finset.univ.erase i₀, lam j) = 1 :=
                  Finset.prod_eq_one fun j hj ↦ by
                  dsimp [lam]; split_ifs with h
                  · exact False.elim (Finset.ne_of_mem_erase hj h)
                  · rfl
                rw [h1, mul_one]; simp [lam]
        have hx_mem : tripleVec (Real.log T) 1 (vecSymm X) ∈ logDetCone d hd := by
          rw [tripleVec_vecSymm_mem_logDetCone_iff _ _ hX_symm]
          exact Or.inl ⟨zero_lt_one, hX_pd, by rw [one_div_one, one_smul, hX_det, one_mul]⟩
        have h0 := hz hx_mem
        rw [← tripleVec_eta z, inner_tripleVec] at h0
        change 0 ≤ Real.log T * fstCoord z + 1 * sndCoord z +
          inner ℝ (vecSymm X) (restVec z) at h0
        rw [one_mul, ← vecSymm_matSymm (restVec z), inner_vecSymm_eq_trace hX_symm hZ_symm,
          hX_symm.eq] at h0
        have htr_le : (X * Z).trace ≤ |Z.trace| := by
          have hdiag_spec : Uᵀ * Z * U = Matrix.diagonal μ := by
            calc Uᵀ * Z * U = Uᵀ * (U * Matrix.diagonal μ * Uᵀ) * U := by rw [← hspec]
              _ = (Uᵀ * U) * Matrix.diagonal μ * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
              _ = Matrix.diagonal μ := by rw [hU_mul', Matrix.one_mul, Matrix.mul_one]
          have htr1 : (X * Z).trace = ∑ i : Fin d, lam i * μ i := by
            have hcyc : (X * Z).trace = (Matrix.diagonal lam * (Uᵀ * Z * U)).trace := by
              calc (U * Matrix.diagonal lam * Uᵀ * Z).trace
                  = ((U * Matrix.diagonal lam) * (Uᵀ * Z)).trace := by simp only [Matrix.mul_assoc]
                _ = (Uᵀ * Z * (U * Matrix.diagonal lam)).trace := Matrix.trace_mul_comm _ _
                _ = ((Uᵀ * Z * U) * Matrix.diagonal lam).trace := by simp only [Matrix.mul_assoc]
                _ = (Matrix.diagonal lam * (Uᵀ * Z * U)).trace := Matrix.trace_mul_comm _ _
            rw [hcyc, hdiag_spec, Matrix.diagonal_mul_diagonal]
            simp [Matrix.trace_diagonal]
          have htrZ : Z.trace = ∑ i : Fin d, μ i := by
            calc Z.trace = (U * Uᵀ * Z).trace := by rw [hU_mul, Matrix.one_mul]
              _ = (Uᵀ * Z * U).trace := by
                  rw [Matrix.mul_assoc, Matrix.trace_mul_comm U (Uᵀ * Z), Matrix.mul_assoc]
              _ = ∑ i : Fin d, μ i := by rw [hdiag_spec, Matrix.trace_diagonal]
          rw [htr1, htrZ, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hi₀, mul_zero, zero_add]
          have hsum_erase : (∑ j ∈ Finset.univ.erase i₀, lam j * μ j) =
              ∑ j ∈ Finset.univ.erase i₀, μ j :=
            Finset.sum_congr rfl fun j hj ↦ by
              dsimp [lam]; split_ifs with h
              · exact False.elim (Finset.ne_of_mem_erase hj h)
              · exact one_mul _
          rw [hsum_erase]
          calc ∑ j ∈ Finset.univ.erase i₀, μ j
              ≤ 0 + ∑ j ∈ Finset.univ.erase i₀, μ j := by linarith
            _ ≤ |0 + ∑ j ∈ Finset.univ.erase i₀, μ j| := le_abs_self _
        have hlog : Real.log T * fstCoord z = -(|Z.trace| + |sndCoord z| + 1) := by
          dsimp [T]; rw [Real.log_exp]; field_simp [hu_neg.ne]
        linarith [le_abs_self (sndCoord z)]
      refine Or.inl ⟨hu_neg, hZ_pd, ?_⟩
      let S : Matrix (Fin d) (Fin d) ℝ := (-1 / fstCoord z) • Z
      have hS_pd : S.PosDef := hZ_pd.smul (div_pos_of_neg_of_neg (by norm_num) hu_neg)
      have hSinv_symm : S⁻¹.IsSymm := hS_pd.inv.isHermitian.isSymm
      have hx_mem : tripleVec (Real.log S⁻¹.det) 1 (vecSymm S⁻¹) ∈ logDetCone d hd := by
        rw [tripleVec_vecSymm_mem_logDetCone_iff _ _ hSinv_symm]
        exact Or.inl ⟨zero_lt_one, hS_pd.inv, by rw [one_div_one, one_smul, one_mul]⟩
      have h0 := hz hx_mem
      rw [← tripleVec_eta z, inner_tripleVec] at h0
      change 0 ≤ Real.log S⁻¹.det * fstCoord z + 1 * sndCoord z +
        inner ℝ (vecSymm S⁻¹) (restVec z) at h0
      rw [one_mul, ← vecSymm_matSymm (restVec z), inner_vecSymm_eq_trace hSinv_symm hZ_symm,
        hSinv_symm.eq] at h0
      have htr : (S⁻¹ * Z).trace = (-fstCoord z) * d := by
        have hZ_eq : Z = (-fstCoord z) • S := by
          dsimp [S]; rw [smul_smul]; field_simp [hu_neg.ne]; exact (one_smul _ _).symm
        rw [hZ_eq, Matrix.mul_smul,
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hS_pd.det_pos.ne'),
          Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
      have hdet_inv : Real.log S⁻¹.det = -Real.log S.det := by
        rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, Real.log_inv]
      rw [htr, hdet_inv] at h0
      linarith
  · rw [SetLike.mem_coe, mem_logDetCone_iff] at hx
    rcases hz with ⟨hz_u, hz_W, hz_v⟩ | ⟨hz_u0, hz_v0, hz_W⟩
    · rcases hx with ⟨hx_v, hx_W, hx_u⟩ | ⟨hx_v0, hx_u0, hx_W⟩
      · rw [← tripleVec_eta x, ← tripleVec_eta z, inner_tripleVec,
          ← vecSymm_matSymm (restVec x), ← vecSymm_matSymm (restVec z),
          inner_vecSymm_eq_trace (isSymm_matSymm _) hZ_symm, (isSymm_matSymm (restVec x)).eq]
        have hneg_u : 0 < -fstCoord z := neg_pos.mpr hz_u
        let X : Matrix (Fin d) (Fin d) ℝ := (1 / sndCoord x) • matSymm (restVec x)
        let Zs : Matrix (Fin d) (Fin d) ℝ := (-1 / fstCoord z) • Z
        have hX_pd : X.PosDef := hx_W.smul (div_pos one_pos hx_v)
        have hZs_pd : Zs.PosDef := hz_W.smul (div_pos_of_neg_of_neg (by norm_num) hz_u)
        have htan := Matrix.log_det_le_add_trace_mul_sub hZs_pd.inv hX_pd
        have hinv_det : Real.log Zs⁻¹.det = -Real.log Zs.det := by
          rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, Real.log_inv]
        have htr_sub : (Zs⁻¹⁻¹ * (X - Zs⁻¹)).trace = (X * Zs).trace - d := by
          rw [Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hZs_pd.det_pos.ne'),
            Matrix.mul_sub, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hZs_pd.det_pos.ne'),
            Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, Matrix.trace_mul_comm]
        rw [hinv_det, htr_sub] at htan
        have htr_scale : (sndCoord x * (-fstCoord z)) * (X * Zs).trace =
            (matSymm (restVec x) * Z).trace := by
          dsimp [X, Zs]
          rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
            smul_eq_mul]
          field_simp [hx_v.ne', hz_u.ne]
        have hmul := mul_le_mul_of_nonneg_left htan (mul_pos hx_v hneg_u).le
        have hmul' : (sndCoord x * (-fstCoord z)) * Real.log X.det ≤
            (sndCoord x * (-fstCoord z)) * (-Real.log Zs.det - d) +
              (matSymm (restVec x) * Z).trace := by
          calc (sndCoord x * (-fstCoord z)) * Real.log X.det
              ≤ (sndCoord x * (-fstCoord z)) * (-Real.log Zs.det + ((X * Zs).trace - d)) := hmul
            _ = (sndCoord x * (-fstCoord z)) * (-Real.log Zs.det - d) +
                  (sndCoord x * (-fstCoord z)) * (X * Zs).trace := by ring
            _ = (sndCoord x * (-fstCoord z)) * (-Real.log Zs.det - d) +
                  (matSymm (restVec x) * Z).trace := by rw [htr_scale]
        have h1 : fstCoord x * (-fstCoord z) ≤ (sndCoord x * Real.log X.det) * (-fstCoord z) :=
          mul_le_mul_of_nonneg_right hx_u hneg_u.le
        have h2 : (-sndCoord z) * sndCoord x ≤ (-fstCoord z * (Real.log Zs.det + d)) * sndCoord x :=
          mul_le_mul_of_nonneg_right (by linarith) hx_v.le
        linarith
      · rw [← tripleVec_eta x, ← tripleVec_eta z, inner_tripleVec, hx_v0, zero_mul, add_zero,
          ← vecSymm_matSymm (restVec x), ← vecSymm_matSymm (restVec z),
          inner_vecSymm_eq_trace (isSymm_matSymm _) hZ_symm, (isSymm_matSymm (restVec x)).eq]
        have h1 : 0 ≤ fstCoord x * fstCoord z := mul_nonneg_of_nonpos_of_nonpos hx_u0 hz_u.le
        have h2 : 0 ≤ (matSymm (restVec x) * Z).trace :=
          hx_W.trace_mul_nonneg hz_W.posSemidef
        linarith
    · rcases hx with ⟨hx_v, hx_W, _⟩ | ⟨hx_v0, _, hx_W⟩
      · rw [← tripleVec_eta x, ← tripleVec_eta z, inner_tripleVec, hz_u0, mul_zero, zero_add,
          ← vecSymm_matSymm (restVec x), ← vecSymm_matSymm (restVec z),
          inner_vecSymm_eq_trace (isSymm_matSymm _) hZ_symm, (isSymm_matSymm (restVec x)).eq]
        have h1 : 0 ≤ sndCoord x * sndCoord z := mul_nonneg hx_v.le hz_v0
        have h2 : 0 ≤ (matSymm (restVec x) * Z).trace := hx_W.posSemidef.trace_mul_nonneg hz_W
        linarith
      · rw [← tripleVec_eta x, ← tripleVec_eta z, inner_tripleVec, hz_u0, mul_zero, hx_v0,
          zero_mul, zero_add, zero_add, ← vecSymm_matSymm (restVec x),
          ← vecSymm_matSymm (restVec z), inner_vecSymm_eq_trace (isSymm_matSymm _) hZ_symm,
          (isSymm_matSymm (restVec x)).eq]
        exact hx_W.trace_mul_nonneg hz_W

private lemma innerDual_logDetCone_coe_eq (d : ℕ) (hd : 0 < d) :
    (ProperCone.innerDual (logDetCone d hd : Set (EuclideanSpace ℝ (Fin (2 + sdim d)))) :
      Set (EuclideanSpace ℝ (Fin (2 + sdim d)))) = closure (logDetDualConeOpen d) := by
  ext z
  rw [closure_logDetDualConeOpen_eq d]
  exact mem_innerDual_logDetCone_iff_mem_logDetDualConeSet

/-- Dual log-determinant cone $\mathcal{K}_{\mathrm{logdet}}^\ast = \mathrm{cl}\{(u, v, w) \in
\mathbb{R}_{<} \times \mathbb{R}^{1 + \mathrm{sd}(d)} : \mathrm{mat}(w) \succ 0,\;
v \ge u (\log\det(-\mathrm{mat}(w) / u) + d)\}$ (`eq:logdet` dual, for $d \ge 1$). -/
noncomputable def logDetDualCone (d : ℕ) (hd : 0 < d) :
    ProperCone ℝ (EuclideanSpace ℝ (Fin (2 + sdim d))) where
  carrier := closure (logDetDualConeOpen d)
  add_mem' {a b} ha hb := by
    let K := ProperCone.innerDual (logDetCone d hd : Set (EuclideanSpace ℝ (Fin (2 + sdim d))))
    have ha' : a ∈ K := by rwa [← innerDual_logDetCone_coe_eq d hd] at ha
    have hb' : b ∈ K := by rwa [← innerDual_logDetCone_coe_eq d hd] at hb
    rw [← innerDual_logDetCone_coe_eq d hd]; exact K.add_mem ha' hb'
  zero_mem' := by
    let K := ProperCone.innerDual (logDetCone d hd : Set (EuclideanSpace ℝ (Fin (2 + sdim d))))
    rw [← innerDual_logDetCone_coe_eq d hd]; exact K.zero_mem
  smul_mem' c {a} ha := by
    let K := ProperCone.innerDual (logDetCone d hd : Set (EuclideanSpace ℝ (Fin (2 + sdim d))))
    have ha' : a ∈ K := by rwa [← innerDual_logDetCone_coe_eq d hd] at ha
    change c • a ∈ closure (logDetDualConeOpen d)
    rw [← innerDual_logDetCone_coe_eq d hd]; exact K.smul_mem ha' c.2
  isClosed' := isClosed_closure

lemma logDetDualCone_def (d : ℕ) (hd : 0 < d) :
    (logDetDualCone d hd : Set (EuclideanSpace ℝ (Fin (2 + sdim d)))) =
      closure (logDetDualConeOpen d) := rfl

@[simp] theorem innerDual_logDetCone (d : ℕ) (hd : 0 < d) :
    ProperCone.innerDual (logDetCone d hd : Set (EuclideanSpace ℝ (Fin (2 + sdim d)))) =
      logDetDualCone d hd :=
  SetLike.ext' (innerDual_logDetCone_coe_eq d hd)

@[simp] theorem innerDual_logDetDualCone (d : ℕ) (hd : 0 < d) :
    ProperCone.innerDual (logDetDualCone d hd : Set (EuclideanSpace ℝ (Fin (2 + sdim d)))) =
      logDetCone d hd := by
  rw [← innerDual_logDetCone d hd, ProperCone.innerDual_innerDual]

@[simp, grind =] theorem mem_logDetDualCone_iff {d : ℕ} {hd : 0 < d}
    {z : EuclideanSpace ℝ (Fin (2 + sdim d))} :
    z ∈ logDetDualCone d hd ↔
      (fstCoord z < 0 ∧ (matSymm (restVec z)).PosDef ∧
        fstCoord z * (Real.log ((-1 / fstCoord z) • matSymm (restVec z)).det + d) ≤
          sndCoord z) ∨
      (fstCoord z = 0 ∧ 0 ≤ sndCoord z ∧ (matSymm (restVec z)).PosSemidef) := by
  change z ∈ closure (logDetDualConeOpen d) ↔ _
  rw [closure_logDetDualConeOpen_eq d]; rfl

theorem isSalient_logDetCone (d : ℕ) (hd : 0 < d) : (logDetCone d hd).IsSalient := by
  intro z hz hnz
  have h1 := mem_logDetCone_iff.mp hz
  have h2 := mem_logDetCone_iff.mp hnz
  have hv_eq : sndCoord (-z) = -sndCoord z := rfl
  have hv0 : sndCoord z = 0 := by
    rcases h1 with ⟨h1v, _⟩ | ⟨h1v0, _⟩ <;> rcases h2 with ⟨h2v, _⟩ | ⟨h2v0, _⟩
    · rw [hv_eq] at h2v; linarith
    · rw [hv_eq] at h2v0; linarith
    · exact h1v0
    · exact h1v0
  have hu0 : fstCoord z = 0 := by
    rcases h1 with ⟨h1v, _⟩ | ⟨_, h1u, _⟩
    · linarith
    · rcases h2 with ⟨h2v, _⟩ | ⟨_, h2u, _⟩
      · rw [hv_eq] at h2v; linarith
      · change fstCoord (-z) ≤ 0 at h2u
        change -fstCoord z ≤ 0 at h2u
        linarith
  have hm : matSymm (restVec (-z)) = -matSymm (restVec z) := by
    rw [restVec_neg]; exact (matSymmCLM d).map_neg _
  have hW_psd : (matSymm (restVec z)).PosSemidef := by
    rcases h1 with ⟨_, hw, _⟩ | ⟨_, _, hw⟩ <;> [exact hw.posSemidef; exact hw]
  have hnW_psd : (matSymm (restVec (-z))).PosSemidef := by
    rcases h2 with ⟨_, hw, _⟩ | ⟨_, _, hw⟩ <;> [exact hw.posSemidef; exact hw]
  have hW0 : matSymm (restVec z) = 0 := by
    have hmem : restVec z ∈ psdVecCone d := mem_psdVecCone_iff.mpr hW_psd
    have hnmem : -restVec z ∈ psdVecCone d := by
      rw [mem_psdVecCone_iff, ← restVec_neg, hm]; exact hm ▸ hnW_psd
    have h0 := (isRegular_psdVecCone d).isSalient hmem hnmem
    rw [h0]; exact (matSymmCLM d).map_zero
  have hrw0 : restVec z = 0 := by
    rw [← vecSymm_matSymm (restVec z), hW0, ← vecSymmCLM_apply, map_zero]
  rw [← tripleVec_eta z, hu0, hv0, hrw0, tripleVec_zero]

theorem isSolid_logDetCone (d : ℕ) (hd : 0 < d) : (logDetCone d hd).IsSolid := by
  refine ⟨tripleVec (-1) 1 (vecSymm (1 : Matrix (Fin d) (Fin d) ℝ)), ?_⟩
  let S : Set (EuclideanSpace ℝ (Fin (2 + sdim d))) :=
    {z | 0 < sndCoord z ∧ (matSymm (restVec z)).PosDef ∧
      fstCoord z < sndCoord z * Real.log ((1 / sndCoord z) • matSymm (restVec z)).det}
  have hS_open : IsOpen S := by
    have h1 : IsOpen {z : EuclideanSpace ℝ (Fin (2 + sdim d)) | 0 < sndCoord z} :=
      isOpen_lt continuous_const (sndCoordCLM (sdim d)).continuous
    have h2 : IsOpen {z : EuclideanSpace ℝ (Fin (2 + sdim d)) |
        (matSymm (restVec z)).PosDef} := by
      have hpre : {z : EuclideanSpace ℝ (Fin (2 + sdim d)) |
          (matSymm (restVec z)).PosDef} =
          (fun z ↦ (symmFrobeniusEquiv d).symm (restVec z)) ⁻¹'
            interior (ProperCone.psdCone (Fin d) : Set (Matrix.SymmFrobenius (Fin d))) := by
        ext z; rw [Set.mem_preimage, ProperCone.mem_interior_psdCone_iff]; rfl
      rw [hpre]
      exact isOpen_interior.preimage
        ((symmFrobeniusEquiv d).symm.continuous.comp (restVecCLM (sdim d)).continuous)
    let U : Set (EuclideanSpace ℝ (Fin (2 + sdim d))) :=
      {z | 0 < sndCoord z} ∩ {z | (matSymm (restVec z)).PosDef}
    have hU_open : IsOpen U := h1.inter h2
    let f : EuclideanSpace ℝ (Fin (2 + sdim d)) → ℝ := fun z ↦
      sndCoord z * Real.log ((1 / sndCoord z) • matSymm (restVec z)).det - fstCoord z
    have hf_cont : ContinuousOn f U := by
      refine ContinuousOn.sub ?_ (fstCoordCLM (sdim d)).continuous.continuousOn
      refine (sndCoordCLM (sdim d)).continuous.continuousOn.mul ?_
      intro z hz
      have hpos : 0 < ((1 / sndCoord z) • matSymm (restVec z)).det :=
        (hz.2.smul (div_pos one_pos hz.1)).det_pos
      have hscaled : ContinuousWithinAt (fun w : EuclideanSpace ℝ (Fin (2 + sdim d)) ↦
          ((1 / sndCoord w) • matSymm (restVec w)).det) U z := by
        have hinner : ContinuousOn (fun w : EuclideanSpace ℝ (Fin (2 + sdim d)) ↦
            (1 / sndCoord w) • matSymm (restVec w)) U :=
          (continuousOn_const.div (sndCoordCLM (sdim d)).continuous.continuousOn
            fun _ (h : _ ∈ U) ↦ h.1.ne').smul
            ((matSymmCLM d).continuous.comp (restVecCLM (sdim d)).continuous).continuousOn
        exact (continuous_id.matrix_det.continuousOn.comp hinner fun _ _ ↦ Set.mem_univ _) z hz
      exact hscaled.log hpos.ne'
    have hpre := hf_cont.isOpen_inter_preimage hU_open (isOpen_Ioi (a := (0 : ℝ)))
    convert hpre using 1
    ext z; simp [S, U, f, sub_pos, and_assoc]
  have hS_sub : S ⊆ logDetCone d hd := fun z hz ↦
    mem_logDetCone_iff.mpr (Or.inl ⟨hz.1, hz.2.1, hz.2.2.le⟩)
  refine interior_maximal hS_sub hS_open ⟨zero_lt_one, ?_, ?_⟩
  · simp [matSymm_vecSymm Matrix.isSymm_one, Matrix.PosDef.one]
  · simp [matSymm_vecSymm Matrix.isSymm_one]

theorem isRegular_logDetCone (d : ℕ) (hd : 0 < d) : (logDetCone d hd).IsRegular :=
  ⟨isSalient_logDetCone d hd, isSolid_logDetCone d hd⟩

theorem isRegular_logDetDualCone (d : ℕ) (hd : 0 < d) : (logDetDualCone d hd).IsRegular := by
  rw [← innerDual_logDetCone d hd, ProperCone.isRegular_innerDual_iff]
  exact isRegular_logDetCone d hd

/-- **Repaired** characterization of `logDetCone` (`eq:cones:logdet`) via a lower-triangular matrix
$\Theta$: `(u, v, vec W) ∈ logDetCone d hd` iff `∃ Θ, Θ.IsLowerTriangular ∧
(u, v, diag Θ) ∈ logCone d hd ∧ fromBlocks W Θ Θᵀ (Diag (diag Θ)) ⪰ 0`. -/
theorem tripleVec_vecSymm_mem_logDetCone_iff_exists_lowerTriangular {d : ℕ} (hd : 0 < d)
    (u v : ℝ) {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.IsSymm) :
    tripleVec u v (vecSymm W) ∈ logDetCone d hd ↔
      ∃ Θ : Matrix (Fin d) (Fin d) ℝ, Θ.IsLowerTriangular ∧
        tripleVec u v (WithLp.toLp 2 (Matrix.diag Θ)) ∈ logCone d hd ∧
        (Matrix.fromBlocks W Θ Θᵀ (Matrix.diagonal (Matrix.diag Θ))).PosSemidef := by
  rw [tripleVec_vecSymm_mem_logDetCone_iff u v hW]
  refine ⟨fun h ↦ ?_, fun ⟨Θ, hΘ_tri, hlog, hblk⟩ ↦ ?_⟩
  · rcases h with ⟨hv, hW_pd, hu⟩ | ⟨hv0, hu0, hW_psd⟩
    · obtain ⟨L, hL_tri, hL_diag, hLLt⟩ :=
        hW_pd.posSemidef.exists_isLowerTriangular_mul_transpose_self
      have hL_pos : ∀ i : Fin d, 0 < L i i := fun i ↦ by
        have hLdet : L.det = ∏ j : Fin d, L j j := Matrix.det_of_isLowerTriangular L hL_tri
        have hdet_sq : W.det = (∏ j : Fin d, L j j) ^ 2 := by
          rw [hLLt, Matrix.det_mul, Matrix.det_transpose, hLdet, sq]
        have hprod_ne : (∏ j : Fin d, L j j) ≠ 0 := by
          intro hp; rw [hp] at hdet_sq; linarith [hW_pd.det_pos]
        exact lt_of_le_of_ne (hL_diag i)
          (Ne.symm (Finset.prod_ne_zero_iff.mp hprod_ne i (Finset.mem_univ i)))
      let Θ : Matrix (Fin d) (Fin d) ℝ := L * Matrix.diagonal (Matrix.diag L)
      have hΘ_tri : Θ.IsLowerTriangular := fun i j hij ↦ by
        simp [Θ, Matrix.mul_apply, Matrix.diagonal_apply, hL_tri hij]
      have hdiag : ∀ i : Fin d, Θ.diag i = L i i ^ 2 := fun i ↦ by
        simp [Θ, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply, sq]
      refine ⟨Θ, hΘ_tri, ?_, ?_⟩
      · rw [mem_logCone_iff]
        refine Or.inl ⟨hv, fun i ↦ by
          rw [restVec_tripleVec]; change 0 < Θ.diag i; rw [hdiag i]
          exact sq_pos_of_ne_zero (hL_pos i).ne', ?_⟩
        have hsum_eq : (∑ i : Fin d, v * Real.log (Θ.diag i / v)) =
            v * Real.log ((1 / v) • W).det := by
          rw [← Finset.mul_sum]
          congr 1
          have hdiag_pos : ∀ i : Fin d, 0 < Θ.diag i := fun i ↦ by
            rw [hdiag i]; exact sq_pos_of_ne_zero (hL_pos i).ne'
          rw [← Real.log_prod fun i _ ↦ (div_pos (hdiag_pos i) hv).ne',
            Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          congr 1
          have hW_det : W.det = ∏ i : Fin d, Θ.diag i := by
            rw [hLLt, Matrix.det_mul, Matrix.det_transpose,
              Matrix.det_of_isLowerTriangular L hL_tri, ← sq, ← Finset.prod_pow]
            exact Finset.prod_congr rfl fun i _ ↦ (hdiag i).symm
          rw [Matrix.det_smul, Fintype.card_fin, one_div, div_eq_mul_inv, inv_pow, mul_comm, hW_det]
        have hu' : u ≤ ∑ i : Fin d, v * Real.log (Θ.diag i / v) := by
          rw [hsum_eq]; exact hu
        simpa using hu'
      · rw [hLLt]
        have hblk_symm : (Matrix.fromBlocks (L * Lᵀ) Θ Θᵀ
            (Matrix.diagonal (Matrix.diag Θ))).IsHermitian := by
          rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.fromBlocks_transpose,
            Matrix.diagonal_transpose, Matrix.transpose_transpose]
          have hLL : (L * Lᵀ).IsSymm := by ext i j; simp [Matrix.mul_apply, mul_comm]
          rw [hLL.eq]
        refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hblk_symm, fun xy ↦ ?_⟩
        let x : Fin d → ℝ := xy ∘ Sum.inl
        let y : Fin d → ℝ := xy ∘ Sum.inr
        have hxy : xy = Sum.elim x y := (Sum.elim_comp_inl_inr xy).symm
        rw [hxy, star_trivial, Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr]
        let DL : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (Matrix.diag L)
        let v_vec : Fin d → ℝ := Lᵀ *ᵥ x + DL *ᵥ y
        have hv_nonneg : 0 ≤ v_vec ⬝ᵥ v_vec :=
          Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v_vec i)
        have hDΘ : DL * DL = Matrix.diagonal (Matrix.diag Θ) := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 1; funext i; rw [hdiag i, sq]; rfl
        have h1 : x ⬝ᵥ ((L * Lᵀ) *ᵥ x) = (Lᵀ *ᵥ x) ⬝ᵥ (Lᵀ *ᵥ x) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        have h2 : x ⬝ᵥ (Θ *ᵥ y) = (Lᵀ *ᵥ x) ⬝ᵥ (DL *ᵥ y) := by
          rw [show Θ = L * DL from rfl, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
            ← Matrix.mulVec_transpose]
        have h3 : y ⬝ᵥ (Θᵀ *ᵥ x) = (Lᵀ *ᵥ x) ⬝ᵥ (DL *ᵥ y) := by
          rw [show Θᵀ = DL * Lᵀ by rw [Matrix.transpose_mul L DL, Matrix.diagonal_transpose],
            ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
          have hDL : DLᵀ = DL := Matrix.diagonal_transpose _
          rw [hDL, dotProduct_comm]
        have h4 : y ⬝ᵥ (Matrix.diagonal (Matrix.diag Θ) *ᵥ y) = (DL *ᵥ y) ⬝ᵥ (DL *ᵥ y) := by
          rw [← hDΘ, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
            Matrix.diagonal_transpose]
        have heq : x ⬝ᵥ ((L * Lᵀ) *ᵥ x + Θ *ᵥ y) +
            y ⬝ᵥ (Θᵀ *ᵥ x + Matrix.diagonal (Matrix.diag Θ) *ᵥ y) = v_vec ⬝ᵥ v_vec := by
          rw [dotProduct_add, dotProduct_add, h1, h2, h3, h4]
          change _ = (Lᵀ *ᵥ x + DL *ᵥ y) ⬝ᵥ (Lᵀ *ᵥ x + DL *ᵥ y)
          rw [dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_comm (DL *ᵥ y) (Lᵀ *ᵥ x)]
        change 0 ≤ x ⬝ᵥ ((L * Lᵀ) *ᵥ x + Θ *ᵥ y) +
          y ⬝ᵥ (Θᵀ *ᵥ x + Matrix.diagonal (Matrix.diag Θ) *ᵥ y)
        rwa [heq]
    · refine ⟨0, fun _ _ _ ↦ rfl, ?_, ?_⟩
      · rw [mem_logCone_iff]
        exact Or.inr ⟨hv0, hu0, fun i ↦ by simp⟩
      · have hzero : (Matrix.fromBlocks W (0 : Matrix (Fin d) (Fin d) ℝ) 0
            (Matrix.diagonal (Matrix.diag (0 : Matrix (Fin d) (Fin d) ℝ)))).IsHermitian := by
          rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.fromBlocks_transpose,
            Matrix.diagonal_transpose, Matrix.transpose_zero, hW.eq]
        refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hzero, fun xy ↦ ?_⟩
        rw [show xy = Sum.elim (xy ∘ Sum.inl) (xy ∘ Sum.inr) from (Sum.elim_comp_inl_inr xy).symm,
          star_trivial, Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec, add_zero, Matrix.diag_zero]
        have hzero_diag : Matrix.diagonal (0 : Fin d → ℝ) = 0 := Matrix.diagonal_zero
        rw [hzero_diag, Matrix.zero_mulVec]
        have hpos := hW_psd.dotProduct_mulVec_nonneg (xy ∘ Sum.inl)
        rw [star_trivial, dotProduct] at hpos
        simpa using hpos
  · have hW_psd : W.PosSemidef := by simpa using hblk.toBlocks₁₁
    rw [mem_logCone_iff] at hlog
    rcases hlog with ⟨hv, hdiag_pos, hu⟩ | ⟨hv0, hu0, _⟩
    · simp only [fstCoord_tripleVec, sndCoord_tripleVec, restVec_tripleVec] at hv hdiag_pos hu
      let D : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (Matrix.diag Θ)
      have hD_pos : D.PosDef := Matrix.PosDef.diagonal fun i ↦ by simpa using hdiag_pos i
      let _ := hD_pos.isUnit.invertible
      have hschur : (W - Θ * D⁻¹ * Θᵀ).PosSemidef := by
        have hblk' : (Matrix.fromBlocks W Θ Θᴴ D).PosSemidef := by
          simpa [D, Matrix.conjTranspose_eq_transpose_of_trivial] using hblk
        exact (Matrix.PosDef.fromBlocks₂₂ W Θ hD_pos).mp hblk'
      have hG_psd : (Θ * D⁻¹ * Θᵀ).PosSemidef := by
        have hDinv : D⁻¹.PosSemidef := hD_pos.inv.posSemidef
        simpa [Matrix.mul_assoc] using hDinv.mul_mul_conjTranspose_same Θ
      have hle_W : Θ * D⁻¹ * Θᵀ ≤ W := Matrix.le_iff.mpr (by simpa using hschur)
      have hdet_le : (Θ * D⁻¹ * Θᵀ).det ≤ W.det := hG_psd.det_le_det hle_W
      have hΘ_det : Θ.det = ∏ i : Fin d, Θ.diag i := Matrix.det_of_isLowerTriangular Θ hΘ_tri
      have hD_det : D.det = ∏ i : Fin d, Θ.diag i := Matrix.det_diagonal
      have hprod_pos : 0 < ∏ i : Fin d, Θ.diag i := Finset.prod_pos fun i _ ↦ by
        simpa using hdiag_pos i
      have hG_det : (Θ * D⁻¹ * Θᵀ).det = ∏ i : Fin d, Θ.diag i := by
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Matrix.det_transpose,
          Ring.inverse_eq_inv, hΘ_det, hD_det]
        field_simp [hprod_pos.ne']
      have hW_det_pos : 0 < W.det := hprod_pos.trans_le (hG_det ▸ hdet_le)
      have hW_pd : W.PosDef := hW_psd.posDef_iff_det_ne_zero.mpr hW_det_pos.ne'
      refine Or.inl ⟨hv, hW_pd, ?_⟩
      have hsum_eq : (∑ i : Fin d, v * Real.log (Θ.diag i / v)) =
          v * Real.log ((∏ i : Fin d, Θ.diag i) / v ^ d) := by
        rw [← Finset.mul_sum]; congr 1
        rw [← Real.log_prod fun i _ ↦ (div_pos (by simpa using hdiag_pos i) hv).ne',
          Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hW_log : Real.log ((∏ i : Fin d, Θ.diag i) / v ^ d) ≤ Real.log ((1 / v) • W).det := by
        refine Real.log_le_log (div_pos hprod_pos (pow_pos hv d)) ?_
        rw [Matrix.det_smul, Fintype.card_fin, one_div, div_eq_mul_inv, inv_pow, mul_comm]
        exact mul_le_mul_of_nonneg_left (hG_det ▸ hdet_le) (inv_nonneg.mpr (pow_nonneg hv.le d))
      have hu' : u ≤ v * Real.log ((∏ i : Fin d, Θ.diag i) / v ^ d) := by
        rw [← hsum_eq]; exact hu
      exact hu'.trans (mul_le_mul_of_nonneg_left hW_log hv.le)
    · exact Or.inr ⟨hv0, hu0, hW_psd⟩

/-- Flattened target cone `logCone d hd × psdVecCone (d + d)`. -/
noncomputable def logPsdProdCone (d : ℕ) (hd : 0 < d) :
    ProperCone ℝ (EuclideanSpace ℝ (Fin ((2 + d) + sdim (d + d)))) :=
  ((logCone d hd).prodLp (psdVecCone (d + d))).comap
    (splitAddEquiv (2 + d) (sdim (d + d))).symm.toContinuousLinearEquiv.toContinuousLinearMap

@[simp] lemma mem_logPsdProdCone_iff {d : ℕ} {hd : 0 < d}
    {z : EuclideanSpace ℝ (Fin ((2 + d) + sdim (d + d)))} :
    z ∈ logPsdProdCone d hd ↔
      leftVec z ∈ logCone d hd ∧ rightVec z ∈ psdVecCone (d + d) := by
  rw [logPsdProdCone, ProperCone.mem_comap]
  change (splitAddEquiv (2 + d) (sdim (d + d))).symm z ∈
      (logCone d hd).prodLp (psdVecCone (d + d)) ↔ _
  rw [ProperCone.mem_prodLp_iff]; rfl

/-- Linear map embedding the cone variable `z = (u, v, w)` into the flattened `logCone × psd`
extended formulation space for `logDetConeEF`. -/
noncomputable def logDetHsFun {d : ℕ} (z : EuclideanSpace ℝ (Fin (2 + sdim d))) :
    EuclideanSpace ℝ (Fin ((2 + d) + sdim (d + d))) :=
  appendVec (tripleVec (fstCoord z) (sndCoord z) 0)
    (vecSymm (blockMatrixFromParts (matSymm (restVec z)) 0 0))

lemma logDetHsFun_add {d : ℕ} (x y : EuclideanSpace ℝ (Fin (2 + sdim d))) :
    logDetHsFun (x + y) = logDetHsFun x + logDetHsFun y := by
  have hm : matSymm (restVec (x + y)) = matSymm (restVec x) + matSymm (restVec y) := by
    rw [restVec_add]; exact (matSymmCLM d).map_add _ _
  have hb := blockMatrixFromParts_add (matSymm (restVec x)) (matSymm (restVec y))
    (0 : Matrix (Fin d) (Fin d) ℝ) 0 0 0
  have hp : tripleVec (fstCoord x + fstCoord y) (sndCoord x + sndCoord y)
      (0 : EuclideanSpace ℝ (Fin d)) =
      tripleVec (fstCoord x) (sndCoord x) 0 + tripleVec (fstCoord y) (sndCoord y) 0 := by
    rw [← tripleVec_add, zero_add]
  simp only [logDetHsFun, hm, add_zero] at *
  rw [hb, show fstCoord (x + y) = fstCoord x + fstCoord y from rfl,
    show sndCoord (x + y) = sndCoord x + sndCoord y from rfl, hp,
    ← vecSymmCLM_apply, map_add, vecSymmCLM_apply, vecSymmCLM_apply, appendVec_add]

lemma logDetHsFun_smul {d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin (2 + sdim d))) :
    logDetHsFun (c • x) = c • logDetHsFun x := by
  have hm : matSymm (restVec (c • x)) = c • matSymm (restVec x) := by
    rw [restVec_smul]; exact (matSymmCLM d).map_smul _ _
  have hb := blockMatrixFromParts_smul c (matSymm (restVec x)) (0 : Matrix (Fin d) (Fin d) ℝ) 0
  have hp : tripleVec (c * fstCoord x) (c * sndCoord x) (0 : EuclideanSpace ℝ (Fin d)) =
      c • tripleVec (fstCoord x) (sndCoord x) 0 := by rw [← tripleVec_smul, smul_zero]
  simp only [logDetHsFun, hm, smul_zero] at *
  rw [hb, show fstCoord (c • x) = c * fstCoord x from rfl,
    show sndCoord (c • x) = c * sndCoord x from rfl, hp,
    ← vecSymmCLM_apply, map_smul, vecSymmCLM_apply, appendVec_smul]

/-- Linear map embedding the auxiliary variable `θ` (encoding lower-triangular `Θ`) into the
flattened `logCone × psd` extended formulation space for `logDetConeEF`. -/
noncomputable def logDetHuFun {d : ℕ} (θ : EuclideanSpace ℝ (Fin (sdim d))) :
    EuclideanSpace ℝ (Fin ((2 + d) + sdim (d + d))) :=
  appendVec (tripleVec 0 0 (WithLp.toLp 2 (Matrix.diag (lowerTriOfVec θ))))
    (vecSymm (blockMatrixFromParts 0 (lowerTriOfVec θ)
      (Matrix.diagonal (Matrix.diag (lowerTriOfVec θ)))))

lemma logDetHuFun_add {d : ℕ} (x y : EuclideanSpace ℝ (Fin (sdim d))) :
    logDetHuFun (x + y) = logDetHuFun x + logDetHuFun y := by
  have hlt : lowerTriOfVec (x + y) = lowerTriOfVec x + lowerTriOfVec y :=
    (lowerTriOfVecCLM d).map_add x y
  have hdiag : (WithLp.toLp 2 (Matrix.diag (lowerTriOfVec x + lowerTriOfVec y)) :
      EuclideanSpace ℝ (Fin d)) = WithLp.toLp 2 (Matrix.diag (lowerTriOfVec x)) +
      WithLp.toLp 2 (Matrix.diag (lowerTriOfVec y)) := by ext i; simp [Matrix.diag_apply]
  have hDiag : Matrix.diagonal (Matrix.diag (lowerTriOfVec x + lowerTriOfVec y)) =
      Matrix.diagonal (Matrix.diag (lowerTriOfVec x)) +
        Matrix.diagonal (Matrix.diag (lowerTriOfVec y)) := by
    ext i j; simp only [Matrix.diagonal_apply, Matrix.diag_apply, Matrix.add_apply]
    split_ifs <;> simp
  have hb := blockMatrixFromParts_add (0 : Matrix (Fin d) (Fin d) ℝ) 0 (lowerTriOfVec x)
    (lowerTriOfVec y) (Matrix.diagonal (Matrix.diag (lowerTriOfVec x)))
    (Matrix.diagonal (Matrix.diag (lowerTriOfVec y)))
  have hp : tripleVec 0 0 (WithLp.toLp 2 (Matrix.diag (lowerTriOfVec x)) +
        WithLp.toLp 2 (Matrix.diag (lowerTriOfVec y))) =
      tripleVec 0 0 (WithLp.toLp 2 (Matrix.diag (lowerTriOfVec x))) +
        tripleVec 0 0 (WithLp.toLp 2 (Matrix.diag (lowerTriOfVec y))) := by
    rw [← tripleVec_add, zero_add]
  simp only [logDetHuFun, hlt, hdiag, hDiag, zero_add] at *
  rw [hb, hp, ← vecSymmCLM_apply, map_add, vecSymmCLM_apply, vecSymmCLM_apply, appendVec_add]

lemma logDetHuFun_smul {d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin (sdim d))) :
    logDetHuFun (c • x) = c • logDetHuFun x := by
  have hlt : lowerTriOfVec (c • x) = c • lowerTriOfVec x := (lowerTriOfVecCLM d).map_smul c x
  have hdiag : (WithLp.toLp 2 (Matrix.diag (c • lowerTriOfVec x)) : EuclideanSpace ℝ (Fin d)) =
      c • WithLp.toLp 2 (Matrix.diag (lowerTriOfVec x)) := by ext i; simp [Matrix.diag_apply]
  have hDiag : Matrix.diagonal (Matrix.diag (c • lowerTriOfVec x)) =
      c • Matrix.diagonal (Matrix.diag (lowerTriOfVec x)) := by
    ext i j; simp only [Matrix.diagonal_apply, Matrix.diag_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  have hb := blockMatrixFromParts_smul c (0 : Matrix (Fin d) (Fin d) ℝ) (lowerTriOfVec x)
    (Matrix.diagonal (Matrix.diag (lowerTriOfVec x)))
  have hp : tripleVec 0 0 (c • WithLp.toLp 2 (Matrix.diag (lowerTriOfVec x))) =
      c • tripleVec 0 0 (WithLp.toLp 2 (Matrix.diag (lowerTriOfVec x))) := by
    rw [← tripleVec_smul, mul_zero]
  simp only [logDetHuFun, hlt, hdiag, hDiag, smul_zero] at *
  rw [hb, hp, ← vecSymmCLM_apply, map_smul, vecSymmCLM_apply, appendVec_smul]

/-- **Repaired** `ExtendedFormulation` (`eq:cones:logdet`) for `logDetCone d hd`. -/
noncomputable def logDetConeEF (d : ℕ) (hd : 0 < d) :
    ExtendedFormulation (logDetCone d hd) (sdim d) 0 ((2 + d) + sdim (d + d)) where
  C := 0
  D := 0
  H₀ := 0
  Hs := LinearMap.toContinuousLinearMap
    { toFun := logDetHsFun, map_add' := logDetHsFun_add, map_smul' := logDetHsFun_smul }
  Hu := LinearMap.toContinuousLinearMap
    { toFun := logDetHuFun, map_add' := logDetHuFun_add, map_smul' := logDetHuFun_smul }
  KBar := logPsdProdCone d hd
  equiv_iff z := by
    have hsum : ∀ θ : EuclideanSpace ℝ (Fin (sdim d)),
        (0 : EuclideanSpace ℝ (Fin ((2 + d) + sdim (d + d)))) +
          logDetHsFun z + logDetHuFun θ =
          appendVec (tripleVec (fstCoord z) (sndCoord z)
            (WithLp.toLp 2 (Matrix.diag (lowerTriOfVec θ))))
            (vecSymm (blockMatrixFromParts (matSymm (restVec z)) (lowerTriOfVec θ)
              (Matrix.diagonal (Matrix.diag (lowerTriOfVec θ))))) := fun θ ↦ by
      have hb : blockMatrixFromParts (matSymm (restVec z)) (0 : Matrix (Fin d) (Fin d) ℝ) 0 +
          blockMatrixFromParts 0 (lowerTriOfVec θ)
            (Matrix.diagonal (Matrix.diag (lowerTriOfVec θ))) =
          blockMatrixFromParts (matSymm (restVec z)) (lowerTriOfVec θ)
            (Matrix.diagonal (Matrix.diag (lowerTriOfVec θ))) := by
        rw [← blockMatrixFromParts_add, add_zero, zero_add, zero_add]
      rw [zero_add, logDetHsFun, logDetHuFun, ← appendVec_add, ← tripleVec_add, add_zero,
        add_zero, zero_add]
      simp_rw [← vecSymmCLM_apply]
      rw [← map_add, hb]
    have hsym : ∀ θ : EuclideanSpace ℝ (Fin (sdim d)),
        (blockMatrixFromParts (matSymm (restVec z)) (lowerTriOfVec θ)
          (Matrix.diagonal (Matrix.diag (lowerTriOfVec θ)))).IsSymm := fun θ ↦
      isSymm_blockMatrixFromParts (isSymm_matSymm _) (Matrix.diagonal_transpose _)
    have hz_eq : z = tripleVec (fstCoord z) (sndCoord z) (vecSymm (matSymm (restVec z))) := by
      rw [vecSymm_matSymm, tripleVec_eta]
    conv_lhs => rw [hz_eq]
    rw [tripleVec_vecSymm_mem_logDetCone_iff_exists_lowerTriangular hd _ _ (isSymm_matSymm _)]
    refine ⟨fun ⟨Θ, hΘ_tri, hlog, hpsd⟩ ↦ ?_, fun ⟨θ, _, hmem⟩ ↦ ?_⟩
    · obtain ⟨θ, rfl⟩ := exists_vecSymm_lowerTriOfVec_eq hΘ_tri
      refine ⟨θ, by simp, ?_⟩
      change (0 : EuclideanSpace ℝ (Fin ((2 + d) + sdim (d + d)))) +
        logDetHsFun z + logDetHuFun θ ∈ logPsdProdCone d hd
      rw [hsum θ, mem_logPsdProdCone_iff, leftVec_appendVec, rightVec_appendVec,
        vecSymm_mem_psdVecCone_iff (hsym θ), posSemidef_blockMatrixFromParts_iff]
      exact ⟨hlog, hpsd⟩
    · change (0 : EuclideanSpace ℝ (Fin ((2 + d) + sdim (d + d)))) +
        logDetHsFun z + logDetHuFun θ ∈ logPsdProdCone d hd at hmem
      rw [hsum θ, mem_logPsdProdCone_iff, leftVec_appendVec, rightVec_appendVec,
        vecSymm_mem_psdVecCone_iff (hsym θ), posSemidef_blockMatrixFromParts_iff] at hmem
      exact ⟨lowerTriOfVec θ, isLowerTriangular_lowerTriOfVec θ, hmem.1, hmem.2⟩

/-- Explicit $2 \times 2$ counterexample demonstrating that `sections/cones.tex`
 fails when $\Theta = \mathrm{mat}(\theta)$ is constrained to be
symmetric rather than lower triangular. -/
theorem not_logDetCone_symmEF_d_two :
    let W : Matrix (Fin 2) (Fin 2) ℝ := !![(17 : ℝ) / 8, 2; 2, 17 / 8]
    let Θ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1]
    W.IsSymm ∧ W.PosDef ∧ Θ.IsSymm ∧
      tripleVec 0 1 (WithLp.toLp 2 (Matrix.diag Θ)) ∈ logCone 2 (by decide) ∧
      (Matrix.fromBlocks W Θ Θᵀ (Matrix.diagonal (Matrix.diag Θ))).PosSemidef ∧
      tripleVec 0 1 (vecSymm W) ∉ logDetCone 2 (by decide) := by
  dsimp only
  let W : Matrix (Fin 2) (Fin 2) ℝ := !![(17 : ℝ) / 8, 2; 2, 17 / 8]
  let Θ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1]
  have hroot := not_rootDetCone_symmEF_d_two
  refine ⟨hroot.1, hroot.2.1, hroot.2.2.1, ?_, hroot.2.2.2.2.1, ?_⟩
  · rw [mem_logCone_iff]
    refine Or.inl ⟨zero_lt_one, fun i ↦ by fin_cases i <;> simp [Matrix.diag_apply], ?_⟩
    simp [Fin.sum_univ_two, Matrix.diag_apply]
  · rw [tripleVec_vecSymm_mem_logDetCone_iff 0 1 hroot.1, not_or]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, _, hle⟩
      have hdet : W.det = 33 / 64 := by simp [Matrix.det_fin_two, W]; norm_num
      rw [one_div_one, one_smul, hdet, one_mul] at hle
      have hneg : Real.log (33 / 64 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
      linarith
    · rintro ⟨h10, _⟩
      norm_num at h10

end Papers.arxiv_2005_01136
