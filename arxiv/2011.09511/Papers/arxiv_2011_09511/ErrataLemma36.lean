module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tito Alexandro Medina Tejeda,
   "Extendibility and boundedness of invariants on singularities of wavefronts",
   arXiv:2011.09511v2, https://arxiv.org/abs/2011.09511. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_09511.ParallelAndInvariance

/-!
# Counterexample to `l ∈ ℝ⁺` in Lemma 3.1 (`arXiv:2011.09511v2`)

Formalizes a counterexample on a genuine proper wavefront refuting the strict positivity claim
`l ∈ ℝ⁺` in Lemma 3.1 (`\label{lem1}`) of T. A. Medina-Tejeda, *Extendibility and boundedness of
invariants on singularities of wavefronts* (`arXiv:2011.09511v2`), verified under standard Lean
axioms.

## Mathematical summary

Lemma 3.1 (`\label{lem1}`) asserts that for any wavefront `x : U → ℝ³` with tangent moving base `Ω`
and any singular point `p ∈ Σ(x)`, there locally exist `l ∈ ℝ⁺` and an embedding `y_l : V → ℝ³`
around `p` such that `D y_l` is a tangent moving base of `x` with `Λ_{D y_l} = I - l α_l`.

In the source proof, swapping the columns of `Ω` is invoked to force
`det(Λᵀ + l μᵀ)(p) = -2 l H_Ω(p) + l² K_Ω(p) > 0` for `l > 0`. However, swapping the columns of
`Ω` negates `K_Ω` while leaving `H_Ω` invariant; more generally, under any change of tangent moving
base on a proper frontal, `K_Ω(p)` scales by a nonzero factor `c` and `H_Ω(p)` scales by `|c| > 0`,
so both the vanishing of `K_Ω(p)` and the sign of `H_Ω(p)` are intrinsic invariants of the
wavefront at `p`.

On the standard cuspidal edge `x(u, v) = (u, v², v³)` at `p = (0, 0)`, we have `K_Ω(0) = 0` and
`H_Ω(0) = 3/8 > 0`. Consequently, for any smooth map `y_l` on an open neighborhood `V ∋ 0` whose
derivative `D y_l` is a tangent moving base of `x` satisfying `Λ_{D y_l} = I - l μ_{D y_l}`,
Lemma 3.2 gives `K_l(0) = 0`, `H_l(0) = H_{D y_l}(0) > 0`, and
`0 = λ_{D y_l}(0) = 1 + 2 l H_l(0)`, forcing `l < 0`. Thus no strictly positive `l > 0` exists;
the repaired statement holds with `l ≠ 0` (`exists_parallelSurface_tmb`).

## Main declarations

- `Papers.arxiv_2011_09511.tmbRelCurv_and_tmbRelMeanCurv_changeOfBasis`: transformation laws
  `K_{w₁}(p) = c · K_{w₂}(p)` and `H_{w₁}(p) = |c| · H_{w₂}(p)` (`c ≠ 0`) under arbitrary tangent
  moving base change on a proper frontal.
- `Papers.arxiv_2011_09511.errataLem36Map`,
  `Papers.arxiv_2011_09511.errataLem36Tmb`,
  `Papers.arxiv_2011_09511.errataLem36_standing_hypotheses`,
  `Papers.arxiv_2011_09511.errataLem36_relCurvs_zero`.
- `Papers.arxiv_2011_09511.errataLem36_parallelSurface_l_neg`,
  `Papers.arxiv_2011_09511.errataLem36_no_pos_parallelSurface_tmb`.

## Source correspondence

Compiled source: `Extendibility.tex` (`arXiv:2011.09511v2`),
Section 3, Lemma 3.1 (`\label{lem1}`, lines 274–279).
-/

public section

open Filter Function InnerProductGeometry Matrix Set Topology WaveFront WithLp
open scoped ContDiff Matrix RealInnerProductSpace

namespace Papers.arxiv_2011_09511

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Change-of-Base Laws for `tmbRelCurv` and `tmbRelMeanCurv` -/

private lemma contDiffOn_tmb_vec_lem36 {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)} {U : Set ℝ²}
    (hw : IsTangentMovingBaseOn x w U) (i : Fin 2) :
    ContDiffOn ℝ ∞ (fun q ↦ w q i) U := by
  intro q hq
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ³) i).contDiff.contDiffAt.comp q
    (hw.2.2.1.contDiffAt (hw.isOpen.mem_nhds hq))).contDiffWithinAt

private lemma lagrange_cross_decomp_lem36 (a b v : ℝ³) :
    inner ℝ (cross3 a b) (cross3 a b) • v - inner ℝ v (cross3 a b) • cross3 a b =
      (inner ℝ b b * inner ℝ v a - inner ℝ a b * inner ℝ v b) • a +
      (inner ℝ a a * inner ℝ v b - inner ℝ a b * inner ℝ v a) • b := by
  ext idx
  fin_cases idx <;>
    simp [cross3_def, cross_apply, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, dotProduct, Fin.sum_univ_three] <;>
    ring

private lemma tmbNormal_eq_pm_on_properFrontal_lem36 {x : ℝ² → ℝ³} {w₁ w₂ : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hprop₁ : IsProperFrontalOn x w₁ U) (hw₂ : IsTangentMovingBaseOn x w₂ U)
    {q : ℝ²} (hq : q ∈ U) :
    tmbNormal w₁ q = tmbNormal w₂ q ∨ tmbNormal w₁ q = -tmbNormal w₂ q := by
  have hw₁ := hprop₁.1
  have hreg : ∀ r ∈ U \ singularSet x,
      tmbNormal w₁ r = tmbNormal w₂ r ∨ tmbNormal w₁ r = -tmbNormal w₂ r := by
    intro r hr
    have hlam₁ : tmbDensity x w₁ r ≠ 0 :=
      (mem_diff_singularSet_iff_tmbDensity_ne_zero hw₁ hr.1).mp hr
    have hlam₂ : tmbDensity x w₂ r ≠ 0 :=
      (mem_diff_singularSet_iff_tmbDensity_ne_zero hw₂ hr.1).mp hr
    have hrel : tmbDensity x w₁ r • tmbCross w₁ r = tmbDensity x w₂ r • tmbCross w₂ r :=
      (hw₁.normalCross_eq_tmbDensity_smul hr.1).symm.trans
        (hw₂.normalCross_eq_tmbDensity_smul hr.1)
    let c : ℝ := tmbDensity x w₂ r / tmbDensity x w₁ r
    have hc_ne : c ≠ 0 := div_ne_zero hlam₂ hlam₁
    have hsc : tmbCross w₁ r = c • tmbCross w₂ r := by
      calc
        tmbCross w₁ r = (tmbDensity x w₁ r)⁻¹ • (tmbDensity x w₁ r • tmbCross w₁ r) := by
            rw [inv_smul_smul₀ hlam₁]
        _ = (tmbDensity x w₁ r)⁻¹ • (tmbDensity x w₂ r • tmbCross w₂ r) := by rw [hrel]
        _ = c • tmbCross w₂ r := by rw [smul_smul]; dsimp [c]; rw [div_eq_inv_mul]
    have h1 : tmbNormal w₁ r = (c / |c|) • tmbNormal w₂ r := by
      rw [tmbNormal_def, tmbNormal_def, hsc, norm_smul, Real.norm_eq_abs, mul_inv,
        smul_smul, smul_smul, div_eq_mul_inv]
      congr 1; ring
    rcases lt_or_gt_of_ne hc_ne with hneg | hpos
    · right; rw [h1, abs_of_neg hneg, div_neg_self hneg.ne, neg_one_smul]
    · left; rw [h1, abs_of_pos hpos, div_self hpos.ne', one_smul]
  by_contra hneither
  push Not at hneither
  have hc1 : ContinuousAt (tmbNormal w₁) q :=
    hw₁.contDiffOn_tmbNormal.continuousOn.continuousAt (hw₁.isOpen.mem_nhds hq)
  have hc2 : ContinuousAt (tmbNormal w₂) q :=
    hw₂.contDiffOn_tmbNormal.continuousOn.continuousAt (hw₂.isOpen.mem_nhds hq)
  have hev1 : ∀ᶠ r in 𝓝 q, tmbNormal w₁ r ≠ tmbNormal w₂ r := by
    filter_upwards [(hc1.sub hc2).eventually_ne (sub_ne_zero.mpr hneither.1)] with r hr heq
    exact hr (sub_eq_zero.mpr heq)
  have hev2 : ∀ᶠ r in 𝓝 q, tmbNormal w₁ r ≠ -tmbNormal w₂ r := by
    have h0 : (tmbNormal w₁ + tmbNormal w₂) q ≠ 0 := fun h ↦
      hneither.2 (eq_neg_of_add_eq_zero_left h)
    filter_upwards [(hc1.add hc2).eventually_ne h0] with r hr heq
    exact hr (add_eq_zero_iff_eq_neg.mpr heq)
  have hq_cl := hprop₁.subset_closure_diff hw₁.isOpen Subset.rfl hq
  obtain ⟨r, ⟨hr1, hr2⟩, hr_reg⟩ := (mem_closure_iff_nhds.mp hq_cl) _ (hev1.and hev2)
  rcases hreg r hr_reg with hpos | hneg
  · exact hr1 hpos
  · exact hr2 hneg

private lemma exists_tmb_change_matrix {x : ℝ² → ℝ³} {w₁ w₂ : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hprop₁ : IsProperFrontalOn x w₁ U) (hw₂ : IsTangentMovingBaseOn x w₂ U)
    {p : ℝ²} (hpu : p ∈ U) :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.det ≠ 0 ∧
      tmbLambda x w₁ p = tmbLambda x w₂ p * Aᵀ ∧
      tmbMu w₁ p = (if 0 < A.det then (1 : ℝ) else -1) • (tmbMu w₂ p * Aᵀ) := by
  have hw₁ := hprop₁.1
  let I₁ : ℝ² → Matrix (Fin 2) (Fin 2) ℝ := tmbFirstForm w₁
  let G : ℝ² → Matrix (Fin 2) (Fin 2) ℝ := fun q ↦
    Matrix.of fun i j ↦ inner ℝ (w₁ q i) (w₂ q j)
  let A : ℝ² → Matrix (Fin 2) (Fin 2) ℝ := fun q ↦
    ((I₁ q).det)⁻¹ • ((I₁ q).adjugate * G q)
  have hI₁_cd (i j : Fin 2) : ContDiffOn ℝ ∞ (fun q ↦ I₁ q i j) U :=
    (contDiffOn_tmb_vec_lem36 hw₁ i).inner ℝ (contDiffOn_tmb_vec_lem36 hw₁ j)
  have hG_cd (i j : Fin 2) : ContDiffOn ℝ ∞ (fun q ↦ G q i j) U :=
    (contDiffOn_tmb_vec_lem36 hw₁ i).inner ℝ (contDiffOn_tmb_vec_lem36 hw₂ j)
  have hdet_pos : ∀ q ∈ U, 0 < (I₁ q).det := fun q hq ↦ (hw₁.tmbFirstForm_posDef hq).det_pos
  have hdet_cd : ContDiffOn ℝ ∞ (fun q ↦ (I₁ q).det) U := by
    have heq : (fun q ↦ (I₁ q).det) =
        fun q ↦ I₁ q 0 0 * I₁ q 1 1 - I₁ q 0 1 * I₁ q 1 0 := by
      funext q; simp [Matrix.det_fin_two]
    rw [heq]
    exact ((hI₁_cd 0 0).mul (hI₁_cd 1 1)).sub ((hI₁_cd 0 1).mul (hI₁_cd 1 0))
  have hadj_cd (i j : Fin 2) : ContDiffOn ℝ ∞ (fun q ↦ (I₁ q).adjugate i j) U := by
    fin_cases i <;> fin_cases j
    · convert hI₁_cd 1 1 using 2; simp [Matrix.adjugate_fin_two]
    · convert (hI₁_cd 0 1).neg using 2; simp [Matrix.adjugate_fin_two]
    · convert (hI₁_cd 1 0).neg using 2; simp [Matrix.adjugate_fin_two]
    · convert hI₁_cd 0 0 using 2; simp [Matrix.adjugate_fin_two]
  have hA_cd (i j : Fin 2) : ContDiffOn ℝ ∞ (fun q ↦ A q i j) U := by
    have hinv_cd : ContDiffOn ℝ ∞ (fun q ↦ ((I₁ q).det)⁻¹) U :=
      hdet_cd.inv fun q hq ↦ (hdet_pos q hq).ne'
    have hmul_cd : ContDiffOn ℝ ∞ (fun q ↦ ((I₁ q).adjugate * G q) i j) U := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      exact ((hadj_cd i 0).mul (hG_cd 0 j)).add ((hadj_cd i 1).mul (hG_cd 1 j))
    exact hinv_cd.mul hmul_cd
  have hA_basis (q : ℝ²) (hq : q ∈ U) (k : Fin 2) :
      w₂ q k = A q 0 k • w₁ q 0 + A q 1 k • w₁ q 1 := by
    have hmem : w₂ q k ∈ Submodule.span ℝ (Set.range (w₁ q)) := by
      have hdecomp := lagrange_cross_decomp_lem36 (w₁ q 0) (w₁ q 1) (w₂ q k)
      have horth : inner ℝ (w₂ q k) (cross3 (w₁ q 0) (w₁ q 1)) = 0 := by
        have h1 : inner ℝ (w₂ q k) (tmbNormal w₁ q) = 0 := by
          rcases tmbNormal_eq_pm_on_properFrontal_lem36 hprop₁ hw₂ hq with hp | hm
          · rw [hp]; exact inner_base_tmbNormal w₂ q k
          · rw [hm, inner_neg_right, inner_base_tmbNormal w₂ q k, neg_zero]
        rw [tmbNormal_def, tmbCross_def, real_inner_smul_right] at h1
        have hn_ne : ‖cross3 (w₁ q 0) (w₁ q 1)‖ ≠ 0 :=
          norm_ne_zero_iff.mpr (hw₁.tmbCross_ne_zero hq)
        exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hn_ne)
      have hcn_sq : inner ℝ (cross3 (w₁ q 0) (w₁ q 1)) (cross3 (w₁ q 0) (w₁ q 1)) ≠ 0 := by
        rw [real_inner_self_eq_norm_sq]
        exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (hw₁.tmbCross_ne_zero hq))
      rw [horth, zero_smul, sub_zero] at hdecomp
      have hw₂_eq : w₂ q k =
          ((inner ℝ (cross3 (w₁ q 0) (w₁ q 1)) (cross3 (w₁ q 0) (w₁ q 1)))⁻¹ *
            (inner ℝ (w₁ q 1) (w₁ q 1) * inner ℝ (w₂ q k) (w₁ q 0) -
              inner ℝ (w₁ q 0) (w₁ q 1) * inner ℝ (w₂ q k) (w₁ q 1))) • w₁ q 0 +
          ((inner ℝ (cross3 (w₁ q 0) (w₁ q 1)) (cross3 (w₁ q 0) (w₁ q 1)))⁻¹ *
            (inner ℝ (w₁ q 0) (w₁ q 0) * inner ℝ (w₂ q k) (w₁ q 1) -
              inner ℝ (w₁ q 0) (w₁ q 1) * inner ℝ (w₂ q k) (w₁ q 0))) • w₁ q 1 := by
        calc
          w₂ q k = (inner ℝ (cross3 (w₁ q 0) (w₁ q 1)) (cross3 (w₁ q 0) (w₁ q 1)))⁻¹ •
              (inner ℝ (cross3 (w₁ q 0) (w₁ q 1)) (cross3 (w₁ q 0) (w₁ q 1)) • w₂ q k) := by
              rw [inv_smul_smul₀ hcn_sq]
          _ = _ := by rw [hdecomp, smul_add, smul_smul, smul_smul]
      rw [hw₂_eq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    rcases Finsupp.mem_span_range_iff_exists_finsupp.mp hmem with ⟨c, hc⟩
    have hc' : c 0 • w₁ q 0 + c 1 • w₁ q 1 = w₂ q k := by
      simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using hc
    have hI₁_unit : IsUnit (I₁ q).det := (hdet_pos q hq).ne'.isUnit
    have hI₁_inv : (I₁ q)⁻¹ = ((I₁ q).det)⁻¹ • (I₁ q).adjugate := by
      have h1 : (I₁ q).adjugate * I₁ q = (I₁ q).det • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
        Matrix.adjugate_mul (I₁ q)
      calc
        (I₁ q)⁻¹ = ((I₁ q).det)⁻¹ • (((I₁ q).det • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * (I₁ q)⁻¹) := by
            rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ (hdet_pos q hq).ne',
              one_smul]
        _ = ((I₁ q).det)⁻¹ • (((I₁ q).adjugate * I₁ q) * (I₁ q)⁻¹) := by rw [← h1]
        _ = ((I₁ q).det)⁻¹ • (I₁ q).adjugate := by
            rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hI₁_unit, Matrix.mul_one]
    have hG_col : (fun i ↦ G q i k) = I₁ q *ᵥ (fun i ↦ c i) := by
      ext i
      simp only [G, I₁, Matrix.of_apply, Matrix.mulVec, dotProduct, tmbFirstForm_apply,
        Fin.sum_univ_two, ← hc', inner_add_right, inner_smul_right]
      ring
    have hc_eq : (fun i ↦ c i) = fun i ↦ A q i k := by
      calc
        (fun i ↦ c i) = (I₁ q)⁻¹ *ᵥ (I₁ q *ᵥ (fun i ↦ c i)) := by
            rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hI₁_unit, Matrix.one_mulVec]
        _ = (((I₁ q).det)⁻¹ • (I₁ q).adjugate) *ᵥ (fun i ↦ G q i k) := by rw [hI₁_inv, hG_col]
        _ = fun i ↦ A q i k := by
            ext i
            simp only [A, Matrix.smul_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
              smul_eq_mul, Fin.sum_univ_two]
            ring
    rw [← hc', congrFun hc_eq 0, congrFun hc_eq 1]
  have hA_det_ne : ∀ q ∈ U, (A q).det ≠ 0 := by
    intro q hq hdet0
    obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hcomb : v 0 • w₂ q 0 + v 1 • w₂ q 1 = 0 := by
      rw [hA_basis q hq 0, hA_basis q hq 1]
      have hv0 : A q 0 0 * v 0 + A q 0 1 * v 1 = 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv_mul 0
      have hv1 : A q 1 0 * v 0 + A q 1 1 * v 1 = 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv_mul 1
      calc
        v 0 • (A q 0 0 • w₁ q 0 + A q 1 0 • w₁ q 1) +
            v 1 • (A q 0 1 • w₁ q 0 + A q 1 1 • w₁ q 1)
          = (A q 0 0 * v 0 + A q 0 1 * v 1) • w₁ q 0 +
            (A q 1 0 * v 0 + A q 1 1 * v 1) • w₁ q 1 := by module
        _ = (0 : ℝ) • w₁ q 0 + (0 : ℝ) • w₁ q 1 := by rw [hv0, hv1]
        _ = 0 := by simp
    have hli := Fintype.linearIndependent_iff.mp (hw₂.linearIndependent hq) v
      (by simpa [Fin.sum_univ_two] using hcomb)
    exact hv_ne (funext hli)
  have hL_rel : tmbLambda x w₁ p = tmbLambda x w₂ p * (A p)ᵀ := by
    have hcol (i : Fin 2) :
        tmbLambda x w₁ p i 0 • w₁ p 0 + tmbLambda x w₁ p i 1 • w₁ p 1 =
        (tmbLambda x w₂ p * (A p)ᵀ) i 0 • w₁ p 0 +
          (tmbLambda x w₂ p * (A p)ᵀ) i 1 • w₁ p 1 := by
      rw [← hw₁.paramTangent_eq_sum_base hpu i, hw₂.paramTangent_eq_sum_base hpu i,
        hA_basis p hpu 0, hA_basis p hpu 1]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
      module
    ext i j
    have hdiff : (tmbLambda x w₁ p i 0 - (tmbLambda x w₂ p * (A p)ᵀ) i 0) • w₁ p 0 +
        (tmbLambda x w₁ p i 1 - (tmbLambda x w₂ p * (A p)ᵀ) i 1) • w₁ p 1 = 0 := by
      calc
        (tmbLambda x w₁ p i 0 - (tmbLambda x w₂ p * (A p)ᵀ) i 0) • w₁ p 0 +
            (tmbLambda x w₁ p i 1 - (tmbLambda x w₂ p * (A p)ᵀ) i 1) • w₁ p 1
          = (tmbLambda x w₁ p i 0 • w₁ p 0 + tmbLambda x w₁ p i 1 • w₁ p 1) -
            ((tmbLambda x w₂ p * (A p)ᵀ) i 0 • w₁ p 0 +
              (tmbLambda x w₂ p * (A p)ᵀ) i 1 • w₁ p 1) := by module
        _ = 0 := by rw [hcol i, sub_self]
    have hc := Fintype.linearIndependent_iff.mp (hw₁.linearIndependent hpu)
      ![tmbLambda x w₁ p i 0 - (tmbLambda x w₂ p * (A p)ᵀ) i 0,
        tmbLambda x w₁ p i 1 - (tmbLambda x w₂ p * (A p)ᵀ) i 1]
      (by simpa [Fin.sum_univ_two] using hdiff)
    fin_cases j
    · exact sub_eq_zero.mp (hc 0)
    · exact sub_eq_zero.mp (hc 1)
  have hnorm_q (q : ℝ²) (hq : q ∈ U) :
      tmbNormal w₂ q = (if 0 < (A q).det then (1 : ℝ) else -1) • tmbNormal w₁ q := by
    have hcr : tmbCross w₂ q = (A q).det • tmbCross w₁ q := by
      rw [tmbCross_def, tmbCross_def, hA_basis q hq 0, hA_basis q hq 1, cross3_def, cross3_def,
        Matrix.det_fin_two]
      ext k; fin_cases k <;> simp [cross_apply] <;> ring
    rw [tmbNormal_def, hcr, norm_smul, Real.norm_eq_abs, tmbNormal_def]
    rcases lt_or_gt_of_ne (hA_det_ne q hq) with hneg | hpos
    · rw [abs_of_neg hneg, ite_eq_right_iff.mpr fun hp ↦ absurd hp (not_lt.mpr hneg.le),
        mul_inv, inv_neg, neg_mul, neg_smul, neg_smul, smul_smul, mul_assoc,
        mul_comm ‖tmbCross w₁ q‖⁻¹, ← mul_assoc, inv_mul_cancel₀ hneg.ne, one_mul, one_smul]
    · rw [abs_of_pos hpos, ite_eq_left_iff.mpr fun hn ↦ absurd hpos hn, one_smul,
        mul_inv, smul_smul, mul_assoc, mul_comm ‖tmbCross w₁ q‖⁻¹, ← mul_assoc,
        inv_mul_cancel₀ hpos.ne', one_mul]
  let s : ℝ := if 0 < (A p).det then 1 else -1
  have hs_sq : s * s = 1 := by dsimp [s]; split_ifs <;> norm_num
  have hAdet_cont : ContinuousAt (fun q ↦ (A q).det) p := by
    have heq : (fun q ↦ (A q).det) = fun q ↦ A q 0 0 * A q 1 1 - A q 0 1 * A q 1 0 := by
      funext q; simp [Matrix.det_fin_two]
    rw [heq]
    have hnhds := hw₁.isOpen.mem_nhds hpu
    exact (((hA_cd 0 0).continuousOn.continuousAt hnhds).mul
      ((hA_cd 1 1).continuousOn.continuousAt hnhds)).sub
      (((hA_cd 0 1).continuousOn.continuousAt hnhds).mul
      ((hA_cd 1 0).continuousOn.continuousAt hnhds))
  have hs_ev : ∀ᶠ q in 𝓝 p, (if 0 < (A q).det then (1 : ℝ) else -1) = s := by
    rcases lt_or_gt_of_ne (hA_det_ne p hpu) with hneg | hpos
    · filter_upwards [hAdet_cont.eventually (gt_mem_nhds hneg)] with q hq
      simp [s, not_lt.mpr hq.le, not_lt.mpr hneg.le]
    · filter_upwards [hAdet_cont.eventually (lt_mem_nhds hpos)] with q hq
      simp [s, hq, hpos]
  have hn_ev : tmbNormal w₂ =ᶠ[𝓝 p] fun q ↦ s • tmbNormal w₁ q := by
    filter_upwards [hw₁.isOpen.mem_nhds hpu, hs_ev] with q hq hsq
    rw [hnorm_q q hq, hsq]
  have hnd₁ : DifferentiableAt ℝ (tmbNormal w₁) p :=
    (hw₁.contDiffOn_tmbNormal.contDiffAt (hw₁.isOpen.mem_nhds hpu)).differentiableAt (by simp)
  have hsMu_rel : s • tmbMu w₁ p = tmbMu w₂ p * (A p)ᵀ := by
    have hcol (i : Fin 2) :
        (s • tmbMu w₁ p) i 0 • w₁ p 0 + (s • tmbMu w₁ p) i 1 • w₁ p 1 =
        (tmbMu w₂ p * (A p)ᵀ) i 0 • w₁ p 0 + (tmbMu w₂ p * (A p)ᵀ) i 1 • w₁ p 1 := by
      have hderiv : ParametricSurface.paramTangent (tmbNormal w₂) p i =
          s • ParametricSurface.paramTangent (tmbNormal w₁) p i := by
        rw [ParametricSurface.paramTangent_def, hn_ev.fderiv_eq]
        have hsmul : (fun q ↦ s • tmbNormal w₁ q) = s • tmbNormal w₁ := rfl
        rw [hsmul, fderiv_const_smul hnd₁ s, smul_apply,
          ← ParametricSurface.paramTangent_def]
      have hLHS : tmbMu w₂ p i 0 • w₂ p 0 + tmbMu w₂ p i 1 • w₂ p 1 =
          s • (tmbMu w₁ p i 0 • w₁ p 0 + tmbMu w₁ p i 1 • w₁ p 1) := by
        rw [← hw₂.paramTangent_tmbNormal_eq_sum_base hpu i, hderiv,
          hw₁.paramTangent_tmbNormal_eq_sum_base hpu i]
      rw [hA_basis p hpu 0, hA_basis p hpu 1] at hLHS
      simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul,
        Fin.sum_univ_two]
      calc
        (s * tmbMu w₁ p i 0) • w₁ p 0 + (s * tmbMu w₁ p i 1) • w₁ p 1
          = s • (tmbMu w₁ p i 0 • w₁ p 0 + tmbMu w₁ p i 1 • w₁ p 1) := by module
        _ = tmbMu w₂ p i 0 • (A p 0 0 • w₁ p 0 + A p 1 0 • w₁ p 1) +
            tmbMu w₂ p i 1 • (A p 0 1 • w₁ p 0 + A p 1 1 • w₁ p 1) := hLHS.symm
        _ = (tmbMu w₂ p i 0 * A p 0 0 + tmbMu w₂ p i 1 * A p 0 1) • w₁ p 0 +
            (tmbMu w₂ p i 0 * A p 1 0 + tmbMu w₂ p i 1 * A p 1 1) • w₁ p 1 := by module
    ext i j
    have hdiff : ((s • tmbMu w₁ p) i 0 - (tmbMu w₂ p * (A p)ᵀ) i 0) • w₁ p 0 +
        ((s • tmbMu w₁ p) i 1 - (tmbMu w₂ p * (A p)ᵀ) i 1) • w₁ p 1 = 0 := by
      calc
        ((s • tmbMu w₁ p) i 0 - (tmbMu w₂ p * (A p)ᵀ) i 0) • w₁ p 0 +
            ((s • tmbMu w₁ p) i 1 - (tmbMu w₂ p * (A p)ᵀ) i 1) • w₁ p 1
          = ((s • tmbMu w₁ p) i 0 • w₁ p 0 + (s • tmbMu w₁ p) i 1 • w₁ p 1) -
            ((tmbMu w₂ p * (A p)ᵀ) i 0 • w₁ p 0 +
              (tmbMu w₂ p * (A p)ᵀ) i 1 • w₁ p 1) := by module
        _ = 0 := by rw [hcol i, sub_self]
    have hc := Fintype.linearIndependent_iff.mp (hw₁.linearIndependent hpu)
      ![(s • tmbMu w₁ p) i 0 - (tmbMu w₂ p * (A p)ᵀ) i 0,
        (s • tmbMu w₁ p) i 1 - (tmbMu w₂ p * (A p)ᵀ) i 1]
      (by simpa [Fin.sum_univ_two] using hdiff)
    fin_cases j
    · exact sub_eq_zero.mp (hc 0)
    · exact sub_eq_zero.mp (hc 1)
  refine ⟨A p, hA_det_ne p hpu, hL_rel, ?_⟩
  calc
    tmbMu w₁ p = (s * s) • tmbMu w₁ p := by rw [hs_sq, one_smul]
    _ = s • (s • tmbMu w₁ p) := by rw [mul_smul]
    _ = s • (tmbMu w₂ p * (A p)ᵀ) := by rw [hsMu_rel]

/-- Under a change between two tangent moving bases `w₁` and `w₂` of a proper frontal `(x, w₁)`
on `U`, at every `p ∈ U` there exists a nonzero scalar `c` such that
`K_{w₁}(p) = c · K_{w₂}(p)` and `H_{w₁}(p) = |c| · H_{w₂}(p)`. In particular, the vanishing of
`K_Ω(p)` and the sign of `H_Ω(p)` are independent of the tangent moving base. -/
theorem tmbRelCurv_and_tmbRelMeanCurv_changeOfBasis
    {x : ℝ² → ℝ³} {w₁ w₂ : ℝ² → (Fin 2 → ℝ³)} {U : Set ℝ²}
    (hprop₁ : IsProperFrontalOn x w₁ U) (hw₂ : IsTangentMovingBaseOn x w₂ U)
    {p : ℝ²} (hpu : p ∈ U) :
    ∃ c : ℝ, c ≠ 0 ∧
      tmbRelCurv w₁ p = c * tmbRelCurv w₂ p ∧
      tmbRelMeanCurv x w₁ p = |c| * tmbRelMeanCurv x w₂ p := by
  obtain ⟨A, hAdet, hL, hM⟩ := exists_tmb_change_matrix hprop₁ hw₂ hpu
  let B : Matrix (Fin 2) (Fin 2) ℝ := Aᵀ
  let s : ℝ := if 0 < A.det then 1 else -1
  have hBdet : B.det = A.det := Matrix.det_transpose A
  have hs_sq : s ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
  have hs_mul_det : s * A.det = |A.det| := by
    dsimp [s]
    rcases lt_or_gt_of_ne hAdet with hneg | hpos
    · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp (not_lt.mpr hneg.le), abs_of_neg hneg]; ring
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hpos hn, abs_of_pos hpos]; ring
  refine ⟨A.det, hAdet, ?_, ?_⟩
  · rw [tmbRelCurv_def, tmbRelCurv_def, hM, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul,
      Matrix.det_transpose]
    change s ^ 2 * ((tmbMu w₂ p).det * A.det) = A.det * (tmbMu w₂ p).det
    rw [hs_sq]; ring
  · have hW : tmbWeingarten x w₁ p = |A.det| • tmbWeingarten x w₂ p := by
      rw [tmbWeingarten_def, tmbWeingarten_def, hM, hL]
      change (s • (tmbMu w₂ p * B)) * (tmbLambda x w₂ p * B).adjugate =
        |A.det| • (tmbMu w₂ p * (tmbLambda x w₂ p).adjugate)
      rw [Matrix.adjugate_mul_distrib, Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B,
        Matrix.mul_adjugate, hBdet, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, smul_smul,
        hs_mul_det]
    rw [tmbRelMeanCurv_def, tmbRelMeanCurv_def, hW, Matrix.trace_smul, smul_eq_mul]
    ring

/-! ### 2. Cuspidal-Edge Counterexample and Curvature Computation at `0` -/

/-- Counterexample surface `x(u, v) = (u, v², v³)` (the standard cuspidal edge) used to refute
the positivity claim `l ∈ ℝ⁺` in Lemma 3.1 (`\label{lem1}`). -/
def errataLem36Map (q : ℝ²) : ℝ³ :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![q 0, (q 1) ^ 2, (q 1) ^ 3]

/-- Definitional unfolding of `errataLem36Map`. -/
theorem errataLem36Map_def :
    errataLem36Map = fun q : ℝ² ↦ (toLp 2 ![q 0, (q 1) ^ 2, (q 1) ^ 3] : ℝ³) := by
  rfl

/-- Pointwise evaluation of `errataLem36Map`. -/
@[simp] theorem errataLem36Map_apply (q : ℝ²) :
    errataLem36Map q = (toLp 2 ![q 0, (q 1) ^ 2, (q 1) ^ 3] : ℝ³) := by
  rfl

/-- Tangent moving base `Ω(u, v) = ((1, 0, 0), (0, 2, 3 v))` for `errataLem36Map`. -/
def errataLem36Tmb (q : ℝ²) : Fin 2 → ℝ³ :=
  ![(EuclideanSpace.equiv (Fin 3) ℝ).symm ![1, 0, 0],
    (EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, 2, 3 * q 1]]

/-- Definitional unfolding of `errataLem36Tmb`. -/
theorem errataLem36Tmb_def :
    errataLem36Tmb = fun q : ℝ² ↦
      ![(toLp 2 ![1, 0, 0] : ℝ³), (toLp 2 ![0, 2, 3 * q 1] : ℝ³)] := by
  rfl

/-- Pointwise evaluation of `errataLem36Tmb`. -/
@[simp] theorem errataLem36Tmb_apply (q : ℝ²) :
    errataLem36Tmb q = ![(toLp 2 ![1, 0, 0] : ℝ³), (toLp 2 ![0, 2, 3 * q 1] : ℝ³)] := by
  rfl

private lemma toLp3_ext_lem36 {x y : ℝ³} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) :
    x = y := by
  ext i; fin_cases i <;> assumption

private lemma inner_toLp3_lem36 (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    inner ℝ (toLp 2 ![a₀, a₁, a₂] : ℝ³) (toLp 2 ![b₀, b₁, b₂] : ℝ³) =
      a₀ * b₀ + a₁ * b₁ + a₂ * b₂ := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  ring

private lemma contDiff_toLp3_lem36 {f₀ f₁ f₂ : ℝ² → ℝ}
    (h0 : ContDiff ℝ ∞ f₀) (h1 : ContDiff ℝ ∞ f₁) (h2 : ContDiff ℝ ∞ f₂) :
    ContDiff ℝ ∞ (fun q : ℝ² ↦ (toLp 2 ![f₀ q, f₁ q, f₂ q] : ℝ³)) := by
  have hpi : ContDiff ℝ ∞ (fun q : ℝ² ↦ (![f₀ q, f₁ q, f₂ q] : Fin 3 → ℝ)) :=
    contDiff_pi.mpr fun i ↦ by fin_cases i <;> assumption
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.contDiff.comp hpi

private lemma diff_toLp3_lem36 {f₀ f₁ f₂ : ℝ² → ℝ}
    (h0 : Differentiable ℝ f₀) (h1 : Differentiable ℝ f₁) (h2 : Differentiable ℝ f₂) :
    Differentiable ℝ (fun q : ℝ² ↦ (toLp 2 ![f₀ q, f₁ q, f₂ q] : ℝ³)) := by
  have hpi : Differentiable ℝ (fun q : ℝ² ↦ (![f₀ q, f₁ q, f₂ q] : Fin 3 → ℝ)) :=
    differentiable_pi.mpr fun i ↦ by fin_cases i <;> assumption
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.differentiable.comp hpi

private lemma partialU_coord0_lem36 (q : ℝ²) : partialU (fun r : ℝ² ↦ r 0) q = 1 := by
  have h : partialU (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0) q = 1 := by
    rw [partialU_def,
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.fderiv]
    simp [PiLp.proj_apply]
  exact h

private lemma partialV_coord0_lem36 (q : ℝ²) : partialV (fun r : ℝ² ↦ r 0) q = 0 := by
  have h : partialV (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0) q = 0 := by
    rw [partialV_def,
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.fderiv]
    simp [PiLp.proj_apply]
  exact h

private lemma partialU_coord1_lem36 (q : ℝ²) : partialU (fun r : ℝ² ↦ r 1) q = 0 := by
  have h : partialU (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1) q = 0 := by
    rw [partialU_def,
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt.fderiv]
    simp [PiLp.proj_apply]
  exact h

private lemma partialV_coord1_lem36 (q : ℝ²) : partialV (fun r : ℝ² ↦ r 1) q = 1 := by
  have h : partialV (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1) q = 1 := by
    rw [partialV_def,
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt.fderiv]
    simp [PiLp.proj_apply]
  exact h

private lemma partialU_pow_lem36 {f : ℝ² → ℝ} (hf : Differentiable ℝ f) (n : ℕ) (q : ℝ²) :
    partialU (fun r ↦ f r ^ n) q = (n : ℝ) * f q ^ (n - 1) * partialU f q := by
  rw [partialU_def, ((hf q).hasFDerivAt.pow n).fderiv]
  simp [partialU_def]

private lemma partialV_pow_lem36 {f : ℝ² → ℝ} (hf : Differentiable ℝ f) (n : ℕ) (q : ℝ²) :
    partialV (fun r ↦ f r ^ n) q = (n : ℝ) * f q ^ (n - 1) * partialV f q := by
  rw [partialV_def, ((hf q).hasFDerivAt.pow n).fderiv]
  simp [partialV_def]

private lemma partialU_toLp3_lem36 {f₀ f₁ f₂ : ℝ² → ℝ}
    (h0 : Differentiable ℝ f₀) (h1 : Differentiable ℝ f₁) (h2 : Differentiable ℝ f₂) (q : ℝ²) :
    partialU (fun r : ℝ² ↦ (toLp 2 ![f₀ r, f₁ r, f₂ r] : ℝ³)) q =
      (toLp 2 ![partialU f₀ q, partialU f₁ q, partialU f₂ q] : ℝ³) := by
  have hf := diff_toLp3_lem36 h0 h1 h2
  have hcomp (i : Fin 3) :
      (partialU (fun r : ℝ² ↦ (toLp 2 ![f₀ r, f₁ r, f₂ r] : ℝ³)) q) i =
        partialU (fun r : ℝ² ↦ (![f₀ r, f₁ r, f₂ r] : Fin 3 → ℝ) i) q := by
    have h := ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt.comp q
      (hf q).hasFDerivAt).fderiv
    have hval := congrArg (fun L : ℝ² →L[ℝ] ℝ ↦ L (EuclideanSpace.single 0 1)) h
    simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply] at hval
    exact hval.symm
  apply toLp3_ext_lem36 <;> simp [hcomp]

private lemma partialV_toLp3_lem36 {f₀ f₁ f₂ : ℝ² → ℝ}
    (h0 : Differentiable ℝ f₀) (h1 : Differentiable ℝ f₁) (h2 : Differentiable ℝ f₂) (q : ℝ²) :
    partialV (fun r : ℝ² ↦ (toLp 2 ![f₀ r, f₁ r, f₂ r] : ℝ³)) q =
      (toLp 2 ![partialV f₀ q, partialV f₁ q, partialV f₂ q] : ℝ³) := by
  have hf := diff_toLp3_lem36 h0 h1 h2
  have hcomp (i : Fin 3) :
      (partialV (fun r : ℝ² ↦ (toLp 2 ![f₀ r, f₁ r, f₂ r] : ℝ³)) q) i =
        partialV (fun r : ℝ² ↦ (![f₀ r, f₁ r, f₂ r] : Fin 3 → ℝ) i) q := by
    have h := ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt.comp q
      (hf q).hasFDerivAt).fderiv
    have hval := congrArg (fun L : ℝ² →L[ℝ] ℝ ↦ L (EuclideanSpace.single 1 1)) h
    simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply] at hval
    exact hval.symm
  apply toLp3_ext_lem36 <;> simp [hcomp]

private lemma errataLem36_partials (q : ℝ²) :
    partialU errataLem36Map q = errataLem36Tmb q 0 ∧
      partialV errataLem36Map q = (q 1) • errataLem36Tmb q 1 := by
  have hcoord0 : Differentiable ℝ (fun r : ℝ² ↦ r 0) :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).differentiable
  have hcoord1 : Differentiable ℝ (fun r : ℝ² ↦ r 1) :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).differentiable
  have hd1 : Differentiable ℝ (fun r : ℝ² ↦ r 1 ^ 2) := hcoord1.pow 2
  have hd2 : Differentiable ℝ (fun r : ℝ² ↦ r 1 ^ 3) := hcoord1.pow 3
  refine ⟨?_, ?_⟩
  · rw [errataLem36Map_def, partialU_toLp3_lem36 hcoord0 hd1 hd2,
      errataLem36Tmb_apply]
    apply toLp3_ext_lem36
    · simp [partialU_coord0_lem36]
    · simp [partialU_pow_lem36 hcoord1 2 q, partialU_coord1_lem36]
    · simp [partialU_pow_lem36 hcoord1 3 q, partialU_coord1_lem36]
  · rw [errataLem36Map_def, partialV_toLp3_lem36 hcoord0 hd1 hd2,
      errataLem36Tmb_apply]
    apply toLp3_ext_lem36
    · simp [partialV_coord0_lem36]
    · simp [partialV_pow_lem36 hcoord1 2 q, partialV_coord1_lem36]; ring
    · simp [partialV_pow_lem36 hcoord1 3 q, partialV_coord1_lem36]; ring

private lemma errataLem36_isTmb :
    IsTangentMovingBaseOn errataLem36Map errataLem36Tmb Set.univ := by
  have hc0 : ContDiff ℝ ∞ (fun r : ℝ² ↦ r 0) :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).contDiff
  have hc1 : ContDiff ℝ ∞ (fun r : ℝ² ↦ r 1) :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).contDiff
  have hxd : ContDiff ℝ ∞ errataLem36Map := by
    rw [errataLem36Map_def]
    exact contDiff_toLp3_lem36 hc0 (hc1.pow 2) (hc1.pow 3)
  have hwd : ContDiff ℝ ∞ errataLem36Tmb := by
    rw [errataLem36Tmb_def]
    exact contDiff_pi.mpr fun i ↦ by
      fin_cases i
      · exact contDiff_toLp3_lem36 contDiff_const contDiff_const contDiff_const
      · exact contDiff_toLp3_lem36 contDiff_const contDiff_const (contDiff_const.mul hc1)
  refine ⟨isOpen_univ, hxd.contDiffOn, hwd.contDiffOn, fun q _ ↦ ?_⟩
  have hli : LinearIndependent ℝ (errataLem36Tmb q) := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hsum : c 0 • errataLem36Tmb q 0 + c 1 • errataLem36Tmb q 1 = 0 := by
      simpa [Fin.sum_univ_two] using hc
    have h0 : c 0 = 0 := by
      simpa [errataLem36Tmb_apply] using congrArg (fun v : ℝ³ ↦ v 0) hsum
    have h1 : c 1 * 2 = 0 := by
      simpa [errataLem36Tmb_apply] using congrArg (fun v : ℝ³ ↦ v 1) hsum
    intro i
    fin_cases i
    · exact h0
    · dsimp; linarith
  exact ⟨hli, (errataLem36_partials q).1 ▸ Submodule.subset_span ⟨0, rfl⟩,
    (errataLem36_partials q).2 ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)⟩

private lemma errataLem36_tmbLambda (q : ℝ²) :
    tmbLambda errataLem36Map errataLem36Tmb q = !![1, 0; 0, q 1] := by
  have hw := errataLem36_isTmb
  have hli := Fintype.linearIndependent_iff.mp (hw.linearIndependent (mem_univ q))
  ext i j
  fin_cases i
  · have h0 := hw.paramTangent_eq_sum_base (mem_univ q) 0
    rw [← partialU_eq_paramTangent, (errataLem36_partials q).1] at h0
    have hc := hli ![tmbLambda errataLem36Map errataLem36Tmb q 0 0 - 1,
        tmbLambda errataLem36Map errataLem36Tmb q 0 1] (by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, sub_smul, one_smul]
      calc
        tmbLambda errataLem36Map errataLem36Tmb q 0 0 • errataLem36Tmb q 0 -
            errataLem36Tmb q 0 +
            tmbLambda errataLem36Map errataLem36Tmb q 0 1 • errataLem36Tmb q 1
          = (tmbLambda errataLem36Map errataLem36Tmb q 0 0 • errataLem36Tmb q 0 +
              tmbLambda errataLem36Map errataLem36Tmb q 0 1 • errataLem36Tmb q 1) -
            errataLem36Tmb q 0 := by module
        _ = 0 := by rw [← h0, sub_self])
    fin_cases j
    · simpa using sub_eq_zero.mp (hc 0)
    · simpa using hc 1
  · have h1 := hw.paramTangent_eq_sum_base (mem_univ q) 1
    rw [← partialV_eq_paramTangent, (errataLem36_partials q).2] at h1
    have hc := hli ![tmbLambda errataLem36Map errataLem36Tmb q 1 0,
        tmbLambda errataLem36Map errataLem36Tmb q 1 1 - q 1] (by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, sub_smul]
      calc
        tmbLambda errataLem36Map errataLem36Tmb q 1 0 • errataLem36Tmb q 0 +
            (tmbLambda errataLem36Map errataLem36Tmb q 1 1 • errataLem36Tmb q 1 -
              q 1 • errataLem36Tmb q 1)
          = (tmbLambda errataLem36Map errataLem36Tmb q 1 0 • errataLem36Tmb q 0 +
              tmbLambda errataLem36Map errataLem36Tmb q 1 1 • errataLem36Tmb q 1) -
            q 1 • errataLem36Tmb q 1 := by module
        _ = 0 := by rw [← h1, sub_self])
    fin_cases j
    · simpa using hc 0
    · simpa using sub_eq_zero.mp (hc 1)

private lemma errataLem36_tmbSecondForm (q : ℝ²) :
    tmbSecondForm errataLem36Tmb q = !![0, 0; 0, 6 / √(9 * q 1 ^ 2 + 4)] := by
  have hcoord1 : Differentiable ℝ (fun r : ℝ² ↦ r 1) :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).differentiable
  let c : ℝ² → ℝ³ := fun r ↦ (toLp 2 ![0, -3 * r 1, 2] : ℝ³)
  let d : ℝ² → ℝ := fun r ↦ 9 * r 1 ^ 2 + 4
  have hcr (r : ℝ²) : tmbCross errataLem36Tmb r = c r := by
    rw [tmbCross_def]
    apply toLp3_ext_lem36 <;>
      simp [c, errataLem36Tmb_apply, cross3_def, cross_apply]
  have hd_eq (r : ℝ²) : ‖c r‖ ^ 2 = d r := by
    rw [← real_inner_self_eq_norm_sq]; dsimp [c, d]; rw [inner_toLp3_lem36]; ring
  have hc1_diff : Differentiable ℝ (fun r : ℝ² ↦ -3 * r 1) := hcoord1.const_mul (-3)
  have hc_diff : Differentiable ℝ c :=
    diff_toLp3_lem36 (differentiable_const 0) hc1_diff (differentiable_const 2)
  have hd_diff : Differentiable ℝ d :=
    ((hcoord1.pow 2).const_mul 9).add (differentiable_const 4)
  have hd_pos : 0 < d q := by dsimp [d]; positivity
  have hsinv_diff : DifferentiableAt ℝ (fun r ↦ (√(d r))⁻¹) q :=
    ((hd_diff q).sqrt hd_pos.ne').inv (Real.sqrt_ne_zero'.mpr hd_pos)
  have hn_eq : tmbNormal errataLem36Tmb = fun r ↦ (√(d r))⁻¹ • c r := by
    funext r; rw [tmbNormal_def, hcr r, ← Real.sqrt_sq (norm_nonneg _), hd_eq r]
  have horth (i : Fin 2) : inner ℝ (errataLem36Tmb q i) (c q) = 0 := by
    have h0 := inner_base_tmbNormal errataLem36Tmb q i
    rw [tmbNormal_def, real_inner_smul_right, hcr q] at h0
    have hne : ‖c q‖⁻¹ ≠ 0 := by
      rw [ne_eq, inv_eq_zero, ← sq_eq_zero_iff, hd_eq q]; exact hd_pos.ne'
    exact (mul_eq_zero.mp h0).resolve_left hne
  have hcu : partialU c q = (toLp 2 ![0, 0, 0] : ℝ³) := by
    rw [partialU_toLp3_lem36 (differentiable_const 0) hc1_diff (differentiable_const 2)]
    apply toLp3_ext_lem36
    · exact partialU_const 0 q
    · change partialU (fun r : ℝ² ↦ -3 * r 1) q = 0
      rw [partialU_mul (differentiable_const (-3) q) (hcoord1 q), partialU_const,
        partialU_coord1_lem36]; ring
    · exact partialU_const 2 q
  have hcv : partialV c q = (toLp 2 ![0, -3, 0] : ℝ³) := by
    rw [partialV_toLp3_lem36 (differentiable_const 0) hc1_diff (differentiable_const 2)]
    apply toLp3_ext_lem36
    · exact partialV_const 0 q
    · change partialV (fun r : ℝ² ↦ -3 * r 1) q = -3
      rw [partialV_mul (differentiable_const (-3) q) (hcoord1 q), partialV_const,
        partialV_coord1_lem36]; ring
    · exact partialV_const 2 q
  have hw0 : errataLem36Tmb q 0 = (toLp 2 ![1, 0, 0] : ℝ³) := by
    simp [errataLem36Tmb_apply]
  have hw1 : errataLem36Tmb q 1 = (toLp 2 ![0, 2, 3 * q 1] : ℝ³) := by
    simp [errataLem36Tmb_apply]
  ext i j
  fin_cases i <;> fin_cases j
  · change -inner ℝ (errataLem36Tmb q 0) (partialU (tmbNormal errataLem36Tmb) q) = 0
    rw [hn_eq, partialU_smul hsinv_diff (hc_diff q), inner_add_right, real_inner_smul_right,
      real_inner_smul_right, horth 0, mul_zero, zero_add, hcu, hw0, inner_toLp3_lem36]; ring
  · change -inner ℝ (errataLem36Tmb q 0) (partialV (tmbNormal errataLem36Tmb) q) = 0
    rw [hn_eq, partialV_smul hsinv_diff (hc_diff q), inner_add_right, real_inner_smul_right,
      real_inner_smul_right, horth 0, mul_zero, zero_add, hcv, hw0, inner_toLp3_lem36]; ring
  · change -inner ℝ (errataLem36Tmb q 1) (partialU (tmbNormal errataLem36Tmb) q) = 0
    rw [hn_eq, partialU_smul hsinv_diff (hc_diff q), inner_add_right, real_inner_smul_right,
      real_inner_smul_right, horth 1, mul_zero, zero_add, hcu, hw1, inner_toLp3_lem36]; ring
  · change -inner ℝ (errataLem36Tmb q 1) (partialV (tmbNormal errataLem36Tmb) q) =
      6 / √(9 * q 1 ^ 2 + 4)
    rw [hn_eq, partialV_smul hsinv_diff (hc_diff q), inner_add_right, real_inner_smul_right,
      real_inner_smul_right, horth 1, mul_zero, zero_add, hcv, hw1, inner_toLp3_lem36]
    dsimp [d]; ring

private lemma errataLem36_tmbFirstForm (q : ℝ²) :
    tmbFirstForm errataLem36Tmb q = !![1, 0; 0, 9 * q 1 ^ 2 + 4] := by
  have hw0 : errataLem36Tmb q 0 = (toLp 2 ![1, 0, 0] : ℝ³) := by simp [errataLem36Tmb_apply]
  have hw1 : errataLem36Tmb q 1 = (toLp 2 ![0, 2, 3 * q 1] : ℝ³) := by simp [errataLem36Tmb_apply]
  ext i j
  fin_cases i <;> fin_cases j
  · change inner ℝ (errataLem36Tmb q 0) (errataLem36Tmb q 0) = 1
    rw [hw0, inner_toLp3_lem36]; ring
  · change inner ℝ (errataLem36Tmb q 0) (errataLem36Tmb q 1) = 0
    rw [hw0, hw1, inner_toLp3_lem36]; ring
  · change inner ℝ (errataLem36Tmb q 1) (errataLem36Tmb q 0) = 0
    rw [hw0, hw1, inner_toLp3_lem36]; ring
  · change inner ℝ (errataLem36Tmb q 1) (errataLem36Tmb q 1) = 9 * q 1 ^ 2 + 4
    rw [hw1, inner_toLp3_lem36]; ring

private lemma errataLem36_tmbMu (q : ℝ²) :
    tmbMu errataLem36Tmb q = !![0, 0; 0, -(6 / ((9 * q 1 ^ 2 + 4) * √(9 * q 1 ^ 2 + 4)))] := by
  have hd_pos : 0 < 9 * q 1 ^ 2 + 4 := by positivity
  have hI_inv : (tmbFirstForm errataLem36Tmb q)⁻¹ = !![1, 0; 0, (9 * q 1 ^ 2 + 4)⁻¹] := by
    rw [errataLem36_tmbFirstForm, Matrix.inv_def, Ring.inverse_eq_inv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.adjugate_fin_two, Matrix.det_fin_two]
    field_simp [hd_pos.ne']
  rw [tmbMu_def, errataLem36_tmbSecondForm, hI_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, div_eq_mul_inv, mul_assoc]

/-- Non-vacuity witness: `(errataLem36Map, errataLem36Tmb)` satisfies every standing hypothesis
of Lemma 3.1 on `Set.univ`, with rank-1 singular point `0 ∈ singularSet errataLem36Map`. -/
theorem errataLem36_standing_hypotheses :
    IsProperFrontOn errataLem36Map errataLem36Tmb Set.univ ∧
      IsTangentMovingBaseOn errataLem36Map errataLem36Tmb Set.univ ∧
      IsFrontOn errataLem36Map (tmbNormal errataLem36Tmb) Set.univ ∧
      (0 : ℝ²) ∈ singularSet errataLem36Map ∧
      IsRankOneSingularPoint errataLem36Map 0 := by
  have hw := errataLem36_isTmb
  have hlam (q : ℝ²) : tmbDensity errataLem36Map errataLem36Tmb q = q 1 := by
    rw [tmbDensity_def, errataLem36_tmbLambda, Matrix.det_fin_two]; simp
  have hdense : (Set.univ : Set ℝ²) ⊆ closure (Set.univ \ singularSet errataLem36Map) := by
    intro q _
    rw [Metric.mem_closure_iff]; intro ε hε
    let v₁ : ℝ := if q 1 = 0 then ε / 2 else q 1
    let r : ℝ² := (toLp 2 ![q 0, v₁] : ℝ²)
    have hv₁_ne : v₁ ≠ 0 := by dsimp [v₁]; split_ifs with h <;> [linarith; exact h]
    refine ⟨r, (mem_diff_singularSet_iff_tmbDensity_ne_zero hw (mem_univ r)).mpr (by
      rw [hlam]; exact hv₁_ne), ?_⟩
    have hdiff : q - r = (q 1 - v₁) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext i; fin_cases i <;> simp [r, v₁]
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs]; simp
    dsimp [v₁]; split_ifs with h
    · simp [h, abs_of_pos (by linarith : 0 < ε / 2), hε]
    · simp [hε]
  have hfront : IsFrontOn errataLem36Map (tmbNormal errataLem36Tmb) Set.univ := by
    rw [isFrontOn_iff_relCurvs_ne_zero hw]
    intro q ⟨_, hqsing⟩
    right
    have hH : tmbRelMeanCurv errataLem36Map errataLem36Tmb q =
        3 / ((9 * q 1 ^ 2 + 4) * √(9 * q 1 ^ 2 + 4)) := by
      rw [tmbRelMeanCurv_def, tmbWeingarten_def, errataLem36_tmbMu, errataLem36_tmbLambda,
        Matrix.trace_fin_two]
      simp [Matrix.mul_apply, Matrix.adjugate_fin_two, Fin.sum_univ_two]
      ring
    rw [hH]
    exact (by positivity : (0 : ℝ) < _).ne'
  have h0sing : (0 : ℝ²) ∈ singularSet errataLem36Map := by
    by_contra hns
    have hne := (mem_diff_singularSet_iff_tmbDensity_ne_zero hw (mem_univ 0)).mp ⟨mem_univ 0, hns⟩
    simp [hlam] at hne
  have hrk1 : IsRankOneSingularPoint errataLem36Map 0 := by
    refine ⟨h0sing, fun h0 ↦ ?_⟩
    have hL0 := (isRankZeroSingularPoint_iff_tmbLambda_eq_zero hw (mem_univ 0)).mp h0
    have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hL0
    rw [errataLem36_tmbLambda] at h1
    simp at h1
  exact ⟨⟨⟨hw, hdense⟩, hfront⟩, hw, hfront, h0sing, hrk1⟩

/-- Explicit relative curvature values at `0` on `(errataLem36Map, errataLem36Tmb)`:
`K_Ω(0) = 0` and `H_Ω(0) = 3 / 8 > 0`. -/
theorem errataLem36_relCurvs_zero :
    tmbRelCurv errataLem36Tmb 0 = 0 ∧
      tmbRelMeanCurv errataLem36Map errataLem36Tmb 0 = 3 / 8 := by
  have hsqrt4 : √((9 : ℝ) * (0 : ℝ²) 1 ^ 2 + 4) = 2 := by
    have h4 : (9 : ℝ) * (0 : ℝ²) 1 ^ 2 + 4 = (2 : ℝ) ^ 2 := by simp; norm_num
    rw [h4, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_⟩
  · rw [tmbRelCurv_def, errataLem36_tmbMu, Matrix.det_fin_two]; simp
  · rw [tmbRelMeanCurv_def, tmbWeingarten_def, errataLem36_tmbMu, errataLem36_tmbLambda,
      Matrix.trace_fin_two]
    simp only [Matrix.mul_apply, Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two, hsqrt4]
    simp; norm_num

/-! ### 3. Refutation of `l ∈ ℝ⁺` in Lemma 3.1 (`\label{lem1}`) -/

/-- For any open neighborhood `V` of `0`, real parameter `l`, and smooth map `yl : ℝ² → ℝ³` whose
derivative `D yl` is a tangent moving base of `errataLem36Map` on `V` satisfying
`Λ_{D yl} = I - l μ_{D yl}`, the parameter `l` must be strictly negative (`l < 0`). -/
theorem errataLem36_parallelSurface_l_neg
    {V : Set ℝ²} {l : ℝ} {yl : ℝ² → ℝ³}
    (hV : IsOpen V) (h0V : (0 : ℝ²) ∈ V) (hyl_cd : ContDiffOn ℝ ∞ yl V)
    (hwl : IsTangentMovingBaseOn errataLem36Map
      (fun q i ↦ ParametricSurface.paramTangent yl q i) V)
    (hL_eq : ∀ q ∈ V,
      tmbLambda errataLem36Map (fun r i ↦ ParametricSurface.paramTangent yl r i) q =
        1 - l • tmbMu (fun r i ↦ ParametricSurface.paramTangent yl r i) q) :
    l < 0 := by
  let wl : ℝ² → (Fin 2 → ℝ³) := fun q i ↦ ParametricSurface.paramTangent yl q i
  obtain ⟨hpf, hw₁, _, h0sing, _⟩ := errataLem36_standing_hypotheses
  have hVU : V ⊆ Set.univ := subset_univ V
  have hw₁V : IsTangentMovingBaseOn errataLem36Map errataLem36Tmb V :=
    ⟨hV, hw₁.contDiffOn_surface.mono hVU, hw₁.contDiffOn_base.mono hVU,
      fun q hq ↦ hw₁.2.2.2 q (hVU hq)⟩
  have hprop₁V : IsProperFrontalOn errataLem36Map errataLem36Tmb V :=
    ⟨hw₁V, hpf.1.subset_closure_diff hV hVU⟩
  obtain ⟨c, hc_ne, hK_rel, hH_rel⟩ :=
    tmbRelCurv_and_tmbRelMeanCurv_changeOfBasis hprop₁V hwl h0V
  obtain ⟨hK0, hH0⟩ := errataLem36_relCurvs_zero
  have hKwl : tmbRelCurv wl 0 = 0 := by
    rw [hK0] at hK_rel
    exact (mul_eq_zero.mp hK_rel.symm).resolve_left hc_ne
  have hHwl_pos : 0 < tmbRelMeanCurv errataLem36Map wl 0 := by
    have hc_abs : 0 < |c| := abs_pos.mpr hc_ne
    have hmul : 0 < |c| * tmbRelMeanCurv errataLem36Map wl 0 := by
      rw [← hH_rel, hH0]; norm_num
    exact (mul_pos_iff.mp hmul).resolve_right (fun h ↦ not_lt.mpr hc_abs.le h.1) |>.2
  obtain ⟨_, _, _, _, hK_eq, hH_eq, hlam_eq, _, _⟩ :=
    parallelSurface_tmb_curvatures hwl hyl_cd hL_eq h0V
  have hlam0 : tmbDensity errataLem36Map wl 0 = 0 :=
    not_ne_iff.mp ((mem_diff_singularSet_iff_tmbDensity_ne_zero hwl h0V).not.mp
      (fun h ↦ h.2 h0sing))
  have hKl0 : ParametricSurface.gaussCurvature yl 0 = 0 := hK_eq.symm.trans hKwl
  have hHl_pos : 0 < ParametricSurface.meanCurvature yl 0 := by
    rw [hKl0, mul_zero, add_zero] at hH_eq
    exact hH_eq ▸ hHwl_pos
  rw [hlam0, hKl0] at hlam_eq
  nlinarith

/-- **Refutation of `l ∈ ℝ⁺` in Lemma 3.1 (`\label{lem1}`)**: on the proper wavefront
`errataLem36Map(u, v) = (u, v², v³)` at the singular point `(0, 0)`, there does not exist an open
neighborhood `V ∋ 0`, a strictly positive parameter `l > 0`, and a smooth map `yl : ℝ² → ℝ³` such
that `D yl` is a tangent moving base of `errataLem36Map` on `V` with `Λ_{D yl} = I - l μ_{D yl}`.
The repaired statement holds with `l ≠ 0` (`exists_parallelSurface_tmb`). -/
theorem errataLem36_no_pos_parallelSurface_tmb :
    ¬ ∃ (V : Set ℝ²) (l : ℝ) (yl : ℝ² → ℝ³),
      IsOpen V ∧ (0 : ℝ²) ∈ V ∧ 0 < l ∧ ContDiffOn ℝ ∞ yl V ∧
      IsTangentMovingBaseOn errataLem36Map
        (fun q i ↦ ParametricSurface.paramTangent yl q i) V ∧
      (∀ q ∈ V,
        tmbLambda errataLem36Map (fun r i ↦ ParametricSurface.paramTangent yl r i) q =
          1 - l • tmbMu (fun r i ↦ ParametricSurface.paramTangent yl r i) q) := by
  rintro ⟨V, l, yl, hV, h0V, hl_pos, hyl_cd, hwl, hL_eq⟩
  exact not_lt.mpr hl_pos.le (errataLem36_parallelSurface_l_neg hV h0V hyl_cd hwl hL_eq)

end

end Papers.arxiv_2011_09511
