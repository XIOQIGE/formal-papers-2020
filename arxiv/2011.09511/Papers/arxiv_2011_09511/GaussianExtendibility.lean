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

public import Papers.arxiv_2011_09511.PrincipalChartFactorization
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Boundedness and Smooth Extendibility of Gaussian Curvature at Rank-1 Singularities

This module formalizes Theorems 4.1 (`\label{K1}`) and 4.2 (`\label{K2}`) of Section 4 of
T. A. Medina-Tejeda, *Extendibility and boundedness of invariants on singularities of wavefronts*
(`arXiv:2011.09511v2`):

* **Theorem 4.1 (`\label{K1}`)**: On a compact subset `W ⊆ U` (with `W ⊆ closure (W \ Σ(x))`) of
  a proper wavefront with only rank-1 singularities on which one relative principal curvature
  `k_{iΩ}` does not vanish and the other principal curvature `k_j` admits a continuous (in
  particular `C^∞`) extension `kj_ext` to `W`, boundedness of Gaussian curvature `K` on
  `W \ Σ(x)`, `|K_Ω| ≤ C |λ_Ω|`, `|kj_ext| ≤ C |λ_Ω|`, and `|e|, |f|, |g| ≤ C |λ_Ω|` are all
  equivalent.
* **Theorem 4.2 (`\label{K2}`)**: On an open subset `V ⊆ U` of a proper wavefront with only rank-1
  singularities on which `k_{iΩ}` does not vanish and `k_j` admits a `C^∞` extension `kj_ext` to
  `V`, smooth extendibility of `K` to `V`, `K_Ω ∈ 𝔗_Ω(V)`, `kj_ext ∈ 𝔗_Ω(V)`, and
  `e, f, g ∈ 𝔗_Ω(V)` are all equivalent (patched globally on `V` via a smooth partition of unity).

## Main declarations

* `Papers.arxiv_2011_09511.gaussCurv_bounded_rankOne_equivalences`
* `Papers.arxiv_2011_09511.gaussCurv_smooth_extension_rankOne_equivalences`

## Source correspondence

Compiled source: `Extendibility.tex` (`arXiv:2011.09511v2`),
Section 4, Theorem 4.1 (`\label{K1}`) and Theorem 4.2 (`\label{K2}`).
-/

public section

noncomputable section

open Filter InnerProductGeometry Set Topology WaveFront WithLp
open scoped ContDiff Manifold Matrix

namespace Papers.arxiv_2011_09511

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Principal-Curvature Product Identity and Regularity -/

private lemma eqOn_of_continuousOn_dense_reg {x : ℝ² → ℝ³} {S : Set ℝ²} {f g : ℝ² → ℝ}
    (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (hS_dense : S ⊆ closure (S \ singularSet x))
    (heq : ∀ q ∈ S \ singularSet x, f q = g q) :
    ∀ q ∈ S, f q = g q := by
  intro q hqS
  by_contra hne
  obtain ⟨t, ht_open, hqt, htsub⟩ :=
    mem_nhdsWithin.mp (((hf q hqS).sub (hg q hqS)).eventually_ne (sub_ne_zero.mpr hne))
  obtain ⟨r, hrt, hr_reg⟩ :=
    (mem_closure_iff_nhds.mp (hS_dense hqS)) t (ht_open.mem_nhds hqt)
  exact htsub ⟨hrt, hr_reg.1⟩ (sub_eq_zero.mpr (heq r hr_reg))

private lemma continuousOn_tmbRelPrincipalCurvs {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) :
    ContinuousOn (tmbRelPrincipalCurv1 x w) U ∧ ContinuousOn (tmbRelPrincipalCurv2 x w) U := by
  have hΔ : ContinuousOn
      (fun q ↦ tmbRelMeanCurv x w q ^ 2 - tmbDensity x w q * tmbRelCurv w q) U :=
    (hw.contDiffOn_tmbRelMeanCurv.continuousOn.pow 2).sub
      (hw.contDiffOn_tmbDensity.continuousOn.mul hw.contDiffOn_tmbRelCurv.continuousOn)
  exact ⟨hw.contDiffOn_tmbRelMeanCurv.continuousOn.sub hΔ.sqrt,
    hw.contDiffOn_tmbRelMeanCurv.continuousOn.add hΔ.sqrt⟩

private lemma tmbRelCurv_eq_mul_of_principalCurv_eq {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U S : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) (hSU : S ⊆ U)
    (hS_dense : S ⊆ closure (S \ singularSet x))
    {kiΩ kj_ext : ℝ² → ℝ} (hkj_cont : ContinuousOn kj_ext S)
    (hcurvs :
      ((∀ q ∈ S, kiΩ q = tmbRelPrincipalCurv1 x w q) ∧
        ∀ q ∈ S \ singularSet x, kj_ext q = tmbPrincipalCurv2 x w q) ∨
      ((∀ q ∈ S, kiΩ q = tmbRelPrincipalCurv2 x w q) ∧
        ∀ q ∈ S \ singularSet x, kj_ext q = tmbPrincipalCurv1 x w q)) :
    ContinuousOn kiΩ S ∧ ∀ q ∈ S, tmbRelCurv w q = kiΩ q * kj_ext q := by
  obtain ⟨hc1, hc2⟩ := continuousOn_tmbRelPrincipalCurvs hw
  have hki_cont : ContinuousOn kiΩ S := by
    rcases hcurvs with ⟨hki, _⟩ | ⟨hki, _⟩
    · exact (hc1.mono hSU).congr fun q hq ↦ hki q hq
    · exact (hc2.mono hSU).congr fun q hq ↦ hki q hq
  refine ⟨hki_cont, eqOn_of_continuousOn_dense_reg
    (hw.contDiffOn_tmbRelCurv.continuousOn.mono hSU) (hki_cont.mul hkj_cont) hS_dense
    fun q hq ↦ ?_⟩
  have hqU : q ∈ U := hSU hq.1
  have hlam_ne := (mem_diff_singularSet_iff_tmbDensity_ne_zero hw hqU).mp ⟨hqU, hq.2⟩
  have hprod := tmbRelPrincipalCurv1_mul_tmbRelPrincipalCurv2 hw hqU
  rcases hcurvs with ⟨hki, hkj⟩ | ⟨hki, hkj⟩
  · rw [hki q hq.1, hkj q hq]
    rw [(relPrincipalCurv_eq_mul_on_regular hw ⟨hqU, hq.2⟩).2] at hprod
    exact mul_left_cancel₀ hlam_ne (by linear_combination -hprod)
  · rw [hki q hq.1, hkj q hq]
    rw [(relPrincipalCurv_eq_mul_on_regular hw ⟨hqU, hq.2⟩).1] at hprod
    exact mul_left_cancel₀ hlam_ne (by linear_combination -hprod)

private lemma contDiffOn_relPrincipalCurv_of_smooth_other {x : ℝ² → ℝ³}
    {w : ℝ² → (Fin 2 → ℝ³)} {U V : Set ℝ²} (hprop : IsProperFrontalOn x w U)
    (hV : IsOpen V) (hVU : V ⊆ U) {kiΩ kj_ext : ℝ² → ℝ}
    (hkj_cd : ContDiffOn ℝ ∞ kj_ext V)
    (hcurvs :
      ((∀ q ∈ V, kiΩ q = tmbRelPrincipalCurv1 x w q) ∧
        ∀ q ∈ V \ singularSet x, kj_ext q = tmbPrincipalCurv2 x w q) ∨
      ((∀ q ∈ V, kiΩ q = tmbRelPrincipalCurv2 x w q) ∧
        ∀ q ∈ V \ singularSet x, kj_ext q = tmbPrincipalCurv1 x w q)) :
    ContDiffOn ℝ ∞ kiΩ V := by
  have hw := hprop.1
  have hV_dense : V ⊆ closure (V \ singularSet x) := hprop.subset_closure_diff hV hVU
  obtain ⟨hc1, hc2⟩ := continuousOn_tmbRelPrincipalCurvs hw
  have hki_cont : ContinuousOn kiΩ V := by
    rcases hcurvs with ⟨hki, _⟩ | ⟨hki, _⟩
    · exact (hc1.mono hVU).congr fun q hq ↦ hki q hq
    · exact (hc2.mono hVU).congr fun q hq ↦ hki q hq
  let f : ℝ² → ℝ := fun q ↦ 2 * tmbRelMeanCurv x w q - tmbDensity x w q * kj_ext q
  have hf_cd : ContDiffOn ℝ ∞ f V :=
    (contDiffOn_const.mul (hw.contDiffOn_tmbRelMeanCurv.mono hVU)).sub
      ((hw.contDiffOn_tmbDensity.mono hVU).mul hkj_cd)
  have heq : ∀ q ∈ V, kiΩ q = f q :=
    eqOn_of_continuousOn_dense_reg hki_cont hf_cd.continuousOn hV_dense fun q hq ↦ by
      have hqU : q ∈ U := hVU hq.1
      have hsum : tmbRelPrincipalCurv1 x w q + tmbRelPrincipalCurv2 x w q =
          2 * tmbRelMeanCurv x w q := by
        rw [tmbRelPrincipalCurv1_def, tmbRelPrincipalCurv2_def]; ring
      rcases hcurvs with ⟨hki, hkj⟩ | ⟨hki, hkj⟩
      · have h2 := (relPrincipalCurv_eq_mul_on_regular hw ⟨hqU, hq.2⟩).2
        rw [← hkj q hq] at h2
        rw [hki q hq.1]; dsimp only [f]; linarith
      · have h1 := (relPrincipalCurv_eq_mul_on_regular hw ⟨hqU, hq.2⟩).1
        rw [← hkj q hq] at h1
        rw [hki q hq.1]; dsimp only [f]; linarith
  exact hf_cd.congr heq

/-! ### 2. Theorem 4.1 (`\label{K1}`): Boundedness of Gaussian Curvature at Rank 1 -/

private lemma gaussCurv_bounded_rankOne_equivalences_of_prod {x : ℝ² → ℝ³}
    {w : ℝ² → (Fin 2 → ℝ³)} {U W : Set ℝ²}
    (hw : IsTangentMovingBaseOn x w U) (hf : IsFrontOn x (tmbNormal w) U)
    (hrk1_all : ∀ q ∈ U ∩ singularSet x, IsRankOneSingularPoint x q)
    (hW_comp : IsCompact W) (hWU : W ⊆ U) (hW_dense : W ⊆ closure (W \ singularSet x))
    (kiΩ kj_ext : ℝ² → ℝ) (hki_cont : ContinuousOn kiΩ W) (hki_ne : ∀ q ∈ W, kiΩ q ≠ 0)
    (hprod_eq : ∀ q ∈ W, tmbRelCurv w q = kiΩ q * kj_ext q) :
    List.TFAE [
      ∃ M > 0, ∀ q ∈ W \ singularSet x, |tmbGaussCurv x w q| ≤ M,
      ∃ C > 0, ∀ q ∈ W, |tmbRelCurv w q| ≤ C * |tmbDensity x w q|,
      ∃ C > 0, ∀ q ∈ W, |kj_ext q| ≤ C * |tmbDensity x w q|,
      ∃ C > 0, ∀ q ∈ W,
        |tmbSurfaceSecondForm x w q 0 0| ≤ C * |tmbDensity x w q| ∧
        |tmbSurfaceSecondForm x w q 0 1| ≤ C * |tmbDensity x w q| ∧
        |tmbSurfaceSecondForm x w q 1 1| ≤ C * |tmbDensity x w q|
    ] := by
  tfae_have 1 ↔ 2 := by
    refine ⟨?_, ?_⟩
    · rintro ⟨M, hM_pos, hK_bd⟩
      refine ⟨M, hM_pos, fun q hq ↦ ?_⟩
      by_contra hlt; push Not at hlt
      have hcont : ContinuousAt (fun r ↦ |tmbRelCurv w r| - M * |tmbDensity x w r|) q :=
        (hw.contDiffOn_tmbRelCurv.continuousOn.norm.sub
          (continuousOn_const.mul hw.contDiffOn_tmbDensity.continuousOn.norm)).continuousAt
            (hw.isOpen.mem_nhds (hWU hq))
      obtain ⟨ε, hε, hball⟩ :=
        Metric.mem_nhds_iff.mp (hcont.eventually (lt_mem_nhds (sub_pos.mpr hlt)))
      obtain ⟨r, hr_ball, hr_reg⟩ :=
        (mem_closure_iff_nhds.mp (hW_dense hq)) (Metric.ball q ε) (Metric.ball_mem_nhds q hε)
      have hr_pos : 0 < |tmbRelCurv w r| - M * |tmbDensity x w r| := hball hr_ball
      have h_on_reg : |tmbRelCurv w r| ≤ M * |tmbDensity x w r| := by
        rw [(relCurv_and_relMeanCurv_eq_mul_on_regular hw ⟨hWU hr_reg.1, hr_reg.2⟩).1, abs_mul,
          mul_comm]
        exact mul_le_mul_of_nonneg_right (hK_bd r hr_reg) (abs_nonneg _)
      linarith
    · rintro ⟨C, hC_pos, hKΩ_bd⟩; refine ⟨C, hC_pos, fun q hq ↦ ?_⟩
      have hlam_ne :=
        (mem_diff_singularSet_iff_tmbDensity_ne_zero hw (hWU hq.1)).mp ⟨hWU hq.1, hq.2⟩
      have h1 := hKΩ_bd q hq.1
      rw [(relCurv_and_relMeanCurv_eq_mul_on_regular hw ⟨hWU hq.1, hq.2⟩).1,
        abs_mul, mul_comm] at h1
      exact le_of_mul_le_mul_right h1 (abs_pos.mpr hlam_ne)
  tfae_have 2 ↔ 3 := by
    by_cases hW_ne : W.Nonempty
    · obtain ⟨qmax, _, hmax⟩ := hW_comp.exists_isMaxOn hW_ne hki_cont.norm
      obtain ⟨qmin, hqmin, hmin⟩ := hW_comp.exists_isMinOn hW_ne hki_cont.norm
      have hm_pos : 0 < |kiΩ qmin| := abs_pos.mpr (hki_ne qmin hqmin)
      refine ⟨fun ⟨C, hC_pos, hKΩ_bd⟩ ↦ ⟨C / |kiΩ qmin| + 1, by positivity, fun q hq ↦ ?_⟩,
        fun ⟨C, hC_pos, hkj_bd⟩ ↦ ⟨(|kiΩ qmax| + 1) * C, by positivity, fun q hq ↦ ?_⟩⟩
      · have h1 := hKΩ_bd q hq; rw [hprod_eq q hq, abs_mul] at h1
        have h2 : |kiΩ qmin| * |kj_ext q| ≤ |kiΩ q| * |kj_ext q| :=
          mul_le_mul_of_nonneg_right (hmin hq) (abs_nonneg _)
        have h3 : |kj_ext q| ≤ (C / |kiΩ qmin|) * |tmbDensity x w q| := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hm_pos]
          linarith [mul_comm |kiΩ qmin| (C * |tmbDensity x w q|)]
        nlinarith [abs_nonneg (tmbDensity x w q)]
      · rw [hprod_eq q hq, abs_mul]
        have h1 : |kiΩ q| * |kj_ext q| ≤ |kiΩ qmax| * (C * |tmbDensity x w q|) :=
          mul_le_mul (hmax hq) (hkj_bd q hq) (abs_nonneg _) (abs_nonneg _)
        nlinarith [abs_nonneg (tmbDensity x w q)]
    · rw [Set.not_nonempty_iff_eq_empty] at hW_ne
      exact ⟨fun _ ↦ ⟨1, zero_lt_one, fun q hq ↦ by simp [hW_ne] at hq⟩,
        fun _ ↦ ⟨1, zero_lt_one, fun q hq ↦ by simp [hW_ne] at hq⟩⟩
  tfae_have 4 → 1 := by
    rintro ⟨C, hC_pos, hII_bd⟩
    by_cases hW_ne : W.Nonempty
    · let detIΩ : ℝ² → ℝ := fun q ↦
        tmbFirstForm w q 0 0 * tmbFirstForm w q 1 1 - tmbFirstForm w q 0 1 ^ 2
      have hdetIΩ_eq : ∀ q, (tmbFirstForm w q).det = detIΩ q := fun q ↦ by
        rw [Matrix.det_fin_two, (tmbFirstForm_isSymm w q).apply 0 1, ← sq]
      have hdetIΩ_cont : ContinuousOn detIΩ W :=
        (((hw.contDiffOn_tmbFirstForm_entry 0 0).continuousOn.mono hWU).mul
          ((hw.contDiffOn_tmbFirstForm_entry 1 1).continuousOn.mono hWU)).sub
          (((hw.contDiffOn_tmbFirstForm_entry 0 1).continuousOn.mono hWU).pow 2)
      have hdetIΩ_pos : ∀ q ∈ W, 0 < detIΩ q := fun q hq ↦
        hdetIΩ_eq q ▸ (hw.tmbFirstForm_posDef (hWU hq)).det_pos
      obtain ⟨qmin, hqmin, hmin⟩ := hW_comp.exists_isMinOn hW_ne hdetIΩ_cont
      have hδ_pos : 0 < detIΩ qmin := hdetIΩ_pos qmin hqmin
      refine ⟨2 * C ^ 2 / detIΩ qmin + 1, by positivity, fun q hq ↦ ?_⟩
      have hlam_ne : tmbDensity x w q ≠ 0 :=
        (mem_diff_singularSet_iff_tmbDensity_ne_zero hw (hWU hq.1)).mp ⟨hWU hq.1, hq.2⟩
      have hK_formula := (relCurv_and_relMeanCurv_eq_mul_on_regular hw ⟨hWU hq.1, hq.2⟩).1
      have hf10 : tmbSurfaceSecondForm x w q 1 0 = tmbSurfaceSecondForm x w q 0 1 :=
        (hw.tmbSurfaceSecondForm_isSymm (hWU hq.1)).apply 0 1
      obtain ⟨he_bd, hf_bd, hg_bd⟩ := hII_bd q hq.1
      set L := |tmbDensity x w q|
      have hdetII_le : |(tmbSurfaceSecondForm x w q).det| ≤ 2 * C ^ 2 * L ^ 2 := by
        rw [Matrix.det_fin_two, hf10, ← sq]
        have h1 := mul_le_mul he_bd hg_bd (abs_nonneg _) (by positivity); rw [← abs_mul] at h1
        have h2 := pow_le_pow_left₀ (abs_nonneg _) hf_bd 2; rw [← abs_pow] at h2
        exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
      have hK_mul : |tmbGaussCurv x w q| * (detIΩ q * L ^ 2) =
          |(tmbSurfaceSecondForm x w q).det| := by
        rw [det_tmbSurfaceSecondForm_eq hw (hWU hq.1), hdetIΩ_eq, hK_formula,
          abs_mul, abs_mul, abs_mul, abs_of_pos (hdetIΩ_pos q hq.1)]
        dsimp [L]; ring
      have hden_le := mul_le_mul_of_nonneg_right (hmin hq.1) (sq_nonneg L)
      have hK_le1 := (mul_le_mul_of_nonneg_left hden_le (abs_nonneg _)).trans (hK_mul ▸ hdetII_le)
      have hK_le2 : |tmbGaussCurv x w q| ≤ 2 * C ^ 2 / detIΩ qmin :=
        (le_div_iff₀ hδ_pos).mpr (le_of_mul_le_mul_right
          (by linarith [show |tmbGaussCurv x w q| * detIΩ qmin * L ^ 2 =
            |tmbGaussCurv x w q| * (detIΩ qmin * L ^ 2) by ring])
          (sq_pos_of_pos (abs_pos.mpr hlam_ne)))
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hW_ne
      exact ⟨1, zero_lt_one, fun q hq ↦ by simp [hW_ne] at hq⟩
  tfae_have 2 → 4 := by
    rintro ⟨C₀, _, hKΩ_bd⟩
    choose N C' hN_open hqN _ hN_bd using
      fun q : W ↦ local_secondForm_bound_from_relCurv_rankOne hw hf hrk1_all hW_comp hWU q.2 hKΩ_bd
    obtain ⟨t, ht_sub⟩ := hW_comp.elim_finite_subcover (fun q : W ↦ N q)
      (fun q ↦ hN_open q) (fun q hq ↦ Set.mem_iUnion.mpr ⟨⟨q, hq⟩, hqN ⟨q, hq⟩⟩)
    let C : ℝ := ∑ i ∈ t, |C' i| + 1
    have hC_pos : 0 < C :=
      add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ abs_nonneg _) zero_lt_one
    refine ⟨C, hC_pos, fun q hqW ↦ ?_⟩
    obtain ⟨i, hi_mem, hqNi⟩ := Set.mem_iUnion₂.mp (ht_sub hqW)
    have hCi_le : C' i ≤ C := le_add_of_le_of_nonneg ((le_abs_self (C' i)).trans
      (Finset.single_le_sum (f := fun j : W ↦ |C' j|) (fun j _ ↦ abs_nonneg _) hi_mem)) zero_le_one
    obtain ⟨he_i, hf_i, hg_i⟩ := hN_bd i q ⟨hqNi, hqW⟩
    have hmono {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) :
        c₁ * |tmbDensity x w q| ≤ c₂ * |tmbDensity x w q| :=
      mul_le_mul_of_nonneg_right hc (abs_nonneg _)
    exact ⟨he_i.trans (hmono hCi_le), hf_i.trans (hmono hCi_le), hg_i.trans (hmono hCi_le)⟩
  tfae_finish

/-- On a proper wavefront `(x, w)` with only rank-1 singularities on `U`, let `W ⊆ U` be a
compact set satisfying `W ⊆ closure (W \ Σ(x))` on which one relative principal curvature `kiΩ`
does not vanish and the other principal curvature `k_j` admits a continuous (in particular `C^∞`)
extension `kj_ext` to `W`. Then boundedness of Gaussian curvature `K` on `W \ Σ(x)`,
`|K_Ω| ≤ C |λ_Ω|`, `|kj_ext| ≤ C |λ_Ω|`, and `|e|, |f|, |g| ≤ C |λ_Ω|` on `W` are all
equivalent. -/
theorem gaussCurv_bounded_rankOne_equivalences {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U W : Set ℝ²} (hpf : IsProperFrontOn x w U)
    (hrk1_all : ∀ q ∈ U ∩ singularSet x, IsRankOneSingularPoint x q)
    (hW_comp : IsCompact W) (hWU : W ⊆ U) (hW_dense : W ⊆ closure (W \ singularSet x))
    (kiΩ kj_ext : ℝ² → ℝ) (hki_ne : ∀ q ∈ W, kiΩ q ≠ 0)
    (hkj_cont : ContinuousOn kj_ext W)
    (hcurvs :
      ((∀ q ∈ W, kiΩ q = tmbRelPrincipalCurv1 x w q) ∧
        ∀ q ∈ W \ singularSet x, kj_ext q = tmbPrincipalCurv2 x w q) ∨
      ((∀ q ∈ W, kiΩ q = tmbRelPrincipalCurv2 x w q) ∧
        ∀ q ∈ W \ singularSet x, kj_ext q = tmbPrincipalCurv1 x w q)) :
    List.TFAE [
      ∃ M > 0, ∀ q ∈ W \ singularSet x, |tmbGaussCurv x w q| ≤ M,
      ∃ C > 0, ∀ q ∈ W, |tmbRelCurv w q| ≤ C * |tmbDensity x w q|,
      ∃ C > 0, ∀ q ∈ W, |kj_ext q| ≤ C * |tmbDensity x w q|,
      ∃ C > 0, ∀ q ∈ W,
        |tmbSurfaceSecondForm x w q 0 0| ≤ C * |tmbDensity x w q| ∧
        |tmbSurfaceSecondForm x w q 0 1| ≤ C * |tmbDensity x w q| ∧
        |tmbSurfaceSecondForm x w q 1 1| ≤ C * |tmbDensity x w q|
    ] := by
  have hw := hpf.1.1
  obtain ⟨hki_cont, hprod_eq⟩ :=
    tmbRelCurv_eq_mul_of_principalCurv_eq hw hWU hW_dense hkj_cont hcurvs
  exact gaussCurv_bounded_rankOne_equivalences_of_prod hw hpf.2 hrk1_all hW_comp hWU hW_dense
    kiΩ kj_ext hki_cont hki_ne hprod_eq

/-! ### 3. Theorem 4.2 (`\label{K2}`): Smooth Extendibility of Gaussian Curvature at Rank 1 -/

private lemma gaussCurv_smooth_extension_rankOne_equivalences_of_prod {x : ℝ² → ℝ³}
    {w : ℝ² → (Fin 2 → ℝ³)} {U V : Set ℝ²}
    (hw : IsTangentMovingBaseOn x w U) (hprop : IsProperFrontalOn x w U)
    (hf : IsFrontOn x (tmbNormal w) U)
    (hrk1_all : ∀ q ∈ U ∩ singularSet x, IsRankOneSingularPoint x q)
    (hV : IsOpen V) (hVU : V ⊆ U)
    (kiΩ kj_ext : ℝ² → ℝ)
    (hki_cd : ContDiffOn ℝ ∞ kiΩ V) (hki_ne : ∀ q ∈ V, kiΩ q ≠ 0)
    (hprod_eq : ∀ q ∈ V, tmbRelCurv w q = kiΩ q * kj_ext q) :
    List.TFAE [
      HasSmoothExtensionOn (tmbGaussCurv x w) (singularSet x) V,
      InPrincipalIdealOn (tmbRelCurv w) (tmbDensity x w) V,
      InPrincipalIdealOn kj_ext (tmbDensity x w) V,
      InPrincipalIdealOn (fun q ↦ tmbSurfaceSecondForm x w q 0 0) (tmbDensity x w) V ∧
        InPrincipalIdealOn (fun q ↦ tmbSurfaceSecondForm x w q 0 1) (tmbDensity x w) V ∧
        InPrincipalIdealOn (fun q ↦ tmbSurfaceSecondForm x w q 1 1) (tmbDensity x w) V
    ] := by
  have hV_reg_dense : V ⊆ closure (V \ singularSet x) := hprop.subset_closure_diff hV hVU
  tfae_have 1 ↔ 2 := by
    refine ⟨fun ⟨K_ext, hK_cd, hK_eq⟩ ↦ ⟨K_ext, hK_cd, fun q hqV ↦ ?_⟩,
      fun ⟨φ, hφ_cd, hφ_eq⟩ ↦ ⟨φ, hφ_cd, fun q hq ↦ ?_⟩⟩
    · have h1 := hw.contDiffOn_tmbRelCurv.continuousOn.continuousAt (hw.isOpen.mem_nhds (hVU hqV))
      have h2 := (hK_cd.continuousOn.mul
        (hw.contDiffOn_tmbDensity.continuousOn.mono hVU)).continuousAt (hV.mem_nhds hqV)
      by_contra hne
      obtain ⟨r, hr_ne, hr_reg⟩ := (mem_closure_iff_nhds.mp (hV_reg_dense hqV)) _
        ((h1.sub h2).eventually_ne (sub_ne_zero.mpr hne))
      exact hr_ne (by rw [Pi.sub_apply, sub_eq_zero, Pi.mul_apply,
        (relCurv_and_relMeanCurv_eq_mul_on_regular hw ⟨hVU hr_reg.1, hr_reg.2⟩).1,
        hK_eq r hr_reg, mul_comm])
    · have hlam_ne :=
        (mem_diff_singularSet_iff_tmbDensity_ne_zero hw (hVU hq.1)).mp ⟨hVU hq.1, hq.2⟩
      have h1 := hφ_eq q hq.1
      rw [(relCurv_and_relMeanCurv_eq_mul_on_regular hw ⟨hVU hq.1, hq.2⟩).1] at h1
      exact mul_left_cancel₀ hlam_ne (by linear_combination -h1)
  tfae_have 2 ↔ 3 := by
    refine ⟨fun ⟨φ, hφ_cd, hφ_eq⟩ ↦ ⟨fun q ↦ φ q / kiΩ q, hφ_cd.div hki_cd hki_ne, fun q hqV ↦ ?_⟩,
      fun ⟨φ, hφ_cd, hφ_eq⟩ ↦ ⟨fun q ↦ kiΩ q * φ q, hki_cd.mul hφ_cd,
        fun q hqV ↦ by rw [hprod_eq q hqV, hφ_eq q hqV]; ring⟩⟩
    have h1 := hφ_eq q hqV; rw [hprod_eq q hqV] at h1
    rw [div_mul_eq_mul_div, eq_div_iff (hki_ne q hqV)]; linarith
  tfae_have 4 → 1 := by
    rintro ⟨⟨φe, hφe_cd, hφe_eq⟩, ⟨φf, hφf_cd, hφf_eq⟩, ⟨φg, hφg_cd, hφg_eq⟩⟩
    dsimp only at hφe_eq hφf_eq hφg_eq
    let detIΩ : ℝ² → ℝ := fun q ↦
      tmbFirstForm w q 0 0 * tmbFirstForm w q 1 1 - tmbFirstForm w q 0 1 ^ 2
    have hdetIΩ_eq (q : ℝ²) : (tmbFirstForm w q).det = detIΩ q := by
      rw [Matrix.det_fin_two, (tmbFirstForm_isSymm w q).apply 0 1, ← sq]
    have hdetIΩ_cd : ContDiffOn ℝ ∞ detIΩ V :=
      (((hw.contDiffOn_tmbFirstForm_entry 0 0).mono hVU).mul
        ((hw.contDiffOn_tmbFirstForm_entry 1 1).mono hVU)).sub
        (((hw.contDiffOn_tmbFirstForm_entry 0 1).mono hVU).pow 2)
    have hdetIΩ_ne (q : ℝ²) (hqV : q ∈ V) : detIΩ q ≠ 0 :=
      hdetIΩ_eq q ▸ (hw.tmbFirstForm_posDef (hVU hqV)).det_pos.ne'
    refine ⟨fun q ↦ (φe q * φg q - φf q ^ 2) / detIΩ q,
      ((hφe_cd.mul hφg_cd).sub (hφf_cd.pow 2)).div hdetIΩ_cd hdetIΩ_ne, fun q hq ↦ ?_⟩
    have hlam_ne := (mem_diff_singularSet_iff_tmbDensity_ne_zero hw (hVU hq.1)).mp ⟨hVU hq.1, hq.2⟩
    have hdetII_eq1 : (tmbSurfaceSecondForm x w q).det =
        (φe q * φg q - φf q ^ 2) * tmbDensity x w q ^ 2 := by
      rw [Matrix.det_fin_two, (hw.tmbSurfaceSecondForm_isSymm (hVU hq.1)).apply 0 1, ← sq,
        hφe_eq q hq.1, hφf_eq q hq.1, hφg_eq q hq.1]; ring
    have hK_mul : tmbGaussCurv x w q * detIΩ q * tmbDensity x w q ^ 2 =
        (φe q * φg q - φf q ^ 2) * tmbDensity x w q ^ 2 := by
      rw [← hdetII_eq1, det_tmbSurfaceSecondForm_eq hw (hVU hq.1), hdetIΩ_eq,
        (relCurv_and_relMeanCurv_eq_mul_on_regular hw ⟨hVU hq.1, hq.2⟩).1]; ring
    dsimp only; rw [div_eq_iff (hdetIΩ_ne q hq.1)]
    exact (mul_right_cancel₀ (pow_ne_zero 2 hlam_ne) hK_mul).symm
  tfae_have 2 → 4 := by
    classical
    intro hid_K
    let Vo : TopologicalSpace.Opens ℝ² := ⟨V, hV⟩
    have : LocallyCompactSpace Vo := IsOpen.locallyCompactSpace hV
    choose N hN_open hqN _ hid_loc using fun y : Vo ↦
      local_secondForm_ideal_from_relCurv_rankOne hw hf hrk1_all hV y.2 hVU hid_K
    have hU_open (y : Vo) : IsOpen (Subtype.val ⁻¹' N y : Set Vo) :=
      (hN_open y).preimage continuous_subtype_val
    obtain ⟨ρ, hρ_sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℝ²) (M := Vo)
      isClosed_univ (fun y ↦ Subtype.val ⁻¹' N y) hU_open fun y _ ↦ Set.mem_iUnion.mpr ⟨y, hqN y⟩
    have hpatch (a : ℝ² → ℝ) (hloc : ∀ y : Vo, InPrincipalIdealOn a (tmbDensity x w) (N y)) :
        InPrincipalIdealOn a (tmbDensity x w) V := by
      choose ψ hψ_cd hψ_eq using hloc
      have hsum_cmd : ContMDiff 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ) ∞ (fun y : Vo ↦ ∑ᶠ i : Vo, ρ i y • ψ i y.1) :=
        hρ_sub.contMDiff_finsum_smul hU_open fun i y hy ↦ (contMDiffAt_subtype_iff.mpr
          (contMDiffAt_iff_contDiffAt.mpr ((hψ_cd i).contDiffAt
            ((hN_open i).mem_nhds hy)))).contMDiffWithinAt
      let Φ : ℝ² → ℝ := fun q ↦ if hq : q ∈ V then ∑ᶠ i : Vo, ρ i ⟨q, hq⟩ • ψ i q else 0
      refine ⟨Φ, fun q hqV ↦ ?_, fun q hqV ↦ ?_⟩
      · have h1 : ContMDiffAt 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ) ∞ (fun z : Vo ↦ Φ z.1) ⟨q, hqV⟩ :=
          (hsum_cmd ⟨q, hqV⟩).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun z ↦ by simp [Φ])
        exact (contMDiffAt_iff_contDiffAt.mp (contMDiffAt_subtype_iff.mp h1)).contDiffWithinAt
      · let y : Vo := ⟨q, hqV⟩
        have hterm (i : Vo) : ρ i y * a q = (ρ i y • ψ i q) * tmbDensity x w q := by
          by_cases hρ0 : ρ i y = 0
          · simp [hρ0]
          · rw [hψ_eq i q (hρ_sub i (subset_closure hρ0)), smul_eq_mul]; ring
        rw [← one_mul (a q), ← ρ.sum_eq_one (Set.mem_univ y), finsum_mul, finsum_congr hterm,
          ← finsum_mul]; simp [Φ, hqV, y]
    exact ⟨hpatch _ (fun y ↦ (hid_loc y).1), hpatch _ (fun y ↦ (hid_loc y).2.1),
      hpatch _ (fun y ↦ (hid_loc y).2.2)⟩
  tfae_finish

/-- On a proper wavefront `(x, w)` with only rank-1 singularities on `U`, let `V ⊆ U` be an open
set on which one relative principal curvature `kiΩ` does not vanish and the other principal
curvature `k_j` admits a `C^∞` extension `kj_ext` to `V`. Then smooth extendibility of Gaussian
curvature `K` to `V`, `K_Ω ∈ 𝔗_Ω(V)`, `kj_ext ∈ 𝔗_Ω(V)`, and `e, f, g ∈ 𝔗_Ω(V)` are all
equivalent. -/
theorem gaussCurv_smooth_extension_rankOne_equivalences {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U V : Set ℝ²} (hpf : IsProperFrontOn x w U)
    (hrk1_all : ∀ q ∈ U ∩ singularSet x, IsRankOneSingularPoint x q)
    (hV : IsOpen V) (hVU : V ⊆ U)
    (kiΩ kj_ext : ℝ² → ℝ) (hki_ne : ∀ q ∈ V, kiΩ q ≠ 0) (hkj_cd : ContDiffOn ℝ ∞ kj_ext V)
    (hcurvs :
      ((∀ q ∈ V, kiΩ q = tmbRelPrincipalCurv1 x w q) ∧
        ∀ q ∈ V \ singularSet x, kj_ext q = tmbPrincipalCurv2 x w q) ∨
      ((∀ q ∈ V, kiΩ q = tmbRelPrincipalCurv2 x w q) ∧
        ∀ q ∈ V \ singularSet x, kj_ext q = tmbPrincipalCurv1 x w q)) :
    List.TFAE [
      HasSmoothExtensionOn (tmbGaussCurv x w) (singularSet x) V,
      InPrincipalIdealOn (tmbRelCurv w) (tmbDensity x w) V,
      InPrincipalIdealOn kj_ext (tmbDensity x w) V,
      InPrincipalIdealOn (fun q ↦ tmbSurfaceSecondForm x w q 0 0) (tmbDensity x w) V ∧
        InPrincipalIdealOn (fun q ↦ tmbSurfaceSecondForm x w q 0 1) (tmbDensity x w) V ∧
        InPrincipalIdealOn (fun q ↦ tmbSurfaceSecondForm x w q 1 1) (tmbDensity x w) V
    ] := by
  have hw := hpf.1.1
  have hV_dense : V ⊆ closure (V \ singularSet x) := hpf.1.subset_closure_diff hV hVU
  obtain ⟨_, hprod_eq⟩ :=
    tmbRelCurv_eq_mul_of_principalCurv_eq hw hVU hV_dense hkj_cd.continuousOn hcurvs
  have hki_cd : ContDiffOn ℝ ∞ kiΩ V :=
    contDiffOn_relPrincipalCurv_of_smooth_other hpf.1 hV hVU hkj_cd hcurvs
  exact gaussCurv_smooth_extension_rankOne_equivalences_of_prod hw hpf.1 hpf.2 hrk1_all hV hVU
    kiΩ kj_ext hki_cd hki_ne hprod_eq

end Papers.arxiv_2011_09511
