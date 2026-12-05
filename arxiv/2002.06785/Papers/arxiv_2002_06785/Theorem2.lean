module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amna Ajaib, Amjad Hussain, "Weighted CBMO
   estimates for the commutators of matrix Hausdorff operator on Heisenberg group",
   arXiv:2002.06785v1 (https://arxiv.org/abs/2002.06785v1). Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2002_06785.Theorem2Inner

/-!
# Power-Weight Herz Space Estimates for Matrix Hausdorff Commutators (Theorem 3.2)

This module proves Theorem 3.2 of Amna Ajaib and Amjad Hussain, *Weighted CBMO estimates for the
commutators of matrix Hausdorff operator on Heisenberg group* (`arXiv:2002.06785v1`, 2020),
establishing boundedness of the commutator $T^b_{\Phi, A}$ from
$\dot{K}^{\alpha_1, p}_{q_1}(\mathbb{H}^n; v)$ to $\dot{K}^{\alpha_2, p}_{q_2}(\mathbb{H}^n; v)$
for power weights $v(x) = |x|_h^\beta$ with $\beta > -n$, $1/q_2 = 1/q + 1/q_1$, and
$1/q + \alpha_2/Q = \alpha_1/Q$.

## Main declarations

- `Papers.arxiv_2002_06785.theorem_1_2`: Power-weight Herz space boundedness (Theorem 3.2)
  under $\beta > -n$, covering both $\alpha_1 = 0$ and $\alpha_1 \neq 0$.

## Source correspondence

- `main.tex` (`arXiv:2002.06785v1`), Section 3, Theorem 3.2 (`main.tex:280`–`299`) and
  `main.tex:653`–`753`.
-/

@[expose] public section

open Filter Function Matrix MeasureTheory Metric Set Topology HeisenbergGroupN
open scoped ENNReal NNReal

noncomputable section

namespace Papers.arxiv_2002_06785

/-! ### 2. Main Theorem 3.2 -/

section MainTheorem2

/-- **Theorem 3.2** (`main.tex:280`–`299`): Boundedness of the matrix Hausdorff commutator
$T^b_{\Phi, A} : \dot{K}^{\alpha_1, p}_{q_1}(\mathbb{H}^n; v) \to
\dot{K}^{\alpha_2, p}_{q_2}(\mathbb{H}^n; v)$ for the power weight $v(x) = |x|_h^\beta$
with $\beta > -n$, $1/q_2 = 1/q + 1/q_1$, and $1/q + \alpha_2/Q = \alpha_1/Q$,
covering both $\alpha_1 = 0$ and $\alpha_1 \neq 0$. -/
theorem theorem_1_2 {n : ℕ} {p q q₁ q₂ : ℝ}
    (hp : 1 ≤ p) (hq : 1 < q) (hq₁ : 1 < q₁) (hq₂ : 1 < q₂)
    (hq_sum : 1 / q₂ = 1 / q + 1 / q₁)
    {α₁ α₂ β : ℝ} (hβ_low : -(n : ℝ) < β)
    (hα : 1 / q + α₂ / homDim n = α₁ / homDim n) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Φ : HeisenbergGroupN n → ℝ}
        {A : HeisenbergGroupN n → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ}
        {b f : HeisenbergGroupN n → ℝ},
        Measurable Φ →
        (∀ i j, Measurable (fun y ↦ A y i j)) →
        (∀ y : HeisenbergGroupN n, Φ y ≠ 0 → (A y).det ≠ 0) →
        (∀ y : HeisenbergGroupN n, Φ y ≠ 0 → HasFiniteMatrixKoranyiNorm (A y)) →
        (∀ y : HeisenbergGroupN n, Φ y ≠ 0 → HasFiniteMatrixKoranyiNorm (A y)⁻¹) →
        Measurable b →
        (∀ R : ℝ, 0 < R → IntegrableOn b (Metric.ball (1 : HeisenbergGroupN n) R) volume) →
        Measurable f →
        weightedHerzENNReal α₂ p q₂
            (fun x : HeisenbergGroupN n ↦ ENNReal.ofReal (koranyiNorm x ^ β))
            (matrixHausdorffCommutator Φ A b f) ≤
          ENNReal.ofReal C *
            (∫⁻ y : HeisenbergGroupN n, ENNReal.ofReal (kernelT2 Φ A q q₁ α₁ β y)) *
            weightedCBMOENNReal q
              (fun x : HeisenbergGroupN n ↦ ENNReal.ofReal (koranyiNorm x ^ β)) b *
            weightedHerzENNReal α₁ p q₁
              (fun x : HeisenbergGroupN n ↦ ENNReal.ofReal (koranyiNorm x ^ β)) f := by
  change ∃ C : ℝ, 0 < C ∧
    ∀ {Φ : HeisenbergGroupN n → ℝ}
      {A : HeisenbergGroupN n → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ}
      {b f : HeisenbergGroupN n → ℝ},
      Measurable Φ →
      (∀ i j, Measurable (fun y ↦ A y i j)) →
      (∀ y : HeisenbergGroupN n, Φ y ≠ 0 → (A y).det ≠ 0) →
      (∀ y : HeisenbergGroupN n, Φ y ≠ 0 → HasFiniteMatrixKoranyiNorm (A y)) →
      (∀ y : HeisenbergGroupN n, Φ y ≠ 0 → HasFiniteMatrixKoranyiNorm (A y)⁻¹) →
      Measurable b →
      (∀ R : ℝ, 0 < R → IntegrableOn b (Metric.ball (1 : HeisenbergGroupN n) R) volume) →
      Measurable f →
      weightedHerzENNReal α₂ p q₂ (powWeight β) (matrixHausdorffCommutator Φ A b f) ≤
        ENNReal.ofReal C *
          (∫⁻ y : HeisenbergGroupN n, ENNReal.ofReal (kernelT2 Φ A q q₁ α₁ β y)) *
          weightedCBMOENNReal q (powWeight β) b *
          weightedHerzENNReal α₁ p q₁ (powWeight β) f
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hQ_pos : 0 < homDim n := homDim_pos n
  let Q : ℝ := homDim n
  have hβ_Q : -Q < β := by
    have hnQ : (n : ℝ) ≤ Q := by
      dsimp only [Q]
      rw [homDim_eq]
      linarith
    linarith
  have hQβ_pos : 0 < Q + β := by linarith
  obtain ⟨C_in2, hC_in2, hinner2⟩ :=
    inner_commutator_bound_powerWeight hq hq₁ hq₂ hq_sum hβ_low
  -- Geometric series constant `C_geom` bounding `∑_{j=l}^{l+m+1} 2^(-j * α₁ * (Q + β) / Q)`
  let η : ℝ := α₁ * (Q + β) / Q
  let C_geom : ℝ :=
    if α₁ = 0 then 3
    else if 0 < α₁ then (2 : ℝ) ^ η * (1 - (2 : ℝ) ^ (-η))⁻¹
    else (2 : ℝ) ^ (-η) * (1 - (2 : ℝ) ^ η)⁻¹
  have hC_geom : 0 < C_geom := by
    dsimp [C_geom]
    split_ifs with h0 hpos
    · norm_num
    · have hη : 0 < η := div_pos (mul_pos hpos hQβ_pos) hQ_pos
      have hr : (2 : ℝ) ^ (-η) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hη)
      positivity
    · have hneg : α₁ < 0 := lt_of_le_of_ne (not_lt.mp hpos) h0
      have hη : η < 0 := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg hQβ_pos) hQ_pos
      have hr : (2 : ℝ) ^ η < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hη
      positivity
  refine ⟨C_in2 * C_geom, mul_pos hC_in2 hC_geom, ?_⟩
  intro Φ A b f hΦ hA hA_det hA_fin hAinv_fin hb hb_loc hf
  have hθ_meas : Measurable (thetaT2 Φ A q q₁ β) := measurable_thetaT2 q q₁ β hΦ hA
  obtain ⟨hl_meas, hu_meas⟩ := measurable_matIdx_bounds hA
  -- Geometric sum bound for `Φ y ≠ 0`
  have hgeom_y : ∀ y : HeisenbergGroupN n, Φ y ≠ 0 →
      ENNReal.ofReal (thetaT2 Φ A q q₁ β y) *
        ENNReal.ofReal (∑ j ∈ Finset.Icc (matLowerIdx (A y)) (matUpperIdx (A y)),
          (2 : ℝ) ^ (-(j : ℝ) * η)) ≤
        ENNReal.ofReal C_geom * ENNReal.ofReal (kernelT2 Φ A q q₁ α₁ β y) := by
    intro y hΦy
    have hM_det : (A y).det ≠ 0 := hA_det y hΦy
    have hM_fin : HasFiniteMatrixKoranyiNorm (A y) := hA_fin y hΦy
    have hMinv_fin : HasFiniteMatrixKoranyiNorm (A y)⁻¹ := hAinv_fin y hΦy
    have hMinv_det : (A y)⁻¹.det ≠ 0 := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
      exact inv_ne_zero hM_det
    have hnA_pos : 0 < matrixKoranyiNorm (A y) :=
      matrixKoranyiNorm_pos_of_det_ne_zero hM_det hM_fin
    have hnAinv_pos : 0 < matrixKoranyiNorm (A y)⁻¹ :=
      matrixKoranyiNorm_pos_of_det_ne_zero hMinv_det hMinv_fin
    obtain ⟨hl_le, hl_gt, hm_le, _⟩ := matIndices_bounds hM_det hM_fin hMinv_fin
    let l : ℤ := matLowerIdx (A y)
    let m : ℕ := matNumAnnuli (A y)
    have hsum_range : ∀ (f_idx : ℤ → ℝ),
        ∑ j ∈ Finset.Icc l (matUpperIdx (A y)), f_idx j =
          ∑ t ∈ Finset.range (m + 2), f_idx (l + (t : ℤ)) := by
      intro f_idx
      refine Finset.sum_bij (fun (j : ℤ) (hj : j ∈ Finset.Icc l (matUpperIdx (A y))) ↦
        (j - l).toNat) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Icc] at hj
        dsimp only [l, m] at hj
        rw [matUpperIdx_def] at hj
        rw [Finset.mem_range]
        omega
      · intro j₁ hj₁ j₂ hj₂ h_eq
        rw [Finset.mem_Icc] at hj₁ hj₂
        dsimp only [l, m] at hj₁ hj₂
        rw [matUpperIdx_def] at hj₁ hj₂
        have h1 : ((j₁ - l).toNat : ℤ) = ((j₂ - l).toNat : ℤ) := congrArg Nat.cast h_eq
        rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at h1
        omega
      · intro t ht
        rw [Finset.mem_range] at ht
        have h_hi : l + (t : ℤ) ≤ matUpperIdx (A y) := by
          dsimp only [l, m]
          rw [matUpperIdx_def]
          omega
        refine ⟨l + (t : ℤ), Finset.mem_Icc.mpr ⟨by omega, h_hi⟩, ?_⟩
        simp
      · intro j hj
        rw [Finset.mem_Icc] at hj
        congr 1
        rw [Int.toNat_of_nonneg (by omega)]
        ring
    have hθ_nn : 0 ≤ thetaT2 Φ A q q₁ β y := by
      rw [thetaT2_def]
      have h1 : 0 ≤ (koranyiNorm y ^ homDim n)⁻¹ :=
        inv_nonneg.mpr (Real.rpow_nonneg (koranyiNorm_nonneg y) _)
      have h2 : 0 ≤ (if matrixKoranyiNorm (A y) < 1 then Real.log (2 / matrixKoranyiNorm (A y))
          else Real.log (2 * matrixKoranyiNorm (A y))) := by
        split_ifs with hlt
        · exact Real.log_nonneg ((one_le_div hnA_pos).mpr (by linarith))
        · exact Real.log_nonneg (by linarith)
      exact mul_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) h1)
          (Real.rpow_nonneg (abs_nonneg _) _)) h2) (matrixBoundG_nonneg _ _))
        (add_nonneg zero_le_one (mul_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
          (matrixBoundG_nonneg _ _)) (Real.rpow_nonneg (matrixKoranyiNorm_nonneg _) _)))
    rw [← ENNReal.ofReal_mul hθ_nn, ← ENNReal.ofReal_mul hC_geom.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsum_bound : ∑ j ∈ Finset.Icc (matLowerIdx (A y)) (matUpperIdx (A y)),
        (2 : ℝ) ^ (-(j : ℝ) * η) ≤
        C_geom * (if α₁ = 0 then
          1 + Real.logb 2 (matrixKoranyiNorm (A y)⁻¹ * matrixKoranyiNorm (A y))
        else matrixBoundG (A y)⁻¹ (α₁ * (homDim n + β) / homDim n)) := by
      change ∑ j ∈ Finset.Icc l (matUpperIdx (A y)), (2 : ℝ) ^ (-(j : ℝ) * η) ≤ _
      rw [hsum_range]
      dsimp [C_geom]
      split_ifs with h0 hpos
      · -- `α₁ = 0`
        have hη0 : η = 0 := by
          dsimp [η]
          rw [h0]
          ring
        simp only [hη0, mul_zero, Real.rpow_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          mul_one, Nat.cast_add, Nat.cast_ofNat]
        have hprod_ge1 : 1 ≤ matrixKoranyiNorm (A y)⁻¹ * matrixKoranyiNorm (A y) := by
          have := (inv_le_iff_one_le_mul₀ hnAinv_pos).mp
            (inv_matrixKoranyiNorm_le_matrixKoranyiNorm hM_det hM_fin hMinv_fin)
          rwa [mul_comm] at this
        have hlog_nn : 0 ≤ Real.logb 2 (matrixKoranyiNorm (A y)⁻¹ * matrixKoranyiNorm (A y)) :=
          Real.logb_nonneg one_lt_two hprod_ge1
        have hpow_lt : (2 : ℝ) ^ ((m : ℝ) - 1) <
            matrixKoranyiNorm (A y)⁻¹ * matrixKoranyiNorm (A y) := by
          have h1 : (2 : ℝ) ^ ((m : ℝ) - 1) =
              (2 : ℝ) ^ (l + (m : ℤ)) * ((2 : ℝ) ^ (l + 1))⁻¹ := by
            rw [← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_neg zero_le_two,
              ← Real.rpow_add zero_lt_two]
            congr 1
            push_cast
            ring
          rw [h1]
          have hinv_lt : ((2 : ℝ) ^ (l + 1))⁻¹ < matrixKoranyiNorm (A y)⁻¹ := by
            rw [inv_lt_comm₀ (zpow_pos zero_lt_two _) hnAinv_pos]
            exact hl_gt
          calc (2 : ℝ) ^ (l + (m : ℤ)) * ((2 : ℝ) ^ (l + 1))⁻¹
            _ ≤ matrixKoranyiNorm (A y) * ((2 : ℝ) ^ (l + 1))⁻¹ :=
                mul_le_mul_of_nonneg_right hm_le (by positivity)
            _ < matrixKoranyiNorm (A y) * matrixKoranyiNorm (A y)⁻¹ :=
                mul_lt_mul_of_pos_left hinv_lt hnA_pos
            _ = matrixKoranyiNorm (A y)⁻¹ * matrixKoranyiNorm (A y) := mul_comm _ _
        have hlog_gt : (m : ℝ) - 1 <
            Real.logb 2 (matrixKoranyiNorm (A y)⁻¹ * matrixKoranyiNorm (A y)) := by
          rw [Real.lt_logb_iff_rpow_lt one_lt_two (mul_pos hnAinv_pos hnA_pos)]
          exact hpow_lt
        linarith
      · -- `0 < α₁`
        have hη : 0 < η := div_pos (mul_pos hpos hQβ_pos) hQ_pos
        let r : ℝ := (2 : ℝ) ^ (-η)
        have hr0 : 0 < r := Real.rpow_pos_of_pos zero_lt_two _
        have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hη)
        have hterm : ∀ t : ℕ, (2 : ℝ) ^ (-((l + (t : ℤ) : ℤ) : ℝ) * η) =
            (2 : ℝ) ^ (-(l : ℝ) * η) * r ^ t := fun t ↦ by
          dsimp [r]
          rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two]
          congr 1
          push_cast
          ring
        simp_rw [hterm, ← Finset.mul_sum]
        have hgeo : ∑ t ∈ Finset.range (m + 2), r ^ t ≤ (1 - r)⁻¹ := by
          rw [geom_sum_eq hr1.ne]
          have hrew_div : (r ^ (m + 2) - 1) / (r - 1) = (1 - r ^ (m + 2)) * (1 - r)⁻¹ := by
            field_simp [sub_ne_zero.mpr hr1.ne]
            ring
          rw [hrew_div]
          exact mul_le_of_le_one_left (inv_nonneg.mpr (sub_nonneg.mpr hr1.le))
            (sub_le_self 1 (pow_nonneg hr0.le _))
        have h2l_le : (2 : ℝ) ^ (-(l : ℝ)) ≤ 2 * matrixKoranyiNorm (A y)⁻¹ := by
          have hinv_le : ((2 : ℝ) ^ (l + 1))⁻¹ ≤ matrixKoranyiNorm (A y)⁻¹ :=
            (inv_le_comm₀ (zpow_pos zero_lt_two _) hnAinv_pos).mpr hl_gt.le
          calc (2 : ℝ) ^ (-(l : ℝ))
            _ = (2 : ℝ) ^ (-l) := by rw [← Real.rpow_intCast, Int.cast_neg]
            _ = (2 : ℝ) ^ ((1 : ℤ) + -(l + 1)) := by
              congr 1
              ring
            _ = 2 * ((2 : ℝ) ^ (l + 1))⁻¹ := by
                rw [zpow_add₀ two_ne_zero, zpow_one, _root_.zpow_neg]
            _ ≤ 2 * matrixKoranyiNorm (A y)⁻¹ := by gcongr
        rw [matrixBoundG_of_pos (A y)⁻¹ hη]
        calc (2 : ℝ) ^ (-(l : ℝ) * η) * ∑ t ∈ Finset.range (m + 2), r ^ t
          _ ≤ ((2 : ℝ) ^ (-(l : ℝ))) ^ η * (1 - r)⁻¹ := by
              rw [← Real.rpow_mul zero_le_two]
              exact mul_le_mul_of_nonneg_left hgeo (Real.rpow_nonneg zero_le_two _)
          _ ≤ (2 * matrixKoranyiNorm (A y)⁻¹) ^ η * (1 - r)⁻¹ :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow (Real.rpow_nonneg zero_le_two _) h2l_le hη.le)
                (inv_nonneg.mpr (sub_nonneg.mpr hr1.le))
          _ = (2 : ℝ) ^ η * (1 - (2 : ℝ) ^ (-η))⁻¹ * matrixKoranyiNorm (A y)⁻¹ ^ η := by
              rw [Real.mul_rpow zero_le_two hnAinv_pos.le]
              dsimp [r]
              ring
      · -- `α₁ < 0`
        have hneg : α₁ < 0 := lt_of_le_of_ne (not_lt.mp hpos) h0
        have hη : η < 0 := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg hQβ_pos) hQ_pos
        let s_g : ℝ := (2 : ℝ) ^ η
        have hs0 : 0 < s_g := Real.rpow_pos_of_pos zero_lt_two _
        have hs1 : s_g < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hη
        rw [← Finset.sum_range_reflect]
        have hterm : ∀ t ∈ Finset.range (m + 2),
            (2 : ℝ) ^ (-((l + ((m + 2 - 1 - t : ℕ) : ℤ) : ℤ) : ℝ) * η) =
              (2 : ℝ) ^ (-((l + (m : ℤ) + 1 : ℤ) : ℝ) * η) * s_g ^ t := by
          intro t ht
          rw [Finset.mem_range] at ht
          dsimp [s_g]
          rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two]
          congr 1
          have hidx_eq : (l + ((m + 1 - t : ℕ) : ℤ) : ℤ) = l + (m : ℤ) + 1 - (t : ℤ) := by
            omega
          rw [hidx_eq]
          push_cast
          ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
        have hgeo : ∑ t ∈ Finset.range (m + 2), s_g ^ t ≤ (1 - s_g)⁻¹ := by
          rw [geom_sum_eq hs1.ne]
          have hrew_div : (s_g ^ (m + 2) - 1) / (s_g - 1) = (1 - s_g ^ (m + 2)) * (1 - s_g)⁻¹ := by
            field_simp [sub_ne_zero.mpr hs1.ne]
            ring
          rw [hrew_div]
          exact mul_le_of_le_one_left (inv_nonneg.mpr (sub_nonneg.mpr hs1.le))
            (sub_le_self 1 (pow_nonneg hs0.le _))
        have h2u_le : (2 : ℝ) ^ ((l + (m : ℤ) + 1 : ℤ) : ℝ) ≤ 2 * matrixKoranyiNorm (A y) := by
          calc (2 : ℝ) ^ ((l + (m : ℤ) + 1 : ℤ) : ℝ)
            _ = 2 * (2 : ℝ) ^ (l + (m : ℤ)) := by
                rw [Real.rpow_intCast, zpow_add₀ two_ne_zero, zpow_one]
                ring
            _ ≤ 2 * matrixKoranyiNorm (A y) := by gcongr
        rw [matrixBoundG_of_nonpos (A y)⁻¹ hη.le,
          Matrix.nonsing_inv_nonsing_inv (A y) (isUnit_iff_ne_zero.mpr hM_det)]
        calc (2 : ℝ) ^ (-((l + (m : ℤ) + 1 : ℤ) : ℝ) * η) * ∑ t ∈ Finset.range (m + 2), s_g ^ t
          _ ≤ ((2 : ℝ) ^ ((l + (m : ℤ) + 1 : ℤ) : ℝ)) ^ (-η) * (1 - s_g)⁻¹ := by
              rw [← Real.rpow_mul zero_le_two, show ((l + (m : ℤ) + 1 : ℤ) : ℝ) * -η =
                -((l + (m : ℤ) + 1 : ℤ) : ℝ) * η by ring]
              exact mul_le_mul_of_nonneg_left hgeo (Real.rpow_nonneg zero_le_two _)
          _ ≤ (2 * matrixKoranyiNorm (A y)) ^ (-η) * (1 - s_g)⁻¹ :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow (Real.rpow_nonneg zero_le_two _) h2u_le (neg_nonneg.mpr hη.le))
                (inv_nonneg.mpr (sub_nonneg.mpr hs1.le))
          _ = (2 : ℝ) ^ (-η) * (1 - (2 : ℝ) ^ η)⁻¹ * matrixKoranyiNorm (A y) ^ (-η) := by
              rw [Real.mul_rpow zero_le_two hnA_pos.le]
              dsimp [s_g]
              ring
    calc thetaT2 Φ A q q₁ β y *
          ∑ j ∈ Finset.Icc (matLowerIdx (A y)) (matUpperIdx (A y)), (2 : ℝ) ^ (-(j : ℝ) * η)
      _ ≤ thetaT2 Φ A q q₁ β y * (C_geom * (if α₁ = 0 then
            1 + Real.logb 2 (matrixKoranyiNorm (A y)⁻¹ * matrixKoranyiNorm (A y))
          else matrixBoundG (A y)⁻¹ (α₁ * (homDim n + β) / homDim n))) :=
          mul_le_mul_of_nonneg_left hsum_bound hθ_nn
      _ = C_geom * kernelT2 Φ A q q₁ α₁ β y := by
          rw [kernelT2_def]
          ring
  -- Assemble `ℓ^p(ℤ)` bound across `k : ℤ`
  have hu_pos : 0 < (unitKoranyiBallVol n).toReal :=
    ENNReal.toReal_pos (unitKoranyiBallVol_pos n).ne' (unitKoranyiBallVol_lt_top n).ne
  let c₀ : ℝ := homDim n * (unitKoranyiBallVol n).toReal / (homDim n + β)
  have hc₀ : 0 < c₀ := by
    dsimp [c₀]
    positivity
  have hv_k_val : ∀ k : ℤ,
      weightedSetMeasure (powWeight β) (dyadicBall n k) =
        ENNReal.ofReal (c₀ * ((2 : ℝ) ^ k) ^ (homDim n + β)) := fun k ↦ by
    dsimp only [c₀]
    exact weightedSetMeasure_powerWeight_dyadicBall hβ_Q k
  have hv_ratio : ∀ (k j : ℤ),
      weightedSetMeasure (powWeight β) (dyadicBall n k) ^ (α₁ / Q) =
        ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * η)) *
          weightedSetMeasure (powWeight β) (dyadicBall n (k + j)) ^ (α₁ / Q) := by
    intro k j
    rw [hv_k_val k, hv_k_val (k + j),
      ENNReal.ofReal_rpow_of_pos (by positivity),
      ENNReal.ofReal_rpow_of_pos (by positivity),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _)]
    congr 1
    rw [Real.mul_rpow hc₀.le (Real.rpow_nonneg (zpow_nonneg zero_le_two _) _),
      Real.mul_rpow hc₀.le (Real.rpow_nonneg (zpow_nonneg zero_le_two _) _),
      ← Real.rpow_intCast, ← Real.rpow_intCast,
      ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two,
      ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two]
    calc c₀ ^ (α₁ / Q) * (2 : ℝ) ^ ((k : ℝ) * (homDim n + β) * (α₁ / Q))
      _ = c₀ ^ (α₁ / Q) * ((2 : ℝ) ^ (-(j : ℝ) * η) *
            (2 : ℝ) ^ (((k + j : ℤ) : ℝ) * (homDim n + β) * (α₁ / Q))) := by
          congr 1
          rw [← Real.rpow_add zero_lt_two]
          congr 1
          dsimp [η, Q]
          push_cast
          field_simp [hQ_pos.ne']
          ring
      _ = (2 : ℝ) ^ (-(j : ℝ) * η) *
            (c₀ ^ (α₁ / Q) * (2 : ℝ) ^ (((k + j : ℤ) : ℝ) * (homDim n + β) * (α₁ / Q))) := by
          ring
  -- Define the `y`-integrand for each `k : ℤ` and swap `∑_k` with `∫⁻ y` via Minkowski
  let term_kj : ℤ → ℤ → ℝ≥0∞ := fun k j ↦
    ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * η)) *
      (weightedSetMeasure (powWeight β) (dyadicBall n (k + j)) ^ (α₁ / Q) *
        weightedLpENNReal q₁ (powWeight β) (dyadicAnnulus n (k + j)) f)
  let G_ky : ℤ → HeisenbergGroupN n → ℝ≥0∞ := fun k y ↦
    ENNReal.ofReal (thetaT2 Φ A q q₁ β y) *
      ∑ j ∈ Finset.Icc (matLowerIdx (A y)) (matUpperIdx (A y)), term_kj k j
  have hG_meas_k : ∀ k : ℤ, Measurable (G_ky k) := fun k ↦
    (Measurable.ennreal_ofReal hθ_meas).mul (measurable_sum_Icc_of_int hA (term_kj k))
  have hstep_k : ∀ k : ℤ,
      weightedSetMeasure (powWeight β) (dyadicBall n k) ^ (α₂ / Q) *
        weightedLpENNReal q₂ (powWeight β) (dyadicAnnulus n k)
          (matrixHausdorffCommutator Φ A b f) ≤
      (ENNReal.ofReal C_in2 * weightedCBMOENNReal q (powWeight β) b) * ∫⁻ y, G_ky k y := by
    intro k
    have hv_k_pos : 0 < weightedSetMeasure (powWeight β) (dyadicBall n k) := by
      rw [hv_k_val k]
      exact ENNReal.ofReal_pos.mpr (by positivity)
    have hv_k_top : weightedSetMeasure (powWeight β) (dyadicBall n k) < ⊤ := by
      rw [hv_k_val k]
      exact ENNReal.ofReal_lt_top
    have hv_pow_eq :
        weightedSetMeasure (powWeight β) (dyadicBall n k) ^ (α₂ / Q) *
          weightedSetMeasure (powWeight β) (dyadicBall n k) ^ (1 / q) =
        weightedSetMeasure (powWeight β) (dyadicBall n k) ^ (α₁ / Q) := by
      rw [← ENNReal.rpow_add _ _ hv_k_pos.ne' hv_k_top.ne, add_comm, hα]
    calc weightedSetMeasure (powWeight β) (dyadicBall n k) ^ (α₂ / Q) *
          weightedLpENNReal q₂ (powWeight β) (dyadicAnnulus n k)
            (matrixHausdorffCommutator Φ A b f)
      _ ≤ weightedSetMeasure (powWeight β) (dyadicBall n k) ^ (α₂ / Q) *
            (ENNReal.ofReal C_in2 *
              weightedSetMeasure (powWeight β) (dyadicBall n k) ^ (1 / q) *
              weightedCBMOENNReal q (powWeight β) b *
              ∫⁻ y, ENNReal.ofReal (thetaT2 Φ A q q₁ β y) *
                ∑ j ∈ Finset.Icc (matLowerIdx (A y)) (matUpperIdx (A y)),
                  weightedLpENNReal q₁ (powWeight β) (dyadicAnnulus n (k + j)) f) :=
          mul_le_mul_right (hinner2 hΦ hA hA_det hA_fin hAinv_fin hb hb_loc hf k) _
      _ = (ENNReal.ofReal C_in2 * weightedCBMOENNReal q (powWeight β) b) *
            (weightedSetMeasure (powWeight β) (dyadicBall n k) ^ (α₁ / Q) *
              ∫⁻ y, ENNReal.ofReal (thetaT2 Φ A q q₁ β y) *
                ∑ j ∈ Finset.Icc (matLowerIdx (A y)) (matUpperIdx (A y)),
                  weightedLpENNReal q₁ (powWeight β) (dyadicAnnulus n (k + j)) f) := by
          rw [← hv_pow_eq]
          ring
      _ = (ENNReal.ofReal C_in2 * weightedCBMOENNReal q (powWeight β) b) * ∫⁻ y, G_ky k y := by
          congr 1
          have hpow_ne_top :
              weightedSetMeasure (powWeight β) (dyadicBall n k) ^ (α₁ / Q) ≠ ⊤ := by
            rw [hv_k_val k, ENNReal.ofReal_rpow_of_pos (by positivity)]
            exact ENNReal.ofReal_ne_top
          rw [← lintegral_const_mul' _ _ hpow_ne_top]
          refine lintegral_congr fun y ↦ ?_
          dsimp [G_ky, term_kj]
          rw [← mul_assoc, mul_comm (weightedSetMeasure (powWeight β) (dyadicBall n k) ^ (α₁ / Q)),
            mul_assoc, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hv_ratio k j]
          ring
  -- Minkowski in `ℓ^p(ℤ)` over `y : HeisenbergGroupN n`
  have hy_lp : ∀ y : HeisenbergGroupN n,
      (∑' k : ℤ, G_ky k y ^ p) ^ (1 / p) ≤
        ENNReal.ofReal C_geom * ENNReal.ofReal (kernelT2 Φ A q q₁ α₁ β y) *
          weightedHerzENNReal α₁ p q₁ (powWeight β) f := by
    intro y
    by_cases hΦy : Φ y = 0
    · have h0 : ∀ k : ℤ, G_ky k y = 0 := fun k ↦ by
        dsimp only [G_ky]
        rw [thetaT2_def, hΦy]
        simp
      simp only [h0, ENNReal.zero_rpow_of_pos hp_pos, tsum_zero, one_div,
        ENNReal.zero_rpow_of_pos (inv_pos.mpr hp_pos), zero_le]
    · let S_y : Finset ℤ := Finset.Icc (matLowerIdx (A y)) (matUpperIdx (A y))
      let w_j : ℤ → ℝ≥0∞ := fun j ↦ ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * η))
      let u_kj : ℤ → ℤ → ℝ≥0∞ := fun k j ↦
        weightedSetMeasure (powWeight β) (dyadicBall n (k + j)) ^ (α₁ / Q) *
          weightedLpENNReal q₁ (powWeight β) (dyadicAnnulus n (k + j)) f
      have hrew_G : ∀ k : ℤ, G_ky k y =
          ENNReal.ofReal (thetaT2 Φ A q q₁ β y) *
            ∫⁻ j : ℤ, (S_y : Set ℤ).indicator w_j j * u_kj k j ∂Measure.count := fun k ↦ by
        dsimp [G_ky]
        congr 1
        rw [lintegral_count]
        have hsupp : ∀ j : ℤ, j ∉ S_y →
            (S_y : Set ℤ).indicator w_j j * u_kj k j = 0 := fun j hj ↦ by
          rw [Set.indicator_of_notMem (Finset.mem_coe.not.mpr hj), zero_mul]
        rw [tsum_eq_sum hsupp]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Set.indicator_of_mem (Finset.mem_coe.mpr hj)]
      simp_rw [hrew_G, ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
      rw [ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
      have hmink_j :
          (∑' k : ℤ,
              (∫⁻ j : ℤ, (S_y : Set ℤ).indicator w_j j * u_kj k j ∂Measure.count) ^ p) ^
            (1 / p) ≤
            (∑ j ∈ S_y, w_j j) * weightedHerzENNReal α₁ p q₁ (powWeight β) f := by
        calc (∑' k : ℤ,
                (∫⁻ j : ℤ, (S_y : Set ℤ).indicator w_j j * u_kj k j ∂Measure.count) ^ p) ^
              (1 / p)
          _ ≤ ∫⁻ j : ℤ,
                (∑' k : ℤ, ((S_y : Set ℤ).indicator w_j j * u_kj k j) ^ p) ^ (1 / p)
                ∂Measure.count :=
              tsum_lintegral_rpow_le (ν := Measure.count) hp fun _ ↦ measurable_of_countable _
          _ = ∑' j : ℤ,
                (∑' k : ℤ, ((S_y : Set ℤ).indicator w_j j * u_kj k j) ^ p) ^ (1 / p) :=
              lintegral_count _
          _ = ∑' j : ℤ,
                (S_y : Set ℤ).indicator w_j j * weightedHerzENNReal α₁ p q₁ (powWeight β) f := by
              refine tsum_congr fun j ↦ ?_
              simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
              rw [ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
                ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
              congr 1
              rw [weightedHerzENNReal_def]
              congr 1
              calc (∑' k : ℤ, u_kj k j ^ p)
                _ = ∑' k : ℤ,
                      (weightedSetMeasure (powWeight β) (dyadicBall n (k + j)) ^
                          (α₁ * p / homDim n) *
                        weightedLpENNReal q₁ (powWeight β) (dyadicAnnulus n (k + j)) f ^ p) := by
                    refine tsum_congr fun k ↦ ?_
                    dsimp [u_kj, Q]
                    rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul,
                      show α₁ / homDim n * p = α₁ * p / homDim n by ring]
                _ = ∑' i : ℤ,
                      (weightedSetMeasure (powWeight β) (dyadicBall n i) ^ (α₁ * p / homDim n) *
                        weightedLpENNReal q₁ (powWeight β) (dyadicAnnulus n i) f ^ p) :=
                    (Equiv.addRight j).tsum_eq fun i ↦
                      weightedSetMeasure (powWeight β) (dyadicBall n i) ^ (α₁ * p / homDim n) *
                        weightedLpENNReal q₁ (powWeight β) (dyadicAnnulus n i) f ^ p
          _ = (∑' j : ℤ, (S_y : Set ℤ).indicator w_j j) *
                weightedHerzENNReal α₁ p q₁ (powWeight β) f :=
              ENNReal.tsum_mul_right
          _ = (∑ j ∈ S_y, w_j j) * weightedHerzENNReal α₁ p q₁ (powWeight β) f := by
              congr 1
              rw [tsum_eq_sum (fun j hj ↦ Set.indicator_of_notMem (Finset.mem_coe.not.mpr hj) _)]
              exact Finset.sum_congr rfl fun j hj ↦
                Set.indicator_of_mem (Finset.mem_coe.mpr hj) _
      have hsum_enn : (∑ j ∈ S_y, w_j j) =
          ENNReal.ofReal (∑ j ∈ S_y, (2 : ℝ) ^ (-(j : ℝ) * η)) := by
        dsimp [w_j]
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Real.rpow_nonneg zero_le_two _)]
      calc ENNReal.ofReal (thetaT2 Φ A q q₁ β y) *
            (∑' k : ℤ,
                (∫⁻ j : ℤ, (S_y : Set ℤ).indicator w_j j * u_kj k j ∂Measure.count) ^ p) ^
              (1 / p)
        _ ≤ ENNReal.ofReal (thetaT2 Φ A q q₁ β y) *
              ((∑ j ∈ S_y, w_j j) * weightedHerzENNReal α₁ p q₁ (powWeight β) f) :=
            mul_le_mul_right hmink_j _
        _ = (ENNReal.ofReal (thetaT2 Φ A q q₁ β y) *
              ENNReal.ofReal (∑ j ∈ S_y, (2 : ℝ) ^ (-(j : ℝ) * η))) *
              weightedHerzENNReal α₁ p q₁ (powWeight β) f := by
            rw [hsum_enn]
            ring
        _ ≤ (ENNReal.ofReal C_geom * ENNReal.ofReal (kernelT2 Φ A q q₁ α₁ β y)) *
              weightedHerzENNReal α₁ p q₁ (powWeight β) f :=
            mul_le_mul_left (hgeom_y y hΦy) _
  have : SigmaFinite (volume : Measure (HeisenbergGroupN n)) :=
    (⟨fun m : ℕ ↦ Metric.ball (1 : HeisenbergGroupN n) ((m : ℝ) + 1),
      fun _ ↦ trivial,
      fun _ ↦ volume_ball_lt_top 1 _,
      Set.iUnion_eq_univ_iff.mpr fun x ↦ ⟨Nat.floor (koranyiNorm x), by
        rw [Metric.mem_ball, HeisenbergGroupN.dist_one_right]
        exact Nat.lt_floor_add_one _⟩⟩ :
      (volume : Measure (HeisenbergGroupN n)).FiniteSpanningSetsIn Set.univ).sigmaFinite
  have hrew_lhs : (∑' k : ℤ,
        weightedSetMeasure (powWeight β) (dyadicBall n k) ^ (α₂ * p / homDim n) *
          weightedLpENNReal q₂ (powWeight β) (dyadicAnnulus n k)
            (matrixHausdorffCommutator Φ A b f) ^ p) =
      ∑' k : ℤ,
        (weightedSetMeasure (powWeight β) (dyadicBall n k) ^ (α₂ / Q) *
          weightedLpENNReal q₂ (powWeight β) (dyadicAnnulus n k)
            (matrixHausdorffCommutator Φ A b f)) ^ p := by
    refine tsum_congr fun k ↦ ?_
    dsimp [Q]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul,
      show α₂ / homDim n * p = α₂ * p / homDim n by ring]
  rw [weightedHerzENNReal_def, hrew_lhs]
  calc (∑' k : ℤ,
        (weightedSetMeasure (powWeight β) (dyadicBall n k) ^ (α₂ / Q) *
          weightedLpENNReal q₂ (powWeight β) (dyadicAnnulus n k)
            (matrixHausdorffCommutator Φ A b f)) ^ p) ^ (1 / p)
    _ ≤ (∑' k : ℤ,
          ((ENNReal.ofReal C_in2 * weightedCBMOENNReal q (powWeight β) b) *
            ∫⁻ y, G_ky k y) ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow (tsum_le_tsum fun k ↦
          ENNReal.rpow_le_rpow (hstep_k k) hp_pos.le) (by positivity)
    _ = (ENNReal.ofReal C_in2 * weightedCBMOENNReal q (powWeight β) b) *
          (∑' k : ℤ, (∫⁻ y, G_ky k y) ^ p) ^ (1 / p) := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
        rw [ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one, ENNReal.rpow_one]
    _ ≤ (ENNReal.ofReal C_in2 * weightedCBMOENNReal q (powWeight β) b) *
          ∫⁻ y, (∑' k : ℤ, G_ky k y ^ p) ^ (1 / p) :=
        mul_le_mul_right (tsum_lintegral_rpow_le hp hG_meas_k) _
    _ ≤ (ENNReal.ofReal C_in2 * weightedCBMOENNReal q (powWeight β) b) *
          ∫⁻ y, ENNReal.ofReal C_geom * ENNReal.ofReal (kernelT2 Φ A q q₁ α₁ β y) *
            weightedHerzENNReal α₁ p q₁ (powWeight β) f :=
        mul_le_mul_right (lintegral_mono hy_lp) _
    _ = ENNReal.ofReal (C_in2 * C_geom) *
          (∫⁻ y, ENNReal.ofReal (kernelT2 Φ A q q₁ α₁ β y)) *
          weightedCBMOENNReal q (powWeight β) b *
          weightedHerzENNReal α₁ p q₁ (powWeight β) f := by
        have hmeas_k2 : Measurable (fun y ↦ ENNReal.ofReal (kernelT2 Φ A q q₁ α₁ β y)) := by
          refine Measurable.ennreal_ofReal ?_
          change Measurable fun y ↦ kernelT2 Φ A q q₁ α₁ β y
          simp_rw [kernelT2_def]
          refine hθ_meas.mul ?_
          split_ifs
          · exact measurable_const.add
              (((measurable_matrixKoranyiNorm_comp (measurable_matrix_inv_entries hA)).mul
                (measurable_matrixKoranyiNorm_comp hA)).log.div measurable_const)
          · exact measurable_matrixBoundG_inv_comp hA _
        have hrew_int : ∫⁻ y, ENNReal.ofReal C_geom * ENNReal.ofReal (kernelT2 Φ A q q₁ α₁ β y) *
              weightedHerzENNReal α₁ p q₁ (powWeight β) f =
            ENNReal.ofReal C_geom * (∫⁻ y, ENNReal.ofReal (kernelT2 Φ A q q₁ α₁ β y)) *
              weightedHerzENNReal α₁ p q₁ (powWeight β) f := by
          have h1 : (fun y ↦ ENNReal.ofReal C_geom * ENNReal.ofReal (kernelT2 Φ A q q₁ α₁ β y) *
                weightedHerzENNReal α₁ p q₁ (powWeight β) f) =
              fun y ↦ (ENNReal.ofReal C_geom * weightedHerzENNReal α₁ p q₁ (powWeight β) f) *
                ENNReal.ofReal (kernelT2 Φ A q q₁ α₁ β y) :=
            funext fun y ↦ by ring
          rw [h1, lintegral_const_mul _ hmeas_k2]
          ring
        rw [hrew_int, ENNReal.ofReal_mul hC_in2.le]
        ring

end MainTheorem2

end Papers.arxiv_2002_06785
