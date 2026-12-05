module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Wright, "The H and J functionals in
   the theory of complete exponential sums", arXiv:2012.08211v1, https://arxiv.org/abs/2012.08211v1.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_08211.UnivariatePush
public import Papers.arxiv_2012_08211.SeveralVariables
public import Papers.arxiv_2012_08211.PhongStein

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Main Univariate Oscillatory Integral, Phong-Stein, and Loxton-Vaughan Theorems

Formalizes the main univariate results of `arXiv:2012.08211v1`:
- `univarOscInt_refined`: Theorem 1.2, refined decomposition (3) and derivative bounds (4)
  (with the verified cluster multiplicity bound `M ≤ d * (d - 1) / 2` and real-`H` bracketing
  `p^{s-1} < H ≤ p^s` from Sections 13–14).
- `univarOscInt_bound` and `univarOscIntFull_bound_min_one`: eq. (5) via the Weil bound.
- `univarOscIntFull_le_phongStein`: Proposition 1.3 (eq. (6)).
- `completeExpSum_le_loxtonVaughan`: Corollary 1.4 (eq. (7)).

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2012_08211

open MeasureTheory Polynomial Set

section Helpers

variable {p : ℕ} [Fact p.Prime]

private lemma one_lt_p : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
private lemma p_pos : (0 : ℝ) < p := zero_lt_one.trans one_lt_p

private lemma norm_natCast_le_one (m : ℕ) : ‖(m : ℚ_[p])‖ ≤ 1 := by
  simpa using Padic.norm_int_le_one (p := p) (m : ℤ)

private lemma exists_nat_zpow_bracket_of_one_lt {H : ℝ} (hH : 1 < H) :
    ∃ s : ℕ, 1 ≤ s ∧ (p : ℝ) ^ ((s : ℤ) - 1) < H ∧ H ≤ (p : ℝ) ^ (s : ℤ) := by
  have hp1 : (1 : ℝ) < p := one_lt_p
  have hex : ∃ n : ℕ, H ≤ (p : ℝ) ^ n := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt H hp1
    exact ⟨n, hn.le⟩
  classical
  let s := Nat.find hex
  have hs_le : H ≤ (p : ℝ) ^ s := Nat.find_spec hex
  have hs1 : 1 ≤ s := by
    by_contra! h0
    have hs0 : s = 0 := by omega
    rw [hs0, pow_zero] at hs_le; linarith
  have hs_lt : (p : ℝ) ^ (s - 1) < H := by
    by_contra! hle
    exact Nat.find_min hex (show s - 1 < s by omega) hle
  refine ⟨s, hs1, ?_, by simpa [zpow_natCast] using hs_le⟩
  have hcast : ((s : ℤ) - 1) = ((s - 1 : ℕ) : ℤ) := by omega
  rw [hcast, zpow_natCast]; exact hs_lt

private lemma univarH_sub_C (P : ℚ_[p][X]) (c : ℚ_[p]) (z : ℚ_[p]) :
    univarH (P - C c) z = univarH P z := by
  rw [sub_eq_add_neg, ← map_neg C, univarH_add_C]

private lemma univarJ_sub_C (P : ℚ_[p][X]) (c : ℚ_[p]) (z : ℚ_[p]) :
    univarJ (P - C c) z = univarJ P z := by
  rw [sub_eq_add_neg, ← map_neg C, univarJ_add_C]

private lemma univarOscInt_sub_C [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
    (P : ℚ_[p][X]) (H : ℝ) :
    univarOscInt P H =
      padicAddChar p (P.coeff 0) * univarOscInt (P - C (P.coeff 0)) H := by
  rw [univarOscInt_def, univarOscInt_def, ← integral_const_mul]
  have hset : {z ∈ padicIntSet p | H ≤ univarH P z} =
      {z ∈ padicIntSet p | H ≤ univarH (P - C (P.coeff 0)) z} := by
    ext z; simp [univarH_sub_C]
  rw [hset]
  refine setIntegral_congr_fun ?_ fun z _ ↦ ?_
  · exact measurableSet_padicIntSet.inter
      (isClosed_le continuous_const (continuous_univarH _)).measurableSet
  · rw [← AddChar.map_add_eq_mul]; simp

private lemma univarOscInt_eq_zero_of_high_coeff_le_one [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
    {P : ℚ_[p][X]} {H : ℝ} (hle : ∀ j, 2 ≤ j → ‖P.coeff j‖ ≤ 1) (hH1 : 1 < H) :
    univarOscInt P H = 0 := by
  have hJ_le : ∀ z ∈ padicIntSet p, univarJ P z ≤ 1 := fun z hz ↦ by
    rw [univarJ_le_iff zero_le_one]
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hnorm : ‖(P.hasseDeriv k).eval z‖ ≤ 1 := by
      rw [eval_eq_sum_range]
      refine norm_sum_padic_le _ _ zero_le_one fun i _ ↦ ?_
      rw [hasseDeriv_coeff, norm_mul, norm_mul, norm_pow]
      have h1 : ‖((i + k).choose k : ℚ_[p])‖ ≤ 1 := norm_natCast_le_one _
      have h2 : ‖P.coeff (i + k)‖ ≤ 1 := hle (i + k) (by omega)
      have h3 : ‖z‖ ^ i ≤ 1 := pow_le_one₀ (norm_nonneg z) (mem_padicIntSet_iff.mp hz)
      exact (mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one) h3
        (pow_nonneg (norm_nonneg z) i) (by norm_num)).trans_eq (by norm_num)
    exact Real.rpow_le_one (norm_nonneg _) hnorm (inv_nonneg.mpr (Nat.cast_nonneg k))
  have hderiv_diff : ∀ z ∈ padicIntSet p, ‖P.derivative.eval z - P.coeff 1‖ ≤ 1 := fun z hz ↦ by
    rw [eval_eq_sum_range, Finset.sum_range_succ']
    simp only [coeff_derivative, zero_add, pow_zero, Nat.cast_zero, mul_one, add_sub_cancel_right]
    refine norm_sum_padic_le _ _ zero_le_one fun i _ ↦ ?_
    rw [norm_mul, norm_mul, norm_pow]
    have h1 : ‖P.coeff (i + 1 + 1)‖ ≤ 1 := hle (i + 1 + 1) (by omega)
    have h2 : ‖(((i + 1 : ℕ) : ℚ_[p]) + 1)‖ ≤ 1 := by
      simpa [Nat.cast_add] using norm_natCast_le_one (p := p) (i + 1 + 1)
    have h3 : ‖z‖ ^ (i + 1) ≤ 1 := pow_le_one₀ (norm_nonneg z) (mem_padicIntSet_iff.mp hz)
    have h12 : ‖P.coeff (i + 1 + 1)‖ * ‖(((i + 1 : ℕ) : ℚ_[p]) + 1)‖ ≤ 1 :=
      (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    exact (mul_le_mul h12 h3 (pow_nonneg (norm_nonneg z) _) zero_le_one).trans_eq (one_mul 1)
  by_cases h1 : ‖P.coeff 1‖ < H
  · have hempty : {z ∈ padicIntSet p | H ≤ univarH P z} = ∅ := by
      ext z; simp only [mem_ofPred, mem_empty_iff_false, iff_false, not_and, not_le]
      intro hz
      rw [univarH_eq_max_deriv_univarJ]
      have hd : ‖P.derivative.eval z‖ < H := by
        rw [show P.derivative.eval z = (P.derivative.eval z - P.coeff 1) + P.coeff 1 by ring]
        exact (Padic.nonarchimedean _ _).trans_lt
          (max_lt ((hderiv_diff z hz).trans_lt hH1) h1)
      exact max_lt hd ((hJ_le z hz).trans_lt hH1)
    rw [univarOscInt_def, hempty, setIntegral_empty]
  · push Not at h1
    have hc1_gt : 1 < ‖P.coeff 1‖ := hH1.trans_le h1
    have hc1_ne : P.coeff 1 ≠ 0 := by
      rintro h0; rw [h0, norm_zero] at hc1_gt; linarith
    have hderiv_eq : ∀ z ∈ padicIntSet p, ‖P.derivative.eval z‖ = ‖P.coeff 1‖ := fun z hz ↦ by
      rw [show P.derivative.eval z = P.coeff 1 + (P.derivative.eval z - P.coeff 1) by ring]
      have hlt : ‖P.derivative.eval z - P.coeff 1‖ < ‖P.coeff 1‖ :=
        (hderiv_diff z hz).trans_lt hc1_gt
      rw [Padic.add_eq_max_of_ne hlt.ne', max_eq_left hlt.le]
    have hfull : {z ∈ padicIntSet p | H ≤ univarH P z} =
        padicBall p 0 ((p : ℝ) ^ (-(0 : ℤ))) := by
      ext z; simp only [mem_ofPred, mem_padicBall_iff, sub_zero, neg_zero, zpow_zero,
        mem_padicIntSet_iff]
      refine ⟨fun h ↦ h.1, fun hz ↦ ⟨hz, ?_⟩⟩
      rw [univarH_eq_max_deriv_univarJ, hderiv_eq z (mem_padicIntSet_iff.mpr hz)]
      exact le_max_of_le_left h1
    rw [univarOscInt_def, hfull]
    let v : ℕ := (-(P.coeff 1).valuation).toNat
    have hval_pos : 0 < -(P.coeff 1).valuation := by
      rw [Padic.norm_eq_zpow_neg_valuation hc1_ne, ← zpow_zero (p : ℝ)] at hc1_gt
      exact (zpow_lt_zpow_iff_right₀ (one_lt_p (p := p))).mp hc1_gt
    have hv_pos : 0 < v := by dsimp [v]; omega
    have hd0 : ‖P.derivative.eval 0‖ = (p : ℝ) ^ (v : ℤ) := by
      rw [hderiv_eq 0 (by simp), Padic.norm_eq_zpow_neg_valuation hc1_ne]
      congr 1; dsimp [v]; omega
    exact univar_ball_integral_zero_of_lt P (s := 0) (v := v) hv_pos
      (by simpa using hJ_le 0 (by simp)) hd0

private lemma univarFStar_eq_biUnion_clusters {P : ℚ_[p][X]} {H : ℝ} {sStar : ℕ}
    (hs1 : 1 ≤ sStar) (h0 : P.coeff 0 = 0) (hgt : ∃ j, 2 ≤ j ∧ 1 < ‖P.coeff j‖) :
    univarFStar P H sStar =
      ⋃ r₀ ∈ univarClusters P H sStar,
        (univarFStar P H sStar ∩
          padicBall p (r₀ : ℚ_[p]) ((p : ℝ) ^ (-((sStar - 1 : ℕ) : ℤ)))) := by
  ext z
  simp only [mem_iUnion, mem_inter_iff]
  constructor
  · intro hz
    have hz_ball := univarFStar_eq_biUnion_balls hs1 h0 hgt ▸ hz
    obtain ⟨r, hr, hzr⟩ := mem_iUnion₂.mp hz_ball
    rw [univarFStarReps_eq_image_clusters hs1] at hr
    obtain ⟨r₀, hr₀, hmem_img⟩ := Finset.mem_biUnion.mp hr
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hmem_img
    refine ⟨r₀, hr₀, hz, ?_⟩
    have h1 : ‖z - ((r₀ + p ^ (sStar - 1) * w : ℕ) : ℚ_[p])‖ ≤
        (p : ℝ) ^ (-((sStar - 1 : ℕ) : ℤ)) :=
      (mem_padicBall_iff.mp hzr).trans
        (zpow_le_zpow_right₀ (one_lt_p (p := p)).le (by omega))
    have h2 : ‖((r₀ + p ^ (sStar - 1) * w : ℕ) : ℚ_[p]) - (r₀ : ℚ_[p])‖ ≤
        (p : ℝ) ^ (-((sStar - 1 : ℕ) : ℤ)) := by
      push_cast
      rw [add_sub_cancel_left, norm_mul, norm_pow, Padic.norm_p, inv_pow,
        ← zpow_natCast, ← zpow_neg]
      exact mul_le_of_le_one_right (zpow_pos (p_pos (p := p)) _).le (norm_natCast_le_one w)
    rw [mem_padicBall_iff, show z - (r₀ : ℚ_[p]) =
      (z - ((r₀ + p ^ (sStar - 1) * w : ℕ) : ℚ_[p])) +
      (((r₀ + p ^ (sStar - 1) * w : ℕ) : ℚ_[p]) - (r₀ : ℚ_[p])) by ring]
    exact (Padic.nonarchimedean _ _).trans (max_le h1 h2)
  · rintro ⟨_, _, hz, _⟩; exact hz

private lemma measurableSet_univarFStar [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
    {P : ℚ_[p][X]} {H : ℝ} {sStar : ℕ}
    (hs1 : 1 ≤ sStar) (h0 : P.coeff 0 = 0) (hgt : ∃ j, 2 ≤ j ∧ 1 < ‖P.coeff j‖) :
    MeasurableSet (univarFStar P H sStar) := by
  rw [univarFStar_eq_biUnion_balls hs1 h0 hgt]
  exact Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_padicBall _ _

end Helpers

section MainResults

variable {p : ℕ} [Fact p.Prime]

/-- Theorem 1.2 (eqs. (3) and (4)):
for every degree `d`, every prime `p`, every `P ∈ ℚ_p[X]` of degree `≤ d`, and every `H > 0`,
`univarOscInt P H` equals a sum of `M ≤ d * (d - 1) / 2` mod-`p` exponential sums of degree `≤ d`
(with `M = 0` corresponding to `ε = 0` and `0 < M` corresponding to `ε = 1`) up to `O_d(H⁻¹)`,
and whenever `0 < M`, `p^{s-1} < H ≤ p^s` and there is `z_* ∈ ℤ_p` attaining `H_P(z_*) = |P'(z_*)|
= p^s`, `J_P(z_*) = |P''(z_*)/2|^{1/2} = p^{s - 1/2}`, and eq. (4). -/
theorem univarOscInt_refined (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
      (P : ℚ_[p][X]), P.natDegree ≤ d → ∀ H : ℝ, 0 < H →
        ∃ (M : ℕ) (s : ℕ) (c : Fin M → ℂ) (Q : Fin M → ℤ[X]),
          M ≤ d * (d - 1) / 2 ∧
          (∀ i, ‖c i‖ = 1 ∧ (Q i).natDegree ≤ d ∧ (Q i).coeff 0 = 0 ∧
            ∃ k, 1 ≤ k ∧ ¬ (p : ℤ) ∣ (Q i).coeff k) ∧
          (0 < M → 1 ≤ s ∧ (p : ℝ) ^ ((s : ℤ) - 1) < H ∧ H ≤ (p : ℝ) ^ (s : ℤ) ∧
            ∃ zStar ∈ padicIntSet p,
              univarH P zStar = (p : ℝ) ^ (s : ℤ) ∧
              ‖P.derivative.eval zStar‖ = (p : ℝ) ^ (s : ℤ) ∧
              univarJ P zStar = (p : ℝ) ^ ((s : ℝ) - 1 / 2) ∧
              ‖(P.hasseDeriv 2).eval zStar‖ = (p : ℝ) ^ (2 * (s : ℤ) - 1) ∧
              ∀ k, 1 ≤ k → ‖(P.hasseDeriv k).eval zStar‖ ≤
                (p : ℝ) ^ ((k : ℤ) * (s : ℤ) - ((k : ℤ) - 1))) ∧
          ‖univarOscInt P H -
            ∑ i : Fin M, c i * ((p : ℂ) ^ (-(s : ℤ)) * ∑ t ∈ Finset.range p,
              Complex.exp (2 * Real.pi * Complex.I *
                (((Q i).eval (t : ℤ) : ℤ) : ℂ) / (p : ℂ)))‖ ≤ C * H⁻¹ := by
  obtain ⟨C_mul, hC_mul_pos, hmul⟩ := univarOscInt_bound_mul_p d
  let C_red : ℝ := 2 * (d : ℝ) ^ 2 * sublevelConst d + ((d * (d + 1) / 2 : ℕ) : ℝ)
  let K : ℝ := ((d * (d - 1) / 2 : ℕ) : ℝ)
  let C : ℝ := max (max 1 (C_mul * (d : ℝ))) (C_red + K * K)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_of_le_left (le_max_left _ _))
  refine ⟨C, hC_pos, fun p _ _ _ P hdeg H hH ↦ ?_⟩
  by_cases hdp : d < p
  · by_cases hH1 : 1 < H
    · let P₀ : ℚ_[p][X] := P - Polynomial.C (P.coeff 0)
      have hP₀_deg : P₀.natDegree ≤ d :=
        (natDegree_sub_le P (Polynomial.C (P.coeff 0))).trans (by simp [hdeg])
      have hP₀_0 : P₀.coeff 0 = 0 := by simp [P₀]
      have hosc_eq : univarOscInt P H = padicAddChar p (P.coeff 0) * univarOscInt P₀ H :=
        univarOscInt_sub_C P H
      by_cases hgt : ∃ j, 2 ≤ j ∧ 1 < ‖P₀.coeff j‖
      · obtain ⟨sStar, hs1, hs_lt, hs_le⟩ := exists_nat_zpow_bracket_of_one_lt (p := p) hH1
        have hred := univar_oscInt_reduction_to_FStar P₀ hP₀_deg hdp hs1 hs_lt hs_le hP₀_0 hgt
        by_cases hCne : (univarClusters P₀ H sStar).Nonempty
        · classical
          let clusters := univarClusters P₀ H sStar
          let M := clusters.card
          have hM_le : M ≤ d * (d - 1) / 2 := card_univarClusters_le hP₀_deg hdp hs1 hP₀_0 hgt
          let e : Fin M ≃ {x // x ∈ clusters} := (Finset.equivFin clusters).symm
          have happrox : ∀ i : Fin M,
              ∃ (c₀ : ℂ) (Q_mod : ℤ[X]), ‖c₀‖ = 1 ∧ Q_mod.natDegree ≤ d ∧ Q_mod.coeff 0 = 0 ∧
                (∃ k, 1 ≤ k ∧ ¬ (p : ℤ) ∣ Q_mod.coeff k) ∧
                ‖∫ z in univarFStar P₀ H sStar ∩
                    padicBall p ((e i).1 : ℚ_[p]) ((p : ℝ) ^ (-((sStar - 1 : ℕ) : ℤ))),
                      padicAddChar p (P₀.eval z) ∂(TauCeti.localAddHaar ℚ_[p]) -
                  c₀ * ((p : ℂ) ^ (-(sStar : ℤ)) * ∑ t ∈ Finset.range p,
                    Complex.exp (2 * Real.pi * Complex.I *
                      ((Q_mod.eval (t : ℤ) : ℤ) : ℂ) / (p : ℂ)))‖ ≤
                  K * (p : ℝ) ^ (-(sStar : ℤ)) :=
            fun i ↦ univarFStar_cluster_approx hP₀_deg hdp hs1 hs_le hP₀_0 hgt (e i).2
          let c₀ : Fin M → ℂ := fun i ↦ (happrox i).choose
          let Q : Fin M → ℤ[X] := fun i ↦ (happrox i).choose_spec.choose
          let c : Fin M → ℂ := fun i ↦ padicAddChar p (P.coeff 0) * c₀ i
          have hspec : ∀ i : Fin M, ‖c₀ i‖ = 1 ∧ (Q i).natDegree ≤ d ∧ (Q i).coeff 0 = 0 ∧
              (∃ k, 1 ≤ k ∧ ¬ (p : ℤ) ∣ (Q i).coeff k) ∧
              ‖∫ z in univarFStar P₀ H sStar ∩
                  padicBall p ((e i).1 : ℚ_[p]) ((p : ℝ) ^ (-((sStar - 1 : ℕ) : ℤ))),
                    padicAddChar p (P₀.eval z) ∂(TauCeti.localAddHaar ℚ_[p]) -
                c₀ i * ((p : ℂ) ^ (-(sStar : ℤ)) * ∑ t ∈ Finset.range p,
                  Complex.exp (2 * Real.pi * Complex.I *
                    (((Q i).eval (t : ℤ) : ℤ) : ℂ) / (p : ℂ)))‖ ≤
                K * (p : ℝ) ^ (-(sStar : ℤ)) :=
            fun i ↦ (happrox i).choose_spec.choose_spec
          refine ⟨M, sStar, c, Q, hM_le, fun i ↦ ?_, fun _ ↦ ?_, ?_⟩
          · refine ⟨by simp [c, (hspec i).1], (hspec i).2.1, (hspec i).2.2.1, (hspec i).2.2.2.1⟩
          · obtain ⟨r₀, hr₀⟩ := hCne
            obtain ⟨_, w₀, _, hz₀⟩ := mem_univarClusters_iff.mp hr₀
            let zStar : ℚ_[p] := ((r₀ + p ^ (sStar - 1) * w₀ : ℕ) : ℚ_[p])
            obtain ⟨hd1, hd2, hHz, hJz⟩ := univarFStar_deriv_one_two hP₀_0 hgt hz₀
            have hhasse_eq : ∀ k, 1 ≤ k → P.hasseDeriv k = P₀.hasseDeriv k := fun k hk ↦ by
              dsimp [P₀]; rw [map_sub, Polynomial.hasseDeriv_C k _ hk, sub_zero]
            have hderiv_eq : P.derivative = P₀.derivative := by
              simpa [hasseDeriv_one] using hhasse_eq 1 le_rfl
            refine ⟨hs1, hs_lt, hs_le, zStar,
              (mem_univarDiagSet_iff.mp (mem_univarFStar_iff.mp hz₀).1).1,
              by rwa [← univarH_sub_C P (P.coeff 0)],
              by rwa [hderiv_eq], by rwa [← univarJ_sub_C P (P.coeff 0)],
              by rwa [hhasse_eq 2 (by omega)], fun k hk ↦ ?_⟩
            rw [hhasse_eq k hk]
            exact univarFStar_hasseDeriv_le hs1 hP₀_0 hgt hz₀ hk
          · have hint_all : IntegrableOn (fun z : ℚ_[p] ↦ padicAddChar p (P₀.eval z))
                (padicIntSet p) (TauCeti.localAddHaar ℚ_[p]) :=
              (continuous_padicAddChar.comp P₀.continuous).continuousOn.integrableOn_compact
                isCompact_padicIntSet
            have hdisj : Set.PairwiseDisjoint (clusters : Set ℕ) fun r₀ ↦
                univarFStar P₀ H sStar ∩
                  padicBall p (r₀ : ℚ_[p]) ((p : ℝ) ^ (-((sStar - 1 : ℕ) : ℤ))) := by
              intro a ha b hb hab
              have ha' := Finset.mem_range.mpr
                (mem_univarClusters_iff.mp (Finset.mem_coe.mp ha)).1
              have hb' := Finset.mem_range.mpr
                (mem_univarClusters_iff.mp (Finset.mem_coe.mp hb)).1
              exact (pairwiseDisjoint_padicBall_range (p := p) (sStar - 1) ha' hb' hab).mono
                inter_subset_right inter_subset_right
            have hpart : ∫ z in univarFStar P₀ H sStar,
                  padicAddChar p (P₀.eval z) ∂(TauCeti.localAddHaar ℚ_[p]) =
                ∑ i : Fin M, ∫ z in univarFStar P₀ H sStar ∩
                    padicBall p ((e i).1 : ℚ_[p]) ((p : ℝ) ^ (-((sStar - 1 : ℕ) : ℤ))),
                  padicAddChar p (P₀.eval z) ∂(TauCeti.localAddHaar ℚ_[p]) := by
              conv_lhs => rw [univarFStar_eq_biUnion_clusters hs1 hP₀_0 hgt]
              rw [MeasureTheory.integral_biUnion_finset clusters
                (fun r₀ _ ↦ (measurableSet_univarFStar hs1 hP₀_0 hgt).inter
                  (measurableSet_padicBall _ _)) hdisj
                (fun r₀ _ ↦ hint_all.mono_set fun z hz ↦
                  (mem_univarDiagSet_iff.mp (mem_univarFStar_iff.mp hz.1).1).1)]
              rw [← Finset.sum_attach clusters]
              exact (Fintype.sum_equiv e.symm _ _ fun x ↦ by simp [e])
            have hsum_approx : ‖∫ z in univarFStar P₀ H sStar,
                  padicAddChar p (P₀.eval z) ∂(TauCeti.localAddHaar ℚ_[p]) -
                ∑ i : Fin M, c₀ i * ((p : ℂ) ^ (-(sStar : ℤ)) * ∑ t ∈ Finset.range p,
                  Complex.exp (2 * Real.pi * Complex.I *
                    (((Q i).eval (t : ℤ) : ℤ) : ℂ) / (p : ℂ)))‖ ≤ K * K * H⁻¹ := by
              rw [hpart, ← Finset.sum_sub_distrib]
              refine (norm_sum_le _ _).trans ?_
              have hinv : (p : ℝ) ^ (-(sStar : ℤ)) ≤ H⁻¹ := by
                rw [zpow_neg, zpow_natCast]
                exact inv_anti₀ hH (by simpa [zpow_natCast] using hs_le)
              calc ∑ i : Fin M, _
                  ≤ ∑ _i : Fin M, K * (p : ℝ) ^ (-(sStar : ℤ)) :=
                    Finset.sum_le_sum fun i _ ↦ (hspec i).2.2.2.2
                _ = (M : ℝ) * (K * (p : ℝ) ^ (-(sStar : ℤ))) := by
                    simp [Finset.sum_const, nsmul_eq_mul]
                _ ≤ K * (K * H⁻¹) := mul_le_mul (by dsimp [K]; exact_mod_cast hM_le)
                    (mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg _))
                    (mul_nonneg (Nat.cast_nonneg _) (zpow_pos (p_pos (p := p)) _).le)
                    (Nat.cast_nonneg _)
                _ = K * K * H⁻¹ := by ring
            have hfactor : univarOscInt P H -
                ∑ i : Fin M, c i * ((p : ℂ) ^ (-(sStar : ℤ)) * ∑ t ∈ Finset.range p,
                  Complex.exp (2 * Real.pi * Complex.I *
                    (((Q i).eval (t : ℤ) : ℤ) : ℂ) / (p : ℂ))) =
                padicAddChar p (P.coeff 0) * (univarOscInt P₀ H -
                  ∑ i : Fin M, c₀ i * ((p : ℂ) ^ (-(sStar : ℤ)) * ∑ t ∈ Finset.range p,
                    Complex.exp (2 * Real.pi * Complex.I *
                      (((Q i).eval (t : ℤ) : ℤ) : ℂ) / (p : ℂ)))) := by
              rw [hosc_eq, mul_sub, Finset.mul_sum]
              congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp [c]; ring
            rw [hfactor, norm_mul, norm_padicAddChar, one_mul]
            calc ‖univarOscInt P₀ H - _‖
                = ‖(univarOscInt P₀ H - ∫ z in univarFStar P₀ H sStar,
                      padicAddChar p (P₀.eval z) ∂(TauCeti.localAddHaar ℚ_[p])) +
                    (∫ z in univarFStar P₀ H sStar,
                      padicAddChar p (P₀.eval z) ∂(TauCeti.localAddHaar ℚ_[p]) - _)‖ := by
                  rw [sub_add_sub_cancel]
              _ ≤ C_red * H⁻¹ + K * K * H⁻¹ :=
                  (norm_add_le _ _).trans (add_le_add hred hsum_approx)
              _ = (C_red + K * K) * H⁻¹ := by ring
              _ ≤ C * H⁻¹ := mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.mpr hH.le)
        · have hC_empty : univarClusters P₀ H sStar = ∅ :=
            Finset.not_nonempty_iff_eq_empty.mp hCne
          have hF_empty : univarFStar P₀ H sStar = ∅ := by
            rw [univarFStar_eq_biUnion_clusters hs1 hP₀_0 hgt, hC_empty]; simp
          rw [hF_empty, setIntegral_empty, sub_zero] at hred
          refine ⟨0, 0, Fin.elim0, Fin.elim0, Nat.zero_le _, fun i ↦ i.elim0,
            fun h ↦ absurd h (lt_irrefl 0), ?_⟩
          simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, hosc_eq, norm_mul,
            norm_padicAddChar, one_mul]
          exact hred.trans (mul_le_mul_of_nonneg_right
            ((le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))).trans
              (le_max_right _ _)) (inv_nonneg.mpr hH.le))
      · push Not at hgt
        refine ⟨0, 0, Fin.elim0, Fin.elim0, Nat.zero_le _, fun i ↦ i.elim0,
          fun h ↦ absurd h (lt_irrefl 0), ?_⟩
        simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, hosc_eq,
          univarOscInt_eq_zero_of_high_coeff_le_one hgt hH1, mul_zero, norm_zero]
        exact mul_nonneg hC_pos.le (inv_nonneg.mpr hH.le)
    · push Not at hH1
      refine ⟨0, 0, Fin.elim0, Fin.elim0, Nat.zero_le _, fun i ↦ i.elim0,
        fun h ↦ absurd h (lt_irrefl 0), ?_⟩
      simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
      have h1_le : (1 : ℝ) ≤ H⁻¹ := (one_le_inv₀ hH).mpr hH1
      exact (norm_univarOscInt_le_one P H).trans
        (h1_le.trans (le_mul_of_one_le_left (inv_nonneg.mpr hH.le)
          (le_max_of_le_left (le_max_left _ _))))
  · push Not at hdp
    refine ⟨0, 0, Fin.elim0, Fin.elim0, Nat.zero_le _, fun i ↦ i.elim0,
      fun h ↦ absurd h (lt_irrefl 0), ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
    have h1 := hmul p P hdeg H hH
    have hpd : (p : ℝ) ≤ d := by exact_mod_cast hdp
    calc ‖univarOscInt P H‖
        ≤ C_mul * (p : ℝ) * H⁻¹ := h1
      _ ≤ (C_mul * (d : ℝ)) * H⁻¹ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpd hC_mul_pos.le) (inv_nonneg.mpr hH.le)
      _ ≤ C * H⁻¹ := mul_le_mul_of_nonneg_right
          (le_max_of_le_left (le_max_right _ _)) (inv_nonneg.mpr hH.le)

/-- Theorem 1.2 (eq. (5)): for `p > d`, `P.natDegree ≤ d`, and `H > 0`,
`‖univarOscInt P H‖ ≤ C_d * (√p * H⁻¹)`, `‖univarOscInt P H‖ ≤ C_d * (max 1 J_P)⁻¹`, and
whenever `0 < J_P`, `‖univarOscInt P H‖ ≤ C_d * min (√p * H⁻¹) J_P⁻¹`. -/
theorem univarOscInt_bound (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
      (P : ℚ_[p][X]), P.natDegree ≤ d → d < p → ∀ H : ℝ, 0 < H →
        ‖univarOscInt P H‖ ≤ C * (Real.sqrt p * H⁻¹) ∧
        ‖univarOscInt P H‖ ≤ C * (max 1 (univarJInf P))⁻¹ ∧
        (0 < univarJInf P →
          ‖univarOscInt P H‖ ≤ C * min (Real.sqrt p * H⁻¹) (univarJInf P)⁻¹) := by
  obtain ⟨C₁, hC₁_pos, href⟩ := univarOscInt_refined d
  let C : ℝ := max 1 (C₁ + ((d * (d - 1) / 2 : ℕ) : ℝ) * (2 * (d : ℝ) ^ 2))
  have hC_ge1 : 1 ≤ C := le_max_left _ _
  have hC_ge : C₁ + ((d * (d - 1) / 2 : ℕ) : ℝ) * (2 * (d : ℝ) ^ 2) ≤ C := le_max_right _ _
  refine ⟨C, zero_lt_one.trans_le hC_ge1, fun p _ _ _ P hdeg hdp H hH ↦ ?_⟩
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt p :=
    Real.one_le_sqrt.mpr (one_lt_p (p := p)).le
  let H' : ℝ := max H (univarHInf P)
  have hH'_pos : 0 < H' := lt_of_lt_of_le hH (le_max_left _ _)
  have hosc_eq : univarOscInt P H = univarOscInt P H' := by
    rw [univarOscInt_def, univarOscInt_def,
      show {z ∈ padicIntSet p | H ≤ univarH P z} = {z ∈ padicIntSet p | H' ≤ univarH P z} by
        ext z; simp only [mem_ofPred, H', max_le_iff]
        exact ⟨fun ⟨hz, hHz⟩ ↦ ⟨hz, hHz, univarHInf_le hz⟩, fun ⟨hz, hHz, _⟩ ↦ ⟨hz, hHz⟩⟩]
  obtain ⟨M, s, c, Q, hM_le, hQ_spec, hM_pos, herr⟩ := href p P hdeg H' hH'_pos
  have hsum_norm : ∀ (hM : 0 < M),
      ‖∑ i : Fin M, c i * ((p : ℂ) ^ (-(s : ℤ)) * ∑ t ∈ Finset.range p,
        Complex.exp (2 * Real.pi * Complex.I *
          (((Q i).eval (t : ℤ) : ℤ) : ℂ) / (p : ℂ)))‖ ≤
      ((d * (d - 1) / 2 : ℕ) : ℝ) * (2 * (d : ℝ) ^ 2) *
        ((p : ℝ) ^ (-(s : ℤ)) * Real.sqrt p) := by
    intro _
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ i : Fin M,
        ‖c i * ((p : ℂ) ^ (-(s : ℤ)) * ∑ t ∈ Finset.range p,
          Complex.exp (2 * Real.pi * Complex.I *
            (((Q i).eval (t : ℤ) : ℤ) : ℂ) / (p : ℂ)))‖ ≤
        (2 * (d : ℝ) ^ 2) * ((p : ℝ) ^ (-(s : ℤ)) * Real.sqrt p) := fun i ↦ by
      rw [norm_mul, (hQ_spec i).1, one_mul, norm_mul,
        show ‖(p : ℂ) ^ (-(s : ℤ))‖ = (p : ℝ) ^ (-(s : ℤ)) by
          rw [norm_zpow, Complex.norm_natCast]]
      have hweil := norm_sum_exp_intPoly_mod_prime_le (hQ_spec i).2.1 (hQ_spec i).2.2.2
      exact (mul_le_mul_of_nonneg_left hweil (zpow_pos (p_pos (p := p)) _).le).trans_eq (by ring)
    calc ∑ i : Fin M, _
        ≤ ∑ _i : Fin M, (2 * (d : ℝ) ^ 2) * ((p : ℝ) ^ (-(s : ℤ)) * Real.sqrt p) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (M : ℝ) * ((2 * (d : ℝ) ^ 2) * ((p : ℝ) ^ (-(s : ℤ)) * Real.sqrt p)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((d * (d - 1) / 2 : ℕ) : ℝ) * ((2 * (d : ℝ) ^ 2) *
            ((p : ℝ) ^ (-(s : ℤ)) * Real.sqrt p)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hM_le) (by positivity)
      _ = ((d * (d - 1) / 2 : ℕ) : ℝ) * (2 * (d : ℝ) ^ 2) *
            ((p : ℝ) ^ (-(s : ℤ)) * Real.sqrt p) := by ring
  have hbd_H : ‖univarOscInt P H‖ ≤ C * (Real.sqrt p * H⁻¹) := by
    rw [hosc_eq]
    have hinv_le : H'⁻¹ ≤ Real.sqrt p * H⁻¹ :=
      (inv_anti₀ hH (le_max_left _ _)).trans
        (le_mul_of_one_le_left (inv_nonneg.mpr hH.le) hsqrt_ge1)
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at herr
      exact herr.trans ((mul_le_mul_of_nonneg_left hinv_le hC₁_pos.le).trans
        (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right (by positivity)).trans hC_ge)
          (by positivity)))
    · obtain ⟨_, _, hs_le, _⟩ := hM_pos hM
      have hps_le : (p : ℝ) ^ (-(s : ℤ)) * Real.sqrt p ≤ Real.sqrt p * H⁻¹ := by
        rw [mul_comm _ (Real.sqrt p)]
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg p)
        rw [zpow_neg, zpow_natCast]
        exact (inv_anti₀ hH'_pos (by simpa [zpow_natCast] using hs_le)).trans
          (inv_anti₀ hH (le_max_left _ _))
      calc ‖univarOscInt P H'‖
          ≤ ‖univarOscInt P H' - _‖ + ‖∑ i : Fin M, _‖ := norm_le_norm_sub_add _ _
        _ ≤ C₁ * H'⁻¹ + ((d * (d - 1) / 2 : ℕ) : ℝ) * (2 * (d : ℝ) ^ 2) *
              ((p : ℝ) ^ (-(s : ℤ)) * Real.sqrt p) := add_le_add herr (hsum_norm hM)
        _ ≤ C₁ * (Real.sqrt p * H⁻¹) + ((d * (d - 1) / 2 : ℕ) : ℝ) * (2 * (d : ℝ) ^ 2) *
              (Real.sqrt p * H⁻¹) := add_le_add (mul_le_mul_of_nonneg_left hinv_le hC₁_pos.le)
              (mul_le_mul_of_nonneg_left hps_le (by positivity))
        _ = (C₁ + ((d * (d - 1) / 2 : ℕ) : ℝ) * (2 * (d : ℝ) ^ 2)) * (Real.sqrt p * H⁻¹) := by ring
        _ ≤ C * (Real.sqrt p * H⁻¹) := mul_le_mul_of_nonneg_right hC_ge (by positivity)
  have hbd_J : 0 < univarJInf P → ‖univarOscInt P H‖ ≤ C * (univarJInf P)⁻¹ := by
    intro hJpos
    rw [hosc_eq]
    have hJH' : univarJInf P ≤ H' := (univarJInf_le_univarHInf P).trans (le_max_right _ _)
    have hinv_le : H'⁻¹ ≤ (univarJInf P)⁻¹ := inv_anti₀ hJpos hJH'
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at herr
      exact herr.trans ((mul_le_mul_of_nonneg_left hinv_le hC₁_pos.le).trans
        (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right (by positivity)).trans hC_ge)
          (inv_nonneg.mpr hJpos.le)))
    · obtain ⟨_, _, _, zStar, hz_int, _, _, hJz, _, _⟩ := hM_pos hM
      have hps_le : (p : ℝ) ^ (-(s : ℤ)) * Real.sqrt p ≤ (univarJInf P)⁻¹ := by
        have hJ_le : univarJInf P ≤ (p : ℝ) ^ ((s : ℝ) - 1 / 2) :=
          hJz ▸ univarJInf_le hz_int
        have heq : (p : ℝ) ^ (-(s : ℤ)) * Real.sqrt p = ((p : ℝ) ^ ((s : ℝ) - 1 / 2))⁻¹ := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_add (p_pos (p := p)),
            ← Real.rpow_neg (p_pos (p := p)).le]
          congr 1; push_cast; ring
        rw [heq]; exact inv_anti₀ hJpos hJ_le
      calc ‖univarOscInt P H'‖
          ≤ ‖univarOscInt P H' - _‖ + ‖∑ i : Fin M, _‖ := norm_le_norm_sub_add _ _
        _ ≤ C₁ * H'⁻¹ + ((d * (d - 1) / 2 : ℕ) : ℝ) * (2 * (d : ℝ) ^ 2) *
              ((p : ℝ) ^ (-(s : ℤ)) * Real.sqrt p) := add_le_add herr (hsum_norm hM)
        _ ≤ C₁ * (univarJInf P)⁻¹ + ((d * (d - 1) / 2 : ℕ) : ℝ) * (2 * (d : ℝ) ^ 2) *
              (univarJInf P)⁻¹ := add_le_add (mul_le_mul_of_nonneg_left hinv_le hC₁_pos.le)
              (mul_le_mul_of_nonneg_left hps_le (by positivity))
        _ = (C₁ + ((d * (d - 1) / 2 : ℕ) : ℝ) * (2 * (d : ℝ) ^ 2)) * (univarJInf P)⁻¹ := by ring
        _ ≤ C * (univarJInf P)⁻¹ := mul_le_mul_of_nonneg_right hC_ge (inv_nonneg.mpr hJpos.le)
  refine ⟨hbd_H, ?_, fun hJpos ↦ ?_⟩
  · by_cases hJ1 : univarJInf P ≤ 1
    · rw [max_eq_left hJ1, inv_one, mul_one]
      exact (norm_univarOscInt_le_one P H).trans hC_ge1
    · push Not at hJ1
      rw [max_eq_right hJ1.le]
      exact hbd_J (zero_lt_one.trans hJ1)
  · rw [mul_min_of_nonneg _ _ (zero_lt_one.trans_le hC_ge1).le]
    exact le_min hbd_H (hbd_J hJpos)

/-- Full-integral consequence of Theorem 1.2 (`main.tex` L628):
for `P.natDegree ≤ d < p`, `‖univarOscIntFull P‖ ≤ C_d * (max 1 J_P)⁻¹`. -/
theorem univarOscIntFull_bound_min_one (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
      (P : ℚ_[p][X]), P.natDegree ≤ d → d < p →
        ‖univarOscIntFull P‖ ≤ C * (max 1 (univarJInf P))⁻¹ := by
  obtain ⟨C, hC_pos, hbd⟩ := univarOscInt_bound d
  refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _), fun p _ _ _ P hdeg hdp ↦ ?_⟩
  by_cases hH : 0 < univarHInf P
  · rw [← univarOscInt_univarHInf]
    exact (hbd p P hdeg hdp (univarHInf P) hH).2.1.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.mpr (by positivity)))
  · have hH0 : univarHInf P = 0 := le_antisymm (not_lt.mp hH) (univarHInf_nonneg P)
    have hJ0 : univarJInf P = 0 :=
      le_antisymm ((univarJInf_le_univarHInf P).trans_eq hH0) (univarJInf_nonneg P)
    rw [hJ0, max_eq_left zero_le_one, inv_one, mul_one]
    exact (norm_univarOscIntFull_le_one P).trans (le_max_left _ _)

/-- Proposition 1.3 (eq. (6)): for `p > d ≥ 2` and
`2 ≤ P.natDegree ≤ d`, `‖univarOscIntFull P‖ ≤ C_d * phongSteinBound P`. -/
theorem univarOscIntFull_le_phongStein (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
      (P : ℚ_[p][X]), 2 ≤ P.natDegree → P.natDegree ≤ d → d < p →
        ‖univarOscIntFull P‖ ≤ C * phongSteinBound P := by
  obtain ⟨C₁, hC₁_pos, href⟩ := univarOscInt_refined d
  let C : ℝ := C₁ + ((d * (d - 1) / 2 : ℕ) : ℝ) * (2 * (d : ℝ) ^ 2)
  have hC_pos : 0 < C := lt_of_lt_of_le hC₁_pos (le_add_of_nonneg_right (by positivity))
  refine ⟨C, hC_pos, fun p _ _ _ P hdeg2 hdeg hdp ↦ ?_⟩
  have hHpos : 0 < univarHInf P := univarHInf_pos hdeg2
  have hstep1 : (univarHInf P)⁻¹ ≤ phongSteinBound P := inv_univarHInf_le_phongSteinBound P hdeg2
  rw [← univarOscInt_univarHInf]
  obtain ⟨M, s, c, Q, hM_le, hQ_spec, hM_pos, herr⟩ := href p P hdeg (univarHInf P) hHpos
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at herr
    exact herr.trans ((mul_le_mul_of_nonneg_left hstep1 hC₁_pos.le).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
        ((inv_pos.mpr hHpos).le.trans hstep1)))
  · obtain ⟨_, _, _, zStar, _, _, hd1, _, hd2, hhk⟩ := hM_pos hM
    have hstep2 : (p : ℝ) ^ (-(s : ℝ) + 1 / 2) ≤ phongSteinBound P :=
      zpow_neg_add_half_le_phongSteinBound P hdeg2 (hdeg.trans_lt hdp) zStar (s : ℤ) hd1 hd2
        fun k hk1 _ ↦ hhk k hk1
    have hsum_le : ‖∑ i : Fin M, c i * ((p : ℂ) ^ (-(s : ℤ)) * ∑ t ∈ Finset.range p,
          Complex.exp (2 * Real.pi * Complex.I *
            (((Q i).eval (t : ℤ) : ℤ) : ℂ) / (p : ℂ)))‖ ≤
        ((d * (d - 1) / 2 : ℕ) : ℝ) * (2 * (d : ℝ) ^ 2) * phongSteinBound P := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ i : Fin M,
          ‖c i * ((p : ℂ) ^ (-(s : ℤ)) * ∑ t ∈ Finset.range p,
            Complex.exp (2 * Real.pi * Complex.I *
              (((Q i).eval (t : ℤ) : ℤ) : ℂ) / (p : ℂ)))‖ ≤
          (2 * (d : ℝ) ^ 2) * phongSteinBound P := fun i ↦ by
        rw [norm_mul, (hQ_spec i).1, one_mul, norm_mul,
          show ‖(p : ℂ) ^ (-(s : ℤ))‖ = (p : ℝ) ^ (-(s : ℤ)) by
            rw [norm_zpow, Complex.norm_natCast]]
        have hweil := norm_sum_exp_intPoly_mod_prime_le (hQ_spec i).2.1 (hQ_spec i).2.2.2
        have hpow_eq : (p : ℝ) ^ (-(s : ℤ)) * Real.sqrt p = (p : ℝ) ^ (-(s : ℝ) + 1 / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_add (p_pos (p := p))]
          congr 1; push_cast; ring
        calc (p : ℝ) ^ (-(s : ℤ)) * ‖∑ t ∈ Finset.range p, _‖
            ≤ (p : ℝ) ^ (-(s : ℤ)) * (2 * (d : ℝ) ^ 2 * Real.sqrt p) :=
              mul_le_mul_of_nonneg_left hweil (zpow_pos (p_pos (p := p)) _).le
          _ = (2 * (d : ℝ) ^ 2) * ((p : ℝ) ^ (-(s : ℤ)) * Real.sqrt p) := by ring
          _ = (2 * (d : ℝ) ^ 2) * (p : ℝ) ^ (-(s : ℝ) + 1 / 2) := by rw [hpow_eq]
          _ ≤ (2 * (d : ℝ) ^ 2) * phongSteinBound P :=
              mul_le_mul_of_nonneg_left hstep2 (by positivity)
      calc ∑ i : Fin M, _
          ≤ ∑ _i : Fin M, (2 * (d : ℝ) ^ 2) * phongSteinBound P :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (M : ℝ) * ((2 * (d : ℝ) ^ 2) * phongSteinBound P) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((d * (d - 1) / 2 : ℕ) : ℝ) * ((2 * (d : ℝ) ^ 2) * phongSteinBound P) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hM_le)
              (mul_nonneg (by positivity) ((inv_pos.mpr hHpos).le.trans hstep1))
        _ = ((d * (d - 1) / 2 : ℕ) : ℝ) * (2 * (d : ℝ) ^ 2) * phongSteinBound P := by ring
    calc ‖univarOscInt P (univarHInf P)‖
        ≤ ‖univarOscInt P (univarHInf P) - _‖ + ‖∑ i : Fin M, _‖ := norm_le_norm_sub_add _ _
      _ ≤ C₁ * (univarHInf P)⁻¹ + ((d * (d - 1) / 2 : ℕ) : ℝ) * (2 * (d : ℝ) ^ 2) *
            phongSteinBound P := add_le_add herr hsum_le
      _ ≤ C₁ * phongSteinBound P + ((d * (d - 1) / 2 : ℕ) : ℝ) * (2 * (d : ℝ) ^ 2) *
            phongSteinBound P :=
          add_le_add (mul_le_mul_of_nonneg_left hstep1 hC₁_pos.le) le_rfl
      _ = C * phongSteinBound P := by ring

/-- Corollary 1.4 (eq. (7)): for `p > d ≥ 2`, `m : ℕ`, and
`f : ℤ[X]` with `2 ≤ f.natDegree ≤ d`, the Loxton-Vaughan exponential sum estimate holds. -/
theorem completeExpSum_le_loxtonVaughan (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (f : ℤ[X])
      (hf2 : 2 ≤ f.natDegree), f.natDegree ≤ d → d < p →
        ‖completeExpSum p m f‖ ≤ C *
          (derivRootsFinset (f.map (Int.castRingHom ℚ_[p]))).sup'
            (nonempty_derivRootsFinset
              (by rwa [natDegree_map_eq_of_injective Int.cast_injective]))
            fun ξ ↦ ((p : ℝ) ^ (-(m : ℤ)) /
              ‖(f.derivative.leadingCoeff : PadicAlgCl p) *
                ∏ η ∈ derivRootsFinset (f.map (Int.castRingHom ℚ_[p])) \ {ξ},
                  (ξ - η) ^ derivRootMult (f.map (Int.castRingHom ℚ_[p])) η‖) ^
              (((derivRootMult (f.map (Int.castRingHom ℚ_[p])) ξ + 1 : ℕ) : ℝ)⁻¹) := by
  obtain ⟨C, hC_pos, hps⟩ := univarOscIntFull_le_phongStein d
  refine ⟨C, hC_pos, fun p _ m f hf2 hfd hdp ↦ ?_⟩
  let _ : MeasurableSpace ℚ_[p] := borel ℚ_[p]
  have _ : BorelSpace ℚ_[p] := ⟨rfl⟩
  let c : ℚ_[p] := (p : ℚ_[p]) ^ (-(m : ℤ))
  have hc : c ≠ 0 := zpow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hdeg_eq : (c • f.map (Int.castRingHom ℚ_[p])).natDegree = f.natDegree := by
    rw [smul_eq_C_mul, natDegree_C_mul hc, natDegree_map_eq_of_injective Int.cast_injective]
  rw [completeExpSum_eq_univarOscIntFull]
  exact (hps p _ (hdeg_eq ▸ hf2) (hdeg_eq ▸ hfd) hdp).trans
    (mul_le_mul_of_nonneg_left (phongSteinBound_zpow_neg_smul_le_loxtonVaughan f hf2 m) hC_pos.le)

end MainResults

end Papers.arxiv_2012_08211

end
