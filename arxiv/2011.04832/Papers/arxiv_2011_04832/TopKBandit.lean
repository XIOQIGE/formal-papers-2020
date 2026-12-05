module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Govinda M. Kamath, Tavor Z. Baharav, Ilan
   Shomorony, "Adaptive Learning of Rank-One Models for Efficient Pairwise Sequence Alignment",
   arXiv:2011.04832 (v1), https://arxiv.org/abs/2011.04832. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_04832.TopKSetup
public import Papers.arxiv_2011_04832.Defs

import Papers.arxiv_2011_04832.SpectralConfidence
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Probability.Independence.Basic

/-!
# Adaptive Top-k Spectral Bandit Theorem (`arXiv:2011.04832v1`)

Formalization of the Appendix E round-elimination, total-elimination, and clean-up probability
lemmas (Lemmas 6–8), Theorem 2 (Eq. (15)), and the adaptive sample complexity bound (Eq. (16))
for Algorithm 2, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* Section 4.1 (`adaptivity.tex:95-112`, Theorem 2, Eqs. (15)–(16))
* Appendix E (`app_spectral.tex:376-475`, Lemmas 6–8: elimination and clean-up lemmas)
* `README.md` (`## Formalization Notes`): `log n` and discrete rank-index repairs to Lemmas 6–7
-/

public section

noncomputable section

namespace Papers.arxiv_2011_04832

open Finset MeasureTheory ProbabilityTheory Set
open scoped Real

/-! ### 4. Appendix E Lemmas (Lemmas 6–8) and Theorem 2 -/

private lemma filter_image_orderEmb {n s : ℕ} {S A : Finset (Fin n)} (hS : S.card = s)
    (hAS : A ⊆ S) :
    (Finset.univ.filter fun a : Fin s ↦ S.orderEmbOfFin hS a ∈ A).image
      (S.orderEmbOfFin hS) = A := by
  ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨by rintro ⟨_, ha, rfl⟩; exact ha, fun hx ↦ ?_⟩
  let a := (S.orderIsoOfFin hS).symm ⟨x, hAS hx⟩
  have ha : S.orderEmbOfFin hS a = x :=
    congrArg Subtype.val ((S.orderIsoOfFin hS).apply_symm_apply ⟨x, hAS hx⟩)
  exact ⟨a, ha ▸ hx, ha⟩

private lemma filter_orderEmb_card {n s : ℕ} {S A : Finset (Fin n)} (hS : S.card = s)
    (hAS : A ⊆ S) :
    (Finset.univ.filter fun a : Fin s ↦ S.orderEmbOfFin hS a ∈ A).card = A.card := by
  rw [← Finset.card_image_of_injective _ (S.orderEmbOfFin hS).injective,
    filter_image_orderEmb hS hAS]

private lemma setup_params_of_hkT {n T k : ℕ} (hk0 : 1 ≤ k) (hT_ub : (T : ℝ) ≤ (n : ℝ) ^ 2)
    (hkT : 2 * (k : ℝ) < Real.sqrt T) :
    3 ≤ n ∧ 1 ≤ T ∧ (1 : ℝ) < Real.log (n : ℝ) ∧ 0 < Real.sqrt T := by
  have h2 : (2 : ℝ) < Real.sqrt T := by nlinarith [(by exact_mod_cast hk0 : (1 : ℝ) ≤ k)]
  have hn3 : 3 ≤ n := Nat.lt_of_lt_of_le (by
    exact_mod_cast h2.trans_le (Real.sqrt_le_iff.mpr ⟨by positivity, hT_ub⟩)) le_rfl
  exact ⟨hn3, by exact_mod_cast (by nlinarith [Real.sq_sqrt (Nat.cast_nonneg T)] : (1 : ℝ) ≤ T),
    (by linarith [Real.log_three_gt_d9] : (1 : ℝ) < Real.log 3).trans_le
      (Real.log_le_log (by norm_num) (by exact_mod_cast hn3)), by positivity⟩

private lemma constC5_le_inv {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) : constC5 c ≤ 1 / 27648 := by
  rw [constC5_def]; have := (constC1_le_constC4 c).trans_eq (constC4_eq_of_le_one hc0.le hc1.le)
  linarith [pow_le_one₀ (n := 6) hc0.le hc1.le]

private lemma log_lt_of_mul_exp_lt_one {a L : ℝ} (ha : 0 < a) (h : a * Real.exp (-L) < 1) :
    Real.log a < L := by
  have h2 := Real.log_lt_log (Real.exp_pos _) (by
    rw [inv_eq_one_div, lt_div_iff₀ ha, mul_comm]; exact h : Real.exp (-L) < a⁻¹)
  rwa [Real.log_exp, Real.log_inv, neg_lt_neg_iff] at h2

private lemma lt_exp_arg_of_pow2_le {a L : ℝ} {d : ℕ} (hd : 1 ≤ d)
    (h2 : (2 : ℝ) ^ d ≤ a) (h : a * Real.exp (-L) < 1) : (d : ℝ) * (69 / 100) < L := by
  have h1 : (d : ℝ) * (69 / 100) < (d : ℝ) * Real.log 2 :=
    mul_lt_mul_of_pos_left (by linarith [Real.log_two_gt_d9]) (by exact_mod_cast hd)
  rw [← Real.log_pow] at h1
  exact h1.trans ((Real.log_le_log (by positivity) h2).trans_lt
    (log_lt_of_mul_exp_lt_one (lt_of_lt_of_le (by positivity) h2) h))

private lemma exp_le_inv_one_sub {x : ℝ} (hx : x < 1) : Real.exp x ≤ (1 - x)⁻¹ := by
  have h := Real.add_one_le_exp (-x); rw [Real.exp_neg, inv_eq_one_div,
    le_div_iff₀ (Real.exp_pos _)] at h; rw [inv_eq_one_div, le_div_iff₀ (by linarith)]; linarith

private lemma nat_div_ge_sub_one (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / b - 1 < ((a / b : ℕ) : ℝ) := by
  have h : (a : ℝ) < (((a / b : ℕ) : ℝ) + 1) * b := by
    exact_mod_cast (by simpa [add_mul] using Nat.lt_div_mul_add hb (a := a))
  linarith [(div_lt_iff₀ (by exact_mod_cast hb : (0 : ℝ) < b)).mpr h]

private lemma banditRounds_lt_add_one {n T : ℕ} (hT0 : 0 < Real.sqrt T)
    (hT : (T : ℝ) ≤ (n : ℝ) ^ 2) :
    (banditRounds n T : ℝ) < Real.log ((n : ℝ) / Real.sqrt T) / Real.log 2 + 1 := by
  rw [banditRounds_def]
  exact Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg ((one_le_div hT0).mpr
    (Real.sqrt_le_iff.mpr ⟨by positivity, hT⟩))) (Real.log_pos one_lt_two).le)

private lemma banditRounds_mul_log2_lt {n T k : ℕ} (hk : 1 ≤ k)
    (hT : (T : ℝ) ≤ (n : ℝ) ^ 2) (hkT : 2 * (k : ℝ) < Real.sqrt T) :
    (banditRounds n T : ℝ) * Real.log 2 < Real.log ((n : ℝ) / k) := by
  have hsqrt : 0 < Real.sqrt T := by nlinarith [(by exact_mod_cast hk : (1 : ℝ) ≤ k)]
  have hlog2 := Real.log_pos one_lt_two
  have hn_ge : Real.sqrt T ≤ n := Real.sqrt_le_iff.mpr ⟨by positivity, hT⟩
  have hmul : (banditRounds n T : ℝ) * Real.log 2 < Real.log (2 * (n : ℝ) / Real.sqrt T) := by
    have := mul_lt_mul_of_pos_right (banditRounds_lt_add_one hsqrt hT) hlog2
    rw [add_mul, one_mul, div_mul_cancel₀ _ hlog2.ne',
      ← Real.log_mul (div_pos (hsqrt.trans_le hn_ge) hsqrt).ne' two_ne_zero] at this
    convert this using 2; ring
  exact hmul.trans_le (Real.log_le_log
    (div_pos (mul_pos zero_lt_two (hsqrt.trans_le hn_ge)) hsqrt)
    ((div_lt_div_iff₀ hsqrt (by positivity)).mpr (by nlinarith)).le)

private lemma banditRounds_le_log_of_large {n T : ℕ} (hn : 55 ≤ n)
    (hT_lb : (n : ℝ) * Real.log n ≤ T) (hT_ub : (T : ℝ) ≤ (n : ℝ) ^ 2) :
    (banditRounds n T : ℝ) ≤ Real.log n := by
  have hlog2 := Real.log_pos one_lt_two; have hn_pos : (0 : ℝ) < n := by positivity
  have h55 : (11 : ℝ) * Real.log 2 / 2 ≤ Real.log n := by
    rw [div_le_iff₀ zero_lt_two, mul_comm (Real.log n)]
    simpa [Real.log_pow] using Real.log_le_log (by positivity)
      (by exact_mod_cast (by nlinarith : 2 ^ 11 ≤ n ^ 2) : (2 : ℝ) ^ 11 ≤ (n : ℝ) ^ 2)
  have hlog_ge1 : (1 : ℝ) ≤ Real.log n := by linarith [Real.log_two_gt_d9]
  have hsqrt : 0 < Real.sqrt T := Real.sqrt_pos.mpr (by nlinarith)
  have hle_half : Real.log ((n : ℝ) / Real.sqrt T) ≤ Real.log n / 2 := by
    refine (Real.log_le_log (div_pos hn_pos hsqrt) (div_le_div_of_nonneg_left hn_pos.le
      (Real.sqrt_pos.mpr hn_pos) (Real.sqrt_le_sqrt (by nlinarith)))).trans_eq ?_
    rw [Real.log_div hn_pos.ne' (Real.sqrt_pos.mpr hn_pos).ne', Real.sqrt_eq_rpow,
      Real.log_rpow hn_pos]; ring
  have hfin : (Real.log n / 2) / Real.log 2 + 1 ≤ Real.log n := by
    rw [div_add_one hlog2.ne', div_le_iff₀ hlog2]
    nlinarith [Real.log_two_gt_d9,
      show (0 : ℝ) < Real.log 2 - 1 / 2 by linarith [Real.log_two_gt_d9]]
  exact (banditRounds_lt_add_one hsqrt hT_ub).le.trans
    ((add_le_add_left (div_le_div_of_nonneg_right hle_half hlog2.le) 1).trans hfin)

private lemma round_elim_exponent_margin {n T k r : ℕ} {c C : ℝ} {u : Fin n → ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hC1 : C < 1) (hk0 : 1 ≤ k) (hkn : k < n)
    (hT_ub : (T : ℝ) ≤ (n : ℝ) ^ 2) (hkT : 2 * (k : ℝ) < Real.sqrt T)
    (hu : ∀ j : Fin n, u j ∈ Set.Icc c C) (hr : r < banditRounds n T) {i_r : ℕ}
    (hin : i_r ≤ n) (hs_lt : banditActiveSize n r < 4 * i_r) (hgap : 0 < armGap u k i_r)
    (hlt1 : 18 * (k : ℝ) * n * Real.exp (-constC5 c *
      (armGap u k i_r ^ 2 / i_r) * (T / Real.log n)) < 1) :
    1 ≤ banditRoundPulls n T r ∧
      (137 / 100 : ℝ) * (Real.log n / Real.log ((n : ℝ) / k)) *
        (constC5 c * (armGap u k i_r ^ 2 / i_r) * (T / Real.log n)) ≤
        (constC1 c / 4) * armGap u k i_r ^ 2 * (banditRoundPulls n T r : ℝ) := by
  obtain ⟨_, _, hlogn, _⟩ := setup_params_of_hkT hk0 hT_ub hkT
  have hlog_nk_pos : 0 < Real.log ((n : ℝ) / k) := (Real.log_pos one_lt_two).trans
    (Real.log_lt_log zero_lt_two ((lt_div_iff₀ (by positivity)).mpr
      (hkT.trans_le (Real.sqrt_le_iff.mpr ⟨by positivity, hT_ub⟩))))
  have hR_pos : 0 < banditRounds n T := lt_of_le_of_lt (Nat.zero_le r) hr
  have hi_pos : (0 : ℝ) < i_r := by exact_mod_cast (by omega : 0 < i_r)
  have hgap_lt1 := armGap_lt_one_gen hc0 hC1 hu hk0 hkn.le (by omega) hin
  let L : ℝ := constC5 c * (armGap u k i_r ^ 2 / i_r) * (T / Real.log n)
  rw [show -constC5 c * (armGap u k i_r ^ 2 / i_r) * (T / Real.log n) = -L from by
    dsimp [L]; ring] at hlt1
  have hL_gt : (3 : ℝ) < L := by
    linarith [lt_exp_arg_of_pow2_le (d := 5) (by decide)
      (by exact_mod_cast (show 2 ^ 5 ≤ 18 * k * n by nlinarith)) hlt1]
  have hT_div : (82944 : ℝ) < T / ((i_r : ℝ) * Real.log n) := by
    have : armGap u k i_r ^ 2 < 1 := by nlinarith
    have hcoeff : constC5 c * armGap u k i_r ^ 2 < 1 / 27648 := by
      nlinarith [constC5_le_inv hc0 hc1, constC5_pos hc0]
    have hmul := mul_lt_mul_of_pos_right hcoeff (by positivity : 0 < (T : ℝ) / (i_r * Real.log n))
    rw [show constC5 c * armGap u k i_r ^ 2 * (T / (i_r * Real.log n)) = L from by
      dsimp [L]; ring] at hmul; linarith
  have hR_lt := banditRounds_mul_log2_lt hk0 hT_ub hkT
  have hR_lt_n : (banditRounds n T : ℝ) < Real.log n / Real.log 2 :=
    (lt_div_iff₀ (Real.log_pos one_lt_two)).mpr (hR_lt.trans_le (Real.log_le_log (by positivity)
      (div_le_self (Nat.cast_nonneg n) (by exact_mod_cast hk0))))
  have hs_pos : 0 < banditActiveSize n r := banditActiveSize_pos (by omega) r
  have hratio_gt : (7185 : ℝ) < T / (2 * (banditActiveSize n r : ℝ) * banditRounds n T) := by
    have h1 := div_lt_div_of_pos_left (by positivity : (0 : ℝ) < T) (by positivity) (mul_lt_mul
      (mul_lt_mul_of_pos_left (by exact_mod_cast hs_lt) zero_lt_two) hR_lt_n.le
      (by exact_mod_cast hR_pos) (by positivity) :
      2 * (banditActiveSize n r : ℝ) * banditRounds n T <
        2 * (4 * i_r) * (Real.log n / Real.log 2))
    rw [show (T : ℝ) / (2 * (4 * (i_r : ℝ)) * (Real.log n / Real.log 2)) =
        (Real.log 2 / 8) * (T / ((i_r : ℝ) * Real.log n)) from by
      field_simp [hlogn.ne', hi_pos.ne', (Real.log_pos one_lt_two).ne']; ring] at h1
    nlinarith [mul_lt_mul_of_pos_left hT_div (by positivity : 0 < Real.log 2 / 8),
      Real.log_two_gt_d9]
  have ht_ge : (99 / 100 : ℝ) * ((T : ℝ) / (2 * (banditActiveSize n r : ℝ) * banditRounds n T)) ≤
      (banditRoundPulls n T r : ℝ) := by
    have := nat_div_ge_sub_one T (2 * banditActiveSize n r * banditRounds n T) (by positivity)
    rw [← banditRoundPulls_def] at this; push_cast at this; linarith
  refine ⟨by exact_mod_cast (by linarith : (1 : ℝ) ≤ (banditRoundPulls n T r : ℝ)), ?_⟩
  have h1 : Real.log 2 / (8 * (i_r : ℝ) * Real.log ((n : ℝ) / k)) * T ≤
      (T : ℝ) / (2 * (banditActiveSize n r : ℝ) * banditRounds n T) := by
    rw [mul_comm, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1a := mul_le_mul (mul_le_mul_of_nonneg_left
      (by exact_mod_cast hs_lt.le : (banditActiveSize n r : ℝ) ≤ 4 * i_r) zero_le_two)
      hR_lt.le (by positivity) (by positivity)
    nlinarith [(Nat.cast_nonneg T : (0 : ℝ) ≤ T)]
  have h2 : (137 / 100 : ℝ) * (Real.log n / Real.log ((n : ℝ) / k)) * L ≤ 16 * constC5 c *
      armGap u k i_r ^ 2 * ((99 / 100 : ℝ) * (Real.log 2 / (8 * (i_r : ℝ) *
        Real.log ((n : ℝ) / k)) * T)) := by
    rw [show (137 / 100 : ℝ) * (Real.log n / Real.log ((n : ℝ) / k)) * L = (137 / 100 : ℝ) *
        (constC5 c * armGap u k i_r ^ 2 * T / ((i_r : ℝ) * Real.log ((n : ℝ) / k))) from by
      dsimp [L]; field_simp [hlogn.ne', hlog_nk_pos.ne']]
    exact (mul_le_mul_of_nonneg_right
      (by linarith [Real.log_two_gt_d9] : (137 / 100 : ℝ) ≤ (198 / 100 : ℝ) * Real.log 2)
      (by have := (constC5_pos hc0).le; positivity)).trans_eq (by ring)
  rw [show constC1 c / 4 = 16 * constC5 c by rw [constC5_def]; ring]
  exact h2.trans (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h1 (by norm_num)).trans
    ht_ge) (by have := (constC5_pos hc0).le; positivity))

private lemma banditTopK_round_elim_det_aux {n T k s t_r : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c C : ℝ} {u : Fin n → ℝ} (v_r : Fin t_r → ℝ)
    (X_r : Ω → Matrix (Fin n) (Fin t_r) ℝ) (r : Fin (banditRounds n T))
    (hs_def : s = banditActiveSize n r.1) (ht_def : t_r = banditRoundPulls n T r.1)
    (hk0 : 1 ≤ k) (hkn : k < n) (hgap : 0 < armGap u k (k + 1))
    (hT_ub : (T : ℝ) ≤ (n : ℝ) ^ 2) (hkT : 2 * (k : ℝ) < Real.sqrt T)
    (hX : IsBoundedRankOneModel n t_r μ c C u v_r X_r)
    {S : Finset (Fin n)} (hS : S.card = s) (htop : topKSet u k ⊆ S) :
    let i_r := max (k + 1) (s / 4 + 1)
    μ.real {ω | ¬ (topKSet u k ⊆ (topKSet (spectralEstimate ‖WithLp.toLp 2 v_r‖
        (topKSubmatrixRows S hS (X_r ω))) ((s + 1) / 2)).image (S.orderEmbOfFin hS))} ≤
      18 * (k : ℝ) * n * Real.exp (-constC5 c * (armGap u k i_r ^ 2 / i_r) *
        (T / Real.log n)) := by
  intro i_r; have : IsProbabilityMeasure μ := hX.isRankOne.isProbabilityMeasure
  obtain ⟨_, hT_pos, _, _⟩ := setup_params_of_hkT hk0 hT_ub hkT
  have hs_ge_2k : 2 * k + 1 ≤ s := Nat.succ_le_of_lt (by exact_mod_cast
    (hs_def ▸ hkT.trans (sqrt_lt_banditActiveSize_of_lt (by omega) hT_pos r.2) : (2 * k : ℝ) < s))
  have hs_le_n : s ≤ n := hs_def ▸ banditActiveSize_le_self n r.1
  have hin : i_r ≤ n := (max_le (by omega) (by omega)).trans hs_le_n
  have hs_lt_4i : banditActiveSize n r.1 < 4 * i_r := by
    rw [← hs_def]; have := le_max_right (k + 1) (s / 4 + 1); omega
  have hgap_i := hgap.trans_le (armGap_mono_right u hk0 hkn.le (Nat.succ_pos k) (by omega) hin)
  by_cases htriv :
      1 ≤ 18 * (k : ℝ) * n * Real.exp (-constC5 c * (armGap u k i_r ^ 2 / i_r) * (T / Real.log n))
  · exact measureReal_le_one.trans htriv
  push Not at htriv
  let L : ℝ := constC5 c * (armGap u k i_r ^ 2 / i_r) * (T / Real.log n)
  have hL_neg : -L = -constC5 c * (armGap u k i_r ^ 2 / i_r) * (T / Real.log n) := by
    dsimp [L]; ring
  obtain ⟨ht_pos, hexp_main⟩ := round_elim_exponent_margin hX.c_pos hX.c_lt_one hX.C_lt_one
    hk0 hkn hT_ub hkT hX.u_mem r.2 hin hs_lt_4i hgap_i htriv
  rw [← hL_neg] at htriv; rw [← ht_def] at ht_pos
  have ht_le_s : t_r ≤ s := by
    have hlt := hs_def ▸ sqrt_lt_banditActiveSize_of_lt (by omega : 1 ≤ n) hT_pos r.2
    have : T < s ^ 2 := by
      exact_mod_cast (by nlinarith [Real.sq_sqrt (Nat.cast_nonneg T)] : (T : ℝ) < (s : ℝ) ^ 2)
    rw [ht_def, hs_def, banditRoundPulls_def, ← hs_def]
    exact Nat.div_le_of_le_mul (by nlinarith [Nat.succ_le_of_lt r.2])
  have hX_sub := topKSubmatrixRows_isBoundedRankOneModel (isBoundedRankOneModel_snap01 hX) S hS
  set emb := S.orderEmbOfFin hS; set u_S : Fin s → ℝ := fun a ↦ u (emb a)
  let topK_sub : Finset (Fin s) := Finset.univ.filter fun a ↦ emb a ∈ topKSet u k
  have htopK_sub_card : topK_sub.card = k := by
    rw [filter_orderEmb_card hS htop, topKSet_card, min_eq_left hkn.le]
  let uhat (ω : Ω) : Fin s → ℝ :=
    spectralEstimate ‖WithLp.toLp 2 v_r‖ (topKSubmatrixRows S hS (snap01 (X_r ω)))
  rw [measureReal_congr ((ae_eq_snap01 hX.isRankOne).mono fun ω hω ↦ by
    dsimp only [Set.mem_ofPred_eq]; rw [hω] : _ =ᵐ[μ]
    {ω | ¬ (topKSet u k ⊆ (topKSet (uhat ω) ((s + 1) / 2)).image emb)})]
  have hpair (a b : Fin s) (ha : armGap u k i_r ≤ u (emb b) - u (emb a)) :
      μ.real {ω | uhat ω b ≤ uhat ω a} ≤
        6 * (s : ℝ) * Real.exp (-(constC1 c / 4) * armGap u k i_r ^ 2 * t_r) := by
    have hε1 : armGap u k i_r / 2 < 1 := by
      linarith [(hX.u_mem (emb b)).2, (hX.u_mem (emb a)).1, hX.c_pos, hX.C_lt_one]
    have hsub : {ω | uhat ω b ≤ uhat ω a} ⊆ {ω | armGap u k i_r / 2 ≤ |uhat ω a - u (emb a)|} ∪
        {ω | armGap u k i_r / 2 ≤ |uhat ω b - u (emb b)|} := fun ω hω ↦ by
      by_contra hnot; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
      have := abs_sub_lt_iff.mp hnot.1; have := abs_sub_lt_iff.mp hnot.2
      change uhat ω b ≤ uhat ω a at hω; linarith
    have hbound x := final_confidence_le hX_sub (by omega : 2 ≤ s) ht_pos ht_le_s
      (by positivity) hε1 x
    have hexp_eq : -constC1 c * (t_r : ℝ) * (armGap u k i_r / 2) ^ 2 =
        -(constC1 c / 4) * armGap u k i_r ^ 2 * t_r := by ring
    rw [hexp_eq] at hbound
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((measureReal_union_le _ _).trans (by linarith [hbound a, hbound b]))
  have hstep_mem (ω : Ω) (hnot : ¬ (topKSet u k ⊆ (topKSet (uhat ω) ((s + 1) / 2)).image emb)) :
      ∃ b ∈ topK_sub, b ∉ topKSet (uhat ω) ((s + 1) / 2) := by
    obtain ⟨ℓ, hℓ_top, hℓ_not⟩ := Finset.not_subset.mp hnot
    let b := (S.orderIsoOfFin hS).symm ⟨ℓ, htop hℓ_top⟩
    have hb : emb b = ℓ :=
      congrArg Subtype.val ((S.orderIsoOfFin hS).apply_symm_apply ⟨ℓ, htop hℓ_top⟩)
    exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb ▸ hℓ_top⟩,
      fun h ↦ hℓ_not (hb ▸ Finset.mem_image_of_mem emb h)⟩
  have hle_of_notMem (ω : Ω) {a b : Fin s} (ha : a ∈ topKSet (uhat ω) ((s + 1) / 2))
      (hb : b ∉ topKSet (uhat ω) ((s + 1) / 2)) : uhat ω b ≤ uhat ω a := by
    rw [mem_topKSet_iff] at ha hb; push Not at hb
    simpa using sortedOrder_antitone (uhat ω)
      (Fin.le_def.mpr (ha.le.trans hb) : (sortedOrder (uhat ω)).symm a ≤ _)
  by_cases h4k : 4 * k ≤ s
  · set m := s / 4; have hi_eq : i_r = m + 1 := max_eq_right (by omega)
    have hexp_le : -(constC1 c / 4) * armGap u k i_r ^ 2 * t_r ≤ -L := by
      have hnk : (1 : ℝ) < (n : ℝ) / k := (one_lt_div (by positivity)).mpr
        (by linarith [Real.sqrt_le_iff.mpr ⟨by positivity, hT_ub⟩])
      have h1 : 1 ≤ Real.log n / Real.log ((n : ℝ) / k) := (one_le_div (Real.log_pos hnk)).mpr
        (Real.log_le_log (by positivity) (div_le_self (Nat.cast_nonneg n) (by exact_mod_cast hk0)))
      have hL_nn : 0 ≤ L := by have := (constC5_pos hX.c_pos).le; positivity
      rw [← ht_def] at hexp_main; nlinarith
    let topM_sub : Finset (Fin s) := topKSet u_S m
    let S'_sub : Finset (Fin s) := Finset.univ \ topM_sub
    have htopM_card : topM_sub.card = m := by rw [topKSet_card, min_eq_left (by omega)]
    have hS'_card : S'_sub.card = s - m := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin, htopM_card]
    have hgap_S' a (ha : a ∈ S'_sub) b (hb : b ∈ topK_sub) :
        armGap u k i_r ≤ u (emb b) - u (emb a) := by
      have ha_not : a ∉ topM_sub := (Finset.mem_sdiff.mp ha).2
      have hnot : ¬ ((insert a topM_sub).image (fun z ↦ ((sortedOrder u).symm (emb z)).1) ⊆
          Finset.range m) := fun hsub ↦ by
        have := (Finset.card_le_card hsub).trans_eq (Finset.card_range m)
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ emb.injective
          ((sortedOrder u).symm.injective (Fin.ext h))), Finset.card_insert_of_notMem ha_not,
          htopM_card] at this; omega
      obtain ⟨_, hy_im, hy_r⟩ := Finset.not_subset.mp hnot
      obtain ⟨z, hz_ins, rfl⟩ := Finset.mem_image.mp hy_im
      have huz : u (emb z) ≤ u (sortedOrder u ⟨m, by omega⟩) := by
        simpa using sortedOrder_antitone u (Fin.le_def.mpr
          (Nat.le_of_not_lt fun h ↦ hy_r (Finset.mem_range.mpr h)) : ⟨m, by omega⟩ ≤ _)
      have hu_az : u (emb a) ≤ u (emb z) := by
        rcases Finset.mem_insert.mp hz_ins with rfl | hzM; · exact le_rfl
        rw [mem_topKSet_iff] at hzM ha_not; push Not at ha_not
        simpa [u_S] using sortedOrder_antitone u_S
          (Fin.le_def.mpr (hzM.le.trans ha_not) : (sortedOrder u_S).symm z ≤ _)
      have hub : u (sortedOrder u ⟨k - 1, by omega⟩) ≤ u (emb b) := by
        have hb' := (mem_topKSet_iff u k (emb b)).mp (Finset.mem_filter.mp hb).2
        simpa using sortedOrder_antitone u
          (Fin.le_def.mpr (Nat.le_sub_one_of_lt hb') : (sortedOrder u).symm (emb b) ≤ _)
      rw [hi_eq, armGap_apply u hk0 hkn.le (Nat.succ_pos m) (by omega)]; simp; linarith
    let E_a (a : Fin s) : Set Ω := {ω | ∃ b ∈ topK_sub, uhat ω b ≤ uhat ω a}
    have hE_meas (a : Fin s) : MeasurableSet (E_a a) := by
      rw [show E_a a = (fun ω ↦ topKBoolMat (X_r ω)) ⁻¹' {B |
          let uh := spectralEstimate ‖WithLp.toLp 2 v_r‖
            (topKSubmatrixRows S hS (topKMatOfBool B))
          ∃ b ∈ topK_sub, uh b ≤ uh a} from Set.ext fun ω ↦ by
        simp [E_a, uhat, topKMatOfBool_topKBoolMat]]
      exact (measurable_topKBoolMat.comp
        (Measurable.of_eval_matrix _ hX.isRankOne.measurable_entry)) MeasurableSet.of_discrete
    let N_fun (ω : Ω) : ℝ := ∑ a ∈ S'_sub, (E_a a).indicator (1 : Ω → ℝ) ω
    have hN_sub : {ω | ¬ (topKSet u k ⊆ (topKSet (uhat ω) ((s + 1) / 2)).image emb)} ⊆
        {ω | (S'_sub.card : ℝ) / 3 ≤ N_fun ω} := fun ω hω ↦ by
      obtain ⟨b₀, hb₀_top, hb₀_not⟩ := hstep_mem ω hω
      let W := topKSet (uhat ω) ((s + 1) / 2)
      have hW_card : W.card = (s + 1) / 2 := by rw [topKSet_card, min_eq_left (by omega)]
      have hW_sub := (Finset.card_le_card (show W ⊆ W ∩ S'_sub ∪ topM_sub from fun a ha ↦ by
        by_cases h : a ∈ topM_sub <;> simp_all [S'_sub])).trans (Finset.card_union_le _ _)
      have hcard_le := Finset.card_le_card (s := W ∩ S'_sub)
        (t := S'_sub.filter fun a ↦ ω ∈ E_a a) fun a ha ↦ Finset.mem_filter.mpr
          ⟨(Finset.mem_inter.mp ha).2, b₀, hb₀_top,
            hle_of_notMem ω (Finset.mem_inter.mp ha).1 hb₀_not⟩
      rw [Set.mem_ofPred_eq, show N_fun ω = ((S'_sub.filter fun a ↦ ω ∈ E_a a).card : ℝ) from by
        simp [N_fun, Set.indicator_apply], hS'_card, div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
      exact_mod_cast (by omega : s - m ≤ (S'_sub.filter fun a ↦ ω ∈ E_a a).card * 3)
    have hE_int (a : Fin s) : Integrable ((E_a a).indicator (1 : Ω → ℝ)) μ :=
      (integrable_const (1 : ℝ)).indicator (hE_meas a)
    have hMarkov := mul_meas_ge_le_integral_of_nonneg (.of_forall fun ω ↦ Finset.sum_nonneg
      fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
      (integrable_finsetSum S'_sub fun a _ ↦ hE_int a) ((S'_sub.card : ℝ) / 3)
    have hInt_bound : ∫ ω, N_fun ω ∂μ ≤ (S'_sub.card : ℝ) * k * (6 * (s : ℝ) * Real.exp (-L)) := by
      dsimp only [N_fun]
      rw [integral_finsetSum _ fun a _ ↦ hE_int a]
      refine (Finset.sum_le_sum (g := fun _ ↦ (k : ℝ) * (6 * (s : ℝ) * Real.exp (-L)))
        fun a ha ↦ ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]; ring)
      rw [integral_indicator_one (hE_meas a)]
      refine ((measureReal_mono (fun _ ⟨b, hb, h⟩ ↦ Set.mem_biUnion hb h :
          E_a a ⊆ ⋃ b ∈ topK_sub, {ω | uhat ω b ≤ uhat ω a}) (measure_ne_top _ _)).trans
        (measureReal_biUnion_finset_le _ _)).trans ((Finset.sum_le_sum fun b hb ↦
        (hpair a b (hgap_S' a ha b hb)).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity))).trans_eq
        (by rw [Finset.sum_const, htopK_sub_card, nsmul_eq_mul]))
    have hS'_pos : (S'_sub.card : ℝ) ≠ 0 := by rw [hS'_card]; exact_mod_cast (by omega : s - m ≠ 0)
    rw [mul_comm] at hMarkov
    refine ((measureReal_mono hN_sub (measure_ne_top _ _)).trans ((le_div_iff₀ (by positivity :
      (0 : ℝ) < (S'_sub.card : ℝ) / 3)).mpr (hMarkov.trans hInt_bound))).trans ?_
    rw [show (S'_sub.card : ℝ) * k * (6 * (s : ℝ) * Real.exp (-L)) / ((S'_sub.card : ℝ) / 3) =
        18 * (k : ℝ) * s * Real.exp (-L) from by field_simp [hS'_pos]; ring, ← hL_neg]
    gcongr
  · push Not at h4k; have hi_eq : i_r = k + 1 := max_eq_left (by omega)
    set nonTopK := Finset.univ \ topK_sub
    have hnonTopK_lt : nonTopK.card < 3 * k := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin, htopK_sub_card]
      omega
    have hunion : {ω | ¬ (topKSet u k ⊆ (topKSet (uhat ω) ((s + 1) / 2)).image emb)} ⊆
        ⋃ b ∈ topK_sub, ⋃ a ∈ nonTopK, {ω | uhat ω b ≤ uhat ω a} := fun ω hω ↦ by
      obtain ⟨b₀, hb₀_top, hb₀_not⟩ := hstep_mem ω hω
      have hnot_sub : ¬ (topKSet (uhat ω) ((s + 1) / 2) ⊆ topK_sub) := fun hsub ↦ by
        have : (s + 1) / 2 ≤ k := by
          simpa [topKSet_card, min_eq_left (by omega : (s + 1) / 2 ≤ s)] using
            (Finset.card_le_card hsub).trans_eq htopK_sub_card
        omega
      obtain ⟨a₀, ha₀_W, ha₀_not⟩ := Finset.not_subset.mp hnot_sub
      exact Set.mem_biUnion hb₀_top (Set.mem_biUnion
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha₀_not⟩) (hle_of_notMem ω ha₀_W hb₀_not))
    have hextra : Real.log k ≤
        ((137 / 100 : ℝ) * (Real.log n / Real.log ((n : ℝ) / k)) - 1) * L := by
      set a := Real.log k; set b := Real.log ((n : ℝ) / k)
      have ha_nn : 0 ≤ a := Real.log_nonneg (by exact_mod_cast hk0)
      have hb_pos : 0 < b := (Real.log_pos one_lt_two).trans (Real.log_lt_log zero_lt_two
        ((lt_div_iff₀ (by positivity)).mpr (hkT.trans_le (Real.sqrt_le_iff.mpr ⟨by positivity,
          hT_ub⟩))))
      have hln : Real.log n = a + b := by
        dsimp [a, b]; rw [Real.log_div (by positivity) (by positivity), add_sub_cancel]
      have hL_ge : 2 * a + b ≤ L := by
        rw [show 2 * a + b = Real.log ((k : ℝ) * n) from by
          rw [Real.log_mul (by positivity) (by positivity), hln]; ring]
        exact (Real.log_le_log (by positivity) (by exact_mod_cast
          (by nlinarith : k * n ≤ 18 * k * n))).trans
          (log_lt_of_mul_exp_lt_one (by positivity : (0 : ℝ) < 18 * k * n) htriv).le
      have hmul := mul_le_mul_of_nonneg_left hL_ge
        (by positivity : 0 ≤ 37 / 100 + 137 / 100 * (a / b))
      rw [show (137 / 100 : ℝ) * (Real.log n / b) - 1 = 37 / 100 + 137 / 100 * (a / b) from by
        rw [hln]; field_simp [hb_pos.ne']; ring]
      rw [show (37 / 100 + (137 / 100 : ℝ) * (a / b)) * (2 * a + b) =
        211 / 100 * a + 37 / 100 * b + 274 / 100 * (a ^ 2 / b) from by
        field_simp [hb_pos.ne']; ring] at hmul
      nlinarith [div_nonneg (sq_nonneg a) hb_pos.le]
    have hexp_split : Real.exp (-(constC1 c / 4) * armGap u k i_r ^ 2 * t_r) ≤
        (k : ℝ)⁻¹ * Real.exp (-L) := by
      rw [← ht_def] at hexp_main
      have h1 := Real.exp_le_exp.mpr (by linarith [hexp_main, hextra] :
        -(constC1 c / 4) * armGap u k i_r ^ 2 * t_r ≤ -Real.log k + -L)
      rwa [Real.exp_add, Real.exp_neg, Real.exp_log (by positivity)] at h1
    refine ((measureReal_mono hunion (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun _ _ ↦
        measureReal_biUnion_finset_le _ _))).trans ((Finset.sum_le_sum fun b hb ↦
      Finset.sum_le_sum fun a ha ↦ hpair a b (by
        rw [hi_eq]; exact armGap_le_sub_of_topK hk0 hkn (Finset.mem_filter.mp hb).2 fun hm ↦
          (Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩))).trans ?_)
    simp only [Finset.sum_const, htopK_sub_card, nsmul_eq_mul]
    rw [show (k : ℝ) * (nonTopK.card * (6 * s * Real.exp (-(constC1 c / 4) *
        armGap u k i_r ^ 2 * t_r))) = ((k : ℝ) * (6 * nonTopK.card)) *
        ((s : ℝ) * Real.exp (-(constC1 c / 4) * armGap u k i_r ^ 2 * t_r)) from by ring]
    have h6 : 6 * (nonTopK.card : ℝ) ≤ 18 * k := by
      exact_mod_cast (by omega : 6 * nonTopK.card ≤ 18 * k)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg k))
      (mul_le_mul (by exact_mod_cast hs_le_n : (s : ℝ) ≤ n) hexp_split (Real.exp_pos _).le
        (Nat.cast_nonneg n)) (by positivity) (by positivity)).trans_eq ?_
    dsimp [L]; field_simp [show (k : ℝ) ≠ 0 by positivity]

/-- Appendix E Round Elimination Lemma (Lemma 6, `app_spectral.tex:376-412`, repaired with `log n`
and discrete rank `i_r = max (k + 1) (⌊|I_r| / 4⌋ + 1)`). -/
theorem banditTopK_round_elim_prob {n T k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c C : ℝ} {u : Fin n → ℝ}
    {v_round : (r : Fin (banditRounds n T)) → Fin (banditRoundPulls n T r.1) → ℝ}
    {v_clean : Fin (banditCleanupPulls n T) → ℝ}
    {X_round : (r : Fin (banditRounds n T)) → Ω →
      Matrix (Fin n) (Fin (banditRoundPulls n T r.1)) ℝ}
    {X_clean : Ω → Matrix (Fin n) (Fin (banditCleanupPulls n T)) ℝ}
    (_hn : 2 ≤ n) (hk0 : 1 ≤ k) (hkn : k < n) (hgap : 0 < armGap u k (k + 1))
    (_hT_lb : (n : ℝ) * Real.log n ≤ T) (hT_ub : (T : ℝ) ≤ (n : ℝ) ^ 2)
    (hkT : 2 * (k : ℝ) < Real.sqrt T)
    (hX_round : ∀ j, IsBoundedRankOneModel n (banditRoundPulls n T j.1) μ c C u
      (v_round j) (X_round j))
    (hX_clean : IsBoundedRankOneModel n (banditCleanupPulls n T) μ c C u v_clean X_clean)
    (hIndep : iIndepFun (banditRoundFamily X_round X_clean) μ)
    (r : Fin (banditRounds n T)) :
    let i_r := max (k + 1) (banditActiveSize n r.1 / 4 + 1)
    μ.real {ω | topKSet u k ⊆ adaptiveTopKRun v_round (fun j ↦ X_round j ω) r.1 ∧
        ¬ (topKSet u k ⊆ adaptiveTopKRun v_round (fun j ↦ X_round j ω) (r.1 + 1))} ≤
      18 * (k : ℝ) * n * Real.exp (-constC5 c * (armGap u k i_r ^ 2 / i_r) *
        (T / Real.log n)) := by
  intro i_r
  classical
  have : IsProbabilityMeasure μ := hX_clean.isRankOne.isProbabilityMeasure
  refine finite_partition_indep_bound hX_round hX_clean hIndep r.1 (some r)
    (disjoint_roundPriorDomain_some (banditRounds n T) r)
    (Finset.univ.filter fun S : Finset (Fin n) ↦
      S.card = banditActiveSize n r.1 ∧ topKSet u k ⊆ S) _
    (fun S M ↦ ¬ (topKSet u k ⊆ adaptiveTopKStep r (v_round r) M S)) ?_ (by positivity)
    fun S hS ↦ ?_
  · filter_upwards [ae_all_iff.mpr fun j ↦ ae_eq_snap01 (hX_round j).isRankOne] with ω hω hmem
    have hrun : adaptiveTopKRun v_round (fun j ↦ snap01 (X_round j ω)) r.1 =
        adaptiveTopKRun v_round (fun j ↦ X_round j ω) r.1 :=
      congrArg (adaptiveTopKRun v_round · _) (funext fun j ↦ (hω j).symm)
    refine ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, adaptiveTopKRun_card v_round _ r.1 r.2.le,
      by rw [hrun]; exact hmem.1⟩, rfl, ?_⟩
    have hnext := hmem.2; rw [adaptiveTopKRun_succ] at hnext; simp only [r.2, ↓reduceDIte] at hnext
    simp only [banditRoundFamily_some]; rwa [← hω r, hrun]
  · have hS' := Finset.mem_filter.mp hS
    rw [show {ω | ¬ (topKSet u k ⊆ adaptiveTopKStep r (v_round r)
          (banditRoundFamily X_round X_clean (some r) ω) S)} =
        {ω | ¬ (topKSet u k ⊆ (topKSet (spectralEstimate ‖WithLp.toLp 2 (v_round r)‖
          (topKSubmatrixRows S hS'.2.1 (X_round r ω))) ((banditActiveSize n r.1 + 1) / 2)).image
          (S.orderEmbOfFin hS'.2.1))} from Set.ext fun ω ↦ by
      simp only [Set.mem_ofPred_eq, banditRoundFamily_some, adaptiveTopKStep_def, hS'.2.1,
        ↓reduceDIte, banditActiveSize_succ]]
    exact banditTopK_round_elim_det_aux (v_round r) (X_round r) r rfl rfl hk0 hkn hgap hT_ub hkT
      (hX_round r) hS'.2.1 hS'.2.2

/-- Appendix E Total Elimination Lemma (Lemma 7, `app_spectral.tex:417-443`, repaired with `log n`
and `H₂`). -/
theorem banditTopK_total_elim_prob {n T k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c C : ℝ} {u : Fin n → ℝ}
    {v_round : (r : Fin (banditRounds n T)) → Fin (banditRoundPulls n T r.1) → ℝ}
    {v_clean : Fin (banditCleanupPulls n T) → ℝ}
    {X_round : (r : Fin (banditRounds n T)) → Ω →
      Matrix (Fin n) (Fin (banditRoundPulls n T r.1)) ℝ}
    {X_clean : Ω → Matrix (Fin n) (Fin (banditCleanupPulls n T)) ℝ}
    (hn : 2 ≤ n) (hk0 : 1 ≤ k) (hkn : k < n) (hgap : 0 < armGap u k (k + 1))
    (hT_lb : (n : ℝ) * Real.log n ≤ T) (hT_ub : (T : ℝ) ≤ (n : ℝ) ^ 2)
    (hkT : 2 * (k : ℝ) < Real.sqrt T)
    (hX_round : ∀ j, IsBoundedRankOneModel n (banditRoundPulls n T j.1) μ c C u
      (v_round j) (X_round j))
    (hX_clean : IsBoundedRankOneModel n (banditCleanupPulls n T) μ c C u v_clean X_clean)
    (hIndep : iIndepFun (banditRoundFamily X_round X_clean) μ) :
    μ.real {ω | ¬ (topKSet u k ⊆ adaptiveTopKRun v_round (fun j ↦ X_round j ω)
        (banditRounds n T))} ≤
      18 * (k : ℝ) * n * Real.log n *
        Real.exp (-constC5 c * T / (difficultyH2 u k * Real.log n)) := by
  have : IsProbabilityMeasure μ := hX_clean.isRankOne.isProbabilityMeasure
  obtain ⟨_, hT_pos, hlog_n_pos, _⟩ := setup_params_of_hkT hk0 hT_ub hkT
  have hH2_ge_n : (n : ℝ) ≤ difficultyH2 u k := by
    have hgp := hgap.trans_le (armGap_mono_right u hk0 hkn.le (Nat.succ_pos k) (by omega) le_rfl)
    have hglt := armGap_lt_one_gen hX_clean.c_pos hX_clean.C_lt_one hX_clean.u_mem
      hk0 hkn.le (by omega) le_rfl
    have hsq : armGap u k n ^ 2 ≤ 1 := by nlinarith
    exact ((le_div_iff₀ (sq_pos_of_pos hgp)).mpr (by nlinarith)).trans
      (le_difficultyH2 u hkn le_rfl)
  have hH2_pos : 0 < difficultyH2 u k := lt_of_lt_of_le (by positivity) hH2_ge_n
  by_cases htriv : 1 ≤ 18 * (k : ℝ) * n * Real.log n *
      Real.exp (-constC5 c * T / (difficultyH2 u k * Real.log n))
  · exact measureReal_le_one.trans htriv
  push Not at htriv
  have hn55 : 55 ≤ n := by
    rw [show -constC5 c * T / (difficultyH2 u k * Real.log n) =
      -(constC5 c * T / (difficultyH2 u k * Real.log n)) from by ring] at htriv
    have hL3 := lt_exp_arg_of_pow2_le (d := 5) (by decide)
      ((by exact_mod_cast (by nlinarith : 2 ^ 5 ≤ 18 * k * n) : (2 : ℝ) ^ 5 ≤
        18 * (k : ℝ) * n).trans (le_mul_of_one_le_right (by positivity) hlog_n_pos.le)) htriv
    have hup : constC5 c * T / (difficultyH2 u k * Real.log n) ≤ (n : ℝ) / 27648 :=
      (div_le_div₀ (by positivity) (mul_le_mul (constC5_le_inv hX_clean.c_pos
          hX_clean.c_lt_one) hT_ub (Nat.cast_nonneg T) (by positivity)) (by positivity)
        (mul_le_mul hH2_ge_n hlog_n_pos.le zero_le_one (by positivity))).trans_eq
        (by field_simp [show (n : ℝ) ≠ 0 by positivity])
    exact_mod_cast (by linarith : (55 : ℝ) ≤ n)
  have hsub : {ω | ¬ (topKSet u k ⊆ adaptiveTopKRun v_round (fun j ↦ X_round j ω)
        (banditRounds n T))} ⊆ ⋃ r : Fin (banditRounds n T),
        {ω | topKSet u k ⊆ adaptiveTopKRun v_round (fun j ↦ X_round j ω) r.1 ∧
          ¬ (topKSet u k ⊆ adaptiveTopKRun v_round (fun j ↦ X_round j ω) (r.1 + 1))} := by
    intro ω hω; classical
    let P r := ¬ (topKSet u k ⊆ adaptiveTopKRun v_round (fun j ↦ X_round j ω) r)
    have hex : ∃ r, P r := ⟨banditRounds n T, hω⟩
    have hr₀_pos : 0 < Nat.find hex := Nat.pos_of_ne_zero fun h0 ↦
      Nat.find_spec hex (by dsimp [P]; rw [h0, adaptiveTopKRun_zero]; exact Finset.subset_univ _)
    exact Set.mem_iUnion.mpr ⟨⟨Nat.find hex - 1, (Nat.sub_lt hr₀_pos Nat.zero_lt_one).trans_le
      (Nat.find_le hω)⟩, by_contra fun hn ↦ Nat.find_min hex (Nat.sub_lt hr₀_pos Nat.zero_lt_one)
      hn, by simpa [Nat.sub_add_cancel hr₀_pos] using Nat.find_spec hex⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum (g := fun _ ↦ 18 * (k : ℝ) * n *
      Real.exp (-constC5 c * T / (difficultyH2 u k * Real.log n))) fun r _ ↦ ?_).trans ?_))
  · set i_r := max (k + 1) (banditActiveSize n r.1 / 4 + 1)
    have h2k_lt_s := hkT.trans (sqrt_lt_banditActiveSize_of_lt (by omega) hT_pos r.2)
    have hk_lt_s : k + 1 ≤ banditActiveSize n r.1 := Nat.succ_le_of_lt (by exact_mod_cast
      (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)] : (k : ℝ) < banditActiveSize n r.1))
    have hin : i_r ≤ n := (max_le hk_lt_s (by omega)).trans (banditActiveSize_le_self n r.1)
    have hi_le := le_difficultyH2 u (lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_left _ _)) hin
    have hgap_i := hgap.trans_le (armGap_mono_right u hk0 hkn.le (Nat.succ_pos k) (by omega) hin)
    have hrecip : 1 / difficultyH2 u k ≤ armGap u k i_r ^ 2 / i_r := by
      rw [div_le_div_iff₀ hH2_pos (by positivity)]; rw [div_le_iff₀ (by positivity)] at hi_le
      linarith
    have hmul := mul_le_mul_of_nonneg_left hrecip (mul_nonneg (constC5_pos hX_clean.c_pos).le
      (div_nonneg (Nat.cast_nonneg T) (zero_le_one.trans hlog_n_pos.le)))
    have hexp_le : -constC5 c * (armGap u k i_r ^ 2 / i_r) * (T / Real.log n) ≤
        -constC5 c * T / (difficultyH2 u k * Real.log n) := by
      rw [show -constC5 c * (armGap u k i_r ^ 2 / i_r) * (T / Real.log n) =
          -(constC5 c * ((T : ℝ) / Real.log n) * (armGap u k i_r ^ 2 / i_r)) by ring,
        show -constC5 c * T / (difficultyH2 u k * Real.log n) =
          -(constC5 c * ((T : ℝ) / Real.log n) * (1 / difficultyH2 u k)) by ring]; linarith
    exact (banditTopK_round_elim_prob hn hk0 hkn hgap hT_lb hT_ub hkT hX_round hX_clean
      hIndep r).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity))
  · rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (banditRounds_le_log_of_large hn55 hT_lb hT_ub)
      (mul_nonneg (by positivity) (Real.exp_pos _).le)).trans_eq (by ring)

private lemma banditTopK_cleanup_det_aux {n T k s t_c : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c C : ℝ} {u : Fin n → ℝ} (v_c : Fin t_c → ℝ)
    (X_c : Ω → Matrix (Fin n) (Fin t_c) ℝ)
    (hs_def : s = banditActiveSize n (banditRounds n T)) (ht_def : t_c = banditCleanupPulls n T)
    (hk0 : 1 ≤ k) (hkn : k < n) (hgap : 0 < armGap u k (k + 1))
    (hT_ub : (T : ℝ) ≤ (n : ℝ) ^ 2) (hkT : 2 * (k : ℝ) < Real.sqrt T)
    (hX : IsBoundedRankOneModel n t_c μ c C u v_c X_c)
    {S : Finset (Fin n)} (hS : S.card = s) (htop : topKSet u k ⊆ S) :
    μ.real {ω | (topKSet (spectralEstimate ‖WithLp.toLp 2 v_c‖
        (topKSubmatrixRows S hS (X_c ω))) k).image (S.orderEmbOfFin hS) ≠ topKSet u k} ≤
      12 * (T : ℝ) * Real.exp (-(constC1 c / 16) * armGap u k (k + 1) ^ 2 * Real.sqrt T) := by
  have : IsProbabilityMeasure μ := hX.isRankOne.isProbabilityMeasure
  obtain ⟨_, hT_pos, _, hsqrt_pos⟩ := setup_params_of_hkT hk0 hT_ub hkT
  obtain ⟨hs_lb, hs_ub⟩ := banditActiveSize_lt_sqrt_bounds (by omega : 1 ≤ n) hT_pos hT_ub
  rw [← hs_def] at hs_lb hs_ub
  have hks : k < s := by exact_mod_cast (by linarith : (k : ℝ) < s)
  have hs2 : 2 ≤ s := by
    have : (2 : ℝ) < Real.sqrt T := by nlinarith [(by exact_mod_cast hk0 : (1 : ℝ) ≤ k)]
    exact_mod_cast (by linarith : (1 : ℝ) < s)
  by_cases htriv :
      1 ≤ 12 * (T : ℝ) * Real.exp (-(constC1 c / 16) * armGap u k (k + 1) ^ 2 * Real.sqrt T)
  · exact measureReal_le_one.trans htriv
  push Not at htriv
  have hC1_le : constC1 c ≤ 1 / 432 := by
    have := (constC1_le_constC4 c).trans_eq (constC4_eq_of_le_one hX.c_pos.le hX.c_lt_one.le)
    linarith [pow_le_one₀ (n := 6) hX.c_pos.le hX.c_lt_one.le]
  have hgap_lt1 := armGap_lt_one_gen hX.c_pos hX.C_lt_one hX.u_mem hk0 hkn.le (by omega) hkn
  have hsqrt_gt : (13824 : ℝ) < Real.sqrt T := by
    rw [show -(constC1 c / 16) * armGap u k (k + 1) ^ 2 * Real.sqrt T =
      -((constC1 c / 16) * armGap u k (k + 1) ^ 2 * Real.sqrt T) from by ring] at htriv
    have h2 := lt_exp_arg_of_pow2_le (d := 3) (by decide)
      (by exact_mod_cast (by omega : 2 ^ 3 ≤ 12 * T)) htriv
    have hsq : armGap u k (k + 1) ^ 2 ≤ 1 := by nlinarith
    have hcoeff : (constC1 c / 16) * armGap u k (k + 1) ^ 2 ≤ 1 / 6912 := by
      nlinarith [constC1_pos hX.c_pos]
    nlinarith [Real.sqrt_nonneg T]
  have hsqrt_sq : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt (Nat.cast_nonneg T)
  have htc_lb : Real.sqrt T / 4 - 1 ≤ (t_c : ℝ) := by
    have h1 := nat_div_ge_sub_one T (2 * s) (by omega)
    rw [show T / (2 * s) = t_c from by rw [ht_def, banditCleanupPulls_def, hs_def]] at h1
    have hT_div : Real.sqrt T / 4 ≤ (T : ℝ) / (2 * s) :=
      (div_le_div_iff₀ zero_lt_four (by positivity)).mpr (by nlinarith)
    push_cast at h1; linarith
  have htc_pos : 1 ≤ t_c := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (t_c : ℝ))
  have htc_ub : (t_c : ℝ) ≤ Real.sqrt T := by
    have hdiv : (t_c : ℝ) * (2 * s) ≤ T := by exact_mod_cast
      (by rw [ht_def, banditCleanupPulls_def, ← hs_def]; exact Nat.div_mul_le_self T _)
    exact le_of_mul_le_mul_right (by nlinarith) hsqrt_pos
  have hX_sub := topKSubmatrixRows_isBoundedRankOneModel hX S hS
  set emb := S.orderEmbOfFin hS; set u_S : Fin s → ℝ := fun a ↦ u (emb a)
  let uhat (ω : Ω) : Fin s → ℝ :=
    spectralEstimate ‖WithLp.toLp 2 v_c‖ (topKSubmatrixRows S hS (X_c ω))
  let ε : ℝ := armGap u k (k + 1) / 2
  have hsub_fail : {ω | (topKSet (uhat ω) k).image emb ≠ topKSet u k} ⊆
      ⋃ a : Fin s, {ω | ε ≤ |uhat ω a - u_S a|} := fun ω hω ↦ by
    by_contra hnot; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
    refine hω ((congrArg (·.image emb) (topKSet_eq_of_strict_sep hks.le (by
      rw [filter_orderEmb_card hS htop, topKSet_card, min_eq_left hkn.le]) fun x hx y hy ↦ by
      have hsub := armGap_le_sub_of_topK hk0 hkn (Finset.mem_filter.mp hx).2
        fun hm ↦ hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
      have := abs_sub_lt_iff.mp (hnot x); have := abs_sub_lt_iff.mp (hnot y)
      dsimp [u_S, ε] at *; linarith)).trans (filter_image_orderEmb hS htop))
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 := by dsimp [ε]; linarith
  have hexp_le : Real.exp (-constC1 c * min (t_c : ℝ) s * ε ^ 2) ≤ (4 / 3 : ℝ) *
      Real.exp (-(constC1 c / 16) * armGap u k (k + 1) ^ 2 * Real.sqrt T) := by
    have hc1_pos := constC1_pos hX.c_pos
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_min htc_lb (by linarith) : Real.sqrt T / 4 - 1 ≤ min (t_c : ℝ) s) hc1_pos.le)
      (sq_nonneg ε)
    have hsq1 : ε ^ 2 ≤ 1 := by nlinarith
    have h2 : constC1 c * ε ^ 2 ≤ 1 / 4 := by nlinarith
    have h3 : -constC1 c * (Real.sqrt T / 4 - 1) * ε ^ 2 =
        -(constC1 c / 16) * armGap u k (k + 1) ^ 2 * Real.sqrt T + constC1 c * ε ^ 2 := by
      dsimp [ε]; ring
    have hexp14 : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 :=
      (exp_le_inv_one_sub (by norm_num : (1 / 4 : ℝ) < 1)).trans (by norm_num)
    exact (Real.exp_le_exp.mpr (by linarith : -constC1 c * min (t_c : ℝ) s * ε ^ 2 ≤
      -(constC1 c / 16) * armGap u k (k + 1) ^ 2 * Real.sqrt T + 1 / 4)).trans (by
      rw [Real.exp_add, mul_comm]; exact mul_le_mul_of_nonneg_right hexp14 (Real.exp_pos _).le)
  have hpref_le : (s : ℝ) * ((t_c + s + 2 : ℕ) : ℝ) * (4 / 3 : ℝ) ≤ 12 * (T : ℝ) := by
    have hsum_le : ((t_c + s + 2 : ℕ) : ℝ) ≤ (7 / 2 : ℝ) * Real.sqrt T := by push_cast; linarith
    nlinarith [mul_le_mul hs_ub hsum_le (by positivity) (by positivity)]
  refine ((measureReal_mono hsub_fail (measure_ne_top _ _)).trans
    ((measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun a _ ↦
      spectralEstimate_tail_C1_unrestricted_le hX_sub hs2 htc_pos hε0 hε1 a))).trans ?_
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc]
  exact ((mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans_eq (by ring)).trans
    (mul_le_mul_of_nonneg_right hpref_le (Real.exp_pos _).le)

/-- Appendix E Clean-up Lemma (Lemma 8, `app_spectral.tex:445-461`): handles both `R = 0`
(`T = n^2`) and `R ≥ 1` uniformly via `spectralEstimate_tail_C1_unrestricted_le`. -/
theorem banditTopK_cleanup_prob {n T k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c C : ℝ} {u : Fin n → ℝ}
    {v_round : (r : Fin (banditRounds n T)) → Fin (banditRoundPulls n T r.1) → ℝ}
    {v_clean : Fin (banditCleanupPulls n T) → ℝ}
    {X_round : (r : Fin (banditRounds n T)) → Ω →
      Matrix (Fin n) (Fin (banditRoundPulls n T r.1)) ℝ}
    {X_clean : Ω → Matrix (Fin n) (Fin (banditCleanupPulls n T)) ℝ}
    (_hn : 2 ≤ n) (hk0 : 1 ≤ k) (hkn : k < n) (hgap : 0 < armGap u k (k + 1))
    (hT_ub : (T : ℝ) ≤ (n : ℝ) ^ 2) (hkT : 2 * (k : ℝ) < Real.sqrt T)
    (hX_round : ∀ j, IsBoundedRankOneModel n (banditRoundPulls n T j.1) μ c C u
      (v_round j) (X_round j))
    (hX_clean : IsBoundedRankOneModel n (banditCleanupPulls n T) μ c C u v_clean X_clean)
    (hIndep : iIndepFun (banditRoundFamily X_round X_clean) μ) :
    μ.real {ω | topKSet u k ⊆ adaptiveTopKRun v_round (fun j ↦ X_round j ω)
          (banditRounds n T) ∧
        adaptiveTopKOut k v_round v_clean (fun j ↦ X_round j ω) (X_clean ω) ≠ topKSet u k} ≤
      12 * (T : ℝ) * Real.exp (-(constC1 c / 16) * armGap u k (k + 1) ^ 2 * Real.sqrt T) := by
  classical
  have : IsProbabilityMeasure μ := hX_clean.isRankOne.isProbabilityMeasure
  refine finite_partition_indep_bound hX_round hX_clean hIndep (banditRounds n T) none
    (disjoint_roundPriorDomain_none (banditRounds n T) (banditRounds n T))
    (Finset.univ.filter fun S : Finset (Fin n) ↦
      S.card = banditActiveSize n (banditRounds n T) ∧ topKSet u k ⊆ S) _
    (fun S M ↦ if hS : S.card = banditActiveSize n (banditRounds n T) then
      (topKSet (spectralEstimate ‖WithLp.toLp 2 v_clean‖ (topKSubmatrixRows S hS M)) k).image
        (S.orderEmbOfFin hS) ≠ topKSet u k else True) ?_ (by positivity) fun S hS ↦ ?_
  · filter_upwards [(ae_all_iff.mpr fun j ↦ ae_eq_snap01 (hX_round j).isRankOne).and
      (ae_eq_snap01 hX_clean.isRankOne)] with ω ⟨hω_r, hω_c⟩ hmem
    have hrun : adaptiveTopKRun v_round (fun j ↦ snap01 (X_round j ω)) (banditRounds n T) =
        adaptiveTopKRun v_round (fun j ↦ X_round j ω) (banditRounds n T) :=
      congrArg (adaptiveTopKRun v_round · _) (funext fun j ↦ (hω_r j).symm)
    have hSc :=
      adaptiveTopKRun_card v_round (fun j ↦ snap01 (X_round j ω)) (banditRounds n T) le_rfl
    refine ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSc, hrun ▸ hmem.1⟩, rfl, ?_⟩
    have hout := hmem.2; rw [adaptiveTopKOut_def] at hout; dsimp only at hout; rw [← hrun] at hout
    simp only [hSc, ↓reduceDIte] at hout ⊢; rw [banditRoundFamily_none]; rwa [← hω_c]
  · have hS' := Finset.mem_filter.mp hS
    rw [show {ω | (if hSc : S.card = banditActiveSize n (banditRounds n T) then
        (topKSet (spectralEstimate ‖WithLp.toLp 2 v_clean‖
          (topKSubmatrixRows S hSc (banditRoundFamily X_round X_clean none ω))) k).image
          (S.orderEmbOfFin hSc) ≠ topKSet u k else True)} =
        {ω | (topKSet (spectralEstimate ‖WithLp.toLp 2 v_clean‖
          (topKSubmatrixRows S hS'.2.1 (X_clean ω))) k).image (S.orderEmbOfFin hS'.2.1) ≠
          topKSet u k} from Set.ext fun ω ↦ by
      simp only [Set.mem_ofPred_eq, banditRoundFamily_none, hS'.2.1, ↓reduceDIte]]
    exact banditTopK_cleanup_det_aux v_clean X_clean rfl rfl hk0 hkn hgap hT_ub hkT hX_clean
      hS'.2.1 hS'.2.2

/-- Theorem `thm:bandit_topk` (`eq:adaptiveprob`, `adaptivity.tex:97-104`): adaptive top-`k`
failure probability bound combining sequential halving (`P_e`) and clean-up (`P_f`). -/
theorem thm_bandit_topk {n T k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c C : ℝ} {u : Fin n → ℝ}
    {v_round : (r : Fin (banditRounds n T)) → Fin (banditRoundPulls n T r.1) → ℝ}
    {v_clean : Fin (banditCleanupPulls n T) → ℝ}
    {X_round : (r : Fin (banditRounds n T)) → Ω →
      Matrix (Fin n) (Fin (banditRoundPulls n T r.1)) ℝ}
    {X_clean : Ω → Matrix (Fin n) (Fin (banditCleanupPulls n T)) ℝ}
    (hn : 2 ≤ n) (hk0 : 1 ≤ k) (hkn : k < n) (hgap : 0 < armGap u k (k + 1))
    (hT_lb : (n : ℝ) * Real.log n ≤ T) (hT_ub : (T : ℝ) ≤ (n : ℝ) ^ 2)
    (hkT : 2 * (k : ℝ) < Real.sqrt T)
    (hX_round : ∀ j, IsBoundedRankOneModel n (banditRoundPulls n T j.1) μ c C u
      (v_round j) (X_round j))
    (hX_clean : IsBoundedRankOneModel n (banditCleanupPulls n T) μ c C u v_clean X_clean)
    (hIndep : iIndepFun (banditRoundFamily X_round X_clean) μ) :
    μ.real {ω | adaptiveTopKOut k v_round v_clean (fun j ↦ X_round j ω) (X_clean ω) ≠
        topKSet u k} ≤
      18 * (k : ℝ) * n * Real.log n *
        Real.exp (-constC5 c * T / (difficultyH2 u k * Real.log n)) +
      12 * (n : ℝ) ^ 2 * Real.exp (-(constC1 c / 16) * armGap u k (k + 1) ^ 2 * Real.sqrt T) := by
  have : IsProbabilityMeasure μ := hX_clean.isRankOne.isProbabilityMeasure
  exact (measureReal_mono (fun _ hω ↦ by_cases (fun h ↦ Or.inr ⟨h, hω⟩) Or.inl :
      {ω | adaptiveTopKOut k v_round v_clean (fun j ↦ X_round j ω) (X_clean ω) ≠
          topKSet u k} ⊆
        {ω | ¬ (topKSet u k ⊆ adaptiveTopKRun v_round (fun j ↦ X_round j ω) (banditRounds n T))} ∪
        {ω | topKSet u k ⊆ adaptiveTopKRun v_round (fun j ↦ X_round j ω) (banditRounds n T) ∧
          adaptiveTopKOut k v_round v_clean (fun j ↦ X_round j ω) (X_clean ω) ≠ topKSet u k})
      (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans (add_le_add
    (banditTopK_total_elim_prob hn hk0 hkn hgap hT_lb hT_ub hkT hX_round hX_clean hIndep)
    ((banditTopK_cleanup_prob hn hk0 hkn hgap hT_ub hkT hX_round hX_clean hIndep).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT_ub (by norm_num))
        (Real.exp_pos _).le))))

/-- Adaptive top-`k` sample complexity (`eq:adaptiveT`, `adaptivity.tex:105-112`). -/
theorem banditTopK_sample_complexity {n T k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c C δ : ℝ} {u : Fin n → ℝ}
    {v_round : (r : Fin (banditRounds n T)) → Fin (banditRoundPulls n T r.1) → ℝ}
    {v_clean : Fin (banditCleanupPulls n T) → ℝ}
    {X_round : (r : Fin (banditRounds n T)) → Ω →
      Matrix (Fin n) (Fin (banditRoundPulls n T r.1)) ℝ}
    {X_clean : Ω → Matrix (Fin n) (Fin (banditCleanupPulls n T)) ℝ}
    (hn : 2 ≤ n) (hk0 : 1 ≤ k) (hkn : k < n) (hgap : 0 < armGap u k (k + 1))
    (hT_lb : (n : ℝ) * Real.log n ≤ T) (hT_ub : (T : ℝ) ≤ (n : ℝ) ^ 2)
    (hkT : 2 * (k : ℝ) < Real.sqrt T)
    (hX_round : ∀ j, IsBoundedRankOneModel n (banditRoundPulls n T j.1) μ c C u
      (v_round j) (X_round j))
    (hX_clean : IsBoundedRankOneModel n (banditCleanupPulls n T) μ c C u v_clean X_clean)
    (hIndep : iIndepFun (banditRoundFamily X_round X_clean) μ) (hδ : 0 < δ)
    (hT_bd : max (difficultyH2 u k * Real.log n *
        Real.log (36 * (n : ℝ) * k * Real.log n / δ) / constC5 c)
        ((16 * Real.log (24 * (n : ℝ) ^ 2 / δ) / (constC1 c * armGap u k (k + 1) ^ 2)) ^ 2) ≤
      T) :
    μ.real {ω | adaptiveTopKOut k v_round v_clean (fun j ↦ X_round j ω) (X_clean ω) ≠
        topKSet u k} ≤ δ := by
  obtain ⟨_, _, hlog_n_pos, _⟩ := setup_params_of_hkT hk0 hT_ub hkT
  have hH2_pos : 0 < difficultyH2 u k :=
    lt_of_lt_of_le (by positivity) (le_difficultyH2 u (Nat.lt_add_one k) hkn)
  have hC1 := constC1_pos hX_clean.c_pos; have hC5 := constC5_pos hX_clean.c_pos
  have h1_le := (le_max_left _ _).trans hT_bd; rw [div_le_iff₀ hC5] at h1_le
  have hexp1 : Real.exp (-constC5 c * T / (difficultyH2 u k * Real.log n)) ≤
      δ / (36 * (n : ℝ) * k * Real.log n) :=
    (show -constC5 c * T / (difficultyH2 u k * Real.log n) =
      -(constC5 c * T / (difficultyH2 u k * Real.log n)) from by ring) ▸
      exp_neg_le_div_of_log_le (mul_pos (by positivity) (by linarith)) hδ
        ((le_div_iff₀ (mul_pos hH2_pos (by linarith))).mpr (by linarith))
  have hsqrt_le := Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hT_bd)
  rw [div_le_iff₀ (by positivity)] at hsqrt_le
  have hexp2 : Real.exp (-(constC1 c / 16) * armGap u k (k + 1) ^ 2 * Real.sqrt T) ≤
      δ / (24 * (n : ℝ) ^ 2) :=
    (show -(constC1 c / 16) * armGap u k (k + 1) ^ 2 * Real.sqrt T =
      -((constC1 c / 16) * armGap u k (k + 1) ^ 2 * Real.sqrt T) from by ring) ▸
      exp_neg_le_div_of_log_le (by positivity) hδ (by linarith)
  have hT1 : 18 * (k : ℝ) * n * Real.log n *
      Real.exp (-constC5 c * T / (difficultyH2 u k * Real.log n)) ≤ δ / 2 :=
    (mul_le_mul_of_nonneg_left hexp1 (mul_nonneg (by positivity) (by linarith))).trans_eq
      (by field_simp [show (n : ℝ) ≠ 0 by positivity, show (k : ℝ) ≠ 0 by positivity,
        show Real.log n ≠ 0 by linarith]; ring)
  have hT2 : 12 * (n : ℝ) ^ 2 *
      Real.exp (-(constC1 c / 16) * armGap u k (k + 1) ^ 2 * Real.sqrt T) ≤ δ / 2 :=
    (mul_le_mul_of_nonneg_left hexp2 (by positivity)).trans_eq
      (by field_simp [show (n : ℝ) ≠ 0 by positivity]; ring)
  exact (thm_bandit_topk hn hk0 hkn hgap hT_lb hT_ub hkT hX_round hX_clean hIndep).trans
    (by linarith)

end Papers.arxiv_2011_04832
