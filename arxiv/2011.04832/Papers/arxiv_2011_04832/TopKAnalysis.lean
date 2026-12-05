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
public import Papers.arxiv_2011_04832.TopKBandit
public import Papers.arxiv_2011_04832.Defs

import Papers.arxiv_2011_04832.SpectralConfidence
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Probability.Independence.Basic

/-!
# Top-k Complexity Bounds, Discrepancy Counterexamples, and Non-Vacuity (`arXiv:2011.04832v1`)

Formalization of `H₂` upper and lower bounds, the `n^{-1/4}` separation example, compiled-source
statement-discrepancy counterexamples from `adaptivity.tex` and `app_spectral.tex`
(`README.md ## Formalization Notes`), and a joint non-vacuous product-space witness for
`thm_bandit_topk`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* Section 4.1 (`adaptivity.tex:113-126`, `H₂` bounds and `n^{-1/4}` separation example)
* `README.md` (`## Formalization Notes`): counterexamples to negated gap sign (`adaptivity.tex:27`),
  clean-up budget (`adaptivity.tex:67`), and `log(n/√T)` bound (Appendix E Lemmas 6–7,
  `app_spectral.tex:378,421,439`)
-/

public section

noncomputable section

namespace Papers.arxiv_2011_04832

open Finset MeasureTheory ProbabilityTheory Set
open scoped Real

/-! ### 5. Complexity `H₂` Bounds and `n^{-1/4}` Separation Example (`adaptivity.tex:116-125`) -/

private lemma apply_sortedOrder_of_antitone {n : ℕ} {u : Fin n → ℝ} (hu : Antitone u)
    (j : Fin n) : u (sortedOrder u j) = u j := by
  have hlt {S T : Finset (Fin n)} (hST : T ⊂ S) (hsub : S.image (sortedOrder u) ⊆ T) : False :=
    (Finset.card_lt_card hST).not_ge ((Finset.card_image_of_injective _
      (sortedOrder u).injective).symm.trans_le (Finset.card_le_card hsub))
  by_contra hne; rcases lt_or_gt_of_ne hne with _ | _
  · exact hlt ⟨fun _ hx ↦ Finset.mem_Ici.mpr (Finset.mem_Ioi.mp hx).le,
        fun h ↦ lt_irrefl j (Finset.mem_Ioi.mp (h (Finset.mem_Ici.mpr le_rfl)))⟩ fun _ hx ↦ by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_Ioi.mpr (lt_of_not_ge fun hle ↦ by
        linarith [hu hle, sortedOrder_antitone u (Finset.mem_Ici.mp ha)])
  · exact hlt ⟨fun _ hx ↦ Finset.mem_Iic.mpr (Finset.mem_Iio.mp hx).le,
        fun h ↦ lt_irrefl j (Finset.mem_Iio.mp (h (Finset.mem_Iic.mpr le_rfl)))⟩ fun _ hx ↦ by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_Iio.mpr (lt_of_not_ge fun hle ↦ by
        linarith [hu hle, sortedOrder_antitone u (Finset.mem_Iic.mp ha)])

/-- Lower bound `(k + 1) / Δ_{k+1}^2 ≤ H₂` (`adaptivity.tex:116`). -/
theorem difficultyH2_ge_succ_div_sq {n k : ℕ} (u : Fin n → ℝ) (hkn : k < n) :
    ((k + 1 : ℕ) : ℝ) / armGap u k (k + 1) ^ 2 ≤ difficultyH2 u k :=
  le_difficultyH2 u (Nat.lt_add_one k) hkn

/-- Upper bound `H₂ ≤ n / Δ_{k+1}^2` (`adaptivity.tex:116`). -/
theorem difficultyH2_le_n_div_sq {n k : ℕ} (u : Fin n → ℝ) (hk0 : 1 ≤ k) (hkn : k < n)
    (hgap : 0 < armGap u k (k + 1)) :
    difficultyH2 u k ≤ (n : ℝ) / armGap u k (k + 1) ^ 2 := by
  rw [difficultyH2_def]; split_ifs; refine Finset.sup'_le _ _ fun i hi ↦ ?_
  obtain ⟨hi1, hin⟩ := Finset.mem_Icc.mp hi
  have hmono := armGap_mono_right u hk0 hkn.le (Nat.succ_pos k) hi1 hin
  exact div_le_div₀ (Nat.cast_nonneg n) (by exact_mod_cast hin) (sq_pos_of_pos hgap)
    ((sq_le_sq₀ hgap.le (hgap.le.trans hmono)).mpr hmono)

/-- Concrete `n^{-1/4}` separation example (`adaptivity.tex:124`): with `k` arms at `C`, `k` at
`C - n^{-1/4}`, and `n - 2k` at `c`, `Δ_{k+1} = n^{-1/4}` and `H₂ = max(2k√n, n / (C - c)^2)`. -/
theorem difficultyH2_quarter_power_example {n k : ℕ} {c C : ℝ} (hk0 : 1 ≤ k) (h2k : 2 * k < n)
    (hgap_lt : (n : ℝ) ^ (-(1 / 4 : ℝ)) < C - c) :
    let u : Fin n → ℝ := fun i ↦
      if i.1 < k then C else if i.1 < 2 * k then C - (n : ℝ) ^ (-(1 / 4 : ℝ)) else c
    armGap u k (k + 1) = (n : ℝ) ^ (-(1 / 4 : ℝ)) ∧
      difficultyH2 u k = max ((2 * k : ℝ) * Real.sqrt n) ((n : ℝ) / (C - c) ^ 2) := by
  intro u; have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hu_anti : Antitone u := fun i j hij ↦ by
    have : i.1 ≤ j.1 := hij; dsimp [u]
    split_ifs <;> first | exact le_rfl | linarith [Real.rpow_nonneg hn_pos.le (-(1 / 4 : ℝ))]
  have hgap_val i (hki : k + 1 ≤ i) (hin : i ≤ n) :
      armGap u k i = if i ≤ 2 * k then (n : ℝ) ^ (-(1 / 4 : ℝ)) else C - c := by
    rw [armGap_apply u hk0 (by omega) (by omega) hin, apply_sortedOrder_of_antitone hu_anti,
      apply_sortedOrder_of_antitone hu_anti]
    dsimp [u]; split_ifs <;> first | omega | ring
  have hsq_inv : ((n : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 = (Real.sqrt n)⁻¹ := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le,
      show (-(1 / 4 : ℝ)) * (2 : ℕ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hn_pos.le,
      ← Real.sqrt_eq_rpow]
  have hterm i (hi1 : k + 1 ≤ i) (hin : i ≤ n) : (i : ℝ) / armGap u k i ^ 2 =
      if i ≤ 2 * k then (i : ℝ) * Real.sqrt n else (i : ℝ) / (C - c) ^ 2 := by
    rw [hgap_val i hi1 hin]; split_ifs
    · rw [hsq_inv, div_inv_eq_mul]
    · rfl
  refine ⟨by rw [hgap_val (k + 1) le_rfl (by omega), ite_eq_left_iff.mpr (by omega)],
    le_antisymm ?_ (max_le ?_ ?_)⟩
  · rw [difficultyH2_def]; split_ifs with hk; swap; · omega
    refine Finset.sup'_le _ _ fun i hi ↦ ?_
    obtain ⟨hi1, hin⟩ := Finset.mem_Icc.mp hi; rw [hterm i hi1 hin]; split_ifs with hi2k
    · exact le_max_of_le_left
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hi2k) (Real.sqrt_nonneg _))
    · exact le_max_of_le_right (div_le_div_of_nonneg_right (by exact_mod_cast hin) (sq_nonneg _))
  · have h := le_difficultyH2 u (k := k) (by omega) h2k.le
    rw [hterm (2 * k) (by omega) h2k.le, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h] at h
    simpa using h
  · have h := le_difficultyH2 u (k := k) (by omega) le_rfl
    rw [hterm n (by omega) le_rfl, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)] at h; exact h

/-! ### 6. Compiled-Source Statement-Discrepancy Counterexamples -/

/-- Discrepancy counterexample (`adaptivity.tex:27`, `README.md ## Formalization Notes`): the
literal definition `u_{(i)} - u_{(k)}` gives a negative gap `-3 / 5 < 0` on
`n = 2, k = 1, u = ![4 / 5, 1 / 5]`. -/
theorem armGap_sign_erratum_counterexample :
    ∃ (u : Fin 2 → ℝ), (∀ i, u i ∈ Set.Icc (1 / 10 : ℝ) (9 / 10)) ∧
      u (sortedOrder u ⟨1, by decide⟩) - u (sortedOrder u ⟨0, by decide⟩) < 0 ∧
      0 < armGap u 1 2 := by
  let u : Fin 2 → ℝ := ![4 / 5, 1 / 5]
  have ha : Antitone u := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [u]; norm_num
  have h0 := apply_sortedOrder_of_antitone ha ⟨0, by decide⟩
  have h1 := apply_sortedOrder_of_antitone ha ⟨1, by decide⟩
  refine ⟨u, fun i ↦ by fin_cases i <;> constructor <;> norm_num [u],
    by rw [h0, h1]; norm_num [u], ?_⟩
  rw [armGap_apply u (by decide) (by decide) (by decide) (by decide)]
  change 0 < u (sortedOrder u ⟨0, by decide⟩) - u (sortedOrder u ⟨1, by decide⟩)
  rw [h0, h1]; norm_num [u]

/-- Discrepancy counterexample (Algorithm 2, `adaptivity.tex:67`,
`README.md ## Formalization Notes`): using `t_{r_max+1} = T / 2` per arm in clean-up exceeds the
total budget `T` for `n = 16, T = 64` (`|S_R| * (T / 2) = 256 > 64`). -/
theorem alg2_cleanup_budget_erratum_counterexample :
    (16 : ℝ) * Real.log 16 ≤ 64 ∧ (64 : ℝ) ≤ 16 ^ 2 ∧ 2 * (1 : ℝ) < Real.sqrt 64 ∧
      banditRounds 16 64 = 1 ∧
      64 < ∑ r ∈ Finset.range (banditRounds 16 64),
          banditActiveSize 16 r * banditRoundPulls 16 64 r +
        banditActiveSize 16 (banditRounds 16 64) * (64 / 2) := by
  have hs : Real.sqrt ((64 : ℕ) : ℝ) = 8 := by
    rw [show ((64 : ℕ) : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hR : banditRounds 16 64 = 1 := by rw [banditRounds_def, hs]; norm_num
  refine ⟨?_, by norm_num, by rw [show (64 : ℝ) = ((64 : ℕ) : ℝ) by norm_num, hs]; norm_num, hR,
    by rw [hR]; simp [banditRoundPulls_def]⟩
  rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; push_cast
  linarith [Real.log_two_lt_d9]

private lemma exp_le_inv_one_sub {x : ℝ} (hx : x < 1) : Real.exp x ≤ (1 - x)⁻¹ := by
  have h := Real.add_one_le_exp (-x); rw [Real.exp_neg, inv_eq_one_div,
    le_div_iff₀ (Real.exp_pos _)] at h; rw [inv_eq_one_div, le_div_iff₀ (by linarith)]; linarith

private lemma sum_pi_bool_row {n t0 : ℕ} (i₀ : Fin n) (f₀ f₁ : Bool → ℝ)
    (hf₀ : f₀ true + f₀ false = 1) :
    ∑ ω : (Fin n × Fin t0) → Bool, ∏ p : Fin n × Fin t0,
      (if p.1 = i₀ then f₁ (ω p) else f₀ (ω p)) = (f₁ true + f₁ false) ^ t0 := by
  rw [← Fintype.prod_sum (f := fun (p : Fin n × Fin t0) b ↦ if p.1 = i₀ then f₁ b else f₀ b),
    Fintype.prod_prod_type]
  exact (Finset.prod_eq_single i₀ (fun _ _ h ↦ Finset.prod_eq_one fun _ _ ↦ by simp [h, hf₀])
    (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp)

private lemma erratum3_bern_lower_bound {n t0 : ℕ} (_hn_even : n / 2 * 2 = n)
    (hn_ge : (10 ^ 11 : ℝ) ≤ n) (ht0_le : (t0 : ℝ) ≤ (n : ℝ) / 2)
    (sel : Matrix (Fin n) (Fin t0) ℝ → Finset (Fin n)) (hsel_card : ∀ M, (sel M).card ≤ n / 2) :
    ∃ (i₀ : Fin n) (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (X : Ω → Matrix (Fin n) (Fin t0) ℝ),
      let u := Function.update (fun _ : Fin n ↦ (1 / 2 : ℝ)) i₀ (1 / 2 + 1 / (n : ℝ))
      IsBoundedRankOneModel n t0 μ (49 / 100) (51 / 100) u (fun _ ↦ 1 / 2) X ∧
      armGap u 1 (n / 4) = 1 / (n : ℝ) ∧
        (1 / 3 : ℝ) ≤ μ.real {ω | ¬ (topKSet u 1 ⊆ sel (X ω))} := by
  let c : ℝ := 49 / 100; let C : ℝ := 51 / 100; let v : Fin t0 → ℝ := fun _ ↦ 1 / 2
  have hn0 : 0 < n := by exact_mod_cast (by linarith : (0 : ℝ) < n)
  let Ω0 := (Fin n × Fin t0) → Bool
  let q0 : Measure Bool := bernoulliMeasure true false ⟨1 / 4, by norm_num, by norm_num⟩
  let μ0 : Measure Ω0 := Measure.pi fun _ ↦ q0
  let matB (ω : Ω0) : Matrix (Fin n) (Fin t0) ℝ := Matrix.of fun i j ↦ if ω (i, j) then 1 else 0
  have hbern (p : {x : ℝ // x ∈ Set.Icc (0 : ℝ) 1}) b :
      (bernoulliMeasure true false p {b}).toReal = if b then p.1 else 1 - p.1 := by
    cases b <;> rw [← measureReal_def]
    · exact bernoulliMeasure_real_apply_of_notMem_of_mem (p := p)
        (measurableSet_singleton _) (by simp) rfl
    · exact bernoulliMeasure_real_apply_of_mem_of_notMem (p := p)
        (measurableSet_singleton _) rfl (by simp)
  have hq0_b b : (q0 {b}).toReal = if b then 1 / 4 else 3 / 4 := by
    rw [hbern]; cases b <;> norm_num
  have hμ0_single (ω : Ω0) : (μ0 {ω}).toReal = ∏ p, (q0 {ω p}).toReal := by
    rw [Measure.pi_singleton, ENNReal.toReal_prod]
  have hmeas_E (ν : Measure Ω0) [IsFiniteMeasure ν] (F : Finset Ω0) :
      ν.real (↑F : Set Ω0) = ∑ ω ∈ F, (ν {ω}).toReal := by
    rw [show (↑F : Set Ω0) = ⋃ ω ∈ F, ({ω} : Set Ω0) from by ext; simp,
      measureReal_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h)
        fun _ _ ↦ measurableSet_singleton _]; rfl
  have hsum_0 : ∑ ω : Ω0, (μ0 {ω}).toReal = 1 := by simpa using (hmeas_E μ0 Finset.univ).symm
  have hμ0_sum : ∑ _i : Fin n, (1 / 2 : ℝ) ≤ ∑ i : Fin n, μ0.real {ω | i ∉ sel (matB ω)} := by
    simp_rw [fun i ↦ show {ω : Ω0 | i ∉ sel (matB ω)} =
        ↑(Finset.univ.filter fun ω ↦ i ∉ sel (matB ω)) from by ext; simp, hmeas_E μ0,
      Finset.sum_filter]
    rw [Finset.sum_comm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      show (n : ℝ) * (1 / 2) = ∑ ω : Ω0, (μ0 {ω}).toReal * ((n : ℝ) / 2) by
        rw [← Finset.sum_mul, hsum_0]; ring]
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      show (Finset.univ.filter fun i : Fin n ↦ i ∉ sel (matB ω)) = Finset.univ \ sel (matB ω)
        from by ext; simp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin]
    have hle : (n : ℝ) / 2 ≤ ((n - (sel (matB ω)).card : ℕ) : ℝ) :=
      (div_le_iff₀ zero_lt_two).mpr (by exact_mod_cast (by have := hsel_card (matB ω); omega))
    nlinarith [ENNReal.toReal_nonneg (a := μ0 {ω})]
  have _ : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_le_of_sum_le (Finset.univ_nonempty (α := Fin n)) hμ0_sum
  let u := Function.update (fun _ : Fin n ↦ (1 / 2 : ℝ)) i₀ (1 / 2 + 1 / (n : ℝ))
  have hu_mem (i : Fin n) : u i ∈ Set.Icc c C := by
    by_cases h : i = i₀
    · subst h; simp only [u, Function.update_self, c, C, Set.mem_Icc]
      have : 1 / (n : ℝ) ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      exact ⟨by linarith [show (0 : ℝ) ≤ 1 / n by positivity], by linarith⟩
    · simp only [u, Function.update_of_ne h, c, C, Set.mem_Icc]; norm_num
  have hprod_mem (p : Fin n × Fin t0) : u p.1 * v p.2 ∈ Set.Icc (0 : ℝ) 1 := by
    have := hu_mem p.1; dsimp [c, C, v] at *; exact ⟨by linarith [this.1], by linarith [this.2]⟩
  let q_p (p : Fin n × Fin t0) := bernoulliMeasure true false ⟨u p.1 * v p.2, hprod_mem p⟩
  let μ : Measure Ω0 := Measure.pi q_p
  have hmod : IsBoundedRankOneModel n t0 μ c C u v matB := by
    rw [isBoundedRankOneModel_def, isRankOneBernoulliModel_def]
    have hf : Measurable (fun b : Bool ↦ if b then (1 : ℝ) else 0) := measurable_of_countable _
    refine ⟨by norm_num [c], by norm_num [c, C], by norm_num [C], hu_mem,
      fun _ ↦ ⟨by norm_num [c, v], by norm_num [v, C]⟩, inferInstance,
      fun _ _ ↦ measurable_of_countable _,
      (iIndepFun_pi (X := fun _ (b : Bool) ↦ b) fun _ ↦ aemeasurable_id).comp
        (fun _ b ↦ if b then (1 : ℝ) else 0) (fun _ ↦ measurable_of_countable _), fun i j ↦
      ⟨hprod_mem (i, j), (hf.comp (measurable_pi_apply (i, j))).aemeasurable, by
        rw [show (fun ω : Ω0 ↦ matB ω i j) =
            (fun b : Bool ↦ if b then (1 : ℝ) else 0) ∘ (fun ω ↦ ω (i, j)) from rfl,
          ← Measure.map_map hf (measurable_pi_apply (i, j)),
          (measurePreserving_eval q_p (i, j)).map_eq, map_bernoulliMeasure' true false hf]; simp⟩⟩
  have _ : NeZero n := ⟨hn0.ne'⟩
  have hsort0 : sortedOrder u 0 = i₀ := by
    by_contra hne
    have hlt : u (sortedOrder u 0) < u i₀ := by
      dsimp [u]; rw [Function.update_of_ne hne, Function.update_self]
      exact lt_add_of_pos_right (1 / 2) (by positivity)
    have := sortedOrder_antitone u (Fin.zero_le ((sortedOrder u).symm i₀))
    simp only [Equiv.apply_symm_apply] at this; linarith
  have hgap_eq : armGap u 1 (n / 4) = 1 / (n : ℝ) := by
    have hn8 : 8 ≤ n := by exact_mod_cast (by linarith : (8 : ℝ) ≤ n)
    rw [armGap_apply u Nat.zero_lt_one (Nat.succ_le_of_lt hn0) (by omega) (Nat.div_le_self n 4)]
    have hne : sortedOrder u ⟨n / 4 - 1, by omega⟩ ≠ i₀ := fun h ↦ by
      have := congrArg Fin.val ((sortedOrder u).injective (h.trans hsort0.symm))
      simp at this; omega
    rw [show (⟨1 - 1, _⟩ : Fin n) = 0 from Fin.ext rfl, hsort0]
    dsimp only [u]; rw [Function.update_self, Function.update_of_ne hne]; ring
  let ratio (b : Bool) : ℝ := if b then 1 + 2 / (n : ℝ) else 1 - 2 / (3 * (n : ℝ))
  have hprod_i₀ (g : Fin n × Fin t0 → ℝ) :
      (∏ p : Fin n × Fin t0, if p.1 = i₀ then g p else 1) = ∏ j : Fin t0, g (i₀, j) := by
    rw [Fintype.prod_prod_type]
    exact (Finset.prod_eq_single i₀ (fun _ _ hi ↦ Finset.prod_eq_one fun _ _ ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h hi) (fun h ↦ absurd (Finset.mem_univ _) h)).trans
      (Finset.prod_congr rfl fun _ _ ↦ by simp)
  let R_rat (ω : Ω0) : ℝ := ∏ j : Fin t0, ratio (ω (i₀, j))
  have hμ_single (ω : Ω0) : (μ {ω}).toReal = (μ0 {ω}).toReal * R_rat ω := by
    have hqp (p : Fin n × Fin t0) b :
        (q_p p {b}).toReal = (q0 {b}).toReal * (if p.1 = i₀ then ratio b else 1) := by
      rw [hbern, hbern]; by_cases hp : p.1 = i₀
      · cases b <;> simp [u, v, ratio, hp] <;> ring
      · simp only [u, v, hp, ite_false, mul_one, Function.update_of_ne hp]; cases b <;> norm_num
    rw [Measure.pi_singleton, ENNReal.toReal_prod]
    simp_rw [hqp, Finset.prod_mul_distrib, ← hμ0_single, hprod_i₀ (fun p ↦ ratio (ω p))]; rfl
  have hsum_row (f : Bool → ℝ) : ∑ ω : Ω0, (μ0 {ω}).toReal * ∏ j : Fin t0, f (ω (i₀, j)) =
      ((q0 {true}).toReal * f true + (q0 {false}).toReal * f false) ^ t0 := by
    simp_rw [show ∀ ω : Ω0, (μ0 {ω}).toReal * ∏ j : Fin t0, f (ω (i₀, j)) = ∏ p : Fin n × Fin t0,
        if p.1 = i₀ then (q0 {ω p}).toReal * f (ω p) else (q0 {ω p}).toReal from fun ω ↦ by
      rw [← hprod_i₀ (fun p ↦ f (ω p)), hμ0_single, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun p _ ↦ by split_ifs <;> ring]
    exact sum_pi_bool_row i₀ (fun b ↦ (q0 {b}).toReal) (fun b ↦ (q0 {b}).toReal * f b)
      (by simp [hq0_b]; norm_num)
  have hsum_R1 : ∑ ω : Ω0, (μ0 {ω}).toReal * R_rat ω = 1 := (hsum_row ratio).trans (by
    rw [hq0_b, hq0_b]; simp only [ratio, ↓reduceIte, Bool.false_eq_true]
    rw [show (1 / 4 : ℝ) * (1 + 2 / n) + (3 / 4) * (1 - 2 / (3 * n)) = 1 by
      field_simp [show (n : ℝ) ≠ 0 by positivity]; ring, one_pow])
  have hsum_R2 : ∑ ω : Ω0, (μ0 {ω}).toReal * R_rat ω ^ 2 ≤ 37 / 36 := by
    have hrow := hsum_row (fun b ↦ ratio b ^ 2)
    rw [show (q0 {true}).toReal * ratio true ^ 2 + (q0 {false}).toReal * ratio false ^ 2 =
        1 + 4 / (3 * (n : ℝ) ^ 2) by
      rw [hq0_b, hq0_b]; simp only [ratio, ↓reduceIte, Bool.false_eq_true]
      field_simp [show (n : ℝ) ≠ 0 by positivity]; ring] at hrow
    have harg : (t0 : ℝ) * (4 / (3 * (n : ℝ) ^ 2)) ≤ 1 / 100 := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    simpa [R_rat, Finset.prod_pow] using hrow.le.trans (((pow_le_pow_left₀ (by positivity)
      (by simpa [add_comm] using Real.add_one_le_exp (4 / (3 * (n : ℝ) ^ 2))) t0).trans_eq
      (by rw [← Real.exp_nat_mul])).trans ((Real.exp_le_exp.mpr harg).trans
      ((exp_le_inv_one_sub (by norm_num : (1 / 100 : ℝ) < 1)).trans (by norm_num))))
  let E := Finset.univ.filter fun ω : Ω0 ↦ i₀ ∉ sel (matB ω)
  have hE_eq : (↑E : Set Ω0) = {ω | i₀ ∉ sel (matB ω)} := by ext; simp [E]
  have hμ0_E : (1 / 2 : ℝ) ≤ ∑ ω ∈ E, (μ0 {ω}).toReal := by rw [← hmeas_E μ0 E, hE_eq]; exact hi₀
  have hdiff_sq :
      (∑ ω ∈ E, (μ0 {ω}).toReal - ∑ ω ∈ E, (μ0 {ω}).toReal * R_rat ω) ^ 2 ≤ 1 / 36 := by
    have hvar : ∑ ω : Ω0, (μ0 {ω}).toReal * (1 - R_rat ω) ^ 2 ≤ 1 / 36 := by
      simp_rw [show ∀ ω, (μ0 {ω}).toReal * (1 - R_rat ω) ^ 2 = (μ0 {ω}).toReal -
          2 * ((μ0 {ω}).toReal * R_rat ω) + (μ0 {ω}).toReal * R_rat ω ^ 2 from fun _ ↦ by ring,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; linarith
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq E (fun ω : Ω0 ↦ Real.sqrt (μ0 {ω}).toReal)
      fun ω : Ω0 ↦ Real.sqrt (μ0 {ω}).toReal * (1 - R_rat ω)
    rw [show ∑ ω ∈ E, Real.sqrt (μ0 {ω}).toReal * (Real.sqrt (μ0 {ω}).toReal * (1 - R_rat ω)) =
        ∑ ω ∈ E, (μ0 {ω}).toReal - ∑ ω ∈ E, (μ0 {ω}).toReal * R_rat ω by
      simp_rw [← mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg, mul_sub, mul_one,
        Finset.sum_sub_distrib]] at hcs
    exact hcs.trans ((mul_le_mul ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans_eq
        (by simp_rw [Real.sq_sqrt ENNReal.toReal_nonneg]; exact hsum_0))
      (((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans_eq (Finset.sum_congr rfl
        fun ω _ ↦ by rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg])).trans hvar)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hsub_le := (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 6)
    ).mp ((sq_abs _).trans_le (hdiff_sq.trans_eq (by norm_num : (1 / 36 : ℝ) = (1 / 6) ^ 2))))
  have htop_eq : topKSet u 1 = {i₀} := by
    ext x; rw [mem_topKSet_iff, Finset.mem_singleton]
    exact ⟨fun hx ↦ ((sortedOrder u).apply_symm_apply x).symm.trans
      ((Fin.ext (by simpa using Nat.lt_one_iff.mp hx) : (sortedOrder u).symm x = 0) ▸ hsort0),
      fun h ↦ by subst h; rw [← hsort0, Equiv.symm_apply_apply]; exact Nat.one_pos⟩
  have hμ_E : μ.real {ω | ¬ (topKSet u 1 ⊆ sel (matB ω))} = ∑ ω ∈ E, (μ0 {ω}).toReal * R_rat ω := by
    simp_rw [htop_eq, Finset.singleton_subset_iff, ← hE_eq, hmeas_E μ E, hμ_single]
  exact ⟨i₀, Ω0, inferInstance, μ, matB, hmod, hgap_eq, by rw [hμ_E]; linarith⟩

/-- Discrepancy counterexample (Appendix E Lemmas 6–7, `app_spectral.tex:378, 421, 439`,
`README.md ## Formalization Notes`): replacing `log n` with `log(n / √T)` fails when
`T = n^2 - 1` (`n = 10^{11}, k = 1`): for every half-halving selection rule `sel`, there exists a
hard instance `i₀` where `P(topKSet u 1 ⊈ sel X) ≥ 1 / 3`. -/
theorem app_spectral_log_ratio_erratum_counterexample :
    let n : ℕ := 10 ^ 11; let T : ℕ := n ^ 2 - 1
    let c : ℝ := 49 / 100; let C : ℝ := 51 / 100
    let v : Fin (banditRoundPulls n T 0) → ℝ := fun _ ↦ 1 / 2
    banditRounds n T = 1 ∧
    ∀ sel : Matrix (Fin n) (Fin (banditRoundPulls n T 0)) ℝ → Finset (Fin n),
      (∀ M, (sel M).card ≤ banditActiveSize n 1) →
      ∃ (i₀ : Fin n) (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
        (X : Ω → Matrix (Fin n) (Fin (banditRoundPulls n T 0)) ℝ),
        let u := Function.update (fun _ : Fin n ↦ (1 / 2 : ℝ)) i₀ (1 / 2 + 1 / (n : ℝ))
        IsBoundedRankOneModel n (banditRoundPulls n T 0) μ c C u v X ∧
        armGap u 1 (banditActiveSize n 0 / 4) = 1 / (n : ℝ) ∧
        18 * (1 : ℝ) * n * Real.exp (-constC5 c *
            (armGap u 1 (banditActiveSize n 0 / 4) ^ 2 / (banditActiveSize n 0 / 4)) *
            (T / Real.log ((n : ℝ) / Real.sqrt T))) <
          μ.real {ω | ¬ (topKSet u 1 ⊆ sel (X ω))} := by
  intro n T c C v; have hT_cast : (T : ℝ) = (n : ℝ) ^ 2 - 1 := by norm_num [n, T]
  have hsqrt_lt : Real.sqrt T < n :=
    Real.sqrt_lt' (by positivity) |>.mpr (by rw [hT_cast]; norm_num [n])
  have hhalf_lt : (n : ℝ) < 2 * Real.sqrt T := by
    rw [mul_comm]
    exact (div_lt_iff₀ zero_lt_two).mp (Real.lt_sqrt_of_sq_lt (by rw [hT_cast]; norm_num [n]))
  have hpos := div_pos
    (Real.log_pos ((one_lt_div (by positivity : 0 < Real.sqrt T)).mpr hsqrt_lt))
    (Real.log_pos one_lt_two)
  have hR : banditRounds n T = 1 := by
    rw [banditRounds_def]
    exact Nat.le_antisymm
      (Nat.ceil_le.mpr (by
        simpa using ((div_lt_one (Real.log_pos one_lt_two)).mpr
          (Real.log_lt_log (by positivity) ((div_lt_iff₀ (by positivity)).mpr hhalf_lt))).le))
      (Nat.lt_ceil.mpr (by simpa using hpos))
  refine ⟨hR, fun sel hsel_card ↦ ?_⟩
  have ht0_le : (banditRoundPulls n T 0 : ℝ) ≤ (n : ℝ) / 2 :=
    (le_div_iff₀ zero_lt_two).mpr (by exact_mod_cast (by
      have := (Nat.div_mul_le_self T (2 * n)).trans (by norm_num [n, T] : T ≤ n * n)
      rw [show banditRoundPulls n T 0 = T / (2 * n * 1) by
        simp [banditRoundPulls_def, hR], mul_one]
      nlinarith [show 0 < n by norm_num [n]]))
  obtain ⟨i₀, Ω0, hMS, μ, matB, hmod, hgap_eq, hμ_ge⟩ := erratum3_bern_lower_bound (n := n)
    (t0 := banditRoundPulls n T 0) (by norm_num [n]) (by norm_num [n]) ht0_le sel
    (fun M ↦ (hsel_card M).trans_eq (by simp; norm_num [n]))
  have hC5_lb : (1 / 576000000 : ℝ) ≤ constC5 c := by
    have hrt2 : Real.sqrt 2 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    have hC3 : constC3 c < 220 := by rw [constC3_def]; norm_num [c]; linarith
    have h2 : (1 / 3000 : ℝ) ≤ (6 * constC3 c / c)⁻¹ := by
      rw [← one_div]; exact one_div_le_one_div_of_le
        (by rw [constC3_def]; norm_num [c]; positivity) (by norm_num [c]; linarith)
    rw [constC5_def, constC1_def, constC4_eq_of_le_one (by norm_num [c]) (by norm_num [c])]
    linarith [le_min (by norm_num [c] : (1 / 9000000 : ℝ) ≤ c ^ 6 / 432)
      (by nlinarith : (1 / 9000000 : ℝ) ≤ (6 * constC3 c / c)⁻¹ ^ 2)]
  have hT_pos : (0 : ℝ) < T := by norm_num [T, n]
  have hlog_pos := Real.log_pos ((one_lt_div (by positivity : 0 < Real.sqrt T)).mpr hsqrt_lt)
  have hlog_ub : Real.log ((n : ℝ) / Real.sqrt T) ≤ 1 / (2 * (T : ℝ)) := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n : ℝ) ^ 2 / T)
    rw [show (n : ℝ) ^ 2 / T - 1 = 1 / (T : ℝ) from by
        rw [hT_cast]; field_simp [hT_pos.ne']; ring,
      show Real.log ((n : ℝ) / Real.sqrt T) = (1 / 2 : ℝ) * Real.log ((n : ℝ) ^ 2 / T) from by
        rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) hT_pos.ne',
          Real.log_pow, Real.sqrt_eq_rpow, Real.log_rpow hT_pos]; push_cast; ring] at *; linarith
  have hratio_ge : 2 * (T : ℝ) ^ 2 ≤ T / Real.log ((n : ℝ) / Real.sqrt T) :=
    (le_div_iff₀ hlog_pos).mpr (by
      have hm := mul_le_mul_of_nonneg_left hlog_ub (by positivity : (0 : ℝ) ≤ 2 * T ^ 2)
      have heq : 2 * (T : ℝ) ^ 2 * (1 / (2 * T)) = T := by field_simp [hT_pos.ne']
      linarith)
  have hexp_ge500 : (500 : ℝ) ≤ constC5 c * ((1 / (n : ℝ)) ^ 2 / ((n : ℝ) / 4)) *
      (T / Real.log ((n : ℝ) / Real.sqrt T)) := by
    have h1 := mul_le_mul_of_nonneg_left hratio_ge (by positivity : (0 : ℝ) ≤ 4 / (n : ℝ) ^ 3)
    rw [show (1 / (n : ℝ)) ^ 2 / ((n : ℝ) / 4) = 4 / (n : ℝ) ^ 3 by ring]
    nlinarith [hC5_lb,
      (by rw [hT_cast]; norm_num [n] : (500 : ℝ) * 576000000 ≤ (4 / (n : ℝ) ^ 3) * (2 * T ^ 2))]
  have hinv500 : Real.exp (-500 : ℝ) ≤ 720 / 500 ^ 6 := by
    have hterm : (500 : ℝ) ^ 6 / 720 ≤ Real.exp 500 := by
      simpa [Nat.factorial] using (Finset.single_le_sum (f := fun i : ℕ ↦ (500 : ℝ) ^ i /
        (Nat.factorial i : ℝ)) (fun _ _ ↦ by positivity) (Finset.mem_range.mpr
        (by decide : 6 < 7))).trans (Real.sum_le_exp_of_nonneg (by norm_num) 7)
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]; linarith
  have hexp_ub : Real.exp (-constC5 c * (armGap (Function.update (fun _ : Fin n ↦ (1 / 2 : ℝ))
      i₀ (1 / 2 + 1 / (n : ℝ))) 1 (banditActiveSize n 0 / 4) ^ 2 / (banditActiveSize n 0 / 4)) *
      (T / Real.log ((n : ℝ) / Real.sqrt T))) ≤ 720 / 500 ^ 6 :=
    (Real.exp_le_exp.mpr (by
      rw [banditActiveSize_zero, hgap_eq]; linarith [hexp_ge500])).trans hinv500
  refine ⟨i₀, Ω0, hMS, μ, matB, hmod, by rw [banditActiveSize_zero]; exact hgap_eq, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hexp_ub (by positivity : (0 : ℝ) ≤ 18 * (1 : ℝ) * n),
    (by norm_num [n] : 18 * (1 : ℝ) * n * (720 / 500 ^ 6) < 1 / 3)]

/-! ### 7. Non-Vacuity Witness for `thm_bandit_topk` -/

/-- Non-degenerate intended-domain witness inhabiting all hypotheses of `thm_bandit_topk` jointly
(`n = 16, T = 64, R = 1, k = 1`, nonconstant `u`, `v_round`, `v_clean`, genuine product Bernoulli
space). -/
theorem banditTopK_nonvacuous_witness :
    ∃ (n T k : ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (c C : ℝ)
      (u : Fin n → ℝ)
      (v_round : (r : Fin (banditRounds n T)) → Fin (banditRoundPulls n T r.1) → ℝ)
      (v_clean : Fin (banditCleanupPulls n T) → ℝ)
      (X_round : (r : Fin (banditRounds n T)) → Ω →
        Matrix (Fin n) (Fin (banditRoundPulls n T r.1)) ℝ)
      (X_clean : Ω → Matrix (Fin n) (Fin (banditCleanupPulls n T)) ℝ),
      2 ≤ n ∧ 1 ≤ k ∧ k < n ∧ 0 < armGap u k (k + 1) ∧
      (n : ℝ) * Real.log n ≤ T ∧ (T : ℝ) ≤ (n : ℝ) ^ 2 ∧ 2 * (k : ℝ) < Real.sqrt T ∧
      (∃ i₁ i₂, u i₁ ≠ u i₂) ∧ (∃ j₁ j₂, v_clean j₁ ≠ v_clean j₂) ∧
      (∀ j, IsBoundedRankOneModel n (banditRoundPulls n T j.1) μ c C u
        (v_round j) (X_round j)) ∧
      IsBoundedRankOneModel n (banditCleanupPulls n T) μ c C u v_clean X_clean ∧
      iIndepFun (banditRoundFamily X_round X_clean) μ ∧
      μ.real {ω | adaptiveTopKOut k v_round v_clean (fun j ↦ X_round j ω) (X_clean ω) ≠
          topKSet u k} ≤
        18 * (k : ℝ) * n * Real.log n *
          Real.exp (-constC5 c * T / (difficultyH2 u k * Real.log n)) +
        12 * (n : ℝ) ^ 2 *
          Real.exp (-(constC1 c / 16) * armGap u k (k + 1) ^ 2 * Real.sqrt T) := by
  let c : ℝ := 1 / 5; let C : ℝ := 4 / 5
  let u : Fin 16 → ℝ := fun i ↦ if i.1 = 0 then 3 / 4 else if i.1 = 1 then 1 / 2 else 1 / 4
  have hu_mem i : u i ∈ Set.Icc c C := by dsimp [u, c, C]; split_ifs <;> norm_num
  have hu_anti : Antitone u := fun i j hij ↦ by
    have : i.1 ≤ j.1 := hij; dsimp [u]; split_ifs <;> first | exact le_rfl | linarith | omega
  have hgap : 0 < armGap u 1 (1 + 1) := by
    rw [armGap_apply u (by decide) (by decide) (by decide) (by decide),
      apply_sortedOrder_of_antitone hu_anti, apply_sortedOrder_of_antitone hu_anti]
    simp [u]; norm_num
  obtain ⟨hT_lb, hT_ub, hkT, hR, _⟩ := alg2_cleanup_budget_erratum_counterexample
  let v_q (q : Option (Fin (banditRounds 16 64))) (j : Fin (banditPullCount 16 64 q)) : ℝ :=
    if j.1 = 0 then 1 / 3 else 2 / 3
  have hprod_mem q i j : u i * v_q q j ∈ Set.Icc (0 : ℝ) 1 := by
    have hi := hu_mem i
    have hj : v_q q j ∈ Set.Icc c C := by dsimp [v_q, c, C]; split_ifs <;> norm_num
    dsimp [c, C] at hi hj
    exact ⟨by nlinarith [hi.1, hj.1], by nlinarith [hi.1, hi.2, hj.1, hj.2]⟩
  let ν_q q := Measure.pi fun p : Fin 16 × Fin (banditPullCount 16 64 q) ↦
    bernoulliMeasure (1 : ℝ) 0 ⟨u p.1 * v_q q p.2, hprod_mem q p.1 p.2⟩
  let Ω := ∀ q : Option (Fin (banditRounds 16 64)), (Fin 16 × Fin (banditPullCount 16 64 q)) → ℝ
  let μ : Measure Ω := Measure.pi ν_q
  let X_q q (ω : Ω) : Matrix (Fin 16) (Fin (banditPullCount 16 64 q)) ℝ :=
    Matrix.of fun i j ↦ ω q (i, j)
  have hmod_q q : IsBoundedRankOneModel 16 (banditPullCount 16 64 q) μ c C u (v_q q) (X_q q) := by
    rw [isBoundedRankOneModel_def, isRankOneBernoulliModel_def]
    have hmp := measurePreserving_eval ν_q q
    have hmp_p p : MeasurePreserving (fun ω : Ω ↦ ω q p) μ _ :=
      (measurePreserving_eval _ p).comp hmp
    have hm i j : Measurable (fun ω : Ω ↦ X_q q ω i j) := (hmp_p (i, j)).measurable
    refine ⟨by norm_num [c], by norm_num [c, C], by norm_num [C], hu_mem,
      fun j ↦ by dsimp [v_q, c, C]; split_ifs <;> norm_num, inferInstance, hm,
      (iIndepFun_iff_map_fun_eq_pi_map (f := fun (p : Fin 16 × Fin (banditPullCount 16 64 q))
        (ω : Ω) ↦ X_q q ω p.1 p.2) fun p ↦ (hm p.1 p.2).aemeasurable).mpr
        (hmp.map_eq.trans (congrArg Measure.pi (funext fun p ↦ (hmp_p p).map_eq.symm))),
      fun i j ↦ ⟨hprod_mem q i j, (hm i j).aemeasurable, (hmp_p (i, j)).map_eq⟩⟩
  have hIndep : iIndepFun (banditRoundFamily (fun r ↦ X_q (some r)) (X_q none)) μ := by
    rw [show banditRoundFamily (fun r ↦ X_q (some r)) (X_q none) =
        fun q ω ↦ Matrix.of fun i j ↦ ω q (i, j) from by ext q ω i j; cases q <;> simp [X_q]]
    exact iIndepFun_pi (μ := ν_q) (X := fun q ω_q ↦ Matrix.of fun i j ↦ ω_q (i, j))
      fun q ↦ (Measurable.of_eval_matrix _ fun i j ↦ measurable_pi_apply (i, j)).aemeasurable
  exact ⟨16, 64, 1, Ω, inferInstance, μ, c, C, u, fun r ↦ v_q (some r), v_q none,
    fun r ↦ X_q (some r), X_q none, by decide, by decide, by decide, hgap, by simpa using hT_lb,
    by simpa using hT_ub, by simpa using hkT, ⟨0, 1, by simp [u]; norm_num⟩,
    ⟨⟨0, by simp [banditCleanupPulls_def, hR]⟩,
      ⟨1, by simp [banditCleanupPulls_def, hR]⟩, by simp [v_q]; norm_num⟩,
    fun j ↦ hmod_q (some j), hmod_q none, hIndep,
    thm_bandit_topk (by decide) (by decide) (by decide) hgap (by simpa using hT_lb)
      (by simpa using hT_ub) (by simpa using hkT) (fun j ↦ hmod_q (some j)) (hmod_q none) hIndep⟩

end Papers.arxiv_2011_04832
