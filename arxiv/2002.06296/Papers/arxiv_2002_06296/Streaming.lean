module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Braverman, Dan Feldman, Harry
   Lang, Daniela Rus, Adiel Statman, "Sparse Coresets for SVD on Infinite Streams",
   arXiv:2002.06296, https://arxiv.org/abs/2002.06296. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2002_06296.Defs
public import Papers.arxiv_2002_06296.MatrixChernoff
public import Papers.arxiv_2002_06296.Sensitivity
public import Papers.arxiv_2002_06296.StreamingBase

import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal

/-!
# Multi-Sampler Concentration and Main Streaming Coreset Theorems (`arXiv:2002.06296`)

Unconditional formalization under standard Lean axioms of Lemmas 7 and 8 (`main.tex:565-588`),
exact conditional i.i.d. fiber disintegration over singleton samplers, Theorem 4 (`thm:streaming`,
`main.tex:485-489`), Theorem 1 (`main.tex:92-94`), the affine-hyperplane lifted streaming theorem
(`main.tex:599`), the exact per-update operation complexity bound, and an unconditional
non-degenerate joint-hypothesis witness.

## Main results

- `prob_singleton_count_ge_m`: Lemma 7 (`lem:atLeastM`), `Pr(|Γ_n| ≥ m) ≥ 1 - δ / 2`.
- `prob_total_rows_lt_sixteen_m`: Lemma 8 (`lem:space`), `Pr(X_n < 16 m) ≥ 1 - δ / 2`.
- `streaming_coreset_prob_of_ge`, `streaming_coreset_theorem` (Theorem 4),
  `main_theorem_streaming_log_space` (Theorem 1), `streaming_coreset_affine_theorem`.
- `streamingUpdateOps`, `streamingUpdateOps_le`: Exact per-step scalar operation complexity.
- `coreset_unrooted_scaling_counterexample`, `coreset_affine_rescaled_counterexample`,
  `coreset_affine_unlifted_counterexample`: Case-1 counterexamples for `main.tex:271, 197`.
- `nondegenerate_witness_all_theorems`: Unconditional non-degenerate witness on `d = 2, n = 3`.
-/

public section

namespace Papers.arxiv_2002_06296

open scoped ENNReal Matrix RealInnerProductSpace

noncomputable section

/-! ### Multi-sampler concentration: Lemmas 7 and 8 (`main.tex:565-588`) -/

/-- Lower bound `3 ln(2 / δ) ≤ m` shared by both `sampleSize` and `sampleSizeLog`. -/
private theorem three_log_two_div_delta_le_of_m {d m : ℕ} {ε δ : ℝ}
    (hd : 1 ≤ d) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hm : 3 * (d : ℝ) / ε ^ 2 * (Real.logb 2 (d : ℝ) + Real.log (2 / δ)) ≤ (m : ℝ)) :
    3 * Real.log (2 / δ) ≤ (m : ℝ) := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlogb_nn : 0 ≤ Real.logb 2 (d : ℝ) := by
    change 0 ≤ Real.log (d : ℝ) / Real.log 2
    exact div_nonneg (Real.log_nonneg hd1) (Real.log_pos (by norm_num)).le
  have hlog_pos : 0 < Real.log (2 / δ) := Real.log_pos (by
    rw [one_lt_div hδ0]; linarith)
  have hε2_le : ε ^ 2 ≤ 1 := by nlinarith
  have hcoef : (3 : ℝ) ≤ 3 * (d : ℝ) / ε ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hε0)]
    nlinarith
  calc
    3 * Real.log (2 / δ) ≤ 3 * (d : ℝ) / ε ^ 2 * Real.log (2 / δ) :=
      mul_le_mul_of_nonneg_right hcoef hlog_pos.le
    _ ≤ 3 * (d : ℝ) / ε ^ 2 * (Real.logb 2 (d : ℝ) + Real.log (2 / δ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ (m : ℝ) := hm

/-- **Lemma 7 (`lem:atLeastM`, `main.tex:565-573`)** on the infinite-stream measure:
for any `d ≥ 1`, `ε ∈ (0, 1]`, `δ ∈ (0, 1)`, `A_n ≠ 0`, and `m ≥ 3 d ε⁻² (log₂ d + ln(2 / δ))`
(holding for both `sampleSize` and `sampleSizeLog`), `Pr(|Γ_n| ≥ m) ≥ 1 - δ / 2`. -/
theorem prob_singleton_count_ge_m {d n m : ℕ} (hd : 1 ≤ d)
    (a : ℕ → EuclideanSpace ℝ (Fin d)) (hA : prefixMatrix a n ≠ 0) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hm : 3 * (d : ℝ) / ε ^ 2 * (Real.logb 2 (d : ℝ) + Real.log (2 / δ)) ≤ (m : ℝ)) :
    1 - δ / 2 ≤
      (streamMeasure (8 * m) { ω | m ≤ (singletonSamplers a (tapeOf ω) n).card }).toReal := by
  classical
  let k := 8 * m
  have hpre_eq : { ω | m ≤ (singletonSamplers a (tapeOf ω) n).card } =
      survivalGrid a k n ⁻¹' { g | m ≤ (gridSingletons g).card } := by
    ext ω
    simp [singletonSamplers_eq_gridSingletons]
  rw [hpre_eq, streamMeasure_preimage_survivalGrid]
  let P := bernoulliGridPMF a k n
  let Good : Set ((Fin k × Fin n) → Bool) := { g | m ≤ (gridSingletons g).card }
  suffices hbad : (P.toOuterMeasure Goodᶜ).toReal ≤ δ / 2 by
    linarith [Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl P Good]
  let score : Fin k → (Fin n → Bool) → ℝ := fun _ b ↦
    if (keptSet b).card = 1 then 1 else 0
  have hscore_icc : ∀ (y : Fin k) (b : Fin n → Bool),
      b ∈ (singleSamplerPMF a n).support → score y b ∈ Set.Icc (0 : ℝ) 1 := by
    intro y b _
    dsimp only [score]
    split_ifs <;> simp
  have hmean_ge : (8 * (m : ℝ) / 3) ≤
      ∑ y : Fin k, ∑ b : Fin n → Bool, (singleSamplerPMF a n b).toReal * score y b := by
    have hsingle_mean : ∀ y : Fin k,
        (1 / 3 : ℝ) ≤ ∑ b : Fin n → Bool, (singleSamplerPMF a n b).toReal * score y b := by
      intro y
      have heq : ∑ b : Fin n → Bool, (singleSamplerPMF a n b).toReal * score y b =
          ((singleSamplerPMF a n).toOuterMeasure { b | (keptSet b).card = 1 }).toReal := by
        rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
        rfl
      rw [heq, prob_singleton_eq_emptyProb a hA]
      exact prob_singleton_ge_one_third a hA
    calc
      8 * (m : ℝ) / 3 = ∑ _y : Fin k, (1 / 3 : ℝ) := by
        simp [k]; ring
      _ ≤ ∑ y : Fin k, ∑ b : Fin n → Bool, (singleSamplerPMF a n b).toReal * score y b :=
        Finset.sum_le_sum fun y _ ↦ hsingle_mean y
  have hchern := Cslib.Probability.PMF.pi_sum_le_one_sub_mul
    (p := fun _ : Fin k ↦ singleSamplerPMF a n) score hscore_icc hmean_ge
    (by norm_num : (0 : ℝ) ≤ 5 / 8)
  have hsub : Goodᶜ ⊆ { g | gridRow g ∈
      { r : Fin k → Fin n → Bool |
        ∑ y : Fin k, score y (r y) ≤ (1 - 5 / 8) * (8 * (m : ℝ) / 3) } } := by
    intro g hg
    have hlt : (gridSingletons g).card < m := by
      simpa [Good, Set.mem_compl_iff] using hg
    have hsum_card : ∑ y : Fin k, score y (gridRow g y) = ((gridSingletons g).card : ℝ) := by
      rw [card_gridSingletons_eq_sum]
    have hm_eq : (1 - 5 / 8 : ℝ) * (8 * (m : ℝ) / 3) = (m : ℝ) := by ring
    simp only [Set.mem_ofPred_eq, hsum_card, hm_eq]
    exact_mod_cast hlt.le
  have hprob_le : (P.toOuterMeasure Goodᶜ).toReal ≤
      Real.exp (-((5 / 8 : ℝ) ^ 2 * (8 * (m : ℝ) / 3) / 2)) := by
    calc
      (P.toOuterMeasure Goodᶜ).toReal
        ≤ (P.toOuterMeasure { g | gridRow g ∈ { r : Fin k → Fin n → Bool |
            ∑ y : Fin k, score y (r y) ≤ (1 - 5 / 8) * (8 * (m : ℝ) / 3) } }).toReal :=
          Cslib.Probability.PMF.toOuterMeasure_toReal_mono P hsub
      _ = ((Cslib.Probability.PMF.pi (fun _ : Fin k ↦ singleSamplerPMF a n)).toOuterMeasure
            { r : Fin k → Fin n → Bool |
              ∑ y : Fin k, score y (r y) ≤ (1 - 5 / 8) * (8 * (m : ℝ) / 3) }).toReal := by
          rw [bernoulliGridPMF_toOuterMeasure_eq_pi_rows]
      _ ≤ Real.exp (-((5 / 8 : ℝ) ^ 2 * (8 * (m : ℝ) / 3) / 2)) := hchern
  have hm3 := three_log_two_div_delta_le_of_m hd hε0 hε1 hδ0 hδ1 hm
  have hlog_pos : 0 < Real.log (2 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  calc
    (P.toOuterMeasure Goodᶜ).toReal
      ≤ Real.exp (-((5 / 8 : ℝ) ^ 2 * (8 * (m : ℝ) / 3) / 2)) := hprob_le
    _ ≤ Real.exp (-Real.log (2 / δ)) := Real.exp_le_exp.mpr (by linarith)
    _ = δ / 2 := by
        rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]

/-- **Lemma 8 (`lem:space`, `main.tex:578-588`)** on the infinite-stream measure:
the aggregate stored rows across all `8 m` samplers satisfy `X_n < 16 m` (and total algorithm
row space `< 16 m + 2 d`, independent of `n`) with probability at least `1 - δ / 2`. -/
theorem prob_total_rows_lt_sixteen_m {d n m : ℕ} (hd : 1 ≤ d)
    (a : ℕ → EuclideanSpace ℝ (Fin d)) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hm : 3 * (d : ℝ) / ε ^ 2 * (Real.logb 2 (d : ℝ) + Real.log (2 / δ)) ≤ (m : ℝ)) :
    1 - δ / 2 ≤
      (streamMeasure (8 * m)
        { ω | totalStoredRows a (tapeOf ω) n < 16 * m ∧
          ((svdStreamingAlgorithm gramSensitivity (tapeOf ω)).state
            (streamPrefixList a n)).totalRowSpace < 16 * m + 2 * d }).toReal := by
  classical
  let k := 8 * m
  have hpre_eq :
      { ω | totalStoredRows a (tapeOf ω) n < 16 * m ∧
          ((svdStreamingAlgorithm gramSensitivity (tapeOf ω)).state
            (streamPrefixList a n)).totalRowSpace < 16 * m + 2 * d } =
      survivalGrid a k n ⁻¹' { g | gridTotalRows g < 16 * m } := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, svdStreamingAlgorithm_totalRowSpace,
      totalStoredRows_eq_gridTotalRows]
    omega
  rw [hpre_eq, streamMeasure_preimage_survivalGrid]
  let P := bernoulliGridPMF a k n
  let Good : Set ((Fin k × Fin n) → Bool) := { g | gridTotalRows g < 16 * m }
  suffices hbad : (P.toOuterMeasure Goodᶜ).toReal ≤ δ / 2 by
    linarith [Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl P Good]
  let score : (Fin k × Fin n) → Bool → ℝ := fun _ b ↦ if b then 1 else 0
  have hscore_icc : ∀ (p : Fin k × Fin n) (b : Bool),
      b ∈ (bernoulliEntryPMF a n p.2).support → score p b ∈ Set.Icc (0 : ℝ) 1 := by
    intro _ b _
    cases b <;> simp [score]
  have hmean_le :
      ∑ p : Fin k × Fin n, ∑ b : Bool, (bernoulliEntryPMF a n p.2 b).toReal * score p b ≤
        (8 * (m : ℝ)) := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ y : Fin k,
        ∑ i : Fin n, ∑ b : Bool, (bernoulliEntryPMF a n i b).toReal * score (y, i) b ≤ 1 := by
      intro y
      have heq : ∑ i : Fin n, ∑ b : Bool, (bernoulliEntryPMF a n i b).toReal * score (y, i) b =
          ∑ i : Fin n, keepThreshold a n i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [score, bernoulliEntryPMF_true_toReal]
      rw [heq, ← expected_sampler_card_eq_sum_thresholds]
      exact expected_sampler_card_le_one a
    calc
      ∑ y : Fin k, ∑ i : Fin n,
          ∑ b : Bool, (bernoulliEntryPMF a n i b).toReal * score (y, i) b
        ≤ ∑ _y : Fin k, (1 : ℝ) := Finset.sum_le_sum fun y _ ↦ hinner y
      _ = 8 * (m : ℝ) := by simp [k]
  have hchern := Cslib.Probability.PMF.pi_sum_ge_one_add_mul
    (p := fun p : Fin k × Fin n ↦ bernoulliEntryPMF a n p.2) score hscore_icc hmean_le
    (by norm_num : (0 : ℝ) ≤ 1)
  have hsub : Goodᶜ ⊆ { g | (1 + (1 : ℝ)) * (8 * (m : ℝ)) ≤
      ∑ p : Fin k × Fin n, score p (g p) } := by
    intro g hg
    have hge : 16 * m ≤ gridTotalRows g := by
      simpa [Good, Set.mem_compl_iff] using hg
    have hsum_eq : ∑ p : Fin k × Fin n, score p (g p) = (gridTotalRows g : ℝ) := by
      rw [Fintype.sum_prod_type, gridTotalRows_eq_sum, Nat.cast_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [card_keptSet_eq_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by simp [score, gridRow_apply]
    simp only [Set.mem_ofPred_eq, hsum_eq]
    have hgeR : (16 : ℝ) * (m : ℝ) ≤ (gridTotalRows g : ℝ) := by exact_mod_cast hge
    linarith
  have hm3 := three_log_two_div_delta_le_of_m hd hε0 hε1 hδ0 hδ1 hm
  have hlog_pos : 0 < Real.log (2 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  calc
    (P.toOuterMeasure Goodᶜ).toReal
      ≤ (P.toOuterMeasure { g | (1 + (1 : ℝ)) * (8 * (m : ℝ)) ≤
          ∑ p : Fin k × Fin n, score p (g p) }).toReal :=
        Cslib.Probability.PMF.toOuterMeasure_toReal_mono P hsub
    _ ≤ Real.exp (-((1 : ℝ) ^ 2 * (8 * (m : ℝ)) / (2 + 1))) := by
        simpa only [P, bernoulliGridPMF_eq_pi] using hchern
    _ ≤ Real.exp (-Real.log (2 / δ)) := Real.exp_le_exp.mpr (by linarith)
    _ = δ / 2 := by
        rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]

/-! ### Conditional i.i.d. disintegration and Main Theorems (Theorems 4 and 1) -/

/-- Exact fiber disintegration over the set `G` of singleton samplers: conditioned on
`gridSingletons g = G`, the `|G|` retained row indices are i.i.d. draws from `sensitivityPMF`. -/
private theorem grid_disintegration_event {d k n : ℕ}
    (a : ℕ → EuclideanSpace ℝ (Fin d)) (hA : prefixMatrix a n ≠ 0) (G : Finset (Fin k))
    (E : Set (Fin G.card → Fin n)) :
    let eG : Fin G.card ≃ G := (Fintype.equivFinOfCardEq (Fintype.card_coe G)).symm
    let ind : Fin n → (Fin n → Bool) := fun i j ↦ decide (j = i)
    ((bernoulliGridPMF a k n).toOuterMeasure
      { g | gridSingletons g = G ∧
        ∃ idx ∈ E, ∀ j : Fin G.card, gridRow g (eG j).1 = ind (idx j) }).toReal =
      (emptyProb a n ^ G.card * (1 - emptyProb a n) ^ (k - G.card)) *
        ((Cslib.Probability.PMF.pi
          (fun _ : Fin G.card ↦ sensitivityPMF (prefixMatrix a n) hA)).toOuterMeasure
            E).toReal := by
  classical
  intro eG ind
  let A := prefixMatrix a n
  have hind_inj : Function.Injective ind := by
    intro i1 i2 h
    have h1 := congrFun h i1
    simpa [ind] using h1.symm
  let nonSing : Finset (Fin n → Bool) := Finset.univ.filter fun b ↦ (keptSet b).card ≠ 1
  have hnonSing_sum : ∑ b ∈ nonSing, (singleSamplerPMF a n b).toReal = 1 - emptyProb a n := by
    have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
      (singleSamplerPMF a n) { b | (keptSet b).card = 1 }
    rw [prob_singleton_eq_emptyProb a hA] at hcompl
    have heq : ((singleSamplerPMF a n).toOuterMeasure { b | (keptSet b).card = 1 }ᶜ).toReal =
        ∑ b ∈ nonSing, (singleSamplerPMF a n b).toReal := by
      rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite, Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hb : (keptSet b).card = 1 <;> simp [hb]
    linarith
  -- Compute exact probability of the fiber for each fixed `idx : Fin G.card → Fin n`.
  have hfiber : ∀ idx : Fin G.card → Fin n,
      ∑ g ∈ Finset.univ.filter (fun g : (Fin k × Fin n) → Bool ↦
          gridSingletons g = G ∧ ∀ j : Fin G.card, gridRow g (eG j).1 = ind (idx j)),
        (bernoulliGridPMF a k n g).toReal =
      (emptyProb a n ^ G.card * (1 - emptyProb a n) ^ (k - G.card)) *
        ((Cslib.Probability.PMF.pi (fun _ : Fin G.card ↦ sensitivityPMF A hA)) idx).toReal := by
    intro idx
    let allowed : Fin k → Finset (Fin n → Bool) := fun y ↦
      if hy : y ∈ G then {ind (idx (eG.symm ⟨y, hy⟩))} else nonSing
    let eCur : ((Fin k × Fin n) → Bool) ≃ (Fin k → Fin n → Bool) := Equiv.curry _ _ _
    have hrow_eq : ∀ g y, eCur g y = gridRow g y :=
      fun g y ↦ funext fun i ↦ (gridRow_apply g y i).symm
    have hmem_pi : ∀ g : (Fin k × Fin n) → Bool,
        (gridSingletons g = G ∧ ∀ j : Fin G.card, gridRow g (eG j).1 = ind (idx j)) ↔
          eCur g ∈ Fintype.piFinset allowed := by
      intro g
      simp only [Fintype.mem_piFinset, allowed]
      constructor
      · rintro ⟨hG, hidx⟩ y
        by_cases hy : y ∈ G
        · simp only [hy, ↓reduceDIte, Finset.mem_singleton]
          have h := hidx (eG.symm ⟨y, hy⟩)
          rw [hrow_eq]
          simpa using h
        · simp only [hy, ↓reduceDIte, nonSing, Finset.mem_filter, Finset.mem_univ, true_and]
          have hnot : y ∉ gridSingletons g := by rwa [hG]
          rw [hrow_eq]
          simpa [mem_gridSingletons_iff] using hnot
      · intro hall
        have hidx : ∀ j : Fin G.card, gridRow g (eG j).1 = ind (idx j) := by
          intro j
          have hj := hall (eG j).1
          simp only [(eG j).2, ↓reduceDIte, Finset.mem_singleton] at hj
          rw [hrow_eq] at hj
          simpa using hj
        refine ⟨?_, hidx⟩
        ext y
        simp only [mem_gridSingletons_iff]
        constructor
        · intro hc1
          by_contra hy
          have hny := hall y
          simp only [hy, ↓reduceDIte, nonSing, Finset.mem_filter, Finset.mem_univ, true_and] at hny
          rw [hrow_eq] at hny
          exact hny hc1
        · intro hy
          have h := hidx (eG.symm ⟨y, hy⟩)
          have hk : keptSet (ind (idx (eG.symm ⟨y, hy⟩))) = {idx (eG.symm ⟨y, hy⟩)} := by
            ext l; simp [mem_keptSet_iff, ind]
          have hrow : gridRow g y = ind (idx (eG.symm ⟨y, hy⟩)) := by simpa using h
          rw [hrow, hk, Finset.card_singleton]
    have hsum_pi :
        ∑ g ∈ Finset.univ.filter (fun g : (Fin k × Fin n) → Bool ↦
            gridSingletons g = G ∧ ∀ j : Fin G.card, gridRow g (eG j).1 = ind (idx j)),
          (bernoulliGridPMF a k n g).toReal =
        ∑ r ∈ Fintype.piFinset allowed, ∏ y : Fin k, (singleSamplerPMF a n (r y)).toReal := by
      refine Finset.sum_bij (fun g _ ↦ eCur g)
        (fun g hg ↦ (hmem_pi g).mp (Finset.mem_filter.mp hg).2)
        (fun g1 _ g2 _ h ↦ eCur.injective h)
        (fun r hr ↦ ⟨eCur.symm r, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (hmem_pi _).mpr (by simpa using hr)⟩, by simp⟩)
        (fun g _ ↦ by
          rw [bernoulliGridPMF_eq_prod_rows, ENNReal.toReal_prod]
          refine Finset.prod_congr rfl fun y _ ↦ ?_
          rw [hrow_eq])
    rw [hsum_pi, ← Finset.prod_univ_sum (t := allowed)
      (f := fun _ b ↦ (singleSamplerPMF a n b).toReal)]
    rw [← Finset.prod_mul_prod_compl G]
    have hprod_in : ∏ y ∈ G, ∑ b ∈ allowed y, (singleSamplerPMF a n b).toReal =
        emptyProb a n ^ G.card *
          ((Cslib.Probability.PMF.pi (fun _ : Fin G.card ↦ sensitivityPMF A hA)) idx).toReal := by
      have hsub_prod : ∏ y ∈ G, ∑ b ∈ allowed y, (singleSamplerPMF a n b).toReal =
          ∏ j : Fin G.card,
            (emptyProb a n * (sensitivityPMF A hA (idx j)).toReal) := by
        rw [← Finset.prod_attach G]
        refine Fintype.prod_equiv eG.symm _ _ fun ⟨y, hy⟩ ↦ ?_
        simp only [allowed, hy, ↓reduceDIte, Finset.sum_singleton]
        rw [singleSamplerPMF_singleton_toReal a hA, sensitivityPMF_toReal]
      rw [hsub_prod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
    have hprod_out : ∏ y ∈ Gᶜ, ∑ b ∈ allowed y, (singleSamplerPMF a n b).toReal =
        (1 - emptyProb a n) ^ (k - G.card) := by
      have hterm : ∀ y ∈ Gᶜ,
          ∑ b ∈ allowed y, (singleSamplerPMF a n b).toReal = 1 - emptyProb a n := by
        intro y hy
        have hny : y ∉ G := Finset.mem_compl.mp hy
        simp only [allowed, hny, ↓reduceDIte]
        exact hnonSing_sum
      rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_compl, Fintype.card_fin]
    rw [hprod_in, hprod_out]
    ring
  -- Disjoint union of fibers over `idx ∈ E`.
  let sE : Finset (Fin G.card → Fin n) := Finset.univ.filter fun idx ↦ idx ∈ E
  let fib : (Fin G.card → Fin n) → Finset ((Fin k × Fin n) → Bool) := fun idx ↦
    Finset.univ.filter fun g ↦
      gridSingletons g = G ∧ ∀ j : Fin G.card, gridRow g (eG j).1 = ind (idx j)
  have hdisj : (sE : Set (Fin G.card → Fin n)).PairwiseDisjoint fib := by
    intro idx1 _ idx2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro g h1 h2
    apply hne
    funext j
    have hg1 := (Finset.mem_filter.mp h1).2.2 j
    have hg2 := (Finset.mem_filter.mp h2).2.2 j
    exact hind_inj (hg1.symm.trans hg2)
  have hbiUnion :
      Finset.univ.filter (fun g : (Fin k × Fin n) → Bool ↦
          gridSingletons g = G ∧
            ∃ idx ∈ E, ∀ j : Fin G.card, gridRow g (eG j).1 = ind (idx j)) =
      sE.biUnion fib := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, sE, fib]
    exact ⟨fun ⟨hG, idx, hE, hrows⟩ ↦ ⟨idx, hE, hG, hrows⟩,
      fun ⟨idx, hE, hG, hrows⟩ ↦ ⟨hG, idx, hE, hrows⟩⟩
  rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite,
    Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
  have hlhs_eq :
      ∑ g : (Fin k × Fin n) → Bool, (bernoulliGridPMF a k n g).toReal *
          (if g ∈ { g | gridSingletons g = G ∧
            ∃ idx ∈ E, ∀ j : Fin G.card, gridRow g (eG j).1 = ind (idx j) } then (1 : ℝ) else 0) =
        ∑ g ∈ sE.biUnion fib, (bernoulliGridPMF a k n g).toReal := by
    rw [← hbiUnion, Finset.sum_filter]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    by_cases hg : gridSingletons g = G ∧
        ∃ idx ∈ E, ∀ j : Fin G.card, gridRow g (eG j).1 = ind (idx j) <;>
      simp [hg]
  rw [hlhs_eq, Finset.sum_biUnion hdisj]
  simp only [fib]
  simp_rw [hfiber]
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  by_cases hidx : idx ∈ E <;> simp [hidx, A]

/-- **Core streaming coreset theorem (general `m`)**: for any `d ≥ 1`, `ε ∈ (0, 1]`, `δ ∈ (0, 1)`,
nonzero prefix `A_n = prefixMatrix a n ≠ 0`, and any `m ≥ 3 d ε⁻² (log₂ d + ln(2 / δ))`, running
Algorithm 2 with `8 m` samplers on `streamMeasure (8 * m)` yields:
1. a linear `ε`-coreset and weighted subset of `A_n` with probability at least `1 - δ`;
2. total stored row space `< 16 m + 2 d` (independent of `n`) with probability at least `1 - δ / 2`.
-/
theorem streaming_coreset_prob_of_ge {d n m : ℕ} (hd : 1 ≤ d)
    (a : ℕ → EuclideanSpace ℝ (Fin d)) (hA : prefixMatrix a n ≠ 0) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hm : 3 * (d : ℝ) / ε ^ 2 * (Real.logb 2 (d : ℝ) + Real.log (2 / δ)) ≤ (m : ℝ)) :
    1 - δ ≤
      (streamMeasure (8 * m)
        { ω | IsLinearSVDCoreset (prefixMatrix a n) ε (streamingCoresetMatrix a (tapeOf ω) n) ∧
          IsWeightedSubset (prefixMatrix a n) (streamingCoresetMatrix a (tapeOf ω) n) ∧
          IsWeightedLinearSVDCoreset (prefixMatrix a n) ε
            (streamingCoresetPoints a (tapeOf ω) n)
            (streamingCoresetWeights a (tapeOf ω) n) }).toReal ∧
    1 - δ / 2 ≤
      (streamMeasure (8 * m)
        { ω | ((svdStreamingAlgorithm gramSensitivity (tapeOf ω)).state
          (streamPrefixList a n)).totalRowSpace < 16 * m + 2 * d }).toReal := by
  classical
  let k := 8 * m
  let A := prefixMatrix a n
  have hspace_full := prob_total_rows_lt_sixteen_m (n := n) hd a hε0 hε1 hδ0 hδ1 hm
  have hspace :
      1 - δ / 2 ≤
        (streamMeasure k
          { ω | ((svdStreamingAlgorithm gramSensitivity (tapeOf ω)).state
            (streamPrefixList a n)).totalRowSpace < 16 * m + 2 * d }).toReal := by
    refine hspace_full.trans ?_
    exact ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _)
      (MeasureTheory.measure_mono fun ω hω ↦ hω.2)
  refine ⟨?_, hspace⟩
  let ind : Fin n → (Fin n → Bool) := fun i j ↦ decide (j = i)
  let GoodIdx (q : ℕ) : Set (Fin q → Fin n) :=
    { idx | IsLinearSVDCoreset A ε (coresetSampleMatrix A idx) ∧
      IsWeightedSubset A (coresetSampleMatrix A idx) ∧
      IsWeightedLinearSVDCoreset A ε (fun j ↦ rowVec A (idx j)) (coresetSampleWeights A idx) }
  let GoodGrid : Set ((Fin k × Fin n) → Bool) :=
    { g | ∃ G : Finset (Fin k), m ≤ G.card ∧ gridSingletons g = G ∧
      let eG : Fin G.card ≃ G := (Fintype.equivFinOfCardEq (Fintype.card_coe G)).symm
      ∃ idx ∈ GoodIdx G.card, ∀ j : Fin G.card, gridRow g (eG j).1 = ind (idx j) }
  have hsub_omega :
      survivalGrid a k n ⁻¹' GoodGrid ⊆
        { ω | IsLinearSVDCoreset A ε (streamingCoresetMatrix a (tapeOf ω) n) ∧
          IsWeightedSubset A (streamingCoresetMatrix a (tapeOf ω) n) ∧
          IsWeightedLinearSVDCoreset A ε
            (streamingCoresetPoints a (tapeOf ω) n)
            (streamingCoresetWeights a (tapeOf ω) n) } := by
    intro ω ⟨G, _, hGeq, idx, hidx, hrows⟩
    have hsing_eq : singletonSamplers a (tapeOf ω) n = G :=
      (singletonSamplers_eq_gridSingletons a ω).trans hGeq
    subst hsing_eq
    have hidx_eq : ∀ j : Fin (singletonSamplers a (tapeOf ω) n).card,
        singletonRowIndex a (tapeOf ω) n
          ((Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm j) = idx j := by
      intro j
      set y := (Fintype.equivFinOfCardEq
        (Fintype.card_coe (singletonSamplers a (tapeOf ω) n))).symm j
      have hspec := singletonRowIndex_spec a (tapeOf ω) n y
      rw [samplerState_eq_keptSet_survivalGrid] at hspec
      have hrow := hrows j
      have hk : keptSet (ind (idx j)) = {idx j} := by ext l; simp [mem_keptSet_iff, ind]
      have hsingle_eq : ({singletonRowIndex a (tapeOf ω) n y} : Finset (Fin n)) = {idx j} := by
        rw [← hspec, hrow, hk]
      exact Finset.singleton_injective hsingle_eq
    have hpts : streamingCoresetPoints a (tapeOf ω) n = fun j ↦ rowVec A (idx j) := by
      funext j
      rw [streamingCoresetPoints_eq, streamingCoresetPoint_eq, hidx_eq j, rowVec_prefixMatrix]
    have hwts : streamingCoresetWeights a (tapeOf ω) n = coresetSampleWeights A idx := by
      funext j
      rw [streamingCoresetWeights_eq, streamingCoresetWeight_eq, hidx_eq j,
        coresetSampleWeights_apply]
    have hmat : streamingCoresetMatrix a (tapeOf ω) n = coresetSampleMatrix A idx := by
      rw [streamingCoresetMatrix_eq, hpts, hwts, coresetSampleMatrix_eq]
    simpa only [GoodIdx, Set.mem_ofPred_eq, hpts, hwts, hmat] using hidx
  have hstep1 :
      ((bernoulliGridPMF a k n).toOuterMeasure GoodGrid).toReal ≤
        (streamMeasure k
          { ω | IsLinearSVDCoreset A ε (streamingCoresetMatrix a (tapeOf ω) n) ∧
            IsWeightedSubset A (streamingCoresetMatrix a (tapeOf ω) n) ∧
            IsWeightedLinearSVDCoreset A ε
              (streamingCoresetPoints a (tapeOf ω) n)
              (streamingCoresetWeights a (tapeOf ω) n) }).toReal := by
    rw [← streamMeasure_preimage_survivalGrid]
    exact ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _)
      (MeasureTheory.measure_mono hsub_omega)
  -- Sum the conditional disintegration over all `G : Finset (Fin k)` with `m ≤ G.card`.
  let bigG : Finset (Finset (Fin k)) := Finset.univ.filter fun G ↦ m ≤ G.card
  let sliceGood (G : Finset (Fin k)) : Set ((Fin k × Fin n) → Bool) :=
    let eG : Fin G.card ≃ G := (Fintype.equivFinOfCardEq (Fintype.card_coe G)).symm
    { g | gridSingletons g = G ∧
      ∃ idx ∈ GoodIdx G.card, ∀ j : Fin G.card, gridRow g (eG j).1 = ind (idx j) }
  let sliceAll (G : Finset (Fin k)) : Set ((Fin k × Fin n) → Bool) :=
    let eG : Fin G.card ≃ G := (Fintype.equivFinOfCardEq (Fintype.card_coe G)).symm
    { g | gridSingletons g = G ∧
      ∃ idx ∈ (Set.univ : Set (Fin G.card → Fin n)),
        ∀ j : Fin G.card, gridRow g (eG j).1 = ind (idx j) }
  have hslice_ge : ∀ G ∈ bigG,
      (1 - δ / 2) * ((bernoulliGridPMF a k n).toOuterMeasure (sliceAll G)).toReal ≤
        ((bernoulliGridPMF a k n).toOuterMeasure (sliceGood G)).toReal := by
    intro G hG
    have hmG : m ≤ G.card := (Finset.mem_filter.mp hG).2
    have hdGood := grid_disintegration_event a hA G (GoodIdx G.card)
    have hdAll := grid_disintegration_event a hA G Set.univ
    dsimp only [sliceGood, sliceAll]
    rw [hdGood, hdAll]
    have htr_univ :
        ((Cslib.Probability.PMF.pi (fun _ : Fin G.card ↦ sensitivityPMF A hA)).toOuterMeasure
          Set.univ).toReal = 1 := by
      rw [← PMF.toMeasure_apply_eq_toOuterMeasure, MeasureTheory.measure_univ, ENNReal.toReal_one]
    rw [htr_univ, mul_one]
    have hr_le_d : A.rank ≤ d := by
      have := Matrix.rank_le_width A
      simpa [Fintype.card_fin] using this
    have hlogb_nn : 0 ≤ Real.logb 2 (d : ℝ) := by
      change 0 ≤ Real.log (d : ℝ) / Real.log 2
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast hd)) (Real.log_pos (by norm_num)).le
    have hlog_pos : 0 < Real.log (1 / (δ / 2)) := by
      rw [one_div_div]
      exact Real.log_pos (by rw [one_lt_div hδ0]; linarith)
    have hmG_real : 3 * (A.rank : ℝ) / ε ^ 2 *
        (Real.logb 2 (d : ℝ) + Real.log (1 / (δ / 2))) ≤ (G.card : ℝ) := by
      rw [one_div_div]
      have h1 : 3 * (A.rank : ℝ) / ε ^ 2 ≤ 3 * (d : ℝ) / ε ^ 2 := by gcongr
      have hlog2_pos : 0 < Real.log (2 / δ) := by simpa [one_div_div] using hlog_pos
      calc
        3 * (A.rank : ℝ) / ε ^ 2 * (Real.logb 2 (d : ℝ) + Real.log (2 / δ))
          ≤ 3 * (d : ℝ) / ε ^ 2 * (Real.logb 2 (d : ℝ) + Real.log (2 / δ)) :=
            mul_le_mul_of_nonneg_right h1 (by linarith)
        _ ≤ (m : ℝ) := hm
        _ ≤ (G.card : ℝ) := by exact_mod_cast hmG
    have hthm2 := coreset_sampling_prob hd hA hε0 hε1 (by linarith : 0 < δ / 2)
      (by linarith : δ / 2 < 1) hmG_real
    have hcoeff_nn : 0 ≤ emptyProb a n ^ G.card * (1 - emptyProb a n) ^ (k - G.card) :=
      mul_nonneg (pow_nonneg (emptyProb_pos a n).le _)
        (pow_nonneg (sub_nonneg.mpr (emptyProb_le_one a n)) _)
    rw [mul_comm (1 - δ / 2)]
    exact mul_le_mul_of_nonneg_left hthm2 hcoeff_nn
  -- Sum disjoint slices over `G ∈ bigG`.
  have hsum_good :
      ∑ G ∈ bigG, ((bernoulliGridPMF a k n).toOuterMeasure (sliceGood G)).toReal =
        ((bernoulliGridPMF a k n).toOuterMeasure GoodGrid).toReal := by
    simp only [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    by_cases hGmem : gridSingletons g ∈ bigG
    · rw [Finset.sum_eq_single (gridSingletons g)]
      · by_cases hgood : g ∈ sliceGood (gridSingletons g)
        · have hgG : g ∈ GoodGrid := by
            obtain ⟨_, idx, hidx, hrows⟩ := hgood
            exact ⟨gridSingletons g, (Finset.mem_filter.mp hGmem).2, rfl, idx, hidx, hrows⟩
          simp [hgood, hgG]
        · have hgG : g ∉ GoodGrid := by
            rintro ⟨G', _, hEq, idx, hidx, hrows⟩
            subst hEq
            exact hgood ⟨rfl, idx, hidx, hrows⟩
          simp [hgood, hgG]
      · intro G' _ hne
        have hnot : g ∉ sliceGood G' := fun h ↦ hne h.1.symm
        simp [hnot]
      · intro h; exact (h hGmem).elim
    · have hgG : g ∉ GoodGrid := by
        rintro ⟨G', hmG', hEq, _⟩
        exact hGmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq ▸ hmG'⟩)
      simp only [hgG, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun G' hG' ↦ ?_
      have hnot : g ∉ sliceGood G' := fun h ↦ hGmem (h.1 ▸ hG')
      simp [hnot]
  have hsum_all :
      ∑ G ∈ bigG, ((bernoulliGridPMF a k n).toOuterMeasure (sliceAll G)).toReal =
        ((bernoulliGridPMF a k n).toOuterMeasure { g | m ≤ (gridSingletons g).card }).toReal := by
    simp only [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    have hex_idx : ∀ G, gridSingletons g = G → g ∈ sliceAll G := by
      intro G hEq
      subst hEq
      let eG := (Fintype.equivFinOfCardEq (Fintype.card_coe (gridSingletons g))).symm
      have huniq : ∀ j : Fin (gridSingletons g).card,
          ∃ i : Fin n, gridRow g (eG j).1 = ind i := by
        intro j
        have hc : (keptSet (gridRow g (eG j).1)).card = 1 :=
          (mem_gridSingletons_iff g (eG j).1).mp (eG j).2
        obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc
        refine ⟨i, funext fun l ↦ ?_⟩
        have hl : l ∈ keptSet (gridRow g (eG j).1) ↔ l = i := by rw [hi, Finset.mem_singleton]
        simp only [mem_keptSet_iff] at hl
        by_cases hli : l = i
        · rw [hl.mpr hli]
          simp [ind, hli]
        · have hbf : gridRow g (eG j).1 l = false := Bool.eq_false_iff.mpr fun ht ↦ hli (hl.mp ht)
          rw [hbf]
          simp [ind, hli]
      exact ⟨rfl, fun j ↦ (huniq j).choose, Set.mem_univ _, fun j ↦ (huniq j).choose_spec⟩
    by_cases hGmem : gridSingletons g ∈ bigG
    · have hm_le : m ≤ (gridSingletons g).card := (Finset.mem_filter.mp hGmem).2
      rw [Finset.sum_eq_single (gridSingletons g)]
      · simp [hex_idx _ rfl, hm_le]
      · intro G' _ hne
        have hnot : g ∉ sliceAll G' := fun h ↦ hne h.1.symm
        simp [hnot]
      · intro h; exact (h hGmem).elim
    · have hm_not : ¬ m ≤ (gridSingletons g).card := fun hm' ↦
        hGmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩)
      simp only [Set.mem_ofPred_eq, hm_not, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun G' hG' ↦ ?_
      have hnot : g ∉ sliceAll G' := fun h ↦ hGmem (h.1 ▸ hG')
      simp [hnot]
  have hlem7 := prob_singleton_count_ge_m hd a hA hε0 hε1 hδ0 hδ1 hm
  have hlem7_grid :
      1 - δ / 2 ≤
        ((bernoulliGridPMF a k n).toOuterMeasure { g | m ≤ (gridSingletons g).card }).toReal := by
    have hpre : { ω | m ≤ (singletonSamplers a (tapeOf ω) n).card } =
        survivalGrid a k n ⁻¹' { g | m ≤ (gridSingletons g).card } := by
      ext ω; simp [singletonSamplers_eq_gridSingletons]
    rwa [hpre, streamMeasure_preimage_survivalGrid] at hlem7
  have hgood_ge :
      (1 - δ / 2) * (1 - δ / 2) ≤ ((bernoulliGridPMF a k n).toOuterMeasure GoodGrid).toReal := by
    calc
      (1 - δ / 2) * (1 - δ / 2)
        ≤ (1 - δ / 2) * ((bernoulliGridPMF a k n).toOuterMeasure
            { g | m ≤ (gridSingletons g).card }).toReal :=
          mul_le_mul_of_nonneg_left hlem7_grid (by linarith)
      _ = ∑ G ∈ bigG, (1 - δ / 2) * ((bernoulliGridPMF a k n).toOuterMeasure (sliceAll G)).toReal :=
          by rw [← hsum_all, Finset.mul_sum]
      _ ≤ ∑ G ∈ bigG, ((bernoulliGridPMF a k n).toOuterMeasure (sliceGood G)).toReal :=
          Finset.sum_le_sum hslice_ge
      _ = ((bernoulliGridPMF a k n).toOuterMeasure GoodGrid).toReal := hsum_good
  have hsq : 1 - δ ≤ (1 - δ / 2) * (1 - δ / 2) := by nlinarith
  exact (hsq.trans hgood_ge).trans hstep1

/-- **Theorem 4 (`thm:streaming`, `main.tex:485-489`)**: with `m = sampleSize d ε δ`
(`⌈3 d ε⁻² (log₂² d + ln(2 / δ))⌉` from Line 408 of Algorithm 2), for every `d ≥ 1`,
`ε, δ ∈ (0, 1)`, and every nonzero stream prefix `A_n`, Algorithm 2 outputs a weighted-subset
`ε`-coreset for linear hyperplanes with probability at least `1 - δ` while using total row space
`< 16 · sampleSize d ε δ + 2 d = O(d ε⁻² (log₂² d + ln(1 / δ)))` (independent of `n`) with
probability at least `1 - δ / 2`. -/
theorem streaming_coreset_theorem {d n : ℕ} (hd : 1 ≤ d)
    (a : ℕ → EuclideanSpace ℝ (Fin d)) (hA : prefixMatrix a n ≠ 0) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let m := sampleSize d ε δ
    1 - δ ≤
      (streamMeasure (8 * m)
        { ω | IsLinearSVDCoreset (prefixMatrix a n) ε (streamingCoresetMatrix a (tapeOf ω) n) ∧
          IsWeightedSubset (prefixMatrix a n) (streamingCoresetMatrix a (tapeOf ω) n) ∧
          IsWeightedLinearSVDCoreset (prefixMatrix a n) ε
            (streamingCoresetPoints a (tapeOf ω) n)
            (streamingCoresetWeights a (tapeOf ω) n) }).toReal ∧
    1 - δ / 2 ≤
      (streamMeasure (8 * m)
        { ω | ((svdStreamingAlgorithm gramSensitivity (tapeOf ω)).state
          (streamPrefixList a n)).totalRowSpace < 16 * m + 2 * d }).toReal := by
  have hm_le : 3 * (d : ℝ) / ε ^ 2 * (Real.logb 2 (d : ℝ) + Real.log (2 / δ)) ≤
      (sampleSize d ε δ : ℝ) :=
    (le_sampleSizeLog d ε δ).trans (by exact_mod_cast sampleSizeLog_le_sampleSize hd)
  exact streaming_coreset_prob_of_ge hd a hA hε0 hε1.le hδ0 hδ1 hm_le

/-- **Theorem 1 (`main.tex:92-94`)**: using the tighter sample-size parameter
`m = sampleSizeLog d ε δ = ⌈3 d ε⁻² (log₂ d + ln(2 / δ))⌉`, Algorithm 2 maintains a
weighted-subset `ε`-coreset for linear hyperplanes on an infinite stream using only
`O(d ε⁻² (log₂ d + ln(1 / δ)))` rows of memory (independent of `n`). -/
theorem main_theorem_streaming_log_space {d n : ℕ} (hd : 1 ≤ d)
    (a : ℕ → EuclideanSpace ℝ (Fin d)) (hA : prefixMatrix a n ≠ 0) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let m := sampleSizeLog d ε δ
    1 - δ ≤
      (streamMeasure (8 * m)
        { ω | IsLinearSVDCoreset (prefixMatrix a n) ε (streamingCoresetMatrix a (tapeOf ω) n) ∧
          IsWeightedSubset (prefixMatrix a n) (streamingCoresetMatrix a (tapeOf ω) n) ∧
          IsWeightedLinearSVDCoreset (prefixMatrix a n) ε
            (streamingCoresetPoints a (tapeOf ω) n)
            (streamingCoresetWeights a (tapeOf ω) n) }).toReal ∧
    1 - δ / 2 ≤
      (streamMeasure (8 * m)
        { ω | ((svdStreamingAlgorithm gramSensitivity (tapeOf ω)).state
          (streamPrefixList a n)).totalRowSpace < 16 * m + 2 * d }).toReal :=
  streaming_coreset_prob_of_ge hd a hA hε0 hε1.le hδ0 hδ1 (le_sampleSizeLog d ε δ)

/-- **Affine-hyperplane streaming theorem (`main.tex:599`)**: applying Algorithm 2 to the
homogeneously lifted stream `t ↦ liftPoint (a t) ∈ ℝ^{d+1}` yields, for every `n ≥ 1` (even if
`prefixMatrix a n = 0`), a weighted affine `ε`-coreset for `prefixMatrix a n` with probability at
least `1 - δ` and row space `< 16 · sampleSizeLog (d + 1) ε δ + 2 (d + 1)` with probability at
least `1 - δ / 2`. -/
theorem streaming_coreset_affine_theorem {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (a : ℕ → EuclideanSpace ℝ (Fin d)) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let aLift : ℕ → EuclideanSpace ℝ (Fin (d + 1)) := fun t ↦ liftPoint (a t)
    let m := sampleSizeLog (d + 1) ε δ
    1 - δ ≤
      (streamMeasure (8 * m)
        { ω | IsWeightedAffineSVDCoreset (prefixMatrix a n) ε
          (fun j ↦ a (singletonRowIndex aLift (tapeOf ω) n
            ((Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm j)).val)
          (streamingCoresetWeights aLift (tapeOf ω) n) }).toReal := by
  intro aLift m
  have hlift_eq : prefixMatrix aLift n = liftMatrix (prefixMatrix a n) := by
    ext i j
    have hrow := rowVec_liftMatrix (prefixMatrix a n) i
    have hj := congrFun (congrArg WithLp.ofLp hrow) j
    simpa [aLift, rowVec_prefixMatrix, rowVec_apply, prefixMatrix_apply] using hj.symm
  have hne : prefixMatrix aLift n ≠ 0 := by
    rw [hlift_eq]
    exact liftMatrix_ne_zero hn (prefixMatrix a n)
  have hbase := (main_theorem_streaming_log_space (Nat.le_add_left 1 d) aLift hne hε0 hε1 hδ0 hδ1).1
  refine hbase.trans (ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _)
    (MeasureTheory.measure_mono fun ω hω ↦ ?_))
  have hw := hω.2.2
  rw [hlift_eq] at hw
  refine isWeightedAffineSVDCoreset_of_lifted hd (prefixMatrix a n) ε _ _ ?_
  have hpts : (fun j ↦ liftPoint (a (singletonRowIndex aLift (tapeOf ω) n
      ((Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm j)).val)) =
      streamingCoresetPoints aLift (tapeOf ω) n := by
    funext j
    rw [streamingCoresetPoints_eq, streamingCoresetPoint_eq]
  rwa [hpts]

/-! ### Exact per-update operation complexity of Algorithm 2 -/

/-- Exact scalar arithmetic operation count of one update step of Algorithm 2 (`main.tex:423-463`):
- updating `Ψ_n ← Ψ_{n-1} + a_n a_nᵀ`: `d²` scalar ops (`d` row ops);
- invoking Algorithm 1 (`offlineAlgOps d r`): `≤ 3 d³` scalar ops (`O(d²)` row ops);
- inserting `a_n` into all `8 m` samplers: `8 m` pointer insertions;
- computing sensitivities `‖Zᵀ a_i‖²` and filtering all `storedRows` retained rows:
  `storedRows * (d * r)` scalar ops. -/
def streamingUpdateOps (d r m storedRows : ℕ) : ℕ :=
  d ^ 2 + offlineAlgOps d r + 8 * m + storedRows * (d * r)

/-- Exact upper bound on `streamingUpdateOps` when `r ≤ d` and `storedRows < 16 m`:
at most `4 d³ + 8 m + 16 m d²` scalar arithmetic operations. -/
theorem streamingUpdateOps_le {d r m storedRows : ℕ} (hr : r ≤ d) (hsp : storedRows < 16 * m) :
    streamingUpdateOps d r m storedRows ≤ 4 * d ^ 3 + 8 * m + 16 * m * d ^ 2 := by
  have hoff := offlineAlgOps_le hr
  have hd23 : d ^ 2 ≤ d ^ 3 := by
    cases d with
    | zero => simp
    | succ k => exact Nat.pow_le_pow_right (Nat.succ_pos k) (by norm_num)
  have hst : storedRows * (d * r) ≤ 16 * m * d ^ 2 := by
    calc
      storedRows * (d * r) ≤ (16 * m) * (d * d) :=
        Nat.mul_le_mul hsp.le (Nat.mul_le_mul_left d hr)
      _ = 16 * m * d ^ 2 := by rw [sq]
  simp only [streamingUpdateOps]
  omega

/-! ### Case-1 counterexamples for `main.tex:271` and `main.tex:197` -/

private theorem inner_rowVec_e1 {k : ℕ} (M : Matrix (Fin k) (Fin 2) ℝ) (i : Fin k) :
    ⟪rowVec M i, (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))⟫ = M i 0 := by
  rw [inner_rowVec_eq_mulVec]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Counterexample to the literal un-rooted row rescaling `c_j = (t / (m s_A(a_i))) a_i` in
`main.tex:271`: for `A = [[1, 0], [1, 0]] ∈ ℝ^{2 × 2}`, every row has sensitivity `1 / 2` and
total sensitivity `t = 1`. Taking `m = 1` sample with un-rooted weight `t / (m s) = 2` produces
`C = [[2, 0]]`, for which `μ(A, e₁⊥) = 2` while `μ(C, e₁⊥) = 4`, violating `ε`-coreset accuracy
for every `ε < 1`. -/
theorem coreset_unrooted_scaling_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![1, 0]]
    let C : Matrix (Fin 1) (Fin 2) ℝ := ![![2, 0]]
    A.rank = 1 ∧ (∀ i : Fin 2, sensitivity A i = 1 / 2) ∧
      (∀ ε : ℝ, ε < 1 → ¬ IsLinearSVDCoreset A ε C) := by
  intro A C
  let u : Matrix (Fin 2) (Fin 1) ℝ := ![![1 / Real.sqrt 2], ![1 / Real.sqrt 2]]
  let v : Matrix (Fin 2) (Fin 1) ℝ := ![![1], ![0]]
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2_inv : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← sq, inv_pow, hsq2, one_div]
  have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  let hsvd : ThinSVD A 1 := {
    U := u
    singVals := fun _ ↦ Real.sqrt 2
    V := v
    U_orthonormal := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.transpose_apply]
      fin_cases i; fin_cases j
      have hu0 : u 0 0 = (Real.sqrt 2)⁻¹ := by simp [u]
      have hu1 : u 1 0 = (Real.sqrt 2)⁻¹ := by simp [u]
      simp only [Fin.zero_eta, Matrix.one_apply_eq]
      rw [hu0, hu1, hsq2_inv]
      norm_num
    V_orthonormal := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.transpose_apply]
      fin_cases i; fin_cases j
      simp [v]
    singVals_pos := fun _ ↦ Real.sqrt_pos.mpr (by norm_num)
    singVals_antitone := fun _ _ _ ↦ le_rfl
    factor_eq := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.mul_apply, Fin.sum_univ_one,
        Matrix.transpose_apply]
      fin_cases i <;> fin_cases j <;> simp [A, u, v, hsq2_ne]
  }
  have hrank : A.rank = 1 := rank_eq_of_thinSVD hsvd
  have hsens : ∀ i : Fin 2, sensitivity A i = 1 / 2 := by
    intro i
    rw [sensitivity_eq_sum_sq_row hsvd i, Fin.sum_univ_one]
    fin_cases i <;> simp [hsvd, u, inv_pow, hsq2]
  refine ⟨hrank, hsens, fun ε hε hcore ↦ ?_⟩
  let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he1 : ‖e1‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e1, Fin.sum_univ_two]
  have he1_ne : e1 ≠ 0 := by intro h0; simp [h0] at he1
  have hbound :=
    (isLinearSVDCoreset_iff.mp hcore) (perpHyperplane e1) (isLinearHyperplane_perpHyperplane he1_ne)
  rw [sqDistMat_perpHyperplane A he1, sqDistMat_perpHyperplane C he1] at hbound
  simp only [e1, inner_rowVec_e1, Fin.sum_univ_two, Fin.sum_univ_one] at hbound
  simp only [A, C, Matrix.cons_val_zero, Matrix.cons_val_one] at hbound
  norm_num at hbound
  linarith

/-- Counterexample showing that a rescaled-row matrix (even with the square-root scaling `√(n/m)`)
fails for affine hyperplanes (`main.tex:197`): for `A = [[1, 0], [1, 0]]` and `C = [[√2, 0]]`,
the affine hyperplane `S = {x | x₀ = 1}` gives `μ(A, S) = 0` while `μ(C, S) = (√2 - 1)² > 0`,
so `C` is not an affine `ε`-coreset for any `ε`. -/
theorem coreset_affine_rescaled_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![1, 0]]
    let C : Matrix (Fin 1) (Fin 2) ℝ := ![![Real.sqrt 2, 0]]
    ∀ ε : ℝ, ¬ IsAffineSVDCoreset A ε C := by
  intro A C ε hcore
  let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he1 : ‖e1‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e1, Fin.sum_univ_two]
  have hbound :=
    (isAffineSVDCoreset_iff.mp hcore) (affineHyperplane e1 1)
      (isAffineHyperplane_affineHyperplane he1 1)
  rw [sqDistMat_eq_sum A, sqDistMat_eq_sum C] at hbound
  simp only [sqDistPt_affineHyperplane he1 1, Fin.sum_univ_two, Fin.sum_univ_one] at hbound
  simp only [e1, inner_rowVec_e1] at hbound
  simp only [A, C, Matrix.cons_val_zero, Matrix.cons_val_one] at hbound
  have hgt : (1 : ℝ) < Real.sqrt 2 := by
    have : (1 : ℝ) ^ 2 < (Real.sqrt 2) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hCpos : 0 < (Real.sqrt 2 - 1) ^ 2 := sq_pos_of_pos (by linarith)
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    zero_sub, abs_neg, abs_of_pos hCpos, mul_zero] at hbound
  linarith

/-- Counterexample showing that unlifted linear sensitivities cannot produce an affine coreset even
with weighted points: for `A = [[1, 0], [0, 0]]`, the zero row has linear sensitivity `0` (so is
never sampled), while for `S = {x | x₀ = 1}` we have `μ(A, S) = 1` whereas any weighted copy of
only the first row `[1, 0]` gives `μ((Q, w), S) = 0`. -/
theorem coreset_affine_unlifted_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![0, 0]]
    sensitivity A 1 = 0 ∧
      ∀ (m : ℕ) (w : Fin m → ℝ) (ε : ℝ), ε < 1 →
        ¬ IsWeightedAffineSVDCoreset A ε (fun _ ↦ rowVec A 0) w := by
  intro A
  have hrow1 : A 1 = 0 := by ext j; fin_cases j <;> simp [A]
  refine ⟨sensitivity_eq_zero_of_row_eq_zero A 1 hrow1, fun m w ε hε hcore ↦ ?_⟩
  let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he1 : ‖e1‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e1, Fin.sum_univ_two]
  have hbound :=
    (isWeightedAffineSVDCoreset_iff.mp hcore) (affineHyperplane e1 1)
      (isAffineHyperplane_affineHyperplane he1 1)
  rw [sqDistMat_eq_sum A, sqDistWeighted_eq_sum] at hbound
  simp only [sqDistPt_affineHyperplane he1 1, Fin.sum_univ_two] at hbound
  simp only [e1, inner_rowVec_e1] at hbound
  simp only [A, Matrix.cons_val_zero, Matrix.cons_val_one] at hbound
  norm_num at hbound
  linarith

/-! ### Unconditional non-degenerate joint-hypothesis witness for Theorems 1–4 -/

/-- Non-degenerate rank-2 witness stream in `ℝ²` (`a 0 = [1, 0]`, `a 1 = [0, 1]`, `a 2 = [1, 1]`,
`ε = 1 / 2`, `δ = 1 / 2`) jointly satisfying every hypothesis of Theorems 1, 2, 3, and 4 under
standard Lean axioms. -/
theorem nondegenerate_witness_all_theorems :
    let a : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦
      match t with
      | 0 => WithLp.toLp 2 ![1, 0]
      | 1 => WithLp.toLp 2 ![0, 1]
      | _ => WithLp.toLp 2 ![1, 1]
    let A := prefixMatrix a 3
    let ε : ℝ := 1 / 2
    let δ : ℝ := 1 / 2
    A ≠ 0 ∧ A.rank = 2 ∧
      (∃ Z : Matrix (Fin 2) (Fin 2) ℝ,
        IsOfflineOutput (Aᵀ * A) 2 Z ∧
        ∀ i : Fin 3, sensitivity A i = ‖rowVec (A * Z) i‖ ^ 2) ∧
      (1 - δ ≤ (streamMeasure (8 * sampleSize 2 ε δ)
        { ω | IsLinearSVDCoreset A ε (streamingCoresetMatrix a (tapeOf ω) 3) ∧
          IsWeightedSubset A (streamingCoresetMatrix a (tapeOf ω) 3) ∧
          IsWeightedLinearSVDCoreset A ε
            (streamingCoresetPoints a (tapeOf ω) 3)
            (streamingCoresetWeights a (tapeOf ω) 3) }).toReal) ∧
      (1 - δ ≤ (streamMeasure (8 * sampleSizeLog 2 ε δ)
        { ω | IsLinearSVDCoreset A ε (streamingCoresetMatrix a (tapeOf ω) 3) ∧
          IsWeightedSubset A (streamingCoresetMatrix a (tapeOf ω) 3) ∧
          IsWeightedLinearSVDCoreset A ε
            (streamingCoresetPoints a (tapeOf ω) 3)
            (streamingCoresetWeights a (tapeOf ω) 3) }).toReal) := by
  intro a A ε δ
  have hne : A ≠ 0 := by
    intro h0
    have h := congrFun (congrFun h0 0) 0
    simp [A, a, prefixMatrix_apply] at h
  have hrank : A.rank = 2 := by
    have hle : A.rank ≤ 2 := by
      have := Matrix.rank_le_width A
      simpa [Fintype.card_fin] using this
    have hgram : Aᵀ * A = Matrix.of ![![2, 1], ![1, 2]] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A, a, Matrix.mul_apply, Fin.sum_univ_three, prefixMatrix_apply] <;> norm_num
    have hinj : Function.Injective (Aᵀ * A).mulVecLin := by
      intro x y hxy
      have h0 := congrFun hxy 0
      have h1 := congrFun hxy 1
      simp only [Matrix.mulVecLin_apply, hgram, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      ext i
      fin_cases i
      · simp only [Fin.zero_eta]; linarith
      · simp only [Fin.mk_one]; linarith
    have hge : 2 ≤ (Aᵀ * A).rank := by
      change 2 ≤ Module.finrank ℝ (LinearMap.range (Aᵀ * A).mulVecLin)
      rw [LinearMap.finrank_range_of_inj hinj]
      simp
    rw [rank_transpose_mul_self] at hge
    omega
  obtain ⟨Z, hZ⟩ := exists_offlineOutput A
  have hZ2 : ∃ Z' : Matrix (Fin 2) (Fin 2) ℝ,
      IsOfflineOutput (Aᵀ * A) 2 Z' ∧ ∀ i : Fin 3, sensitivity A i = ‖rowVec (A * Z') i‖ ^ 2 := by
    refine ⟨Z.submatrix id (Fin.cast hrank.symm), ?_, ?_⟩
    · rcases (isOfflineOutput_iff.mp hZ) with ⟨svd, hsvd⟩
      refine isOfflineOutput_iff.mpr ⟨{
        U := svd.U.submatrix id (Fin.cast hrank.symm)
        singVals := fun k ↦ svd.singVals (Fin.cast hrank.symm k)
        V := svd.V.submatrix id (Fin.cast hrank.symm)
        U_orthonormal := by
          ext i j
          have h := congrFun (congrFun svd.U_orthonormal (Fin.cast hrank.symm i))
            (Fin.cast hrank.symm j)
          simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.ext_iff] using h
        V_orthonormal := by
          ext i j
          have h := congrFun (congrFun svd.V_orthonormal (Fin.cast hrank.symm i))
            (Fin.cast hrank.symm j)
          simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.ext_iff] using h
        singVals_pos := fun k ↦ svd.singVals_pos _
        singVals_antitone := fun i j hij ↦ svd.singVals_antitone hij
        factor_eq := by
          ext i j
          have h := congrFun (congrFun svd.factor_eq i) j
          rw [h]
          simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.submatrix_apply,
            Matrix.transpose_apply, id_eq, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
            ↓reduceIte]
          exact (Fintype.sum_equiv (Fin.castOrderIso hrank.symm).toEquiv _ _ fun _ ↦ rfl).symm
      }, ?_⟩
      ext i j
      have h := congrFun (congrFun hsvd (Fin.cast hrank.symm i)) (Fin.cast hrank.symm j)
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.submatrix_apply,
        Matrix.transpose_apply, Matrix.one_apply, id_eq, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte] at h ⊢
      simpa [Fin.ext_iff] using h
    · intro i
      have hsens := ram_sensitivity_eq_sq A Z hZ i
      rw [hsens]
      congr 1
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      refine (Fintype.sum_equiv (Fin.castOrderIso hrank.symm).toEquiv _ _ fun k ↦ ?_).symm
      simp only [rowVec_apply, Matrix.mul_apply, Matrix.submatrix_apply, id_eq,
        RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply]
  have hthm4 := (streaming_coreset_theorem (by norm_num : 1 ≤ 2) a hne
    (by norm_num : (0 : ℝ) < ε) (by norm_num : ε < 1)
    (by norm_num : (0 : ℝ) < δ) (by norm_num : δ < 1)).1
  have hthm1 := (main_theorem_streaming_log_space (by norm_num : 1 ≤ 2) a hne
    (by norm_num : (0 : ℝ) < ε) (by norm_num : ε < 1)
    (by norm_num : (0 : ℝ) < δ) (by norm_num : δ < 1)).1
  exact ⟨hne, hrank, hZ2, hthm4, hthm1⟩

end

end Papers.arxiv_2002_06296
