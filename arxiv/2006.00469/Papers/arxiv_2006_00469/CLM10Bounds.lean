/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiv Akshar Yadavalli, Ravi Kunjwal,
   "Contextuality in entanglement-assisted one-shot classical communication", arXiv:2006.00469
   (v4), https://arxiv.org/abs/2006.00469, DOI: https://doi.org/10.22331/q-2022-10-13-839.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2006_00469.CLM10
public import Papers.arxiv_2006_00469.ConwayKochen
public import Papers.arxiv_2006_00469.Prevedel

/-!
# CLM10 Completed Scenario Polytope Bounds and Counterexamples

Continuation of `CLM10.lean` for Section 7.2 and Appendix E of
Yadavalli–Kunjwal, *"Contextuality in entanglement-assisted one-shot classical communication"*
(`arXiv:2006.00469v4`, compiled source `ctxvsccarxivv6.tex`), under standard Lean axioms:
- Completed contextuality scenario `clm10Gamma` (`clm10Gamma_admitsKSSet`), exact weighted
  max-predictability `β(Γ, uniform_6) = 2 / 3` (`clm10_beta_eq_two_thirds`) via an explicit
  attaining vertex `clm10BetaWitness` and a 24-equation LP-dual certificate (`clm10Dual_eq`), and
  exact noncontextual CIG bound `S_NC^{max}(Γ, uniform_6) = 7 / 9`
  (`clm10_ncMaxSuccess_eq_seven_ninths`);
- Boundary witness for `η_min = η_max = 1 / 3` (`clm10_etaMin_eq_etaMax`, saturating
  `0 < η_min ≤ η_max < 1`), and exact counterexample theorems refuting
  `S_imperf = 0 ⇒ S_NC^{max} ≤ β` (`clm10_ideal_sImperf_zero_and_beta_lt_ncMaxSuccess`) and the
  omission of dotted-edge normalization in `H(N)` vs `Γ` (`clm10_pB_refutes_sfncorr_lt`,
  `clm10_pB_refutes_sfncorr_gt`, `clm10_pB_refutes_sClCIG_eq_sNC`).
-/

public section

namespace Papers.arxiv_2006_00469

open Matrix ProbabilityTheory InformationTheory Hypergraph

section CompletedScenarioAndBounds

/-- Completed CLM10 contextuality hypergraph `Γ` (`18` solid + `6` dotted bases on `24` rays).
Paper correspondence: Section 7.2, `ctxvsccarxivv6.tex:483-485,570,590`. -/
@[expose] noncomputable def clm10Gamma : Hypergraph (Fin 24) :=
  completedScenarioHypergraph clm10Channel clm10Encoding

lemma clm10Gamma_def :
    clm10Gamma = completedScenarioHypergraph clm10Channel clm10Encoding := by rfl

/-- `clm10Gamma` admits a faithful 4-dimensional KS set (`clm10Proj`) across all 24 hyperedges
(`18` solid + `6` dotted). Paper correspondence: Section 7.2, `ctxvsccarxivv6.tex:425,483-485`. -/
theorem clm10Gamma_admitsKSSet : AdmitsKSSet clm10Gamma (Fin 4) := by
  refine ⟨clm10Proj, fun x ↦ ⟨clm10Proj_posSemidef x, clm10Proj_mul_self x⟩, ?_, ?_⟩
  · rintro x x' hne ⟨e, he, hx, hx'⟩
    rcases he with ⟨y, rfl⟩ | ⟨m, rfl⟩
    · exact clm10Proj_mul_eq_zero_of_adj (confusabilityGraph_adj.mpr ⟨hne, ⟨y, hx, hx'⟩⟩)
    · exact clm10Proj_mul_eq_zero_of_orthog (clm10_dotted_orthog m x x'
        (mem_clm10DottedBasis_iff.mp (mem_clm10Encoding.mp hx))
        (mem_clm10DottedBasis_iff.mp (mem_clm10Encoding.mp hx')) hne)
  · rintro e (⟨y, rfl⟩ | ⟨m, rfl⟩)
    · refine ⟨clm10SolidBasis y, ?_, sum_clm10Proj_solidBasis y⟩
      ext x; exact mem_inputSupport_clm10Channel.symm
    · refine ⟨clm10DottedBasis m, ?_, sum_clm10Proj_dottedBasis m⟩
      ext x; exact (mem_clm10Encoding (m := m) (x := x)).symm

private lemma sum_indicator_finset {s : Finset (Fin 24)} {e : Set (Fin 24)}
    (he : ∀ x, x ∈ e ↔ x ∈ s) (f : Fin 24 → ℝ) :
    (∑ x : Fin 24, e.indicator f x) = ∑ x ∈ s, f x := by
  have h1 (x : Fin 24) : e.indicator f x = if x ∈ s then f x else 0 := by
    by_cases hx : x ∈ s <;> simp [hx, (he x).mpr, mt (he x).mp]
  simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter]

private lemma clm10Encoding_nonempty (m : Fin 6) :
    Nonempty {x : Fin 24 // x ∈ clm10Encoding m} :=
  ⟨⟨⟨4 * m.1, by omega⟩, mem_clm10Encoding.mpr
    (mem_clm10DottedBasis_iff.mpr (by ext; simp [clm10MsgOf_val]))⟩⟩

private def clm10BetaNum (x : Fin 24) : ℕ :=
  match x.1 with | 3 | 15 => 2 | 6 | 7 | 8 | 9 | 18 | 19 | 20 | 21 => 1 | _ => 0

private lemma clm10BetaNum_le_two : ∀ x : Fin 24, clm10BetaNum x ≤ 2 := by decide

private lemma clm10BetaNum_solid_sum : ∀ y : Fin 18, let q := clm10SolidQuad y
    clm10BetaNum q.1 + clm10BetaNum q.2.1 + clm10BetaNum q.2.2.1 + clm10BetaNum q.2.2.2 = 2 := by
  decide

private lemma clm10BetaNum_dotted_sum : ∀ m : Fin 6,
    clm10BetaNum ⟨4 * m.1, by omega⟩ + clm10BetaNum ⟨4 * m.1 + 1, by omega⟩ +
      clm10BetaNum ⟨4 * m.1 + 2, by omega⟩ + clm10BetaNum ⟨4 * m.1 + 3, by omega⟩ = 2 := by
  decide

/-- Attaining vertex `ξ^* ∈ P(Γ)` (`v_gamma[0]`) achieving `β(Γ, uniform_6) = 2 / 3`. -/
noncomputable def clm10BetaWitness (x : Fin 24) : ℝ :=
  match x.1 with | 3 | 15 => 1 | 6 | 7 | 8 | 9 | 18 | 19 | 20 | 21 => (2 : ℝ)⁻¹ | _ => 0

lemma clm10BetaWitness_apply (x : Fin 24) : clm10BetaWitness x = match x.1 with
    | 3 | 15 => 1 | 6 | 7 | 8 | 9 | 18 | 19 | 20 | 21 => (2 : ℝ)⁻¹ | _ => 0 := by rfl

private lemma clm10BetaWitness_eq (x : Fin 24) :
    clm10BetaWitness x = (clm10BetaNum x : ℝ) / 2 := by
  rcases x with ⟨n, hn⟩; interval_cases n <;> norm_num [clm10BetaWitness_apply, clm10BetaNum]

/-- `clm10BetaWitness` is a hypergraph probabilistic model on `clm10Gamma`. -/
theorem clm10BetaWitness_isHypergraphProbModel :
    IsHypergraphProbModel clm10Gamma clm10BetaWitness := by
  refine ⟨fun x ↦ ⟨by rw [clm10BetaWitness_eq]; positivity, ?_⟩, ?_⟩
  · have hle : (clm10BetaNum x : ℝ) ≤ 2 := by exact_mod_cast clm10BetaNum_le_two x
    rw [clm10BetaWitness_eq]; linarith
  · rintro e (⟨y, rfl⟩ | ⟨m, rfl⟩)
    · rw [sum_indicator_finset (fun _ ↦ mem_inputSupport_clm10Channel), sum_clm10SolidBasis]
      dsimp only; simp only [clm10BetaWitness_eq, ← add_div, ← Nat.cast_add,
        clm10BetaNum_solid_sum y]; norm_num
    · rw [sum_indicator_finset (fun _ ↦ mem_clm10Encoding), sum_clm10DottedBasis]
      simp only [clm10BetaWitness_eq, ← add_div, ← Nat.cast_add,
        clm10BetaNum_dotted_sum m]; norm_num

private def clm10BetaAtt : Fin 6 → Fin 24 := ![3, 6, 8, 15, 18, 20]
private lemma clm10BetaAtt_mem : ∀ m : Fin 6, clm10MsgOf (clm10BetaAtt m) = m := by decide
private lemma clm10BetaAtt_num_sum : (∑ m : Fin 6, clm10BetaNum (clm10BetaAtt m)) = 8 := by decide

private def clm10DualNeigh (w : Fin 24) : Finset (Fin 24) :=
  Finset.univ.filter fun x ↦
    clm10MsgOf x ≠ clm10MsgOf w ∧ dotProduct (clm10Ray w) (clm10Ray x) = 0

private lemma clm10Dual_coeff_id : ∀ w x : Fin 24,
    ((∑ y : Fin 18, if clm10SolidMem y w && clm10SolidMem y x then (1 : ℤ) else 0) -
      if clm10MsgOf x == clm10MsgOf w then 1 else 0) = (if x == w then 2 else 0) +
        (if clm10MsgOf x != clm10MsgOf w &&
            decide (dotProduct (clm10Ray w) (clm10Ray x) = 0) then 1 else 0) := by decide

private lemma clm10DualNeigh_covers_012 : ∀ a b c : Fin 4, ∃ w : Fin 24,
    let x0 : Fin 24 := ⟨a.1, by omega⟩; let x1 : Fin 24 := ⟨4 + b.1, by omega⟩
    let x2 : Fin 24 := ⟨8 + c.1, by omega⟩
    (clm10MsgOf x0 ≠ clm10MsgOf w ∧ dotProduct (clm10Ray w) (clm10Ray x0) = 0) ∧
    (clm10MsgOf x1 ≠ clm10MsgOf w ∧ dotProduct (clm10Ray w) (clm10Ray x1) = 0) ∧
    (clm10MsgOf x2 ≠ clm10MsgOf w ∧ dotProduct (clm10Ray w) (clm10Ray x2) = 0) := by decide

private lemma clm10DualNeigh_covers_345 : ∀ a b c : Fin 4, ∃ w : Fin 24,
    let x3 : Fin 24 := ⟨12 + a.1, by omega⟩; let x4 : Fin 24 := ⟨16 + b.1, by omega⟩
    let x5 : Fin 24 := ⟨20 + c.1, by omega⟩
    (clm10MsgOf x3 ≠ clm10MsgOf w ∧ dotProduct (clm10Ray w) (clm10Ray x3) = 0) ∧
    (clm10MsgOf x4 ≠ clm10MsgOf w ∧ dotProduct (clm10Ray w) (clm10Ray x4) = 0) ∧
    (clm10MsgOf x5 ≠ clm10MsgOf w ∧ dotProduct (clm10Ray w) (clm10Ray x5) = 0) := by decide

private lemma clm10Dual_eq {ξ : Fin 24 → ℝ} (hξ : IsHypergraphProbModel clm10Gamma ξ)
    (w : Fin 24) : 2 * ξ w + ∑ x ∈ clm10DualNeigh w, ξ x = 2 := by
  have h1 (y : Fin 18) : (∑ x ∈ clm10SolidBasis y, ξ x) = 1 :=
    (sum_indicator_finset (fun _ ↦ mem_inputSupport_clm10Channel) ξ).symm.trans
      (hξ.2 _ (inputSupport_mem_completedScenarioHypergraph clm10Channel clm10Encoding y))
  have hsolid : (∑ y : Fin 18, if clm10SolidMem y w then ∑ x ∈ clm10SolidBasis y, ξ x else 0) =
      3 := by
    simp_rw [h1]; simpa [Nat.cast_sum] using congrArg ((↑) : ℕ → ℝ) (clm10_solidDegree_eq_three w)
  have hdotted : (∑ x ∈ clm10DottedBasis (clm10MsgOf w), ξ x) = 1 :=
    (sum_indicator_finset (fun _ ↦ mem_clm10Encoding) ξ).symm.trans
      (hξ.2 _ (enc_mem_completedScenarioHypergraph clm10Channel clm10Encoding (clm10MsgOf w)))
  have hsolid_swap :
      (∑ y : Fin 18, if clm10SolidMem y w then ∑ x ∈ clm10SolidBasis y, ξ x else 0) =
        ∑ x : Fin 24, ((∑ y : Fin 18,
          if clm10SolidMem y w && clm10SolidMem y x then (1 : ℤ) else 0 : ℤ) : ℝ) * ξ x := by
    have hrow (y : Fin 18) :
        (if clm10SolidMem y w then ∑ x ∈ clm10SolidBasis y, ξ x else 0) = ∑ x : Fin 24,
          ((if clm10SolidMem y w && clm10SolidMem y x then (1 : ℤ) else 0 : ℤ) : ℝ) * ξ x := by
      rw [← Finset.univ_inter (clm10SolidBasis y), ← Finset.sum_ite_mem]
      by_cases hyw : clm10SolidMem y w = true
      · simp only [hyw, ↓reduceIte, Bool.true_and]
        exact Finset.sum_congr rfl fun x _ ↦ by
          by_cases hxy : clm10SolidMem y x = true <;> simp [hxy, mem_clm10SolidBasis_iff]
      · simp [hyw]
    simp_rw [hrow]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [← Finset.sum_mul]; congr 1; norm_cast
  have hdotted_sum : (∑ x ∈ clm10DottedBasis (clm10MsgOf w), ξ x) =
      ∑ x : Fin 24, ((if clm10MsgOf x == clm10MsgOf w then (1 : ℤ) else 0 : ℤ) : ℝ) * ξ x := by
    rw [← Finset.univ_inter (clm10DottedBasis (clm10MsgOf w)), ← Finset.sum_ite_mem]
    exact Finset.sum_congr rfl fun x _ ↦ by
      by_cases hm : clm10MsgOf x = clm10MsgOf w <;> simp [hm, mem_clm10DottedBasis_iff]
  have hrhs : (∑ x : Fin 24, (((if x == w then (2 : ℤ) else 0) + (if clm10MsgOf x != clm10MsgOf w
      && decide (dotProduct (clm10Ray w) (clm10Ray x) = 0) then 1 else 0) : ℤ) : ℝ) * ξ x) =
      2 * ξ w + ∑ x ∈ clm10DualNeigh w, ξ x := by
    simp only [Int.cast_add, add_mul, Finset.sum_add_distrib]; congr 1
    · rw [Finset.sum_eq_single w (fun _ _ h ↦ by simp [h])
        (fun h ↦ absurd (Finset.mem_univ w) h)]
      simp
    · rw [← Finset.univ_inter (clm10DualNeigh w), ← Finset.sum_ite_mem]
      exact Finset.sum_congr rfl fun x _ ↦ by
        by_cases h1 : clm10MsgOf x = clm10MsgOf w <;>
          by_cases h2 : dotProduct (clm10Ray w) (clm10Ray x) = 0 <;> simp [clm10DualNeigh, h1, h2]
  have hdiff : (∑ y : Fin 18, if clm10SolidMem y w then ∑ x ∈ clm10SolidBasis y, ξ x else 0) -
      ∑ x ∈ clm10DottedBasis (clm10MsgOf w), ξ x = 2 := by linarith
  rw [← hrhs, ← hdiff, hsolid_swap, hdotted_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← sub_mul, ← Int.cast_sub]; congr 1; exact_mod_cast (clm10Dual_coeff_id w x).symm

private lemma clm10Dual_triple_le_two {ξ : Fin 24 → ℝ} (hξ : IsHypergraphProbModel clm10Gamma ξ)
    {w x0 x1 x2 : Fin 24} (h01 : x0 ≠ x1) (h02 : x0 ≠ x2) (h12 : x1 ≠ x2)
    (h0 : clm10MsgOf x0 ≠ clm10MsgOf w ∧ dotProduct (clm10Ray w) (clm10Ray x0) = 0)
    (h1 : clm10MsgOf x1 ≠ clm10MsgOf w ∧ dotProduct (clm10Ray w) (clm10Ray x1) = 0)
    (h2 : clm10MsgOf x2 ≠ clm10MsgOf w ∧ dotProduct (clm10Ray w) (clm10Ray x2) = 0) :
    ξ x0 + ξ x1 + ξ x2 ≤ 2 := by
  have hsub : ({x0, x1, x2} : Finset (Fin 24)) ⊆ clm10DualNeigh w := fun z hz ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ‹_›⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦ (hξ.1 x).1
  rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12] at hle
  linarith [clm10Dual_eq hξ w, (hξ.1 w).1]

private lemma clm10Gamma_dottedMax_witness {ξ : Fin 24 → ℝ} (m : Fin 6) :
    ∃ x ∈ clm10DottedBasis m, (⨆ y : {y : Fin 24 // y ∈ clm10Encoding m}, ξ y.1) ≤ ξ x := by
  have _ : Nonempty {y : Fin 24 // y ∈ clm10Encoding m} := clm10Encoding_nonempty m
  obtain ⟨⟨x, hx⟩, hmax⟩ := Finite.exists_max fun y : {y : Fin 24 // y ∈ clm10Encoding m} ↦ ξ y.1
  exact ⟨x, mem_clm10Encoding.mp hx, ciSup_le hmax⟩

private lemma clm10_msg_bounds {x : Fin 24} {m : Fin 6} (hm : clm10MsgOf x = m) :
    4 * m.1 ≤ x.1 ∧ x.1 < 4 * m.1 + 4 := by
  simp only [Fin.ext_iff, clm10MsgOf_val] at hm; omega

private lemma clm10_beta_ge_of_witness {prior : Fin 6 → ℝ} (hp : IsProbDist prior)
    (b : ℝ) (hb : (∑ m : Fin 6, prior m * clm10BetaWitness (clm10BetaAtt m)) = b) :
    b ≤ weightedMaxPredictability prior clm10Encoding clm10Gamma := by
  have hbdd : BddAbove (Set.range fun ν : {f : Fin 24 → ℝ // IsHypergraphProbModel clm10Gamma f} ↦
      ∑ m : Fin 6, prior m * ⨆ x : {x : Fin 24 // x ∈ clm10Encoding m}, ν.1 x.1) := by
    refine ⟨1, ?_⟩; rintro _ ⟨ν, rfl⟩
    calc ∑ m : Fin 6, prior m * _
        ≤ ∑ m : Fin 6, prior m * 1 := Finset.sum_le_sum fun m _ ↦ by
          have _ := clm10Encoding_nonempty m
          exact mul_le_mul_of_nonneg_left (ciSup_le fun x ↦ (ν.2.1 x.1).2) (hp.nonneg m)
      _ = 1 := by simp [hp.sum_eq_one]
  have hlow : b ≤ ∑ m : Fin 6, prior m *
      ⨆ x : {x : Fin 24 // x ∈ clm10Encoding m}, clm10BetaWitness x.1 := by
    rw [← hb]; refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left ?_ (hp.nonneg m)
    exact le_ciSup (Set.finite_range fun x : {x : Fin 24 // x ∈ clm10Encoding m} ↦
      clm10BetaWitness x.1).bddAbove
      ⟨clm10BetaAtt m, mem_clm10Encoding.mpr (mem_clm10DottedBasis_iff.mpr (clm10BetaAtt_mem m))⟩
  rw [weightedMaxPredictability_def]
  exact hlow.trans (le_ciSup hbdd ⟨clm10BetaWitness, clm10BetaWitness_isHypergraphProbModel⟩)

private lemma clm10_beta_le_of_bound {prior : Fin 6 → ℝ} (hp : IsProbDist prior) (b : ℝ)
    (hbound : ∀ ξ : Fin 24 → ℝ, IsHypergraphProbModel clm10Gamma ξ →
      ∀ f : Fin 6 → Fin 24, (∀ m, f m ∈ clm10DottedBasis m) →
        (∑ m : Fin 6, prior m * ξ (f m)) ≤ b) :
    weightedMaxPredictability prior clm10Encoding clm10Gamma ≤ b := by
  have _ : Nonempty {f : Fin 24 → ℝ // IsHypergraphProbModel clm10Gamma f} :=
    ⟨⟨clm10BetaWitness, clm10BetaWitness_isHypergraphProbModel⟩⟩
  rw [weightedMaxPredictability_def]; refine ciSup_le fun ⟨ξ, hξ⟩ ↦ ?_
  choose f hf hsup using fun m : Fin 6 ↦ clm10Gamma_dottedMax_witness (ξ := ξ) m
  exact le_trans (Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (hsup m) (hp.nonneg m))
    (hbound ξ hξ f hf)

/-- Exact weighted max-predictability `β(Γ, uniform_6) = 2 / 3` on `clm10Gamma`.
Paper correspondence: Section 7.2, `ctxvsccarxivv6.tex:590`. -/
theorem clm10_beta_eq_two_thirds :
    weightedMaxPredictability clm10UniformPrior clm10Encoding clm10Gamma = 2 / 3 := by
  refine le_antisymm ?_ (clm10_beta_ge_of_witness clm10UniformPrior_isProbDist (2 / 3) ?_)
  · refine clm10_beta_le_of_bound clm10UniformPrior_isProbDist (2 / 3) fun ξ hξ f hf ↦ ?_
    have hb (m : Fin 6) := clm10_msg_bounds (mem_clm10DottedBasis_iff.mp (hf m))
    let a0 : Fin 4 := ⟨(f 0).1, by have := hb 0; omega⟩
    let b0 : Fin 4 := ⟨(f 1).1 - 4, by have := hb 1; omega⟩
    let c0 : Fin 4 := ⟨(f 2).1 - 8, by have := hb 2; omega⟩
    obtain ⟨_, hw0⟩ := clm10DualNeigh_covers_012 a0 b0 c0
    have hsum012 : ξ (f 0) + ξ (f 1) + ξ (f 2) ≤ 2 := by
      rw [show f 0 = ⟨a0.1, by omega⟩ from rfl,
        show f 1 = ⟨4 + b0.1, by omega⟩ from Fin.ext (by dsimp [b0]; have := hb 1; omega),
        show f 2 = ⟨8 + c0.1, by omega⟩ from Fin.ext (by dsimp [c0]; have := hb 2; omega)]
      exact clm10Dual_triple_le_two hξ (by simp [Fin.ext_iff]; omega)
        (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega) hw0.1 hw0.2.1 hw0.2.2
    let a3 : Fin 4 := ⟨(f 3).1 - 12, by have := hb 3; omega⟩
    let b3 : Fin 4 := ⟨(f 4).1 - 16, by have := hb 4; omega⟩
    let c3 : Fin 4 := ⟨(f 5).1 - 20, by have := hb 5; omega⟩
    obtain ⟨_, hw3⟩ := clm10DualNeigh_covers_345 a3 b3 c3
    have hsum345 : ξ (f 3) + ξ (f 4) + ξ (f 5) ≤ 2 := by
      rw [show f 3 = ⟨12 + a3.1, by omega⟩ from Fin.ext (by dsimp [a3]; have := hb 3; omega),
        show f 4 = ⟨16 + b3.1, by omega⟩ from Fin.ext (by dsimp [b3]; have := hb 4; omega),
        show f 5 = ⟨20 + c3.1, by omega⟩ from Fin.ext (by dsimp [c3]; have := hb 5; omega)]
      exact clm10Dual_triple_le_two hξ (by simp [Fin.ext_iff]; omega)
        (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega) hw3.1 hw3.2.1 hw3.2.2
    simp only [clm10UniformPrior_apply, Fin.sum_univ_six]; linarith
  · simp only [clm10UniformPrior_apply, clm10BetaWitness_eq, ← Finset.mul_sum, ← Finset.sum_div,
      ← Nat.cast_sum, clm10BetaAtt_num_sum]; norm_num

private lemma clm10_ncSingle_det_eq (prior : Fin 6 → ℝ) {ξ : Fin 24 → ℝ}
    (hξ : IsHypergraphProbModel clm10Gamma ξ) (f : Fin 6 → Fin 24)
    (hf : ∀ m : Fin 6, f m ∈ clm10DottedBasis m) :
    ncSingleOnticSuccess prior clm10Channel clm10Encoding ξ
        (fun m x ↦ if x = f m then 1 else 0) =
      ∑ m : Fin 6, prior m * ((3 : ℝ)⁻¹ + (2 / 3) * ξ (f m)) := by
  rw [ncSingleOnticSuccess_def]; refine Finset.sum_congr rfl fun m _ ↦ congrArg (prior m * ·) ?_
  have hfm : f m ∈ clm10Encoding m := mem_clm10Encoding.mpr (hf m)
  rw [Finset.sum_eq_single (f m) (fun x _ hne ↦ by by_cases h : x ∈ clm10Encoding m <;>
    simp [h, hne]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [hfm, Set.indicator_of_mem, ↓reduceIte, mul_one]
  have hsplit (x' : Fin 24) : (clm10Encoding m).indicator
      (fun x' ↦ ξ x' * confusabilityEta clm10Channel (f m) x') x' =
      (if x' ∈ clm10DottedBasis m then (3 : ℝ)⁻¹ * ξ x' else 0) +
        if x' = f m then (2 / 3) * ξ (f m) else 0 := by
    by_cases hx' : x' ∈ clm10DottedBasis m
    · by_cases heq : f m = x'
      · subst heq; simp [hx', confusabilityEta_self clm10Channel_kernel]; ring
      · have hx'e : x' ∈ clm10Encoding m := mem_clm10Encoding.mpr hx'
        simp [hx', Ne.symm heq,
          clm10_eta_eq_one_third (clm10Encoding_isEncoding.1 m hfm hx'e heq)]; ring
    · simp [hx', show x' ≠ f m from fun h ↦ hx' (h ▸ hf m)]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
  rw [← sum_indicator_finset (fun _ ↦ mem_clm10Encoding),
    hξ.2 (clm10Encoding m) (enc_mem_completedScenarioHypergraph clm10Channel clm10Encoding m)]; simp

private lemma clm10_ncMaxSuccess_eq_of_beta {prior : Fin 6 → ℝ} (hp : IsProbDist prior)
    (b s : ℝ) (hbeta : weightedMaxPredictability prior clm10Encoding clm10Gamma = b)
    (hs : (∑ m : Fin 6, prior m * ((3 : ℝ)⁻¹ + (2 / 3) * clm10BetaWitness (clm10BetaAtt m))) = s)
    (hbs : (1 / 3 : ℝ) + (1 - 1 / 3) * b = s) :
    ncMaxSuccess prior clm10Channel clm10Encoding = s := by
  refine le_antisymm ?_ ?_
  · have h := ncMaxSuccess_le_etaMax_add_beta clm10Encoding hp clm10Channel_kernel
    rw [clm10_etaMax_eq_one_third, ← clm10Gamma_def, hbeta] at h; linarith
  · let μA : Fin 6 → Fin 24 → ℝ := fun m x ↦ if x = clm10BetaAtt m then 1 else 0
    have hμA_supp : IsEncodingSupported clm10Encoding μA := fun m x hx ↦ by
      simp [μA, show x ≠ clm10BetaAtt m from fun h ↦ hx (mem_clm10Encoding.mpr
        (mem_clm10DottedBasis_iff.mpr (h ▸ clm10BetaAtt_mem m)))]
    have hle := le_ncMaxSuccess hp clm10Channel_kernel clm10BetaWitness_isHypergraphProbModel
      (fun m ↦ isProbDist_ite_eq (clm10BetaAtt m)) hμA_supp
    have heq := clm10_ncSingle_det_eq prior clm10BetaWitness_isHypergraphProbModel
      clm10BetaAtt fun m ↦ mem_clm10DottedBasis_iff.mpr (clm10BetaAtt_mem m)
    linarith

/-- Exact noncontextual CIG bound `S_NC^{max}(Γ, uniform_6) = 7 / 9` on CLM10.
Paper correspondence: Section 7.2, `ctxvsccarxivv6.tex:590`. -/
theorem clm10_ncMaxSuccess_eq_seven_ninths :
    ncMaxSuccess clm10UniformPrior clm10Channel clm10Encoding = 7 / 9 := by
  refine clm10_ncMaxSuccess_eq_of_beta clm10UniformPrior_isProbDist (2 / 3) (7 / 9)
    clm10_beta_eq_two_thirds ?_ (by norm_num)
  simp_rw [clm10UniformPrior_apply, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, clm10BetaWitness_eq,
    ← Finset.sum_div, ← Nat.cast_sum, clm10BetaAtt_num_sum]; norm_num

end CompletedScenarioAndBounds

section SourceBoundaryAndCounterexamples

/-- Boundary equality witness on CLM10: `η_min = η_max = 1 / 3` (every distinct pair within each
message subset `{X_m}` shares one solid hyperedge), realizing equality in `0 < η_min ≤ η_max < 1`.
Paper correspondence: Section 7.2, `ctxvsccarxivv6.tex:476,589-591`. -/
theorem clm10_etaMin_eq_etaMax :
    etaMin clm10Channel clm10Encoding = 1 / 3 ∧
      etaMax clm10Channel clm10Encoding = 1 / 3 ∧
      ¬ etaMin clm10Channel clm10Encoding < etaMax clm10Channel clm10Encoding := by
  rw [clm10_etaMin_eq_one_third, clm10_etaMax_eq_one_third]; norm_num

/-- Special Case 2 counterexample: the ideal 2-ququart CLM10 quantum protocol has `S_imperf = 0`,
`Corr = 1`, and `S = 1`, yet `β(Γ, uniform_6) = 2 / 3 < 7 / 9 = S_NC^{max}`, refuting the claim
that `S_imperf = 0` implies `S_NC^{max} ≤ β`.
Paper correspondence: Section 7.2 & Appendix E, `ctxvsccarxivv6.tex:593,845`. -/
theorem clm10_ideal_sImperf_zero_and_beta_lt_ncMaxSuccess :
    sImperf clm10UniformPrior clm10Channel clm10Encoding clm10IdealQR.aliceProb clm10IdealQ = 0 ∧
      corrValue clm10UniformPrior clm10Encoding clm10IdealQR.aliceProb clm10IdealQ = 1 ∧
      guessingSuccess clm10UniformPrior clm10Channel clm10Encoding
        clm10IdealQR.aliceProb clm10IdealBobGuess = 1 ∧
      weightedMaxPredictability clm10UniformPrior clm10Encoding clm10Gamma <
        ncMaxSuccess clm10UniformPrior clm10Channel clm10Encoding := by
  refine ⟨clm10IdealQR_sImperf_eq_zero, clm10IdealQR_corrValue_eq_one,
    clm10IdealQR_guessingSuccess_eq_one, ?_⟩
  rw [clm10_beta_eq_two_thirds, clm10_ncMaxSuccess_eq_seven_ninths]; norm_num

/-- Probabilistic model `p_B` on `H(N)` (`1 / 2` on `0..11`, `0` on `12..23`) violating
dotted-edge normalization (`sums = [2, 2, 2, 0, 0, 0]`).
Paper correspondence: Section 7.2, `ctxvsccarxivv6.tex:465-470,545-555`. -/
noncomputable def clm10PB (x : Fin 24) : ℝ := if x.1 < 12 then (2 : ℝ)⁻¹ else 0

lemma clm10PB_def (x : Fin 24) : clm10PB x = if x.1 < 12 then (2 : ℝ)⁻¹ else 0 := by rfl

private lemma clm10PB_solid_count : ∀ y : Fin 18, let q := clm10SolidQuad y
    (if q.1.1 < 12 then (1 : ℕ) else 0) + (if q.2.1.1 < 12 then 1 else 0) +
      (if q.2.2.1.1 < 12 then 1 else 0) + (if q.2.2.2.1 < 12 then 1 else 0) = 2 := by decide

/-- `clm10PB` is a valid probabilistic model on the solid channel hypergraph `H(clm10Channel)`. -/
theorem clm10PB_isHypergraphProbModel_channel :
    IsHypergraphProbModel (channelHypergraph clm10Channel) clm10PB := by
  refine ⟨fun x ↦ by rw [clm10PB_def]; split_ifs <;> norm_num, ?_⟩
  rintro e ⟨y, rfl⟩
  rw [sum_indicator_finset (fun _ ↦ mem_inputSupport_clm10Channel), sum_clm10SolidBasis]
  have hterm (x : Fin 24) :
      clm10PB x = ((if x.1 < 12 then (1 : ℕ) else 0 : ℕ) : ℝ) * (2 : ℝ)⁻¹ := by
    rw [clm10PB_def]; split_ifs <;> norm_num
  dsimp only; simp_rw [hterm, ← add_mul, ← Nat.cast_add, clm10PB_solid_count y]; norm_num

private lemma clm10PB_dotted_sum_lt3 {m : Fin 6} (hm : m.1 < 3) :
    (∑ x : Fin 24, (clm10Encoding m).indicator clm10PB x) = 2 := by
  rw [sum_indicator_finset (fun _ ↦ mem_clm10Encoding), sum_clm10DottedBasis]
  simp [clm10PB_def, show 4 * m.1 < 12 by omega, show 4 * m.1 + 1 < 12 by omega,
    show 4 * m.1 + 2 < 12 by omega, show 4 * m.1 + 3 < 12 by omega]; norm_num

/-- `clm10PB` fails to be a probabilistic model on the completed scenario `clm10Gamma`. -/
theorem clm10PB_not_isHypergraphProbModel_gamma :
    ¬ IsHypergraphProbModel clm10Gamma clm10PB := fun h ↦ by
  have hsum := h.2 _ (enc_mem_completedScenarioHypergraph clm10Channel clm10Encoding 0)
  rw [clm10PB_dotted_sum_lt3 (by decide)] at hsum; norm_num at hsum

private lemma clm10PB_not_isNormalizedOnDotted :
    ¬ IsNormalizedOnDotted clm10Encoding (fun _ _ x' ↦ clm10PB x') := fun h ↦ by
  have h0 := h.2 0 0 (mem_clm10Encoding.mpr (mem_clm10DottedBasis_iff.mpr (by decide)))
  dsimp only at h0; rw [clm10PB_dotted_sum_lt3 (by decide)] at h0; norm_num at h0

/-- Bob guessing kernel induced by `clm10PB` (`p_B(x')` on `Y_{x'}`). -/
noncomputable def clm10PBGuess (y : Fin 18) (_m : Fin 6) (_x x' : Fin 24) : ℝ :=
  if 0 < clm10Channel x' y then clm10PB x' else 0

lemma clm10PBGuess_def (y : Fin 18) (m : Fin 6) (x x' : Fin 24) :
    clm10PBGuess y m x x' = if 0 < clm10Channel x' y then clm10PB x' else 0 := by rfl

theorem clm10PBGuess_isCIGKernel : IsCIGKernel clm10Channel clm10PBGuess :=
  ⟨fun _ _ x' ↦ clm10PB x', fun _ _ _ _ ↦ rfl⟩

theorem clm10PBGuess_kernel :
    IsDiscreteMarkovKernel
      (fun ymx : Fin 18 × Fin 6 × Fin 24 ↦ clm10PBGuess ymx.1 ymx.2.1 ymx.2.2) := by
  intro ⟨y, m, x⟩; refine isProbDist_iff.mpr ⟨fun x' ↦ ?_, ?_⟩
  · dsimp only [clm10PBGuess]; split_ifs
    exacts [(clm10PB_isHypergraphProbModel_channel.1 x').1, le_rfl]
  · dsimp only [clm10PBGuess]
    rw [← clm10PB_isHypergraphProbModel_channel.2 (inputSupport clm10Channel y) ⟨y, rfl⟩]
    exact Finset.sum_congr rfl fun x' _ ↦ by
      by_cases hx' : x' ∈ clm10SolidBasis y <;> simp [clm10Channel_apply, hx']

/-- Deterministic Alice encoding `x_m = 4 * m ∈ X_m`. -/
noncomputable def clm10DetAlice (m : Fin 6) (x : Fin 24) : ℝ :=
  if x = ⟨4 * m.1, by omega⟩ then 1 else 0

lemma clm10DetAlice_def (m : Fin 6) (x : Fin 24) :
    clm10DetAlice m x = if x = ⟨4 * m.1, by omega⟩ then 1 else 0 := by rfl

lemma clm10DetAlice_kernel : IsDiscreteMarkovKernel clm10DetAlice :=
  fun m ↦ isProbDist_ite_eq (⟨4 * m.1, by omega⟩ : Fin 24)

lemma clm10DetAlice_isEncodingSupported : IsEncodingSupported clm10Encoding clm10DetAlice := by
  intro m x hx
  have hne : x ≠ ⟨4 * m.1, by omega⟩ := fun h ↦ hx (mem_clm10Encoding.mpr
    (mem_clm10DottedBasis_iff.mpr (by subst h; ext; simp [clm10MsgOf_val])))
  simp [clm10DetAlice_def, hne]

private lemma clm10_pB_classicalCIGSuccess_eq (prior : Fin 6 → ℝ) :
    classicalCIGSuccess prior clm10Channel clm10Encoding clm10DetAlice clm10PB =
      ∑ m : Fin 6, prior m * (if m.1 < 3 then (1 : ℝ) else 0) := by
  rw [classicalCIGSuccess_def]; refine Finset.sum_congr rfl fun m _ ↦ congrArg (prior m * ·) ?_
  let xm : Fin 24 := ⟨4 * m.1, by omega⟩
  have hxm : xm ∈ clm10DottedBasis m :=
    mem_clm10DottedBasis_iff.mpr (by ext; simp [clm10MsgOf_val, xm])
  have hdet : clm10DetAlice m xm = 1 := by simp [clm10DetAlice_def, xm]
  rw [Finset.sum_eq_single xm (fun x _ hne ↦ by
      dsimp only [xm] at hne; by_cases h : x ∈ clm10Encoding m <;> simp [h, clm10DetAlice_def, hne])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  rw [Set.indicator_of_mem (mem_clm10Encoding.mpr hxm), hdet]; simp only [one_mul]
  by_cases hm : m.1 < 3
  · simp only [hm, ↓reduceIte]
    have hsplit (x' : Fin 24) : (clm10Encoding m).indicator
        (fun x' ↦ clm10PB x' * confusabilityEta clm10Channel xm x') x' =
        (if x' ∈ clm10DottedBasis m then (6 : ℝ)⁻¹ else 0) +
          if x' = xm then (3 : ℝ)⁻¹ else 0 := by
      by_cases hx' : x' ∈ clm10DottedBasis m
      · have hlt : x'.1 < 12 := by have := clm10_msg_bounds (mem_clm10DottedBasis_iff.mp hx'); omega
        by_cases heq : xm = x'
        · subst heq; simp [hx', clm10PB_def, hlt, confusabilityEta_self clm10Channel_kernel]
          norm_num
        · have hxme : xm ∈ clm10Encoding m := mem_clm10Encoding.mpr hxm
          have hx'e : x' ∈ clm10Encoding m := mem_clm10Encoding.mpr hx'
          simp [hx', Ne.symm heq, clm10PB_def, hlt,
            clm10_eta_eq_one_third (clm10Encoding_isEncoding.1 m hxme hx'e heq)]; norm_num
      · simp [hx', show x' ≠ xm from fun h ↦ hx' (h ▸ hxm)]
    simp_rw [hsplit]; simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      sum_clm10DottedBasis, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; norm_num
  · simp only [hm, ↓reduceIte]; refine Finset.sum_eq_zero fun x' _ ↦ ?_
    by_cases hx' : x' ∈ clm10DottedBasis m
    · have hge : ¬ x'.1 < 12 := by have := clm10_msg_bounds (mem_clm10DottedBasis_iff.mp hx'); omega
      simp [hx', clm10PB_def, hge]
    · simp [hx']

private lemma clm10_pB_guess_eq (prior : Fin 6 → ℝ) :
    guessingSuccess prior clm10Channel clm10Encoding clm10DetAlice clm10PBGuess =
      ∑ m : Fin 6, prior m * (if m.1 < 3 then (1 : ℝ) else 0) := by
  change guessingSuccess prior clm10Channel clm10Encoding clm10DetAlice
    (fun y _ _ x' ↦ if 0 < clm10Channel x' y then clm10PB x' else 0) = _
  rw [guessingSuccess_classicalCIG clm10PB clm10DetAlice_isEncodingSupported,
    clm10_pB_classicalCIGSuccess_eq]

private lemma clm10_pB_corrValue_eq (prior : Fin 6 → ℝ) :
    corrValue prior clm10Encoding clm10DetAlice (fun _ _ x' ↦ clm10PB x') =
      ∑ m : Fin 6, prior m * (if m.1 < 3 then (2 : ℝ)⁻¹ else 0) := by
  rw [corrValue_def]; refine Finset.sum_congr rfl fun m _ ↦ congrArg (prior m * ·) ?_
  let xm : Fin 24 := ⟨4 * m.1, by omega⟩
  have hxm : xm ∈ clm10Encoding m := mem_clm10Encoding.mpr
    (mem_clm10DottedBasis_iff.mpr (by ext; simp [clm10MsgOf_val, xm]))
  rw [Finset.sum_eq_single xm (fun x _ hne ↦ by
      dsimp only [xm] at hne; by_cases h : x ∈ clm10Encoding m <;> simp [h, clm10DetAlice_def, hne])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [hxm, Set.indicator_of_mem, clm10DetAlice_def, xm, ↓reduceIte, one_mul, clm10PB_def]
  by_cases hm : m.1 < 3 <;> simp [hm, show (4 * m.1 < 12 ↔ m.1 < 3) by omega]

/-- Point-mass prior supported on message `3 ∈ Fin 6`. -/
@[expose] noncomputable def clm10Prior3 : Fin 6 → ℝ := fun m ↦ if m = 3 then 1 else 0

/-- Point-mass prior supported on message `0 ∈ Fin 6`. -/
@[expose] noncomputable def clm10Prior0 : Fin 6 → ℝ := fun m ↦ if m = 0 then 1 else 0

/-- Uniform prior supported on messages `{0, 1} ⊆ Fin 6` (`p(0) = p(1) = 1 / 2`). -/
@[expose] noncomputable def clm10Prior01 : Fin 6 → ℝ :=
  fun m ↦ if m = 0 ∨ m = 1 then (2 : ℝ)⁻¹ else 0

private lemma clm10Prior01_isProbDist : IsProbDist clm10Prior01 := by
  refine isProbDist_iff.mpr ⟨fun m ↦ by dsimp [clm10Prior01]; split_ifs <;> norm_num, ?_⟩
  rw [Fin.sum_univ_six]; norm_num [clm10Prior01]

/-- Completed-scenario normalization counterexample (`S < Corr + η_min (1 - Corr)`): on `H(N)`
without dotted-edge normalization (`clm10PB` with `p(3) = 1`),
`S = 0 < 1 / 3 = Corr + (1/3)(1 - Corr)`.
Paper correspondence: Section 7.2 & Appendix E, `ctxvsccarxivv6.tex:465-470,575,814-819`. -/
theorem clm10_pB_refutes_sfncorr_lt :
    let q : Fin 6 → Fin 24 → Fin 24 → ℝ := fun _ _ x' ↦ clm10PB x'
    IsHypergraphProbModel (channelHypergraph clm10Channel) clm10PB ∧
    ¬ IsNormalizedOnDotted clm10Encoding q ∧
    guessingSuccess clm10Prior3 clm10Channel clm10Encoding clm10DetAlice clm10PBGuess = 0 ∧
    corrValue clm10Prior3 clm10Encoding clm10DetAlice q = 0 ∧
    guessingSuccess clm10Prior3 clm10Channel clm10Encoding clm10DetAlice clm10PBGuess <
      corrValue clm10Prior3 clm10Encoding clm10DetAlice q +
        etaMin clm10Channel clm10Encoding *
          (1 - corrValue clm10Prior3 clm10Encoding clm10DetAlice q) := by
  have hs :
      guessingSuccess clm10Prior3 clm10Channel clm10Encoding clm10DetAlice clm10PBGuess = 0 := by
    rw [clm10_pB_guess_eq, Fin.sum_univ_six]; norm_num [clm10Prior3]
  have hc : corrValue clm10Prior3 clm10Encoding clm10DetAlice (fun _ _ x' ↦ clm10PB x') = 0 := by
    rw [clm10_pB_corrValue_eq, Fin.sum_univ_six]; norm_num [clm10Prior3]
  refine ⟨clm10PB_isHypergraphProbModel_channel, clm10PB_not_isNormalizedOnDotted, hs, hc, ?_⟩
  rw [hs, hc, clm10_etaMin_eq_one_third]; norm_num

/-- Completed-scenario normalization counterexample (`S > Corr + η_max (1 - Corr)`): on `H(N)`
without dotted-edge normalization (`clm10PB` with `p(0) = 1`),
`S = 1 > 2 / 3 = Corr + (1/3)(1 - Corr)`.
Paper correspondence: Section 7.2 & Appendix E, `ctxvsccarxivv6.tex:465-470,575,814-819`. -/
theorem clm10_pB_refutes_sfncorr_gt :
    let q : Fin 6 → Fin 24 → Fin 24 → ℝ := fun _ _ x' ↦ clm10PB x'
    IsHypergraphProbModel (channelHypergraph clm10Channel) clm10PB ∧
    ¬ IsNormalizedOnDotted clm10Encoding q ∧
    guessingSuccess clm10Prior0 clm10Channel clm10Encoding clm10DetAlice clm10PBGuess = 1 ∧
    corrValue clm10Prior0 clm10Encoding clm10DetAlice q = 1 / 2 ∧
    corrValue clm10Prior0 clm10Encoding clm10DetAlice q +
      etaMax clm10Channel clm10Encoding *
        (1 - corrValue clm10Prior0 clm10Encoding clm10DetAlice q) <
      guessingSuccess clm10Prior0 clm10Channel clm10Encoding clm10DetAlice clm10PBGuess := by
  have hs :
      guessingSuccess clm10Prior0 clm10Channel clm10Encoding clm10DetAlice clm10PBGuess = 1 := by
    rw [clm10_pB_guess_eq, Fin.sum_univ_six]; norm_num [clm10Prior0]
  have hc :
      corrValue clm10Prior0 clm10Encoding clm10DetAlice (fun _ _ x' ↦ clm10PB x') = 1 / 2 := by
    rw [clm10_pB_corrValue_eq, Fin.sum_univ_six]; norm_num [clm10Prior0]
  refine ⟨clm10PB_isHypergraphProbModel_channel, clm10PB_not_isNormalizedOnDotted, hs, hc, ?_⟩
  rw [hs, hc, clm10_etaMax_eq_one_third]; norm_num

private lemma clm10DualNeigh_covers_01_all : ∀ a b : Fin 4, ∃ c : Fin 4, ∀ k : Fin 12,
    let x0 : Fin 24 := ⟨a.1, by omega⟩; let x1 : Fin 24 := ⟨4 + b.1, by omega⟩
    let x2 : Fin 24 := ⟨8 + c.1, by omega⟩; let z : Fin 24 := ⟨12 + k.1, by omega⟩
    (clm10MsgOf z ≠ clm10MsgOf x0 ∧ dotProduct (clm10Ray x0) (clm10Ray z) = 0) ∨
    (clm10MsgOf z ≠ clm10MsgOf x1 ∧ dotProduct (clm10Ray x1) (clm10Ray z) = 0) ∨
    (clm10MsgOf z ≠ clm10MsgOf x2 ∧ dotProduct (clm10Ray x2) (clm10Ray z) = 0) := by decide

private lemma clm10BetaAtt_num01_sum :
    clm10BetaNum (clm10BetaAtt 0) + clm10BetaNum (clm10BetaAtt 1) = 3 := by decide

private lemma clm10BetaWitness_att01_sum :
    clm10BetaWitness (clm10BetaAtt 0) + clm10BetaWitness (clm10BetaAtt 1) = 3 / 2 := by
  have hcast : (clm10BetaNum (clm10BetaAtt 0) : ℝ) + (clm10BetaNum (clm10BetaAtt 1) : ℝ) = 3 := by
    exact_mod_cast clm10BetaAtt_num01_sum
  simp only [clm10BetaWitness_eq]; linarith

private lemma clm10_beta_prior01_eq :
    weightedMaxPredictability clm10Prior01 clm10Encoding clm10Gamma = 3 / 4 := by
  refine le_antisymm ?_ (clm10_beta_ge_of_witness clm10Prior01_isProbDist (3 / 4) ?_)
  · refine clm10_beta_le_of_bound clm10Prior01_isProbDist (3 / 4) fun ξ hξ f hf ↦ ?_
    have hb (m : Fin 6) := clm10_msg_bounds (mem_clm10DottedBasis_iff.mp (hf m))
    let a0 : Fin 4 := ⟨(f 0).1, by have := hb 0; omega⟩
    let b0 : Fin 4 := ⟨(f 1).1 - 4, by have := hb 1; omega⟩
    obtain ⟨c0, hc0⟩ := clm10DualNeigh_covers_01_all a0 b0
    let x0 : Fin 24 := ⟨a0.1, by omega⟩; let x1 : Fin 24 := ⟨4 + b0.1, by omega⟩
    let x2 : Fin 24 := ⟨8 + c0.1, by omega⟩
    have hd (m : Fin 6) : (∑ z ∈ clm10DottedBasis m, ξ z) = 1 :=
      (sum_indicator_finset (fun _ ↦ mem_clm10Encoding) ξ).symm.trans
        (hξ.2 _ (enc_mem_completedScenarioHypergraph clm10Channel clm10Encoding m))
    have h345 : ∀ z : Fin 24, (if 12 ≤ z.1 then (1 : ℕ) else 0) =
        (if z ∈ clm10DottedBasis 3 then 1 else 0) + (if z ∈ clm10DottedBasis 4 then 1 else 0) +
          (if z ∈ clm10DottedBasis 5 then 1 else 0) := by decide
    have hsum12 : (∑ z : Fin 24, if 12 ≤ z.1 then ξ z else 0) = 3 := by
      have hpart (z : Fin 24) : (if 12 ≤ z.1 then ξ z else 0) =
          (if z ∈ clm10DottedBasis 3 then ξ z else 0) +
          (if z ∈ clm10DottedBasis 4 then ξ z else 0) +
          (if z ∈ clm10DottedBasis 5 then ξ z else 0) := by
        simpa [Nat.cast_add, add_mul] using congrArg (fun n : ℕ ↦ (n : ℝ) * ξ z) (h345 z)
      simp_rw [hpart, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, hd 3, hd 4,
        hd 5]; norm_num
    have hcov_sum : (∑ z : Fin 24, if 12 ≤ z.1 then ξ z else 0) ≤
        (∑ z ∈ clm10DualNeigh x0, ξ z) + (∑ z ∈ clm10DualNeigh x1, ξ z) +
          (∑ z ∈ clm10DualNeigh x2, ξ z) := by
      rw [← Finset.univ_inter (clm10DualNeigh x0), ← Finset.univ_inter (clm10DualNeigh x1),
        ← Finset.univ_inter (clm10DualNeigh x2)]
      simp_rw [← Finset.sum_ite_mem, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun z _ ↦ ?_
      have hnn (w : Fin 24) : 0 ≤ (if z ∈ clm10DualNeigh w then ξ z else 0) := by
        split_ifs; exacts [(hξ.1 z).1, le_rfl]
      by_cases hz12 : 12 ≤ z.1
      · simp only [hz12, ↓reduceIte]
        obtain ⟨k, hk⟩ : ∃ k : Fin 12, z = ⟨12 + k.1, by omega⟩ :=
          ⟨⟨z.1 - 12, by omega⟩, Fin.ext (by dsimp; omega)⟩
        rcases hc0 k with h0 | h1 | h2
        · have hz : z ∈ clm10DualNeigh x0 := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hk ▸ h0⟩
          simp only [hz, ↓reduceIte]; linarith [hnn x1, hnn x2]
        · have hz : z ∈ clm10DualNeigh x1 := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hk ▸ h1⟩
          simp only [hz, ↓reduceIte]; linarith [hnn x0, hnn x2]
        · have hz : z ∈ clm10DualNeigh x2 := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hk ▸ h2⟩
          simp only [hz, ↓reduceIte]; linarith [hnn x0, hnn x1]
      · simp only [hz12, ↓reduceIte]; linarith [hnn x0, hnn x1, hnn x2]
    have hx0 : f 0 = x0 := Fin.ext rfl
    have hx1 : f 1 = x1 := Fin.ext (by dsimp [x1, b0]; have := hb 1; omega)
    have hxy : ξ (f 0) + ξ (f 1) ≤ 3 / 2 := by
      rw [hx0, hx1]
      linarith [clm10Dual_eq hξ x0, clm10Dual_eq hξ x1, clm10Dual_eq hξ x2, (hξ.1 x2).1]
    rw [Fin.sum_univ_six]; simp only [clm10Prior01]; norm_num; linarith
  · rw [Fin.sum_univ_six]; simp only [clm10Prior01]; norm_num; linarith [clm10BetaWitness_att01_sum]

private lemma clm10_ncMaxSuccess_prior01_eq :
    ncMaxSuccess clm10Prior01 clm10Channel clm10Encoding = 5 / 6 := by
  refine clm10_ncMaxSuccess_eq_of_beta clm10Prior01_isProbDist (3 / 4) (5 / 6)
    clm10_beta_prior01_eq ?_ (by norm_num)
  rw [Fin.sum_univ_six]; simp only [clm10Prior01]; norm_num; linarith [clm10BetaWitness_att01_sum]

/-- Completed-scenario normalization counterexample: under `p(0) = p(1) = 1 / 2`, optimizing over
probabilistic models on `H(N)` (`clm10PB`) without dotted-edge normalization achieves
`S_Cl(CIG)_{H(N)} = 1`, strictly exceeding the true noncontextual bound `S_NC^{max}(Γ) = 5 / 6`.
Paper correspondence: Section 7.2, `ctxvsccarxivv6.tex:545-555`. -/
theorem clm10_pB_refutes_sClCIG_eq_sNC :
    IsHypergraphProbModel (channelHypergraph clm10Channel) clm10PB ∧
    ¬ IsHypergraphProbModel clm10Gamma clm10PB ∧
    classicalCIGSuccess clm10Prior01 clm10Channel clm10Encoding clm10DetAlice clm10PB = 1 ∧
    ncMaxSuccess clm10Prior01 clm10Channel clm10Encoding = 5 / 6 ∧
    ncMaxSuccess clm10Prior01 clm10Channel clm10Encoding <
      classicalCIGSuccess clm10Prior01 clm10Channel clm10Encoding clm10DetAlice clm10PB := by
  have hcl :
      classicalCIGSuccess clm10Prior01 clm10Channel clm10Encoding clm10DetAlice clm10PB = 1 := by
    rw [clm10_pB_classicalCIGSuccess_eq, Fin.sum_univ_six]; norm_num [clm10Prior01]
  refine ⟨clm10PB_isHypergraphProbModel_channel, clm10PB_not_isHypergraphProbModel_gamma,
    hcl, clm10_ncMaxSuccess_prior01_eq, ?_⟩
  rw [hcl, clm10_ncMaxSuccess_prior01_eq]; norm_num

end SourceBoundaryAndCounterexamples

section NonVacuityWitnesses

private lemma clm10_nonzero_coord : ∀ x : Fin 24, ∃ i : Fin 4, clm10Ray x i ≠ 0 := by decide

private lemma clm10_dottedBasis_card : ∀ m : Fin 6, (clm10DottedBasis m).card = 4 := by decide

private lemma clm10_ray_not_orthog_0_4 :
    dotProduct (clm10Ray 0) (clm10Ray 4) ≠ 0 := by decide

/-- Positive witness for `IsOrthogonalKSBasisSet` (Section 7.3, `ctxvsccarxivv6.tex:598-601`):
Peres's 24-ray KS set decomposes into `6` pairwise disjoint complete orthogonal bases
`clm10DottedBasis` in `ℂ^4`, with `5 = α(G_CLM10) < 6`. -/
theorem clm10_isOrthogonalKSBasisSet :
    IsOrthogonalKSBasisSet (fun (x : Fin 24) (i : Fin 4) ↦ (clm10Ray x i : ℂ))
      clm10DottedBasis := by
  refine ⟨fun x ↦ ?_, fun m ↦ ⟨by simp [clm10_dottedBasis_card m], fun x hx x' hx' hne ↦ ?_⟩,
    fun m₁ m₂ hne ↦ Finset.disjoint_left.mpr fun x h₁ h₂ ↦ hne
      ((mem_clm10DottedBasis_iff.mp h₁).symm.trans (mem_clm10DottedBasis_iff.mp h₂)), ?_⟩
  · obtain ⟨i, hi⟩ := clm10_nonzero_coord x
    exact ⟨i, Int.cast_ne_zero.mpr hi⟩
  · have hdot := clm10_dotted_orthog m x x'
      (mem_clm10DottedBasis_iff.mp hx) (mem_clm10DottedBasis_iff.mp hx') hne
    have hcomplex : ((dotProduct (clm10Ray x) (clm10Ray x') : ℤ) : ℂ) = 0 := by
      exact_mod_cast hdot
    simpa [dotProduct] using hcomplex
  · rintro ⟨f, hf, hind⟩
    have hinj : Function.Injective f := fun m₁ m₂ heq ↦ by
      have h1 := mem_clm10DottedBasis_iff.mp (hf m₁)
      have h2 := mem_clm10DottedBasis_iff.mp (hf m₂)
      rw [← h1, ← h2, heq]
    have hindG : (confusabilityGraph clm10Channel).IsIndepSet (Set.range f) := by
      rintro _ ⟨m₁, rfl⟩ _ ⟨m₂, rfl⟩ hne hadj
      rw [clm10_confusability_iff_orthog] at hadj
      refine hind ⟨m₁, rfl⟩ ⟨m₂, rfl⟩ hne ⟨hadj.1, ?_⟩
      have hcomplex : ((dotProduct (clm10Ray (f m₁)) (clm10Ray (f m₂)) : ℤ) : ℂ) = 0 := by
        exact_mod_cast hadj.2
      simpa [dotProduct] using hcomplex
    have hcard : (Finset.univ.image f).card ≤ (confusabilityGraph clm10Channel).indepNum :=
      SimpleGraph.IsIndepSet.card_le_indepNum (by simpa [Set.image_univ] using hindG)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
      clm10_indepNum_eq_five] at hcard
    omega

/-- Positive witness for `IsKSBasisSet` and `confusabilityGraph_indepNum_lt_of_isKSBasisSet`
on Peres's 24-ray channel (`α(G_CLM10) = 5 < 6`). -/
theorem clm10_isKSBasisSet :
    IsKSBasisSet (confusabilityGraph clm10Channel) clm10Encoding ∧
      (confusabilityGraph clm10Channel).indepNum < Fintype.card (Fin 6) := by
  have horth := clm10_isOrthogonalKSBasisSet.toIsKSBasisSet
  have hgraph : vectorOrthogGraph (fun (x : Fin 24) (i : Fin 4) ↦ (clm10Ray x i : ℂ)) =
      confusabilityGraph clm10Channel := by
    ext x x'
    rw [clm10_confusability_iff_orthog]
    constructor <;> rintro ⟨hne, hdot⟩ <;> refine ⟨hne, ?_⟩
    · have h0 : ((dotProduct (clm10Ray x) (clm10Ray x') : ℤ) : ℂ) = 0 := by
        simpa [dotProduct] using hdot
      exact Int.cast_eq_zero.mp h0
    · have h0 : ((dotProduct (clm10Ray x) (clm10Ray x') : ℤ) : ℂ) = 0 := by
        exact_mod_cast hdot
      simpa [dotProduct] using h0
  have hks : IsKSBasisSet (confusabilityGraph clm10Channel) clm10Encoding := by
    rw [isKSBasisSet_def] at horth ⊢
    simpa [hgraph, clm10Encoding_def] using horth
  refine ⟨hks, confusabilityGraph_indepNum_lt_of_isKSBasisSet hks ?_⟩
  ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨clm10MsgOf x, mem_clm10Encoding.mpr (mem_clm10DottedBasis_iff.mpr rfl)⟩

/-- Positive witness for `AdmitsZeroErrorCode` (Section 2.1, `ctxvsccarxivv6.tex:105-107`):
the 2-message sub-encoding `true ↦ {0}, false ↦ {4}` in `clm10Channel` admits the injective
zero-error selector `true ↦ 0, false ↦ 4`. -/
theorem clm10_subencoding_admitsZeroErrorCode :
    let enc2 : Bool → Set (Fin 24) := fun b ↦ if b then {0} else {4}
    AdmitsZeroErrorCode clm10Channel enc2 := by
  intro enc2
  refine ⟨fun b ↦ if b then 0 else 4, fun b ↦ by cases b <;> simp [enc2],
    fun b₁ b₂ h ↦ by cases b₁ <;> cases b₂ <;> simp_all, fun x₁ hx₁ x₂ hx₂ hne hadj ↦ ?_⟩
  rcases hx₁ with ⟨b₁, rfl⟩; rcases hx₂ with ⟨b₂, rfl⟩
  rw [clm10_confusability_iff_orthog] at hadj
  cases b₁ <;> cases b₂
  · exact hne rfl
  · exact clm10_ray_not_orthog_0_4 (dotProduct_comm (clm10Ray 4) (clm10Ray 0) ▸ hadj.2)
  · exact clm10_ray_not_orthog_0_4 hadj.2
  · exact hne rfl

/-- Non-degenerate joint-hypothesis witness (`Msg = Bool`, `X = PrevX`, `Y = PrevY`, `Λ = Bool`)
for `pnc_saturation_unique`, `pnc_saturation_iff`, `pnc_oneShotSuccess_le_classicalMaxSuccess`,
`oneShotSuccess_le_classicalMaxSuccess_of_isLocallyCausal`, and
`isLocallyCausal_of_isPrepNoncontextual_bob` (Section 4 & Appendix A). -/
theorem prevedel_pnc_saturation_unique_witness :
    ∃ (P : ProtocolData Bool PrevX PrevY) (ont : OntologicalModel P.toOperationalPM Bool)
      (pAlice : Bool → Bool → PrevX → ℝ),
      IsPrepNoncontextual ont ∧
      (∀ m₁ m₂ : Bool, SourceEquiv P.toOperationalPM m₁ m₂) ∧
      oneShotSuccess P = classicalMaxSuccess P.msgPrior P.channel ∧
      (∀ lam : Bool, IsDiscreteMarkovKernel (pAlice lam)) ∧
      (∀ lam m x, (∑ x' : PrevX, ont.muJoint false lam x') * pAlice lam m x =
        ont.muJoint m lam x) ∧
      (∀ lam : Bool,
        classicalStrategySuccess P.msgPrior P.channel (pAlice lam) (fun y m' ↦ ont.xi y lam m') =
          classicalMaxSuccess P.msgPrior P.channel → lam = true) ∧
      IsLocallyCausal P.toBipartiteBehavior := by
  obtain ⟨fA, fB, hfAB⟩ := exists_classicalDetSuccess_prevedelChannel_eq
  let P : ProtocolData Bool PrevX PrevY :=
    { msgPrior := fun _ ↦ (2 : ℝ)⁻¹
      msgPrior_dist := isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by simp⟩
      channel := prevedelChannel
      channel_kernel := isDiscreteMarkovKernel_prevedelChannel
      aliceProb := fun m x ↦ if x = fA m then 1 else 0
      aliceProb_kernel := fun m ↦ isProbDist_ite_eq (fA m)
      bobGuessProb := fun y _ _ m' ↦ if m' = fB y then 1 else 0
      bobGuessProb_kernel := fun ⟨y, _, _⟩ ↦ isProbDist_ite_eq (fB y) }
  let ont : OntologicalModel P.toOperationalPM Bool :=
    { muCond := fun _ _ lam ↦ if lam = true then 1 else 0
      muCond_kernel := fun _ ↦ isProbDist_ite_eq true
      xi := fun y lam m' ↦ if lam then (if m' = fB y then 1 else 0) else
        (if m' = false then 1 else 0)
      xi_kernel := fun ⟨y, lam⟩ ↦ by
        cases lam
        · exact isProbDist_ite_eq false
        · exact isProbDist_ite_eq (fB y)
      reproduces := fun y m m' x ↦ by
        simp only [ProtocolData.toOperationalPM_joint, ProtocolData.toOperationalPM_sourceProb,
          P, Fintype.sum_bool]
        by_cases hx : x = fA m <;> by_cases hm' : m' = fB y <;> simp [hx, hm'] }
  let pAlice : Bool → Bool → PrevX → ℝ :=
    fun lam m x ↦ if lam = true then (if x = fA m then 1 else 0) else
      (if x = (false, false) then 1 else 0)
  have hsat : oneShotSuccess P = classicalMaxSuccess P.msgPrior P.channel := by
    rw [oneShotSuccess_def, classicalMaxSuccess_prevedelChannel, ← hfAB, classicalDetSuccess_def]
    refine Finset.sum_congr rfl fun m _ ↦ congrArg ((2 : ℝ)⁻¹ * ·) ?_
    simp [P]
  refine ⟨P, ont, pAlice, fun m₁ m₂ lam ↦ by simp [ont, OntologicalModel.muJoint_def, P],
    fun m₁ m₂ y m' ↦ by simp [P], hsat,
    fun lam m ↦ by cases lam <;> [exact isProbDist_ite_eq (false, false);
      exact isProbDist_ite_eq (fA m)],
    fun lam m x ↦ ?_, fun lam hlam ↦ ?_, ?_⟩
  · cases lam
    · simp [ont, OntologicalModel.muJoint_def, pAlice]
    · simp [ont, OntologicalModel.muJoint_def, pAlice, P]
  · cases lam
    · rw [classicalStrategySuccess_def, classicalMaxSuccess_prevedelChannel] at hlam
      have hx : ∀ m : Bool, (∑ x : PrevX, pAlice false m x * ∑ y : PrevY, prevedelChannel x y *
          ∑ m' : Bool, ont.xi y false m' * (if m = m' then 1 else 0)) =
          ∑ y : PrevY, prevedelChannel (false, false) y * (if m = false then 1 else 0) :=
        fun m ↦ by
          rw [Finset.sum_eq_single (false, false)
            (fun x _ hne ↦ by simp [pAlice, hne]) (fun h ↦ absurd (Finset.mem_univ _) h)]
          simp only [pAlice, ont, ↓reduceIte, one_mul, Fintype.sum_bool, Bool.false_eq_true,
            zero_mul, zero_add, eq_comm]
      have hfalse : (∑ m : Bool, (2 : ℝ)⁻¹ * ∑ x : PrevX,
          pAlice false m x * ∑ y : PrevY, prevedelChannel x y *
            ∑ m' : Bool, ont.xi y false m' * (if m = m' then 1 else 0)) = 1 / 2 := by
        rw [Fintype.sum_bool, hx false, hx true]
        simp only [↓reduceIte, Bool.true_eq_false, mul_one, mul_zero, Finset.sum_const_zero,
          isDiscreteMarkovKernel_prevedelChannel.sum_eq_one]
        norm_num
      rw [hfalse] at hlam; norm_num at hlam
    · rfl
  · have hNS : IsNoSignalling P.toBipartiteBehavior :=
      ⟨fun m y y' x ↦ by simp [P], fun m m' y b ↦ by simp [P]⟩
    let ontBob :
        OntologicalModel (toBobOperationalPM P.toBipartiteBehavior hNS (0, false)) Bool :=
      { muCond := fun _ _ lam ↦ if lam = true then 1 else 0
        muCond_kernel := fun _ ↦ isProbDist_ite_eq true
        xi := fun y _ m' ↦ if m' = fB y then 1 else 0
        xi_kernel := fun ⟨y, _⟩ ↦ isProbDist_ite_eq (fB y)
        reproduces := fun y m m' x ↦ by
          simp only [toBobOperationalPM_joint, toBobOperationalPM_sourceProb,
            ProtocolData.toBipartiteBehavior_prob, P, Fintype.sum_bool]
          by_cases hx : x = fA m <;> by_cases hm' : m' = fB y <;>
            cases fB (0, false) <;> simp [hx, hm'] }
    exact isLocallyCausal_of_isPrepNoncontextual_bob P.toBipartiteBehavior hNS (0, false) ontBob
      fun m₁ m₂ lam ↦ by simp [ontBob, OntologicalModel.muJoint_def, P]

/-- Non-degenerate joint-hypothesis witness (`Msg = Fin 6`, `X = Fin 24`, `Y = Fin 18`, `Λ = Unit`)
for `pnc_mnc_cig_bound`, `corrValue_le_weightedMaxPredictability_of_pnc_mnc`, and
`pnc_mnc_cig_le_etaMax_add_beta` (Section 7.2). -/
theorem clm10_pnc_mnc_cig_witness :
    ∃ (op : OperationalPM (Fin 6) (Fin 24) (Fin 18 ⊕ Fin 6) (Fin 24))
      (ont : OntologicalModel op Unit),
      op.sourceProb = clm10DetAlice ∧
      (∀ m₁ m₂ : Fin 6, SourceEquiv op m₁ m₂) ∧
      IsPrepNoncontextual ont ∧
      IsMeasNoncontextual ont ∧
      (∀ x' y₁ y₂, 0 < clm10Channel x' y₁ → 0 < clm10Channel x' y₂ →
        MeasEquiv op (Sum.inl y₁) x' (Sum.inl y₂) x') ∧
      (∀ x' y m', 0 < clm10Channel x' y → x' ∈ clm10Encoding m' →
        MeasEquiv op (Sum.inl y) x' (Sum.inr m') x') ∧
      (∀ y lam x', ¬ (0 < clm10Channel x' y) → ont.xi (Sum.inl y) lam x' = 0) ∧
      (∀ m' lam x', x' ∉ clm10Encoding m' → ont.xi (Sum.inr m') lam x' = 0) := by
  obtain ⟨op, ont, h1, h2, h3, h4, h5, h6, h7, h8, _⟩ :=
    exists_pnc_mnc_model_realizing clm10UniformPrior_isProbDist
      clm10BetaWitness_isHypergraphProbModel clm10DetAlice_kernel clm10DetAlice_isEncodingSupported
  exact ⟨op, ont, h1, h2, h3, h4, h5, h6, h7, h8⟩

private def peres18SolidQuad (y : Fin 12) : Fin 24 × Fin 24 × Fin 24 × Fin 24 :=
  match y.1 with
  | 0  => (0, 2, 18, 19)  | 1  => (0, 3, 22, 23)
  | 2  => (1, 2, 20, 21)  | 3  => (1, 3, 16, 17)
  | 4  => (4, 5, 13, 15)  | 5  => (4, 7, 21, 23)
  | 6  => (5, 6, 20, 22)  | 7  => (6, 7, 12, 14)
  | 8  => (8, 9, 13, 14)  | 9  => (8, 10, 17, 18)
  | 10 => (9, 11, 16, 19) | _  => (10, 11, 12, 15)

private def peres18DottedQuad (m : Fin 6) : Fin 24 × Fin 24 × Fin 24 × Fin 24 :=
  match m.1 with
  | 0 => (0, 1, 14, 15)  | 1 => (2, 3, 12, 13)
  | 2 => (4, 6, 17, 19)  | 3 => (5, 7, 16, 18)
  | 4 => (8, 11, 20, 23) | _ => (9, 10, 21, 22)

private def peres18SolidMem (y : Fin 12) (x : Fin 24) : Bool :=
  let q := peres18SolidQuad y
  x == q.1 || x == q.2.1 || x == q.2.2.1 || x == q.2.2.2

private def peres18SolidBasis (y : Fin 12) : Finset (Fin 24) :=
  let q := peres18SolidQuad y
  {q.1, q.2.1, q.2.2.1, q.2.2.2}

private lemma mem_peres18SolidBasis_iff (y : Fin 12) (x : Fin 24) :
    x ∈ peres18SolidBasis y ↔ peres18SolidMem y x = true := by
  simp [peres18SolidBasis, peres18SolidMem]; tauto

private def peres18DottedBasis (m : Fin 6) : Finset (Fin 24) :=
  let q := peres18DottedQuad m
  {q.1, q.2.1, q.2.2.1, q.2.2.2}

private def peres18DottedElem (m : Fin 6) (i : Fin 4) : Fin 24 :=
  let q := peres18DottedQuad m
  match i.1 with | 0 => q.1 | 1 => q.2.1 | 2 => q.2.2.1 | _ => q.2.2.2

private lemma peres18_solid_deg : ∀ x : Fin 24,
    (Finset.univ.filter fun y : Fin 12 ↦ x ∈ peres18SolidBasis y).card = 2 := by decide

private lemma peres18_solid_card : ∀ y : Fin 12, (peres18SolidBasis y).card = 4 := by decide

private lemma peres18_dotted_card : ∀ m : Fin 6, (peres18DottedBasis m).card = 4 := by decide

private lemma peres18_dotted_disj : ∀ m₁ m₂ : Fin 6, m₁ ≠ m₂ →
    Disjoint (peres18DottedBasis m₁) (peres18DottedBasis m₂) := by decide

private lemma peres18_dotted_no_shared_solid : ∀ m : Fin 6, ∀ x x' : Fin 24,
    x ∈ peres18DottedBasis m → x' ∈ peres18DottedBasis m → x ≠ x' →
      ∀ y : Fin 12, ¬ (x ∈ peres18SolidBasis y ∧ x' ∈ peres18SolidBasis y) := by decide

private lemma peres18_dottedElem_mem : ∀ m : Fin 6, ∀ i : Fin 4,
    peres18DottedElem m i ∈ peres18DottedBasis m := by decide

private lemma peres18_mem_dottedBasis_iff : ∀ m : Fin 6, ∀ x : Fin 24,
    x ∈ peres18DottedBasis m ↔ ∃ i : Fin 4, peres18DottedElem m i = x := by decide

private def peres18Choice (a b c d e f : Fin 4) (m : Fin 6) : Fin 24 :=
  match m.1 with
  | 0 => peres18DottedElem 0 a
  | 1 => peres18DottedElem 1 b
  | 2 => peres18DottedElem 2 c
  | 3 => peres18DottedElem 3 d
  | 4 => peres18DottedElem 4 e
  | _ => peres18DottedElem 5 f

private def peres18CheckAll : Bool :=
  (List.finRange 4).all fun a ↦
  (List.finRange 4).all fun b ↦
  (List.finRange 4).all fun c ↦
  (List.finRange 4).all fun d ↦
  (List.finRange 4).all fun e ↦
  (List.finRange 4).all fun f ↦
    (List.finRange 12).any fun y ↦
      2 ≤ (List.finRange 6).countP fun m ↦
        peres18SolidMem y (peres18Choice a b c d e f m)

private lemma peres18CheckAll_eq_true : peres18CheckAll = true := by decide +kernel

private lemma peres18_transversal_shares_solid (a b c d e f : Fin 4) :
    ∃ m₁ m₂ : Fin 6, m₁ ≠ m₂ ∧ ∃ y : Fin 12,
      peres18SolidMem y (peres18Choice a b c d e f m₁) = true ∧
      peres18SolidMem y (peres18Choice a b c d e f m₂) = true := by
  have hall := peres18CheckAll_eq_true
  simp only [peres18CheckAll, List.all_eq_true, List.mem_finRange, true_implies,
    List.any_eq_true, decide_eq_true_eq] at hall
  obtain ⟨y, hy⟩ := hall a b c d e f
  let p : Fin 6 → Bool := fun m ↦ peres18SolidMem y (peres18Choice a b c d e f m)
  have hlen : 2 ≤ ((List.finRange 6).filter p).length := by
    simpa [List.countP_eq_length_filter] using hy.2
  have hnd : ((List.finRange 6).filter p).Nodup := (List.nodup_finRange 6).filter p
  rcases hlist : (List.finRange 6).filter p with _ | ⟨m₁, _ | ⟨m₂, rest⟩⟩
  · simp [hlist] at hlen
  · simp [hlist] at hlen
  · rw [hlist] at hnd
    have hm₁ : p m₁ = true := (List.mem_filter.mp (hlist ▸ List.mem_cons_self)).2
    have hm₂ : p m₂ = true :=
      (List.mem_filter.mp (hlist ▸ List.mem_cons_of_mem m₁ List.mem_cons_self)).2
    exact ⟨m₁, m₂, fun h ↦ (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self), y, hm₁, hm₂⟩

/-- Non-degenerate joint-hypothesis witness (`Msg = Fin 6`, `X = Fin 24`, `Y = Fin 12`) for
repaired Special Case 2 (`ncMaxSuccess_le_beta_of_etaMax_eq_zero`,
`quantum_advantage_of_sImperf_eq_zero`, and
`quantum_advantage_of_sImperf_eq_zero_of_etaMax_eq_zero`, Appendix E, `ctxvsccarxivv6.tex:593,845`)
via the 18-basis (`12` solid + `6` dotted) Peres sub-hypergraph, where `η_max = 0`,
`S_imperf = 0`, `Corr = 1 > 5 / 6 ≥ β(Γ, p)`, and `S = 1 > S_NC^{max}`. -/
theorem peres18_etaMax_zero_quantum_advantage_witness :
    ∃ (N : Fin 24 → Fin 12 → ℝ) (enc : Fin 6 → Set (Fin 24))
      (aliceProb : Fin 6 → Fin 24 → ℝ) (bobGuess : Fin 12 → Fin 6 → Fin 24 → Fin 24 → ℝ)
      (q : Fin 6 → Fin 24 → Fin 24 → ℝ),
      IsDiscreteMarkovKernel N ∧
      IsEncodingSupported enc aliceProb ∧
      (∀ y m x x', bobGuess y m x x' = if 0 < N x' y then q m x x' else 0) ∧
      sImperf clm10UniformPrior N enc aliceProb q = 0 ∧
      etaMax N enc = 0 ∧
      ncMaxSuccess clm10UniformPrior N enc ≤
        weightedMaxPredictability clm10UniformPrior enc (completedScenarioHypergraph N enc) ∧
      corrValue clm10UniformPrior enc aliceProb q >
        weightedMaxPredictability clm10UniformPrior enc (completedScenarioHypergraph N enc) ∧
      guessingSuccess clm10UniformPrior N enc aliceProb bobGuess >
        ncMaxSuccess clm10UniformPrior N enc := by
  classical
  let N : Fin 24 → Fin 12 → ℝ := fun x y ↦ if x ∈ peres18SolidBasis y then (2 : ℝ)⁻¹ else 0
  let enc : Fin 6 → Set (Fin 24) := fun m ↦ (peres18DottedBasis m : Set (Fin 24))
  let aliceProb : Fin 6 → Fin 24 → ℝ :=
    fun m x ↦ if x ∈ peres18DottedBasis m then (4 : ℝ)⁻¹ else 0
  let q : Fin 6 → Fin 24 → Fin 24 → ℝ := fun _ x x' ↦ if x = x' then 1 else 0
  let bobGuess : Fin 12 → Fin 6 → Fin 24 → Fin 24 → ℝ :=
    fun y m x x' ↦ if 0 < N x' y then q m x x' else 0
  have hN : IsDiscreteMarkovKernel N := fun x ↦ isProbDist_iff.mpr
    ⟨fun y ↦ by dsimp [N]; split_ifs <;> norm_num, by
      have hterm (y : Fin 12) : N x y = if y ∈ Finset.univ.filter
          (fun y : Fin 12 ↦ x ∈ peres18SolidBasis y) then (2 : ℝ)⁻¹ else 0 := by
        simp [N]
      simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
        peres18_solid_deg x]; norm_num⟩
  have hsupp : IsEncodingSupported enc aliceProb := fun m x hx ↦ by
    have hnx : x ∉ peres18DottedBasis m := hx
    simp [aliceProb, hnx]
  have himperf : sImperf clm10UniformPrior N enc aliceProb q = 0 := by
    rw [sImperf_def]
    refine Finset.sum_eq_zero fun m _ ↦ mul_eq_zero_of_right _ (Finset.sum_eq_zero fun x _ ↦ ?_)
    by_cases hx : x ∈ enc m
    · simp only [hx, Set.indicator_of_mem]
      refine Finset.sum_eq_zero fun x' _ ↦ ?_
      by_cases hx' : x' ∈ enc m <;> by_cases heq : x = x' <;> simp [hx', heq, q]
    · simp [hx]
  have h01_eta : confusabilityEta N 0 1 = 0 := by
    rw [confusabilityEta_def]; refine Finset.sum_eq_zero fun y _ ↦ ?_
    by_cases h0 : (0 : Fin 24) ∈ peres18SolidBasis y <;>
      by_cases h1 : (1 : Fin 24) ∈ peres18SolidBasis y
    · exact False.elim (peres18_dotted_no_shared_solid 0 0 1
        (by decide) (by decide) (by decide) y ⟨h0, h1⟩)
    · simp [N, h1]
    · simp [N, h0]
    · simp [N, h0]
  have hetaSet : msgPairEtaSet N enc = {0} := by
    ext r; rw [msgPairEtaSet_def, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨m, x, hx, x', hx', hne, rfl⟩
      rw [confusabilityEta_def]; refine Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hxy : x ∈ peres18SolidBasis y <;> by_cases hx'y : x' ∈ peres18SolidBasis y
      · exact False.elim (peres18_dotted_no_shared_solid m x x' hx hx' hne y ⟨hxy, hx'y⟩)
      · simp [N, hx'y]
      · simp [N, hxy]
      · simp [N, hxy]
    · rintro rfl
      exact ⟨0, 0, by decide, 1, by decide, by decide, h01_eta⟩
  have hmax : etaMax N enc = 0 := by rw [etaMax_def, hetaSet, csSup_singleton]
  let Γ := completedScenarioHypergraph N enc
  have hmemS (y : Fin 12) (x : Fin 24) : x ∈ inputSupport N y ↔ x ∈ peres18SolidBasis y := by
    by_cases hx : x ∈ peres18SolidBasis y <;> simp [N, hx]
  have hmemD (m : Fin 6) (x : Fin 24) : x ∈ enc m ↔ x ∈ peres18DottedBasis m := Iff.rfl
  let ν₀ : Fin 24 → ℝ := fun _ ↦ (4 : ℝ)⁻¹
  have hν₀ : IsHypergraphProbModel Γ ν₀ := by
    refine ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, ?_⟩
    rintro e (⟨y, rfl⟩ | ⟨m, rfl⟩)
    · rw [sum_indicator_finset (hmemS y), Finset.sum_const, peres18_solid_card y]; norm_num
    · rw [sum_indicator_finset (hmemD m), Finset.sum_const, peres18_dotted_card m]; norm_num
  have hbeta : weightedMaxPredictability clm10UniformPrior enc Γ ≤ 5 / 6 := by
    have _ : Nonempty {f : Fin 24 → ℝ // IsHypergraphProbModel Γ f} := ⟨⟨ν₀, hν₀⟩⟩
    rw [weightedMaxPredictability_def]; refine ciSup_le fun ⟨ξ, hξ⟩ ↦ ?_
    have hchoose : ∀ m : Fin 6, ∃ i : Fin 4,
        (⨆ x : {x : Fin 24 // x ∈ enc m}, ξ x.1) ≤ ξ (peres18DottedElem m i) := by
      intro m
      have _ : Nonempty {x : Fin 24 // x ∈ enc m} :=
        ⟨⟨peres18DottedElem m 0, peres18_dottedElem_mem m 0⟩⟩
      obtain ⟨⟨x, hx⟩, hsup⟩ := Finite.exists_max fun x : {x : Fin 24 // x ∈ enc m} ↦ ξ x.1
      obtain ⟨i, rfl⟩ := (peres18_mem_dottedBasis_iff m x).mp hx
      exact ⟨i, ciSup_le hsup⟩
    choose f hf using hchoose
    obtain ⟨m₁, m₂, hne, y, hm₁, hm₂⟩ :=
      peres18_transversal_shares_solid (f 0) (f 1) (f 2) (f 3) (f 4) (f 5)
    have hchoice : ∀ m : Fin 6, peres18Choice (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) m =
        peres18DottedElem m (f m) := by
      intro m; fin_cases m <;> rfl
    rw [hchoice m₁, ← mem_peres18SolidBasis_iff] at hm₁
    rw [hchoice m₂, ← mem_peres18SolidBasis_iff] at hm₂
    have hxne : peres18DottedElem m₁ (f m₁) ≠ peres18DottedElem m₂ (f m₂) := fun heq ↦
      Finset.disjoint_left.mp (peres18_dotted_disj m₁ m₂ hne)
        (peres18_dottedElem_mem m₁ (f m₁)) (heq ▸ peres18_dottedElem_mem m₂ (f m₂))
    have hsumS : (∑ x ∈ peres18SolidBasis y, ξ x) = 1 :=
      (sum_indicator_finset (hmemS y) ξ).symm.trans
        (hξ.2 _ (inputSupport_mem_completedScenarioHypergraph N enc y))
    have hpair : ξ (peres18DottedElem m₁ (f m₁)) + ξ (peres18DottedElem m₂ (f m₂)) ≤ 1 := by
      have hsub :
          ({peres18DottedElem m₁ (f m₁), peres18DottedElem m₂ (f m₂)} : Finset (Fin 24)) ⊆
            peres18SolidBasis y := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦ (hξ.1 x).1
      rw [Finset.sum_pair hxne, hsumS] at hle; exact hle
    have hle5 : (∑ m : Fin 6, ξ (peres18DottedElem m (f m))) ≤ 5 := by
      have hsplit : (∑ m : Fin 6, ξ (peres18DottedElem m (f m))) =
          ξ (peres18DottedElem m₁ (f m₁)) + ξ (peres18DottedElem m₂ (f m₂)) +
          ∑ m ∈ (Finset.univ.erase m₁).erase m₂, ξ (peres18DottedElem m (f m)) := by
        rw [← Finset.add_sum_erase Finset.univ (fun m ↦ ξ (peres18DottedElem m (f m)))
          (Finset.mem_univ m₁),
          ← Finset.add_sum_erase (Finset.univ.erase m₁) (fun m ↦ ξ (peres18DottedElem m (f m)))
            (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ m₂⟩)]
        ring
      have hrest : (∑ m ∈ (Finset.univ.erase m₁).erase m₂, ξ (peres18DottedElem m (f m))) ≤ 4 := by
        calc _ ≤ ∑ _m ∈ (Finset.univ.erase m₁).erase m₂, (1 : ℝ) :=
              Finset.sum_le_sum fun m _ ↦ (hξ.1 _).2
          _ = (((Finset.univ.erase m₁).erase m₂).card : ℝ) := by simp
          _ = 4 := by
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ m₂⟩),
                Finset.card_erase_of_mem (Finset.mem_univ m₁), Finset.card_univ, Fintype.card_fin]
              norm_num
      linarith
    calc ∑ m : Fin 6, clm10UniformPrior m * ⨆ x : {x : Fin 24 // x ∈ enc m}, ξ x.1
        ≤ ∑ m : Fin 6, (6 : ℝ)⁻¹ * ξ (peres18DottedElem m (f m)) :=
          Finset.sum_le_sum fun m _ ↦ by
            rw [clm10UniformPrior_apply]; exact mul_le_mul_of_nonneg_left (hf m) (by norm_num)
      _ = (6 : ℝ)⁻¹ * ∑ m : Fin 6, ξ (peres18DottedElem m (f m)) := by rw [← Finset.mul_sum]
      _ ≤ 5 / 6 := by linarith
  have hcorr : corrValue clm10UniformPrior enc aliceProb q = 1 := by
    rw [corrValue_def]
    have hm (m : Fin 6) : (∑ x : Fin 24, (enc m).indicator (fun x ↦ aliceProb m x * q m x x) x) =
        1 := by
      have hterm (x : Fin 24) : (enc m).indicator (fun x ↦ aliceProb m x * q m x x) x =
          if x ∈ peres18DottedBasis m then (4 : ℝ)⁻¹ else 0 := by
        by_cases hx : x ∈ peres18DottedBasis m
        · have hxm : x ∈ enc m := hx
          simp [hxm, aliceProb, hx, q]
        · have hxm : x ∉ enc m := hx
          simp [hxm, hx]
      simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
        peres18_dotted_card m]; norm_num
    simp_rw [hm, mul_one, clm10UniformPrior_apply]; norm_num
  have hviol : corrValue clm10UniformPrior enc aliceProb q >
      weightedMaxPredictability clm10UniformPrior enc Γ := by linarith
  exact ⟨N, enc, aliceProb, bobGuess, q, hN, hsupp, fun _ _ _ _ ↦ rfl, himperf, hmax,
    ncMaxSuccess_le_beta_of_etaMax_eq_zero enc clm10UniformPrior_isProbDist hN hmax, hviol,
    quantum_advantage_of_sImperf_eq_zero_of_etaMax_eq_zero clm10UniformPrior_isProbDist hN hsupp
      (fun _ _ _ _ ↦ rfl) himperf hmax hviol⟩

end NonVacuityWitnesses

end Papers.arxiv_2006_00469
