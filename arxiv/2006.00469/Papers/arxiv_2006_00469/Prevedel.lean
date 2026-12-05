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

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2006_00469.Defs

import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FinCases

/-!
# Single-Bit Classical Communication and the Prevedel et al. Protocol

Formalization of Section 6 and Appendices C–D of Yadavalli–Kunjwal, *"Contextuality in
entanglement-assisted one-shot classical communication"* (`arXiv:2006.00469v4`, compiled source
`ctxvsccarxivv6.tex`), under standard Lean axioms:
- Section 6 (`sec6`): single-bit classical zero-error criterion
  (`classicalMaxSuccess < 1 ↔ confusabilityGraph N = ⊤`), KS-uncolourability, and non-existence
  of KS sets for complete-confusability channels;
- Prevedel et al. channel (`prevedelChannel`), encoding `prevedelEncoding`, and Bob's decoding
  strategy `(prevedelBobSettingProb, prevedelDecode)`;
- Appendix C (`prevedelsuccessprobability`, Eqs. (66)–(69)): exact CHSH reduction
  `S = 1/3 + (2/3) S_CHSH`, classical bound `S_Cl^{max} = 5/6`, quantum Tsirelson bound
  `S_Q ≤ 1/3 + (2 + √2)/6` for general POVMs with strict 2-qubit Bell-state attainment, and
  PR-box realization achieving `S = 1`;
- Appendix D (`prevedelgame`, Eqs. (70)–(74)): consistency check with the induced nonlocal game
  (`S_Bell = 1/2 + (1/2) S = 2/3 + (1/3) S_CHSH`, `bellLocalMaxWinProb = 11/12`).
-/

public section

namespace Papers.arxiv_2006_00469

open Matrix ProbabilityTheory InformationTheory Hypergraph
open scoped ComplexOrder Kronecker

section SingleBitCriterion

variable {Msg X Y : Type*}

/-- Every deterministic classical strategy over a probability prior and discrete Markov kernel
has one-shot success probability at most `1`.
Paper correspondence: Section 4.1 & Section 6, `ctxvsccarxivv6.tex:330`. -/
theorem classicalDetSuccess_le_one [Fintype Msg] [Fintype Y] [DecidableEq Msg]
    {p : Msg → ℝ} {N : X → Y → ℝ} (hp : IsProbDist p) (hN : IsDiscreteMarkovKernel N)
    (fA : Msg → X) (fB : Y → Msg) :
    classicalDetSuccess p N fA fB ≤ 1 := by
  rw [classicalDetSuccess_def]
  calc ∑ m : Msg, p m * ∑ y : Y, N (fA m) y * (if m = fB y then 1 else 0)
      ≤ ∑ m : Msg, p m * ∑ y : Y, N (fA m) y := Finset.sum_le_sum fun m _ ↦
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ by
          split_ifs <;> simp [hN.nonneg (fA m) y]) (hp.nonneg m)
    _ = 1 := by simp [hN.sum_eq_one, hp.sum_eq_one]

/-- Optimal deterministic classical one-shot success probability is at most `1`.
Paper correspondence: Section 4.1 & Section 6, `ctxvsccarxivv6.tex:330`. -/
theorem classicalMaxSuccess_le_one [Fintype Msg] [Nonempty Msg] [Nonempty X] [Fintype Y]
    [DecidableEq Msg] {p : Msg → ℝ} {N : X → Y → ℝ}
    (hp : IsProbDist p) (hN : IsDiscreteMarkovKernel N) :
    classicalMaxSuccess p N ≤ 1 := by
  rw [classicalMaxSuccess_def]; exact ciSup_le fun c ↦ classicalDetSuccess_le_one hp hN c.1 c.2

/-- If `α(G(N)) ≥ 2`, then any two-message prior (`|Msg| = 2`) can be communicated with
classical one-shot success probability `1` (zero error).
Paper correspondence: Section 6, `ctxvsccarxivv6.tex:330`. -/
theorem classicalMaxSuccess_eq_one_of_two_le_indepNum [Fintype Msg] [Finite X] [Nonempty X]
    [Fintype Y] [DecidableEq Msg] {p : Msg → ℝ} {N : X → Y → ℝ}
    (hcard : Fintype.card Msg = 2) (hp : IsProbDist p) (hN : IsDiscreteMarkovKernel N)
    (hind : 2 ≤ (confusabilityGraph N).indepNum) :
    classicalMaxSuccess p N = 1 := by
  classical
  obtain ⟨x₀, x₁, _, hnc⟩ : ∃ x₀ x₁ : X, x₀ ≠ x₁ ∧ ¬ Confusable N x₀ x₁ := by
    by_contra! h
    have htop : confusabilityGraph N = ⊤ := by
      ext x x'; simp only [SimpleGraph.top_adj, confusabilityGraph_adj]
      exact ⟨fun ha ↦ ha.1, fun hne ↦ ⟨hne, h x x' hne⟩⟩
    rw [confusabilityGraph_eq_top_iff_indepNum_eq_one] at htop; omega
  obtain ⟨m₀, m₁, hm_ne, huniv⟩ := Finset.card_eq_two.mp (Finset.card_univ.trans hcard)
  let _ : Nonempty Msg := ⟨m₀⟩
  have hall_m : ∀ m : Msg, m = m₀ ∨ m = m₁ := fun m ↦ by
    simpa [huniv] using Finset.mem_univ m
  let fA : Msg → X := fun m ↦ if m = m₀ then x₀ else x₁
  let fB : Y → Msg := fun y ↦ if 0 < N x₀ y then m₀ else m₁
  have hdet : classicalDetSuccess p N fA fB = 1 := by
    rw [classicalDetSuccess_def]
    have hm : ∀ m : Msg, (∑ y : Y, N (fA m) y * (if m = fB y then 1 else 0)) = 1 := fun m ↦ by
      suffices ∑ y : Y, N (fA m) y * (if m = fB y then 1 else 0) = ∑ y : Y, N (fA m) y by
        rw [this, hN.sum_eq_one]
      refine Finset.sum_congr rfl fun y _ ↦ ?_; dsimp only [fA, fB]
      rcases hall_m m with rfl | rfl <;> by_cases hy : 0 < N x₀ y
      · simp [hy]
      · simp [le_antisymm (not_lt.mp hy) (hN.nonneg x₀ y)]
      · have hnot : ¬ 0 < N x₁ y := fun h1 ↦ hnc ⟨y, hy, h1⟩
        simp [hm_ne.symm, le_antisymm (not_lt.mp hnot) (hN.nonneg x₁ y)]
      · simp [hy, hm_ne.symm]
    simp_rw [hm, mul_one, hp.sum_eq_one]
  refine le_antisymm (classicalMaxSuccess_le_one hp hN) ?_
  rw [classicalMaxSuccess_def, ← hdet]
  exact le_ciSup (Finite.bddAbove_range
    (fun c : (Msg → X) × (Y → Msg) ↦ classicalDetSuccess p N c.1 c.2)) (fA, fB)

/-- If a strictly positive prior over `|Msg| ≥ 2` messages achieves classical one-shot success
probability `1`, then `α(G(N)) ≥ 2` (in fact `|Msg| ≤ α(G(N))`).
Paper correspondence: Section 6, `ctxvsccarxivv6.tex:330` (with explicit positivity `∀ m, 0 < p m`,
empty hyperedge intersection `⋂₀ E(channelHypergraph N) = ∅`, and nonempty edge-set guards
where needed). -/
theorem two_le_indepNum_of_classicalMaxSuccess_eq_one [Fintype Msg] [Finite X] [Nonempty X]
    [Fintype Y] [DecidableEq Msg] {p : Msg → ℝ} {N : X → Y → ℝ}
    (hcard : 2 ≤ Fintype.card Msg) (hp : IsProbDist p) (hp_pos : ∀ m, 0 < p m)
    (hN : IsDiscreteMarkovKernel N) (hmax : classicalMaxSuccess p N = 1) :
    2 ≤ (confusabilityGraph N).indepNum := by
  let _ : Nonempty Msg := Fintype.card_pos_iff.mp (by omega)
  rw [classicalMaxSuccess_def] at hmax
  obtain ⟨⟨fA, fB⟩, hstrat⟩ := exists_eq_ciSup_of_finite
    (f := fun c : (Msg → X) × (Y → Msg) ↦ classicalDetSuccess p N c.1 c.2)
  rw [hmax, classicalDetSuccess_def] at hstrat
  have hterm_le : ∀ m : Msg,
      p m * ∑ y : Y, N (fA m) y * (if m = fB y then 1 else 0) ≤ p m := fun m ↦
    mul_le_of_le_one_right (hp.nonneg m) ((Finset.sum_le_sum fun y _ ↦ by
      split_ifs <;> simp [hN.nonneg (fA m) y]).trans_eq (hN.sum_eq_one (fA m)))
  have heq_m : ∀ m : Msg, ∑ y : Y, N (fA m) y * (if m = fB y then 1 else 0) = 1 := fun m ↦ by
    refine mul_left_cancel₀ (hp_pos m).ne' ?_; rw [mul_one]; by_contra hne
    linarith [Finset.sum_lt_sum (fun m' _ ↦ hterm_le m')
      ⟨m, Finset.mem_univ m, lt_of_le_of_ne (hterm_le m) hne⟩, hp.sum_eq_one]
  have hdec : ∀ m : Msg, ∀ y : Y, 0 < N (fA m) y → fB y = m := fun m y hy ↦ by
    by_contra hne
    have hlt := Finset.sum_lt_sum (fun y' _ ↦ show N (fA m) y' *
        (if m = fB y' then (1 : ℝ) else 0) ≤ N (fA m) y' by
          split_ifs <;> simp [hN.nonneg (fA m) y'])
      ⟨y, Finset.mem_univ y, by simp [Ne.symm hne, hy]⟩
    linarith [heq_m m, hN.sum_eq_one (fA m)]
  have hinj : Function.Injective fA := fun m₁ m₂ heq ↦ by
    obtain ⟨y, hy⟩ := (hN (fA m₁)).exists_pos
    exact (hdec m₁ y hy).symm.trans (hdec m₂ y (heq ▸ hy))
  have hind : (confusabilityGraph N).IsIndepSet (Set.range fA) := by
    rintro _ ⟨m₁, rfl⟩ _ ⟨m₂, rfl⟩ hne ⟨_, y, hy1, hy2⟩
    exact hne (congrArg fA ((hdec m₁ y hy1).symm.trans (hdec m₂ y hy2)))
  have hle := card_msg_le_indepNum_of_zeroErrorSelector N (fun m ↦ {fA m}) fA
    (fun _ ↦ Set.mem_singleton _) hinj hind
  rw [Nat.card_eq_fintype_card] at hle; omega

/-- Single-bit classical communication criterion (Sec 6): for any two-message strictly positive
prior and discrete Markov kernel `N`, `classicalMaxSuccess p N < 1 ↔ confusabilityGraph N = ⊤`.
Paper correspondence: Section 6, `ctxvsccarxivv6.tex:330` (with explicit positivity `∀ m, 0 < p m`,
empty hyperedge intersection `⋂₀ E(channelHypergraph N) = ∅`, and nonempty edge-set guards
where needed). -/
theorem classicalMaxSuccess_lt_one_iff_confusabilityGraph_eq_top [Fintype Msg] [Finite X]
    [Nonempty X] [Fintype Y] [DecidableEq Msg] {p : Msg → ℝ} {N : X → Y → ℝ}
    (hcard : Fintype.card Msg = 2) (hp : IsProbDist p) (hp_pos : ∀ m, 0 < p m)
    (hN : IsDiscreteMarkovKernel N) :
    classicalMaxSuccess p N < 1 ↔ confusabilityGraph N = ⊤ := by
  let _ : Nonempty Msg := Fintype.card_pos_iff.mp (by omega)
  have hle1 := classicalMaxSuccess_le_one hp hN
  rw [confusabilityGraph_eq_top_iff_indepNum_eq_one]
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have h1le : 1 ≤ (confusabilityGraph N).indepNum := by
    simpa using SimpleGraph.IsIndepSet.card_le_indepNum (G := confusabilityGraph N)
      (t := ({x₀} : Finset X)) fun a ha b hb hab _ ↦ by
        simp at ha hb; exact hab (ha.trans hb.symm)
  exact ⟨fun hlt ↦ by by_contra hne1; linarith
      [classicalMaxSuccess_eq_one_of_two_le_indepNum hcard hp hN (by omega)],
    fun hind1 ↦ lt_of_le_of_ne hle1 fun h1 ↦ by
      have h2 := two_le_indepNum_of_classicalMaxSuccess_eq_one (by omega) hp hp_pos hN h1; omega⟩

/-- Equivalently, `classicalMaxSuccess p N < 1 ↔ (confusabilityGraph N).indepNum = 1`.
Paper correspondence: Section 6, `ctxvsccarxivv6.tex:330` (with explicit positivity `∀ m, 0 < p m`,
empty hyperedge intersection `⋂₀ E(channelHypergraph N) = ∅`, and nonempty edge-set guards
where needed). -/
theorem classicalMaxSuccess_lt_one_iff_indepNum_eq_one [Fintype Msg] [Finite X] [Nonempty X]
    [Fintype Y] [DecidableEq Msg] {p : Msg → ℝ} {N : X → Y → ℝ}
    (hcard : Fintype.card Msg = 2) (hp : IsProbDist p) (hp_pos : ∀ m, 0 < p m)
    (hN : IsDiscreteMarkovKernel N) :
    classicalMaxSuccess p N < 1 ↔ (confusabilityGraph N).indepNum = 1 := by
  rw [classicalMaxSuccess_lt_one_iff_confusabilityGraph_eq_top hcard hp hp_pos hN,
    confusabilityGraph_eq_top_iff_indepNum_eq_one]

/-- Specialization of the single-bit classical communication criterion to `Bool` with the uniform
prior `fun _ ↦ 2⁻¹`. Paper correspondence: Section 6, `ctxvsccarxivv6.tex:330`. -/
theorem classicalMaxSuccess_uniform_bool_lt_one_iff_confusabilityGraph_eq_top [Finite X]
    [Nonempty X] [Fintype Y] {N : X → Y → ℝ} (hN : IsDiscreteMarkovKernel N) :
    classicalMaxSuccess (fun _ : Bool ↦ (2 : ℝ)⁻¹) N < 1 ↔ confusabilityGraph N = ⊤ :=
  classicalMaxSuccess_lt_one_iff_confusabilityGraph_eq_top Fintype.card_bool
    ⟨fun _ ↦ by positivity, by simp⟩ (fun _ ↦ by positivity) hN

/-- Any channel with complete confusability graph, nonempty hyperedge set, and empty hyperedge
intersection is a Kochen–Specker (KS) channel.
Paper correspondence: Section 6, footnote 7, `ctxvsccarxivv6.tex:330` (adding explicit nonempty
hyperedge-set and empty-intersection hypotheses). -/
theorem isKSChannel_of_confusabilityGraph_eq_top {N : X → Y → ℝ}
    (htop : confusabilityGraph N = ⊤) (hne : E(channelHypergraph N).Nonempty)
    (hempty : ⋂₀ E(channelHypergraph N) = ∅) :
    IsKSChannel N := by
  rintro ⟨f, hf⟩
  obtain ⟨e₀, he₀⟩ := hne; obtain ⟨x₀, ⟨hx₀e, hx₀f⟩, _⟩ := hf e₀ he₀
  obtain ⟨e₁, he₁, hx₀_notin⟩ : ∃ e₁ ∈ E(channelHypergraph N), x₀ ∉ e₁ := by
    by_contra! hall; have hx := Set.mem_sInter.mpr hall; rwa [hempty] at hx
  obtain ⟨x₁, ⟨hx₁e, hx₁f⟩, _⟩ := hf e₁ he₁
  have hne_x : x₀ ≠ x₁ := fun h ↦ hx₀_notin (h ▸ hx₁e)
  obtain ⟨y, hy0, hy1⟩ := (htop ▸ show (⊤ : SimpleGraph X).Adj x₀ x₁ from hne_x).2
  obtain ⟨_, _, huniq⟩ := hf (inputSupport N y) ⟨y, rfl⟩
  exact hne_x ((huniq x₀ ⟨hy0, hx₀f⟩).trans (huniq x₁ ⟨hy1, hx₁f⟩).symm)

/-- A complete-confusability channel satisfying the nonempty-edge and empty-intersection
conditions admits no KS set in any nonempty dimension `d`.
Paper correspondence: Section 6, `ctxvsccarxivv6.tex:330`. -/
theorem not_admitsKSSet_of_confusabilityGraph_eq_top {N : X → Y → ℝ}
    (htop : confusabilityGraph N = ⊤) (hne : E(channelHypergraph N).Nonempty)
    (hempty : ⋂₀ E(channelHypergraph N) = ∅)
    (d : Type*) [Fintype d] [DecidableEq d] [Nonempty d] :
    ¬ AdmitsKSSet (channelHypergraph N) d := by
  rintro ⟨P, _, horth, hcover⟩
  have hzero : ∀ x₀ : X, P x₀ = 0 := fun x₀ ↦ by
    obtain ⟨e, he, hx₀_notin⟩ : ∃ e ∈ E(channelHypergraph N), x₀ ∉ e := by
      by_contra! hall; have hx := Set.mem_sInter.mpr hall; rwa [hempty] at hx
    obtain ⟨s, hs_coe, hs_sum⟩ := hcover e he
    calc P x₀ = P x₀ * ∑ x ∈ s, P x := by rw [hs_sum, mul_one]
      _ = ∑ x ∈ s, P x₀ * P x := Finset.mul_sum _ _ _
      _ = 0 := Finset.sum_eq_zero fun x hx ↦
          horth x₀ x (fun h ↦ hx₀_notin (h ▸ hs_coe ▸ hx)) <|
            confusable_iff_hypergraph_adj.mp <|
              (htop ▸ show (⊤ : SimpleGraph X).Adj x₀ x from
                fun h ↦ hx₀_notin (h ▸ hs_coe ▸ hx)).2
  obtain ⟨e₀, he₀⟩ := hne; obtain ⟨s₀, _, hs₀⟩ := hcover e₀ he₀
  rw [Finset.sum_eq_zero fun x _ ↦ hzero x] at hs₀
  obtain ⟨i₀⟩ := ‹Nonempty d›; have h01 := congrArg (· i₀ i₀) hs₀; simp at h01

end SingleBitCriterion

section PrevedelChannel

/-- Two-bit input alphabet `X = {00, 01, 10, 11}` (`Bool × Bool`). -/
abbrev PrevX : Type := Bool × Bool

/-- Six-element output alphabet `Y = {(1,0),(2,0),(P,0),(1,1),(2,1),(P,1)}` (`Fin 3 × Bool`). -/
abbrev PrevY : Type := Fin 3 × Bool

/-- The Prevedel et al. 3-regular output-uniform classical channel `N(y | x) = 1/3` on
`y ∈ {(0, x.1), (1, x.2), (2, x.1 ⊕ x.2)}`.
Paper correspondence: Section 6, `ctxvsccarxivv6.tex:334`. -/
@[expose]
noncomputable def prevedelChannel (x : PrevX) (y : PrevY) : ℝ :=
  if y = (0, x.1) ∨ y = (1, x.2) ∨ y = (2, xor x.1 x.2) then (3 : ℝ)⁻¹ else 0

lemma prevedelChannel_def (x : PrevX) (y : PrevY) : prevedelChannel x y =
    if y = (0, x.1) ∨ y = (1, x.2) ∨ y = (2, xor x.1 x.2) then (3 : ℝ)⁻¹ else 0 := rfl

@[simp]
lemma prevedelChannel_apply (x : PrevX) (y : PrevY) : prevedelChannel x y =
    if y = (0, x.1) ∨ y = (1, x.2) ∨ y = (2, xor x.1 x.2) then (3 : ℝ)⁻¹ else 0 := rfl

lemma mem_outputSupport_prevedelChannel {x : PrevX} {y : PrevY} :
    y ∈ outputSupport prevedelChannel x ↔
      y = (0, x.1) ∨ y = (1, x.2) ∨ y = (2, xor x.1 x.2) := by
  rw [mem_outputSupport, prevedelChannel_apply]
  by_cases h : y = (0, x.1) ∨ y = (1, x.2) ∨ y = (2, xor x.1 x.2) <;> simp [h]

lemma mem_inputSupport_prevedelChannel {y : PrevY} {x : PrevX} :
    x ∈ inputSupport prevedelChannel y ↔
      y = (0, x.1) ∨ y = (1, x.2) ∨ y = (2, xor x.1 x.2) :=
  mem_outputSupport_prevedelChannel

/-- `prevedelChannel` is 3-regular and output-uniform (`k = 3`).
Paper correspondence: Section 6, `ctxvsccarxivv6.tex:334`. -/
theorem isKRegularOutputUniform_prevedelChannel :
    IsKRegularOutputUniform prevedelChannel 3 := by
  classical
  refine ⟨by norm_num, fun x ↦ ⟨?_, fun y ↦ ?_⟩⟩
  · have hfilt : (Finset.univ.filter fun y ↦ y ∈ outputSupport prevedelChannel x) =
        {(0, x.1), (1, x.2), (2, xor x.1 x.2)} := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        mem_outputSupport_prevedelChannel, Finset.mem_insert, Finset.mem_singleton]
    rw [hfilt, Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp)]
  · rw [prevedelChannel_apply, mem_outputSupport_prevedelChannel]
    by_cases h : y = (0, x.1) ∨ y = (1, x.2) ∨ y = (2, xor x.1 x.2) <;> simp [h]

/-- `prevedelChannel` is a discrete Markov kernel. -/
theorem isDiscreteMarkovKernel_prevedelChannel :
    IsDiscreteMarkovKernel prevedelChannel :=
  isKRegularOutputUniform_prevedelChannel.isDiscreteMarkovKernel

private lemma confusable_prevedelChannel (x x' : PrevX) : Confusable prevedelChannel x x' := by
  rcases x with ⟨a₁, a₂⟩; rcases x' with ⟨b₁, b₂⟩
  by_cases h1 : a₁ = b₁
  · exact ⟨(0, a₁), by simp, by simp [h1]⟩
  · by_cases h2 : a₂ = b₂
    · exact ⟨(1, a₂), by simp, by simp [h2]⟩
    · exact ⟨(2, xor a₁ a₂), by simp, by
        cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp_all⟩

/-- The confusability graph of `prevedelChannel` is the complete graph `K_4`.
Paper correspondence: Section 6, `ctxvsccarxivv6.tex:334`. -/
theorem confusabilityGraph_prevedelChannel :
    confusabilityGraph prevedelChannel = ⊤ := by
  ext x x'; simp only [confusabilityGraph_adj, SimpleGraph.top_adj]
  exact ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, confusable_prevedelChannel x x'⟩⟩

/-- Independence number `α(G(prevedelChannel)) = 1`. -/
theorem indepNum_prevedelChannel :
    (confusabilityGraph prevedelChannel).indepNum = 1 :=
  (confusabilityGraph_eq_top_iff_indepNum_eq_one _).mp confusabilityGraph_prevedelChannel

private lemma sInter_channelHypergraph_prevedelChannel_eq_empty :
    ⋂₀ E(channelHypergraph prevedelChannel) = ∅ := by
  ext x; simp only [Set.mem_sInter, channelHypergraph_edgeSet, Set.mem_range, forall_exists_index,
    forall_apply_eq_imp_iff, mem_inputSupport_prevedelChannel, Set.mem_empty_iff_false, iff_false]
  intro h; rcases h (0, !x.1) with h1 | h1 | h1 <;> simp at h1

/-- `prevedelChannel` is a KS channel.
Paper correspondence: Section 6, `ctxvsccarxivv6.tex:330,334`. -/
theorem isKSChannel_prevedelChannel : IsKSChannel prevedelChannel :=
  isKSChannel_of_confusabilityGraph_eq_top confusabilityGraph_prevedelChannel
    ⟨inputSupport prevedelChannel (0, false), (0, false), rfl⟩
    sInter_channelHypergraph_prevedelChannel_eq_empty

/-- `prevedelChannel` admits no KS set in any nonempty dimension `d`.
Paper correspondence: Section 6, `ctxvsccarxivv6.tex:330`. -/
theorem not_admitsKSSet_prevedelChannel (d : Type*) [Fintype d] [DecidableEq d] [Nonempty d] :
    ¬ AdmitsKSSet (channelHypergraph prevedelChannel) d :=
  not_admitsKSSet_of_confusabilityGraph_eq_top confusabilityGraph_prevedelChannel
    ⟨inputSupport prevedelChannel (0, false), (0, false), rfl⟩
    sInter_channelHypergraph_prevedelChannel_eq_empty d

/-- Message encoding `X_{m=0} = {00, 01}`, `X_{m=1} = {10, 11}`.
Paper correspondence: Eq. (21), `ctxvsccarxivv6.tex:337-340`. -/
@[expose]
def prevedelEncoding (m : Bool) : Set PrevX := {x : PrevX | x.1 = m}

lemma prevedelEncoding_def (m : Bool) : prevedelEncoding m = {x : PrevX | x.1 = m} := rfl

@[simp]
lemma mem_prevedelEncoding {m : Bool} {x : PrevX} : x ∈ prevedelEncoding m ↔ x.1 = m := Iff.rfl

/-- `prevedelEncoding` is a valid encoding over `prevedelChannel`. -/
theorem isEncoding_prevedelEncoding : IsEncoding prevedelChannel prevedelEncoding :=
  ⟨fun _ _ _ _ _ hne ↦ by rw [confusabilityGraph_prevedelChannel]; exact hne,
   fun _ _ hne ↦ Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hne (hx1.symm.trans hx2)⟩

/-- `prevedelEncoding` admits no zero-error code over `prevedelChannel`.
Paper correspondence: Section 6, `ctxvsccarxivv6.tex:330,334-340`. -/
theorem not_admitsZeroErrorCode_prevedel :
    ¬ AdmitsZeroErrorCode prevedelChannel prevedelEncoding := by
  intro h
  have hle := h.card_le_indepNum
  have hind : (confusabilityGraph prevedelChannel).indepNum = 1 :=
    (confusabilityGraph_eq_top_iff_indepNum_eq_one prevedelChannel).mp
      confusabilityGraph_prevedelChannel
  rw [hind, Nat.card_eq_fintype_card, Fintype.card_bool] at hle
  omega

/-- Bob's conditional setting choice `p(v | y)` in the Prevedel et al. protocol, parametrized by
an arbitrary kernel `q : Bool → Bool → ℝ` on `y = (0, b₁)` (`(1, b₁)`).
Paper correspondence: Eq. (22), `ctxvsccarxivv6.tex:345-354`. -/
@[expose]
def prevedelBobSettingProb (q : Bool → Bool → ℝ) (y : PrevY) (v : Bool) : ℝ :=
  match y.1 with | 0 => q y.2 v | 1 => if v = true then 1 else 0 | 2 => if v = false then 1 else 0

lemma prevedelBobSettingProb_def (q : Bool → Bool → ℝ) (y : PrevY) (v : Bool) :
    prevedelBobSettingProb q y v = match y.1 with
      | 0 => q y.2 v | 1 => if v = true then 1 else 0 | 2 => if v = false then 1 else 0 := rfl

@[simp] lemma prevedelBobSettingProb_zero (q : Bool → Bool → ℝ) (b₁ v : Bool) :
    prevedelBobSettingProb q (0, b₁) v = q b₁ v := rfl
@[simp] lemma prevedelBobSettingProb_one (q : Bool → Bool → ℝ) (b₂ v : Bool) :
    prevedelBobSettingProb q (1, b₂) v = if v = true then 1 else 0 := rfl
@[simp] lemma prevedelBobSettingProb_two (q : Bool → Bool → ℝ) (p v : Bool) :
    prevedelBobSettingProb q (2, p) v = if v = false then 1 else 0 := rfl

/-- `prevedelBobSettingProb q` is a discrete Markov kernel whenever `q` is. -/
theorem isDiscreteMarkovKernel_prevedelBobSettingProb {q : Bool → Bool → ℝ}
    (hq : IsDiscreteMarkovKernel q) : IsDiscreteMarkovKernel (prevedelBobSettingProb q) := by
  intro ⟨t, b⟩; fin_cases t
  · simpa using hq b
  · exact isProbDist_ite_eq true
  · exact isProbDist_ite_eq false

/-- General Prevedel setting strategy predicate: `pV` is a Markov kernel selecting `v = true`
with probability `1` on `y = (1, b₂)` and `v = false` with probability `1` on `y = (2, p)`, while
remaining arbitrary on `y = (0, b₁)`.
Paper correspondence: Eq. (22), `ctxvsccarxivv6.tex:345-354`. -/
@[expose]
def IsPrevedelBobSetting (pV : PrevY → Bool → ℝ) : Prop :=
  IsDiscreteMarkovKernel pV ∧
    (∀ b₂ : Bool, pV (1, b₂) true = 1) ∧ (∀ p : Bool, pV (2, p) false = 1)

lemma isPrevedelBobSetting_def (pV : PrevY → Bool → ℝ) : IsPrevedelBobSetting pV =
    (IsDiscreteMarkovKernel pV ∧
      (∀ b₂ : Bool, pV (1, b₂) true = 1) ∧ (∀ p : Bool, pV (2, p) false = 1)) := rfl

lemma isPrevedelBobSetting_prevedelBobSettingProb {q : Bool → Bool → ℝ}
    (hq : IsDiscreteMarkovKernel q) : IsPrevedelBobSetting (prevedelBobSettingProb q) :=
  ⟨isDiscreteMarkovKernel_prevedelBobSettingProb hq, fun _ ↦ by simp, fun _ ↦ by simp⟩

lemma IsPrevedelBobSetting.one_false {pV : PrevY → Bool → ℝ}
    (hpV : IsPrevedelBobSetting pV) (b₂ : Bool) : pV (1, b₂) false = 0 := by
  have := hpV.1.sum_eq_one (1, b₂); rw [Fintype.sum_bool, hpV.2.1 b₂] at this; linarith

lemma IsPrevedelBobSetting.two_true {pV : PrevY → Bool → ℝ}
    (hpV : IsPrevedelBobSetting pV) (p : Bool) : pV (2, p) true = 0 := by
  have := hpV.1.sum_eq_one (2, p); rw [Fintype.sum_bool, hpV.2.2 p] at this; linarith

/-- Bob's post-processing decoding function `g(z, y)` in the Prevedel et al. protocol.
Paper correspondence: Eq. (23), `ctxvsccarxivv6.tex:351-356`. -/
@[expose]
def prevedelDecode (z : Bool) (y : PrevY) : Bool :=
  match y.1 with | 0 => y.2 | 1 => xor y.2 z | 2 => xor y.2 z

lemma prevedelDecode_def (z : Bool) (y : PrevY) : prevedelDecode z y =
    match y.1 with | 0 => y.2 | 1 => xor y.2 z | 2 => xor y.2 z := rfl

@[simp] lemma prevedelDecode_zero (z b₁ : Bool) : prevedelDecode z (0, b₁) = b₁ := rfl
@[simp] lemma prevedelDecode_one (z b₂ : Bool) : prevedelDecode z (1, b₂) = xor b₂ z := rfl
@[simp] lemma prevedelDecode_two (z p : Bool) : prevedelDecode z (2, p) = xor p z := rfl

private lemma sum_prevY_prevedelChannel (b₁ b₂ : Bool) (g : PrevY → ℝ) :
    ∑ y : PrevY, prevedelChannel (b₁, b₂) y * g y =
      (3 : ℝ)⁻¹ * (g (0, b₁) + g (1, b₂) + g (2, xor b₁ b₂)) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [Fintype.sum_bool, prevedelChannel_apply]
  cases b₁ <;> cases b₂ <;> simp <;> ring

end PrevedelChannel

section AppendixC

/-- Winning probability `S_CHSH` in the CHSH game for a bipartite behavior `p(b₂, z | m, v)`.
Paper correspondence: Eq. (25), `ctxvsccarxivv6.tex:365-367`. -/
@[expose]
noncomputable def chshWinProb (beh : BipartiteBehavior Bool Bool Bool Bool) : ℝ :=
  (4 : ℝ)⁻¹ * ∑ m : Bool, ∑ v : Bool, ∑ b₂ : Bool, ∑ z : Bool,
    beh.prob m v b₂ z * (if xor b₂ z = (m && v) then 1 else 0)

lemma chshWinProb_def (beh : BipartiteBehavior Bool Bool Bool Bool) : chshWinProb beh =
    (4 : ℝ)⁻¹ * ∑ m : Bool, ∑ v : Bool, ∑ b₂ : Bool, ∑ z : Bool,
      beh.prob m v b₂ z * (if xor b₂ z = (m && v) then 1 else 0) := rfl

private noncomputable def behCondBobProb (beh : BipartiteBehavior Bool Bool Bool Bool)
    (v m : Bool) (x : PrevX) (z : Bool) : ℝ :=
  if (∑ z' : Bool, beh.prob m false x.2 z') = 0 then (if z = false then 1 else 0)
  else beh.prob m v x.2 z / ∑ z' : Bool, beh.prob m false x.2 z'

private lemma behCondBobProb_nonneg (beh : BipartiteBehavior Bool Bool Bool Bool)
    (v m : Bool) (x : PrevX) (z : Bool) : 0 ≤ behCondBobProb beh v m x z := by
  dsimp only [behCondBobProb]; split_ifs <;> try positivity
  exact div_nonneg ((beh.prob_dist m v).nonneg (x.2, z))
    (Finset.sum_nonneg fun z' _ ↦ (beh.prob_dist m false).nonneg (x.2, z'))

private lemma behCondBobProb_sum_eq_one (beh : BipartiteBehavior Bool Bool Bool Bool)
    (hNS : IsNoSignalling beh) (v m : Bool) (x : PrevX) :
    ∑ z : Bool, behCondBobProb beh v m x z = 1 := by
  dsimp only [behCondBobProb]; split_ifs with h0
  · simp
  · rw [← Finset.sum_div, hNS.1 m v false x.2, div_self h0]

private lemma aliceMarg_mul_behCondBobProb (beh : BipartiteBehavior Bool Bool Bool Bool)
    (hNS : IsNoSignalling beh) (v m b₂ z : Bool) :
    (∑ z' : Bool, beh.prob m false b₂ z') * behCondBobProb beh v m (m, b₂) z =
      beh.prob m v b₂ z := by
  dsimp only [behCondBobProb]
  by_cases h0 : (∑ z' : Bool, beh.prob m false b₂ z') = 0
  · simp only [h0, ↓reduceIte, zero_mul]
    exact (le_antisymm ((Finset.single_le_sum (fun z' _ ↦ (beh.prob_dist m v).nonneg (b₂, z'))
      (Finset.mem_univ z)).trans_eq ((hNS.1 m v false b₂).trans h0))
      ((beh.prob_dist m v).nonneg (b₂, z))).symm
  · simp only [h0, ↓reduceIte, mul_div_cancel₀ _ h0]

/-- The `ProtocolData` over `prevedelChannel` induced by a no-signalling CHSH bipartite
behavior `beh` and Bob's setting strategy `pV` with `prevedelDecode`.
Paper correspondence: Section 6 & Appendix C, `ctxvsccarxivv6.tex:341-362,706-742`. -/
noncomputable def prevedelBehaviorProtocol (pV : PrevY → Bool → ℝ)
    (hpV : IsDiscreteMarkovKernel pV) (beh : BipartiteBehavior Bool Bool Bool Bool)
    (hNS : IsNoSignalling beh) : ProtocolData Bool PrevX PrevY where
  msgPrior := fun _ ↦ (2 : ℝ)⁻¹
  msgPrior_dist := ⟨fun _ ↦ by positivity, by simp⟩
  channel := prevedelChannel
  channel_kernel := isDiscreteMarkovKernel_prevedelChannel
  aliceProb m x := if x.1 = m then ∑ z : Bool, beh.prob m false x.2 z else 0
  aliceProb_kernel m := ⟨fun x ↦ by
      dsimp; split_ifs
      · exact Finset.sum_nonneg fun z _ ↦ (beh.prob_dist m false).nonneg (x.2, z)
      · exact le_rfl, by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simpa [Fintype.sum_prod_type] using (beh.prob_dist m false).sum_eq_one⟩
  bobGuessProb y m x m' :=
    ∑ v : Bool, pV y v * ∑ z : Bool, behCondBobProb beh v m x z *
      (if prevedelDecode z y = m' then 1 else 0)
  bobGuessProb_kernel := fun ⟨y, m, x⟩ ↦ ⟨fun m' ↦ Finset.sum_nonneg fun v _ ↦
      mul_nonneg (hpV.nonneg y v) (Finset.sum_nonneg fun z _ ↦
        mul_nonneg (behCondBobProb_nonneg beh v m x z) (by split_ifs <;> positivity)), by
      rw [Finset.sum_comm]; refine (Finset.sum_congr rfl fun v _ ↦ by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp_rw [fun z ↦ show (∑ m' : Bool, behCondBobProb beh v m x z *
            (if prevedelDecode z y = m' then 1 else 0)) = behCondBobProb beh v m x z from by
          cases prevedelDecode z y <;> simp, behCondBobProb_sum_eq_one beh hNS v m x,
          mul_one]).trans (hpV.sum_eq_one y)⟩

private lemma sum_bool_collapse {f : Bool → ℝ} (m : Bool) :
    (∑ m' : Bool, f m' * (if m = m' then 1 else 0)) = f m := by cases m <;> simp

private lemma prevedel_decode_channel_sum {pV : PrevY → Bool → ℝ}
    (hpV : IsPrevedelBobSetting pV) (m b₂ : Bool) (w : Bool → Bool → ℝ) (w0 : ℝ)
    (hw : ∀ v, (∑ z : Bool, w v z) = w0) :
    (∑ y : PrevY, prevedelChannel (m, b₂) y *
      ∑ v : Bool, pV y v * ∑ z : Bool, w v z * (if prevedelDecode z y = m then 1 else 0)) =
      (3 : ℝ)⁻¹ * (w0 + (∑ z : Bool, w true z * (if xor b₂ z = m then 1 else 0)) +
        (∑ z : Bool, w false z * (if xor b₂ z = false then 1 else 0))) := by
  rw [sum_prevY_prevedelChannel]
  have h0 : (∑ v : Bool, pV (0, m) v * ∑ z : Bool,
      w v z * (if prevedelDecode z (0, m) = m then 1 else 0)) = w0 := by
    simp only [prevedelDecode_zero, ↓reduceIte, mul_one, hw, ← Finset.sum_mul,
      hpV.1.sum_eq_one (0, m), one_mul]
  have h1 : (∑ v : Bool, pV (1, b₂) v * ∑ z : Bool,
      w v z * (if prevedelDecode z (1, b₂) = m then 1 else 0)) =
      ∑ z : Bool, w true z * (if xor b₂ z = m then 1 else 0) := by
    rw [Fintype.sum_bool, hpV.one_false b₂, hpV.2.1 b₂]; simp
  have h2 : (∑ v : Bool, pV (2, xor m b₂) v * ∑ z : Bool,
      w v z * (if prevedelDecode z (2, xor m b₂) = m then 1 else 0)) =
      ∑ z : Bool, w false z * (if xor b₂ z = false then 1 else 0) := by
    rw [Fintype.sum_bool, hpV.two_true (xor m b₂), hpV.2.2 (xor m b₂)]
    simp only [zero_mul, one_mul, zero_add, prevedelDecode_two]
    exact Finset.sum_congr rfl fun z _ ↦ by cases m <;> cases b₂ <;> cases z <;> simp
  rw [h0, h1, h2]

/-- Appendix C exact derivation (Eqs. (24) & (26)): under Bob's Prevedel strategy,
`oneShotSuccess = 1/3 + (1/6) * ∑ b₂ z m v, p(b₂, z | m, v) δ_{b₂⊕z, mv} = 1/3 + (2/3) * S_CHSH`.
Paper correspondence: Appendix C, `ctxvsccarxivv6.tex:360-371,706-742`. -/
theorem oneShotSuccess_prevedelBehaviorProtocol {pV : PrevY → Bool → ℝ}
    (hpV : IsPrevedelBobSetting pV) (beh : BipartiteBehavior Bool Bool Bool Bool)
    (hNS : IsNoSignalling beh) :
    oneShotSuccess (prevedelBehaviorProtocol pV hpV.1 beh hNS) =
      (3 : ℝ)⁻¹ + (6 : ℝ)⁻¹ * ∑ m : Bool, ∑ v : Bool, ∑ b₂ : Bool, ∑ z : Bool,
        beh.prob m v b₂ z * (if xor b₂ z = (m && v) then 1 else 0) ∧
    oneShotSuccess (prevedelBehaviorProtocol pV hpV.1 beh hNS) =
      (3 : ℝ)⁻¹ + (2 / 3 : ℝ) * chshWinProb beh := by
  have hmain : oneShotSuccess (prevedelBehaviorProtocol pV hpV.1 beh hNS) =
      (3 : ℝ)⁻¹ + (6 : ℝ)⁻¹ * ∑ m : Bool, ∑ v : Bool, ∑ b₂ : Bool, ∑ z : Bool,
        beh.prob m v b₂ z * (if xor b₂ z = (m && v) then 1 else 0) := by
    rw [oneShotSuccess_def]; dsimp only [prevedelBehaviorProtocol]
    have hinner : ∀ m : Bool,
        (∑ x : PrevX, (if x.1 = m then ∑ z' : Bool, beh.prob m false x.2 z' else 0) *
          ∑ y : PrevY, prevedelChannel x y *
            ∑ m' : Bool, (∑ v : Bool, pV y v * ∑ z : Bool, behCondBobProb beh v m x z *
              (if prevedelDecode z y = m' then 1 else 0)) * (if m = m' then 1 else 0)) =
          (3 : ℝ)⁻¹ + (3 : ℝ)⁻¹ * ∑ v : Bool, ∑ b₂ : Bool, ∑ z : Bool,
            beh.prob m v b₂ z * (if xor b₂ z = (m && v) then 1 else 0) := fun m ↦ by
      rw [Fintype.sum_prod_type]; simp_rw [ite_mul, zero_mul]; rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sum_bool_collapse]
      simp_rw [fun b₂ ↦ prevedel_decode_channel_sum hpV m b₂
        (fun v z ↦ behCondBobProb beh v m (m, b₂) z) 1
        (fun v ↦ behCondBobProb_sum_eq_one beh hNS v m (m, b₂))]
      have hterm : ∀ b₂ : Bool, (∑ z', beh.prob m false b₂ z') * ((3 : ℝ)⁻¹ * (1 +
          (∑ z, behCondBobProb beh true m (m, b₂) z * (if xor b₂ z = m then 1 else 0)) +
          (∑ z, behCondBobProb beh false m (m, b₂) z *
            (if xor b₂ z = false then 1 else 0)))) =
          (3 : ℝ)⁻¹ * ((∑ z', beh.prob m false b₂ z') +
            (∑ z, beh.prob m true b₂ z * (if xor b₂ z = m then 1 else 0)) +
            (∑ z, beh.prob m false b₂ z * (if xor b₂ z = false then 1 else 0))) := fun b₂ ↦ by
        rw [mul_left_comm]; congr 1; rw [mul_add, mul_add, mul_one]
        simp_rw [Finset.mul_sum, ← mul_assoc, aliceMarg_mul_behCondBobProb beh hNS]
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
      have hmarg : ∑ b₂ : Bool, ∑ z' : Bool, beh.prob m false b₂ z' = 1 := by
        simpa [Fintype.sum_prod_type] using (beh.prob_dist m false).sum_eq_one
      rw [hmarg]; conv_rhs => rw [Fintype.sum_bool]
      simp only [Bool.and_true, Bool.and_false]; ring
    simp_rw [hinner, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]; ring
  exact ⟨hmain, by rw [hmain, chshWinProb_def]; ring⟩

private lemma abs_chsh_four_le_two {x₀ x₁ y₀ y₁ : ℝ}
    (hx₀ : |x₀| ≤ 1) (hx₁ : |x₁| ≤ 1) (hy₀ : |y₀| ≤ 1) (hy₁ : |y₁| ≤ 1) :
    x₀ * y₀ + x₀ * y₁ + x₁ * y₀ - x₁ * y₁ ≤ 2 := by
  rw [abs_le] at hx₀ hx₁ hy₀ hy₁
  rcases le_total 0 (y₀ + y₁) with _ | _ <;> rcases le_total 0 (y₀ - y₁) with _ | _ <;>
    nlinarith

private lemma chsh_product_sum_le_three {pA pB : Bool → Bool → ℝ}
    (hpA : ∀ m, IsProbDist (pA m)) (hpB : ∀ v, IsProbDist (pB v)) :
    ∑ m : Bool, ∑ v : Bool, ∑ b₂ : Bool, ∑ z : Bool,
      (pA m b₂ * pB v z) * (if xor b₂ z = (m && v) then 1 else 0) ≤ 3 := by
  let eA : Bool → ℝ := fun m ↦ pA m false - pA m true
  let eB : Bool → ℝ := fun v ↦ pB v false - pB v true
  have hsum1 : ∀ {p : Bool → ℝ}, IsProbDist p → p false + p true = 1 := fun hp ↦ by
    simpa [Fintype.sum_bool, add_comm] using hp.2
  have habs : ∀ {p : Bool → ℝ}, IsProbDist p → |p false - p true| ≤ 1 := fun hp ↦ by
    have := hp.nonneg false; have := hp.nonneg true; have := hsum1 hp
    rw [abs_le]; constructor <;> linarith
  have hpair : ∀ m v : Bool,
      (∑ b₂ : Bool, ∑ z : Bool, (pA m b₂ * pB v z) * (if xor b₂ z = (m && v) then 1 else 0)) =
      if !(m && v) then (1 + eA m * eB v) / 2 else (1 - eA m * eB v) / 2 := fun m v ↦ by
    have := hsum1 (hpA m); have := hsum1 (hpB v)
    dsimp only [eA, eB]; cases m <;> cases v <;> simp <;> nlinarith
  simp_rw [hpair, Fintype.sum_bool]
  simp only [Bool.false_and, Bool.not_false, Bool.true_and, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte]
  linarith [abs_chsh_four_le_two (habs (hpA false)) (habs (hpA true))
    (habs (hpB false)) (habs (hpB true))]

/-- Classical (locally causal) CHSH bound: `∑ p(b₂, z | m, v) δ_{b₂⊕z, mv} ≤ 3` and
`S_CHSH ≤ 3/4`. Paper correspondence: Eq. (27), `ctxvsccarxivv6.tex:375-378`. -/
theorem chsh_locallyCausal_le {beh : BipartiteBehavior Bool Bool Bool Bool}
    (hloc : IsLocallyCausal beh) :
    (∑ m : Bool, ∑ v : Bool, ∑ b₂ : Bool, ∑ z : Bool,
        beh.prob m v b₂ z * (if xor b₂ z = (m && v) then 1 else 0)) ≤ 3 ∧
      chshWinProb beh ≤ 3 / 4 := by
  rcases hloc with ⟨Ω, _, pΩ, pA, pB, hpΩ, hpA, hpB, hrepr⟩
  have hsum : (∑ m : Bool, ∑ v : Bool, ∑ b₂ : Bool, ∑ z : Bool,
        beh.prob m v b₂ z * (if xor b₂ z = (m && v) then 1 else 0)) ≤ 3 := by
    simp_rw [hrepr, Finset.sum_mul, Finset.sum_comm (s := (Finset.univ : Finset Bool))
      (t := (Finset.univ : Finset Ω))]
    calc ∑ ω : Ω, ∑ m : Bool, ∑ v : Bool, ∑ b₂ : Bool, ∑ z : Bool,
          pA m ω b₂ * pB v ω z * pΩ ω * (if xor b₂ z = (m && v) then 1 else 0)
        = ∑ ω : Ω, pΩ ω * ∑ m : Bool, ∑ v : Bool, ∑ b₂ : Bool, ∑ z : Bool,
            (pA m ω b₂ * pB v ω z) * (if xor b₂ z = (m && v) then 1 else 0) :=
          Finset.sum_congr rfl fun ω _ ↦ by
            simp_rw [Finset.mul_sum]; congr! 4 with m _ v _ b₂ _ z _; ring
      _ ≤ ∑ ω : Ω, pΩ ω * 3 := Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left
          (chsh_product_sum_le_three (fun m ↦ hpA (m, ω)) (fun v ↦ hpB (v, ω))) (hpΩ.nonneg ω)
      _ = 3 := by rw [← Finset.sum_mul, hpΩ.sum_eq_one, one_mul]
  exact ⟨hsum, by rw [chshWinProb_def]; linarith⟩

/-- Every deterministic classical strategy on `prevedelChannel` with uniform message prior has
success probability at most `5/6`. Paper correspondence: Eq. (27), `ctxvsccarxivv6.tex:375-378`. -/
theorem classicalDetSuccess_prevedelChannel_le (fA : Bool → PrevX) (fB : PrevY → Bool) :
    classicalDetSuccess (fun _ : Bool ↦ (2 : ℝ)⁻¹) prevedelChannel fA fB ≤ 5 / 6 := by
  classical
  let Yb : Bool → Finset PrevY := fun b ↦
    Finset.univ.filter fun y ↦ y ∈ outputSupport prevedelChannel (fA b)
  let Sb : Bool → Finset PrevY := fun b ↦ (Yb b).filter fun y ↦ fB y = b
  have hY₀ : (Yb false).card = 3 := (isKRegularOutputUniform_prevedelChannel.2 (fA false)).1
  have hY₁ : (Yb true).card = 3 := (isKRegularOutputUniform_prevedelChannel.2 (fA true)).1
  have hne : (Yb false ∩ Yb true).Nonempty := by
    obtain ⟨y, hy0, hy1⟩ := confusable_prevedelChannel (fA false) (fA true)
    exact ⟨y, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy0⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy1⟩⟩⟩
  have hdisj : Disjoint (Sb false) (Sb true) := Finset.disjoint_left.mpr fun y h0 h1 ↦
    Bool.false_ne_true ((Finset.mem_filter.mp h0).2.symm.trans (Finset.mem_filter.mp h1).2)
  have hcard_S : (Sb false).card + (Sb true).card ≤ 5 := by
    have := Finset.card_union_add_card_inter (Yb false) (Yb true)
    have := Finset.card_pos.mpr hne
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_card (Finset.union_subset
      ((Finset.filter_subset _ _).trans Finset.subset_union_left)
      ((Finset.filter_subset _ _).trans Finset.subset_union_right))).trans (by omega)
  have hsum : ∀ b : Bool, (∑ y : PrevY, prevedelChannel (fA b) y * (if b = fB y then 1 else 0)) =
      (3 : ℝ)⁻¹ * (Sb b).card := fun b ↦ by
    have ht : ∀ y : PrevY, prevedelChannel (fA b) y * (if b = fB y then 1 else 0) =
        if y ∈ Sb b then (3 : ℝ)⁻¹ else 0 := fun y ↦ by
      simp only [Sb, Yb, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hb : fB y = b
      · by_cases hy : y ∈ outputSupport prevedelChannel (fA b)
        · have hv : prevedelChannel (fA b) y = (3 : ℝ)⁻¹ := by
            rw [prevedelChannel_apply]; simp [mem_outputSupport_prevedelChannel.mp hy]
          simp only [hb, hy, and_self, ↓reduceIte, mul_one, hv]
        · have h0 : prevedelChannel (fA b) y = 0 :=
            le_antisymm (not_lt.mp hy) (isDiscreteMarkovKernel_prevedelChannel.nonneg (fA b) y)
          simp only [hb, hy, false_and, ↓reduceIte, h0, zero_mul]
      · simp only [hb, and_false, ↓reduceIte, Ne.symm hb, mul_zero]
    simp_rw [ht, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]; ring
  rw [classicalDetSuccess_def, Fintype.sum_bool, hsum false, hsum true]
  have hR : ((Sb false).card : ℝ) + ((Sb true).card : ℝ) ≤ 5 := by exact_mod_cast hcard_S
  linarith

/-- Explicit deterministic classical strategy achieving `5/6` on `prevedelChannel`.
Paper correspondence: Eq. (27), `ctxvsccarxivv6.tex:375-378`. -/
theorem exists_classicalDetSuccess_prevedelChannel_eq :
    ∃ (fA : Bool → PrevX) (fB : PrevY → Bool),
      classicalDetSuccess (fun _ : Bool ↦ (2 : ℝ)⁻¹) prevedelChannel fA fB = 5 / 6 := by
  let fA : Bool → PrevX := fun m ↦ (m, false)
  let fB : PrevY → Bool := fun y ↦ match y.1 with | 0 => y.2 | 1 => false | 2 => y.2
  refine ⟨fA, fB, ?_⟩
  rw [classicalDetSuccess_def, Fintype.sum_bool]; simp only [fA, sum_prevY_prevedelChannel, fB]
  norm_num

/-- Exact classical maximum one-shot success probability on `prevedelChannel` with uniform prior:
`S_Cl^{max} = 5/6`. Paper correspondence: Eq. (27), `ctxvsccarxivv6.tex:375-378`. -/
theorem classicalMaxSuccess_prevedelChannel :
    classicalMaxSuccess (fun _ : Bool ↦ (2 : ℝ)⁻¹) prevedelChannel = 5 / 6 := by
  refine le_antisymm (by rw [classicalMaxSuccess_def]; exact ciSup_le fun c ↦
      classicalDetSuccess_prevedelChannel_le c.1 c.2) ?_
  obtain ⟨fA, fB, h⟩ := exists_classicalDetSuccess_prevedelChannel_eq
  rw [classicalMaxSuccess_def, ← h]
  exact le_ciSup (Finite.bddAbove_range
    (fun c : (Bool → PrevX) × (PrevY → Bool) ↦
      classicalDetSuccess (fun _ : Bool ↦ (2 : ℝ)⁻¹) prevedelChannel c.1 c.2)) (fA, fB)

open scoped Matrix.Norms.Frobenius InnerProductSpace in
private lemma re_trace_mul_nonneg {m : Type*} [Fintype m] {A B : Matrix m m ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ RCLike.re (A * B).trace := by
  have h : 0 ≤ RCLike.re ⟪A, B⟫_ℂ := hA.re_frobenius_inner_nonneg hB
  rwa [frobenius_inner_eq_trace_conjTranspose_mul, hA.isHermitian.eq] at h

/-- For any sub-POVM pair `M, N` (`0 ≤ M, 0 ≤ N, M + N ≤ 1`), the Hermitian contraction
`X = M - N` satisfies `1 - X^2 ≥ 0` in the Loewner order.
Paper correspondence: Appendix C (general POVM Tsirelson bound), `ctxvsccarxivv6.tex:380-383`. -/
theorem posSemidef_one_sub_sq_of_sub_povm {H : Type*} [Fintype H] [DecidableEq H]
    {M N : Matrix H H ℂ} (hM : M.PosSemidef) (hN : N.PosSemidef)
    (hR : (1 - (M + N)).PosSemidef) :
    (1 - (M - N) ^ 2).PosSemidef := by
  let X : Matrix H H ℂ := M - N
  have h1sub : (1 - X).PosSemidef :=
    (show 1 - X = (1 - (M + N)) + (N + N) by ext i j; simp [X]; ring) ▸ hR.add (hN.add hN)
  have h1add : (1 + X).PosSemidef :=
    (show 1 + X = (1 - (M + N)) + (M + M) by ext i j; simp [X]; ring) ▸ hR.add (hM.add hM)
  have hT₁ := h1add.mul_mul_conjTranspose_same (1 - X); rw [h1sub.isHermitian.eq] at hT₁
  have hT₂ := h1sub.mul_mul_conjTranspose_same (1 + X); rw [h1add.isHermitian.eq] at hT₂
  have hid : (1 - X) * (1 + X) * (1 - X) + (1 + X) * (1 - X) * (1 + X) =
      (2 : ℝ) • (1 - X ^ 2) := by
    rw [show (2 : ℝ) • (1 - X ^ 2) = (1 - X ^ 2) + (1 - X ^ 2) by
      ext i j; simp [Complex.real_smul]; ring, sq]; noncomm_ring
  have hhalf := (hid ▸ hT₁.add hT₂).smul (show (0 : ℝ) ≤ 2⁻¹ by positivity)
  rwa [smul_smul, show (2⁻¹ : ℝ) * 2 = 1 by norm_num, one_smul] at hhalf

private lemma sqrt_two_inv_sq : (√2)⁻¹ * (√2)⁻¹ = (2⁻¹ : ℝ) := by rw [← mul_inv]; simp

/-- General POVM Tsirelson inequality on bipartite density matrices: for any sub-POVMs
`E_A : Bool → Bool → Matrix H_A H_A ℂ` and `E_B : Bool → Bool → Matrix H_B H_B ℂ` with
`X m = E_A m false - E_A m true` and `Y v = E_B v false - E_B v true`, the CHSH operator
`A₀ B₀ + A₀ B₁ + A₁ B₀ - A₁ B₁` has expectation at most `2 * √2`.
Paper correspondence: Eq. (28), `ctxvsccarxivv6.tex:380-383`. -/
theorem tsirelson_povm_inequality {H_A H_B : Type*}
    [Fintype H_A] [DecidableEq H_A] [Fintype H_B] [DecidableEq H_B]
    {ρ : Matrix (H_A × H_B) (H_A × H_B) ℂ} (hρ : ρ.IsDensityMatrix)
    {E_A : Bool → Bool → Matrix H_A H_A ℂ} {E_B : Bool → Bool → Matrix H_B H_B ℂ}
    (hEA : ∀ m, (E_A m false).PosSemidef ∧ (E_A m true).PosSemidef ∧
      (1 - (E_A m false + E_A m true)).PosSemidef)
    (hEB : ∀ v, (E_B v false).PosSemidef ∧ (E_B v true).PosSemidef ∧
      (1 - (E_B v false + E_B v true)).PosSemidef) :
    let A : Bool → Matrix (H_A × H_B) (H_A × H_B) ℂ :=
      fun m ↦ (E_A m false - E_A m true) ⊗ₖ (1 : Matrix H_B H_B ℂ)
    let B : Bool → Matrix (H_A × H_B) (H_A × H_B) ℂ :=
      fun v ↦ (1 : Matrix H_A H_A ℂ) ⊗ₖ (E_B v false - E_B v true)
    RCLike.re ((A false * B false + A false * B true + A true * B false -
      A true * B true) * ρ).trace ≤ 2 * √2 := by
  intro A B
  let X : Bool → Matrix H_A H_A ℂ := fun m ↦ E_A m false - E_A m true
  let Y : Bool → Matrix H_B H_B ℂ := fun v ↦ E_B v false - E_B v true
  have hA_herm : ∀ m, (A m).IsHermitian := fun m ↦
    ((hEA m).1.isHermitian.sub (hEA m).2.1.isHermitian).kronecker isHermitian_one
  have hB_herm : ∀ v, (B v).IsHermitian := fun v ↦
    isHermitian_one.kronecker ((hEB v).1.isHermitian.sub (hEB v).2.1.isHermitian)
  have hAB_comm : ∀ m v, A m * B v = B v * A m := fun m v ↦ by
    dsimp [A, B]
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, mul_one, one_mul, mul_one, one_mul]
  have hA_sq : ∀ m, (1 - A m * A m).PosSemidef := fun m ↦ by
    have hm : 1 - A m * A m = (1 - X m ^ 2) ⊗ₖ (1 : Matrix H_B H_B ℂ) := by
      dsimp [A, X]; rw [← one_kronecker_one, ← mul_kronecker_mul, sq, mul_one]
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2]
    exact hm ▸ (posSemidef_one_sub_sq_of_sub_povm (hEA m).1 (hEA m).2.1
      (hEA m).2.2).kronecker PosSemidef.one
  have hB_sq : ∀ v, (1 - B v * B v).PosSemidef := fun v ↦ by
    have hm : 1 - B v * B v = (1 : Matrix H_A H_A ℂ) ⊗ₖ (1 - Y v ^ 2) := by
      dsimp [B, Y]; rw [← one_kronecker_one, ← mul_kronecker_mul, sq, mul_one]
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2]
    exact hm ▸ PosSemidef.one.kronecker
      (posSemidef_one_sub_sq_of_sub_povm (hEB v).1 (hEB v).2.1 (hEB v).2.2)
  let P := ((√2)⁻¹ : ℝ) • (A true + A false) - B false
  let Q := ((√2)⁻¹ : ℝ) • (A true - A false) + B true
  have herm_sq : ∀ {M : Matrix (H_A × H_B) (H_A × H_B) ℂ},
      M.IsHermitian → (M * M).PosSemidef := fun {M} hM ↦ by
    have h := posSemidef_conjTranspose_mul_self M; rwa [hM.eq] at h
  have hP2 : (P * P).PosSemidef := herm_sq (by
    dsimp [P]; rw [IsHermitian, conjTranspose_sub, conjTranspose_smul, star_trivial,
      conjTranspose_add, (hA_herm true).eq, (hA_herm false).eq, (hB_herm false).eq])
  have hQ2 : (Q * Q).PosSemidef := herm_sq (by
    dsimp [Q]; rw [IsHermitian, conjTranspose_add, conjTranspose_smul, star_trivial,
      conjTranspose_sub, (hA_herm true).eq, (hA_herm false).eq, (hB_herm true).eq])
  let W := P * P + Q * Q + (1 - A false * A false) + (1 - A true * A true) +
    (1 - B false * B false) + (1 - B true * B true)
  have hW_psd : W.PosSemidef :=
    ((((hP2.add hQ2).add (hA_sq false)).add (hA_sq true)).add (hB_sq false)).add (hB_sq true)
  have hW_id : ((√2)⁻¹ : ℝ) • W = (2 * √2 : ℝ) • 1 -
      (A false * B false + A false * B true + A true * B false - A true * B true) := by
    have hPQ : W = (4 : ℝ) • (1 : Matrix (H_A × H_B) (H_A × H_B) ℂ) - (2 * (√2)⁻¹ : ℝ) •
        (A false * B false + A false * B true + A true * B false - A true * B true) := by
      dsimp [W, P, Q]; simp only [sub_mul, mul_sub, add_mul, mul_add, smul_add, smul_sub,
        Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← mul_smul, sqrt_two_inv_sq, ← hAB_comm]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
      push_cast; ring
    have h4 : (√2)⁻¹ * (4 : ℝ) = 2 * √2 := by
      have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hne : √2 ≠ 0 := by positivity
      field_simp; nlinarith
    rw [hPQ, smul_sub, ← mul_smul, ← mul_smul, h4,
      show (√2)⁻¹ * (2 * (√2)⁻¹) = 1 by rw [mul_left_comm, sqrt_two_inv_sq]; norm_num, one_smul]
  have htr := re_trace_mul_nonneg (hW_id ▸ hW_psd.smul (by positivity)) hρ.posSemidef
  rw [sub_mul, smul_mul_assoc, one_mul, trace_sub, trace_smul, RCLike.real_smul_eq_coe_mul,
    map_sub, RCLike.re_ofReal_mul, hρ.re_trace, mul_one, sub_nonneg] at htr
  exact htr

private lemma sum_kronecker_right {ι m n : Type*} [Fintype ι]
    (A : Matrix m m ℂ) (B : ι → Matrix n n ℂ) :
    (∑ i : ι, A ⊗ₖ B i) = A ⊗ₖ (∑ i : ι, B i) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [Matrix.sum_apply, Finset.mul_sum]

private lemma sum_kronecker_left {ι m n : Type*} [Fintype ι]
    (A : ι → Matrix m m ℂ) (B : Matrix n n ℂ) :
    (∑ i : ι, A i ⊗ₖ B) = (∑ i : ι, A i) ⊗ₖ B := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [Matrix.sum_apply, Finset.sum_mul]

/-- Bipartite CHSH behavior induced by a bipartite density matrix `ρ` and binary POVMs `E_A, E_B`.
Paper correspondence: Section 6 & Appendix C, `ctxvsccarxivv6.tex:364-383`. -/
noncomputable def prevedelQuantumCHSHBehavior {H_A H_B : Type*}
    [Fintype H_A] [DecidableEq H_A] [Fintype H_B] [DecidableEq H_B]
    {ρ : Matrix (H_A × H_B) (H_A × H_B) ℂ} (hρ : ρ.IsDensityMatrix)
    {E_A : Bool → Bool → Matrix H_A H_A ℂ} {E_B : Bool → Bool → Matrix H_B H_B ℂ}
    (hEA : ∀ m, IsPOVM (E_A m)) (hEB : ∀ v, IsPOVM (E_B v)) :
    BipartiteBehavior Bool Bool Bool Bool where
  prob m v b₂ z := RCLike.re (((E_A m b₂ ⊗ₖ E_B v z) * ρ).trace)
  prob_dist m v := ⟨fun ⟨b₂, z⟩ ↦
      re_trace_mul_nonneg ((hEA m).1 b₂ |>.kronecker ((hEB v).1 z)) hρ.posSemidef,
    by
      rw [Fintype.sum_prod_type]
      simp only [← map_sum, ← trace_sum, ← Finset.sum_mul, sum_kronecker_right, (hEB v).2,
        sum_kronecker_left, (hEA m).2, one_kronecker_one, one_mul, hρ.re_trace]⟩

theorem isNoSignalling_prevedelQuantumCHSHBehavior {H_A H_B : Type*}
    [Fintype H_A] [DecidableEq H_A] [Fintype H_B] [DecidableEq H_B]
    {ρ : Matrix (H_A × H_B) (H_A × H_B) ℂ} (hρ : ρ.IsDensityMatrix)
    {E_A : Bool → Bool → Matrix H_A H_A ℂ} {E_B : Bool → Bool → Matrix H_B H_B ℂ}
    (hEA : ∀ m, IsPOVM (E_A m)) (hEB : ∀ v, IsPOVM (E_B v)) :
    IsNoSignalling (prevedelQuantumCHSHBehavior hρ hEA hEB) := by
  refine ⟨fun m v v' b₂ ↦ ?_, fun m m' v z ↦ ?_⟩ <;>
    simp only [prevedelQuantumCHSHBehavior, ← map_sum, ← trace_sum, ← Finset.sum_mul]
  · simp only [sum_kronecker_right, (hEB v).2, (hEB v').2]
  · simp only [sum_kronecker_left, (hEA m).2, (hEA m').2]

private lemma quantum_chsh_pair_eq {H_A H_B : Type*} [Fintype H_A] [Fintype H_B]
    (ρ : Matrix (H_A × H_B) (H_A × H_B) ℂ)
    (P : Bool → Matrix H_A H_A ℂ) (F : Bool → Matrix H_B H_B ℂ) :
    (∑ b₂ : Bool, ∑ z : Bool, RCLike.re (((P b₂ ⊗ₖ F z) * ρ).trace) *
        (if xor b₂ z = false then 1 else 0)) =
      (2⁻¹ : ℝ) * (RCLike.re ((((P false + P true) ⊗ₖ (F false + F true)) * ρ).trace) +
        RCLike.re ((((P false - P true) ⊗ₖ (F false - F true)) * ρ).trace)) ∧
    (∑ b₂ : Bool, ∑ z : Bool, RCLike.re (((P b₂ ⊗ₖ F z) * ρ).trace) *
        (if xor b₂ z = true then 1 else 0)) =
      (2⁻¹ : ℝ) * (RCLike.re ((((P false + P true) ⊗ₖ (F false + F true)) * ρ).trace) -
        RCLike.re ((((P false - P true) ⊗ₖ (F false - F true)) * ρ).trace)) := by
  have h1 : (P false + P true) ⊗ₖ (F false + F true) +
      (P false - P true) ⊗ₖ (F false - F true) =
      (2 : ℝ) • (P false ⊗ₖ F false + P true ⊗ₖ F true) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [Complex.real_smul]; ring
  have h2 : (P false + P true) ⊗ₖ (F false + F true) -
      (P false - P true) ⊗ₖ (F false - F true) =
      (2 : ℝ) • (P false ⊗ₖ F true + P true ⊗ₖ F false) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [Complex.real_smul]; ring
  constructor
  · conv_rhs => rw [← map_add, ← trace_add, ← add_mul, h1, smul_mul_assoc, trace_smul,
      RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul, add_mul, trace_add, map_add]
    rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]; simp; ring
  · conv_rhs => rw [← map_sub, ← trace_sub, ← sub_mul, h2, smul_mul_assoc, trace_smul,
      RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul, add_mul, trace_add, map_add]
    rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]; simp; ring

/-- Born-rule one-shot success probability of a `QuantumRealization` over a channel `N` and
message prior `msgPrior`.
Paper correspondence: Section 3.1 & Section 6, `ctxvsccarxivv6.tex:161-169,360`. -/
@[expose]
noncomputable def prevedelQuantumSuccess {H_A H_B : Type*}
    [Fintype H_A] [DecidableEq H_A] [Fintype H_B] [DecidableEq H_B]
    (msgPrior : Bool → ℝ) (channel : PrevX → PrevY → ℝ)
    (QR : QuantumRealization Bool PrevX PrevY Bool Bool H_A H_B) : ℝ :=
  ∑ m : Bool, msgPrior m * ∑ x : PrevX, ∑ y : PrevY, channel x y *
    ∑ v : Bool, QR.bobSettingProb y v * ∑ z : Bool,
      RCLike.re (((QR.alicePOVM m x ⊗ₖ QR.bobPOVM v z) * QR.state).trace) *
        (if m = QR.decode z y then 1 else 0)

lemma prevedelQuantumSuccess_def {H_A H_B : Type*}
    [Fintype H_A] [DecidableEq H_A] [Fintype H_B] [DecidableEq H_B]
    (msgPrior : Bool → ℝ) (channel : PrevX → PrevY → ℝ)
    (QR : QuantumRealization Bool PrevX PrevY Bool Bool H_A H_B) :
    prevedelQuantumSuccess msgPrior channel QR =
      ∑ m : Bool, msgPrior m * ∑ x : PrevX, ∑ y : PrevY, channel x y *
        ∑ v : Bool, QR.bobSettingProb y v * ∑ z : Bool,
          RCLike.re (((QR.alicePOVM m x ⊗ₖ QR.bobPOVM v z) * QR.state).trace) *
            (if m = QR.decode z y then 1 else 0) := rfl

section
variable {H_A H_B : Type*} [Fintype H_A] [DecidableEq H_A] [Fintype H_B] [DecidableEq H_B]

private noncomputable def qJoint (QR : QuantumRealization Bool PrevX PrevY Bool Bool H_A H_B)
    (m : Bool) (x : PrevX) (v z : Bool) : ℝ :=
  RCLike.re (((QR.alicePOVM m x ⊗ₖ QR.bobPOVM v z) * QR.state).trace)

private noncomputable def qAliceMarg
    (QR : QuantumRealization Bool PrevX PrevY Bool Bool H_A H_B)
    (m : Bool) (x : PrevX) : ℝ :=
  RCLike.re (((QR.alicePOVM m x ⊗ₖ (1 : Matrix H_B H_B ℂ)) * QR.state).trace)

private lemma qJoint_nonneg (QR : QuantumRealization Bool PrevX PrevY Bool Bool H_A H_B)
    (m : Bool) (x : PrevX) (v z : Bool) : 0 ≤ qJoint QR m x v z :=
  re_trace_mul_nonneg ((QR.alicePOVM_isPOVM m).1 x |>.kronecker ((QR.bobPOVM_isPOVM v).1 z))
    QR.state_density.posSemidef

private lemma qAliceMarg_nonneg (QR : QuantumRealization Bool PrevX PrevY Bool Bool H_A H_B)
    (m : Bool) (x : PrevX) : 0 ≤ qAliceMarg QR m x :=
  re_trace_mul_nonneg ((QR.alicePOVM_isPOVM m).1 x |>.kronecker PosSemidef.one)
    QR.state_density.posSemidef

private lemma quantum_povm_sum_bob (QR : QuantumRealization Bool PrevX PrevY Bool Bool H_A H_B)
    (m : Bool) (x : PrevX) (v : Bool) :
    (∑ z : Bool, qJoint QR m x v z) = qAliceMarg QR m x := by
  simp only [qJoint, qAliceMarg, ← map_sum, ← trace_sum, ← Finset.sum_mul,
    sum_kronecker_right, (QR.bobPOVM_isPOVM v).2]

private noncomputable def qGuessNum
    (QR : QuantumRealization Bool PrevX PrevY Bool Bool H_A H_B)
    (y : PrevY) (m : Bool) (x : PrevX) (m' : Bool) : ℝ :=
  ∑ v : Bool, QR.bobSettingProb y v * ∑ z : Bool,
    qJoint QR m x v z * (if QR.decode z y = m' then 1 else 0)

end

/-- `ProtocolData` induced by a `QuantumRealization` for Prevedel's channel.
Paper correspondence: Section 3.1 & Section 6, `ctxvsccarxivv6.tex:161-169`. -/
noncomputable def prevedelQuantumProtocol {H_A H_B : Type*}
    [Fintype H_A] [DecidableEq H_A] [Fintype H_B] [DecidableEq H_B]
    (msgPrior : Bool → ℝ) (hprior : IsProbDist msgPrior)
    (channel : PrevX → PrevY → ℝ) (hchan : IsDiscreteMarkovKernel channel)
    (QR : QuantumRealization Bool PrevX PrevY Bool Bool H_A H_B) :
    ProtocolData Bool PrevX PrevY where
  msgPrior := msgPrior
  msgPrior_dist := hprior
  channel := channel
  channel_kernel := hchan
  aliceProb m x := qAliceMarg QR m x
  aliceProb_kernel m := ⟨fun x ↦ qAliceMarg_nonneg QR m x, by
    simp only [qAliceMarg, ← map_sum, ← trace_sum, ← Finset.sum_mul, sum_kronecker_left,
      (QR.alicePOVM_isPOVM m).2, one_kronecker_one, one_mul, QR.state_density.re_trace]⟩
  bobGuessProb y m x m' :=
    if qAliceMarg QR m x = 0 then (if m' = false then 1 else 0)
    else qGuessNum QR y m x m' / qAliceMarg QR m x
  bobGuessProb_kernel := fun ⟨y, m, x⟩ ↦ ⟨fun m' ↦ by
      dsimp only; split_ifs <;> try positivity
      exact div_nonneg (Finset.sum_nonneg fun v _ ↦ mul_nonneg
        (QR.bobSettingProb_kernel.nonneg y v) (Finset.sum_nonneg fun z _ ↦ mul_nonneg
          (qJoint_nonneg QR m x v z) (by split_ifs <;> positivity))) (qAliceMarg_nonneg QR m x),
    by
      dsimp only; split_ifs with hp0
      · simp
      · have hnum : (∑ m' : Bool, qGuessNum QR y m x m') = qAliceMarg QR m x := by
          dsimp only [qGuessNum]; rw [Finset.sum_comm]
          simp_rw [fun v ↦ show (∑ m' : Bool, QR.bobSettingProb y v * ∑ z : Bool,
              qJoint QR m x v z * (if QR.decode z y = m' then 1 else 0)) =
              QR.bobSettingProb y v * qAliceMarg QR m x from by
            rw [← Finset.mul_sum, Finset.sum_comm, ← quantum_povm_sum_bob QR m x v]
            exact congrArg _ (Finset.sum_congr rfl fun z _ ↦ by
              rw [← Finset.mul_sum]; cases QR.decode z y <;> simp),
            ← Finset.sum_mul, QR.bobSettingProb_kernel.sum_eq_one y, one_mul]
        rw [← Finset.sum_div, hnum, div_self hp0]⟩

/-- `oneShotSuccess` of `prevedelQuantumProtocol` equals `prevedelQuantumSuccess`. -/
theorem oneShotSuccess_prevedelQuantumProtocol {H_A H_B : Type*}
    [Fintype H_A] [DecidableEq H_A] [Fintype H_B] [DecidableEq H_B]
    (msgPrior : Bool → ℝ) (hprior : IsProbDist msgPrior)
    (channel : PrevX → PrevY → ℝ) (hchan : IsDiscreteMarkovKernel channel)
    (QR : QuantumRealization Bool PrevX PrevY Bool Bool H_A H_B) :
    oneShotSuccess (prevedelQuantumProtocol msgPrior hprior channel hchan QR) =
      prevedelQuantumSuccess msgPrior channel QR := by
  rw [oneShotSuccess_def, prevedelQuantumSuccess_def]; dsimp only [prevedelQuantumProtocol]
  refine Finset.sum_congr rfl fun m _ ↦ congrArg (msgPrior m * ·)
    (Finset.sum_congr rfl fun x _ ↦ ?_)
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [mul_left_comm]
  refine congrArg (channel x y * ·) ?_
  have hmul : ∀ m' : Bool, qAliceMarg QR m x * (if qAliceMarg QR m x = 0 then
      (if m' = false then 1 else 0) else qGuessNum QR y m x m' / qAliceMarg QR m x) =
      qGuessNum QR y m x m' := fun m' ↦ by
    by_cases hp0 : qAliceMarg QR m x = 0
    · simp only [hp0, ↓reduceIte, zero_mul]; symm
      exact Finset.sum_eq_zero fun v _ ↦ mul_eq_zero_of_right _ (le_antisymm
        (((Finset.sum_le_sum fun z _ ↦ by
          have := qJoint_nonneg QR m x v z; split_ifs <;> linarith).trans_eq
            (quantum_povm_sum_bob QR m x v)).trans_eq hp0)
        (Finset.sum_nonneg fun z _ ↦
          mul_nonneg (qJoint_nonneg QR m x v z) (by split_ifs <;> positivity)))
    · simp only [hp0, ↓reduceIte, mul_div_cancel₀ _ hp0]
  rw [Finset.mul_sum, Finset.sum_congr rfl fun m' _ ↦ by rw [← mul_assoc, hmul m'],
    sum_bool_collapse (f := qGuessNum QR y m x) m]
  exact Finset.sum_congr rfl fun v _ ↦ congrArg _ (Finset.sum_congr rfl fun z _ ↦ by
    simp only [qJoint, eq_comm (a := m)])

private lemma prevedelQuantumSuccess_diag_term {H_A H_B : Type*}
    [Fintype H_A] [DecidableEq H_A] [Fintype H_B] [DecidableEq H_B]
    (QR : QuantumRealization Bool PrevX PrevY Bool Bool H_A H_B)
    (hpV : IsPrevedelBobSetting QR.bobSettingProb) (hdec : QR.decode = prevedelDecode)
    (m : Bool) :
    let E_A : Bool → Matrix H_A H_A ℂ := fun b₂ ↦ QR.alicePOVM m (m, b₂)
    let A_op := (E_A false - E_A true) ⊗ₖ (1 : Matrix H_B H_B ℂ)
    let B_op : Bool → Matrix (H_A × H_B) (H_A × H_B) ℂ :=
      fun v ↦ (1 : Matrix H_A H_A ℂ) ⊗ₖ (QR.bobPOVM v false - QR.bobPOVM v true)
    let trP := RCLike.re ((((E_A false + E_A true) ⊗ₖ (1 : Matrix H_B H_B ℂ)) * QR.state).trace)
    (∑ b₂ : Bool, ∑ y : PrevY, prevedelChannel (m, b₂) y *
      ∑ v : Bool, QR.bobSettingProb y v * ∑ z : Bool,
        qJoint QR m (m, b₂) v z * (if m = QR.decode z y then 1 else 0)) =
      (3 : ℝ)⁻¹ * (2 * trP + 2⁻¹ * (RCLike.re ((A_op * B_op false) * QR.state |>.trace) +
        (if m then -1 else 1) * RCLike.re ((A_op * B_op true) * QR.state |>.trace))) := by
  intro E_A A_op B_op trP
  have hstep : ∀ b₂ : Bool,
      (∑ y : PrevY, prevedelChannel (m, b₂) y * ∑ v : Bool, QR.bobSettingProb y v * ∑ z : Bool,
          qJoint QR m (m, b₂) v z * (if m = QR.decode z y then 1 else 0)) =
        (3 : ℝ)⁻¹ * (qAliceMarg QR m (m, b₂) +
          (∑ z : Bool, qJoint QR m (m, b₂) true z * (if xor b₂ z = m then 1 else 0)) +
          (∑ z : Bool, qJoint QR m (m, b₂) false z * (if xor b₂ z = false then 1 else 0))) :=
    fun b₂ ↦ by
      simp_rw [hdec, eq_comm (a := m)]
      exact prevedel_decode_channel_sum hpV m b₂ (fun v z ↦ qJoint QR m (m, b₂) v z) _
        (fun v ↦ quantum_povm_sum_bob QR m (m, b₂) v)
  rw [Finset.sum_congr rfl fun b₂ _ ↦ hstep b₂, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_add_distrib]; congr 1
  have hP : (∑ b₂ : Bool, qAliceMarg QR m (m, b₂)) = trP := by
    rw [Fintype.sum_bool, add_comm]; dsimp only [trP, qAliceMarg, E_A]
    rw [← map_add, ← trace_add, ← add_mul, ← add_kronecker]
  have hpair : ∀ v tgt : Bool,
      (∑ b₂ : Bool, ∑ z : Bool, qJoint QR m (m, b₂) v z * (if xor b₂ z = tgt then 1 else 0)) =
      2⁻¹ * (trP + (if tgt then -1 else 1) * RCLike.re ((A_op * B_op v) * QR.state |>.trace)) :=
    fun v tgt ↦ by
      have htot : QR.bobPOVM v false + QR.bobPOVM v true = 1 := by
        simpa [Fintype.sum_bool, add_comm] using (QR.bobPOVM_isPOVM v).2
      have hqv := quantum_chsh_pair_eq QR.state E_A (QR.bobPOVM v)
      have hAB : RCLike.re ((((E_A false - E_A true) ⊗ₖ
          (QR.bobPOVM v false - QR.bobPOVM v true)) * QR.state).trace) =
          RCLike.re ((A_op * B_op v) * QR.state |>.trace) := by
        dsimp [A_op, B_op]; rw [← mul_kronecker_mul, mul_one, one_mul]
      rw [htot, hAB] at hqv
      cases tgt <;> dsimp only [trP, qJoint, E_A]
      · rw [hqv.1]; simp only [Bool.false_eq_true, ↓reduceIte]; ring
      · rw [hqv.2]; simp only [↓reduceIte]; ring
  rw [hP, hpair false false, hpair true m]; simp only [Bool.false_eq_true, ↓reduceIte]; ring

/-- Quantum Tsirelson bound for the Prevedel et al. protocol for **arbitrary** POVMs (without
assuming projective measurements): `S_Q ≤ 1/3 + (2 + √2)/6`.
Paper correspondence: Eq. (28), `ctxvsccarxivv6.tex:380-383`. -/
theorem prevedelQuantumSuccess_le_tsirelson {H_A H_B : Type*}
    [Fintype H_A] [DecidableEq H_A] [Fintype H_B] [DecidableEq H_B]
    (QR : QuantumRealization Bool PrevX PrevY Bool Bool H_A H_B)
    (hpV : IsPrevedelBobSetting QR.bobSettingProb) (hdec : QR.decode = prevedelDecode) :
    prevedelQuantumSuccess (fun _ : Bool ↦ (2 : ℝ)⁻¹) prevedelChannel QR ≤
      1 / 3 + (2 + √2) / 6 := by
  let E_A : Bool → Bool → Matrix H_A H_A ℂ := fun m b₂ ↦ QR.alicePOVM m (m, b₂)
  let Q_A : Bool → Bool → Matrix H_A H_A ℂ := fun m b₂ ↦ QR.alicePOVM m (!m, b₂)
  have hsumA_tot : ∀ m : Bool, E_A m false + E_A m true + (Q_A m false + Q_A m true) = 1 :=
    fun m ↦ by
      have htot := (QR.alicePOVM_isPOVM m).2
      rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool] at htot
      cases m <;> simp only [E_A, Q_A, Bool.not_false, Bool.not_true] at htot ⊢ <;>
        rw [← htot] <;> abel
  have hEA : ∀ m, (E_A m false).PosSemidef ∧ (E_A m true).PosSemidef ∧
      (1 - (E_A m false + E_A m true)).PosSemidef := fun m ↦
    ⟨(QR.alicePOVM_isPOVM m).1 (m, false), (QR.alicePOVM_isPOVM m).1 (m, true), by
      rw [show 1 - (E_A m false + E_A m true) = Q_A m false + Q_A m true by
        rw [← hsumA_tot m]; abel]
      exact ((QR.alicePOVM_isPOVM m).1 (!m, false)).add ((QR.alicePOVM_isPOVM m).1 (!m, true))⟩
  have hEB : ∀ v, (QR.bobPOVM v false).PosSemidef ∧ (QR.bobPOVM v true).PosSemidef ∧
      (1 - (QR.bobPOVM v false + QR.bobPOVM v true)).PosSemidef := fun v ↦
    ⟨(QR.bobPOVM_isPOVM v).1 false, (QR.bobPOVM_isPOVM v).1 true, by
      rw [show QR.bobPOVM v false + QR.bobPOVM v true = 1 from by
        simpa [Fintype.sum_bool, add_comm] using (QR.bobPOVM_isPOVM v).2, sub_self]
      exact PosSemidef.zero⟩
  have htsir := tsirelson_povm_inequality QR.state_density hEA hEB; dsimp only at htsir
  let A_op : Bool → Matrix (H_A × H_B) (H_A × H_B) ℂ :=
    fun m ↦ (E_A m false - E_A m true) ⊗ₖ (1 : Matrix H_B H_B ℂ)
  let B_op : Bool → Matrix (H_A × H_B) (H_A × H_B) ℂ :=
    fun v ↦ (1 : Matrix H_A H_A ℂ) ⊗ₖ (QR.bobPOVM v false - QR.bobPOVM v true)
  let trP : Bool → ℝ :=
    fun m ↦ RCLike.re ((((E_A m false + E_A m true) ⊗ₖ (1 : Matrix H_B H_B ℂ)) * QR.state).trace)
  let trQ : Bool → ℝ :=
    fun m ↦ RCLike.re ((((Q_A m false + Q_A m true) ⊗ₖ (1 : Matrix H_B H_B ℂ)) * QR.state).trace)
  have hPQ_sum : ∀ m : Bool, trP m + trQ m = 1 := fun m ↦ by
    dsimp only [trP, trQ]; rw [← map_add, ← trace_add, ← add_mul, ← add_kronecker,
      hsumA_tot m, one_kronecker_one, one_mul, QR.state_density.re_trace]
  have hwrong : ∀ m : Bool, (∑ b₂ : Bool, ∑ y : PrevY, prevedelChannel (!m, b₂) y *
      ∑ v : Bool, QR.bobSettingProb y v * ∑ z : Bool, qJoint QR m (!m, b₂) v z *
        (if m = QR.decode z y then 1 else 0)) ≤ (3 : ℝ)⁻¹ * (2 * trQ m) := fun m ↦ by
    have hstep : ∀ b₂ : Bool, (∑ y : PrevY, prevedelChannel (!m, b₂) y * ∑ v : Bool,
        QR.bobSettingProb y v * ∑ z : Bool, qJoint QR m (!m, b₂) v z *
          (if m = QR.decode z y then 1 else 0)) ≤ (3 : ℝ)⁻¹ * (2 * qAliceMarg QR m (!m, b₂)) :=
      fun b₂ ↦ by
        rw [sum_prevY_prevedelChannel, hdec]
        simp only [prevedelDecode_zero, Bool.eq_not_self, ↓reduceIte, mul_zero,
          Finset.sum_const_zero, zero_add]
        have hle_y : ∀ y : PrevY, (∑ v : Bool, QR.bobSettingProb y v * ∑ z : Bool,
            qJoint QR m (!m, b₂) v z * (if m = prevedelDecode z y then 1 else 0)) ≤
            qAliceMarg QR m (!m, b₂) := fun y ↦
          (Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ ↦ by
              have := qJoint_nonneg QR m (!m, b₂) v z; split_ifs <;> linarith)
              (QR.bobSettingProb_kernel.nonneg y v)).trans_eq (by
            simp_rw [quantum_povm_sum_bob, ← Finset.sum_mul,
              QR.bobSettingProb_kernel.sum_eq_one y, one_mul])
        exact mul_le_mul_of_nonneg_left (by linarith [hle_y (1, b₂), hle_y (2, xor (!m) b₂)])
          (by positivity)
    refine (Finset.sum_le_sum fun b₂ _ ↦ hstep b₂).trans_eq ?_
    simp_rw [← Finset.mul_sum]; congr 2; rw [Fintype.sum_bool, add_comm]
    dsimp only [trQ, Q_A, qAliceMarg]; rw [← map_add, ← trace_add, ← add_mul, ← add_kronecker]
  have hm_bound : ∀ m : Bool, (∑ x : PrevX, ∑ y : PrevY, prevedelChannel x y * ∑ v : Bool,
      QR.bobSettingProb y v * ∑ z : Bool, qJoint QR m x v z *
        (if m = QR.decode z y then 1 else 0)) ≤
      (3 : ℝ)⁻¹ * (2 + 2⁻¹ * (RCLike.re ((A_op m * B_op false) * QR.state |>.trace) +
        (if m then -1 else 1) * RCLike.re ((A_op m * B_op true) * QR.state |>.trace))) :=
    fun m ↦ by
      rw [Fintype.sum_prod_type, show ∀ f : Bool → ℝ, (∑ b₁, f b₁) = f m + f (!m) from fun f ↦ by
        cases m <;> simp [add_comm]]
      have hdiag := prevedelQuantumSuccess_diag_term QR hpV hdec m; dsimp only at hdiag
      linarith [hwrong m, hPQ_sum m]
  rw [prevedelQuantumSuccess_def, Fintype.sum_bool]
  have hm0 := hm_bound false; have hm1 := hm_bound true; dsimp only [qJoint] at hm0 hm1
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul] at hm0 hm1
  simp only [add_mul, sub_mul, trace_add, trace_sub, map_add, map_sub] at htsir; linarith

private def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, -1]]
private def pauliX : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![1, 0]]
private noncomputable def optB (s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((√2)⁻¹ : ℝ) • (pauliZ + s • pauliX)

private lemma pauliZ_herm : pauliZ.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ]
private lemma pauliX_herm : pauliX.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX]

private lemma optB_herm (s : ℝ) : (optB s).IsHermitian := by
  dsimp [optB]; rw [IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_smul,
    star_trivial, star_trivial, pauliZ_herm.eq, pauliX_herm.eq]

private lemma pauliZ_sq : pauliZ * pauliZ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.mul_apply]
private lemma pauliX_sq : pauliX * pauliX = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.mul_apply]

private lemma optB_sq {s : ℝ} (hs : s ^ 2 = 1) : optB s * optB s = 1 := by
  have hsq : ((√2 : ℝ) : ℂ)⁻¹ ^ 2 = 2⁻¹ := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs2 : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [optB, pauliZ, pauliX, Matrix.mul_apply, Complex.real_smul]
  · ring_nf; rw [hsq, hs2]; norm_num
  · ring
  · ring
  · ring_nf; rw [hsq, hs2]; norm_num

private noncomputable def projPair {n : Type*} [DecidableEq n]
    (M : Matrix n n ℂ) (b : Bool) : Matrix n n ℂ :=
  if b then (2⁻¹ : ℝ) • (1 - M) else (2⁻¹ : ℝ) • (1 + M)

private lemma projPair_add {n : Type*} [DecidableEq n] (M : Matrix n n ℂ) :
    projPair M false + projPair M true = 1 := by
  ext i j; simp [projPair, Complex.real_smul]; ring

private lemma projPair_sub {n : Type*} [DecidableEq n] (M : Matrix n n ℂ) :
    projPair M false - projPair M true = M := by
  ext i j; simp [projPair, Complex.real_smul]; ring

private lemma projPair_isPOVM {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hH : M.IsHermitian) (hsq : M * M = 1) : IsPOVM (projPair M) := by
  refine isPOVM_iff.mpr ⟨fun b ↦ ?_, by rw [Fintype.sum_bool, add_comm]; exact projPair_add M⟩
  have hid : projPair M b = (projPair M b)ᴴ * projPair M b := by
    cases b <;> (
      dsimp [projPair]; simp only [conjTranspose_smul, star_trivial, conjTranspose_add,
        conjTranspose_sub, conjTranspose_one, hH.eq, smul_mul_assoc, mul_smul_comm, add_mul,
        mul_add, sub_mul, mul_sub, one_mul, mul_one, hsq]
      ext i j; simp [Complex.real_smul]; ring)
  exact hid ▸ posSemidef_conjTranspose_mul_self _

private noncomputable def bellVec : Matrix (Fin 2 × Fin 2) Unit ℂ :=
  Matrix.of fun p _ ↦ if p.1 = p.2 then (((√2)⁻¹ : ℝ) : ℂ) else 0

private noncomputable def bellState : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  bellVec * bellVecᴴ

private lemma bellState_apply (p q : Fin 2 × Fin 2) :
    bellState p q = if p.1 = p.2 ∧ q.1 = q.2 then (2⁻¹ : ℂ) else 0 := by
  dsimp [bellState, bellVec]; rw [Matrix.mul_apply, Fintype.sum_unique]
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
  have hstar : star (((√2)⁻¹ : ℝ) : ℂ) = (((√2)⁻¹ : ℝ) : ℂ) := by simp
  by_cases h1 : p.1 = p.2 <;> by_cases h2 : q.1 = q.2
  · simp only [h1, h2, ↓reduceIte, hstar]
    norm_cast; rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; push_cast; rfl
  all_goals simp [h1, h2]

private lemma bellState_isDensityMatrix : bellState.IsDensityMatrix := by
  rw [isDensityMatrix_iff, Matrix.trace, Fintype.sum_prod_type]
  exact ⟨posSemidef_self_mul_conjTranspose bellVec, by simp [bellState_apply]⟩

/-- Optimal 2-qubit maximally entangled quantum realization for Prevedel's protocol.
Paper correspondence: Section 6 & Appendix C, `ctxvsccarxivv6.tex:380-383`. -/
noncomputable def prevedelOptimalQuantumRealization :
    QuantumRealization Bool PrevX PrevY Bool Bool (Fin 2) (Fin 2) where
  state := bellState
  state_density := bellState_isDensityMatrix
  alicePOVM m x := if x.1 = m then projPair (if m then pauliX else pauliZ) x.2 else 0
  alicePOVM_isPOVM m := by
    rw [isPOVM_iff]; refine ⟨fun x ↦ ?_, ?_⟩
    · by_cases hx : x.1 = m
      · simp only [hx, ↓reduceIte]; cases m
        · exact (projPair_isPOVM pauliZ_herm pauliZ_sq).1 x.2
        · exact (projPair_isPOVM pauliX_herm pauliX_sq).1 x.2
      · simp only [hx, ↓reduceIte]; exact PosSemidef.zero
    · rw [Fintype.sum_prod_type]; simp only [Fintype.sum_bool]
      cases m
      · simp only [Bool.true_eq_false, ↓reduceIte, add_zero, Bool.false_eq_true, zero_add]
        rw [add_comm]; exact projPair_add _
      · simp only [↓reduceIte, Bool.false_eq_true, add_zero]
        rw [add_comm]; exact projPair_add _
  bobSettingProb := prevedelBobSettingProb (fun _ v ↦ if v = false then 1 else 0)
  bobSettingProb_kernel :=
    isDiscreteMarkovKernel_prevedelBobSettingProb (fun _ ↦ isProbDist_ite_eq false)
  bobPOVM v := projPair (if v then optB (-1) else optB 1)
  bobPOVM_isPOVM v := by
    cases v <;> exact projPair_isPOVM (optB_herm _) (optB_sq (by norm_num))
  decode := prevedelDecode

private lemma trace_kronecker_bellState (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    ((A ⊗ₖ B) * bellState).trace = (2⁻¹ : ℂ) * ∑ i : Fin 2, ∑ j : Fin 2, A i j * B i j := by
  rw [Matrix.trace, Fintype.sum_prod_type]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply,
    bellState_apply, mul_ite, mul_zero]; simp [Fin.sum_univ_two]; ring

/-- Strict attainment of the Tsirelson bound `1/3 + (2 + √2)/6` by
`prevedelOptimalQuantumRealization`. Paper correspondence: Eq. (28), `ctxvsccarxivv6.tex:383`. -/
theorem prevedelQuantumSuccess_optimal_eq :
    prevedelQuantumSuccess (fun _ : Bool ↦ (2 : ℝ)⁻¹) prevedelChannel
        prevedelOptimalQuantumRealization =
      1 / 3 + (2 + √2) / 6 := by
  let QR := prevedelOptimalQuantumRealization
  have hpV : IsPrevedelBobSetting QR.bobSettingProb :=
    isPrevedelBobSetting_prevedelBobSettingProb (fun _ ↦ isProbDist_ite_eq false)
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hne : √2 ≠ 0 := by positivity
  have hcorr :
      RCLike.re (((pauliZ ⊗ₖ optB 1) * bellState).trace) = (√2)⁻¹ ∧
      RCLike.re (((pauliZ ⊗ₖ optB (-1)) * bellState).trace) = (√2)⁻¹ ∧
      RCLike.re (((pauliX ⊗ₖ optB 1) * bellState).trace) = (√2)⁻¹ ∧
      RCLike.re (((pauliX ⊗ₖ optB (-1)) * bellState).trace) = -(√2)⁻¹ := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> · rw [trace_kronecker_bellState]; simp [pauliZ, pauliX, optB,
      Fin.sum_univ_two, Complex.real_smul]; field_simp; nlinarith
  have hm : ∀ m : Bool,
      (∑ x : PrevX, ∑ y : PrevY, prevedelChannel x y * ∑ v : Bool, QR.bobSettingProb y v *
          ∑ z : Bool, qJoint QR m x v z * (if m = QR.decode z y then 1 else 0)) =
        (3 : ℝ)⁻¹ * (2 + 2⁻¹ * (
          RCLike.re ((((if m then pauliX else pauliZ) ⊗ₖ optB 1) * bellState).trace) +
          (if m then -1 else 1) *
            RCLike.re ((((if m then pauliX else pauliZ) ⊗ₖ optB (-1)) * bellState).trace))) :=
    fun m ↦ by
      rw [Fintype.sum_prod_type, show ∀ f : Bool → ℝ, (∑ b₁, f b₁) = f m + f (!m) from fun f ↦ by
        cases m <;> simp [add_comm]]
      have hoff : (∑ b₂ : Bool, ∑ y : PrevY, prevedelChannel (!m, b₂) y *
          ∑ v : Bool, QR.bobSettingProb y v * ∑ z : Bool, qJoint QR m (!m, b₂) v z *
            (if m = QR.decode z y then 1 else 0)) = 0 := Finset.sum_eq_zero fun b₂ _ ↦
        Finset.sum_eq_zero fun y _ ↦ by cases m <;> simp [qJoint, QR,
          prevedelOptimalQuantumRealization]
      have hdiag := prevedelQuantumSuccess_diag_term QR hpV rfl m; dsimp only at hdiag
      have hE : ∀ b₂, QR.alicePOVM m (m, b₂) = projPair (if m then pauliX else pauliZ) b₂ :=
        fun _ ↦ by simp [QR, prevedelOptimalQuantumRealization]
      have htrP : RCLike.re ((((QR.alicePOVM m (m, false) + QR.alicePOVM m (m, true)) ⊗ₖ
          (1 : Matrix (Fin 2) (Fin 2) ℂ)) * QR.state).trace) = 1 := by
        simp_rw [hE, projPair_add, one_kronecker_one, one_mul]
        exact bellState_isDensityMatrix.re_trace
      have hAB : ∀ v : Bool, (((QR.alicePOVM m (m, false) - QR.alicePOVM m (m, true)) ⊗ₖ
          (1 : Matrix (Fin 2) (Fin 2) ℂ)) * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
            (QR.bobPOVM v false - QR.bobPOVM v true))) =
          (if m then pauliX else pauliZ) ⊗ₖ (if v then optB (-1) else optB 1) := fun v ↦ by
        rw [hE, hE, projPair_sub]; dsimp [QR, prevedelOptimalQuantumRealization]
        rw [projPair_sub, ← mul_kronecker_mul, mul_one, one_mul]
      rw [hoff, add_zero, hdiag, htrP, hAB false, hAB true]
      simp [QR, prevedelOptimalQuantumRealization]
  dsimp only [qJoint] at hm
  rw [prevedelQuantumSuccess_def, Fintype.sum_bool, hm false, hm true]
  simp only [Bool.false_eq_true, ↓reduceIte, hcorr.1, hcorr.2.1, hcorr.2.2.1, hcorr.2.2.2]
  field_simp; nlinarith

/-- PR-box nonsignalling bipartite behavior `p(b₂, z | m, v) = 1/2` when `b₂ ⊕ z = m ∧ v`,
else `0`. Paper correspondence: Section 6, `ctxvsccarxivv6.tex:385`. -/
@[expose]
noncomputable def prBoxBehavior : BipartiteBehavior Bool Bool Bool Bool where
  prob m v b₂ z := if xor b₂ z = (m && v) then (2 : ℝ)⁻¹ else 0
  prob_dist m v := ⟨fun _ ↦ by dsimp; split_ifs <;> positivity, by
    rw [Fintype.sum_prod_type]; cases m <;> cases v <;> simp; norm_num⟩

theorem isNoSignalling_prBoxBehavior : IsNoSignalling prBoxBehavior := by
  refine ⟨fun m v v' b₂ ↦ ?_, fun m m' v z ↦ ?_⟩
  · cases m <;> cases v <;> cases v' <;> cases b₂ <;> simp [prBoxBehavior]
  · cases m <;> cases m' <;> cases v <;> cases z <;> simp [prBoxBehavior]

theorem chshWinProb_prBoxBehavior : chshWinProb prBoxBehavior = 1 := by
  rw [chshWinProb_def]; simp [prBoxBehavior]; norm_num

/-- Nonsignalling PR-box realization achieves one-shot success probability `S = 1`.
Paper correspondence: Section 6, `ctxvsccarxivv6.tex:385`. -/
theorem oneShotSuccess_prBoxBehavior_eq_one {pV : PrevY → Bool → ℝ}
    (hpV : IsPrevedelBobSetting pV) :
    oneShotSuccess
        (prevedelBehaviorProtocol pV hpV.1 prBoxBehavior isNoSignalling_prBoxBehavior) = 1 := by
  rw [(oneShotSuccess_prevedelBehaviorProtocol hpV prBoxBehavior isNoSignalling_prBoxBehavior).2,
    chshWinProb_prBoxBehavior]; norm_num

end AppendixC

section AppendixD

/-- The counterfactual bipartite behavior `p(x, m' | m, y) = p(x | m) p(m' | y, m, x)` of a
`ProtocolData`. Paper correspondence: Section 3.1 & Appendix D, `ctxvsccarxivv6.tex:166,746`. -/
def prevedelProtocolBehavior (P : ProtocolData Bool PrevX PrevY) :
    BipartiteBehavior Bool PrevY PrevX Bool where
  prob := P.jointBehavior
  prob_dist m y := ⟨fun ⟨x, m'⟩ ↦ by
      dsimp only; rw [P.jointBehavior_eq]
      exact mul_nonneg (P.aliceProb_kernel.nonneg m x)
        (P.bobGuessProb_kernel.nonneg (y, m, x) m'),
    by
      rw [Fintype.sum_prod_type]; simp_rw [P.jointBehavior_eq, ← Finset.mul_sum,
        P.bobGuessProb_kernel.sum_eq_one (y, m, _), mul_one]
      exact P.aliceProb_kernel.sum_eq_one m⟩

private lemma prevedel_miss_card (x : PrevX) :
    (Finset.univ.filter fun y ↦ ¬ 0 < prevedelChannel x y).card = 3 := by
  classical
  have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset PrevY))
    (p := fun y ↦ 0 < prevedelChannel x y)
  have h2 : (Finset.univ.filter fun y ↦ 0 < prevedelChannel x y).card = 3 :=
    (isKRegularOutputUniform_prevedelChannel.2 x).1
  have h3 : (Finset.univ : Finset PrevY).card = 6 := by simp
  omega

private lemma prevedel_win_split (m m' : Bool) (x : PrevX) (y : PrevY) :
    (if 0 < prevedelChannel x y then (if m = m' then (1 : ℝ) else 0) else 1) =
      (if ¬ 0 < prevedelChannel x y then (1 : ℝ) else 0) +
        3 * (prevedelChannel x y * (if m = m' then 1 else 0)) := by
  by_cases hpos : 0 < prevedelChannel x y
  · have hv : prevedelChannel x y = (3 : ℝ)⁻¹ := by
      rw [prevedelChannel_apply]; simp [mem_outputSupport_prevedelChannel.mp hpos]
    simp only [hpos, not_true_eq_false, ↓reduceIte, zero_add]; rw [hv]; split_ifs <;> ring
  · have hv : prevedelChannel x y = 0 :=
      le_antisymm (not_lt.mp hpos) (isDiscreteMarkovKernel_prevedelChannel.nonneg x y)
    simp only [hpos, not_false_eq_true, ↓reduceIte]; rw [hv, zero_mul, mul_zero, add_zero]

/-- Appendix D consistency check (Eq. (72)): for any protocol over `prevedelChannel` with uniform
message prior, `S_Bell = 1/2 + (1/2) * S`.
Paper correspondence: Appendix D, `ctxvsccarxivv6.tex:744-760`. -/
theorem nonlocalGameWinProb_prevedelChannel (P : ProtocolData Bool PrevX PrevY)
    (hprior : P.msgPrior = fun _ ↦ (2 : ℝ)⁻¹) (hchan : P.channel = prevedelChannel) :
    nonlocalGameWinProb prevedelChannel (prevedelProtocolBehavior P) =
      (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ * oneShotSuccess P := by
  have hcard : ((Fintype.card Bool : ℝ)⁻¹ * (Fintype.card PrevY : ℝ)⁻¹) = (12 : ℝ)⁻¹ := by
    simp; norm_num
  rw [nonlocalGameWinProb_def, oneShotSuccess_def, hprior, hchan, hcard]
  dsimp only [prevedelProtocolBehavior]
  simp_rw [show ∀ m m' x y, P.jointBehavior m y x m' *
      (if 0 < prevedelChannel x y then (if m = m' then (1 : ℝ) else 0) else 1) =
      (if ¬ 0 < prevedelChannel x y then P.jointBehavior m y x m' else 0) +
        3 * (prevedelChannel x y * P.jointBehavior m y x m' * (if m = m' then 1 else 0)) from
    fun m m' x y ↦ by rw [prevedel_win_split m m' x y]; split_ifs <;> ring,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  have hnon_supp : (∑ m : Bool, ∑ m' : Bool, ∑ x : PrevX, ∑ y : PrevY,
      if ¬ 0 < prevedelChannel x y then P.jointBehavior m y x m' else 0) = 6 := by
    have hx : ∀ m x, (∑ m' : Bool, ∑ y : PrevY, if ¬ 0 < prevedelChannel x y then
        P.jointBehavior m y x m' else 0) = 3 * P.aliceProb m x := fun m x ↦ by
      rw [Finset.sum_comm]
      have hy : ∀ y, (∑ m' : Bool, if ¬ 0 < prevedelChannel x y then
          P.jointBehavior m y x m' else 0) =
          if ¬ 0 < prevedelChannel x y then P.aliceProb m x else 0 := fun y ↦ by
        by_cases h : 0 < prevedelChannel x y
        · simp only [h, not_true_eq_false, ↓reduceIte, Finset.sum_const_zero]
        · simp only [h, not_false_eq_true, ↓reduceIte, P.jointBehavior_eq, ← Finset.mul_sum,
            P.bobGuessProb_kernel.sum_eq_one (y, m, x), mul_one]
      simp_rw [hy, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul, prevedel_miss_card]; norm_cast
    rw [Finset.sum_congr rfl fun m _ ↦ Finset.sum_comm]
    simp_rw [hx, ← Finset.mul_sum, show ∑ m : Bool, ∑ x : PrevX, P.aliceProb m x = 2 by
      simp [P.aliceProb_kernel.sum_eq_one]]; norm_num
  have hsupp : (∑ m : Bool, ∑ m' : Bool, ∑ x : PrevX, ∑ y : PrevY,
      prevedelChannel x y * P.jointBehavior m y x m' * (if m = m' then 1 else 0)) =
      ∑ m : Bool, ∑ x : PrevX, P.aliceProb m x * ∑ y : PrevY, prevedelChannel x y *
        ∑ m' : Bool, P.bobGuessProb y m x m' * (if m = m' then 1 else 0) :=
    Finset.sum_congr rfl fun m _ ↦ by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m' _ ↦ by rw [P.jointBehavior_eq]; ring
  rw [hnon_supp, hsupp]; ring

/-- Appendix D CHSH-nonlocal-game relation (Eq. (74)): `S_Bell = 2/3 + (1/3) * S_CHSH`.
Paper correspondence: Appendix D, `ctxvsccarxivv6.tex:761-769`. -/
theorem nonlocalGameWinProb_prevedelBehaviorProtocol {pV : PrevY → Bool → ℝ}
    (hpV : IsPrevedelBobSetting pV) (beh : BipartiteBehavior Bool Bool Bool Bool)
    (hNS : IsNoSignalling beh) :
    nonlocalGameWinProb prevedelChannel
        (prevedelProtocolBehavior (prevedelBehaviorProtocol pV hpV.1 beh hNS)) =
      2 / 3 + (3 : ℝ)⁻¹ * chshWinProb beh := by
  rw [nonlocalGameWinProb_prevedelChannel _ rfl rfl,
    (oneShotSuccess_prevedelBehaviorProtocol hpV beh hNS).2]; ring

/-- Exact Bell-local bound for the Prevedel nonlocal game: `S_local^{max} = 11/12`.
Paper correspondence: Section 6 & Appendix D, `ctxvsccarxivv6.tex:758-769`. -/
theorem bellLocalMaxWinProb_prevedelChannel :
    bellLocalMaxWinProb Bool prevedelChannel = 11 / 12 := by
  rw [bellLocalMaxWinProb_def]
  have hstrat_eq : ∀ s : (Bool → PrevX) × (PrevY → Bool),
      ((Fintype.card Bool : ℝ)⁻¹ * (Fintype.card PrevY : ℝ)⁻¹) *
        ∑ m, ∑ y, (if 0 < prevedelChannel (s.1 m) y then
          (if m = s.2 y then (1 : ℝ) else 0) else 1) =
        (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ *
          classicalDetSuccess (fun _ : Bool ↦ (2 : ℝ)⁻¹) prevedelChannel s.1 s.2 := by
    intro ⟨fA, fB⟩; rw [classicalDetSuccess_def]
    have hcard : ((Fintype.card Bool : ℝ)⁻¹ * (Fintype.card PrevY : ℝ)⁻¹) = (12 : ℝ)⁻¹ := by
      simp; norm_num
    have hmiss : ∀ m, (∑ y, if ¬ 0 < prevedelChannel (fA m) y then (1 : ℝ) else 0) = 3 :=
      fun m ↦ by
        simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          nsmul_eq_mul, mul_one]
        exact_mod_cast prevedel_miss_card (fA m)
    simp_rw [fun m y ↦ prevedel_win_split m (fB y) (fA m) y, Finset.sum_add_distrib, hmiss,
      ← Finset.mul_sum, hcard]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, Nat.cast_ofNat,
      nsmul_eq_mul]
    ring
  simp_rw [hstrat_eq]
  obtain ⟨fA, fB, h⟩ := exists_classicalDetSuccess_prevedelChannel_eq
  have hle := le_ciSup (Finite.bddAbove_range
    (fun s : (Bool → PrevX) × (PrevY → Bool) ↦ (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ *
      classicalDetSuccess (fun _ : Bool ↦ (2 : ℝ)⁻¹) prevedelChannel s.1 s.2)) (fA, fB)
  exact le_antisymm
    (ciSup_le fun c ↦ by linarith [classicalDetSuccess_prevedelChannel_le c.1 c.2]) (by linarith)

end AppendixD

end Papers.arxiv_2006_00469
