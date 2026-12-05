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

public import Papers.arxiv_2006_00469.Defs

/-!
# Context-Independent Guessing, Contextuality, and Weighted Max-Predictability

Formalization of Sections 7.1–7.2 and Appendix E of Yadavalli–Kunjwal,
*"Contextuality in entanglement-assisted one-shot classical communication"* (`arXiv:2006.00469v4`,
compiled source `ctxvsccarxivv6.tex`):
- Cubitt–Leung–Matthews–Winter guessing protocol (`guessingSuccess`), context-independent guessing
  (`IsCIGKernel`), and explicit dotted-edge normalization (`IsNormalizedOnDotted`) distinguishing
  bare `H(N)` from the completed scenario `Γ` (`completedScenarioHypergraph`);
- Confusability `confusabilityEta` (`η`), decomposition `S = S_perf + S_imperf = Corr + S_imperf`,
  and bounds `Corr + η_min * (1 - Corr) ≤ S ≤ Corr + η_max * (1 - Corr)`
  with `0 ≤ η_min ≤ η_max ≤ 1`;
- Hypergraph probabilistic models (`IsHypergraphProbModel`), derivation of `IsCIGKernel` and
  dotted-edge normalization from measurement noncontextuality, `S ≤ S_NC^max = S_Cl(CIG)^max`, and
  noncontextual realization of any model on `Γ`;
- Weighted max-predictability `weightedMaxPredictability` (`β(Γ, p)`), the Appendix E chain
  `S ≤ S_NC^max ≤ η_max + (1 - η_max) * β(Γ, p)`, the uniform-confusability characterization, and
  the repaired `S_imperf = 0` theorem (`η_max = 0` or `S_NC^max ≤ β(Γ, p)`).
-/

public section

namespace Papers.arxiv_2006_00469

open Matrix ProbabilityTheory InformationTheory Hypergraph

section Helpers

private lemma sum_ind_congr {α : Type*} [Fintype α] (s : Set α) {f g : α → ℝ}
    (h : ∀ x ∈ s, f x = g x) : ∑ x : α, s.indicator f x = ∑ x : α, s.indicator g x := by
  classical
  exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ s <;> simp [hx, h]

private lemma sum_ind_mul_const {α : Type*} [Fintype α] (s : Set α) (f : α → ℝ) (c : ℝ) :
    (∑ x : α, s.indicator (fun x ↦ f x * c) x) = (∑ x : α, s.indicator f x) * c := by
  classical
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ s <;> simp [hx]

private lemma sum_ind_const_mul {α : Type*} [Fintype α] (s : Set α) (c : ℝ) (f : α → ℝ) :
    (∑ x : α, s.indicator (fun x ↦ c * f x) x) = c * (∑ x : α, s.indicator f x) := by
  classical
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ s <;> simp [hx]

private lemma sum_ind_add {α : Type*} [Fintype α] (s : Set α) (f g : α → ℝ) :
    (∑ x : α, s.indicator (fun x ↦ f x + g x) x) =
      (∑ x : α, s.indicator f x) + (∑ x : α, s.indicator g x) := by
  classical
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ s <;> simp [hx]

private lemma sum_ind_le {α : Type*} [Fintype α] {s : Set α} {f g : α → ℝ}
    (h : ∀ x ∈ s, f x ≤ g x) : ∑ x : α, s.indicator f x ≤ ∑ x : α, s.indicator g x := by
  classical
  exact Finset.sum_le_sum fun x _ ↦ by by_cases hx : x ∈ s <;> simp [hx, h]

private lemma sum_ind_eq_of_supp {α : Type*} [Fintype α] {s : Set α} {f : α → ℝ}
    (hf : ∀ x, x ∉ s → f x = 0) : ∑ x : α, s.indicator f x = ∑ x : α, f x := by
  classical
  exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ s <;> simp [hx, hf]

private lemma ciSup_eq_zero_of_not_nonempty {ι : Type*} (h : ¬ Nonempty ι) (f : ι → ℝ) :
    (⨆ i, f i) = 0 := by
  have _ : IsEmpty ι := not_nonempty_iff.mp h
  rw [iSup, Set.range_eq_empty_iff.mpr ‹IsEmpty ι›, Real.sSup_empty]

end Helpers

section GuessingAndCIG

variable {Msg X Y : Type*}

/-- Alice's outcome distribution `aliceProb : Msg → X → ℝ` is supported on `{enc m}`
(Eq. (29), `ctxvsccarxivv6.tex:162,400`). -/
@[expose]
def IsEncodingSupported (enc : Msg → Set X) (aliceProb : Msg → X → ℝ) : Prop :=
  ∀ m x, x ∉ enc m → aliceProb m x = 0

@[simp]
lemma isEncodingSupported_iff {enc : Msg → Set X} {aliceProb : Msg → X → ℝ} :
    IsEncodingSupported enc aliceProb ↔ ∀ m x, x ∉ enc m → aliceProb m x = 0 := Iff.rfl

/-- One-shot success probability `S` in a Cubitt et al. guessing protocol (Eq. (29),
`ctxvsccarxivv6.tex:397-401`). -/
@[expose]
noncomputable def guessingSuccess [Fintype Msg] [Fintype X] [Fintype Y]
    (msgPrior : Msg → ℝ) (N : X → Y → ℝ) (enc : Msg → Set X)
    (aliceProb : Msg → X → ℝ) (bobGuess : Y → Msg → X → X → ℝ) : ℝ :=
  ∑ m : Msg, msgPrior m * ∑ x : X, aliceProb m x *
    ∑ y : Y, N x y * ∑ x' : X, (enc m).indicator (bobGuess y m x) x'

lemma guessingSuccess_def [Fintype Msg] [Fintype X] [Fintype Y]
    (msgPrior : Msg → ℝ) (N : X → Y → ℝ) (enc : Msg → Set X)
    (aliceProb : Msg → X → ℝ) (bobGuess : Y → Msg → X → X → ℝ) :
    guessingSuccess msgPrior N enc aliceProb bobGuess =
      ∑ m : Msg, msgPrior m * ∑ x : X, aliceProb m x *
        ∑ y : Y, N x y * ∑ x' : X, (enc m).indicator (bobGuess y m x) x' := rfl

/-- When `{enc m}` partitions `X` via `decodeGuess : X → Msg`, `oneShotSuccess` coincides with
`guessingSuccess` (Eq. (29), `ctxvsccarxivv6.tex:176-181,397-401`). -/
theorem oneShotSuccess_eq_guessingSuccess [Fintype Msg] [Fintype X] [Fintype Y] [DecidableEq Msg]
    (P : ProtocolData Msg X Y) (enc : Msg → Set X) (bobGuess : Y → Msg → X → X → ℝ)
    (decodeGuess : X → Msg) (hpart : ∀ m x', x' ∈ enc m ↔ decodeGuess x' = m)
    (hdecode : ∀ y m x m',
      P.bobGuessProb y m x m' = ∑ x' : X, if m' = decodeGuess x' then bobGuess y m x x' else 0) :
    oneShotSuccess P = guessingSuccess P.msgPrior P.channel enc P.aliceProb bobGuess := by
  classical
  rw [oneShotSuccess_def, guessingSuccess_def]
  refine Finset.sum_congr rfl fun m _ ↦ congrArg (P.msgPrior m * ·)
    (Finset.sum_congr rfl fun x _ ↦ congrArg (P.aliceProb m x * ·)
      (Finset.sum_congr rfl fun y _ ↦ congrArg (P.channel x y * ·) ?_))
  simp_rw [hdecode, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x' _ ↦ ?_
  rw [Finset.sum_eq_single (decodeGuess x') (fun _ _ hm' ↦ by simp [hm'])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  by_cases hm : m = decodeGuess x' <;> simp [hm, hpart, Ne.symm]

/-- Context-independent guessing (CIG) constraint on `bobGuess`:
`p(x' | y, m, x) = q(m, x, x') * δ(y ∈ Y_{x'})` (Eq. (30), `ctxvsccarxivv6.tex:403-408`). -/
@[expose]
def IsCIGKernel (N : X → Y → ℝ) (bobGuess : Y → Msg → X → X → ℝ) : Prop :=
  ∃ q : Msg → X → X → ℝ, ∀ y m x x', bobGuess y m x x' = if 0 < N x' y then q m x x' else 0

/-- Characterization of `IsCIGKernel` as support on `X_y` plus invariance across `y₁, y₂ ∈ Y_{x'}`
(Eq. (30), `ctxvsccarxivv6.tex:404-408`). -/
lemma isCIGKernel_iff {N : X → Y → ℝ} {bobGuess : Y → Msg → X → X → ℝ} :
    IsCIGKernel N bobGuess ↔
      (∀ y m x x', ¬ (0 < N x' y) → bobGuess y m x x' = 0) ∧
      (∀ x' y₁ y₂ m x, 0 < N x' y₁ → 0 < N x' y₂ → bobGuess y₁ m x x' = bobGuess y₂ m x x') := by
  classical
  refine ⟨fun ⟨q, hq⟩ ↦ ⟨fun y m x x' hy ↦ by simp [hq, hy],
    fun x' y₁ y₂ m x h₁ h₂ ↦ by simp [hq, h₁, h₂]⟩, fun ⟨hsupp, hinv⟩ ↦
      ⟨fun m x x' ↦ if h : ∃ y, 0 < N x' y then bobGuess (Classical.choose h) m x x' else 0,
        fun y m x x' ↦ ?_⟩⟩
  by_cases hy : 0 < N x' y
  · simp only [hy, ↓reduceIte]; split_ifs with hex
    · exact hinv x' y (Classical.choose hex) m x hy (Classical.choose_spec hex)
    · exact absurd ⟨y, hy⟩ hex
  · simp [hy, hsupp y m x x' hy]

/-- Dotted-edge normalization of a CIG factor `q : Msg → X → X → ℝ` on `{enc m}`. On `H(N)` alone,
`bobGuess` being a Markov kernel normalizes `q` on solid edges `X_y`, not `enc m`; dotted-edge
normalization holds on the completed scenario `Γ` (`completedScenarioHypergraph`) containing both
solid edges `X_y` and dotted edges `enc m` (`ctxvsccarxivv6.tex:483-485,570`). -/
@[expose]
def IsNormalizedOnDotted [Fintype X] (enc : Msg → Set X) (q : Msg → X → X → ℝ) : Prop :=
  (∀ m x x', 0 ≤ q m x x') ∧ ∀ m : Msg, ∀ x ∈ enc m, ∑ x' : X, (enc m).indicator (q m x) x' = 1

@[simp]
lemma isNormalizedOnDotted_iff [Fintype X] {enc : Msg → Set X} {q : Msg → X → X → ℝ} :
    IsNormalizedOnDotted enc q ↔ (∀ m x x', 0 ≤ q m x x') ∧
      ∀ m : Msg, ∀ x ∈ enc m, ∑ x' : X, (enc m).indicator (q m x) x' = 1 := Iff.rfl

end GuessingAndCIG

section ConfusabilityAndCorr

variable {Msg X Y : Type*}

/-- Confusability `η(x, x') = ∑_y N(y | x) δ(y ∈ Y_{x'})`
(Eq. (33), `ctxvsccarxivv6.tex:439-441`). -/
@[expose]
noncomputable def confusabilityEta [Fintype Y] (N : X → Y → ℝ) (x x' : X) : ℝ :=
  ∑ y : Y, N x y * (if 0 < N x' y then 1 else 0)

lemma confusabilityEta_def [Fintype Y] (N : X → Y → ℝ) (x x' : X) :
    confusabilityEta N x x' = ∑ y : Y, N x y * (if 0 < N x' y then 1 else 0) := rfl

lemma confusabilityEta_nonneg [Fintype Y] {N : X → Y → ℝ}
    (hN : IsDiscreteMarkovKernel N) (x x' : X) : 0 ≤ confusabilityEta N x x' :=
  Finset.sum_nonneg fun y _ ↦ mul_nonneg (hN.nonneg x y) (by split_ifs <;> norm_num)

lemma confusabilityEta_le_one [Fintype Y] {N : X → Y → ℝ}
    (hN : IsDiscreteMarkovKernel N) (x x' : X) : confusabilityEta N x x' ≤ 1 :=
  (Finset.sum_le_sum fun y _ ↦ by
    split_ifs <;> [simp; simpa using hN.nonneg x y]).trans_eq (hN.sum_eq_one x)

/-- Self-confusability `η(x, x) = 1` (`ctxvsccarxivv6.tex:442`). -/
lemma confusabilityEta_self [Fintype Y] {N : X → Y → ℝ}
    (hN : IsDiscreteMarkovKernel N) (x : X) : confusabilityEta N x x = 1 := by
  have ht (y : Y) : N x y * (if 0 < N x y then (1 : ℝ) else 0) = N x y := by
    split_ifs with hy <;> [ring; simp [le_antisymm (not_lt.mp hy) (hN.nonneg x y)]]
  rw [confusabilityEta_def]; simp_rw [ht, hN.sum_eq_one]

lemma confusabilityEta_eq_zero_iff_not_confusable [Fintype Y] {N : X → Y → ℝ}
    (hN : IsDiscreteMarkovKernel N) (x x' : X) :
    confusabilityEta N x x' = 0 ↔ ¬ Confusable N x x' := by
  rw [confusabilityEta_def, confusable_iff, Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦
    mul_nonneg (hN.nonneg x y) (by split_ifs <;> norm_num)]
  simp only [Finset.mem_univ, true_implies, mul_eq_zero, ite_eq_right_iff, one_ne_zero,
    imp_false, not_exists, not_and]
  exact ⟨fun h y hyx hyx' ↦ (h y).elim (fun h0 ↦ hyx.ne' h0) fun hn ↦ hn hyx',
    fun h y ↦ by_cases (fun hyx' : 0 < N x' y ↦ Or.inl (by_contra fun hne ↦
      h y (lt_of_le_of_ne (hN.nonneg x y) (Ne.symm hne)) hyx')) Or.inr⟩

/-- Rewriting `guessingSuccess` in terms of `confusabilityEta` under CIG (Eqs. (34)–(35),
`ctxvsccarxivv6.tex:445-449`). -/
theorem guessingSuccess_eq_sum_eta [Fintype Msg] [Fintype X] [Fintype Y]
    (msgPrior : Msg → ℝ) (N : X → Y → ℝ) (enc : Msg → Set X) (aliceProb : Msg → X → ℝ)
    (bobGuess : Y → Msg → X → X → ℝ) (q : Msg → X → X → ℝ)
    (hcig : ∀ y m x x', bobGuess y m x x' = if 0 < N x' y then q m x x' else 0) :
    guessingSuccess msgPrior N enc aliceProb bobGuess =
      ∑ m : Msg, msgPrior m * ∑ x : X, aliceProb m x *
        ∑ x' : X, (enc m).indicator (fun x' ↦ q m x x' * confusabilityEta N x x') x' := by
  classical
  rw [guessingSuccess_def]
  refine Finset.sum_congr rfl fun m _ ↦ congrArg (msgPrior m * ·)
    (Finset.sum_congr rfl fun x _ ↦ congrArg (aliceProb m x * ·) ?_)
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x' _ ↦ ?_
  by_cases hx' : x' ∈ enc m
  · simp only [hx', Set.indicator_of_mem, hcig, confusabilityEta_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> ring
  · simp [hx']

/-- Perfect-guessing contribution `S_perf` (Eq. (36), `ctxvsccarxivv6.tex:453`). -/
@[expose]
noncomputable def sPerf [Fintype Msg] [Fintype X] [DecidableEq X] (msgPrior : Msg → ℝ)
    (enc : Msg → Set X) (aliceProb : Msg → X → ℝ) (q : Msg → X → X → ℝ) : ℝ :=
  ∑ m : Msg, msgPrior m * ∑ x : X, (enc m).indicator (fun x ↦ ∑ x' : X, (enc m).indicator
    (fun x' ↦ (if x = x' then (1 : ℝ) else 0) * (aliceProb m x * q m x x')) x') x

lemma sPerf_def [Fintype Msg] [Fintype X] [DecidableEq X] (msgPrior : Msg → ℝ) (enc : Msg → Set X)
    (aliceProb : Msg → X → ℝ) (q : Msg → X → X → ℝ) :
    sPerf msgPrior enc aliceProb q = ∑ m : Msg, msgPrior m * ∑ x : X, (enc m).indicator (fun x ↦
      ∑ x' : X, (enc m).indicator
        (fun x' ↦ (if x = x' then (1 : ℝ) else 0) * (aliceProb m x * q m x x')) x') x := rfl

/-- Source-measurement correlation `Corr` (Eq. (38), `ctxvsccarxivv6.tex:459-461`). -/
@[expose]
noncomputable def corrValue [Fintype Msg] [Fintype X] (msgPrior : Msg → ℝ) (enc : Msg → Set X)
    (aliceProb : Msg → X → ℝ) (q : Msg → X → X → ℝ) : ℝ :=
  ∑ m : Msg, msgPrior m * ∑ x : X, (enc m).indicator (fun x ↦ aliceProb m x * q m x x) x

lemma corrValue_def [Fintype Msg] [Fintype X] (msgPrior : Msg → ℝ) (enc : Msg → Set X)
    (aliceProb : Msg → X → ℝ) (q : Msg → X → X → ℝ) :
    corrValue msgPrior enc aliceProb q =
      ∑ m : Msg, msgPrior m * ∑ x : X, (enc m).indicator (fun x ↦ aliceProb m x * q m x x) x := rfl

/-- Imperfect-guessing contribution `S_imperf` (Eq. (37), `ctxvsccarxivv6.tex:454`). -/
@[expose]
noncomputable def sImperf [Fintype Msg] [Fintype X] [Fintype Y] [DecidableEq X]
    (msgPrior : Msg → ℝ) (N : X → Y → ℝ) (enc : Msg → Set X) (aliceProb : Msg → X → ℝ)
    (q : Msg → X → X → ℝ) : ℝ :=
  ∑ m : Msg, msgPrior m * ∑ x : X, (enc m).indicator (fun x ↦ ∑ x' : X, (enc m).indicator
    (fun x' ↦ (if x = x' then (0 : ℝ) else 1) * (aliceProb m x * q m x x') *
      confusabilityEta N x x') x') x

lemma sImperf_def [Fintype Msg] [Fintype X] [Fintype Y] [DecidableEq X] (msgPrior : Msg → ℝ)
    (N : X → Y → ℝ) (enc : Msg → Set X) (aliceProb : Msg → X → ℝ) (q : Msg → X → X → ℝ) :
    sImperf msgPrior N enc aliceProb q = ∑ m : Msg, msgPrior m * ∑ x : X, (enc m).indicator
      (fun x ↦ ∑ x' : X, (enc m).indicator (fun x' ↦
        (if x = x' then (0 : ℝ) else 1) * (aliceProb m x * q m x x') *
          confusabilityEta N x x') x') x := rfl

/-- Equivalence `S_perf = Corr` (Eq. (38), `ctxvsccarxivv6.tex:459-461`). -/
theorem sPerf_eq_corr [Fintype Msg] [Fintype X] [DecidableEq X] (msgPrior : Msg → ℝ)
    (enc : Msg → Set X) (aliceProb : Msg → X → ℝ) (q : Msg → X → X → ℝ) :
    sPerf msgPrior enc aliceProb q = corrValue msgPrior enc aliceProb q := by
  classical
  rw [sPerf_def, corrValue_def]
  refine Finset.sum_congr rfl fun m _ ↦ congrArg (msgPrior m * ·) (sum_ind_congr _ fun x hx ↦ ?_)
  rw [Finset.sum_eq_single x (fun x' _ hx' ↦ by by_cases h : x' ∈ enc m <;> simp [h, hx'.symm])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp [hx]

/-- Decomposition `S = Corr + S_imperf` (Eqs. (36)–(38), `ctxvsccarxivv6.tex:452-461`). -/
theorem cig_success_eq_add [Fintype Msg] [Fintype X] [Fintype Y] [DecidableEq X]
    (msgPrior : Msg → ℝ) {N : X → Y → ℝ} {enc : Msg → Set X}
    {aliceProb : Msg → X → ℝ} {bobGuess : Y → Msg → X → X → ℝ} {q : Msg → X → X → ℝ}
    (hN : IsDiscreteMarkovKernel N) (hsupp : IsEncodingSupported enc aliceProb)
    (hcig : ∀ y m x x', bobGuess y m x x' = if 0 < N x' y then q m x x' else 0) :
    guessingSuccess msgPrior N enc aliceProb bobGuess =
      corrValue msgPrior enc aliceProb q + sImperf msgPrior N enc aliceProb q := by
  rw [guessingSuccess_eq_sum_eta msgPrior N enc aliceProb bobGuess q hcig,
    ← sPerf_eq_corr, sPerf_def, sImperf_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← mul_add, ← sum_ind_add]; refine congrArg (msgPrior m * ·) ?_
  rw [← sum_ind_eq_of_supp (s := enc m) (fun x hx ↦ by simp [hsupp m x hx])]
  refine sum_ind_congr _ fun x _ ↦ ?_
  rw [← sum_ind_add, ← sum_ind_const_mul]
  refine sum_ind_congr _ fun x' _ ↦ ?_
  by_cases heq : x = x'
  · subst heq; simp [confusabilityEta_self hN]
  · simp [heq]; ring

theorem cig_success_eq_sPerf_add_sImperf [Fintype Msg] [Fintype X] [Fintype Y] [DecidableEq X]
    (msgPrior : Msg → ℝ) {N : X → Y → ℝ} {enc : Msg → Set X}
    {aliceProb : Msg → X → ℝ} {bobGuess : Y → Msg → X → X → ℝ} {q : Msg → X → X → ℝ}
    (hN : IsDiscreteMarkovKernel N) (hsupp : IsEncodingSupported enc aliceProb)
    (hcig : ∀ y m x x', bobGuess y m x x' = if 0 < N x' y then q m x x' else 0) :
    guessingSuccess msgPrior N enc aliceProb bobGuess =
      sPerf msgPrior enc aliceProb q + sImperf msgPrior N enc aliceProb q := by
  rw [sPerf_eq_corr]; exact cig_success_eq_add msgPrior hN hsupp hcig

lemma corrValue_nonneg [Fintype Msg] [Fintype X] {msgPrior : Msg → ℝ} {enc : Msg → Set X}
    {aliceProb : Msg → X → ℝ} {q : Msg → X → X → ℝ} (hp : IsProbDist msgPrior)
    (hA : IsDiscreteMarkovKernel aliceProb) (hq : ∀ m x, 0 ≤ q m x x) :
    0 ≤ corrValue msgPrior enc aliceProb q := by
  rw [corrValue_def]
  exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (hp.nonneg m) (Finset.sum_nonneg fun x _ ↦
    Set.indicator_nonneg (fun _ _ ↦ mul_nonneg (hA.nonneg m x) (hq m x)) x)

lemma corrValue_le_one [Fintype Msg] [Fintype X] {msgPrior : Msg → ℝ} {enc : Msg → Set X}
    {aliceProb : Msg → X → ℝ} {q : Msg → X → X → ℝ} (hp : IsProbDist msgPrior)
    (hA : IsDiscreteMarkovKernel aliceProb) (hsupp : IsEncodingSupported enc aliceProb)
    (hnorm : IsNormalizedOnDotted enc q) : corrValue msgPrior enc aliceProb q ≤ 1 := by
  classical
  rw [corrValue_def]
  calc
    _ ≤ ∑ m : Msg, msgPrior m * 1 :=
      Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left ((sum_ind_le fun x hx ↦
        mul_le_of_le_one_right (hA.nonneg m x) <| by
          rw [← hnorm.2 m x hx]
          exact (Finset.single_le_sum (fun x' _ ↦
            Set.indicator_nonneg (fun y _ ↦ hnorm.1 m x y) x')
            (Finset.mem_univ x)).trans_eq' (by simp [hx])).trans_eq <| by
        rw [sum_ind_eq_of_supp (hsupp m), hA.sum_eq_one m]) (hp.nonneg m)
    _ = 1 := by simp [hp.sum_eq_one]

/-- Set of pairwise confusabilities `η(x, x')` over distinct symbols `x ≠ x'` within a message
subset `enc m` (`ctxvsccarxivv6.tex:472-475`). -/
@[expose]
def msgPairEtaSet [Fintype Y] (N : X → Y → ℝ) (enc : Msg → Set X) : Set ℝ :=
  {r : ℝ | ∃ m : Msg, ∃ x ∈ enc m, ∃ x' ∈ enc m, x ≠ x' ∧ confusabilityEta N x x' = r}

lemma msgPairEtaSet_def [Fintype Y] (N : X → Y → ℝ) (enc : Msg → Set X) :
    msgPairEtaSet N enc =
      {r : ℝ | ∃ m : Msg, ∃ x ∈ enc m, ∃ x' ∈ enc m, x ≠ x' ∧ confusabilityEta N x x' = r} :=
  rfl

@[simp]
lemma mem_msgPairEtaSet [Fintype Y] {N : X → Y → ℝ} {enc : Msg → Set X} {r : ℝ} :
    r ∈ msgPairEtaSet N enc ↔
      ∃ m : Msg, ∃ x ∈ enc m, ∃ x' ∈ enc m, x ≠ x' ∧ confusabilityEta N x x' = r :=
  Iff.rfl

private lemma msgPairEtaSet_finite [Finite X] [Fintype Y]
    (N : X → Y → ℝ) (enc : Msg → Set X) : (msgPairEtaSet N enc).Finite :=
  (Set.finite_range fun p : X × X ↦ confusabilityEta N p.1 p.2).subset
    fun _ ⟨_, x, _, x', _, _, h⟩ ↦ ⟨(x, x'), h⟩

/-- Minimum confusability `η_min` over distinct `x ≠ x' ∈ enc m`
(Eq. (40), `ctxvsccarxivv6.tex:473`). -/
@[expose]
noncomputable def etaMin [Fintype Y] (N : X → Y → ℝ) (enc : Msg → Set X) : ℝ :=
  sInf (msgPairEtaSet N enc)

lemma etaMin_def [Fintype Y] (N : X → Y → ℝ) (enc : Msg → Set X) :
    etaMin N enc = sInf (msgPairEtaSet N enc) := rfl

/-- Maximum confusability `η_max` over distinct `x ≠ x' ∈ enc m`
(Eq. (41), `ctxvsccarxivv6.tex:474`). -/
@[expose]
noncomputable def etaMax [Fintype Y] (N : X → Y → ℝ) (enc : Msg → Set X) : ℝ :=
  sSup (msgPairEtaSet N enc)

lemma etaMax_def [Fintype Y] (N : X → Y → ℝ) (enc : Msg → Set X) :
    etaMax N enc = sSup (msgPairEtaSet N enc) := rfl

lemma etaMin_le_confusabilityEta [Finite X] [Fintype Y]
    (N : X → Y → ℝ) (enc : Msg → Set X) {m : Msg} {x x' : X}
    (hx : x ∈ enc m) (hx' : x' ∈ enc m) (hne : x ≠ x') :
    etaMin N enc ≤ confusabilityEta N x x' :=
  csInf_le (msgPairEtaSet_finite N enc).bddBelow ⟨m, x, hx, x', hx', hne, rfl⟩

lemma confusabilityEta_le_etaMax [Finite X] [Fintype Y]
    (N : X → Y → ℝ) (enc : Msg → Set X) {m : Msg} {x x' : X}
    (hx : x ∈ enc m) (hx' : x' ∈ enc m) (hne : x ≠ x') :
    confusabilityEta N x x' ≤ etaMax N enc :=
  le_csSup (msgPairEtaSet_finite N enc).bddAbove ⟨m, x, hx, x', hx', hne, rfl⟩

lemma etaMin_nonneg [Fintype Y]
    {N : X → Y → ℝ} (hN : IsDiscreteMarkovKernel N) (enc : Msg → Set X) : 0 ≤ etaMin N enc := by
  by_cases hne : (msgPairEtaSet N enc).Nonempty
  · exact le_csInf hne fun _ ⟨_, x, _, x', _, _, h⟩ ↦ h ▸ confusabilityEta_nonneg hN x x'
  · rw [etaMin_def, Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

lemma etaMax_le_one [Fintype Y]
    {N : X → Y → ℝ} (hN : IsDiscreteMarkovKernel N) (enc : Msg → Set X) : etaMax N enc ≤ 1 := by
  by_cases hne : (msgPairEtaSet N enc).Nonempty
  · exact csSup_le hne fun _ ⟨_, x, _, x', _, _, h⟩ ↦ h ▸ confusabilityEta_le_one hN x x'
  · rw [etaMax_def, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; norm_num

lemma etaMin_le_etaMax [Finite X] [Fintype Y]
    (N : X → Y → ℝ) (enc : Msg → Set X) : etaMin N enc ≤ etaMax N enc := by
  by_cases hne : (msgPairEtaSet N enc).Nonempty
  · obtain ⟨r, hr⟩ := hne
    exact (csInf_le (msgPairEtaSet_finite N enc).bddBelow hr).trans
      (le_csSup (msgPairEtaSet_finite N enc).bddAbove hr)
  · rw [etaMin_def, etaMax_def, Set.not_nonempty_iff_eq_empty.mp hne,
      Real.sInf_empty, Real.sSup_empty]

lemma etaMin_le_etaMax_le_one [Finite X] [Fintype Y]
    {N : X → Y → ℝ} (hN : IsDiscreteMarkovKernel N) (enc : Msg → Set X) :
    0 ≤ etaMin N enc ∧ etaMin N enc ≤ etaMax N enc ∧ etaMax N enc ≤ 1 :=
  ⟨etaMin_nonneg hN enc, etaMin_le_etaMax N enc, etaMax_le_one hN enc⟩

private lemma offdiag_mass_eq_one_sub_corr [Fintype Msg] [Fintype X] [DecidableEq X]
    {msgPrior : Msg → ℝ} {enc : Msg → Set X} {aliceProb : Msg → X → ℝ} {q : Msg → X → X → ℝ}
    (hp : IsProbDist msgPrior) (hA : IsDiscreteMarkovKernel aliceProb)
    (hsupp : IsEncodingSupported enc aliceProb) (hnorm : IsNormalizedOnDotted enc q) :
    (∑ m : Msg, msgPrior m * ∑ x : X, (enc m).indicator (fun x ↦ ∑ x' : X, (enc m).indicator
      (fun x' ↦ (if x = x' then (0 : ℝ) else 1) * (aliceProb m x * q m x x')) x') x) =
      1 - corrValue msgPrior enc aliceProb q := by
  rw [← sPerf_eq_corr, sPerf_def]
  have hsum : (∑ m : Msg, msgPrior m * ∑ x : X, (enc m).indicator (fun x ↦ ∑ x' : X,
      (enc m).indicator (fun x' ↦ (if x = x' then (0 : ℝ) else 1) *
        (aliceProb m x * q m x x')) x') x) +
      (∑ m : Msg, msgPrior m * ∑ x : X, (enc m).indicator (fun x ↦ ∑ x' : X, (enc m).indicator
        (fun x' ↦ (if x = x' then (1 : ℝ) else 0) * (aliceProb m x * q m x x')) x') x) = 1 := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ m : Msg, msgPrior m * ∑ x : X, (enc m).indicator (fun x ↦ ∑ x' : X, (enc m).indicator
            (fun x' ↦ aliceProb m x * q m x x') x') x := Finset.sum_congr rfl fun m _ ↦ by
            rw [← mul_add, ← sum_ind_add]; refine congrArg (msgPrior m * ·) ?_
            exact sum_ind_congr _ fun x _ ↦ by
              rw [← sum_ind_add]; exact sum_ind_congr _ fun x' _ ↦ by split_ifs <;> ring
      _ = ∑ m : Msg, msgPrior m * 1 :=
          Finset.sum_congr rfl fun m _ ↦ congrArg (msgPrior m * ·) <| by
            rw [← hA.sum_eq_one m, ← sum_ind_eq_of_supp (hsupp m)]
            exact sum_ind_congr _ fun x hx ↦ by rw [sum_ind_const_mul, hnorm.2 m x hx, mul_one]
      _ = 1 := by simp [hp.sum_eq_one]
  linarith

/-- Bounds `η_min * (1 - Corr) ≤ S_imperf ≤ η_max * (1 - Corr)` under dotted-edge
normalization. -/
theorem sImperf_bounds [Fintype Msg] [Fintype X] [Fintype Y] [DecidableEq X]
    {msgPrior : Msg → ℝ} {N : X → Y → ℝ} {enc : Msg → Set X}
    {aliceProb : Msg → X → ℝ} {q : Msg → X → X → ℝ}
    (hp : IsProbDist msgPrior)
    (hA : IsDiscreteMarkovKernel aliceProb) (hsupp : IsEncodingSupported enc aliceProb)
    (hnorm : IsNormalizedOnDotted enc q) :
    etaMin N enc * (1 - corrValue msgPrior enc aliceProb q) ≤
        sImperf msgPrior N enc aliceProb q ∧
      sImperf msgPrior N enc aliceProb q ≤
        etaMax N enc * (1 - corrValue msgPrior enc aliceProb q) := by
  classical
  rw [← offdiag_mass_eq_one_sub_corr hp hA hsupp hnorm, sImperf_def]
  have hmul (c : ℝ) : c * (∑ m : Msg, msgPrior m * ∑ x : X, (enc m).indicator (fun x ↦ ∑ x' : X,
      (enc m).indicator (fun x' ↦ (if x = x' then (0 : ℝ) else 1) *
        (aliceProb m x * q m x x')) x') x) =
      ∑ m : Msg, msgPrior m * ∑ x : X, (enc m).indicator (fun x ↦ ∑ x' : X, (enc m).indicator
        (fun x' ↦ (if x = x' then (0 : ℝ) else 1) * (aliceProb m x * q m x x') * c) x') x := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_left_comm]; refine congrArg (msgPrior m * ·) ?_; rw [← sum_ind_const_mul]
    exact sum_ind_congr _ fun x _ ↦ by
      rw [← sum_ind_const_mul]; exact sum_ind_congr _ fun x' _ ↦ by ring
  rw [hmul, hmul]
  refine ⟨Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (sum_ind_le fun x hx ↦
    sum_ind_le fun x' hx' ↦ ?_) (hp.nonneg m), Finset.sum_le_sum fun m _ ↦
    mul_le_mul_of_nonneg_left (sum_ind_le fun x hx ↦ sum_ind_le fun x' hx' ↦ ?_) (hp.nonneg m)⟩ <;>
  · by_cases heq : x = x'
    · simp [heq]
    · have hw : 0 ≤ (if x = x' then (0 : ℝ) else 1) * (aliceProb m x * q m x x') := by
        simp [heq, mul_nonneg (hA.nonneg m x) (hnorm.1 m x x')]
      first
      | exact mul_le_mul_of_nonneg_left (etaMin_le_confusabilityEta N enc hx hx' heq) hw
      | exact mul_le_mul_of_nonneg_left (confusabilityEta_le_etaMax N enc hx hx' heq) hw

/-- Eq. (39) (`sfncorr`, `ctxvsccarxivv6.tex:465-470`): under CIG and dotted-edge normalization,
`Corr + η_min * (1 - Corr) ≤ S ≤ Corr + η_max * (1 - Corr)`. -/
theorem cig_success_bounds_corr [Fintype Msg] [Fintype X] [Fintype Y]
    {msgPrior : Msg → ℝ} {N : X → Y → ℝ} {enc : Msg → Set X}
    {aliceProb : Msg → X → ℝ} {bobGuess : Y → Msg → X → X → ℝ} {q : Msg → X → X → ℝ}
    (hp : IsProbDist msgPrior) (hN : IsDiscreteMarkovKernel N)
    (hA : IsDiscreteMarkovKernel aliceProb) (hsupp : IsEncodingSupported enc aliceProb)
    (hcig : ∀ y m x x', bobGuess y m x x' = if 0 < N x' y then q m x x' else 0)
    (hnorm : IsNormalizedOnDotted enc q) :
    corrValue msgPrior enc aliceProb q +
        etaMin N enc * (1 - corrValue msgPrior enc aliceProb q) ≤
          guessingSuccess msgPrior N enc aliceProb bobGuess ∧
      guessingSuccess msgPrior N enc aliceProb bobGuess ≤
        corrValue msgPrior enc aliceProb q +
          etaMax N enc * (1 - corrValue msgPrior enc aliceProb q) := by
  classical
  have hb := sImperf_bounds (N := N) hp hA hsupp hnorm
  rw [cig_success_eq_add msgPrior hN hsupp hcig]
  exact ⟨add_le_add_right hb.1 _, add_le_add_right hb.2 _⟩

end ConfusabilityAndCorr

section NoncontextualityAndClassicalCIG

variable {Msg X Y Λ : Type*}

/-- Probabilistic model `ν : X → [0, 1]` on hypergraph `H` (`ctxvsccarxivv6.tex:416`,
AFL15 / Kunjwal20). -/
@[expose]
def IsHypergraphProbModel [Fintype X] (H : Hypergraph X) (ν : X → ℝ) : Prop :=
  (∀ x : X, 0 ≤ ν x ∧ ν x ≤ 1) ∧ ∀ e ∈ E(H), ∑ x : X, e.indicator ν x = 1

lemma isHypergraphProbModel_def [Fintype X] (H : Hypergraph X) (ν : X → ℝ) :
    IsHypergraphProbModel H ν =
      ((∀ x : X, 0 ≤ ν x ∧ ν x ≤ 1) ∧ ∀ e ∈ E(H), ∑ x : X, e.indicator ν x = 1) := rfl

lemma isHypergraphProbModel_of_nonisolated [Fintype X] {H : Hypergraph X} {ν : X → ℝ}
    (hnonneg : ∀ x : X, 0 ≤ ν x) (hsum : ∀ e ∈ E(H), ∑ x : X, e.indicator ν x = 1)
    (hcov : ∀ x : X, ∃ e ∈ E(H), x ∈ e) : IsHypergraphProbModel H ν := by
  refine ⟨fun x ↦ ⟨hnonneg x, ?_⟩, hsum⟩
  obtain ⟨e, he, hxe⟩ := hcov x; rw [← hsum e he]
  exact (Finset.single_le_sum (fun x' _ ↦ Set.indicator_nonneg (fun y _ ↦ hnonneg y) x')
    (Finset.mem_univ x)).trans_eq' (by simp [hxe])

/-- Completed contextuality scenario hypergraph `Γ` (`ctxvsccarxivv6.tex:483-485,570`)
combining solid edges `X_y = inputSupport N y` and dotted edges `X_m = enc m`. -/
@[expose]
def completedScenarioHypergraph (N : X → Y → ℝ) (enc : Msg → Set X) : Hypergraph X where
  vertexSet := Set.univ
  edgeSet := Set.range (inputSupport N) ∪ Set.range enc
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

@[simp]
lemma completedScenarioHypergraph_edgeSet (N : X → Y → ℝ) (enc : Msg → Set X) :
    E(completedScenarioHypergraph N enc) = Set.range (inputSupport N) ∪ Set.range enc := rfl

lemma inputSupport_mem_completedScenarioHypergraph (N : X → Y → ℝ) (enc : Msg → Set X) (y : Y) :
    inputSupport N y ∈ E(completedScenarioHypergraph N enc) := Or.inl ⟨y, rfl⟩

lemma enc_mem_completedScenarioHypergraph (N : X → Y → ℝ) (enc : Msg → Set X) (m : Msg) :
    enc m ∈ E(completedScenarioHypergraph N enc) := Or.inr ⟨m, rfl⟩

/-- Bob's guessing kernel `p(x' | y, m, x) = ∑ λ, ξ(x' | y, λ) μ(λ | m, x)` induced by an
ontological model `ont` (Eq. (44), `ctxvsccarxivv6.tex:502`). -/
@[expose]
noncomputable def bobGuessOfOnt [Fintype X] [Fintype Λ]
    {op : OperationalPM Msg X (Y ⊕ Msg) X} (ont : OntologicalModel op Λ)
    (y : Y) (m : Msg) (x x' : X) : ℝ :=
  ∑ lam : Λ, ont.xi (Sum.inl y) lam x' * ont.muCond m x lam

lemma bobGuessOfOnt_def [Fintype X] [Fintype Λ]
    {op : OperationalPM Msg X (Y ⊕ Msg) X} (ont : OntologicalModel op Λ)
    (y : Y) (m : Msg) (x x' : X) :
    bobGuessOfOnt ont y m x x' =
      ∑ lam : Λ, ont.xi (Sum.inl y) lam x' * ont.muCond m x lam := rfl

/-- Ontic vertex response `ξ(x' | λ)` extracted from a solid edge `y` with `0 < N x' y`. -/
@[expose]
noncomputable def onticVertexResponse [Fintype X] [Fintype Y] [Fintype Λ]
    {N : X → Y → ℝ} {op : OperationalPM Msg X (Y ⊕ Msg) X}
    (hN : IsDiscreteMarkovKernel N) (ont : OntologicalModel op Λ) (x' : X) (lam : Λ) : ℝ :=
  ont.xi (Sum.inl (Classical.choose (hN x').exists_pos)) lam x'

lemma onticVertexResponse_def [Fintype X] [Fintype Y] [Fintype Λ]
    {N : X → Y → ℝ} {op : OperationalPM Msg X (Y ⊕ Msg) X}
    (hN : IsDiscreteMarkovKernel N) (ont : OntologicalModel op Λ) (x' : X) (lam : Λ) :
    onticVertexResponse hN ont x' lam =
      ont.xi (Sum.inl (Classical.choose (hN x').exists_pos)) lam x' := rfl

lemma xi_solid_eq_onticVertexResponse [Fintype X] [Fintype Y] [Fintype Λ]
    {N : X → Y → ℝ} {op : OperationalPM Msg X (Y ⊕ Msg) X}
    (hN : IsDiscreteMarkovKernel N) (ont : OntologicalModel op Λ) (hMNC : IsMeasNoncontextual ont)
    (hMeasSolid : ∀ x' y₁ y₂, 0 < N x' y₁ → 0 < N x' y₂ →
      MeasEquiv op (Sum.inl y₁) x' (Sum.inl y₂) x')
    (hSuppSolid : ∀ y lam x', ¬ (0 < N x' y) → ont.xi (Sum.inl y) lam x' = 0)
    (y : Y) (lam : Λ) (x' : X) :
    ont.xi (Sum.inl y) lam x' =
      if 0 < N x' y then onticVertexResponse hN ont x' lam else 0 := by
  by_cases hy : 0 < N x' y
  · simp only [hy, ↓reduceIte, onticVertexResponse]
    exact hMNC _ _ _ _ (hMeasSolid x' y _ hy (Classical.choose_spec (hN x').exists_pos)) lam
  · simp [hy, hSuppSolid y lam x' hy]

lemma xi_dotted_eq_onticVertexResponse [Fintype X] [Fintype Y] [Fintype Λ]
    {N : X → Y → ℝ} {enc : Msg → Set X} {op : OperationalPM Msg X (Y ⊕ Msg) X}
    (hN : IsDiscreteMarkovKernel N) (ont : OntologicalModel op Λ) (hMNC : IsMeasNoncontextual ont)
    (hMeasDotted : ∀ x' y m', 0 < N x' y → x' ∈ enc m' →
      MeasEquiv op (Sum.inl y) x' (Sum.inr m') x')
    (hSuppDotted : ∀ m' lam x', x' ∉ enc m' → ont.xi (Sum.inr m') lam x' = 0)
    (m' : Msg) (lam : Λ) (x' : X) :
    ont.xi (Sum.inr m') lam x' =
      by classical exact if x' ∈ enc m' then onticVertexResponse hN ont x' lam else 0 := by
  classical
  by_cases hm' : x' ∈ enc m'
  · simp only [hm', ↓reduceIte, onticVertexResponse]
    exact (hMNC _ _ _ _ (hMeasDotted x' _ m'
      (Classical.choose_spec (hN x').exists_pos) hm') lam).symm
  · simp [hm', hSuppDotted m' lam x' hm']

/-- Every ontic state `λ` of a measurement-noncontextual model defines a hypergraph probabilistic
model on `Γ = completedScenarioHypergraph N enc`. -/
theorem isHypergraphProbModel_onticVertexResponse [Fintype X] [Fintype Y] [Fintype Λ]
    {N : X → Y → ℝ} {enc : Msg → Set X} {op : OperationalPM Msg X (Y ⊕ Msg) X}
    (hN : IsDiscreteMarkovKernel N) (ont : OntologicalModel op Λ) (hMNC : IsMeasNoncontextual ont)
    (hMeasSolid : ∀ x' y₁ y₂, 0 < N x' y₁ → 0 < N x' y₂ →
      MeasEquiv op (Sum.inl y₁) x' (Sum.inl y₂) x')
    (hMeasDotted : ∀ x' y m', 0 < N x' y → x' ∈ enc m' →
      MeasEquiv op (Sum.inl y) x' (Sum.inr m') x')
    (hSuppSolid : ∀ y lam x', ¬ (0 < N x' y) → ont.xi (Sum.inl y) lam x' = 0)
    (hSuppDotted : ∀ m' lam x', x' ∉ enc m' → ont.xi (Sum.inr m') lam x' = 0) (lam : Λ) :
    IsHypergraphProbModel (completedScenarioHypergraph N enc)
      (fun x' ↦ onticVertexResponse hN ont x' lam) := by
  classical
  refine ⟨fun x' ↦ ⟨(ont.xi_kernel (_, lam)).nonneg x', (ont.xi_kernel (_, lam)).le_one x'⟩, ?_⟩
  rintro e (⟨y, rfl⟩ | ⟨m', rfl⟩)
  · rw [← (ont.xi_kernel (Sum.inl y, lam)).sum_eq_one]
    refine Finset.sum_congr rfl fun x' _ ↦ ?_; dsimp only
    rw [xi_solid_eq_onticVertexResponse hN ont hMNC hMeasSolid hSuppSolid y lam x']
    by_cases hy : 0 < N x' y <;> simp [hy]
  · rw [← (ont.xi_kernel (Sum.inr m', lam)).sum_eq_one]
    refine Finset.sum_congr rfl fun x' _ ↦ ?_; dsimp only
    rw [xi_dotted_eq_onticVertexResponse hN ont hMNC hMeasDotted hSuppDotted m' lam x']
    by_cases hm' : x' ∈ enc m' <;> simp [hm']

/-- Measurement noncontextuality implies `IsCIGKernel` and `IsNormalizedOnDotted` (Section 7.2.2,
`ctxvsccarxivv6.tex:490-504`). -/
theorem isCIGKernel_bobGuessOfOnt [Fintype X] [Fintype Y] [Fintype Λ]
    {N : X → Y → ℝ} {enc : Msg → Set X} {op : OperationalPM Msg X (Y ⊕ Msg) X}
    (hN : IsDiscreteMarkovKernel N) (ont : OntologicalModel op Λ) (hMNC : IsMeasNoncontextual ont)
    (hMeasSolid : ∀ x' y₁ y₂, 0 < N x' y₁ → 0 < N x' y₂ →
      MeasEquiv op (Sum.inl y₁) x' (Sum.inl y₂) x')
    (hMeasDotted : ∀ x' y m', 0 < N x' y → x' ∈ enc m' →
      MeasEquiv op (Sum.inl y) x' (Sum.inr m') x')
    (hSuppSolid : ∀ y lam x', ¬ (0 < N x' y) → ont.xi (Sum.inl y) lam x' = 0)
    (hSuppDotted : ∀ m' lam x', x' ∉ enc m' → ont.xi (Sum.inr m') lam x' = 0) :
    let qOnt : Msg → X → X → ℝ :=
      fun m x x' ↦ ∑ lam : Λ, onticVertexResponse hN ont x' lam * ont.muCond m x lam
    (∀ y m x x', bobGuessOfOnt ont y m x x' = if 0 < N x' y then qOnt m x x' else 0) ∧
      IsCIGKernel N (bobGuessOfOnt ont) ∧ IsNormalizedOnDotted enc qOnt := by
  classical
  intro qOnt
  have hprob := isHypergraphProbModel_onticVertexResponse hN ont hMNC hMeasSolid hMeasDotted
    hSuppSolid hSuppDotted
  have hbob : ∀ y m x x', bobGuessOfOnt ont y m x x' = if 0 < N x' y then qOnt m x x' else 0 := by
    intro y m x x'; rw [bobGuessOfOnt]; by_cases hy : 0 < N x' y
    · simp only [hy, ↓reduceIte, qOnt]; refine Finset.sum_congr rfl fun lam _ ↦ ?_
      rw [xi_solid_eq_onticVertexResponse hN ont hMNC hMeasSolid hSuppSolid y lam x']; simp [hy]
    · simp only [hy, ↓reduceIte]
      exact Finset.sum_eq_zero fun lam _ ↦ by rw [hSuppSolid y lam x' hy, zero_mul]
  refine ⟨hbob, ⟨qOnt, hbob⟩, fun m x x' ↦ Finset.sum_nonneg fun lam _ ↦
    mul_nonneg (hprob lam |>.1 x' |>.1) ((ont.muCond_kernel (m, x)).nonneg lam), fun m x _ ↦ ?_⟩
  calc
    ∑ x' : X, (enc m).indicator (qOnt m x) x'
      = ∑ lam : Λ, ∑ x' : X, (enc m).indicator
          (fun x' ↦ onticVertexResponse hN ont x' lam * ont.muCond m x lam) x' := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x' _ ↦ by by_cases hx' : x' ∈ enc m <;> simp [hx', qOnt]
    _ = ∑ lam : Λ, (∑ x' : X, (enc m).indicator (fun x' ↦ onticVertexResponse hN ont x' lam) x') *
          ont.muCond m x lam := Finset.sum_congr rfl fun lam _ ↦ sum_ind_mul_const ..
    _ = 1 := by
          simp_rw [fun lam ↦ (hprob lam).2 (enc m) (enc_mem_completedScenarioHypergraph N enc m),
            one_mul, (ont.muCond_kernel (m, x)).sum_eq_one]

/-- Single-ontic-state noncontextual success functional (Eq. (45), `ctxvsccarxivv6.tex:509`). -/
@[expose]
noncomputable def ncSingleOnticSuccess [Fintype Msg] [Fintype X] [Fintype Y]
    (msgPrior : Msg → ℝ) (N : X → Y → ℝ) (enc : Msg → Set X)
    (ξ : X → ℝ) (μA : Msg → X → ℝ) : ℝ :=
  ∑ m : Msg, msgPrior m * ∑ x : X, (enc m).indicator (fun x ↦
    ∑ x' : X, (enc m).indicator (fun x' ↦ ξ x' * μA m x * confusabilityEta N x x') x') x

lemma ncSingleOnticSuccess_def [Fintype Msg] [Fintype X] [Fintype Y]
    (msgPrior : Msg → ℝ) (N : X → Y → ℝ) (enc : Msg → Set X) (ξ : X → ℝ) (μA : Msg → X → ℝ) :
    ncSingleOnticSuccess msgPrior N enc ξ μA =
      ∑ m : Msg, msgPrior m * ∑ x : X, (enc m).indicator (fun x ↦ ∑ x' : X,
        (enc m).indicator (fun x' ↦ ξ x' * μA m x * confusabilityEta N x x') x') x := rfl

/-- Classical CIG strategy success functional (Eq. (48), `ctxvsccarxivv6.tex:538-544`). -/
@[expose]
noncomputable def classicalCIGSuccess [Fintype Msg] [Fintype X] [Fintype Y]
    (msgPrior : Msg → ℝ) (N : X → Y → ℝ) (enc : Msg → Set X)
    (pA : Msg → X → ℝ) (pB : X → ℝ) : ℝ :=
  ∑ m : Msg, msgPrior m * ∑ x : X, (enc m).indicator (fun x ↦
    ∑ x' : X, (enc m).indicator (fun x' ↦ pA m x * pB x' * confusabilityEta N x x') x') x

lemma classicalCIGSuccess_def [Fintype Msg] [Fintype X] [Fintype Y]
    (msgPrior : Msg → ℝ) (N : X → Y → ℝ) (enc : Msg → Set X) (pA : Msg → X → ℝ) (pB : X → ℝ) :
    classicalCIGSuccess msgPrior N enc pA pB =
      ∑ m : Msg, msgPrior m * ∑ x : X, (enc m).indicator (fun x ↦ ∑ x' : X,
        (enc m).indicator (fun x' ↦ pA m x * pB x' * confusabilityEta N x x') x') x := rfl

lemma classicalCIGSuccess_eq_ncSingleOnticSuccess [Fintype Msg] [Fintype X] [Fintype Y]
    (msgPrior : Msg → ℝ) (N : X → Y → ℝ) (enc : Msg → Set X) (pA : Msg → X → ℝ) (pB : X → ℝ) :
    classicalCIGSuccess msgPrior N enc pA pB = ncSingleOnticSuccess msgPrior N enc pB pA := by
  rw [classicalCIGSuccess_def, ncSingleOnticSuccess_def]
  exact Finset.sum_congr rfl fun m _ ↦ congrArg (msgPrior m * ·) <|
    sum_ind_congr _ fun _ _ ↦ sum_ind_congr _ fun _ _ ↦ by ring

private lemma guessingSuccess_const_q_eq_ncSingleOntic [Fintype Msg] [Fintype X] [Fintype Y]
    {msgPrior : Msg → ℝ} {N : X → Y → ℝ} {enc : Msg → Set X}
    (ξ : X → ℝ) {μA : Msg → X → ℝ} (hsupp : IsEncodingSupported enc μA) :
    guessingSuccess msgPrior N enc μA (fun y _ _ x' ↦ if 0 < N x' y then ξ x' else 0) =
      ncSingleOnticSuccess msgPrior N enc ξ μA := by
  rw [guessingSuccess_eq_sum_eta msgPrior N enc μA _ (fun _ _ x' ↦ ξ x') (fun _ _ _ _ ↦ rfl),
    ncSingleOnticSuccess_def]
  refine Finset.sum_congr rfl fun m _ ↦ congrArg (msgPrior m * ·) ?_
  rw [← sum_ind_eq_of_supp (s := enc m) (fun x hx ↦ by simp [hsupp m x hx])]
  exact sum_ind_congr _ fun x _ ↦ by
    rw [← sum_ind_const_mul]; exact sum_ind_congr _ fun x' _ ↦ by ring

/-- Operational `guessingSuccess` of a classical CIG strategy `(pA, pB)` equals
`classicalCIGSuccess` (Eqs. (47)–(48), `ctxvsccarxivv6.tex:530-544`). -/
theorem guessingSuccess_classicalCIG [Fintype Msg] [Fintype X] [Fintype Y]
    {msgPrior : Msg → ℝ} {N : X → Y → ℝ} {enc : Msg → Set X} {pA : Msg → X → ℝ} (pB : X → ℝ)
    (hsupp : IsEncodingSupported enc pA) :
    guessingSuccess msgPrior N enc pA (fun y _ _ x' ↦ if 0 < N x' y then pB x' else 0) =
      classicalCIGSuccess msgPrior N enc pA pB := by
  rw [guessingSuccess_const_q_eq_ncSingleOntic pB hsupp,
    classicalCIGSuccess_eq_ncSingleOnticSuccess]

/-- Noncontextual CIG upper bound `S_NC^max` over `IsHypergraphProbModel Γ` and encoding-supported
Alice distributions `μA` (Eq. (45), `ctxvsccarxivv6.tex:509-510`). -/
@[expose]
noncomputable def ncMaxSuccess [Fintype Msg] [Fintype X] [Fintype Y]
    (msgPrior : Msg → ℝ) (N : X → Y → ℝ) (enc : Msg → Set X) : ℝ :=
  ⨆ ξ : {f : X → ℝ // IsHypergraphProbModel (completedScenarioHypergraph N enc) f},
    ⨆ μA : {g : Msg → X → ℝ // IsDiscreteMarkovKernel g ∧ IsEncodingSupported enc g},
      ncSingleOnticSuccess msgPrior N enc ξ.1 μA.1

lemma ncMaxSuccess_def [Fintype Msg] [Fintype X] [Fintype Y]
    (msgPrior : Msg → ℝ) (N : X → Y → ℝ) (enc : Msg → Set X) :
    ncMaxSuccess msgPrior N enc =
      ⨆ ξ : {f : X → ℝ // IsHypergraphProbModel (completedScenarioHypergraph N enc) f},
        ⨆ μA : {g : Msg → X → ℝ // IsDiscreteMarkovKernel g ∧ IsEncodingSupported enc g},
          ncSingleOnticSuccess msgPrior N enc ξ.1 μA.1 := rfl

/-- Classical CIG upper bound `S_Cl(CIG)^max` over probabilistic models on the completed scenario
`Γ = completedScenarioHypergraph N enc` (Eq. (48), `ctxvsccarxivv6.tex:538-544`). -/
@[expose]
noncomputable def classicalCIGMaxSuccess [Fintype Msg] [Fintype X] [Fintype Y]
    (msgPrior : Msg → ℝ) (N : X → Y → ℝ) (enc : Msg → Set X) : ℝ :=
  ⨆ pB : {f : X → ℝ // IsHypergraphProbModel (completedScenarioHypergraph N enc) f},
    ⨆ pA : {g : Msg → X → ℝ // IsDiscreteMarkovKernel g ∧ IsEncodingSupported enc g},
      classicalCIGSuccess msgPrior N enc pA.1 pB.1

lemma classicalCIGMaxSuccess_def [Fintype Msg] [Fintype X] [Fintype Y]
    (msgPrior : Msg → ℝ) (N : X → Y → ℝ) (enc : Msg → Set X) :
    classicalCIGMaxSuccess msgPrior N enc =
      ⨆ pB : {f : X → ℝ // IsHypergraphProbModel (completedScenarioHypergraph N enc) f},
        ⨆ pA : {g : Msg → X → ℝ // IsDiscreteMarkovKernel g ∧ IsEncodingSupported enc g},
          classicalCIGSuccess msgPrior N enc pA.1 pB.1 := rfl

lemma ncSingleOnticSuccess_nonneg [Fintype Msg] [Fintype X] [Fintype Y]
    {msgPrior : Msg → ℝ} {N : X → Y → ℝ} {enc : Msg → Set X} {ξ : X → ℝ} {μA : Msg → X → ℝ}
    (hp : IsProbDist msgPrior) (hN : IsDiscreteMarkovKernel N)
    (hξ : ∀ x, 0 ≤ ξ x) (hμA : IsDiscreteMarkovKernel μA) :
    0 ≤ ncSingleOnticSuccess msgPrior N enc ξ μA := by
  rw [ncSingleOnticSuccess_def]
  exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (hp.nonneg m) <| Finset.sum_nonneg fun x _ ↦
    Set.indicator_nonneg (fun _ _ ↦ Finset.sum_nonneg fun x' _ ↦ Set.indicator_nonneg
      (fun _ _ ↦ mul_nonneg (mul_nonneg (hξ x') (hμA.nonneg m x))
        (confusabilityEta_nonneg hN x x')) x') x

lemma ncSingleOnticSuccess_le_one [Fintype Msg] [Fintype X] [Fintype Y]
    {msgPrior : Msg → ℝ} {N : X → Y → ℝ} {enc : Msg → Set X} {ξ : X → ℝ} {μA : Msg → X → ℝ}
    (hp : IsProbDist msgPrior) (hN : IsDiscreteMarkovKernel N)
    (hξ : IsHypergraphProbModel (completedScenarioHypergraph N enc) ξ)
    (hμA : IsDiscreteMarkovKernel μA) (hsupp : IsEncodingSupported enc μA) :
    ncSingleOnticSuccess msgPrior N enc ξ μA ≤ 1 := by
  classical
  rw [ncSingleOnticSuccess_def]
  calc
    _ ≤ ∑ m : Msg, msgPrior m * 1 :=
      Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left ((sum_ind_le fun x _ ↦
        (sum_ind_le fun x' _ ↦ mul_le_of_le_one_right (mul_nonneg (hξ.1 x').1 (hμA.nonneg m x))
          (confusabilityEta_le_one hN x x')).trans_eq <| by
            rw [sum_ind_mul_const, hξ.2 (enc m) (enc_mem_completedScenarioHypergraph N enc m),
              one_mul]).trans_eq <| by
        rw [sum_ind_eq_of_supp (hsupp m), hμA.sum_eq_one m]) (hp.nonneg m)
    _ = 1 := by simp [hp.sum_eq_one]

private lemma bddAbove_ncSingleOntic_inner [Fintype Msg] [Fintype X] [Fintype Y]
    {msgPrior : Msg → ℝ} {N : X → Y → ℝ} {enc : Msg → Set X}
    (hp : IsProbDist msgPrior) (hN : IsDiscreteMarkovKernel N)
    {ξ : X → ℝ} (hξ : IsHypergraphProbModel (completedScenarioHypergraph N enc) ξ) :
    BddAbove (Set.range fun μA :
      {g : Msg → X → ℝ // IsDiscreteMarkovKernel g ∧ IsEncodingSupported enc g} ↦
        ncSingleOnticSuccess msgPrior N enc ξ μA.1) :=
  ⟨1, fun _ ⟨μA, h⟩ ↦ h ▸ ncSingleOnticSuccess_le_one hp hN hξ μA.2.1 μA.2.2⟩

private lemma bddAbove_ncSingleOntic_outer [Fintype Msg] [Fintype X] [Fintype Y]
    {msgPrior : Msg → ℝ} {N : X → Y → ℝ} {enc : Msg → Set X}
    (hp : IsProbDist msgPrior) (hN : IsDiscreteMarkovKernel N) :
    BddAbove (Set.range fun ξ :
      {f : X → ℝ // IsHypergraphProbModel (completedScenarioHypergraph N enc) f} ↦
        ⨆ μA : {g : Msg → X → ℝ // IsDiscreteMarkovKernel g ∧ IsEncodingSupported enc g},
          ncSingleOnticSuccess msgPrior N enc ξ.1 μA.1) := by
  refine ⟨1, fun _ ⟨ξ, h⟩ ↦ h ▸ ?_⟩
  by_cases hne : Nonempty {g : Msg → X → ℝ // IsDiscreteMarkovKernel g ∧ IsEncodingSupported enc g}
  · exact ciSup_le fun μA ↦ ncSingleOnticSuccess_le_one hp hN ξ.2 μA.2.1 μA.2.2
  · dsimp only; rw [ciSup_eq_zero_of_not_nonempty hne]; norm_num

lemma le_ncMaxSuccess [Fintype Msg] [Fintype X] [Fintype Y]
    {msgPrior : Msg → ℝ} {N : X → Y → ℝ} {enc : Msg → Set X}
    (hp : IsProbDist msgPrior) (hN : IsDiscreteMarkovKernel N)
    {ξ : X → ℝ} (hξ : IsHypergraphProbModel (completedScenarioHypergraph N enc) ξ)
    {μA : Msg → X → ℝ} (hμA : IsDiscreteMarkovKernel μA) (hsupp : IsEncodingSupported enc μA) :
    ncSingleOnticSuccess msgPrior N enc ξ μA ≤ ncMaxSuccess msgPrior N enc := by
  rw [ncMaxSuccess_def]
  exact (le_ciSup (bddAbove_ncSingleOntic_inner hp hN hξ) ⟨μA, hμA, hsupp⟩).trans
    (le_ciSup (bddAbove_ncSingleOntic_outer hp hN) ⟨ξ, hξ⟩)

/-- Equivalence `S_NC^max = S_Cl(CIG)^max` over probabilistic models on `Γ` (Eq. (49),
`ctxvsccarxivv6.tex:553-555`). -/
theorem ncMaxSuccess_eq_classicalCIGMaxSuccess [Fintype Msg] [Fintype X] [Fintype Y]
    (msgPrior : Msg → ℝ) (N : X → Y → ℝ) (enc : Msg → Set X) :
    ncMaxSuccess msgPrior N enc = classicalCIGMaxSuccess msgPrior N enc := by
  rw [ncMaxSuccess_def, classicalCIGMaxSuccess_def]
  simp_rw [classicalCIGSuccess_eq_ncSingleOnticSuccess]

/-- Any convex mixture of classical CIG strategies is bounded above by `S_Cl(CIG)^max`
(Eq. (48), `ctxvsccarxivv6.tex:538-544`). -/
theorem classicalCIG_mixture_le_classicalCIGMaxSuccess [Fintype Msg] [Fintype X] [Fintype Y]
    {ι : Type*} [Fintype ι] {msgPrior : Msg → ℝ} {N : X → Y → ℝ} {enc : Msg → Set X}
    (hp : IsProbDist msgPrior) (hN : IsDiscreteMarkovKernel N) {w : ι → ℝ} (hw : IsProbDist w)
    (pA : ι → Msg → X → ℝ) (pB : ι → X → ℝ)
    (hpA : ∀ i, IsDiscreteMarkovKernel (pA i) ∧ IsEncodingSupported enc (pA i))
    (hpB : ∀ i, IsHypergraphProbModel (completedScenarioHypergraph N enc) (pB i)) :
    (∑ i : ι, w i * classicalCIGSuccess msgPrior N enc (pA i) (pB i)) ≤
      classicalCIGMaxSuccess msgPrior N enc := by
  rw [← ncMaxSuccess_eq_classicalCIGMaxSuccess]
  calc
    _ ≤ ∑ i : ι, w i * ncMaxSuccess msgPrior N enc := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (by
            rw [classicalCIGSuccess_eq_ncSingleOnticSuccess]
            exact le_ncMaxSuccess hp hN (hpB i) (hpA i).1 (hpA i).2) (hw.nonneg i)
    _ = ncMaxSuccess msgPrior N enc := by rw [← Finset.sum_mul, hw.sum_eq_one, one_mul]

private lemma nonempty_encKernel_iff_det [Fintype X] (enc : Msg → Set X) :
    Nonempty {g : Msg → X → ℝ // IsDiscreteMarkovKernel g ∧ IsEncodingSupported enc g} ↔
      Nonempty ((m : Msg) → {x : X // x ∈ enc m}) := by
  classical
  refine ⟨fun ⟨g⟩ ↦ ⟨fun m ↦ ⟨(g.2.1 m).exists_pos.choose, ?_⟩⟩,
    fun ⟨fA⟩ ↦ ⟨fun m x ↦ if x = (fA m).1 then 1 else 0,
      fun m ↦ isProbDist_ite_eq (fA m).1,
      fun m x hx ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ (fA m).2) hx⟩⟩
  exact by_contra fun hnx ↦ (g.2.1 m).exists_pos.choose_spec.ne' (g.2.2 m _ hnx)

/-- Maximizing `classicalCIGSuccess` over randomized Alice encodings `pA` agrees with maximizing
over deterministic encodings `fA : (m : Msg) → {x : X // x ∈ enc m}` (`ctxvsccarxivv6.tex:530-551`).
-/
theorem classicalCIGMaxSuccess_eq_detAlice [Fintype Msg] [Fintype X] [Fintype Y]
    {msgPrior : Msg → ℝ} {N : X → Y → ℝ} {enc : Msg → Set X}
    (hp : IsProbDist msgPrior) (hN : IsDiscreteMarkovKernel N) :
    classicalCIGMaxSuccess msgPrior N enc =
      ⨆ pB : {f : X → ℝ // IsHypergraphProbModel (completedScenarioHypergraph N enc) f},
        ⨆ fA : ((m : Msg) → {x : X // x ∈ enc m}),
          classicalCIGSuccess msgPrior N enc
            (fun m x ↦ by classical exact if x = (fA m).1 then 1 else 0) pB.1 := by
  classical
  rw [classicalCIGMaxSuccess_def]; refine iSup_congr fun pB ↦ ?_
  by_cases hneD : Nonempty ((m : Msg) → {x : X // x ∈ enc m})
  · have _ :
        Nonempty {g : Msg → X → ℝ // IsDiscreteMarkovKernel g ∧ IsEncodingSupported enc g} :=
      (nonempty_encKernel_iff_det enc).mpr hneD
    refine le_antisymm (ciSup_le fun pA ↦ ?_) (ciSup_le fun fA ↦ ?_)
    · have hdet (m : Msg) := Finset.exists_max_image Finset.univ (fun x : {x : X // x ∈ enc m} ↦
        ∑ x' : X, (enc m).indicator (fun x' ↦ pB.1 x' * confusabilityEta N x.1 x') x')
        ⟨hneD.some m, Finset.mem_univ _⟩
      let fA : (m : Msg) → {x : X // x ∈ enc m} := fun m ↦ Classical.choose (hdet m)
      refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove fA)
      rw [classicalCIGSuccess_def, classicalCIGSuccess_def]
      refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left ?_ (hp.nonneg m)
      have hmax (x : {x : X // x ∈ enc m}) :=
        (Classical.choose_spec (hdet m)).2 x (Finset.mem_univ _)
      calc
        _ = ∑ x : X, (enc m).indicator (fun x ↦ pA.1 m x *
              ∑ x' : X, (enc m).indicator (fun x' ↦ pB.1 x' * confusabilityEta N x x') x') x :=
              sum_ind_congr _ fun x _ ↦ by
                rw [← sum_ind_const_mul]; exact sum_ind_congr _ fun x' _ ↦ by ring
        _ ≤ ∑ x : X, (enc m).indicator (fun x ↦ pA.1 m x * ∑ x' : X, (enc m).indicator
              (fun x' ↦ pB.1 x' * confusabilityEta N (fA m).1 x') x') x :=
              sum_ind_le fun x hx ↦ mul_le_mul_of_nonneg_left (hmax ⟨x, hx⟩) (pA.2.1.nonneg m x)
        _ = _ := by
              rw [sum_ind_mul_const, sum_ind_eq_of_supp (pA.2.2 m), pA.2.1.sum_eq_one m, one_mul]
              symm; rw [Finset.sum_eq_single (fA m).1
                (fun x _ hx ↦ by by_cases h : x ∈ enc m <;> simp [h, hx])
                (fun h ↦ absurd (Finset.mem_univ _) h)]
              simp [(fA m).2]
    · let g : {g : Msg → X → ℝ // IsDiscreteMarkovKernel g ∧ IsEncodingSupported enc g} :=
        ⟨fun m x ↦ if x = (fA m).1 then 1 else 0, fun m ↦ isProbDist_ite_eq (fA m).1,
          fun m x hx ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ (fA m).2) hx⟩
      have hbdd : BddAbove (Set.range fun pA :
          {g : Msg → X → ℝ // IsDiscreteMarkovKernel g ∧ IsEncodingSupported enc g} ↦
            classicalCIGSuccess msgPrior N enc pA.1 pB.1) := by
        simpa only [classicalCIGSuccess_eq_ncSingleOnticSuccess] using
          bddAbove_ncSingleOntic_inner hp hN pB.2
      convert le_ciSup hbdd g
  · have hne :
        ¬ Nonempty {g : Msg → X → ℝ // IsDiscreteMarkovKernel g ∧ IsEncodingSupported enc g} :=
      fun h ↦ hneD ((nonempty_encKernel_iff_det enc).mp h)
    rw [ciSup_eq_zero_of_not_nonempty hne, ciSup_eq_zero_of_not_nonempty hneD]

private lemma ont_marginal_dist [Fintype X] [Fintype Λ]
    (op : OperationalPM Msg X (Y ⊕ Msg) X) (ont : OntologicalModel op Λ) (m₀ : Msg) :
    IsProbDist (fun lam : Λ ↦ ∑ x : X, ont.muJoint m₀ lam x) := by
  refine isProbDist_iff.mpr ⟨fun lam ↦ Finset.sum_nonneg fun x _ ↦
    mul_nonneg ((ont.muCond_kernel (m₀, x)).nonneg lam) ((op.sourceProb_dist m₀).nonneg x), ?_⟩
  rw [Finset.sum_comm]
  have h1 : (∑ x : X, ∑ lam : Λ, ont.muJoint m₀ lam x) =
      ∑ x : X, (∑ lam : Λ, ont.muCond m₀ x lam) * op.sourceProb m₀ x :=
    Finset.sum_congr rfl fun x _ ↦ by simp_rw [OntologicalModel.muJoint_def, Finset.sum_mul]
  rw [h1]; simp_rw [fun x ↦ (ont.muCond_kernel (m₀, x)).sum_eq_one, one_mul,
    (op.sourceProb_dist m₀).sum_eq_one]

private lemma ont_cond_alice_valid [Fintype X] [Fintype Λ]
    {enc : Msg → Set X} {aliceProb : Msg → X → ℝ}
    {op : OperationalPM Msg X (Y ⊕ Msg) X} (ont : OntologicalModel op Λ)
    (hsrc_prob : op.sourceProb = aliceProb) (hsupp : IsEncodingSupported enc aliceProb)
    (hPNC : IsPrepNoncontextual ont) (hSrc : ∀ m₁ m₂ : Msg, SourceEquiv op m₁ m₂)
    (m₀ : Msg) {lam : Λ} (hpos : 0 < ∑ x : X, ont.muJoint m₀ lam x) :
    let μA : Msg → X → ℝ := fun m x ↦ ont.muJoint m lam x / ∑ x' : X, ont.muJoint m₀ lam x'
    IsDiscreteMarkovKernel μA ∧ IsEncodingSupported enc μA := by
  refine ⟨fun m ↦ isProbDist_iff.mpr ⟨fun x ↦ div_nonneg (mul_nonneg
    ((ont.muCond_kernel (m, x)).nonneg lam) ((op.sourceProb_dist m).nonneg x)) hpos.le, ?_⟩,
    fun m x hx ↦ ?_⟩
  · rw [← Finset.sum_div, hPNC m m₀ (hSrc m m₀) lam, div_self hpos.ne']
  · simp [OntologicalModel.muJoint_def, hsrc_prob, hsupp m x hx]

private lemma ont_mul_alice_eq_bayes [Fintype X] [Fintype Λ]
    {aliceProb : Msg → X → ℝ} {op : OperationalPM Msg X (Y ⊕ Msg) X}
    (ont : OntologicalModel op Λ) (hsrc_prob : op.sourceProb = aliceProb)
    (hPNC : IsPrepNoncontextual ont) (hSrc : ∀ m₁ m₂ : Msg, SourceEquiv op m₁ m₂)
    (m₀ m : Msg) (x : X) (lam : Λ) :
    let ν := ∑ x' : X, ont.muJoint m₀ lam x'
    aliceProb m x * ont.muCond m x lam = ν * (if 0 < ν then ont.muJoint m lam x / ν else 0) := by
  intro ν; by_cases hpos : 0 < ν
  · simp only [hpos, ↓reduceIte, OntologicalModel.muJoint_def, hsrc_prob]; field_simp [hpos.ne']
  · have hν0 : ν = 0 := le_antisymm (not_lt.mp hpos) ((ont_marginal_dist op ont m₀).nonneg lam)
    have hmarg0 : ∑ x₁ : X, ont.muJoint m lam x₁ = 0 := (hPNC m m₀ (hSrc m m₀) lam).trans hν0
    have hjoint0 : ont.muJoint m lam x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x₁ _ ↦ mul_nonneg
        ((ont.muCond_kernel (m, x₁)).nonneg lam) ((op.sourceProb_dist m).nonneg x₁)).mp
          hmarg0 x (Finset.mem_univ x)
    have hzero : aliceProb m x * ont.muCond m x lam = 0 := by
      simpa [OntologicalModel.muJoint_def, hsrc_prob, mul_comm] using hjoint0
    simp [hν0, hzero]

private lemma sum_pnc_ontic_decomp [Fintype Msg] [Fintype X] [Fintype Λ]
    {msgPrior : Msg → ℝ} {enc : Msg → Set X} {aliceProb : Msg → X → ℝ}
    {op : OperationalPM Msg X (Y ⊕ Msg) X} (ont : OntologicalModel op Λ)
    (hsrc_prob : op.sourceProb = aliceProb) (hsupp : IsEncodingSupported enc aliceProb)
    (hPNC : IsPrepNoncontextual ont) (hSrc : ∀ m₁ m₂ : Msg, SourceEquiv op m₁ m₂)
    (m₀ : Msg) (F : Λ → Msg → X → ℝ) :
    (∑ m : Msg, msgPrior m * ∑ x : X, aliceProb m x * ∑ lam : Λ, F lam m x * ont.muCond m x lam) =
      ∑ lam : Λ, (∑ x' : X, ont.muJoint m₀ lam x') * ∑ m : Msg, msgPrior m *
        ∑ x : X, (enc m).indicator (fun x ↦ F lam m x *
          (if 0 < ∑ x' : X, ont.muJoint m₀ lam x' then
            ont.muJoint m lam x / ∑ x' : X, ont.muJoint m₀ lam x' else 0)) x := by
  classical
  let ν : Λ → ℝ := fun lam ↦ ∑ x' : X, ont.muJoint m₀ lam x'
  let μA : Λ → Msg → X → ℝ := fun lam m x ↦ if 0 < ν lam then ont.muJoint m lam x / ν lam else 0
  have h1 (m : Msg) : ∑ x : X, aliceProb m x * ∑ lam : Λ, F lam m x * ont.muCond m x lam =
      ∑ lam : Λ, ν lam * ∑ x : X, (enc m).indicator (fun x ↦ F lam m x * μA lam m x) x := by
    calc
      _ = ∑ x : X, ∑ lam : Λ, ν lam * (F lam m x * μA lam m x) :=
            Finset.sum_congr rfl fun x _ ↦ by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun lam _ ↦ ?_
              rw [mul_left_comm, ont_mul_alice_eq_bayes ont hsrc_prob hPNC hSrc m₀ m x lam]
              dsimp [ν, μA]; ring
      _ = ∑ lam : Λ, ν lam * ∑ x : X, F lam m x * μA lam m x := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun lam _ ↦ (Finset.mul_sum ..).symm
      _ = _ := Finset.sum_congr rfl fun lam _ ↦ congrArg (ν lam * ·) (symm <|
            sum_ind_eq_of_supp fun x hx ↦ by
              simp [μA, OntologicalModel.muJoint_def, hsrc_prob, hsupp m x hx])
  simp_rw [h1, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun lam _ ↦ by
    simp_rw [mul_left_comm (msgPrior _), ← Finset.mul_sum]; rfl

private lemma sum_pnc_ontic_le [Fintype Msg] [Fintype X] [Fintype Y] [Fintype Λ]
    {msgPrior : Msg → ℝ} {N : X → Y → ℝ} {enc : Msg → Set X} {aliceProb : Msg → X → ℝ}
    {op : OperationalPM Msg X (Y ⊕ Msg) X} (ont : OntologicalModel op Λ)
    (hp : IsProbDist msgPrior) (hN : IsDiscreteMarkovKernel N)
    (hsrc_prob : op.sourceProb = aliceProb) (hsupp : IsEncodingSupported enc aliceProb)
    (hSrc : ∀ m₁ m₂ : Msg, SourceEquiv op m₁ m₂) (hPNC : IsPrepNoncontextual ont)
    (hMNC : IsMeasNoncontextual ont)
    (hMeasSolid : ∀ x' y₁ y₂, 0 < N x' y₁ → 0 < N x' y₂ →
      MeasEquiv op (Sum.inl y₁) x' (Sum.inl y₂) x')
    (hMeasDotted : ∀ x' y m', 0 < N x' y → x' ∈ enc m' →
      MeasEquiv op (Sum.inl y) x' (Sum.inr m') x')
    (hSuppSolid : ∀ y lam x', ¬ (0 < N x' y) → ont.xi (Sum.inl y) lam x' = 0)
    (hSuppDotted : ∀ m' lam x', x' ∉ enc m' → ont.xi (Sum.inr m') lam x' = 0)
    (G : (X → ℝ) → (Msg → X → ℝ) → ℝ) (B : ℝ)
    (hB : ∀ ξ μA, IsHypergraphProbModel (completedScenarioHypergraph N enc) ξ →
      IsDiscreteMarkovKernel μA → IsEncodingSupported enc μA → G ξ μA ≤ B) :
    let m₀ : Msg := hp.nonempty.some
    let ν : Λ → ℝ := fun lam ↦ ∑ x : X, ont.muJoint m₀ lam x
    let μA_lam : Λ → Msg → X → ℝ :=
      fun lam m x ↦ if 0 < ν lam then ont.muJoint m lam x / ν lam else 0
    ∑ lam : Λ, ν lam * G (fun x' ↦ onticVertexResponse hN ont x' lam) (μA_lam lam) ≤ B := by
  intro m₀ ν μA_lam
  have hν : IsProbDist ν := ont_marginal_dist op ont m₀
  have hξ := isHypergraphProbModel_onticVertexResponse hN ont hMNC hMeasSolid hMeasDotted
    hSuppSolid hSuppDotted
  calc
    _ ≤ ∑ lam : Λ, ν lam * B := Finset.sum_le_sum fun lam _ ↦ by
          by_cases hpos : 0 < ν lam
          · have hv := ont_cond_alice_valid ont hsrc_prob hsupp hPNC hSrc m₀ hpos
            have hμ : μA_lam lam = fun m x ↦ ont.muJoint m lam x / ν lam := by
              ext m x; simp [μA_lam, hpos]
            rw [hμ]; exact mul_le_mul_of_nonneg_left (hB _ _ (hξ lam) hv.1 hv.2) (hν.nonneg lam)
          · simp [le_antisymm (not_lt.mp hpos) (hν.nonneg lam)]
    _ = B := by rw [← Finset.sum_mul, hν.sum_eq_one, one_mul]

/-- Joint preparation + measurement noncontextuality bound `S ≤ S_NC^max` (Section 7.2.3,
Eq. (46), `ctxvsccarxivv6.tex:508-526`). -/
theorem pnc_mnc_cig_bound [Fintype Msg] [Fintype X] [Fintype Y] [Fintype Λ]
    {msgPrior : Msg → ℝ} {N : X → Y → ℝ} {enc : Msg → Set X} {aliceProb : Msg → X → ℝ}
    {op : OperationalPM Msg X (Y ⊕ Msg) X} (ont : OntologicalModel op Λ)
    (hp : IsProbDist msgPrior) (hN : IsDiscreteMarkovKernel N)
    (hsrc_prob : op.sourceProb = aliceProb) (hsupp : IsEncodingSupported enc aliceProb)
    (hSrc : ∀ m₁ m₂ : Msg, SourceEquiv op m₁ m₂) (hPNC : IsPrepNoncontextual ont)
    (hMNC : IsMeasNoncontextual ont)
    (hMeasSolid : ∀ x' y₁ y₂, 0 < N x' y₁ → 0 < N x' y₂ →
      MeasEquiv op (Sum.inl y₁) x' (Sum.inl y₂) x')
    (hMeasDotted : ∀ x' y m', 0 < N x' y → x' ∈ enc m' →
      MeasEquiv op (Sum.inl y) x' (Sum.inr m') x')
    (hSuppSolid : ∀ y lam x', ¬ (0 < N x' y) → ont.xi (Sum.inl y) lam x' = 0)
    (hSuppDotted : ∀ m' lam x', x' ∉ enc m' → ont.xi (Sum.inr m') lam x' = 0) :
    guessingSuccess msgPrior N enc aliceProb (bobGuessOfOnt ont) ≤
      ncMaxSuccess msgPrior N enc := by
  classical
  let m₀ : Msg := hp.nonempty.some
  let ν : Λ → ℝ := fun lam ↦ ∑ x : X, ont.muJoint m₀ lam x
  let μA_lam : Λ → Msg → X → ℝ := fun lam m x ↦ if 0 < ν lam then ont.muJoint m lam x / ν lam else 0
  have hq := isCIGKernel_bobGuessOfOnt hN ont hMNC hMeasSolid hMeasDotted hSuppSolid hSuppDotted
  have hdecomp : guessingSuccess msgPrior N enc aliceProb (bobGuessOfOnt ont) =
      ∑ lam : Λ, ν lam * ncSingleOnticSuccess msgPrior N enc
        (fun x' ↦ onticVertexResponse hN ont x' lam) (μA_lam lam) := by
    rw [guessingSuccess_eq_sum_eta msgPrior N enc aliceProb (bobGuessOfOnt ont) _ hq.1]
    have hsw (m : Msg) (x : X) : ∑ x' : X, (enc m).indicator (fun x' ↦
        (∑ lam : Λ, onticVertexResponse hN ont x' lam * ont.muCond m x lam) *
          confusabilityEta N x x') x' = ∑ lam : Λ, (∑ x' : X, (enc m).indicator
        (fun x' ↦ onticVertexResponse hN ont x' lam * confusabilityEta N x x') x') *
        ont.muCond m x lam := by
      calc
        _ = ∑ x' : X, ∑ lam : Λ, (enc m).indicator (fun x' ↦
              onticVertexResponse hN ont x' lam * confusabilityEta N x x' *
                ont.muCond m x lam) x' := Finset.sum_congr rfl fun x' _ ↦ by
              by_cases hx' : x' ∈ enc m <;> [simp only [hx', Set.indicator_of_mem, Finset.sum_mul];
                simp [hx']]
              exact Finset.sum_congr rfl fun lam _ ↦ by ring
        _ = ∑ lam : Λ, ∑ x' : X, (enc m).indicator (fun x' ↦
              onticVertexResponse hN ont x' lam * confusabilityEta N x x' *
                ont.muCond m x lam) x' := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun lam _ ↦ sum_ind_mul_const ..
    simp_rw [hsw]
    rw [sum_pnc_ontic_decomp ont hsrc_prob hsupp hPNC hSrc m₀ (fun lam m x ↦
      ∑ x' : X, (enc m).indicator (fun x' ↦ onticVertexResponse hN ont x' lam *
        confusabilityEta N x x') x')]
    refine Finset.sum_congr rfl fun lam _ ↦ congrArg (ν lam * ·) ?_
    rw [ncSingleOnticSuccess_def]
    exact Finset.sum_congr rfl fun m _ ↦ congrArg (msgPrior m * ·) (sum_ind_congr _ fun x _ ↦ by
      rw [← sum_ind_mul_const]; exact sum_ind_congr _ fun x' _ ↦ by dsimp [μA_lam]; ring)
  rw [hdecomp]
  exact sum_pnc_ontic_le ont hp hN hsrc_prob hsupp hSrc hPNC hMNC hMeasSolid hMeasDotted
    hSuppSolid hSuppDotted (ncSingleOnticSuccess msgPrior N enc) (ncMaxSuccess msgPrior N enc)
    fun _ _ hξ hμA hμsupp ↦ le_ncMaxSuccess hp hN hξ hμA hμsupp

/-- Any pair `(ξ, μA)` with `ξ ∈ IsHypergraphProbModel Γ` and `μA` an encoding-supported Markov
kernel is realized by a single-ontic-state (`Λ = Unit`) PNC + MNC ontological model
(`ctxvsccarxivv6.tex:556`). -/
theorem exists_pnc_mnc_model_realizing [Fintype Msg] [Fintype X] [Fintype Y]
    {msgPrior : Msg → ℝ} {N : X → Y → ℝ} {enc : Msg → Set X}
    (hp : IsProbDist msgPrior)
    {ξ : X → ℝ} (hξ : IsHypergraphProbModel (completedScenarioHypergraph N enc) ξ)
    {μA : Msg → X → ℝ} (hμA : IsDiscreteMarkovKernel μA) (hsupp : IsEncodingSupported enc μA) :
    ∃ (op : OperationalPM Msg X (Y ⊕ Msg) X) (ont : OntologicalModel op Unit),
      op.sourceProb = μA ∧ (∀ m₁ m₂ : Msg, SourceEquiv op m₁ m₂) ∧
      IsPrepNoncontextual ont ∧ IsMeasNoncontextual ont ∧
      (∀ x' y₁ y₂, 0 < N x' y₁ → 0 < N x' y₂ → MeasEquiv op (Sum.inl y₁) x' (Sum.inl y₂) x') ∧
      (∀ x' y m', 0 < N x' y → x' ∈ enc m' → MeasEquiv op (Sum.inl y) x' (Sum.inr m') x') ∧
      (∀ y lam x', ¬ (0 < N x' y) → ont.xi (Sum.inl y) lam x' = 0) ∧
      (∀ m' lam x', x' ∉ enc m' → ont.xi (Sum.inr m') lam x' = 0) ∧
      guessingSuccess msgPrior N enc μA (bobGuessOfOnt ont) =
        ncSingleOnticSuccess msgPrior N enc ξ μA := by
  classical
  let xiFn : (Y ⊕ Msg) → Unit → X → ℝ := fun M _ x' ↦ match M with
    | Sum.inl y => if 0 < N x' y then ξ x' else 0
    | Sum.inr m' => if x' ∈ enc m' then ξ x' else 0
  have hxi_kern : IsDiscreteMarkovKernel (fun Mlam : (Y ⊕ Msg) × Unit ↦ xiFn Mlam.1 Mlam.2) := by
    rintro ⟨M, _⟩
    refine isProbDist_iff.mpr ⟨fun x' ↦ by
      cases M <;> dsimp [xiFn] <;> split_ifs <;> first | exact (hξ.1 x').1 | exact le_rfl, ?_⟩
    cases M with
    | inl y =>
      simpa [xiFn, Set.indicator_apply, mem_inputSupport] using
        hξ.2 (inputSupport N y) (inputSupport_mem_completedScenarioHypergraph N enc y)
    | inr m' =>
      simpa [xiFn, Set.indicator_apply] using
        hξ.2 (enc m') (enc_mem_completedScenarioHypergraph N enc m')
  let op : OperationalPM Msg X (Y ⊕ Msg) X :=
    { joint := fun M m x' x ↦ xiFn M () x' * μA m x, sourceProb := μA, sourceProb_dist := hμA
      joint_nonneg := fun M m x' x ↦ mul_nonneg ((hxi_kern (M, ())).nonneg x') (hμA.nonneg m x)
      sum_joint_left := fun M m x ↦ by
        rw [← Finset.sum_mul, (hxi_kern (M, ())).sum_eq_one, one_mul] }
  let ont : OntologicalModel op Unit :=
    { muCond := fun _ _ _ ↦ 1, muCond_kernel := fun _ ↦ isProbDist_const_one
      xi := xiFn, xi_kernel := hxi_kern, reproduces := fun M m x' x ↦ by simp [op] }
  refine ⟨op, ont, rfl, fun m₁ m₂ M x' ↦ by simp [op, ← Finset.mul_sum, hμA.sum_eq_one],
    fun m₁ m₂ _ _ ↦ by simp [OntologicalModel.muJoint_def, ont, op, hμA.sum_eq_one],
    fun M₁ M₂ x₁' x₂' hmeq _ ↦ ?_, fun _ _ _ h₁ h₂ _ _ ↦ by simp [op, xiFn, h₁, h₂],
    fun _ _ _ h₁ h₂ _ _ ↦ by simp [op, xiFn, h₁, h₂], fun _ _ _ h ↦ by simp [ont, xiFn, h],
    fun _ _ _ h ↦ by simp [ont, xiFn, h], ?_⟩
  · obtain ⟨m₀⟩ := hp.nonempty; obtain ⟨x₀, hx₀⟩ := (hμA m₀).exists_pos
    exact mul_right_cancel₀ hx₀.ne' (hmeq m₀ x₀)
  · have hbg : bobGuessOfOnt ont = fun y _ _ x' ↦ if 0 < N x' y then ξ x' else 0 := by
      ext y m x x'; simp [bobGuessOfOnt, ont, xiFn]
    rw [hbg]; exact guessingSuccess_const_q_eq_ncSingleOntic ξ hsupp

end NoncontextualityAndClassicalCIG

section WeightedMaxPredictability

variable {Msg X Y Λ : Type*}

/-- Weighted max-predictability `β(Γ, {p(m)}_m) = max_{ν ∈ P(Γ)} ∑_m p(m) max_{x ∈ X_m} ν(x)`
(Eqs. (51) & (81), `ctxvsccarxivv6.tex:568,807`). -/
@[expose]
noncomputable def weightedMaxPredictability [Fintype Msg] [Fintype X]
    (msgPrior : Msg → ℝ) (enc : Msg → Set X) (Γ : Hypergraph X) : ℝ :=
  ⨆ ν : {f : X → ℝ // IsHypergraphProbModel Γ f},
    ∑ m : Msg, msgPrior m * ⨆ x : {x : X // x ∈ enc m}, ν.1 x.1

lemma weightedMaxPredictability_def [Fintype Msg] [Fintype X]
    (msgPrior : Msg → ℝ) (enc : Msg → Set X) (Γ : Hypergraph X) :
    weightedMaxPredictability msgPrior enc Γ =
      ⨆ ν : {f : X → ℝ // IsHypergraphProbModel Γ f},
        ∑ m : Msg, msgPrior m * ⨆ x : {x : X // x ∈ enc m}, ν.1 x.1 := rfl

private lemma beta_term_le_one [Fintype Msg] [Fintype X] {msgPrior : Msg → ℝ}
    (hp : IsProbDist msgPrior) (enc : Msg → Set X) {Γ : Hypergraph X} {ν : X → ℝ}
    (hν : IsHypergraphProbModel Γ ν) :
    (∑ m : Msg, msgPrior m * ⨆ x : {x : X // x ∈ enc m}, ν x.1) ≤ 1 := by
  calc
    _ ≤ ∑ m : Msg, msgPrior m * 1 := Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (by
          by_cases hm : Nonempty {x : X // x ∈ enc m}
          · exact ciSup_le fun x ↦ (hν.1 x.1).2
          · rw [ciSup_eq_zero_of_not_nonempty hm]; norm_num) (hp.nonneg m)
    _ = 1 := by simp [hp.sum_eq_one]

private lemma bddAbove_beta [Fintype Msg] [Fintype X] {msgPrior : Msg → ℝ}
    (hp : IsProbDist msgPrior) (enc : Msg → Set X) (Γ : Hypergraph X) :
    BddAbove (Set.range fun ν : {f : X → ℝ // IsHypergraphProbModel Γ f} ↦
      ∑ m : Msg, msgPrior m * ⨆ x : {x : X // x ∈ enc m}, ν.1 x.1) :=
  ⟨1, fun _ ⟨ν, h⟩ ↦ h ▸ beta_term_le_one hp enc ν.2⟩

lemma weightedMaxPredictability_nonneg [Fintype Msg] [Fintype X]
    {msgPrior : Msg → ℝ} (hp : IsProbDist msgPrior) (enc : Msg → Set X) (Γ : Hypergraph X) :
    0 ≤ weightedMaxPredictability msgPrior enc Γ := by
  rw [weightedMaxPredictability_def]
  by_cases hne : Nonempty {f : X → ℝ // IsHypergraphProbModel Γ f}
  · refine le_trans (Finset.sum_nonneg fun m _ ↦ mul_nonneg (hp.nonneg m) ?_)
      (le_ciSup (bddAbove_beta hp enc Γ) hne.some)
    by_cases hm : Nonempty {x : X // x ∈ enc m}
    · let f : {x : X // x ∈ enc m} → ℝ := fun x ↦ hne.some.1 x.1
      exact le_trans (hne.some.2.1 hm.some.1).1 (le_ciSup (Set.finite_range f).bddAbove hm.some)
    · rw [ciSup_eq_zero_of_not_nonempty hm]
  · rw [ciSup_eq_zero_of_not_nonempty hne]

lemma weightedMaxPredictability_le_one [Fintype Msg] [Fintype X]
    {msgPrior : Msg → ℝ} (hp : IsProbDist msgPrior) (enc : Msg → Set X) (Γ : Hypergraph X) :
    weightedMaxPredictability msgPrior enc Γ ≤ 1 := by
  rw [weightedMaxPredictability_def]
  by_cases hne : Nonempty {f : X → ℝ // IsHypergraphProbModel Γ f}
  · exact ciSup_le fun ν ↦ beta_term_le_one hp enc ν.2
  · rw [ciSup_eq_zero_of_not_nonempty hne]; norm_num

/-- Single-ontic-state correlation `Corr(λ)` (Eq. (78), `ctxvsccarxivv6.tex:787`). -/
@[expose]
noncomputable def corrOntic [Fintype Msg] [Fintype X]
    (msgPrior : Msg → ℝ) (enc : Msg → Set X) (ξ : X → ℝ) (μA : Msg → X → ℝ) : ℝ :=
  ∑ m : Msg, msgPrior m * ∑ x : X, (enc m).indicator (fun x ↦ ξ x * μA m x) x

lemma corrOntic_def [Fintype Msg] [Fintype X]
    (msgPrior : Msg → ℝ) (enc : Msg → Set X) (ξ : X → ℝ) (μA : Msg → X → ℝ) :
    corrOntic msgPrior enc ξ μA =
      ∑ m : Msg, msgPrior m * ∑ x : X, (enc m).indicator (fun x ↦ ξ x * μA m x) x := rfl

/-- Pointwise bound `Corr(λ) ≤ β(Γ, {p(m)}_m)` (`ctxvsccarxivv6.tex:802-803`). -/
theorem corrOntic_le_weightedMaxPredictability [Fintype Msg] [Fintype X]
    {msgPrior : Msg → ℝ} {enc : Msg → Set X} {Γ : Hypergraph X} {ξ : X → ℝ} {μA : Msg → X → ℝ}
    (hp : IsProbDist msgPrior) (hξ : IsHypergraphProbModel Γ ξ)
    (hμA : IsDiscreteMarkovKernel μA) (hsupp : IsEncodingSupported enc μA) :
    corrOntic msgPrior enc ξ μA ≤ weightedMaxPredictability msgPrior enc Γ := by
  classical
  rw [corrOntic_def, weightedMaxPredictability_def]
  refine le_trans (Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left ?_ (hp.nonneg m))
    (le_ciSup (bddAbove_beta hp enc Γ) ⟨ξ, hξ⟩)
  let f : {y : X // y ∈ enc m} → ℝ := fun y ↦ ξ y.1
  calc
    _ ≤ ∑ x : X, (enc m).indicator (fun x ↦ (⨆ y : {y : X // y ∈ enc m}, ξ y.1) * μA m x) x :=
          sum_ind_le fun x hx ↦ mul_le_mul_of_nonneg_right
            (le_ciSup (Set.finite_range f).bddAbove ⟨x, hx⟩) (hμA.nonneg m x)
    _ = _ := by rw [sum_ind_const_mul, sum_ind_eq_of_supp (hsupp m), hμA.sum_eq_one m, mul_one]

/-- Noise-robust noncontextuality inequality `Corr ≤ β(Γ, {p(m)}_m)` for every PNC + MNC model
(Eq. (54) / (88), `ctxvsccarxivv6.tex:587,791,841`). -/
theorem corrValue_le_weightedMaxPredictability_of_pnc_mnc
    [Fintype Msg] [Fintype X] [Fintype Y] [Fintype Λ]
    {msgPrior : Msg → ℝ} {N : X → Y → ℝ} {enc : Msg → Set X} {aliceProb : Msg → X → ℝ}
    {op : OperationalPM Msg X (Y ⊕ Msg) X} (ont : OntologicalModel op Λ)
    (hp : IsProbDist msgPrior) (hN : IsDiscreteMarkovKernel N)
    (hsrc_prob : op.sourceProb = aliceProb) (hsupp : IsEncodingSupported enc aliceProb)
    (hSrc : ∀ m₁ m₂ : Msg, SourceEquiv op m₁ m₂) (hPNC : IsPrepNoncontextual ont)
    (hMNC : IsMeasNoncontextual ont)
    (hMeasSolid : ∀ x' y₁ y₂, 0 < N x' y₁ → 0 < N x' y₂ →
      MeasEquiv op (Sum.inl y₁) x' (Sum.inl y₂) x')
    (hMeasDotted : ∀ x' y m', 0 < N x' y → x' ∈ enc m' →
      MeasEquiv op (Sum.inl y) x' (Sum.inr m') x')
    (hSuppSolid : ∀ y lam x', ¬ (0 < N x' y) → ont.xi (Sum.inl y) lam x' = 0)
    (hSuppDotted : ∀ m' lam x', x' ∉ enc m' → ont.xi (Sum.inr m') lam x' = 0) :
    corrValue msgPrior enc aliceProb
        (fun m x x' ↦ ∑ lam : Λ, onticVertexResponse hN ont x' lam * ont.muCond m x lam) ≤
      weightedMaxPredictability msgPrior enc (completedScenarioHypergraph N enc) := by
  classical
  let m₀ : Msg := hp.nonempty.some
  let ν : Λ → ℝ := fun lam ↦ ∑ x : X, ont.muJoint m₀ lam x
  let μA_lam : Λ → Msg → X → ℝ := fun lam m x ↦ if 0 < ν lam then ont.muJoint m lam x / ν lam else 0
  have hcorr_eq : corrValue msgPrior enc aliceProb
      (fun m x x' ↦ ∑ lam : Λ, onticVertexResponse hN ont x' lam * ont.muCond m x lam) =
      ∑ lam : Λ, ν lam * corrOntic msgPrior enc
        (fun x' ↦ onticVertexResponse hN ont x' lam) (μA_lam lam) := by
    rw [corrValue_def]
    have h1 : (∑ m : Msg, msgPrior m * ∑ x : X, (enc m).indicator (fun x ↦ aliceProb m x *
        ∑ lam : Λ, onticVertexResponse hN ont x lam * ont.muCond m x lam) x) =
        ∑ m : Msg, msgPrior m * ∑ x : X, aliceProb m x *
          ∑ lam : Λ, onticVertexResponse hN ont x lam * ont.muCond m x lam :=
      Finset.sum_congr rfl fun m _ ↦ congrArg (msgPrior m * ·)
        (sum_ind_eq_of_supp fun x hx ↦ by simp [hsupp m x hx])
    rw [h1, sum_pnc_ontic_decomp ont hsrc_prob hsupp hPNC hSrc m₀
      (fun lam _ x ↦ onticVertexResponse hN ont x lam)]
    rfl
  rw [hcorr_eq]
  exact sum_pnc_ontic_le ont hp hN hsrc_prob hsupp hSrc hPNC hMNC hMeasSolid hMeasDotted
    hSuppSolid hSuppDotted (corrOntic msgPrior enc)
    (weightedMaxPredictability msgPrior enc (completedScenarioHypergraph N enc))
    fun _ _ hξ hμA hμsupp ↦ corrOntic_le_weightedMaxPredictability hp hξ hμA hμsupp

/-- Pointwise bound `ncSingleOnticSuccess ≤ η_max + (1 - η_max) * Corr(λ)` (Eq. (80),
`ctxvsccarxivv6.tex:795-804`). -/
theorem ncSingleOnticSuccess_le_etaMax_add_corrOntic [Fintype Msg] [Fintype X] [Fintype Y]
    {msgPrior : Msg → ℝ} {N : X → Y → ℝ} {enc : Msg → Set X} {ξ : X → ℝ} {μA : Msg → X → ℝ}
    (hp : IsProbDist msgPrior) (hN : IsDiscreteMarkovKernel N)
    (hξ : IsHypergraphProbModel (completedScenarioHypergraph N enc) ξ)
    (hμA : IsDiscreteMarkovKernel μA) (hsupp : IsEncodingSupported enc μA) :
    ncSingleOnticSuccess msgPrior N enc ξ μA ≤
      etaMax N enc + (1 - etaMax N enc) * corrOntic msgPrior enc ξ μA := by
  let q : Msg → X → X → ℝ := fun _ _ x' ↦ ξ x'
  have hnorm : IsNormalizedOnDotted enc q := ⟨fun _ _ x' ↦ (hξ.1 x').1, fun m _ _ ↦
    hξ.2 (enc m) (enc_mem_completedScenarioHypergraph N enc m)⟩
  have hb := (cig_success_bounds_corr hp hN hμA hsupp (fun _ _ _ _ ↦ rfl) hnorm).2
  have hcorr : corrValue msgPrior enc μA q = corrOntic msgPrior enc ξ μA := by
    rw [corrValue_def, corrOntic_def]
    exact Finset.sum_congr rfl fun m _ ↦ congrArg (msgPrior m * ·)
      (sum_ind_congr _ fun x _ ↦ by dsimp [q]; ring)
  rw [guessingSuccess_const_q_eq_ncSingleOntic ξ hsupp, hcorr] at hb; linarith

/-- Appendix E inequality `S_NC^max ≤ η_max + (1 - η_max) * β(Γ, {p(m)}_m)` (Eq. (50) / (80),
`ctxvsccarxivv6.tex:564,803`). -/
theorem ncMaxSuccess_le_etaMax_add_beta [Fintype Msg] [Fintype X] [Fintype Y]
    {msgPrior : Msg → ℝ} {N : X → Y → ℝ} (enc : Msg → Set X)
    (hp : IsProbDist msgPrior) (hN : IsDiscreteMarkovKernel N) :
    ncMaxSuccess msgPrior N enc ≤ etaMax N enc +
      (1 - etaMax N enc) * weightedMaxPredictability msgPrior enc
        (completedScenarioHypergraph N enc) := by
  have h_eta_nonneg : 0 ≤ etaMax N enc := (etaMin_nonneg hN enc).trans (etaMin_le_etaMax N enc)
  have h_one_sub : 0 ≤ 1 - etaMax N enc := sub_nonneg.mpr (etaMax_le_one hN enc)
  have h_beta_nonneg : 0 ≤ weightedMaxPredictability msgPrior enc
      (completedScenarioHypergraph N enc) := weightedMaxPredictability_nonneg hp enc _
  rw [ncMaxSuccess_def]
  by_cases hξne :
      Nonempty {f : X → ℝ // IsHypergraphProbModel (completedScenarioHypergraph N enc) f}
  · refine ciSup_le fun ξ ↦ ?_
    by_cases hμne :
        Nonempty {g : Msg → X → ℝ // IsDiscreteMarkovKernel g ∧ IsEncodingSupported enc g}
    · refine ciSup_le fun μA ↦ ?_
      exact (ncSingleOnticSuccess_le_etaMax_add_corrOntic hp hN ξ.2 μA.2.1 μA.2.2).trans
        (by have := corrOntic_le_weightedMaxPredictability hp ξ.2 μA.2.1 μA.2.2; gcongr)
    · rw [ciSup_eq_zero_of_not_nonempty hμne]; positivity
  · rw [ciSup_eq_zero_of_not_nonempty hξne]; positivity

/-- Combined Appendix E bound `S ≤ S_NC^max ≤ η_max + (1 - η_max) * β(Γ, {p(m)}_m)`
(`ctxvsccarxivv6.tex:564,811`). -/
theorem pnc_mnc_cig_le_etaMax_add_beta [Fintype Msg] [Fintype X] [Fintype Y] [Fintype Λ]
    {msgPrior : Msg → ℝ} {N : X → Y → ℝ} {enc : Msg → Set X} {aliceProb : Msg → X → ℝ}
    {op : OperationalPM Msg X (Y ⊕ Msg) X} (ont : OntologicalModel op Λ)
    (hp : IsProbDist msgPrior) (hN : IsDiscreteMarkovKernel N)
    (hsrc_prob : op.sourceProb = aliceProb) (hsupp : IsEncodingSupported enc aliceProb)
    (hSrc : ∀ m₁ m₂ : Msg, SourceEquiv op m₁ m₂) (hPNC : IsPrepNoncontextual ont)
    (hMNC : IsMeasNoncontextual ont)
    (hMeasSolid : ∀ x' y₁ y₂, 0 < N x' y₁ → 0 < N x' y₂ →
      MeasEquiv op (Sum.inl y₁) x' (Sum.inl y₂) x')
    (hMeasDotted : ∀ x' y m', 0 < N x' y → x' ∈ enc m' →
      MeasEquiv op (Sum.inl y) x' (Sum.inr m') x')
    (hSuppSolid : ∀ y lam x', ¬ (0 < N x' y) → ont.xi (Sum.inl y) lam x' = 0)
    (hSuppDotted : ∀ m' lam x', x' ∉ enc m' → ont.xi (Sum.inr m') lam x' = 0) :
    guessingSuccess msgPrior N enc aliceProb (bobGuessOfOnt ont) ≤ ncMaxSuccess msgPrior N enc ∧
      ncMaxSuccess msgPrior N enc ≤ etaMax N enc + (1 - etaMax N enc) *
        weightedMaxPredictability msgPrior enc (completedScenarioHypergraph N enc) :=
  ⟨pnc_mnc_cig_bound ont hp hN hsrc_prob hsupp hSrc hPNC hMNC hMeasSolid hMeasDotted
    hSuppSolid hSuppDotted, ncMaxSuccess_le_etaMax_add_beta enc hp hN⟩

/-- Special Case 1 (`η_min = η_max = η`): `S = η + Corr * (1 - η)` (Eq. (52) / (83)–(84),
`ctxvsccarxivv6.tex:575,817-818`). -/
theorem guessingSuccess_eq_eta_add_corr_of_uniform_eta [Fintype Msg] [Fintype X] [Fintype Y]
    {msgPrior : Msg → ℝ} {N : X → Y → ℝ} {enc : Msg → Set X}
    {aliceProb : Msg → X → ℝ} {bobGuess : Y → Msg → X → X → ℝ} {q : Msg → X → X → ℝ} {eta : ℝ}
    (hp : IsProbDist msgPrior) (hN : IsDiscreteMarkovKernel N)
    (hA : IsDiscreteMarkovKernel aliceProb) (hsupp : IsEncodingSupported enc aliceProb)
    (hcig : ∀ y m x x', bobGuess y m x x' = if 0 < N x' y then q m x x' else 0)
    (hnorm : IsNormalizedOnDotted enc q) (hmin : etaMin N enc = eta) (hmax : etaMax N enc = eta) :
    guessingSuccess msgPrior N enc aliceProb bobGuess =
      eta + corrValue msgPrior enc aliceProb q * (1 - eta) := by
  have hb := cig_success_bounds_corr hp hN hA hsupp hcig hnorm
  rw [hmin, hmax] at hb; linarith [hb.1, hb.2]

/-- Special Case 1 (`η_min = η_max = η < 1`): `Corr > β(Γ, p) ↔ S > η + (1 - η) * β(Γ, p)`
(Eq. (53) / (87), `ctxvsccarxivv6.tex:579-582,834-836`). -/
theorem corr_gt_beta_iff_success_gt_of_uniform_eta [Fintype Msg] [Fintype X] [Fintype Y]
    {msgPrior : Msg → ℝ} {N : X → Y → ℝ} {enc : Msg → Set X}
    {aliceProb : Msg → X → ℝ} {bobGuess : Y → Msg → X → X → ℝ} {q : Msg → X → X → ℝ} {eta : ℝ}
    (hp : IsProbDist msgPrior) (hN : IsDiscreteMarkovKernel N)
    (hA : IsDiscreteMarkovKernel aliceProb) (hsupp : IsEncodingSupported enc aliceProb)
    (hcig : ∀ y m x x', bobGuess y m x x' = if 0 < N x' y then q m x x' else 0)
    (hnorm : IsNormalizedOnDotted enc q) (hmin : etaMin N enc = eta) (hmax : etaMax N enc = eta)
    (heta : eta < 1) :
    corrValue msgPrior enc aliceProb q >
        weightedMaxPredictability msgPrior enc (completedScenarioHypergraph N enc) ↔
      guessingSuccess msgPrior N enc aliceProb bobGuess > eta + (1 - eta) *
        weightedMaxPredictability msgPrior enc (completedScenarioHypergraph N enc) := by
  rw [guessingSuccess_eq_eta_add_corr_of_uniform_eta hp hN hA hsupp hcig hnorm hmin hmax]
  have hpos : 0 < 1 - eta := sub_pos.mpr heta
  constructor <;> intro h <;> nlinarith

/-- Special Case 1 (`η_min = η_max = η < 1`): `Corr > β(Γ, p) → S > S_NC^max`
(Eq. (53) / (87), `ctxvsccarxivv6.tex:579-583,834-837`). -/
theorem quantum_advantage_of_corr_gt_beta_of_uniform_eta [Fintype Msg] [Fintype X] [Fintype Y]
    {msgPrior : Msg → ℝ} {N : X → Y → ℝ} {enc : Msg → Set X}
    {aliceProb : Msg → X → ℝ} {bobGuess : Y → Msg → X → X → ℝ} {q : Msg → X → X → ℝ} {eta : ℝ}
    (hp : IsProbDist msgPrior) (hN : IsDiscreteMarkovKernel N)
    (hA : IsDiscreteMarkovKernel aliceProb) (hsupp : IsEncodingSupported enc aliceProb)
    (hcig : ∀ y m x x', bobGuess y m x x' = if 0 < N x' y then q m x x' else 0)
    (hnorm : IsNormalizedOnDotted enc q) (hmin : etaMin N enc = eta) (hmax : etaMax N enc = eta)
    (heta : eta < 1)
    (hviol : corrValue msgPrior enc aliceProb q >
      weightedMaxPredictability msgPrior enc (completedScenarioHypergraph N enc)) :
    guessingSuccess msgPrior N enc aliceProb bobGuess > ncMaxSuccess msgPrior N enc := by
  have hs := (corr_gt_beta_iff_success_gt_of_uniform_eta hp hN hA hsupp hcig hnorm hmin hmax
    heta).mp hviol
  have hnc := ncMaxSuccess_le_etaMax_add_beta enc hp hN
  rw [hmax] at hnc; linarith

/-- Special Case 2 (`S_imperf = 0`): `S = Corr` (`ctxvsccarxivv6.tex:593,845`). -/
theorem guessingSuccess_eq_corr_of_sImperf_eq_zero [Fintype Msg] [Fintype X] [Fintype Y]
    [DecidableEq X] {msgPrior : Msg → ℝ} {N : X → Y → ℝ} {enc : Msg → Set X}
    {aliceProb : Msg → X → ℝ} {bobGuess : Y → Msg → X → X → ℝ} {q : Msg → X → X → ℝ}
    (hN : IsDiscreteMarkovKernel N) (hsupp : IsEncodingSupported enc aliceProb)
    (hcig : ∀ y m x x', bobGuess y m x x' = if 0 < N x' y then q m x x' else 0)
    (himperf : sImperf msgPrior N enc aliceProb q = 0) :
    guessingSuccess msgPrior N enc aliceProb bobGuess = corrValue msgPrior enc aliceProb q := by
  rw [cig_success_eq_add msgPrior hN hsupp hcig, himperf, add_zero]

/-- When `η_max = 0`, `S_NC^max ≤ β(Γ, p)` (`ctxvsccarxivv6.tex:593,845`, repaired). -/
theorem ncMaxSuccess_le_beta_of_etaMax_eq_zero [Fintype Msg] [Fintype X] [Fintype Y]
    {msgPrior : Msg → ℝ} {N : X → Y → ℝ} (enc : Msg → Set X)
    (hp : IsProbDist msgPrior) (hN : IsDiscreteMarkovKernel N) (hmax : etaMax N enc = 0) :
    ncMaxSuccess msgPrior N enc ≤
      weightedMaxPredictability msgPrior enc (completedScenarioHypergraph N enc) := by
  have hnc := ncMaxSuccess_le_etaMax_add_beta enc hp hN
  rw [hmax, zero_add, sub_zero, one_mul] at hnc; exact hnc

/-- Repaired Special Case 2 (`S_imperf = 0` and `S_NC^max ≤ β(Γ, p)`): violation of
`Corr ≤ β(Γ, p)` implies `S > S_NC^max` (`ctxvsccarxivv6.tex:593,845`). -/
theorem quantum_advantage_of_sImperf_eq_zero [Fintype Msg] [Fintype X] [Fintype Y] [DecidableEq X]
    {msgPrior : Msg → ℝ} {N : X → Y → ℝ} {enc : Msg → Set X}
    {aliceProb : Msg → X → ℝ} {bobGuess : Y → Msg → X → X → ℝ} {q : Msg → X → X → ℝ}
    (hN : IsDiscreteMarkovKernel N) (hsupp : IsEncodingSupported enc aliceProb)
    (hcig : ∀ y m x x', bobGuess y m x x' = if 0 < N x' y then q m x x' else 0)
    (himperf : sImperf msgPrior N enc aliceProb q = 0)
    (hnc : ncMaxSuccess msgPrior N enc ≤
      weightedMaxPredictability msgPrior enc (completedScenarioHypergraph N enc))
    (hviol : corrValue msgPrior enc aliceProb q >
      weightedMaxPredictability msgPrior enc (completedScenarioHypergraph N enc)) :
    guessingSuccess msgPrior N enc aliceProb bobGuess > ncMaxSuccess msgPrior N enc := by
  rw [guessingSuccess_eq_corr_of_sImperf_eq_zero hN hsupp hcig himperf]; linarith

/-- Repaired Special Case 2 (`S_imperf = 0` and `η_max = 0`): violation of `Corr ≤ β(Γ, p)`
implies `S > S_NC^max` (`ctxvsccarxivv6.tex:593,845`). -/
theorem quantum_advantage_of_sImperf_eq_zero_of_etaMax_eq_zero
    [Fintype Msg] [Fintype X] [Fintype Y] [DecidableEq X]
    {msgPrior : Msg → ℝ} {N : X → Y → ℝ} {enc : Msg → Set X}
    {aliceProb : Msg → X → ℝ} {bobGuess : Y → Msg → X → X → ℝ} {q : Msg → X → X → ℝ}
    (hp : IsProbDist msgPrior) (hN : IsDiscreteMarkovKernel N)
    (hsupp : IsEncodingSupported enc aliceProb)
    (hcig : ∀ y m x x', bobGuess y m x x' = if 0 < N x' y then q m x x' else 0)
    (himperf : sImperf msgPrior N enc aliceProb q = 0) (hmax : etaMax N enc = 0)
    (hviol : corrValue msgPrior enc aliceProb q >
      weightedMaxPredictability msgPrior enc (completedScenarioHypergraph N enc)) :
    guessingSuccess msgPrior N enc aliceProb bobGuess > ncMaxSuccess msgPrior N enc :=
  quantum_advantage_of_sImperf_eq_zero hN hsupp hcig himperf
    (ncMaxSuccess_le_beta_of_etaMax_eq_zero enc hp hN hmax) hviol

end WeightedMaxPredictability

end Papers.arxiv_2006_00469
