module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. N. Trahtman, "Reducing the time
   complexity of testing for local threshold testability", arXiv:2011.06262,
   https://arxiv.org/abs/2011.06262. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_06262.BeauquierPin
public import Papers.arxiv_2011_06262.GraphLemmas
public import CslibFrontier.Algorithms.Lean.DFS.SCC

/-!
# Theorem 14 (Main Graph Characterization) and Verified SCC Decision Procedure

Formalizes **Theorem 14** (`main.tex:509-675`) of A. N. Trahtman, *Reducing the time complexity of
testing for local threshold testability* (`arXiv:2011.06262`), together with:

* The exact four graph conditions (`Condition1`–`Condition4`, `SatisfiesTrahtmanConditions`) on `Γ`
  and `Γ²` for complete and sink-completed DFAs;
* `theorem14_transition`: exact equivalence between `SatisfiesTrahtmanConditions A` and
  `IsAperiodicSemigroup (TransitionSemigroup A) ∧ SatisfiesBPIdentity (TransitionSemigroup A)` for
  any finite DFA;
* `theorem14_of_minimal` and `theorem14_of_isMinimalAutomaton`: exact equivalence with
  `IsLocallyThresholdTestableDA A` for minimal finite DFAs (matching `Cslib`'s
  `DA.FinAcc.IsMinimalAutomaton`);
* `theorem14_sufficient` and `theorem14_sinkCompletion`: sufficiency on arbitrary finite DFAs and
  the sink-completed partial-DFA formulation from Theorem 14;
* Direct `IsLocallyThresholdTestableDA` corollaries of Lemmas 2, 4, 5, 6, 7, 12, and 15 for minimal
  DFAs;
* `decideTrahtmanConditions`: a computable decision procedure for Conditions 1–4 built directly on
  `CslibFrontier.Algorithms.Lean.DFS.SCC` (`sccs`, `indexComponents`) and `DFS.Basic` (`dfs`),
  proved sound and complete (`decideTrahtmanConditions_eq_true_iff`).

Note: Corollary `\label{l6}` (`main.tex:755-763`) and the Section 4 Step 4b shortcut depending on
it are false and refuted in `Refutations.lean`. Theorem 14 and all lemmas in this module are
independent of Corollary `\label{l6}` and hold unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2011_06262

open Cslib Cslib.Automata Cslib.Automata.DA

/-! ### The four graph conditions of Theorem 14 -/

section Theorem14Defs

/-- **Condition 1 of Theorem 14** (`main.tex:514-515`):
For every cycle state `(p, q)` of `Γ²`, `p ∼ q` implies `p = q`. -/
@[expose] def Condition1 {σ α : Type*} (A : DA.FinAcc σ α) : Prop :=
  ∀ p q : σ, IsCycleState₂ A (p, q) → SameSCC A p q → p = q

/-- **Condition 2 of Theorem 14** (`main.tex:517-525`):
For all states `p, q, t, s` of `Γ`, if `(p, s)` is a cycle state, `(p, s) ⪰ (q, t)`, and there
exists `r` with `p ⪰ r ⪰ s` and `(r, t)` a cycle state, then `q ⪰ t`. -/
@[expose] def Condition2 {σ α : Type*} (A : DA.FinAcc σ α) : Prop :=
  ∀ p q t s r : σ,
    IsCycleState₂ A (p, s) →
    Reaches₂ A (p, s) (q, t) →
    Reaches A p r → Reaches A r s →
    IsCycleState₂ A (r, t) →
    Reaches A q t

/-- **Condition 3 of Theorem 14** (`main.tex:527-528`):
For all states `p, q, r`, `SCC(p, q, r)` is well-defined. -/
@[expose] def Condition3 {σ α : Type*} (A : DA.FinAcc σ α) : Prop :=
  ∀ p q r : σ, SCCWellDefinedAt A p q r

/-- **Condition 4 of Theorem 14** (`main.tex:530-539`):
For all states `p, q, r, q₁, r₁` such that `(p, q₁)`, `(q, r)`, and `(p, r₁)` are cycle states of
`Γ²`, `p ⪰ q`, `p ⪰ r`, and `(q, r) ⪰ (q₁, r₁)`, we have `SCC(p, q, r₁) = SCC(p, r, q₁)`. -/
@[expose] def Condition4 {σ α : Type*} (A : DA.FinAcc σ α) : Prop :=
  ∀ p q r q₁ r₁ : σ,
    IsCycleState₂ A (p, q₁) →
    IsCycleState₂ A (q, r) →
    Reaches A p q →
    Reaches A p r →
    IsCycleState₂ A (p, r₁) →
    Reaches₂ A (q, r) (q₁, r₁) →
    sccOf A p q r₁ = sccOf A p r q₁

/-- Conjunction of Conditions 1–4 of Theorem 14 (`main.tex:509-541`). -/
@[expose] def SatisfiesTrahtmanConditions {σ α : Type*} (A : DA.FinAcc σ α) : Prop :=
  Condition1 A ∧ Condition2 A ∧ Condition3 A ∧ Condition4 A

end Theorem14Defs

/-! ### Proof of Theorem 14 -/

section Theorem14Proof

variable {σ α : Type*} [Finite σ]

/-- **Theorem 14 (transition-semigroup equivalence)** (`main.tex:509-675`):
For any finite DFA `A`, its transition semigroup is aperiodic and satisfies the Beauquier–Pin
identity if and only if `A` satisfies Conditions 1–4 of Theorem 14. -/
theorem theorem14_transition (A : DA.FinAcc σ α) :
    (IsAperiodicSemigroup (TransitionSemigroup A) ∧
      SatisfiesBPIdentity (TransitionSemigroup A)) ↔
    SatisfiesTrahtmanConditions A := by
  constructor
  · rintro ⟨hap, hbp⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- Condition 1 (Lemma 2)
      intro p q hcyc hsim
      exact lemma2_cycle_sameSCC_eq hap hbp hcyc hsim
    · -- Condition 2 (Lemma 5)
      intro p q t s r hcyc_ps hreach hpr hrs hcyc_rt
      exact lemma5_cycle_reaches_target hbp hcyc_ps hcyc_rt hreach hpr hrs
    · -- Condition 3 (Lemma 6)
      intro p q r
      exact lemma6_sccWellDefinedAt hbp p q r
    · -- Condition 4 (Lemma 12 + BP identity)
      intro p q r q₁ r₁ hcyc_pq₁ hcyc_qr hpq hpr hcyc_pr₁ hreach
      obtain ⟨e, he, hpe, hq₁e⟩ := exists_idempotent_fix_cycle₂ hcyc_pq₁
      obtain ⟨f, hf, hqf, hrf⟩ := exists_idempotent_fix_cycle₂ hcyc_qr
      obtain ⟨b, hpb⟩ := exists_semigroup_reaches_of_fix hpe hpq
      obtain ⟨a, hpa⟩ := exists_semigroup_reaches_of_fix hpe hpr
      obtain ⟨u, hqu, hru⟩ := exists_semigroup_reaches₂_of_fix hqf hrf hreach
      have hrr₁ : Reaches A r r₁ := reaches₂_snd hreach
      have hqq₁ : Reaches A q q₁ := reaches₂_fst hreach
      have hl12 : sccOf A p q (transitionAct A r₁ e) = sccOf A p q r₁ :=
        lemma12_scc_idempotent_eq hap hbp hpq hpr he hpe hcyc_qr hcyc_pr₁ hrr₁
      let t₁ := transitionAct A r₁ (e * b * f)
      let t := transitionAct A q₁ (a * f)
      have ht_eq : t₁ = t := by
        calc
          t₁ = transitionAct A p (e * a * f * u * e * b * f) := by
            simp only [t₁, transitionAct_mul, hpe, hpa, hrf, hru]
          _ = transitionAct A p (e * b * f * u * e * a * f) := by rw [hbp e f a u b he hf]
          _ = t := by
            simp only [t, transitionAct_mul, hpe, hpb, hqf, hqu, hq₁e]
      -- `t₁ ∈ targetSetT A p q (r₁ e)`
      have hcyc_pr₁e : IsCycleState₂ A (p, transitionAct A r₁ e) :=
        isCycleState₂_of_transitionAct_fix hpe (by rw [← transitionAct_mul, he.eq])
      have hrr₁e : Reaches A r (transitionAct A r₁ e) :=
        reaches_trans hrr₁ (reaches_of_transitionAct A r₁ e)
      have hw₁ : HasWitnessR A p q (transitionAct A r₁ e) :=
        ⟨hcyc_pr₁e, hpq, r, hcyc_qr, hpr, hrr₁e⟩
      have hreach₁ : Reaches₂ A (p, transitionAct A r₁ e) (q, t₁) := by
        have hpbf : transitionAct A p (b * f) = q := by rw [transitionAct_mul, hpb, hqf]
        have hr₁ebf : transitionAct A (transitionAct A r₁ e) (b * f) = t₁ := by
          simp only [t₁, transitionAct_mul]
        simpa only [hpbf, hr₁ebf] using reaches₂_of_transitionAct A p (transitionAct A r₁ e) (b * f)
      have ht₁f : transitionAct A t₁ f = t₁ := by
        simp only [t₁, ← transitionAct_mul, mul_assoc, hf.eq]
      have hcyc_rt₁ : IsCycleState₂ A (r, t₁) := isCycleState₂_of_transitionAct_fix hrf ht₁f
      have hcyc_qt₁ : IsCycleState₂ A (q, t₁) := isCycleState₂_of_transitionAct_fix hqf ht₁f
      have hqt₁ : Reaches A q t₁ :=
        lemma5_cycle_reaches_target hbp hcyc_pr₁e hcyc_rt₁ hreach₁ hpr hrr₁e
      have ht₁_mem : t₁ ∈ targetSetT A p q (transitionAct A r₁ e) := ⟨hreach₁, hqt₁, hcyc_qt₁⟩
      -- `t ∈ targetSetT A p r q₁`
      have hcyc_rq : IsCycleState₂ A (r, q) := isCycleState₂_of_transitionAct_fix hrf hqf
      have hw₂ : HasWitnessR A p r q₁ := ⟨hcyc_pq₁, hpr, q, hcyc_rq, hpq, hqq₁⟩
      have hreach₂ : Reaches₂ A (p, q₁) (r, t) := by
        have hpaf : transitionAct A p (a * f) = r := by rw [transitionAct_mul, hpa, hrf]
        simpa only [hpaf] using reaches₂_of_transitionAct A p q₁ (a * f)
      have htf : transitionAct A t f = t := by
        simp only [t, ← transitionAct_mul, mul_assoc, hf.eq]
      have hcyc_qt : IsCycleState₂ A (q, t) := isCycleState₂_of_transitionAct_fix hqf htf
      have hcyc_rt : IsCycleState₂ A (r, t) := isCycleState₂_of_transitionAct_fix hrf htf
      have hrt : Reaches A r t :=
        lemma5_cycle_reaches_target hbp hcyc_pq₁ hcyc_qt hreach₂ hpq hqq₁
      have ht_mem : t ∈ targetSetT A p r q₁ := ⟨hreach₂, hrt, hcyc_rt⟩
      rw [← hl12]
      have ht₁_mem₂ : t₁ ∈ targetSetT A p r q₁ := ht_eq ▸ ht_mem
      exact sccOf_eq_of_mem_both (lemma6_sccWellDefinedAt hbp p q (transitionAct A r₁ e))
        (lemma6_sccWellDefinedAt hbp p r q₁) hw₁ hw₂ ht₁_mem ht₁_mem₂
  · rintro ⟨h1, h2, h3, h4⟩
    constructor
    · -- Aperiodicity from Condition 1
      intro s
      obtain ⟨i, j, hne, hij⟩ := Finite.exists_ne_map_eq_of_infinite (powSucc s)
      wlog hlt : i < j generalizing i j
      · exact this j i hne.symm hij.symm (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) hne.symm)
      set d := j - i
      have hd : 0 < d := Nat.sub_pos_of_lt hlt
      have hij' : powSucc s (i + d) = powSucc s i := by
        rw [Nat.add_sub_cancel' hlt.le]; exact hij.symm
      refine ⟨i, ?_⟩
      apply transitionSemigroup_ext
      intro v
      set x := transitionAct A v (powSucc s i)
      set y := transitionAct A v (powSucc s (i + 1))
      by_cases hd1 : d = 1
      · simp only [x, y, ← hd1]
        exact congrArg (transitionAct A v) hij'
      · have hd2 : 2 ≤ d := by omega
        have hxy : Reaches A x y := by
          have : y = transitionAct A x s := by simp only [x, y, powSucc_succ, transitionAct_mul]
          rw [this]; exact reaches_of_transitionAct A x s
        have hyx : Reaches A y x := by
          have heq : powSucc s i = powSucc s (i + 1) * powSucc s (d - 2) := by
            rw [← powSucc_add, show i + 1 + (d - 2) + 1 = i + d by omega, hij']
          have : x = transitionAct A y (powSucc s (d - 2)) := by
            simp only [x, y, ← transitionAct_mul, ← heq]
          rw [this]; exact reaches_of_transitionAct A y _
        have hsim : SameSCC A x y := ⟨hxy, hyx⟩
        have hfix_x : transitionAct A x (powSucc s (d - 1)) = x := by
          simp only [x, ← transitionAct_mul, ← powSucc_add,
            show i + (d - 1) + 1 = i + d by omega, hij']
        have hfix_y : transitionAct A y (powSucc s (d - 1)) = y := by
          have heq : powSucc s (i + 1) * powSucc s (d - 1) = powSucc s (i + 1) := by
            rw [← powSucc_add, show i + 1 + (d - 1) + 1 = i + d + 1 by omega,
              powSucc_succ, hij', ← powSucc_succ]
          simp only [y, ← transitionAct_mul, heq]
        have hcyc : IsCycleState₂ A (x, y) := isCycleState₂_of_transitionAct_fix hfix_x hfix_y
        exact (h1 x y hcyc hsim).symm
    · -- Beauquier–Pin identity from Conditions 1–4
      intro e f a u b he hf
      apply transitionSemigroup_ext
      intro v
      set p := transitionAct A v e
      set q := transitionAct A v (e * b * f)
      set q₁ := transitionAct A v (e * b * f * u * e)
      set t := transitionAct A v (e * b * f * u * e * a * f)
      set r := transitionAct A v (e * a * f)
      set r₁ := transitionAct A v (e * a * f * u * e)
      set t₁ := transitionAct A v (e * a * f * u * e * b * f)
      have hpe : transitionAct A p e = p := by simp only [p, ← transitionAct_mul, he.eq]
      have hq₁e : transitionAct A q₁ e = q₁ := by
        simp only [q₁, ← transitionAct_mul, mul_assoc, he.eq]
      have hr₁e : transitionAct A r₁ e = r₁ := by
        simp only [r₁, ← transitionAct_mul, mul_assoc, he.eq]
      have hqf : transitionAct A q f = q := by
        simp only [q, ← transitionAct_mul, mul_assoc, hf.eq]
      have hrf : transitionAct A r f = r := by
        simp only [r, ← transitionAct_mul, mul_assoc, hf.eq]
      have htf : transitionAct A t f = t := by
        simp only [t, ← transitionAct_mul, mul_assoc, hf.eq]
      have ht₁f : transitionAct A t₁ f = t₁ := by
        simp only [t₁, ← transitionAct_mul, mul_assoc, hf.eq]
      have hcyc_pr₁ : IsCycleState₂ A (p, r₁) := isCycleState₂_of_transitionAct_fix hpe hr₁e
      have hcyc_pq₁ : IsCycleState₂ A (p, q₁) := isCycleState₂_of_transitionAct_fix hpe hq₁e
      have hcyc_qr : IsCycleState₂ A (q, r) := isCycleState₂_of_transitionAct_fix hqf hrf
      have hcyc_rq : IsCycleState₂ A (r, q) := isCycleState₂_of_transitionAct_fix hrf hqf
      have hcyc_qt₁ : IsCycleState₂ A (q, t₁) := isCycleState₂_of_transitionAct_fix hqf ht₁f
      have hcyc_rt₁ : IsCycleState₂ A (r, t₁) := isCycleState₂_of_transitionAct_fix hrf ht₁f
      have hcyc_qt : IsCycleState₂ A (q, t) := isCycleState₂_of_transitionAct_fix hqf htf
      have hcyc_rt : IsCycleState₂ A (r, t) := isCycleState₂_of_transitionAct_fix hrf htf
      have hpq : Reaches A p q := by
        have : q = transitionAct A p (b * f) := by simp only [p, q, transitionAct_mul]
        rw [this]; exact reaches_of_transitionAct A p _
      have hpr : Reaches A p r := by
        have : r = transitionAct A p (a * f) := by simp only [p, r, transitionAct_mul]
        rw [this]; exact reaches_of_transitionAct A p _
      have hqq₁ : Reaches A q q₁ := by
        have : q₁ = transitionAct A q (u * e) := by simp only [q, q₁, transitionAct_mul]
        rw [this]; exact reaches_of_transitionAct A q _
      have hrr₁ : Reaches A r r₁ := by
        have : r₁ = transitionAct A r (u * e) := by simp only [r, r₁, transitionAct_mul]
        rw [this]; exact reaches_of_transitionAct A r _
      have hqr_q₁r₁ : Reaches₂ A (q, r) (q₁, r₁) := by
        have hq' : transitionAct A q (u * e) = q₁ := by simp only [q, q₁, transitionAct_mul]
        have hr' : transitionAct A r (u * e) = r₁ := by simp only [r, r₁, transitionAct_mul]
        simpa only [hq', hr'] using reaches₂_of_transitionAct A q r (u * e)
      have hpr₁_qt₁ : Reaches₂ A (p, r₁) (q, t₁) := by
        have hp' : transitionAct A p (b * f) = q := by simp only [p, q, transitionAct_mul]
        have hr' : transitionAct A r₁ (b * f) = t₁ := by simp only [r₁, t₁, transitionAct_mul]
        simpa only [hp', hr'] using reaches₂_of_transitionAct A p r₁ (b * f)
      have hpq₁_rt : Reaches₂ A (p, q₁) (r, t) := by
        have hp' : transitionAct A p (a * f) = r := by simp only [p, r, transitionAct_mul]
        have hq' : transitionAct A q₁ (a * f) = t := by simp only [q₁, t, transitionAct_mul]
        simpa only [hp', hq'] using reaches₂_of_transitionAct A p q₁ (a * f)
      -- Apply Condition 2 to deduce `q ⪰ t₁` and `r ⪰ t`
      have hqt₁ : Reaches A q t₁ := h2 p q t₁ r₁ r hcyc_pr₁ hpr₁_qt₁ hpr hrr₁ hcyc_rt₁
      have hrt : Reaches A r t := h2 p r t q₁ q hcyc_pq₁ hpq₁_rt hpq hqq₁ hcyc_qt
      have hw₁ : HasWitnessR A p q r₁ := ⟨hcyc_pr₁, hpq, r, hcyc_qr, hpr, hrr₁⟩
      have hw₂ : HasWitnessR A p r q₁ := ⟨hcyc_pq₁, hpr, q, hcyc_rq, hpq, hqq₁⟩
      have ht₁_mem : t₁ ∈ targetSetT A p q r₁ := ⟨hpr₁_qt₁, hqt₁, hcyc_qt₁⟩
      have ht_mem : t ∈ targetSetT A p r q₁ := ⟨hpq₁_rt, hrt, hcyc_rt⟩
      -- Apply Condition 4 and Condition 3 to conclude `t₁ ∼ t`
      have hscc_eq : sccOf A p q r₁ = sccOf A p r q₁ :=
        h4 p q r q₁ r₁ hcyc_pq₁ hcyc_qr hpq hpr hcyc_pr₁ hqr_q₁r₁
      have ht_in_1 : t ∈ sccOf A p q r₁ := by
        rw [hscc_eq]; exact mem_sccOf_of_mem_targetSetT hw₂ ht_mem
      rw [sccOf_eq_scc_of_wellDefined (h3 p q r₁) hw₁ ht₁_mem] at ht_in_1
      -- Apply Condition 1 to `(t₁, t)` (fixed by `f`)
      exact h1 t₁ t (isCycleState₂_of_transitionAct_fix ht₁f htf) ht_in_1

/-- **Theorem 14 (minimal DFA characterization)** (`main.tex:509-541`):
A finite minimal DFA `A` is locally threshold testable if and only if it satisfies
Conditions 1–4. -/
theorem theorem14_of_minimal (A : DA.FinAcc σ α) (hmin : IsMinimal A) :
    IsLocallyThresholdTestableDA A ↔ SatisfiesTrahtmanConditions A :=
  (isLocallyThresholdTestableDA_iff_transition_of_minimal A hmin).trans (theorem14_transition A)

/-- **Theorem 14 (sufficiency for arbitrary finite DFAs)**:
Conditions 1–4 are always sufficient for a finite DFA (not necessarily minimal) to accept a
locally threshold testable language. -/
theorem theorem14_sufficient (A : DA.FinAcc σ α) (h : SatisfiesTrahtmanConditions A) :
    IsLocallyThresholdTestableDA A := by
  obtain ⟨hap, hbp⟩ := (theorem14_transition A).mpr h
  exact isLocallyThresholdTestableDA_of_transition A hap hbp

/-- **Theorem 14 (sink-completed partial DFA)** (`main.tex:510-511`):
If a finite partial DFA `P` has minimal sink completion `completeWithSink P`, then its language is
locally threshold testable if and only if `completeWithSink P` satisfies Conditions 1–4. -/
theorem theorem14_sinkCompletion (P : PartialDA σ α)
    (hmin : IsMinimal (completeWithSink P)) :
    IsLocallyThresholdTestable (PartialDA.language P) ↔
    SatisfiesTrahtmanConditions (completeWithSink P) := by
  rw [← completeWithSink_language P]
  exact theorem14_of_minimal (completeWithSink P) hmin

end Theorem14Proof

/-- **Theorem 14** phrased directly in terms of Cslib's `DA.FinAcc.IsMinimalAutomaton`. -/
theorem theorem14_of_isMinimalAutomaton {σ α : Type} [Finite σ] (A : DA.FinAcc σ α)
    (hmin : A.IsMinimalAutomaton (Acceptor.language A)) :
    IsLocallyThresholdTestableDA A ↔ SatisfiesTrahtmanConditions A :=
  theorem14_of_minimal A ((isMinimal_iff_cslib A).mpr hmin)

/-! ### Minimal-DFA corollaries of Lemmas 2, 4, 5, 6, 7, 12, and 15 -/

section MinimalCorollaries

variable {σ α : Type*} [Finite σ] {A : DA.FinAcc σ α}

theorem lemma2_of_ltt_minimal (hmin : IsMinimal A) (hltt : IsLocallyThresholdTestableDA A)
    {p q : σ} (hcyc : IsCycleState₂ A (p, q)) (hsim : SameSCC A p q) : p = q := by
  obtain ⟨hap, hbp⟩ := (isLocallyThresholdTestableDA_iff_transition_of_minimal A hmin).mp hltt
  exact lemma2_cycle_sameSCC_eq hap hbp hcyc hsim

theorem lemma4_of_ltt_minimal (hmin : IsMinimal A) (hltt : IsLocallyThresholdTestableDA A)
    {p q r : σ} (hcyc₁ : IsCycleState₂ A (p, q)) (hcyc₂ : IsCycleState₂ A (p, r))
    (hreach : Reaches₂ A (p, q) (p, r)) (hpq : Reaches A p q) : SameSCC A q r := by
  obtain ⟨_, hbp⟩ := (isLocallyThresholdTestableDA_iff_transition_of_minimal A hmin).mp hltt
  exact lemma4_cycle_reaches_sameSCC hbp hcyc₁ hcyc₂ hreach hpq

theorem lemma5_of_ltt_minimal (hmin : IsMinimal A) (hltt : IsLocallyThresholdTestableDA A)
    {p q r s t : σ} (hcyc_ps : IsCycleState₂ A (p, s)) (hcyc_rt : IsCycleState₂ A (r, t))
    (hreach : Reaches₂ A (p, s) (q, t)) (hpr : Reaches A p r) (hrs : Reaches A r s) :
    Reaches A q t := by
  obtain ⟨_, hbp⟩ := (isLocallyThresholdTestableDA_iff_transition_of_minimal A hmin).mp hltt
  exact lemma5_cycle_reaches_target hbp hcyc_ps hcyc_rt hreach hpr hrs

theorem lemma6_of_ltt_minimal (hmin : IsMinimal A) (hltt : IsLocallyThresholdTestableDA A)
    (p q s : σ) : SCCWellDefinedAt A p q s := by
  obtain ⟨_, hbp⟩ := (isLocallyThresholdTestableDA_iff_transition_of_minimal A hmin).mp hltt
  exact lemma6_sccWellDefinedAt hbp p q s

theorem lemma7_of_ltt_minimal (hmin : IsMinimal A) (hltt : IsLocallyThresholdTestableDA A)
    {p q r r₁ r₂ t₁ t₂ : σ}
    (hcyc₁ : IsCycleState₂ A (p, r₁)) (hcyc₂ : IsCycleState₂ A (p, r₂))
    (hsim : SameSCC A r₁ r₂)
    (hreach₁ : Reaches₂ A (p, r₁) (q, t₁)) (hreach₂ : Reaches₂ A (p, r₂) (q, t₂))
    (hcyc_qt₁ : IsCycleState₂ A (q, t₁)) (hcyc_qt₂ : IsCycleState₂ A (q, t₂))
    (hqt₁ : Reaches A q t₁) (hqt₂ : Reaches A q t₂)
    (hcyc_qr : IsCycleState₂ A (q, r))
    (hpr : Reaches A p r) (hrr₁ : Reaches A r r₁) (hrr₂ : Reaches A r r₂) :
    SameSCC A t₁ t₂ ∧ sccOf A p q r₁ = sccOf A p q r₂ := by
  obtain ⟨hap, hbp⟩ := (isLocallyThresholdTestableDA_iff_transition_of_minimal A hmin).mp hltt
  exact lemma7_repaired hap hbp hcyc₁ hcyc₂ hsim hreach₁ hreach₂ hcyc_qt₁ hcyc_qt₂ hqt₁ hqt₂
    hcyc_qr hpr hrr₁ hrr₂

theorem lemma12_of_ltt_minimal (hmin : IsMinimal A) (hltt : IsLocallyThresholdTestableDA A)
    {p q r r₁ : σ} {e : TransitionSemigroup A}
    (hpq : Reaches A p q) (hpr : Reaches A p r)
    (he : IsIdempotentElem e) (hpe : transitionAct A p e = p)
    (hcyc_qr : IsCycleState₂ A (q, r))
    (hcyc_pr₁ : IsCycleState₂ A (p, r₁)) (hrr₁ : Reaches A r r₁) :
    sccOf A p q (transitionAct A r₁ e) = sccOf A p q r₁ := by
  obtain ⟨hap, hbp⟩ := (isLocallyThresholdTestableDA_iff_transition_of_minimal A hmin).mp hltt
  exact lemma12_scc_idempotent_eq hap hbp hpq hpr he hpe hcyc_qr hcyc_pr₁ hrr₁

theorem lemma15_of_ltt_minimal (hmin : IsMinimal A) (hltt : IsLocallyThresholdTestableDA A)
    {p q r r₁ r₂ : σ} (hcyc_qr : IsCycleState₂ A (q, r))
    (hp : p ∈ setP A q r) (hrho : rhoRel A p q r r₁ r₂) :
    sccOf A p q r₁ = sccOf A p q r₂ := by
  obtain ⟨hap, hbp⟩ := (isLocallyThresholdTestableDA_iff_transition_of_minimal A hmin).mp hltt
  exact lemma15_rho_scc_eq hap hbp hcyc_qr hp hrho

end MinimalCorollaries

/-! ### Verified computable decision procedure using `CslibFrontier.Algorithms.Lean.DFS.SCC` -/

section DecisionProcedure

open Cslib.Algorithms.Lean.DFS

/-- Adjacency list of the state transition graph `Γ` of `A` for an explicit letter list. -/
@[expose] def dfaAdj {σ α : Type*} (A : DA.FinAcc σ α) (letters : List α) (p : σ) : List σ :=
  letters.map (A.tr p)

/-- Adjacency list of the direct product graph `Γ²` of `A` for an explicit letter list. -/
@[expose] def dfaProdAdj {σ α : Type*} (A : DA.FinAcc σ α) (letters : List α) (pq : σ × σ) :
    List (σ × σ) :=
  letters.map fun a => (A.tr pq.1 a, A.tr pq.2 a)

/-- Computable reachability check on `Γ` via `Cslib.Algorithms.Lean.DFS.dfs`. -/
@[expose] def checkReaches {σ α : Type*} [DecidableEq σ] (A : DA.FinAcc σ α)
    (states : List σ) (letters : List α) (p q : σ) : Bool :=
  decide (q ∈ (dfs (dfaAdj A letters) states.length [p]).visited)

/-- Computable SCC-equivalence check on `Γ` via `Cslib.Algorithms.Lean.DFS.sccs` and
`indexComponents`. -/
@[expose] def checkSameSCC {σ α : Type*} [DecidableEq σ] (A : DA.FinAcc σ α)
    (states : List σ) (letters : List α) (p q : σ) : Bool :=
  let idx := indexComponents (sccs (dfaAdj A letters) states)
  decide (idx p = idx q)

/-- Computable reachability check on `Γ²` via `Cslib.Algorithms.Lean.DFS.dfs`. -/
@[expose] def checkReaches₂ {σ α : Type*} [DecidableEq σ] (A : DA.FinAcc σ α)
    (states : List σ) (letters : List α) (p s q t : σ) : Bool :=
  decide ((q, t) ∈ (dfs (dfaProdAdj A letters) (states.length * states.length) [(p, s)]).visited)

/-- Computable cycle-state check on `Γ²` via `Cslib.Algorithms.Lean.DFS.dfs`. -/
@[expose] def checkCycleState₂ {σ α : Type*} [DecidableEq σ] (A : DA.FinAcc σ α)
    (states : List σ) (letters : List α) (p q : σ) : Bool :=
  let adj := dfaProdAdj A letters
  decide ((p, q) ∈ (dfs adj (states.length * states.length) (adj (p, q))).visited)

/-- Computable check for `HasWitnessR A p q s`. -/
@[expose] def checkHasWitnessR {σ α : Type*} [DecidableEq σ] (A : DA.FinAcc σ α)
    (states : List σ) (letters : List α) (p q s : σ) : Bool :=
  checkCycleState₂ A states letters p s &&
  checkReaches A states letters p q &&
  states.any fun r =>
    checkCycleState₂ A states letters q r &&
    checkReaches A states letters p r &&
    checkReaches A states letters r s

/-- Computable check for `t ∈ targetSetT A p q s`. -/
@[expose] def checkTargetSetT {σ α : Type*} [DecidableEq σ] (A : DA.FinAcc σ α)
    (states : List σ) (letters : List α) (p q s t : σ) : Bool :=
  checkReaches₂ A states letters p s q t &&
  checkReaches A states letters q t &&
  checkCycleState₂ A states letters q t

/-- Computable membership test for `x ∈ sccOf A p q s`. -/
@[expose] def checkMemSCCOf {σ α : Type*} [DecidableEq σ] (A : DA.FinAcc σ α)
    (states : List σ) (letters : List α) (p q s x : σ) : Bool :=
  checkHasWitnessR A states letters p q s &&
  states.any fun t =>
    checkTargetSetT A states letters p q s t &&
    checkSameSCC A states letters t x

/-- Computable decision procedure for Conditions 1–4 of Theorem 14 using
`CslibFrontier.Algorithms.Lean.DFS.SCC`. -/
@[expose] def decideTrahtmanConditions {σ α : Type*} [DecidableEq σ] (A : DA.FinAcc σ α)
    (states : List σ) (letters : List α) : Bool :=
  let cond1 := states.all fun p => states.all fun q =>
    !checkCycleState₂ A states letters p q ||
      (!checkSameSCC A states letters p q || decide (p = q))
  let cond2 := states.all fun p => states.all fun q => states.all fun t =>
    states.all fun s => states.all fun r =>
      !checkCycleState₂ A states letters p s ||
        (!checkReaches₂ A states letters p s q t ||
          (!checkReaches A states letters p r ||
            (!checkReaches A states letters r s ||
              (!checkCycleState₂ A states letters r t ||
                checkReaches A states letters q t))))
  let cond3 := states.all fun p => states.all fun q => states.all fun s =>
    !checkHasWitnessR A states letters p q s ||
      (states.all fun t₁ => states.all fun t₂ =>
        !checkTargetSetT A states letters p q s t₁ ||
          (!checkTargetSetT A states letters p q s t₂ ||
            checkSameSCC A states letters t₁ t₂))
  let cond4 := states.all fun p => states.all fun q => states.all fun r =>
    states.all fun q₁ => states.all fun r₁ =>
      !checkCycleState₂ A states letters p q₁ ||
        (!checkCycleState₂ A states letters q r ||
          (!checkReaches A states letters p q ||
            (!checkReaches A states letters p r ||
              (!checkCycleState₂ A states letters p r₁ ||
                (!checkReaches₂ A states letters q r q₁ r₁ ||
                  states.all fun x =>
                    decide (checkMemSCCOf A states letters p q r₁ x =
                      checkMemSCCOf A states letters p r q₁ x))))))
  cond1 && cond2 && cond3 && cond4

private theorem edge_dfaAdj_iff {σ α : Type*} (A : DA.FinAcc σ α) {letters : List α}
    (hletters : ∀ a : α, a ∈ letters) (p q : σ) :
    Edge (dfaAdj A letters) p q ↔ ∃ a : α, A.tr p a = q := by
  simp only [Edge, dfaAdj, List.mem_map]
  exact ⟨fun ⟨a, _, h⟩ => ⟨a, h⟩, fun ⟨a, h⟩ => ⟨a, hletters a, h⟩⟩

private theorem reflTransGen_dfaAdj_iff {σ α : Type*} (A : DA.FinAcc σ α) {letters : List α}
    (hletters : ∀ a : α, a ∈ letters) (p q : σ) :
    Relation.ReflTransGen (Edge (dfaAdj A letters)) p q ↔ Reaches A p q := by
  constructor
  · intro h
    induction h with
    | refl => exact reaches_refl A p
    | tail _ hstep ih =>
      obtain ⟨a, ha⟩ := (edge_dfaAdj_iff A hletters _ _).mp hstep
      exact reaches_trans ih ⟨[a], ha⟩
  · rintro ⟨w, rfl⟩
    induction w generalizing p with
    | nil => exact Relation.ReflTransGen.refl
    | cons a t ih =>
      have hstep : Edge (dfaAdj A letters) p (A.tr p a) :=
        (edge_dfaAdj_iff A hletters p (A.tr p a)).mpr ⟨a, rfl⟩
      exact Relation.ReflTransGen.head hstep (ih (A.tr p a))

private theorem stronglyConnected_dfaAdj_iff {σ α : Type*} (A : DA.FinAcc σ α) {letters : List α}
    (hletters : ∀ a : α, a ∈ letters) (p q : σ) :
    StronglyConnected (dfaAdj A letters) p q ↔ SameSCC A p q := by
  simp only [StronglyConnected, sameSCC_iff_reaches, reflTransGen_dfaAdj_iff A hletters]

private theorem edge_dfaProdAdj_iff {σ α : Type*} (A : DA.FinAcc σ α) {letters : List α}
    (hletters : ∀ a : α, a ∈ letters) (pq pq' : σ × σ) :
    Edge (dfaProdAdj A letters) pq pq' ↔ ∃ a : α, A.tr pq.1 a = pq'.1 ∧ A.tr pq.2 a = pq'.2 := by
  simp only [Edge, dfaProdAdj, List.mem_map]
  constructor
  · rintro ⟨a, _, ha⟩
    exact ⟨a, congrArg Prod.fst ha, congrArg Prod.snd ha⟩
  · rintro ⟨a, h1, h2⟩
    exact ⟨a, hletters a, Prod.ext h1 h2⟩

private theorem reflTransGen_dfaProdAdj_iff {σ α : Type*} (A : DA.FinAcc σ α) {letters : List α}
    (hletters : ∀ a : α, a ∈ letters) (pq pq' : σ × σ) :
    Relation.ReflTransGen (Edge (dfaProdAdj A letters)) pq pq' ↔ Reaches₂ A pq pq' := by
  constructor
  · intro h
    induction h with
    | refl =>
      rcases pq with ⟨p, s⟩
      exact (reaches₂_iff A p s p s).mpr ⟨[], rfl, rfl⟩
    | @tail b c _ hstep ih =>
      rcases pq with ⟨p, s⟩
      rcases b with ⟨b1, b2⟩
      rcases c with ⟨c1, c2⟩
      obtain ⟨w, hw1, hw2⟩ := (reaches₂_iff A p s b1 b2).mp ih
      obtain ⟨a, ha1, ha2⟩ := (edge_dfaProdAdj_iff A hletters (b1, b2) (c1, c2)).mp hstep
      exact (reaches₂_iff A p s c1 c2).mpr ⟨w ++ [a],
        by change List.foldl A.tr p (w ++ [a]) = c1; rw [List.foldl_append]
           change A.tr (A.mtr p w) a = c1; rw [hw1]; exact ha1,
        by change List.foldl A.tr s (w ++ [a]) = c2; rw [List.foldl_append]
           change A.tr (A.mtr s w) a = c2; rw [hw2]; exact ha2⟩
  · rcases pq with ⟨p, s⟩
    rcases pq' with ⟨q, t⟩
    intro h
    obtain ⟨w, h1, h2⟩ := (reaches₂_iff A p s q t).mp h
    clear h
    induction w generalizing p s with
    | nil =>
      change p = q at h1
      change s = t at h2
      subst h1; subst h2
      exact Relation.ReflTransGen.refl
    | cons a rest ih =>
      change A.mtr (A.tr p a) rest = q at h1
      change A.mtr (A.tr s a) rest = t at h2
      have hstep : Edge (dfaProdAdj A letters) (p, s) (A.tr p a, A.tr s a) :=
        (edge_dfaProdAdj_iff A hletters _ _).mpr ⟨a, rfl, rfl⟩
      exact Relation.ReflTransGen.head hstep (ih (A.tr p a) (A.tr s a) h1 h2)

theorem checkReaches_eq_true_iff {σ α : Type*} [Finite σ] [DecidableEq σ] (A : DA.FinAcc σ α)
    {states : List σ} {letters : List α}
    (hstates : ∀ p : σ, p ∈ states) (hletters : ∀ a : α, a ∈ letters) (p q : σ) :
    checkReaches A states letters p q = true ↔ Reaches A p q := by
  let _ : Fintype σ := Fintype.ofFinite σ
  simp only [checkReaches, decide_eq_true_eq]
  rw [mem_dfs_visited_iff (card_le_length hstates)]
  simp only [List.mem_singleton, exists_eq_left, reflTransGen_dfaAdj_iff A hletters]

theorem checkSameSCC_eq_true_iff {σ α : Type*} [Finite σ] [DecidableEq σ] (A : DA.FinAcc σ α)
    {states : List σ} {letters : List α}
    (hstates : ∀ p : σ, p ∈ states) (hletters : ∀ a : α, a ∈ letters) (p q : σ) :
    checkSameSCC A states letters p q = true ↔ SameSCC A p q := by
  let _ : Fintype σ := Fintype.ofFinite σ
  simp only [checkSameSCC, decide_eq_true_eq]
  have hcond := isSCCCondensation_sccs (adj := dfaAdj A letters) hstates
  rw [hcond.indexComponents_eq_iff, stronglyConnected_dfaAdj_iff A hletters]

theorem checkReaches₂_eq_true_iff {σ α : Type*} [Finite σ] [DecidableEq σ] (A : DA.FinAcc σ α)
    {states : List σ} {letters : List α}
    (hstates : ∀ p : σ, p ∈ states) (hletters : ∀ a : α, a ∈ letters) (p s q t : σ) :
    checkReaches₂ A states letters p s q t = true ↔ Reaches₂ A (p, s) (q, t) := by
  let _ : Fintype σ := Fintype.ofFinite σ
  have hk : Fintype.card (σ × σ) ≤ states.length * states.length := by
    rw [Fintype.card_prod]
    exact Nat.mul_le_mul (card_le_length hstates) (card_le_length hstates)
  simp only [checkReaches₂, decide_eq_true_eq]
  rw [mem_dfs_visited_iff hk]
  simp only [List.mem_singleton, exists_eq_left, reflTransGen_dfaProdAdj_iff A hletters]

theorem checkCycleState₂_eq_true_iff {σ α : Type*} [Finite σ] [DecidableEq σ] (A : DA.FinAcc σ α)
    {states : List σ} {letters : List α}
    (hstates : ∀ p : σ, p ∈ states) (hletters : ∀ a : α, a ∈ letters) (p q : σ) :
    checkCycleState₂ A states letters p q = true ↔ IsCycleState₂ A (p, q) := by
  let _ : Fintype σ := Fintype.ofFinite σ
  have hk : Fintype.card (σ × σ) ≤ states.length * states.length := by
    rw [Fintype.card_prod]
    exact Nat.mul_le_mul (card_le_length hstates) (card_le_length hstates)
  simp only [checkCycleState₂, decide_eq_true_eq]
  rw [mem_dfs_visited_iff hk, isCycleState₂_iff]
  constructor
  · rintro ⟨pq', hpq', hreach⟩
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hpq'
    obtain ⟨w, h1, h2⟩ := (reaches₂_iff A _ _ _ _).mp
      ((reflTransGen_dfaProdAdj_iff A hletters _ _).mp hreach)
    exact ⟨a :: w, List.cons_ne_nil a w, h1, h2⟩
  · rintro ⟨w, hw, h1, h2⟩
    cases w with
    | nil => exact absurd rfl hw
    | cons a rest =>
      change A.mtr (A.tr p a) rest = p at h1
      change A.mtr (A.tr q a) rest = q at h2
      refine ⟨(A.tr p a, A.tr q a), List.mem_map.mpr ⟨a, hletters a, rfl⟩, ?_⟩
      exact (reflTransGen_dfaProdAdj_iff A hletters _ _).mpr
        ((reaches₂_iff A _ _ _ _).mpr ⟨rest, h1, h2⟩)

private theorem checkHasWitnessR_eq_true_iff {σ α : Type*} [Finite σ] [DecidableEq σ]
    (A : DA.FinAcc σ α) {states : List σ} {letters : List α}
    (hstates : ∀ p : σ, p ∈ states) (hletters : ∀ a : α, a ∈ letters) (p q s : σ) :
    checkHasWitnessR A states letters p q s = true ↔ HasWitnessR A p q s := by
  simp only [checkHasWitnessR, Bool.and_eq_true, List.any_eq_true,
    checkCycleState₂_eq_true_iff A hstates hletters,
    checkReaches_eq_true_iff A hstates hletters, hasWitnessR_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, r, _, ⟨h3, h4⟩, h5⟩
    exact ⟨h1, h2, r, h3, h4, h5⟩
  · rintro ⟨h1, h2, r, h3, h4, h5⟩
    exact ⟨⟨h1, h2⟩, r, hstates r, ⟨h3, h4⟩, h5⟩

private theorem checkTargetSetT_eq_true_iff {σ α : Type*} [Finite σ] [DecidableEq σ]
    (A : DA.FinAcc σ α) {states : List σ} {letters : List α}
    (hstates : ∀ p : σ, p ∈ states) (hletters : ∀ a : α, a ∈ letters) (p q s t : σ) :
    checkTargetSetT A states letters p q s t = true ↔ t ∈ targetSetT A p q s := by
  simp only [checkTargetSetT, Bool.and_eq_true,
    checkReaches₂_eq_true_iff A hstates hletters,
    checkReaches_eq_true_iff A hstates hletters,
    checkCycleState₂_eq_true_iff A hstates hletters,
    mem_targetSetT_iff, and_assoc]

private theorem checkMemSCCOf_eq_true_iff {σ α : Type*} [Finite σ] [DecidableEq σ]
    (A : DA.FinAcc σ α) {states : List σ} {letters : List α}
    (hstates : ∀ p : σ, p ∈ states) (hletters : ∀ a : α, a ∈ letters) (p q s x : σ) :
    checkMemSCCOf A states letters p q s x = true ↔ x ∈ sccOf A p q s := by
  simp only [checkMemSCCOf, Bool.and_eq_true, List.any_eq_true,
    checkHasWitnessR_eq_true_iff A hstates hletters,
    checkTargetSetT_eq_true_iff A hstates hletters,
    checkSameSCC_eq_true_iff A hstates hletters, mem_sccOf_iff]
  constructor
  · rintro ⟨hw, t, _, ht, hsim⟩
    exact ⟨hw, t, ht, hsim⟩
  · rintro ⟨hw, t, ht, hsim⟩
    exact ⟨hw, t, hstates t, ht, hsim⟩

private theorem bool_not_or_eq_true (a b : Bool) : (!a || b) = true ↔ (a = true → b = true) := by
  cases a <;> cases b <;> simp

/-- **Soundness and completeness of `decideTrahtmanConditions`**:
Given complete enumerations of the states and alphabet, `decideTrahtmanConditions` returns `true`
if and only if `A` satisfies Conditions 1–4 of Theorem 14. -/
theorem decideTrahtmanConditions_eq_true_iff {σ α : Type*} [Finite σ] [DecidableEq σ]
    (A : DA.FinAcc σ α) (states : List σ) (letters : List α)
    (hstates : ∀ p : σ, p ∈ states) (hletters : ∀ a : α, a ∈ letters) :
    decideTrahtmanConditions A states letters = true ↔ SatisfiesTrahtmanConditions A := by
  simp only [decideTrahtmanConditions, SatisfiesTrahtmanConditions,
    Condition1, Condition2, Condition3, Condition4, sccWellDefinedAt_iff,
    Bool.and_eq_true, List.all_eq_true, bool_not_or_eq_true, decide_eq_true_eq,
    checkCycleState₂_eq_true_iff A hstates hletters,
    checkSameSCC_eq_true_iff A hstates hletters,
    checkReaches_eq_true_iff A hstates hletters,
    checkReaches₂_eq_true_iff A hstates hletters,
    checkHasWitnessR_eq_true_iff A hstates hletters,
    checkTargetSetT_eq_true_iff A hstates hletters]
  have hiff_scc : ∀ p q r q₁ r₁ : σ,
      (∀ x ∈ states,
        checkMemSCCOf A states letters p q r₁ x = checkMemSCCOf A states letters p r q₁ x) ↔
      sccOf A p q r₁ = sccOf A p r q₁ := by
    intro p q r q₁ r₁
    rw [Set.ext_iff]
    constructor
    · intro h x
      have hx := h x (hstates x)
      rw [← checkMemSCCOf_eq_true_iff A hstates hletters,
        ← checkMemSCCOf_eq_true_iff A hstates hletters, hx]
    · intro h x _
      apply Bool.eq_iff_iff.mpr
      rw [checkMemSCCOf_eq_true_iff A hstates hletters,
        checkMemSCCOf_eq_true_iff A hstates hletters, h x]
  simp only [hiff_scc]
  constructor
  · rintro ⟨⟨⟨hc1, hc2⟩, hc3⟩, hc4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p q h1 h2; exact hc1 p (hstates p) q (hstates q) h1 h2
    · intro p q t s r h1 h2 h3 h4 h5
      exact hc2 p (hstates p) q (hstates q) t (hstates t) s (hstates s) r (hstates r)
        h1 h2 h3 h4 h5
    · intro p q s hw t₁ ht₁ t₂ ht₂
      exact hc3 p (hstates p) q (hstates q) s (hstates s) hw t₁ (hstates t₁) t₂ (hstates t₂)
        ht₁ ht₂
    · intro p q r q₁ r₁ h1 h2 h3 h4 h5 h6
      exact hc4 p (hstates p) q (hstates q) r (hstates r) q₁ (hstates q₁) r₁ (hstates r₁)
        h1 h2 h3 h4 h5 h6
  · rintro ⟨hc1, hc2, hc3, hc4⟩
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro p _ q _ h1 h2; exact hc1 p q h1 h2
    · intro p _ q _ t _ s _ r _ h1 h2 h3 h4 h5; exact hc2 p q t s r h1 h2 h3 h4 h5
    · intro p _ q _ s _ hw t₁ _ t₂ _ ht₁ ht₂; exact hc3 p q s hw t₁ ht₁ t₂ ht₂
    · intro p _ q _ r _ q₁ _ r₁ _ h1 h2 h3 h4 h5 h6; exact hc4 p q r q₁ r₁ h1 h2 h3 h4 h5 h6

/-- For a finite minimal DFA, `decideTrahtmanConditions` decides local threshold testability. -/
theorem decideTrahtmanConditions_iff_ltt {σ α : Type*} [Finite σ] [DecidableEq σ]
    (A : DA.FinAcc σ α) (hmin : IsMinimal A) (states : List σ) (letters : List α)
    (hstates : ∀ p : σ, p ∈ states) (hletters : ∀ a : α, a ∈ letters) :
    decideTrahtmanConditions A states letters = true ↔ IsLocallyThresholdTestableDA A :=
  (decideTrahtmanConditions_eq_true_iff A states letters hstates hletters).trans
    (theorem14_of_minimal A hmin).symm

end DecisionProcedure

end Papers.arxiv_2011_06262
