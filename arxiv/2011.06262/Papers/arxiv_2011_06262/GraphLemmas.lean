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

public import Papers.arxiv_2011_06262.Defs

/-!
# Structural Graph Lemmas for Local Threshold Testability (Section 3)

Formalizes Lemmas 2, 4, 5, 6, 7, 12, and 15 of Section 3 of A. N. Trahtman,
*Reducing the time complexity of testing for local threshold testability* (`arXiv:2011.06262`).

Each lemma is proved directly under the algebraic transition-semigroup hypotheses
`IsAperiodicSemigroup (TransitionSemigroup A)` and `SatisfiesBPIdentity (TransitionSemigroup A)`
(which hold for every finite minimal locally threshold testable DFA by Theorem 1, bridged in
`MainTheorem.lean`).

## Main results

* `lemma2_cycle_sameSCC_eq` (Lemma 2)
* `lemma4_cycle_reaches_sameSCC` (Lemma 4)
* `lemma5_cycle_reaches_target` (Lemma 5)
* `lemma6_targetSetT_sameSCC`, `lemma6_sccWellDefinedAt` (Lemma 6)
* `lemma7_scc_eq`, `lemma7_repaired` (Lemma 7, both standalone `SCC` invariance and full statement
  with the figure/proof hypotheses)
* `lemma12_scc_idempotent_eq` (Lemma 12)
* `lemma15_rho_scc_eq` (Lemma 15)
-/

public section

namespace Papers.arxiv_2011_06262

open Cslib Cslib.Automata Cslib.Automata.DA

section Helpers

variable {σ α : Type*} [Finite σ] {A : DA.FinAcc σ α}

/-- Every cycle state of `Γ` is fixed by an idempotent of `TransitionSemigroup A`. -/
theorem exists_idempotent_fix_cycle {p : σ} (hp : IsCycleState A p) :
    ∃ e : TransitionSemigroup A, IsIdempotentElem e ∧ transitionAct A p e = p := by
  obtain ⟨w, hw, hpw⟩ := hp
  let s := transitionHom A (listToFreeSemigroup w hw)
  have hps : transitionAct A p s = p := by
    rw [transitionAct_transitionHom, freeSemigroupToList_listToFreeSemigroup]
    exact hpw
  obtain ⟨n, hn⟩ := exists_idempotent_powSucc s
  refine ⟨powSucc s n, hn, ?_⟩
  clear hn
  induction n with
  | zero => exact hps
  | succ n ih => rw [powSucc_succ, transitionAct_mul, ih, hps]

/-- Every cycle state of `Γ²` is fixed by an idempotent of `TransitionSemigroup A`. -/
theorem exists_idempotent_fix_cycle₂ {p q : σ} (hpq : IsCycleState₂ A (p, q)) :
    ∃ e : TransitionSemigroup A, IsIdempotentElem e ∧
      transitionAct A p e = p ∧ transitionAct A q e = q := by
  obtain ⟨w, hw, hpw, hqw⟩ := (isCycleState₂_iff A p q).mp hpq
  let s := transitionHom A (listToFreeSemigroup w hw)
  have hps : transitionAct A p s = p := by
    rw [transitionAct_transitionHom, freeSemigroupToList_listToFreeSemigroup]
    exact hpw
  have hqs : transitionAct A q s = q := by
    rw [transitionAct_transitionHom, freeSemigroupToList_listToFreeSemigroup]
    exact hqw
  obtain ⟨n, hn⟩ := exists_idempotent_powSucc s
  refine ⟨powSucc s n, hn, ?_, ?_⟩
  · clear hn
    induction n with
    | zero => exact hps
    | succ n ih => rw [powSucc_succ, transitionAct_mul, ih, hps]
  · clear hn
    induction n with
    | zero => exact hqs
    | succ n ih => rw [powSucc_succ, transitionAct_mul, ih, hqs]

omit [Finite σ] in
/-- Lifts `Σ*`-reachability `p ⪰ q` to a nonempty semigroup element when `p` is fixed by `e`. -/
theorem exists_semigroup_reaches_of_fix {p q : σ} {e : TransitionSemigroup A}
    (hpe : transitionAct A p e = p) (hreach : Reaches A p q) :
    ∃ s : TransitionSemigroup A, transitionAct A p s = q := by
  obtain ⟨v, rfl⟩ := hreach
  by_cases hv : v = []
  · subst hv
    exact ⟨e, hpe⟩
  · let t := transitionHom A (listToFreeSemigroup v hv)
    refine ⟨e * t, ?_⟩
    rw [transitionAct_mul, hpe, transitionAct_transitionHom,
      freeSemigroupToList_listToFreeSemigroup]

omit [Finite σ] in
/-- Lifts `Σ*`-reachability `(p₁, p₂) ⪰ (q₁, q₂)` to a semigroup element when `(p₁, p₂)` is
fixed by `e`. -/
theorem exists_semigroup_reaches₂_of_fix {p₁ p₂ q₁ q₂ : σ} {e : TransitionSemigroup A}
    (hp₁ : transitionAct A p₁ e = p₁) (hp₂ : transitionAct A p₂ e = p₂)
    (hreach : Reaches₂ A (p₁, p₂) (q₁, q₂)) :
    ∃ s : TransitionSemigroup A,
      transitionAct A p₁ s = q₁ ∧ transitionAct A p₂ s = q₂ := by
  obtain ⟨v, hv₁, hv₂⟩ := (reaches₂_iff A p₁ p₂ q₁ q₂).mp hreach
  by_cases hv : v = []
  · subst hv
    exact ⟨e, hp₁.trans hv₁, hp₂.trans hv₂⟩
  · let t := transitionHom A (listToFreeSemigroup v hv)
    refine ⟨e * t, ?_, ?_⟩
    · rw [transitionAct_mul, hp₁, transitionAct_transitionHom,
        freeSemigroupToList_listToFreeSemigroup, hv₁]
    · rw [transitionAct_mul, hp₂, transitionAct_transitionHom,
        freeSemigroupToList_listToFreeSemigroup, hv₂]

end Helpers

section Section3Lemmas

variable {σ α : Type*} [Finite σ] {A : DA.FinAcc σ α}

/-- **Lemma 2** (`main.tex:143-146`, citing [K91, TC]):
If `(p, q)` is a cycle state of `Γ²` and `p ∼ q`, then `p = q`. -/
theorem lemma2_cycle_sameSCC_eq
    (hap : IsAperiodicSemigroup (TransitionSemigroup A))
    (hbp : SatisfiesBPIdentity (TransitionSemigroup A))
    {p q : σ} (hcyc : IsCycleState₂ A (p, q)) (hsim : SameSCC A p q) :
    p = q := by
  obtain ⟨e, he, hpe, hqe⟩ := exists_idempotent_fix_cycle₂ hcyc
  obtain ⟨a₀, ha₀⟩ := exists_semigroup_reaches_of_fix hpe hsim.1
  obtain ⟨b₀, hb₀⟩ := exists_semigroup_reaches_of_fix hqe hsim.2
  let a := e * a₀ * e
  let b := e * b₀ * e
  have hpa : transitionAct A p a = q := by
    simp only [a, transitionAct_mul, hpe, ha₀, hqe]
  have hqb : transitionAct A q b = p := by
    simp only [b, transitionAct_mul, hqe, hb₀, hpe]
  have hcomm : a * b = b * a := bp_local_comm hbp he a₀ b₀
  have hba_all : ∀ m : ℕ, powSucc b m * a = a * powSucc b m := by
    intro m
    induction m with
    | zero => exact hcomm.symm
    | succ m ihm =>
      calc
        powSucc b (m + 1) * a = powSucc b m * b * a := rfl
        _ = powSucc b m * (b * a) := mul_assoc _ _ _
        _ = powSucc b m * (a * b) := by rw [hcomm]
        _ = powSucc b m * a * b := (mul_assoc _ _ _).symm
        _ = a * powSucc b m * b := by rw [ihm]
        _ = a * powSucc b (m + 1) := mul_assoc _ _ _
  have hpow_comm : ∀ k : ℕ, powSucc (a * b) k = powSucc a k * powSucc b k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      calc
        powSucc (a * b) (k + 1) = powSucc (a * b) k * (a * b) := rfl
        _ = (powSucc a k * powSucc b k) * (a * b) := by rw [ih]
        _ = powSucc a k * (powSucc b k * a) * b := by simp only [mul_assoc]
        _ = powSucc a k * (a * powSucc b k) * b := by rw [hba_all k]
        _ = (powSucc a k * a) * (powSucc b k * b) := by simp only [mul_assoc]
        _ = powSucc a (k + 1) * powSucc b (k + 1) := rfl
  have hab_fix : ∀ k : ℕ, transitionAct A p (powSucc (a * b) k) = p := by
    intro k
    induction k with
    | zero => simp [transitionAct_mul, hpa, hqb]
    | succ k ih => simp [powSucc_succ, transitionAct_mul, ih, hpa, hqb]
  obtain ⟨n, hn⟩ := hap a
  calc
    p = transitionAct A p (powSucc (a * b) n) := (hab_fix n).symm
    _ = transitionAct A p (powSucc a n * powSucc b n) := by rw [hpow_comm n]
    _ = transitionAct A p (powSucc a (n + 1) * powSucc b n) := by rw [hn]
    _ = transitionAct A p ((powSucc a n * a) * powSucc b n) := rfl
    _ = transitionAct A p (powSucc a n * (a * powSucc b n)) := by rw [mul_assoc]
    _ = transitionAct A p (powSucc a n * (powSucc b n * a)) := by rw [hba_all n]
    _ = transitionAct A p ((powSucc a n * powSucc b n) * a) := by rw [mul_assoc]
    _ = transitionAct A p (powSucc (a * b) n * a) := by rw [← hpow_comm n]
    _ = transitionAct A (transitionAct A p (powSucc (a * b) n)) a := rfl
    _ = transitionAct A p a := by rw [hab_fix n]
    _ = q := hpa

/-- **Lemma 4** (`main.tex:147-195`):
Let `(q, t₁)` and `(q, t₂)` be cycle states of `Γ²`. If `(q, t₁) ⪰ (q, t₂)` and `q ⪰ t₁`,
then `t₁ ∼ t₂`. -/
theorem lemma4_cycle_reaches_sameSCC
    (hbp : SatisfiesBPIdentity (TransitionSemigroup A))
    {q t₁ t₂ : σ}
    (hcyc₁ : IsCycleState₂ A (q, t₁)) (hcyc₂ : IsCycleState₂ A (q, t₂))
    (hreach : Reaches₂ A (q, t₁) (q, t₂)) (hqt₁ : Reaches A q t₁) :
    SameSCC A t₁ t₂ := by
  obtain ⟨e, he, hqe, ht₁e⟩ := exists_idempotent_fix_cycle₂ hcyc₁
  obtain ⟨i, hi, hqi, ht₂i⟩ := exists_idempotent_fix_cycle₂ hcyc₂
  obtain ⟨a, hqa, ht₁a⟩ := exists_semigroup_reaches₂_of_fix hqe ht₁e hreach
  obtain ⟨b, hqb⟩ := exists_semigroup_reaches_of_fix hqe hqt₁
  have hsub := hbp e e (a * i) e b he he
  have ht₂e_eq : transitionAct A t₂ e = t₁ := by
    calc
      transitionAct A t₂ e = transitionAct A t₂ (i * e) := by
        rw [transitionAct_mul, ht₂i]
      _ = transitionAct A t₁ (a * i * e) := by
        simp only [transitionAct_mul, ht₁a]
      _ = transitionAct A t₁ (e * (a * i) * e) := by
        simp only [transitionAct_mul, ht₁e]
      _ = transitionAct A q (e * b * e * e * e * (a * i) * e) := by
        simp only [transitionAct_mul, hqe, hqb, ht₁e]
      _ = transitionAct A q (e * (a * i) * e * e * e * b * e) := by rw [← hsub]
      _ = transitionAct A q (e * b * e) := by
        simp only [transitionAct_mul, hqe, hqa, hqi]
      _ = t₁ := by
        simp only [transitionAct_mul, hqe, hqb, ht₁e]
  refine ⟨reaches₂_snd hreach, ?_⟩
  rw [← ht₂e_eq]
  exact reaches_of_transitionAct A t₂ e

/-- **Lemma 5** (`main.tex:196-245`):
Let `p, q, t, r, s` be states such that `(p, s)` and `(r, t)` are cycle states of `Γ²`.
If `(p, s) ⪰ (q, t)` and `p ⪰ r ⪰ s`, then `q ⪰ t`. -/
theorem lemma5_cycle_reaches_target
    (hbp : SatisfiesBPIdentity (TransitionSemigroup A))
    {p q t r s : σ}
    (hcyc_ps : IsCycleState₂ A (p, s)) (hcyc_rt : IsCycleState₂ A (r, t))
    (hreach : Reaches₂ A (p, s) (q, t)) (hpr : Reaches A p r) (hrs : Reaches A r s) :
    Reaches A q t := by
  obtain ⟨e, he, hpe, hse⟩ := exists_idempotent_fix_cycle₂ hcyc_ps
  obtain ⟨i, hi, hri, hti⟩ := exists_idempotent_fix_cycle₂ hcyc_rt
  obtain ⟨b, hpb, hsb⟩ := exists_semigroup_reaches₂_of_fix hpe hse hreach
  obtain ⟨a, hpa⟩ := exists_semigroup_reaches_of_fix hpe hpr
  obtain ⟨u, hru⟩ := exists_semigroup_reaches_of_fix hri hrs
  have ht_eq : t = transitionAct A q (i * u * e * a * i) := by
    calc
      t = transitionAct A t i := hti.symm
      _ = transitionAct A s (b * i) := by rw [transitionAct_mul, hsb]
      _ = transitionAct A s (e * b * i) := by simp only [transitionAct_mul, hse]
      _ = transitionAct A r (u * (e * b * i)) := by simp only [transitionAct_mul, hru]
      _ = transitionAct A r (i * u * (e * b * i)) := by simp only [transitionAct_mul, hri]
      _ = transitionAct A p (e * a * i * u * e * b * i) := by
        simp only [transitionAct_mul, hpe, hpa, hri]
      _ = transitionAct A p (e * b * i * u * e * a * i) := by rw [hbp e i a u b he hi]
      _ = transitionAct A q (i * u * e * a * i) := by
        simp only [transitionAct_mul, hpe, hpb]
  rw [ht_eq]
  exact reaches_of_transitionAct A q _

/-- **Lemma 6** (`main.tex:246-338`):
Let `(q, r)`, `(p, s)`, `(q, t₁)`, and `(q, t₂)` be cycle states of `Γ²` such that
`(p, s) ⪰ (q, t_i)`, `q ⪰ t_i` (`i = 1, 2`), and `p ⪰ r ⪰ s`. Then `t₁ ∼ t₂`. -/
theorem lemma6_targetSetT_sameSCC
    (hbp : SatisfiesBPIdentity (TransitionSemigroup A))
    {p q r s t₁ t₂ : σ}
    (hcyc_qr : IsCycleState₂ A (q, r)) (hcyc_ps : IsCycleState₂ A (p, s))
    (hcyc_qt₁ : IsCycleState₂ A (q, t₁)) (hcyc_qt₂ : IsCycleState₂ A (q, t₂))
    (hreach₁ : Reaches₂ A (p, s) (q, t₁)) (hreach₂ : Reaches₂ A (p, s) (q, t₂))
    (hqt₁ : Reaches A q t₁) (hqt₂ : Reaches A q t₂)
    (hpr : Reaches A p r) (hrs : Reaches A r s) :
    SameSCC A t₁ t₂ := by
  obtain ⟨e, he, hpe, hse⟩ := exists_idempotent_fix_cycle₂ hcyc_ps
  obtain ⟨f, hf, hqf, hrf⟩ := exists_idempotent_fix_cycle₂ hcyc_qr
  obtain ⟨b₁, hpb₁, hsb₁⟩ := exists_semigroup_reaches₂_of_fix hpe hse hreach₁
  obtain ⟨b₂, hpb₂, hsb₂⟩ := exists_semigroup_reaches₂_of_fix hpe hse hreach₂
  obtain ⟨a, hpa⟩ := exists_semigroup_reaches_of_fix hpe hpr
  obtain ⟨u, hru⟩ := exists_semigroup_reaches_of_fix hrf hrs
  have hsim_f : ∀ t : σ, IsCycleState₂ A (q, t) → Reaches A q t →
      SameSCC A t (transitionAct A t f) := by
    intro t hcyc_qt hqt
    have hcyc_qtf : IsCycleState₂ A (q, transitionAct A t f) :=
      isCycleState₂_of_transitionAct_fix hqf (by rw [← transitionAct_mul, hf.eq])
    have hreach_f : Reaches₂ A (q, t) (q, transitionAct A t f) := by
      simpa only [hqf] using reaches₂_of_transitionAct A q t f
    exact lemma4_cycle_reaches_sameSCC hbp hcyc_qt hcyc_qtf hreach_f hqt
  have hsim₁ : SameSCC A t₁ (transitionAct A t₁ f) := hsim_f t₁ hcyc_qt₁ hqt₁
  have hsim₂ : SameSCC A t₂ (transitionAct A t₂ f) := hsim_f t₂ hcyc_qt₂ hqt₂
  have htf_eq : transitionAct A t₁ f = transitionAct A t₂ f := by
    calc
      transitionAct A t₁ f = transitionAct A s (b₁ * f) := by
        rw [transitionAct_mul, hsb₁]
      _ = transitionAct A p (e * a * f * u * e * b₁ * f) := by
        simp only [transitionAct_mul, hpe, hpa, hrf, hru, hse]
      _ = transitionAct A p (e * b₁ * f * u * e * a * f) := by rw [hbp e f a u b₁ he hf]
      _ = transitionAct A p (e * b₂ * f * u * e * a * f) := by
        simp only [transitionAct_mul, hpe, hpb₁, hpb₂]
      _ = transitionAct A p (e * a * f * u * e * b₂ * f) := by rw [← hbp e f a u b₂ he hf]
      _ = transitionAct A t₂ f := by
        simp only [transitionAct_mul, hpe, hpa, hrf, hru, hse, hsb₂]
  rw [htf_eq] at hsim₁
  exact sameSCC_trans hsim₁ (sameSCC_symm hsim₂)

/-- Consequence of Lemma 6: `SCC(p, q, s)` is well-defined for all `p, q, s`. -/
theorem lemma6_sccWellDefinedAt
    (hbp : SatisfiesBPIdentity (TransitionSemigroup A)) (p q s : σ) :
    SCCWellDefinedAt A p q s := by
  rintro ⟨hcyc_ps, _, r, hcyc_qr, hpr, hrs⟩ t₁ ⟨hr₁, hqt₁, hc₁⟩ t₂ ⟨hr₂, hqt₂, hc₂⟩
  exact lemma6_targetSetT_sameSCC hbp hcyc_qr hcyc_ps hc₁ hc₂ hr₁ hr₂ hqt₁ hqt₂ hpr hrs

/-- Under `SatisfiesBPIdentity`, whenever `HasWitnessR A p q s` holds, `targetSetT A p q s` is
nonempty (explicitly witnessed by `s b f`). -/
theorem exists_mem_targetSetT_of_hasWitnessR
    (hbp : SatisfiesBPIdentity (TransitionSemigroup A)) {p q s : σ}
    (hw : HasWitnessR A p q s) : (targetSetT A p q s).Nonempty := by
  obtain ⟨hcyc_ps, hpq, r, hcyc_qr, hpr, hrs⟩ := hw
  obtain ⟨e, _, hpe, _⟩ := exists_idempotent_fix_cycle₂ hcyc_ps
  obtain ⟨f, hf, hqf, hrf⟩ := exists_idempotent_fix_cycle₂ hcyc_qr
  obtain ⟨b, hpb⟩ := exists_semigroup_reaches_of_fix hpe hpq
  let t := transitionAct A s (b * f)
  have hreach_qt : Reaches₂ A (p, s) (q, t) := by
    have h1 : transitionAct A p (b * f) = q := by rw [transitionAct_mul, hpb, hqf]
    simpa only [h1] using reaches₂_of_transitionAct A p s (b * f)
  have htf : transitionAct A t f = t := by
    simp only [t, ← transitionAct_mul, mul_assoc, hf.eq]
  have hcyc_rt : IsCycleState₂ A (r, t) := isCycleState₂_of_transitionAct_fix hrf htf
  have hcyc_qt : IsCycleState₂ A (q, t) := isCycleState₂_of_transitionAct_fix hqf htf
  have hqt : Reaches A q t := lemma5_cycle_reaches_target hbp hcyc_ps hcyc_rt hreach_qt hpr hrs
  exact ⟨t, hreach_qt, hqt, hcyc_qt⟩

/-- **Lemma 7** (`main.tex:389-469`, standalone `SCC` equality part, used by Lemma 12):
If `(p, r₁)` and `(p, r₂)` are cycle states of `Γ²`, `r₁ ∼ r₂`, and `p ⪰ r ⪰ r_i` (`i = 1, 2`)
for some `r` with `(q, r)` a cycle state, then `SCC(p, q, r₁) = SCC(p, q, r₂)`. -/
theorem lemma7_scc_eq
    (hap : IsAperiodicSemigroup (TransitionSemigroup A))
    (hbp : SatisfiesBPIdentity (TransitionSemigroup A))
    {p q r r₁ r₂ : σ}
    (hcyc₁ : IsCycleState₂ A (p, r₁)) (hcyc₂ : IsCycleState₂ A (p, r₂))
    (hsim : SameSCC A r₁ r₂)
    (hcyc_qr : IsCycleState₂ A (q, r))
    (hpr : Reaches A p r) (hrr₁ : Reaches A r r₁) (hrr₂ : Reaches A r r₂) :
    sccOf A p q r₁ = sccOf A p q r₂ := by
  by_cases hpq : Reaches A p q
  · have hw₁ : HasWitnessR A p q r₁ := ⟨hcyc₁, hpq, r, hcyc_qr, hpr, hrr₁⟩
    have hw₂ : HasWitnessR A p q r₂ := ⟨hcyc₂, hpq, r, hcyc_qr, hpr, hrr₂⟩
    obtain ⟨t₁, ht₁⟩ := exists_mem_targetSetT_of_hasWitnessR hbp hw₁
    obtain ⟨t₂, ht₂⟩ := exists_mem_targetSetT_of_hasWitnessR hbp hw₂
    obtain ⟨e₂, he₂, hpe₂, hr₂e₂⟩ := exists_idempotent_fix_cycle₂ hcyc₂
    -- `(p, r₁) ⪰ (p, r₁ e₂)` and both are cycle states, so `r₁ ∼ r₁ e₂` by Lemma 4
    have hcyc_pr₁e₂ : IsCycleState₂ A (p, transitionAct A r₁ e₂) :=
      isCycleState₂_of_transitionAct_fix hpe₂ (by rw [← transitionAct_mul, he₂.eq])
    have hreach_e₂ : Reaches₂ A (p, r₁) (p, transitionAct A r₁ e₂) := by
      simpa only [hpe₂] using reaches₂_of_transitionAct A p r₁ e₂
    have hsim_r₁ : SameSCC A r₁ (transitionAct A r₁ e₂) :=
      lemma4_cycle_reaches_sameSCC hbp hcyc₁ hcyc_pr₁e₂ hreach_e₂ (reaches_trans hpr hrr₁)
    -- `r₂ ∼ r₁ e₂` and `(r₂, r₁ e₂)` is fixed by `e₂`, so `r₂ = r₁ e₂` by Lemma 2
    have hsim_r₂ : SameSCC A r₂ (transitionAct A r₁ e₂) :=
      sameSCC_trans (sameSCC_symm hsim) hsim_r₁
    have hcyc_r₂ : IsCycleState₂ A (r₂, transitionAct A r₁ e₂) :=
      isCycleState₂_of_transitionAct_fix hr₂e₂ (by rw [← transitionAct_mul, he₂.eq])
    have hr₂_eq : r₂ = transitionAct A r₁ e₂ :=
      lemma2_cycle_sameSCC_eq hap hbp hcyc_r₂ hsim_r₂
    -- Hence `(p, r₁) ⪰ (p, r₂) ⪰ (q, t₂)`, so `t₂ ∈ targetSetT A p q r₁`
    have hreach_t₂ : Reaches₂ A (p, r₁) (q, t₂) := by
      have h12 : Reaches₂ A (p, r₁) (p, r₂) := by rwa [hr₂_eq]
      exact reaches₂_trans h12 ht₂.1
    have ht₂_in_1 : t₂ ∈ targetSetT A p q r₁ := ⟨hreach_t₂, ht₂.2.1, ht₂.2.2⟩
    exact sccOf_eq_of_mem_both (lemma6_sccWellDefinedAt hbp p q r₁)
      (lemma6_sccWellDefinedAt hbp p q r₂) hw₁ hw₂ ht₂_in_1 ht₂
  · -- When `¬ p ⪰ q`, both `SCC(p, q, r₁)` and `SCC(p, q, r₂)` are empty
    have he₁ : sccOf A p q r₁ = ∅ := by
      ext x; simp only [mem_sccOf_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hw, _⟩; exact hpq hw.2.1
    have he₂ : sccOf A p q r₂ = ∅ := by
      ext x; simp only [mem_sccOf_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hw, _⟩; exact hpq hw.2.1
    rw [he₁, he₂]

/-- **Lemma 7 (repaired with the figure/proof hypotheses)** (`main.tex:389-469`):
Restores `(p, r_i) ⪰ (q, t_i)` and `(q, t_i)` cycle states (depicted in the diagram at
`main.tex:399-441` and used in the proof at `main.tex:447-465`) to conclude both `t₁ ∼ t₂` and
`SCC(p, q, r₁) = SCC(p, q, r₂)`. -/
theorem lemma7_repaired
    (hap : IsAperiodicSemigroup (TransitionSemigroup A))
    (hbp : SatisfiesBPIdentity (TransitionSemigroup A))
    {p q r r₁ r₂ t₁ t₂ : σ}
    (hcyc₁ : IsCycleState₂ A (p, r₁)) (hcyc₂ : IsCycleState₂ A (p, r₂))
    (hsim : SameSCC A r₁ r₂)
    (hreach₁ : Reaches₂ A (p, r₁) (q, t₁)) (hreach₂ : Reaches₂ A (p, r₂) (q, t₂))
    (hcyc_qt₁ : IsCycleState₂ A (q, t₁)) (hcyc_qt₂ : IsCycleState₂ A (q, t₂))
    (hqt₁ : Reaches A q t₁) (hqt₂ : Reaches A q t₂)
    (hcyc_qr : IsCycleState₂ A (q, r))
    (hpr : Reaches A p r) (hrr₁ : Reaches A r r₁) (hrr₂ : Reaches A r r₂) :
    SameSCC A t₁ t₂ ∧ sccOf A p q r₁ = sccOf A p q r₂ := by
  have hscc := lemma7_scc_eq hap hbp hcyc₁ hcyc₂ hsim hcyc_qr hpr hrr₁ hrr₂
  have hpq : Reaches A p q := reaches₂_fst hreach₁
  have hw₁ : HasWitnessR A p q r₁ := ⟨hcyc₁, hpq, r, hcyc_qr, hpr, hrr₁⟩
  have hw₂ : HasWitnessR A p q r₂ := ⟨hcyc₂, hpq, r, hcyc_qr, hpr, hrr₂⟩
  have ht₁ : t₁ ∈ targetSetT A p q r₁ := ⟨hreach₁, hqt₁, hcyc_qt₁⟩
  have ht₂ : t₂ ∈ targetSetT A p q r₂ := ⟨hreach₂, hqt₂, hcyc_qt₂⟩
  have hmem : t₂ ∈ sccOf A p q r₁ := by
    rw [hscc]
    exact mem_sccOf_of_mem_targetSetT hw₂ ht₂
  rw [sccOf_eq_scc_of_wellDefined (lemma6_sccWellDefinedAt hbp p q r₁) hw₁ ht₁] at hmem
  exact ⟨hmem, hscc⟩

/-- **Lemma 12** (`main.tex:470-508`):
If `p ⪰ q`, `p ⪰ r`, `p e = p` for an idempotent `e ∈ S`, `(q, r)` is a cycle state of `Γ²`,
`(p, r₁)` is a cycle state, and `r ⪰ r₁`, then `SCC(p, q, r₁ e) = SCC(p, q, r₁)`. -/
theorem lemma12_scc_idempotent_eq
    (hap : IsAperiodicSemigroup (TransitionSemigroup A))
    (hbp : SatisfiesBPIdentity (TransitionSemigroup A))
    {p q r r₁ : σ} {e : TransitionSemigroup A}
    (_hpq : Reaches A p q) (hpr : Reaches A p r)
    (he : IsIdempotentElem e) (hpe : transitionAct A p e = p)
    (hcyc_qr : IsCycleState₂ A (q, r))
    (hcyc_pr₁ : IsCycleState₂ A (p, r₁)) (hrr₁ : Reaches A r r₁) :
    sccOf A p q (transitionAct A r₁ e) = sccOf A p q r₁ := by
  have hcyc_pr₁e : IsCycleState₂ A (p, transitionAct A r₁ e) :=
    isCycleState₂_of_transitionAct_fix hpe (by rw [← transitionAct_mul, he.eq])
  have hreach_e : Reaches₂ A (p, r₁) (p, transitionAct A r₁ e) := by
    simpa only [hpe] using reaches₂_of_transitionAct A p r₁ e
  have hsim : SameSCC A r₁ (transitionAct A r₁ e) :=
    lemma4_cycle_reaches_sameSCC hbp hcyc_pr₁ hcyc_pr₁e hreach_e (reaches_trans hpr hrr₁)
  have hrr₁e : Reaches A r (transitionAct A r₁ e) :=
    reaches_trans hrr₁ (reaches_of_transitionAct A r₁ e)
  exact (lemma7_scc_eq hap hbp hcyc_pr₁ hcyc_pr₁e hsim hcyc_qr hpr hrr₁ hrr₁e).symm

/-- **Lemma 15** (`main.tex:678-754`):
Let `P(q, r)` be the set of cycle states `p` with `p ⪰ q` and `p ⪰ r` for a cycle state `(q, r)`.
If `p ∈ P(q, r)` and `r₁ ρ_r r₂`, then `SCC(p, q, r₁) = SCC(p, q, r₂)`. -/
theorem lemma15_rho_scc_eq
    (hap : IsAperiodicSemigroup (TransitionSemigroup A))
    (hbp : SatisfiesBPIdentity (TransitionSemigroup A))
    {p q r r₁ r₂ : σ}
    (hcyc_qr : IsCycleState₂ A (q, r))
    (hp : p ∈ setP A q r)
    (hrho : rhoRel A p q r r₁ r₂) :
    sccOf A p q r₁ = sccOf A p q r₂ := by
  obtain ⟨hcyc_p, hpq, hpr⟩ := hp
  obtain ⟨hcyc_pr₁, hcyc_pr₂, q₁, hreach₁, hreach₂⟩ := hrho
  obtain ⟨e, he, hpe⟩ := exists_idempotent_fix_cycle hcyc_p
  obtain ⟨f, hf, hqf, hrf⟩ := exists_idempotent_fix_cycle₂ hcyc_qr
  obtain ⟨a, hpa⟩ := exists_semigroup_reaches_of_fix hpe hpq
  obtain ⟨b, hpb⟩ := exists_semigroup_reaches_of_fix hpe hpr
  obtain ⟨u₁, hqu₁, hru₁⟩ := exists_semigroup_reaches₂_of_fix hqf hrf hreach₁
  obtain ⟨u₂, hqu₂, hru₂⟩ := exists_semigroup_reaches₂_of_fix hqf hrf hreach₂
  have hrr₁ : Reaches A r r₁ := reaches₂_snd hreach₁
  have hrr₂ : Reaches A r r₂ := reaches₂_snd hreach₂
  have hl1 : sccOf A p q (transitionAct A r₁ e) = sccOf A p q r₁ :=
    lemma12_scc_idempotent_eq hap hbp hpq hpr he hpe hcyc_qr hcyc_pr₁ hrr₁
  have hl2 : sccOf A p q (transitionAct A r₂ e) = sccOf A p q r₂ :=
    lemma12_scc_idempotent_eq hap hbp hpq hpr he hpe hcyc_qr hcyc_pr₂ hrr₂
  -- Show `t := r₁ e a f = r₂ e a f` lies in both `targetSetT` sets
  let t₁ := transitionAct A r₁ (e * a * f)
  let t₂ := transitionAct A r₂ (e * a * f)
  have ht_eq : t₁ = t₂ := by
    calc
      t₁ = transitionAct A p (e * b * f * u₁ * e * a * f) := by
        simp only [t₁, transitionAct_mul, hpe, hpb, hrf, hru₁]
      _ = transitionAct A p (e * a * f * u₁ * e * b * f) := by rw [hbp e f b u₁ a he hf]
      _ = transitionAct A q₁ (e * b * f) := by
        simp only [transitionAct_mul, hpe, hpa, hqf, hqu₁]
      _ = transitionAct A p (e * a * f * u₂ * e * b * f) := by
        simp only [transitionAct_mul, hpe, hpa, hqf, hqu₂]
      _ = transitionAct A p (e * b * f * u₂ * e * a * f) := by rw [hbp e f a u₂ b he hf]
      _ = t₂ := by
        simp only [t₂, transitionAct_mul, hpe, hpb, hrf, hru₂]
  have hmem_target : ∀ s : σ, Reaches A r s →
      HasWitnessR A p q (transitionAct A s e) ∧
      transitionAct A s (e * a * f) ∈ targetSetT A p q (transitionAct A s e) := by
    intro s hrs
    have hcyc_pse : IsCycleState₂ A (p, transitionAct A s e) :=
      isCycleState₂_of_transitionAct_fix hpe (by rw [← transitionAct_mul, he.eq])
    have hrse : Reaches A r (transitionAct A s e) :=
      reaches_trans hrs (reaches_of_transitionAct A s e)
    have hw : HasWitnessR A p q (transitionAct A s e) := ⟨hcyc_pse, hpq, r, hcyc_qr, hpr, hrse⟩
    have hreach_pair : Reaches₂ A (p, transitionAct A s e) (q, transitionAct A s (e * a * f)) := by
      have hpaf : transitionAct A p (a * f) = q := by rw [transitionAct_mul, hpa, hqf]
      have hsaf : transitionAct A (transitionAct A s e) (a * f) =
          transitionAct A s (e * a * f) := by
        simp only [transitionAct_mul]
      simpa only [hpaf, hsaf] using reaches₂_of_transitionAct A p (transitionAct A s e) (a * f)
    have htf : transitionAct A (transitionAct A s (e * a * f)) f =
        transitionAct A s (e * a * f) := by
      simp only [← transitionAct_mul, mul_assoc, hf.eq]
    have hcyc_rt : IsCycleState₂ A (r, transitionAct A s (e * a * f)) :=
      isCycleState₂_of_transitionAct_fix hrf htf
    have hcyc_qt : IsCycleState₂ A (q, transitionAct A s (e * a * f)) :=
      isCycleState₂_of_transitionAct_fix hqf htf
    have hqt : Reaches A q (transitionAct A s (e * a * f)) :=
      lemma5_cycle_reaches_target hbp hcyc_pse hcyc_rt hreach_pair hpr hrse
    exact ⟨hw, hreach_pair, hqt, hcyc_qt⟩
  obtain ⟨hw₁, ht₁_mem⟩ := hmem_target r₁ hrr₁
  obtain ⟨hw₂, ht₂_mem⟩ := hmem_target r₂ hrr₂
  rw [← hl1, ← hl2]
  have ht₂_mem' : t₁ ∈ targetSetT A p q (transitionAct A r₂ e) := by
    rw [ht_eq]; exact ht₂_mem
  exact sccOf_eq_of_mem_both (lemma6_sccWellDefinedAt hbp _ _ _)
    (lemma6_sccWellDefinedAt hbp _ _ _) hw₁ hw₂ ht₁_mem ht₂_mem'

end Section3Lemmas

end Papers.arxiv_2011_06262
