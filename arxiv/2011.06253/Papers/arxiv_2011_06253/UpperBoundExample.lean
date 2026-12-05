module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. N. Trahtman, "Precise estimation on the
   order of local testability of deterministic finite automaton", arXiv:2011.06253,
   https://arxiv.org/abs/2011.06253. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_06253.BetaBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Sharpness of the Quadratic Upper Bound `(n^2 - n) / 2 + 1` (Section 6)

This module formalizes Section 6 of A. N. Trahtman, *"Precise estimation on the order of local
testability of deterministic finite automaton"* (`arXiv:2011.06253`, LNCS 1436, 1998):

* `UpperBoundSymbol n` and `upperBoundAutomaton n hn` (`n > 2`): Trahtman's `n`-state partial DFA
  `M` with alphabet `{a, b_{i,j} | 1 ≤ i ≤ n - 2, i < j ≤ n}` (`main.tex:824-836`).
* `lemma_6_1` (**Lemma 6.1**, `main.tex:841-845`): `upperBoundAutomaton n hn` is reduced, strongly
  connected, and locally testable.
* `lemma_6_2` (**Lemma 6.2**, `main.tex:887-890`): `ΓΓ` of `upperBoundAutomaton n hn` contains an
  `SCC`-restricted path of length `(n^2 - n) / 2 - 1`.
* `theorem_6_3` (**Theorem 6.3**, `main.tex:902-908`): `upperBoundAutomaton n hn` is precisely
  `((n^2 - n) / 2 + 1)`-testable.
* `theorem_6_4` (**Theorem 6.4**, `main.tex:921-925`): the precise upper bound on the order of
  local testability of `n`-state reduced locally testable DFAs is `(n^2 - n) / 2 + 1` for every
  `n ≥ 1` (handling `n = 1`, `n = 2`, and `n > 2`).
-/

public section

namespace Papers.arxiv_2011_06253

universe u v

/-! ## Automaton `M` for `n > 2` (`main.tex:824-836`) -/

/-- Input alphabet `Σ = {a, b_{i,j}}` (`0 ≤ i < j < n`, `i + 2 < n`, corresponding in 1-based
indexing to `1 ≤ i ≤ n - 2`, `i < j ≤ n`) for Trahtman's upper-bound automaton `M`. -/
inductive UpperBoundSymbol (n : ℕ) where
  | a : UpperBoundSymbol n
  | b (i j : Fin n) (hi : i.val + 2 < n) (hij : i < j) : UpperBoundSymbol n
  deriving DecidableEq

theorem upperBoundSymbol_finite (n : ℕ) : Finite (UpperBoundSymbol n) := by
  let f : UpperBoundSymbol n → Option (Fin n × Fin n)
    | .a => none
    | .b i j _ _ => some (i, j)
  refine Finite.of_injective f fun x y hxy => ?_
  cases x <;> cases y <;> simp only [f, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hxy
  · rfl
  · rcases hxy with ⟨rfl, rfl⟩
    rfl

/-- Trahtman's `n`-state partial DFA `M` (`n > 2`, `main.tex:824-836`), with states `Fin n`
representing `q_1, ..., q_n` via `i ↦ q_{i+1}`. -/
def upperBoundAutomaton (n : ℕ) (hn : 2 < n) : PartialDFA (UpperBoundSymbol n) (Fin n) where
  step q σ :=
    match σ with
    | .a => if q.val = 2 then some ⟨0, by omega⟩ else none
    | .b i j hi _ =>
      if hjn : j.val + 1 < n then
        if q = i then some i
        else if q = j then some ⟨j.val + 1, hjn⟩
        else none
      else
        if q = i then some ⟨i.val + 1, by omega⟩
        else if q = j then some ⟨i.val + 2, hi⟩
        else none
  start := ⟨0, by omega⟩
  accept := Set.univ

/-! ## Strong Connectivity, Reducedness, and Lemma 6.1 (`main.tex:841-845`) -/

private theorem upperBound_step_succ {n : ℕ} (hn : 2 < n) (k : ℕ) (hk : k + 1 < n) :
    (upperBoundAutomaton n hn).Reaches ⟨k, by omega⟩ ⟨k + 1, hk⟩ := by
  by_cases hk0 : k = 0
  · subst hk0
    let σ : UpperBoundSymbol n :=
      .b ⟨0, by omega⟩ ⟨n - 1, by omega⟩ (by omega) (Fin.mk_lt_mk.mpr (by omega))
    refine (upperBoundAutomaton n hn).reaches_of_step (a := σ) ?_
    have hnot : ¬ ((n - 1) + 1 < n) := by omega
    simp [upperBoundAutomaton, σ, hnot]
  · let σ : UpperBoundSymbol n :=
      .b ⟨0, by omega⟩ ⟨k, by omega⟩ (by omega) (Fin.mk_lt_mk.mpr (by omega))
    refine (upperBoundAutomaton n hn).reaches_of_step (a := σ) ?_
    have hne : (⟨k, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by
      intro h; simp [Fin.ext_iff] at h; omega
    simp [upperBoundAutomaton, σ, hk, hne]

private theorem upperBound_reaches_of_le {n : ℕ} (hn : 2 < n) {p q : Fin n} (hle : p.val ≤ q.val) :
    (upperBoundAutomaton n hn).Reaches p q := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  induction d generalizing p with
  | zero =>
    have hpq : p = q := Fin.ext (by omega)
    rw [hpq]; exact (upperBoundAutomaton n hn).reaches_refl q
  | succ d ih =>
    have hp1 : p.val + 1 < n := by have := q.isLt; omega
    exact (upperBoundAutomaton n hn).reaches_trans
      (upperBound_step_succ hn p.val hp1)
      (ih (p := ⟨p.val + 1, hp1⟩) (by dsimp; omega) (by dsimp; omega))

/-- The state transition graph `Γ` of `upperBoundAutomaton n hn` is strongly connected. -/
theorem upperBoundAutomaton_isStronglyConnected {n : ℕ} (hn : 2 < n) :
    (upperBoundAutomaton n hn).IsStronglyConnected := by
  rw [(upperBoundAutomaton n hn).isStronglyConnected_iff]
  have hlast_to_two : (upperBoundAutomaton n hn).Reaches ⟨n - 1, by omega⟩ ⟨2, hn⟩ := by
    let σ : UpperBoundSymbol n :=
      .b ⟨0, by omega⟩ ⟨n - 1, by omega⟩ (by omega) (Fin.mk_lt_mk.mpr (by omega))
    refine (upperBoundAutomaton n hn).reaches_of_step (a := σ) ?_
    have hnot : ¬ ((n - 1) + 1 < n) := by omega
    have hne : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by
      intro h; simp [Fin.ext_iff] at h; omega
    simp [upperBoundAutomaton, σ, hnot, hne]
  have htwo_to_zero : (upperBoundAutomaton n hn).Reaches ⟨2, hn⟩ ⟨0, by omega⟩ := by
    refine (upperBoundAutomaton n hn).reaches_of_step (a := UpperBoundSymbol.a) ?_
    simp [upperBoundAutomaton]
  intro p q
  have hp_last : (upperBoundAutomaton n hn).Reaches p ⟨n - 1, by omega⟩ :=
    upperBound_reaches_of_le hn (by dsimp; have := p.isLt; omega)
  have hzero_q : (upperBoundAutomaton n hn).Reaches ⟨0, by omega⟩ q :=
    upperBound_reaches_of_le hn (Nat.zero_le _)
  exact (upperBoundAutomaton n hn).reaches_trans hp_last
    ((upperBoundAutomaton n hn).reaches_trans hlast_to_two
      ((upperBoundAutomaton n hn).reaches_trans htwo_to_zero hzero_q))

/-- `upperBoundAutomaton n hn` is reduced (`IsReduced`). -/
theorem upperBoundAutomaton_isReduced {n : ℕ} (hn : 2 < n) :
    (upperBoundAutomaton n hn).IsReduced := by
  let A := upperBoundAutomaton n hn
  have hsc := upperBoundAutomaton_isStronglyConnected hn
  refine ⟨fun q => (A.reaches_iff).mp ((A.isStronglyConnected_iff).mp hsc A.start q), ?_,
    fun _ q => ⟨[], (A.mem_acceptsFrom_iff).mpr ⟨q, trivial, PartialDFA.evalFrom_nil _ _⟩⟩⟩
  intro p q hacc
  by_contra hne
  wlog hlt : p.val < q.val generalizing p q
  · exact this q p hacc.symm (Ne.symm hne) (by have := Fin.val_injective.ne hne; omega)
  have hsep : ∀ σ : UpperBoundSymbol n, (A.step p σ).isSome → A.step q σ = none → False := by
    intro σ hp hq
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hp
    have hin : [σ] ∈ A.acceptsFrom p :=
      (A.mem_acceptsFrom_iff).mpr ⟨r, trivial, by rw [A.evalFrom_singleton]; exact hr⟩
    rw [hacc, A.mem_acceptsFrom_iff] at hin
    rcases hin with ⟨r', _, hr'⟩
    rw [A.evalFrom_singleton, hq] at hr'
    cases hr'
  by_cases hqn : q.val + 1 < n
  · -- `p < q < n - 1`, so `p + 2 < n`: `b_{p, n - 1}` is defined on `p` and undefined on `q`.
    let σ : UpperBoundSymbol n :=
      .b p ⟨n - 1, by omega⟩ (by omega) (Fin.lt_def.mpr (by dsimp; omega))
    have hnot : ¬ ((n - 1) + 1 < n) := by omega
    have hqnep : q ≠ p := Ne.symm hne
    have hqnel : q ≠ ⟨n - 1, by omega⟩ := by intro h; simp [Fin.ext_iff] at h; omega
    exact hsep σ (by simp [A, upperBoundAutomaton, σ, hnot])
      (by simp [A, upperBoundAutomaton, σ, hnot, hqnep, hqnel])
  · -- `q = n - 1`.
    have hqeq : q.val = n - 1 := by have := q.isLt; omega
    by_cases hp2 : p.val + 2 < n
    · -- `p < n - 2`: `b_{p, p + 1}` is defined on `p` and undefined on `q = n - 1`.
      let σ : UpperBoundSymbol n :=
        .b p ⟨p.val + 1, by omega⟩ hp2 (Fin.lt_def.mpr (by dsimp; omega))
      have hqnep : q ≠ p := Ne.symm hne
      have hqnep1 : q ≠ ⟨p.val + 1, by omega⟩ := by intro h; simp [Fin.ext_iff] at h; omega
      exact hsep σ (by simp [A, upperBoundAutomaton, σ, hp2])
        (by simp [A, upperBoundAutomaton, σ, hp2, hqnep, hqnep1])
    · -- `p = n - 2`, `q = n - 1`: `b_{0, p}` is defined on `p` and undefined on `q = n - 1`.
      have hpeq : p.val = n - 2 := by omega
      let σ : UpperBoundSymbol n :=
        .b ⟨0, by omega⟩ p (by omega) (Fin.lt_def.mpr (by dsimp; omega))
      have hpn : p.val + 1 < n := by omega
      have hpne0 : p ≠ ⟨0, by omega⟩ := by intro h; simp [Fin.ext_iff] at h; omega
      have hqne0 : q ≠ ⟨0, by omega⟩ := by intro h; simp [Fin.ext_iff] at h; omega
      have hqnep : q ≠ p := Ne.symm hne
      exact hsep σ (by simp [A, upperBoundAutomaton, σ, hpn, hpne0])
        (by simp [A, upperBoundAutomaton, σ, hpn, hqne0, hqnep])

/-- Lexicographical potential `min(p, q) * n + max(p, q)` strictly increased by every edge of `ΓΓ`
in `upperBoundAutomaton n hn`. -/
private def lexPotential {n : ℕ} (p q : Fin n) : ℕ :=
  min p.val q.val * n + max p.val q.val

private theorem upperBound_step_strictlyIncreases_lexPotential {n : ℕ} (hn : 2 < n)
    {p q p' q' : Fin n} {σ : UpperBoundSymbol n} (hne : p ≠ q)
    (hp : (upperBoundAutomaton n hn).step p σ = some p')
    (hq : (upperBoundAutomaton n hn).step q σ = some q') :
    p' ≠ q' ∧ lexPotential p q < lexPotential p' q' := by
  cases σ with
  | a =>
    simp only [upperBoundAutomaton] at hp hq
    split at hp
    · split at hq
      · exfalso; exact hne (Fin.ext (by omega))
      · cases hq
    · cases hp
  | b i j hi hij =>
    have hij_val : i.val < j.val := hij
    have hcases : (p = i ∧ q = j) ∨ (p = j ∧ q = i) := by
      simp only [upperBoundAutomaton] at hp hq
      split at hp <;> split at hq
      · by_cases hpi : p = i
        · by_cases hqi : q = i
          · exact absurd (hpi.trans hqi.symm) hne
          · by_cases hqj : q = j
            · exact Or.inl ⟨hpi, hqj⟩
            · simp [hqi, hqj] at hq
        · by_cases hpj : p = j
          · by_cases hqi : q = i
            · exact Or.inr ⟨hpj, hqi⟩
            · by_cases hqj : q = j
              · exact absurd (hpj.trans hqj.symm) hne
              · simp [hqi, hqj] at hq
          · simp [hpi, hpj] at hp
      · omega
      · omega
      · by_cases hpi : p = i
        · by_cases hqi : q = i
          · exact absurd (hpi.trans hqi.symm) hne
          · by_cases hqj : q = j
            · exact Or.inl ⟨hpi, hqj⟩
            · simp [hqi, hqj] at hq
        · by_cases hpj : p = j
          · by_cases hqi : q = i
            · exact Or.inr ⟨hpj, hqi⟩
            · by_cases hqj : q = j
              · exact absurd (hpj.trans hqj.symm) hne
              · simp [hqi, hqj] at hq
          · simp [hpi, hpj] at hp
    have hinej : i ≠ j := ne_of_lt hij
    by_cases hjn : j.val + 1 < n
    · rcases hcases with ⟨hpi, hqj⟩ | ⟨hpj, hqi⟩
      · subst p; subst q
        simp only [upperBoundAutomaton, hjn, ↓reduceDIte, ↓reduceIte, hinej.symm,
          Option.some.injEq] at hp hq
        subst hp; subst hq
        refine ⟨by intro h; simp [Fin.ext_iff] at h; omega, ?_⟩
        dsimp only [lexPotential]
        rw [min_eq_left (Nat.le_of_lt hij_val), max_eq_right (Nat.le_of_lt hij_val),
          min_eq_left (by omega : i.val ≤ j.val + 1),
          max_eq_right (by omega : i.val ≤ j.val + 1)]
        omega
      · subst p; subst q
        simp only [upperBoundAutomaton, hjn, ↓reduceDIte, ↓reduceIte, hinej.symm,
          Option.some.injEq] at hp hq
        subst hp; subst hq
        refine ⟨by intro h; simp [Fin.ext_iff] at h; omega, ?_⟩
        dsimp only [lexPotential]
        rw [min_eq_right (Nat.le_of_lt hij_val), max_eq_left (Nat.le_of_lt hij_val),
          min_eq_right (by omega : i.val ≤ j.val + 1),
          max_eq_left (by omega : i.val ≤ j.val + 1)]
        omega
    · have hjeq : j.val = n - 1 := by have := j.isLt; omega
      rcases hcases with ⟨hpi, hqj⟩ | ⟨hpj, hqi⟩
      · subst p; subst q
        simp only [upperBoundAutomaton, hjn, ↓reduceDIte, ↓reduceIte, hinej.symm,
          Option.some.injEq] at hp hq
        subst hp; subst hq
        refine ⟨by intro h; simp [Fin.ext_iff] at h, ?_⟩
        dsimp only [lexPotential]
        rw [min_eq_left (Nat.le_of_lt hij_val), max_eq_right (Nat.le_of_lt hij_val),
          min_eq_left (by omega : i.val + 1 ≤ i.val + 2),
          max_eq_right (by omega : i.val + 1 ≤ i.val + 2)]
        have : (i.val + 1) * n = i.val * n + n := by rw [Nat.add_mul, Nat.one_mul]
        omega
      · subst p; subst q
        simp only [upperBoundAutomaton, hjn, ↓reduceDIte, ↓reduceIte, hinej.symm,
          Option.some.injEq] at hp hq
        subst hp; subst hq
        refine ⟨by intro h; simp [Fin.ext_iff] at h, ?_⟩
        dsimp only [lexPotential]
        rw [min_eq_right (Nat.le_of_lt hij_val), max_eq_left (Nat.le_of_lt hij_val),
          min_eq_right (by omega : i.val + 1 ≤ i.val + 2),
          max_eq_left (by omega : i.val + 1 ≤ i.val + 2)]
        have : (i.val + 1) * n = i.val * n + n := by rw [Nat.add_mul, Nat.one_mul]
        omega

private theorem upperBound_evalFrom_strictlyIncreases_lexPotential {n : ℕ} (hn : 2 < n)
    (w : List (UpperBoundSymbol n)) (hw : w ≠ []) {p q p' q' : Fin n} (hne : p ≠ q)
    (hp : (upperBoundAutomaton n hn).evalFrom p w = some p')
    (hq : (upperBoundAutomaton n hn).evalFrom q w = some q') :
    lexPotential p q < lexPotential p' q' := by
  induction w generalizing p q with
  | nil => exact absurd rfl hw
  | cons σ t ih =>
    rw [PartialDFA.evalFrom_cons] at hp hq
    cases hsp : (upperBoundAutomaton n hn).step p σ with
    | none => rw [hsp] at hp; cases hp
    | some p₁ =>
      cases hsq : (upperBoundAutomaton n hn).step q σ with
      | none => rw [hsq] at hq; cases hq
      | some q₁ =>
        rw [hsp, Option.bind_some] at hp
        rw [hsq, Option.bind_some] at hq
        obtain ⟨hne₁, hinc₁⟩ := upperBound_step_strictlyIncreases_lexPotential hn hne hsp hsq
        cases t with
        | nil =>
          rw [PartialDFA.evalFrom_nil] at hp hq
          rw [← Option.some.inj hp, ← Option.some.inj hq]
          exact hinc₁
        | cons σ' t' =>
          exact lt_trans hinc₁ (ih (List.cons_ne_nil σ' t') hne₁ hp hq)

/-- **Lemma 6.1 (`main.tex:841-845`)**: the state transition graph `Γ` of `upperBoundAutomaton n hn`
is strongly connected, and `upperBoundAutomaton n hn` is locally testable. -/
theorem lemma_6_1 {n : ℕ} (hn : 2 < n) :
    (upperBoundAutomaton n hn).IsStronglyConnected ∧
    (upperBoundAutomaton n hn).IsLocallyTestableAutomaton := by
  have hsc := upperBoundAutomaton_isStronglyConnected hn
  have hred := upperBoundAutomaton_isReduced hn
  refine ⟨hsc, (isLocallyTestableAutomaton_iff_semigroup hred).mpr ?_⟩
  rw [isLocallyTestable_iff_twoTuple_acyclic_of_stronglyConnected hsc]
  intro v hin
  obtain ⟨s, hs1, hs2⟩ := ((upperBoundAutomaton n hn).inTwoTupleSCC_iff).mp hin
  have hs1' : (upperBoundAutomaton n hn).evalFrom v.fst (semigpWord s) = some v.fst := by
    rw [evalFrom_semigpWord]; exact ((upperBoundAutomaton n hn).hasRightUnit_iff).mp hs1
  have hs2' : (upperBoundAutomaton n hn).evalFrom v.snd (semigpWord s) = some v.snd := by
    rw [evalFrom_semigpWord]; exact ((upperBoundAutomaton n hn).hasRightUnit_iff).mp hs2
  have hne : v.fst ≠ v.snd := (((upperBoundAutomaton n hn).strictlyReaches_iff).mp v.reaches).2
  have hlt := upperBound_evalFrom_strictlyIncreases_lexPotential hn (semigpWord s)
    (semigpWord_ne_nil s) hne hs1' hs2'
  exact lt_irrefl _ hlt

/-! ## Lemma 6.2 (`main.tex:887-890`) -/

/-- Remaining steps along the lexicographic chain `(0, 1) → ... → (n - 2, n - 1)` from `(p, q)`. -/
private def remSteps (n p q : ℕ) : ℕ :=
  (n - 1 - q) + (n - 1 - p) * (n - 2 - p) / 2

private theorem remSteps_step_row {n p q : ℕ} (hq : q + 1 < n) :
    remSteps n p q = remSteps n p (q + 1) + 1 := by
  unfold remSteps
  omega

private theorem remSteps_step_wrap {n p : ℕ} (hp : p + 2 < n) :
    remSteps n p (n - 1) = remSteps n (p + 1) (p + 2) + 1 := by
  unfold remSteps
  have h1 : n - 1 - (n - 1) = 0 := Nat.sub_self _
  set m := n - 3 - p
  have ha : n - 1 - p = m + 2 := by omega
  have hb : n - 2 - p = m + 1 := by omega
  have hc : n - 1 - (p + 2) = m := by omega
  have hd : n - 1 - (p + 1) = m + 1 := by omega
  have he : n - 2 - (p + 1) = m := by omega
  rw [h1, ha, hb, hc, hd, he]
  have hnum : (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
  rw [hnum, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
  omega

private theorem remSteps_start {n : ℕ} (hn : 2 < n) :
    remSteps n 0 1 = (n ^ 2 - n) / 2 - 1 := by
  unfold remSteps
  set m := n - 3
  have hn_eq : n = m + 3 := by omega
  have h1 : n - 1 - 1 = m + 1 := by omega
  have h2 : n - 1 - 0 = m + 2 := by omega
  have h3 : n - 2 - 0 = m + 1 := by omega
  rw [h1, h2, h3]
  have hsq : n ^ 2 - n = (m + 2) * (m + 1) + 2 * (m + 2) := by
    rw [hn_eq]
    exact Nat.sub_eq_of_eq_add (by ring)
  rw [hsq, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
  omega

/-- Prepend a single step to a `TwoTuplePath`. -/
private def prependTwoTupleStep {α : Type*} {Q : Type*} {A : PartialDFA α Q}
    {p q : Q} (hsr : A.StrictlyReaches p q) (σ : α) (Ψ : PartialDFA.TwoTuplePath A)
    (hp : A.step p σ = some Ψ.start.fst) (hq : A.step q σ = some Ψ.start.snd) :
    PartialDFA.TwoTuplePath A where
  start := ⟨p, q, hsr⟩
  word := σ :: Ψ.word
  valid i hi := by
    cases i with
    | zero => exact ⟨p, q, PartialDFA.evalFrom_nil _ _, PartialDFA.evalFrom_nil _ _, hsr⟩
    | succ i =>
      have hi' : i ≤ Ψ.word.length := by simp at hi; omega
      obtain ⟨u, v, hu, hv, huv⟩ := Ψ.valid i hi'
      refine ⟨u, v, ?_, ?_, huv⟩
      · simp only [List.take_succ_cons, PartialDFA.evalFrom_cons, hp, Option.bind_some, hu]
      · simp only [List.take_succ_cons, PartialDFA.evalFrom_cons, hq, Option.bind_some, hv]

private theorem exists_lex_path {n : ℕ} (hn : 2 < n) (d : ℕ) :
    ∀ (p q : Fin n), p < q → remSteps n p.val q.val = d →
      ∃ Φ : PartialDFA.TwoTuplePath (upperBoundAutomaton n hn),
        Φ.start.fst = p ∧ Φ.start.snd = q ∧ Φ.length = d := by
  let A := upperBoundAutomaton n hn
  have hsc := upperBoundAutomaton_isStronglyConnected hn
  have hsr : ∀ p q : Fin n, p < q → A.StrictlyReaches p q := fun p q hpq =>
    (A.strictlyReaches_iff).mpr ⟨(A.isStronglyConnected_iff).mp hsc p q, ne_of_lt hpq⟩
  induction d with
  | zero =>
    intro p q hpq _
    exact ⟨PartialDFA.TwoTuplePath.nil ⟨p, q, hsr p q hpq⟩,
      by simp [PartialDFA.TwoTuplePath.nil_start],
      by simp [PartialDFA.TwoTuplePath.nil_start],
      by simp [PartialDFA.TwoTuplePath.nil_length]⟩
  | succ d ih =>
    intro p q hpq hrem
    have hp2 : p.val + 2 < n := by
      by_contra hge
      have hpeq : p.val = n - 2 := by have := q.isLt; have : p.val < q.val := hpq; omega
      have hqeq : q.val = n - 1 := by have := q.isLt; have : p.val < q.val := hpq; omega
      unfold remSteps at hrem
      rw [hpeq, hqeq] at hrem
      simp at hrem
    let σ : UpperBoundSymbol n := .b p q hp2 hpq
    by_cases hqn : q.val + 1 < n
    · have hrem' : remSteps n p.val (q.val + 1) = d := by
        have := remSteps_step_row (p := p.val) hqn; omega
      let q' : Fin n := ⟨q.val + 1, hqn⟩
      have hpq' : p < q' := Fin.lt_def.mpr (by dsimp [q']; have : p.val < q.val := hpq; omega)
      obtain ⟨Ψ, hΨ1, hΨ2, hΨlen⟩ := ih p q' hpq' hrem'
      have hne : q ≠ p := ne_of_gt hpq
      have hsp : A.step p σ = some Ψ.start.fst := by
        rw [hΨ1]; simp [A, upperBoundAutomaton, σ, hqn]
      have hsq : A.step q σ = some Ψ.start.snd := by
        rw [hΨ2]; simp [A, upperBoundAutomaton, σ, hqn, hne, q']
      let Φ := prependTwoTupleStep (hsr p q hpq) σ Ψ hsp hsq
      refine ⟨Φ, rfl, rfl, ?_⟩
      rw [Φ.length_eq, ← hΨlen, Ψ.length_eq]; rfl
    · have hqeq : q.val = n - 1 := by have := q.isLt; omega
      have hrem' : remSteps n (p.val + 1) (p.val + 2) = d := by
        have := remSteps_step_wrap hp2; rw [hqeq] at hrem; omega
      let p' : Fin n := ⟨p.val + 1, by omega⟩
      let q' : Fin n := ⟨p.val + 2, hp2⟩
      have hpq' : p' < q' := Fin.lt_def.mpr (by dsimp [p', q']; omega)
      obtain ⟨Ψ, hΨ1, hΨ2, hΨlen⟩ := ih p' q' hpq' hrem'
      have hne : q ≠ p := ne_of_gt hpq
      have hsp : A.step p σ = some Ψ.start.fst := by
        rw [hΨ1]; simp [A, upperBoundAutomaton, σ, hqn, p']
      have hsq : A.step q σ = some Ψ.start.snd := by
        rw [hΨ2]; simp [A, upperBoundAutomaton, σ, hqn, hne, q']
      let Φ := prependTwoTupleStep (hsr p q hpq) σ Ψ hsp hsq
      refine ⟨Φ, rfl, rfl, ?_⟩
      rw [Φ.length_eq, ← hΨlen, Ψ.length_eq]; rfl

/-- **Lemma 6.2 (`main.tex:887-890`)**: on the 2-tuple graph `ΓΓ` of `upperBoundAutomaton n hn`
(`n > 2`), there exists an `SCC`-restricted path of length `(n^2 - n) / 2 - 1`. -/
theorem lemma_6_2 {n : ℕ} (hn : 2 < n) :
    ∃ Φ : PartialDFA.TwoTuplePath (upperBoundAutomaton n hn),
      Φ.IsSCCRestrictedPath ∧ Φ.length = (n ^ 2 - n) / 2 - 1 := by
  let p0 : Fin n := ⟨0, by omega⟩
  let p1 : Fin n := ⟨1, by omega⟩
  have hp01 : p0 < p1 := Fin.lt_def.mpr (by dsimp [p0, p1]; omega)
  obtain ⟨Φ, _, _, hlen⟩ := exists_lex_path hn ((n ^ 2 - n) / 2 - 1) p0 p1 hp01 (remSteps_start hn)
  have hsc := upperBoundAutomaton_isStronglyConnected hn
  refine ⟨Φ, ?_, hlen⟩
  rw [PartialDFA.TwoTuplePath.isSCCRestrictedPath_iff]
  intro i hi
  exact ⟨((upperBoundAutomaton n hn).sameSCC_iff).mpr
      ⟨((upperBoundAutomaton n hn).isStronglyConnected_iff).mp hsc _ _,
       ((upperBoundAutomaton n hn).isStronglyConnected_iff).mp hsc _ _⟩,
    ((upperBoundAutomaton n hn).sameSCC_iff).mpr
      ⟨((upperBoundAutomaton n hn).isStronglyConnected_iff).mp hsc _ _,
       ((upperBoundAutomaton n hn).isStronglyConnected_iff).mp hsc _ _⟩⟩

/-! ## Theorems 6.3 and 6.4 (`main.tex:902-929`) -/

/-- **Theorem 6.3 (`main.tex:902-908`)**: for every `n > 2`, `upperBoundAutomaton n hn` is reduced,
locally testable, and precisely `((n^2 - n) / 2 + 1)`-testable, attaining the upper bound of
Theorem 5.2. -/
theorem theorem_6_3 {n : ℕ} (hn : 2 < n) :
    (upperBoundAutomaton n hn).IsReduced ∧
    (upperBoundAutomaton n hn).IsLocallyTestableAutomaton ∧
    PartialDFA.IsPreciselyKTestable ((n ^ 2 - n) / 2 + 1) (upperBoundAutomaton n hn) := by
  have hred := upperBoundAutomaton_isReduced hn
  have hlt := (lemma_6_1 hn).2
  have hge2 : 2 ≤ (n ^ 2 - n) / 2 + 1 := by
    have h1 : n ^ 2 = n * n := Nat.pow_two n
    have h2 : 3 * n ≤ n * n := Nat.mul_le_mul_right n hn
    omega
  refine ⟨hred, hlt, (PartialDFA.isPreciselyKTestable_iff_of_ge_two hge2 _).mpr ⟨?_, ?_⟩⟩
  · have h52 := (theorem_5_2_automaton hred hlt).2
    simpa [Fintype.card_fin] using h52
  · obtain ⟨Φ, hres, hlen⟩ := lemma_6_2 hn
    have hnot := lemma_3_4_automaton hred hlt (by omega : 1 ≤ (n ^ 2 - n) / 2) Φ hres
      (by omega)
    simpa using hnot

/-- Trivial 1-state complete reduced 1-testable DFA (base case `n = 1` of Theorem 6.4). -/
def oneStateTrivialAutomaton : PartialDFA Unit (Fin 1) where
  step _ _ := some 0
  start := 0
  accept := Set.univ

/-- 2-state complete reduced right-zero DFA (`n = 2` case of Theorem 6.4, precisely 2-testable). -/
def twoStateRightZeroAutomaton : PartialDFA (Fin 2) (Fin 2) where
  step _ a := some a
  start := 0
  accept := { q | q = 1 }

private theorem oneStateTrivialAutomaton_spec :
    oneStateTrivialAutomaton.IsReduced ∧
    oneStateTrivialAutomaton.IsLocallyTestableAutomaton ∧
    PartialDFA.IsPreciselyKTestable 1 oneStateTrivialAutomaton := by
  have hcomp : oneStateTrivialAutomaton.IsComplete :=
    (oneStateTrivialAutomaton.isComplete_iff).mpr (fun _ _ => rfl)
  have hred : oneStateTrivialAutomaton.IsReduced :=
    ⟨fun q => ⟨[], by
        rw [PartialDFA.evalFrom_nil]; exact congrArg some (Subsingleton.elim _ q)⟩,
     fun p q _ => Subsingleton.elim p q,
     fun h => absurd hcomp h⟩
  have hk1 : PartialDFA.IsKTestableAutomaton 1 oneStateTrivialAutomaton := by
    rw [PartialDFA.isKTestableAutomaton_iff, isKTestableLanguage_iff]
    refine ⟨le_rfl, fun u v _ => ?_⟩
    have hall : ∀ w : List Unit, w ∈ oneStateTrivialAutomaton.accepts := by
      intro w
      rw [oneStateTrivialAutomaton.mem_accepts_iff, oneStateTrivialAutomaton.eval_eq_evalFrom]
      refine ⟨0, trivial, ?_⟩
      induction w with
      | nil => exact PartialDFA.evalFrom_nil _ _
      | cons a t ih => rw [PartialDFA.evalFrom_cons]; exact ih
    simp [hall]
  have hprec : PartialDFA.IsPreciselyKTestable 1 oneStateTrivialAutomaton := by
    rw [PartialDFA.isPreciselyKTestable_iff]
    exact ⟨hk1, fun m hm1 hm2 => by omega⟩
  exact ⟨hred, oneStateTrivialAutomaton.isLocallyTestableAutomaton_iff.mpr ⟨1, hk1⟩, hprec⟩

private theorem twoStateRightZero_evalFrom (q : Fin 2) (w : List (Fin 2)) (hw : w ≠ []) :
    twoStateRightZeroAutomaton.evalFrom q w = some (w.getLast hw) := by
  induction w using List.reverseRecOn with
  | nil => exact absurd rfl hw
  | append_singleton w' a _ =>
    rw [PartialDFA.evalFrom_append]
    have hcomp : twoStateRightZeroAutomaton.IsComplete :=
      (twoStateRightZeroAutomaton.isComplete_iff).mpr (fun _ _ => rfl)
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp
      (twoStateRightZeroAutomaton.evalFrom_isSome_of_isComplete hcomp q w')
    rw [hr, Option.bind_some, PartialDFA.evalFrom_singleton]
    simp [twoStateRightZeroAutomaton]

private theorem twoStateRightZeroAutomaton_spec :
    twoStateRightZeroAutomaton.IsReduced ∧
    twoStateRightZeroAutomaton.IsLocallyTestableAutomaton ∧
    PartialDFA.IsPreciselyKTestable 2 twoStateRightZeroAutomaton := by
  let B := twoStateRightZeroAutomaton
  have hcomp : B.IsComplete := (B.isComplete_iff).mpr (fun _ _ => rfl)
  have hred : B.IsReduced := by
    refine ⟨fun q => ?_, fun p q hacc => ?_, fun h => absurd hcomp h⟩
    · fin_cases q
      · exact ⟨[], PartialDFA.evalFrom_nil _ _⟩
      · exact ⟨[1], by simp [B, twoStateRightZeroAutomaton, PartialDFA.evalFrom_cons]⟩
    · fin_cases p <;> fin_cases q <;> dsimp only at hacc ⊢
      · exfalso
        change B.acceptsFrom 0 = B.acceptsFrom 1 at hacc
        have hin : [] ∈ B.acceptsFrom 1 := (B.mem_acceptsFrom_iff).mpr
          ⟨1, rfl, PartialDFA.evalFrom_nil _ _⟩
        rw [← hacc, B.mem_acceptsFrom_iff] at hin
        rcases hin with ⟨r, hr, h0⟩
        rw [PartialDFA.evalFrom_nil] at h0
        have hr0 : r = 0 := (Option.some.inj h0).symm
        have hr1 : r = 1 := hr
        exact absurd (hr0.symm.trans hr1) (by decide)
      · exfalso
        change B.acceptsFrom 1 = B.acceptsFrom 0 at hacc
        have hin : [] ∈ B.acceptsFrom 1 := (B.mem_acceptsFrom_iff).mpr
          ⟨1, rfl, PartialDFA.evalFrom_nil _ _⟩
        rw [hacc, B.mem_acceptsFrom_iff] at hin
        rcases hin with ⟨r, hr, h0⟩
        rw [PartialDFA.evalFrom_nil] at h0
        have hr0 : r = 0 := (Option.some.inj h0).symm
        have hr1 : r = 1 := hr
        exact absurd (hr0.symm.trans hr1) (by decide)
  have hmem_iff : ∀ (w : List (Fin 2)) (hw : w ≠ []), w ∈ B.accepts ↔ w.getLast hw = 1 := by
    intro w hw
    rw [B.mem_accepts_iff, B.eval_eq_evalFrom, twoStateRightZero_evalFrom B.start w hw]
    constructor
    · rintro ⟨r, hr, hlast⟩
      have hr1 : r = 1 := hr
      exact (Option.some.inj hlast).trans hr1
    · intro hlast
      exact ⟨1, rfl, congrArg some hlast⟩
  have hk2 : PartialDFA.IsKTestableAutomaton 2 B := by
    rw [PartialDFA.isKTestableAutomaton_iff, isKTestableLanguage_iff]
    refine ⟨by omega, fun u v hloc => ?_⟩
    set lu := freeWordToList u
    set lv := freeWordToList v
    have hlu : lu ≠ [] := freeWordToList_ne_nil u
    have hlv : lv ≠ [] := freeWordToList_ne_nil v
    have hsuf := (locallyEquiv_iff.mp hloc).2.1
    rw [wordSuffix_eq_drop, wordSuffix_eq_drop] at hsuf
    have hdrop : ∀ (l : List (Fin 2)) (hl : l ≠ []), l.drop (l.length - 1) = [l.getLast hl] := by
      intro l hl
      cases l using List.reverseRecOn with
      | nil => exact absurd rfl hl
      | append_singleton l' a => simp
    rw [hdrop lu hlu, hdrop lv hlv] at hsuf
    have hlast : lu.getLast hlu = lv.getLast hlv := (List.cons.inj hsuf).1
    rw [hmem_iff lu hlu, hmem_iff lv hlv, hlast]
  have hnot1 : ¬ PartialDFA.IsKTestableAutomaton 1 B := by
    intro h1
    rw [PartialDFA.isKTestableAutomaton_iff, isKTestableLanguage_iff] at h1
    let u := freeWordOfList ([0, 1] : List (Fin 2)) (by simp)
    let v := freeWordOfList ([1, 0] : List (Fin 2)) (by simp)
    have hloc : LocallyEquiv 1 (freeWordToList u) (freeWordToList v) := by
      rw [locallyEquiv_iff]
      refine ⟨by simp [u, v, wordPrefix_eq_take], by simp [u, v, wordSuffix_eq_drop], ?_⟩
      ext f
      simp only [u, v, freeWordToList_ofList, mem_wordFactors_iff]
      constructor <;> rintro ⟨hflen, l₁, l₂, heq⟩
      · rcases List.length_eq_one_iff.mp hflen with ⟨a, rfl⟩
        cases l₁ with
        | nil =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
          rcases heq with ⟨rfl, _⟩
          exact ⟨rfl, [1], [], rfl⟩
        | cons c₁ l₁ =>
          cases l₁ with
          | nil =>
            simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
            rcases heq with ⟨_, rfl, _⟩
            exact ⟨rfl, [], [0], rfl⟩
          | cons c₂ l₁ =>
            have := congrArg List.length heq; simp at this
      · rcases List.length_eq_one_iff.mp hflen with ⟨a, rfl⟩
        cases l₁ with
        | nil =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
          rcases heq with ⟨rfl, _⟩
          exact ⟨rfl, [0], [], rfl⟩
        | cons c₁ l₁ =>
          cases l₁ with
          | nil =>
            simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
            rcases heq with ⟨_, rfl, _⟩
            exact ⟨rfl, [], [1], rfl⟩
          | cons c₂ l₁ =>
            have := congrArg List.length heq; simp at this
    have heqv := h1.2 u v hloc
    rw [hmem_iff (freeWordToList u) (freeWordToList_ne_nil u),
      hmem_iff (freeWordToList v) (freeWordToList_ne_nil v)] at heqv
    have hu : (freeWordToList u).getLast (freeWordToList_ne_nil u) = 1 := by simp [u]
    have hv := heqv.mp hu
    simp [v] at hv
  exact ⟨hred, B.isLocallyTestableAutomaton_iff.mpr ⟨2, hk2⟩,
    (PartialDFA.isPreciselyKTestable_iff_of_ge_two le_rfl B).mpr ⟨hk2, hnot1⟩⟩

/-- **Theorem 6.4 (`main.tex:921-925`)**: the precise upper bound on the order of local testability
of deterministic finite locally testable reduced automata with `n` states (`n ≥ 1`) is
`(n^2 - n) / 2 + 1`: every such automaton is `((n^2 - n) / 2 + 1)`-testable, and for every `n ≥ 1`
there exists a finite-alphabet reduced locally testable `n`-state DFA that is precisely
`((n^2 - n) / 2 + 1)`-testable. -/
theorem theorem_6_4 {n : ℕ} (hn : 1 ≤ n) :
    (∀ {α : Type u} {Q : Type v} [Fintype Q] (A : PartialDFA α Q),
      Fintype.card Q = n → A.IsReduced → A.IsLocallyTestableAutomaton →
        PartialDFA.IsKTestableAutomaton ((n ^ 2 - n) / 2 + 1) A) ∧
    (∃ (α : Type) (_ : Finite α) (A : PartialDFA α (Fin n)),
      A.IsReduced ∧ A.IsLocallyTestableAutomaton ∧
        PartialDFA.IsPreciselyKTestable ((n ^ 2 - n) / 2 + 1) A) := by
  constructor
  · intro α Q _ A hcard hred hlt
    have h52 := (theorem_5_2 ((isLocallyTestableAutomaton_iff_semigroup hred).mp hlt)).2
    rwa [hcard] at h52
  · by_cases hn1 : n = 1
    · subst hn1
      obtain ⟨hred, hlt, hprec⟩ := oneStateTrivialAutomaton_spec
      exact ⟨Unit, inferInstance, oneStateTrivialAutomaton, hred, hlt, hprec⟩
    · by_cases hn2 : n = 2
      · subst hn2
        obtain ⟨hred, hlt, hprec⟩ := twoStateRightZeroAutomaton_spec
        exact ⟨Fin 2, inferInstance, twoStateRightZeroAutomaton, hred, hlt, hprec⟩
      · have hgt2 : 2 < n := by omega
        obtain ⟨hred, hlt, hprec⟩ := theorem_6_3 hgt2
        exact ⟨UpperBoundSymbol n, upperBoundSymbol_finite n, upperBoundAutomaton n hgt2,
          hred, hlt, hprec⟩

end Papers.arxiv_2011_06253
