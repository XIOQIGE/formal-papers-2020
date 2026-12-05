module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac DeJager, Madeleine Naquin, Frank
   Seidl, Paul Drube, "Colored Motzkin Paths of Higher Order", arXiv:2012.14947,
   https://arxiv.org/abs/2012.14947. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_14947.ColoredMotzkin

import Mathlib.Data.Fintype.Vector
import Mathlib.Tactic.Ring

/-!
# Peak-Restricted $(k, a)$-Generalized Dyck Paths: Parity $0$

This module formalizes peak-restricted $(k, a)$-generalized Dyck paths and the peak-parity-$0$
results of Subsection 3.3 of *Colored Motzkin Paths of Higher Order* (`arXiv:2012.14947`),
together with an explicit counterexample and sharp repair for Theorem 3.8.

## Main declarations

- `peakParityStepDelta`, `validPeakParityKDyckFrom`, `peakParityEndHeight`,
  `PeakParityKDyckPath`, `peakParityKDyckCount`: peak-restricted $(k, a)$-generalized Dyck paths
  of semilength $n$, semiheight $m$, and peak parity $p$, and their cardinalities
  $\lvert \mathcal{D}_{n,m}^{k,a}(p) \rvert$.
- `peakParityZeroAlpha`, `peakParityZeroBeta`, `peakParityZeroEquiv`, `peakParityKDyckCount_zero`:
  sharp repair of Theorem 3.8 via an explicit step-block bijection
  $\mathcal{M}_{n,m}^{k-1}(\vec{\alpha}, \vec{1}) \simeq \mathcal{D}_{n,m}^{k,a}(0)$ with
  $\alpha_i = 1 \iff i \ge k - 1 - a$.
- `erratum_thm_3_8_counterexample`: counterexample refuting the source paper's reversed boundary
  condition $\alpha_i = 1 \iff i < a$.
- `peakParityKDyckCount_zero_zero`: Corollary 3.9 ($a = 0$ specialization).

## Source correspondence

Compiled source `main.tex` (`arXiv:2012.14947`), Subsection
:
- Theorem : `peakParityZeroEquiv`, `peakParityKDyckCount_zero`,
  `erratum_thm_3_8_counterexample`.
- Corollary : `peakParityKDyckCount_zero_zero`.
-/

public section

namespace Papers.arxiv_2012_14947

open Finset

/-! ### Peak-Restricted $(k, a)$-Generalized Dyck Paths -/

/-- Vertical displacement of a $k$-Dyck step: `+1` for $U = (1, 1)$ (`true`) and `1 - k` for
$D_{k-1} = (1, 1 - k)$ (`false`). -/
@[expose] def peakParityStepDelta (k : ℕ) (b : Bool) : ℤ :=
  if b then 1 else 1 - (k : ℤ)

@[simp]
theorem peakParityStepDelta_true (k : ℕ) : peakParityStepDelta k true = 1 := rfl

@[simp]
theorem peakParityStepDelta_false (k : ℕ) : peakParityStepDelta k false = 1 - (k : ℤ) := rfl

/-- `validPeakParityKDyckFrom k a p y target steps` holds when a walk using steps `true` ($U$)
and `false` ($D_{k-1}$) starts at height `y : ℤ`, stays weakly above `-(a : ℤ)` at every vertex,
ends at height `target : ℤ`, and satisfies `(h_peak) % k = p % k` at every peak
`true :: false :: _`. -/
@[expose] def validPeakParityKDyckFrom (k a p : ℕ) : ℤ → ℤ → List Bool → Prop
  | y, target, [] => -(a : ℤ) ≤ y ∧ y = target
  | y, target, true :: false :: rest =>
    -(a : ℤ) ≤ y ∧
    -(a : ℤ) ≤ y + 1 ∧
    (y + 1) % (k : ℤ) = (p : ℤ) % (k : ℤ) ∧
    validPeakParityKDyckFrom k a p (y + 1 + (1 - (k : ℤ))) target rest
  | y, target, b :: rest =>
    -(a : ℤ) ≤ y ∧
    validPeakParityKDyckFrom k a p (y + peakParityStepDelta k b) target rest

instance instDecidableValidPeakParityKDyckFrom (k a p : ℕ) :
    ∀ (y target : ℤ) (steps : List Bool),
      Decidable (validPeakParityKDyckFrom k a p y target steps)
  | y, target, [] =>
    @instDecidableAnd _ _ (inferInstanceAs (Decidable (-(a : ℤ) ≤ y)))
      (inferInstanceAs (Decidable (y = target)))
  | y, target, true :: false :: rest =>
    @instDecidableAnd _ _ (inferInstanceAs (Decidable (-(a : ℤ) ≤ y)))
      (@instDecidableAnd _ _ (inferInstanceAs (Decidable (-(a : ℤ) ≤ y + 1)))
        (@instDecidableAnd _ _
          (inferInstanceAs (Decidable ((y + 1) % (k : ℤ) = (p : ℤ) % (k : ℤ))))
          (instDecidableValidPeakParityKDyckFrom k a p (y + 1 + (1 - (k : ℤ))) target rest)))
  | y, target, true :: [] =>
    @instDecidableAnd _ _ (inferInstanceAs (Decidable (-(a : ℤ) ≤ y)))
      (instDecidableValidPeakParityKDyckFrom k a p (y + peakParityStepDelta k true) target [])
  | y, target, true :: true :: rest =>
    @instDecidableAnd _ _ (inferInstanceAs (Decidable (-(a : ℤ) ≤ y)))
      (instDecidableValidPeakParityKDyckFrom k a p (y + peakParityStepDelta k true) target
        (true :: rest))
  | y, target, false :: rest =>
    @instDecidableAnd _ _ (inferInstanceAs (Decidable (-(a : ℤ) ≤ y)))
      (instDecidableValidPeakParityKDyckFrom k a p (y + peakParityStepDelta k false) target rest)

@[simp]
theorem validPeakParityKDyckFrom_nil (k a p : ℕ) (y target : ℤ) :
    validPeakParityKDyckFrom k a p y target [] ↔ -(a : ℤ) ≤ y ∧ y = target := Iff.rfl

@[simp]
theorem validPeakParityKDyckFrom_cons_false (k a p : ℕ) (y target : ℤ) (rest : List Bool) :
    validPeakParityKDyckFrom k a p y target (false :: rest) ↔
      -(a : ℤ) ≤ y ∧ validPeakParityKDyckFrom k a p (y + (1 - (k : ℤ))) target rest := Iff.rfl

@[simp]
theorem validPeakParityKDyckFrom_singleton_true (k a p : ℕ) (y target : ℤ) :
    validPeakParityKDyckFrom k a p y target [true] ↔
      -(a : ℤ) ≤ y ∧ validPeakParityKDyckFrom k a p (y + 1) target [] := Iff.rfl

@[simp]
theorem validPeakParityKDyckFrom_cons_true_true (k a p : ℕ) (y target : ℤ) (rest : List Bool) :
    validPeakParityKDyckFrom k a p y target (true :: true :: rest) ↔
      -(a : ℤ) ≤ y ∧ validPeakParityKDyckFrom k a p (y + 1) target (true :: rest) := Iff.rfl

@[simp]
theorem validPeakParityKDyckFrom_cons_true_false (k a p : ℕ) (y target : ℤ) (rest : List Bool) :
    validPeakParityKDyckFrom k a p y target (true :: false :: rest) ↔
      -(a : ℤ) ≤ y ∧ -(a : ℤ) ≤ y + 1 ∧ (y + 1) % (k : ℤ) = (p : ℤ) % (k : ℤ) ∧
        validPeakParityKDyckFrom k a p (y + 1 + (1 - (k : ℤ))) target rest := Iff.rfl

theorem validPeakParityKDyckFrom_cons_true_of_not_head_false (k a p : ℕ) (y target : ℤ)
    (rest : List Bool) (h : ∀ r, rest ≠ false :: r) :
    validPeakParityKDyckFrom k a p y target (true :: rest) ↔
      -(a : ℤ) ≤ y ∧ validPeakParityKDyckFrom k a p (y + 1) target rest := by
  cases rest with
  | nil => rfl
  | cons b r =>
    cases b with
    | false => exact absurd rfl (h r)
    | true => rfl

/-- Any valid peak-restricted $k$-Dyck walk starts at height at least `-a`. -/
theorem validPeakParityKDyckFrom_start_ge {k a p : ℕ} :
    ∀ {y target : ℤ} {steps : List Bool},
      validPeakParityKDyckFrom k a p y target steps → -(a : ℤ) ≤ y
  | _, _, [], h => h.1
  | _, _, true :: false :: _, h => h.1
  | _, _, true :: [], h => h.1
  | _, _, true :: true :: _, h => h.1
  | _, _, false :: _, h => h.1

/-- Endpoint height of a peak-restricted $k$-Dyck step sequence starting at height `y : ℤ`. -/
@[expose] def peakParityEndHeight (k : ℕ) : ℤ → List Bool → ℤ
  | y, [] => y
  | y, b :: rest => peakParityEndHeight k (y + peakParityStepDelta k b) rest

@[simp]
theorem peakParityEndHeight_nil (k : ℕ) (y : ℤ) : peakParityEndHeight k y [] = y := rfl

@[simp]
theorem peakParityEndHeight_cons (k : ℕ) (y : ℤ) (b : Bool) (rest : List Bool) :
    peakParityEndHeight k y (b :: rest) =
      peakParityEndHeight k (y + peakParityStepDelta k b) rest := rfl

theorem peakParityEndHeight_append (k : ℕ) (y : ℤ) (l₁ l₂ : List Bool) :
    peakParityEndHeight k y (l₁ ++ l₂) =
      peakParityEndHeight k (peakParityEndHeight k y l₁) l₂ := by
  induction l₁ generalizing y with
  | nil => rfl
  | cons b l₁ ih => simp [ih]

theorem peakParityEndHeight_replicate_true (k : ℕ) (y : ℤ) (n : ℕ) :
    peakParityEndHeight k y (List.replicate n true) = y + (n : ℤ) := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, peakParityEndHeight_cons, peakParityStepDelta_true, ih]
    omega

theorem peakParityEndHeight_replicate_false (k : ℕ) (y : ℤ) (n : ℕ) :
    peakParityEndHeight k y (List.replicate n false) = y + (n : ℤ) * (1 - (k : ℤ)) := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, peakParityEndHeight_cons, peakParityStepDelta_false, ih]
    push_cast
    ring

theorem peakParityEndHeight_eq_of_valid (k a p : ℕ) :
    ∀ (steps : List Bool) {y target : ℤ}, validPeakParityKDyckFrom k a p y target steps →
      peakParityEndHeight k y steps = target
  | [], _, _, h => h.2
  | true :: false :: rest, y, target, h => by
    rcases h with ⟨_, _, _, hrest⟩
    simpa [peakParityStepDelta] using peakParityEndHeight_eq_of_valid k a p rest hrest
  | true :: [], _, _, h => by
    simpa [peakParityStepDelta] using peakParityEndHeight_eq_of_valid k a p [] h.2
  | true :: true :: rest, _, _, h => by
    simpa [peakParityStepDelta] using peakParityEndHeight_eq_of_valid k a p (true :: rest) h.2
  | false :: rest, _, _, h => by
    simpa [peakParityStepDelta] using peakParityEndHeight_eq_of_valid k a p rest h.2

/-- A peak-restricted `(k, a)`-generalized Dyck path of semilength `n`, semiheight `m`, and peak
parity `p`: a lattice path from `(0, 0)` to `(k * n, k * m)` using steps `U = (1, 1)` (`true`)
and `D_{k-1} = (1, 1 - k)` (`false`), staying weakly above `y = -a` at every vertex, such that
every peak (`true :: false :: _`) occurs at a height `y` with `y % k = p % k`. -/
@[ext]
structure PeakParityKDyckPath (k a p n m : ℕ) where
  /-- The sequence of `k * n` steps (`true` for `U`, `false` for `D_{k-1}`). -/
  steps : List Bool
  /-- The path has length `k * n`. -/
  length_steps : steps.length = k * n
  /-- The path starts at `(0, 0)`, stays weakly above `-a`, ends at `k * m`, and has all peaks
  at height congruent to `p` modulo `k`. -/
  valid : validPeakParityKDyckFrom k a p 0 ((k * m : ℕ) : ℤ) steps
  deriving DecidableEq

namespace PeakParityKDyckPath

/-- Equivalence embedding `PeakParityKDyckPath k a p n m` into valid length-`k * n` Boolean
vectors. -/
def equivSubtypeVector (k a p n m : ℕ) :
    PeakParityKDyckPath k a p n m ≃
      { v : List.Vector Bool (k * n) //
        validPeakParityKDyckFrom k a p 0 ((k * m : ℕ) : ℤ) v.toList } where
  toFun P := ⟨⟨P.steps, P.length_steps⟩, P.valid⟩
  invFun v := ⟨v.1.toList, v.1.2, v.2⟩
  left_inv P := by cases P; rfl
  right_inv v := by rcases v with ⟨⟨_, _⟩, _⟩; rfl

instance instFintype (k a p n m : ℕ) : Fintype (PeakParityKDyckPath k a p n m) :=
  Fintype.ofEquiv _ (equivSubtypeVector k a p n m).symm

end PeakParityKDyckPath

/-- The number $\lvert \mathcal{D}_{n,m}^{k,a}(p) \rvert$ of `(k, a)`-generalized Dyck paths of
semilength `n` and semiheight `m` whose peaks all have height congruent to `p` modulo `k`. -/
def peakParityKDyckCount (k a p n m : ℕ) : ℕ :=
  Fintype.card (PeakParityKDyckPath k a p n m)

/-- Defining formula for `peakParityKDyckCount`. -/
theorem peakParityKDyckCount_def (k a p n m : ℕ) :
    peakParityKDyckCount k a p n m = Fintype.card (PeakParityKDyckPath k a p n m) := by
  unfold peakParityKDyckCount
  rfl

/-! ### Helper Lemmas for Block Decomposition -/

/-- Concatenation criterion for `validPeakParityKDyckFrom`, accounting for any peak formed across
the boundary `l₁.getLast? = some true` and `l₂.head? = some false`. -/
theorem validPeakParityKDyckFrom_append_iff (k a p : ℕ) :
    ∀ (l₁ l₂ : List Bool) {y target : ℤ}, validPeakParityKDyckFrom k a p y target (l₁ ++ l₂) ↔
      validPeakParityKDyckFrom k a p y (peakParityEndHeight k y l₁) l₁ ∧
        validPeakParityKDyckFrom k a p (peakParityEndHeight k y l₁) target l₂ ∧
        (l₁.getLast? = some true → l₂.head? = some false →
          (peakParityEndHeight k y l₁) % (k : ℤ) = (p : ℤ) % (k : ℤ))
  | [], l₂, y, target => by
    simp only [List.nil_append, validPeakParityKDyckFrom_nil, peakParityEndHeight_nil,
      List.getLast?_nil]
    constructor
    · intro h
      exact ⟨⟨validPeakParityKDyckFrom_start_ge h, trivial⟩, h, fun h1 _ ↦ by cases h1⟩
    · exact fun ⟨_, h, _⟩ ↦ h
  | false :: l₁, l₂, y, target => by
    simp only [List.cons_append, validPeakParityKDyckFrom_cons_false, peakParityEndHeight_cons,
      peakParityStepDelta_false]
    rw [validPeakParityKDyckFrom_append_iff k a p l₁ l₂]
    cases l₁ with
    | nil =>
      simp only [List.getLast?_singleton, peakParityEndHeight_nil]
      constructor
      · intro ⟨h1, h2, h3, _⟩
        exact ⟨⟨h1, h2⟩, h3, fun hfalse _ ↦ by cases hfalse⟩
      · intro ⟨⟨h1, h2⟩, h3, _⟩
        exact ⟨h1, h2, h3, fun hnone _ ↦ by cases hnone⟩
    | cons b₁ r₁ =>
      rw [List.getLast?_cons_of_ne_nil (List.cons_ne_nil b₁ r₁)]
      tauto
  | true :: [], l₂, y, target => by
    cases l₂ with
    | nil =>
      simp only [List.singleton_append, validPeakParityKDyckFrom_singleton_true,
        validPeakParityKDyckFrom_nil, peakParityEndHeight_cons, peakParityStepDelta_true,
        peakParityEndHeight_nil, List.getLast?_singleton, List.head?_nil]
      constructor
      · intro ⟨h1, h2, h3⟩
        exact ⟨⟨h1, h2, trivial⟩, ⟨h2, h3⟩, fun _ hnil ↦ by cases hnil⟩
      · intro ⟨⟨h1, h2, _⟩, ⟨_, h3⟩, _⟩
        exact ⟨h1, h2, h3⟩
    | cons b₂ r₂ =>
      cases b₂ with
      | false =>
        simp only [List.singleton_append, validPeakParityKDyckFrom_cons_true_false,
          validPeakParityKDyckFrom_singleton_true, validPeakParityKDyckFrom_nil,
          validPeakParityKDyckFrom_cons_false, peakParityEndHeight_cons,
          peakParityStepDelta_true, peakParityEndHeight_nil, List.getLast?_singleton,
          List.head?_cons]
        constructor
        · intro ⟨h1, h2, h3, h4⟩
          exact ⟨⟨h1, h2, trivial⟩, ⟨h2, h4⟩, fun _ _ ↦ h3⟩
        · intro ⟨⟨h1, h2, _⟩, ⟨_, h4⟩, h3⟩
          exact ⟨h1, h2, h3 trivial trivial, h4⟩
      | true =>
        simp only [List.singleton_append, validPeakParityKDyckFrom_cons_true_true,
          validPeakParityKDyckFrom_singleton_true, validPeakParityKDyckFrom_nil,
          peakParityEndHeight_cons, peakParityStepDelta_true, peakParityEndHeight_nil,
          List.getLast?_singleton, List.head?_cons]
        constructor
        · intro ⟨h1, h2⟩
          exact ⟨⟨h1, validPeakParityKDyckFrom_start_ge h2, trivial⟩, h2,
            fun _ hfalse ↦ by cases hfalse⟩
        · exact fun ⟨⟨h1, _⟩, h2, _⟩ ↦ ⟨h1, h2⟩
  | true :: false :: r₁, l₂, y, target => by
    rw [show (true :: false :: r₁) ++ l₂ = true :: false :: (r₁ ++ l₂) from rfl,
      validPeakParityKDyckFrom_cons_true_false, validPeakParityKDyckFrom_cons_true_false,
      validPeakParityKDyckFrom_append_iff k a p r₁ l₂]
    simp only [peakParityEndHeight_cons, peakParityStepDelta_true, peakParityStepDelta_false]
    cases r₁ with
    | nil =>
      simp only [List.getLast?_cons_of_ne_nil (List.cons_ne_nil false []),
        List.getLast?_singleton, peakParityEndHeight_nil]
      constructor
      · intro ⟨ha, ha1, hmod, ⟨_, hnil⟩, hl2, _⟩
        have hstart := validPeakParityKDyckFrom_start_ge hl2
        rw [hnil] at hstart
        exact ⟨⟨ha, ha1, hmod, hstart, rfl⟩, hl2, fun hfalse _ ↦ by cases hfalse⟩
      · intro ⟨⟨ha, ha1, hmod, _, _⟩, hl2, _⟩
        exact ⟨ha, ha1, hmod, ⟨validPeakParityKDyckFrom_start_ge hl2, rfl⟩, hl2,
          fun hnone _ ↦ by cases hnone⟩
    | cons c s =>
      rw [List.getLast?_cons_of_ne_nil (List.cons_ne_nil false (c :: s)),
        List.getLast?_cons_of_ne_nil (List.cons_ne_nil c s)]
      tauto
  | true :: true :: r₁, l₂, y, target => by
    rw [show (true :: true :: r₁) ++ l₂ = true :: (true :: (r₁ ++ l₂)) from rfl,
      validPeakParityKDyckFrom_cons_true_true, validPeakParityKDyckFrom_cons_true_true,
      show true :: (r₁ ++ l₂) = (true :: r₁) ++ l₂ from rfl,
      validPeakParityKDyckFrom_append_iff k a p (true :: r₁) l₂]
    simp only [peakParityEndHeight_cons, peakParityStepDelta_true]
    rw [List.getLast?_cons_of_ne_nil (List.cons_ne_nil true r₁)]
    tauto

/-- A sequence of `n` consecutive up-steps `true` starting at height `y ≥ -a` is valid. -/
theorem valid_replicate_true (k a p : ℕ) (n : ℕ) (y : ℤ) (hy : -(a : ℤ) ≤ y) :
    validPeakParityKDyckFrom k a p y (y + (n : ℤ)) (List.replicate n true) := by
  induction n generalizing y with
  | zero => simp [hy]
  | succ n ih =>
    rw [List.replicate_succ, validPeakParityKDyckFrom_cons_true_of_not_head_false]
    · refine ⟨hy, ?_⟩
      have h1 := ih (y + 1) (by omega)
      convert h1 using 1
      push_cast
      ring
    · intro r hr
      cases n with
      | zero => simp at hr
      | succ m => simp [List.replicate_succ] at hr

private theorem valid_replicate_false (k a p : ℕ) (hk : 2 ≤ k) (n : ℕ) (y : ℤ)
    (hend : -(a : ℤ) ≤ y + (n : ℤ) * (1 - (k : ℤ))) :
    validPeakParityKDyckFrom k a p y (y + (n : ℤ) * (1 - (k : ℤ))) (List.replicate n false) := by
  induction n generalizing y with
  | zero => simpa using hend
  | succ n ih =>
    rw [List.replicate_succ, validPeakParityKDyckFrom_cons_false]
    have hstep : 1 - (k : ℤ) ≤ 0 := by omega
    have h1 : -(a : ℤ) ≤ (y + (1 - (k : ℤ))) + (n : ℤ) * (1 - (k : ℤ)) := by
      have : (y + (1 - (k : ℤ))) + (n : ℤ) * (1 - (k : ℤ)) =
          y + ((n + 1 : ℕ) : ℤ) * (1 - (k : ℤ)) := by push_cast; ring
      omega
    have hy : -(a : ℤ) ≤ y := by
      have : (n : ℤ) * (1 - (k : ℤ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hstep
      omega
    refine ⟨hy, ?_⟩
    convert ih (y + (1 - (k : ℤ))) h1 using 1
    push_cast
    ring

/-- The length-`k` block corresponding to a step of an order-`(k - 1)` Motzkin path:
$U \mapsto U^k$ and $D_i \mapsto D_{k-1}^{i+1} U^{k - 1 - i}$. -/
@[expose] def motzkinStepToKDyckBlock (k : ℕ) : ColoredStep (k - 1) → List Bool
  | .up => List.replicate k true
  | .down i _ => List.replicate (i.val + 1) false ++ List.replicate (k - 1 - i.val) true

@[simp]
theorem motzkinStepToKDyckBlock_up (k : ℕ) :
    motzkinStepToKDyckBlock k .up = List.replicate k true := rfl

@[simp]
theorem motzkinStepToKDyckBlock_down (k : ℕ) (i : Fin ((k - 1) + 1)) (c : ℕ) :
    motzkinStepToKDyckBlock k (.down i c) =
      List.replicate (i.val + 1) false ++ List.replicate (k - 1 - i.val) true := rfl

private theorem length_motzkinStepToKDyckBlock {k : ℕ} (hk : 2 ≤ k) (s : ColoredStep (k - 1)) :
    (motzkinStepToKDyckBlock k s).length = k := by
  cases s with
  | up => simp [motzkinStepToKDyckBlock]
  | down i _ =>
    have hi : i.val < k := by have := i.isLt; omega
    simp only [motzkinStepToKDyckBlock, List.length_append, List.length_replicate]
    omega

private theorem valid_motzkinStepToKDyckBlock {k a : ℕ} (hk : 2 ≤ k) {y m : ℕ}
    (s : ColoredStep (k - 1))
    (hs : validColoredMotzkinFrom
      (fun i : Fin (k - 1) ↦ if k - 1 - a ≤ i.val then 1 else 0) (fun _ ↦ 1) y m [s]) :
    validPeakParityKDyckFrom k a 0 ((k * y : ℕ) : ℤ) ((k * m : ℕ) : ℤ)
      (motzkinStepToKDyckBlock k s) := by
  cases s with
  | up =>
    simp only [validColoredMotzkinFrom_cons_up, validColoredMotzkinFrom_nil] at hs
    subst hs
    simp only [motzkinStepToKDyckBlock]
    convert valid_replicate_true k a 0 k ((k * y : ℕ) : ℤ) (by omega) using 1
    push_cast
    ring
  | down i c =>
    simp only [validColoredMotzkinFrom_cons_down, validColoredMotzkinFrom_nil] at hs
    rcases hs with ⟨hiy, hc, rfl⟩
    have hik : i.val < k := by have := i.isLt; omega
    simp only [motzkinStepToKDyckBlock]
    rw [validPeakParityKDyckFrom_append_iff, peakParityEndHeight_replicate_false]
    have hlow : -(a : ℤ) ≤ ((k * y : ℕ) : ℤ) + ((i.val + 1 : ℕ) : ℤ) * (1 - (k : ℤ)) := by
      by_cases hyi : y = i.val
      · subst hyi
        have hexpand : ((k * i.val : ℕ) : ℤ) + ((i.val + 1 : ℕ) : ℤ) * (1 - (k : ℤ)) =
            (i.val : ℤ) + 1 - (k : ℤ) := by push_cast; ring
        rw [hexpand]
        by_cases hilast : i.val < k - 1
        · rw [MotzkinStep.numColors_down_of_lt _ _ hilast] at hc
          simp only [Nat.sub_self, ↓reduceIte] at hc
          split_ifs at hc with hbound
          · omega
          · omega
        · omega
      · have hgt : i.val + 1 ≤ y := by omega
        have hmul : (k : ℤ) * ((i.val + 1 : ℕ) : ℤ) ≤ (k : ℤ) * (y : ℤ) :=
          mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hgt) (Nat.cast_nonneg k)
        push_cast at hmul ⊢
        nlinarith
    have hend : ((k * y : ℕ) : ℤ) + ((i.val + 1 : ℕ) : ℤ) * (1 - (k : ℤ)) +
        ((k - 1 - i.val : ℕ) : ℤ) = ((k * (y - i.val) : ℕ) : ℤ) := by
      have hcast1 : ((k * (y - i.val) : ℕ) : ℤ) = (k : ℤ) * ((y : ℤ) - (i.val : ℤ)) := by
        rw [Nat.cast_mul, Nat.cast_sub hiy]
      have hcast2 : ((k - 1 - i.val : ℕ) : ℤ) = (k : ℤ) - 1 - (i.val : ℤ) := by omega
      rw [hcast1, hcast2]
      push_cast
      ring
    refine ⟨valid_replicate_false k a 0 hk (i.val + 1) ((k * y : ℕ) : ℤ) hlow, ?_, ?_⟩
    · rw [← hend]
      exact valid_replicate_true k a 0 (k - 1 - i.val) _ hlow
    · intro _ hhead
      exfalso
      rcases Nat.eq_zero_or_pos (k - 1 - i.val) with hz | hpos
      · rw [hz, List.replicate_zero, List.head?_nil] at hhead
        cases hhead
      · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
        rw [hr, List.replicate_succ, List.head?_cons] at hhead
        cases hhead

private theorem count_false_eq_zero_of_no_true_false :
    ∀ (l : List Bool), (∀ p q, l ≠ p ++ true :: false :: q) → l.head? = some true →
      l.count false = 0
  | [], _, _ => rfl
  | false :: _, _, hhead => by cases hhead
  | true :: [], _, _ => rfl
  | true :: false :: ys, h, _ => absurd rfl (h [] ys)
  | true :: true :: ys, h, _ => by
    have hys : ∀ p q, (true :: ys) ≠ p ++ true :: false :: q := fun p q hpq ↦
      h (true :: p) q (by simp [hpq])
    simp [count_false_eq_zero_of_no_true_false (true :: ys) hys rfl]

private theorem no_true_false_eq_replicate :
    ∀ (l : List Bool), (∀ p q, l ≠ p ++ true :: false :: q) →
      l = List.replicate (l.count false) false ++ List.replicate (l.length - l.count false) true
  | [], _ => rfl
  | false :: xs, h => by
    have hxs : ∀ p q, xs ≠ p ++ true :: false :: q := fun p q hpq ↦
      h (false :: p) q (by simp [hpq])
    have ih := no_true_false_eq_replicate xs hxs
    simp only [List.count_cons_self, List.length_cons, Nat.add_sub_add_right, List.replicate_succ,
      List.cons_append]
    exact congrArg (false :: ·) ih
  | true :: xs, h => by
    cases xs with
    | nil => rfl
    | cons b ys =>
      cases b with
      | false => exact absurd rfl (h [] ys)
      | true =>
        have hxs : ∀ p q, (true :: ys) ≠ p ++ true :: false :: q := fun p q hpq ↦
          h (true :: p) q (by simp [hpq])
        have ih := no_true_false_eq_replicate (true :: ys) hxs
        have hzero := count_false_eq_zero_of_no_true_false (true :: ys) hxs rfl
        have hcnt : (true :: true :: ys).count false = 0 := by simp [hzero]
        simp only [hzero, List.replicate_zero, List.nil_append, Nat.sub_zero] at ih
        simp only [hcnt, List.replicate_zero, List.nil_append, Nat.sub_zero, List.length_cons]
        rw [List.replicate_succ]
        exact congrArg (true :: ·) ih

private theorem valid_block_no_true_false {k a m : ℕ} (y : ℕ) (blk rest : List Bool)
    (hlen : blk.length = k)
    (hvalid : validPeakParityKDyckFrom k a 0 ((k * y : ℕ) : ℤ) ((k * m : ℕ) : ℤ) (blk ++ rest)) :
    ∀ p q, blk ≠ p ++ true :: false :: q := by
  intro p q hblk
  subst hblk
  have hlen' : p.length + 2 ≤ k := by simp at hlen; omega
  have hsplit : (p ++ true :: false :: q) ++ rest = p ++ (true :: false :: (q ++ rest)) := by
    simp [List.append_assoc]
  rw [hsplit, validPeakParityKDyckFrom_append_iff] at hvalid
  rcases hvalid with ⟨_, hpeak, _⟩
  simp only [validPeakParityKDyckFrom_cons_true_false] at hpeak
  rcases hpeak with ⟨_, _, hmod, _⟩
  have hmod_end : ∀ (l : List Bool) (z : ℤ),
      (peakParityEndHeight k z l) % (k : ℤ) = (z + (l.length : ℤ)) % (k : ℤ) := by
    intro l
    induction l with
    | nil => intro z; simp
    | cons b l ih =>
      intro z
      rw [peakParityEndHeight_cons, ih, List.length_cons]
      cases b with
      | true =>
        simp only [peakParityStepDelta_true]
        congr 1
        push_cast
        ring
      | false =>
        simp only [peakParityStepDelta_false]
        have heq : z + (1 - (k : ℤ)) + (l.length : ℤ) =
            (z + ((l.length + 1 : ℕ) : ℤ)) + (-1) * (k : ℤ) := by push_cast; ring
        rw [heq, Int.add_mul_emod_self_right]
  rw [Int.add_emod, hmod_end, ← Int.add_emod] at hmod
  have hky : (((k * y : ℕ) : ℤ) + (p.length : ℤ) + 1) % (k : ℤ) =
      ((p.length + 1 : ℕ) : ℤ) % (k : ℤ) := by
    have heq : ((k * y : ℕ) : ℤ) + (p.length : ℤ) + 1 =
        ((p.length + 1 : ℕ) : ℤ) + (y : ℤ) * (k : ℤ) := by push_cast; ring
    rw [heq, Int.add_mul_emod_self_right]
  rw [hky] at hmod
  have hlt : ((p.length + 1 : ℕ) : ℤ) < (k : ℤ) := by exact_mod_cast (by omega : p.length + 1 < k)
  rw [Int.emod_eq_of_lt (by omega) hlt] at hmod
  have hzero : ((0 : ℕ) : ℤ) % (k : ℤ) = 0 := by simp
  rw [hzero] at hmod
  omega

/-! ### Peak-Parity-$0$ Bijection and Boundary Counterexample -/

/-- Boundary color-count vector $\vec{\alpha} = (\alpha_0, \dots, \alpha_{k-2})$ for
peak-parity-$0$ $k$-Dyck paths of depth $a$: $\alpha_i = 1$ if $i \ge k - 1 - a$ and
$\alpha_i = 0$ otherwise. -/
@[expose] def peakParityZeroAlpha (k a : ℕ) : Fin (k - 1) → ℕ :=
  fun i ↦ if k - 1 - a ≤ i.val then 1 else 0

/-- Defining formula for `peakParityZeroAlpha`. -/
theorem peakParityZeroAlpha_def (k a : ℕ) :
    peakParityZeroAlpha k a = fun i ↦ if k - 1 - a ≤ i.val then 1 else 0 :=
  rfl

@[simp]
theorem peakParityZeroAlpha_apply (k a : ℕ) (i : Fin (k - 1)) :
    peakParityZeroAlpha k a i = if k - 1 - a ≤ i.val then 1 else 0 :=
  rfl

/-- Interior color-count vector $\vec{\beta} = (1, \dots, 1)$ for peak-parity-$0$ $k$-Dyck
paths. -/
@[expose] def peakParityZeroBeta (k : ℕ) : Fin (k - 1) → ℕ :=
  fun _ ↦ 1

/-- Defining formula for `peakParityZeroBeta`. -/
theorem peakParityZeroBeta_def (k : ℕ) :
    peakParityZeroBeta k = fun _ ↦ 1 :=
  rfl

@[simp]
theorem peakParityZeroBeta_apply (k : ℕ) (i : Fin (k - 1)) :
    peakParityZeroBeta k i = 1 :=
  rfl

private def encodePeakParityZeroSteps (k : ℕ) : List (ColoredStep (k - 1)) → List Bool
  | [] => []
  | s :: rest => motzkinStepToKDyckBlock k s ++ encodePeakParityZeroSteps k rest

private theorem length_encodePeakParityZeroSteps {k : ℕ} (hk : 2 ≤ k) :
    ∀ steps : List (ColoredStep (k - 1)),
      (encodePeakParityZeroSteps k steps).length = k * steps.length
  | [] => by simp [encodePeakParityZeroSteps]
  | s :: rest => by
    simp only [encodePeakParityZeroSteps, List.length_append, length_motzkinStepToKDyckBlock hk,
      length_encodePeakParityZeroSteps hk rest, List.length_cons]
    ring

private theorem valid_encodePeakParityZeroSteps {k a : ℕ} (hk : 2 ≤ k) :
    ∀ (steps : List (ColoredStep (k - 1))) {y m : ℕ},
      validColoredMotzkinFrom (peakParityZeroAlpha k a) (peakParityZeroBeta k) y m steps →
      validPeakParityKDyckFrom k a 0 ((k * y : ℕ) : ℤ) ((k * m : ℕ) : ℤ)
        (encodePeakParityZeroSteps k steps)
  | [], y, m, h => by
    simp only [validColoredMotzkinFrom_nil] at h
    subst h
    have hnonneg : (0 : ℤ) ≤ ((k * y : ℕ) : ℤ) := Nat.cast_nonneg _
    simp only [encodePeakParityZeroSteps, validPeakParityKDyckFrom_nil]
    exact ⟨by omega, trivial⟩
  | s :: rest, y, m, h => by
    have h1 : validColoredMotzkinFrom (peakParityZeroAlpha k a) (peakParityZeroBeta k)
        y (coloredEndHeight y [s]) [s] := by
      cases s with
      | up => simp only [validColoredMotzkinFrom_cons_up, coloredEndHeight_cons_up,
          coloredEndHeight_nil, validColoredMotzkinFrom_nil]
      | down i c =>
        simp only [validColoredMotzkinFrom_cons_down] at h
        simp only [validColoredMotzkinFrom_cons_down, coloredEndHeight_cons_down,
          coloredEndHeight_nil, validColoredMotzkinFrom_nil]
        exact ⟨h.1, h.2.1, trivial⟩
    have h2 : validColoredMotzkinFrom (peakParityZeroAlpha k a) (peakParityZeroBeta k)
        (coloredEndHeight y [s]) m rest := by
      cases s with
      | up => exact h
      | down i c => exact h.2.2
    simp only [encodePeakParityZeroSteps]
    rw [validPeakParityKDyckFrom_append_iff]
    have hb := valid_motzkinStepToKDyckBlock hk s h1
    have hend := peakParityEndHeight_eq_of_valid k a 0 _ hb
    rw [hend]
    refine ⟨hb, valid_encodePeakParityZeroSteps hk rest h2, ?_⟩
    intro _ _
    have hmul : ((k * coloredEndHeight y [s] : ℕ) : ℤ) =
        (coloredEndHeight y [s] : ℤ) * (k : ℤ) := by push_cast; ring
    rw [hmul, Int.mul_emod_left]
    simp

private def decodePeakParityZeroSteps (k : ℕ) : ℕ → List Bool → List (ColoredStep (k - 1))
  | 0, _ => []
  | n + 1, steps =>
    let blk := steps.take k
    let d := blk.count false
    let step : ColoredStep (k - 1) :=
      if hd : d = 0 then .up
      else .down ⟨d - 1, by
        have hd_le : d ≤ k := le_trans List.count_le_length (List.length_take_le k steps)
        omega⟩ 0
    step :: decodePeakParityZeroSteps k n (steps.drop k)

private theorem length_decodePeakParityZeroSteps (k n : ℕ) (steps : List Bool) :
    (decodePeakParityZeroSteps k n steps).length = n := by
  induction n generalizing steps with
  | zero => rfl
  | succ n ih => simp [decodePeakParityZeroSteps, ih]

private theorem decode_encode_left_inv {k a : ℕ} (hk : 2 ≤ k) :
    ∀ (steps : List (ColoredStep (k - 1))) {y m : ℕ},
      validColoredMotzkinFrom (peakParityZeroAlpha k a) (peakParityZeroBeta k) y m steps →
      decodePeakParityZeroSteps k steps.length (encodePeakParityZeroSteps k steps) = steps
  | [], _, _, _ => rfl
  | s :: rest, y, m, h => by
    have htake : (motzkinStepToKDyckBlock k s ++ encodePeakParityZeroSteps k rest).take k =
        motzkinStepToKDyckBlock k s :=
      List.take_left' (length_motzkinStepToKDyckBlock hk s)
    have hdrop : (motzkinStepToKDyckBlock k s ++ encodePeakParityZeroSteps k rest).drop k =
        encodePeakParityZeroSteps k rest :=
      List.drop_left' (length_motzkinStepToKDyckBlock hk s)
    cases s with
    | up =>
      have hcnt : (motzkinStepToKDyckBlock k .up).count false = 0 := by
        simp [motzkinStepToKDyckBlock, List.count_replicate]
      simp only [List.length_cons, decodePeakParityZeroSteps, encodePeakParityZeroSteps,
        htake, hdrop, hcnt, ↓reduceDIte, decode_encode_left_inv hk rest h]
    | down i c =>
      have hik : i.val < k := by have := i.isLt; omega
      have hcnt : (motzkinStepToKDyckBlock k (.down i c)).count false = i.val + 1 := by
        simp [motzkinStepToKDyckBlock, List.count_replicate]
      have hd_ne : i.val + 1 ≠ 0 := by omega
      have hc0 : c = 0 := by
        simp only [validColoredMotzkinFrom_cons_down] at h
        rcases h with ⟨_, hc, _⟩
        rw [MotzkinStep.numColors_down_def] at hc
        simp only [peakParityZeroAlpha_apply, peakParityZeroBeta_apply] at hc
        split_ifs at hc <;> omega
      subst hc0
      simp only [List.length_cons, decodePeakParityZeroSteps, encodePeakParityZeroSteps,
        htake, hdrop, hcnt, hd_ne, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta,
        decode_encode_left_inv hk rest h.2.2]

private theorem valid_and_encode_decode_right_inv {k a : ℕ} (hk : 2 ≤ k) (ha : a ≤ k - 1) :
    ∀ (n y m : ℕ) (steps : List Bool),
      steps.length = k * n →
      validPeakParityKDyckFrom k a 0 ((k * y : ℕ) : ℤ) ((k * m : ℕ) : ℤ) steps →
      validColoredMotzkinFrom (peakParityZeroAlpha k a) (peakParityZeroBeta k) y m
        (decodePeakParityZeroSteps k n steps) ∧
      encodePeakParityZeroSteps k (decodePeakParityZeroSteps k n steps) = steps
  | 0, y, m, steps, hlen, hvalid => by
    cases steps with
    | nil =>
      simp only [validPeakParityKDyckFrom_nil] at hvalid
      have hym : y = m := by
        have : (k : ℤ) * (y : ℤ) = (k : ℤ) * (m : ℤ) := by exact_mod_cast hvalid.2
        have hk0 : (k : ℤ) ≠ 0 := by omega
        exact Nat.cast_injective (mul_left_cancel₀ hk0 this)
      simp [decodePeakParityZeroSteps, encodePeakParityZeroSteps, hym]
    | cons _ _ => simp at hlen
  | n + 1, y, m, steps, hlen, hvalid => by
    have hkn : k * (n + 1) = k * n + k := by ring
    have hsplit : steps.take k ++ steps.drop k = steps := List.take_append_drop k steps
    have htakelen : (steps.take k).length = k := List.length_take_of_le (by omega)
    have hdroplen : (steps.drop k).length = k * n := by simp [hlen]; omega
    rw [← hsplit] at hvalid
    have hblk_shape := no_true_false_eq_replicate (steps.take k)
      (valid_block_no_true_false y (steps.take k) (steps.drop k) htakelen hvalid)
    rw [htakelen] at hblk_shape
    rw [validPeakParityKDyckFrom_append_iff] at hvalid
    rcases hvalid with ⟨hblk_valid, hrest_valid, _⟩
    set d := (steps.take k).count false
    have hd_le : d ≤ k := htakelen ▸ List.count_le_length
    by_cases hd0 : d = 0
    · have hd0' : (steps.take k).count false = 0 := hd0
      have hblk_eq : steps.take k = List.replicate k true := by
        simpa [d, hd0] using hblk_shape
      have hend : peakParityEndHeight k ((k * y : ℕ) : ℤ) (steps.take k) =
          ((k * (y + 1) : ℕ) : ℤ) := by
        rw [hblk_eq, peakParityEndHeight_replicate_true]
        push_cast
        ring
      rw [hend] at hrest_valid
      obtain ⟨hrest_m, hrest_enc⟩ :=
        valid_and_encode_decode_right_inv hk ha n (y + 1) m (steps.drop k) hdroplen hrest_valid
      refine ⟨?_, ?_⟩
      · simp only [decodePeakParityZeroSteps, hd0', ↓reduceDIte, validColoredMotzkinFrom_cons_up]
        exact hrest_m
      · simp only [decodePeakParityZeroSteps, hd0', ↓reduceDIte, encodePeakParityZeroSteps,
          motzkinStepToKDyckBlock, hrest_enc, ← hblk_eq, hsplit]
    · have hd0' : ¬((steps.take k).count false = 0) := hd0
      set i : Fin ((k - 1) + 1) := ⟨d - 1, by omega⟩
      have hd_eq : d = i.val + 1 := by simp [i]; omega
      have hsub : k - (i.val + 1) = k - 1 - i.val := by omega
      have hblk_eq : steps.take k =
          List.replicate (i.val + 1) false ++ List.replicate (k - 1 - i.val) true := by
        rw [hblk_shape, hd_eq, hsub]
      have hend : peakParityEndHeight k ((k * y : ℕ) : ℤ) (steps.take k) =
          ((k * y : ℕ) : ℤ) + ((i.val + 1 : ℕ) : ℤ) * (1 - (k : ℤ)) +
            ((k - 1 - i.val : ℕ) : ℤ) := by
        rw [hblk_eq, peakParityEndHeight_append, peakParityEndHeight_replicate_false,
          peakParityEndHeight_replicate_true]
      have hlow_vertex : -(a : ℤ) ≤
          (k : ℤ) * (y : ℤ) - (k : ℤ) * (i.val : ℤ) - (k : ℤ) + (i.val : ℤ) + 1 := by
        rw [hblk_eq, validPeakParityKDyckFrom_append_iff, peakParityEndHeight_replicate_false]
          at hblk_valid
        have h0 := validPeakParityKDyckFrom_start_ge hblk_valid.2.1
        push_cast at h0
        linarith
      have hiy : i.val ≤ y := by
        by_contra hlt
        have hy1 : y + 1 ≤ i.val := by omega
        have hmul : (k : ℤ) * ((y + 1 : ℕ) : ℤ) ≤ (k : ℤ) * (i.val : ℤ) :=
          mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hy1) (Nat.cast_nonneg k)
        have ha_le : (a : ℤ) ≤ (k : ℤ) - 1 := by omega
        push_cast at hmul
        nlinarith
      have hend' : peakParityEndHeight k ((k * y : ℕ) : ℤ) (steps.take k) =
          ((k * (y - i.val) : ℕ) : ℤ) := by
        rw [hend]
        have hcast1 : ((k * (y - i.val) : ℕ) : ℤ) = (k : ℤ) * ((y : ℤ) - (i.val : ℤ)) := by
          rw [Nat.cast_mul, Nat.cast_sub hiy]
        have hcast2 : ((k - 1 - i.val : ℕ) : ℤ) = (k : ℤ) - 1 - (i.val : ℤ) := by
          have : i.val < k := by omega
          omega
        rw [hcast1, hcast2]
        push_cast
        ring
      rw [hend'] at hrest_valid
      obtain ⟨hrest_m, hrest_enc⟩ :=
        valid_and_encode_decode_right_inv hk ha n (y - i.val) m (steps.drop k)
          hdroplen hrest_valid
      have hcol : 0 < (MotzkinStep.down i).numColors (peakParityZeroAlpha k a)
          (peakParityZeroBeta k) (y - i.val) := by
        rw [MotzkinStep.numColors_down_def]
        simp only [peakParityZeroAlpha_apply, peakParityZeroBeta_apply]
        split_ifs with hik hy0 hbound
        · exact Nat.zero_lt_one
        · exfalso
          have hyi : y = i.val := by omega
          subst hyi
          have hi_lt : i.val < k - 1 := hik
          have ha_lt : k - 1 - a > i.val := Nat.lt_of_not_le hbound
          have hsub_le : -(a : ℤ) ≤ (i.val : ℤ) + 1 - (k : ℤ) := by nlinarith
          omega
        · exact Nat.zero_lt_one
        · exact Nat.zero_lt_one
      refine ⟨?_, ?_⟩
      · simp only [decodePeakParityZeroSteps, hd0', ↓reduceDIte,
          validColoredMotzkinFrom_cons_down]
        exact ⟨hiy, hcol, hrest_m⟩
      · simp only [decodePeakParityZeroSteps, hd0', ↓reduceDIte, encodePeakParityZeroSteps,
          motzkinStepToKDyckBlock]
        rw [hrest_enc]
        have hd_cast : (steps.take k).count false - 1 = i.val := rfl
        have hd_cast2 : (steps.take k).count false - 1 + 1 = i.val + 1 := by omega
        rw [hd_cast, hd_cast2, ← hblk_eq, hsplit]

/-- Explicit step-block bijection
$\mathcal{M}_{n,m}^{k-1}(\vec{\alpha}, \vec{1}) \simeq \mathcal{D}_{n,m}^{k,a}(0)$ for `2 ≤ k`
and `a ≤ k - 1`, where $\alpha_i = 1 \iff i \ge k - 1 - a$. -/
def peakParityZeroEquiv (k a n m : ℕ) (hk : 2 ≤ k) (ha : a ≤ k - 1) :
    ColoredMotzkinPath (k - 1) (peakParityZeroAlpha k a) (peakParityZeroBeta k) n m ≃
      PeakParityKDyckPath k a 0 n m where
  toFun P :=
    { steps := encodePeakParityZeroSteps k P.steps
      length_steps := by rw [length_encodePeakParityZeroSteps hk, P.length_steps]
      valid := valid_encodePeakParityZeroSteps hk P.steps P.valid }
  invFun Q :=
    { steps := decodePeakParityZeroSteps k n Q.steps
      length_steps := length_decodePeakParityZeroSteps k n Q.steps
      valid :=
        (valid_and_encode_decode_right_inv hk ha n 0 m Q.steps Q.length_steps Q.valid).1 }
  left_inv P := by
    ext1
    simpa [P.length_steps] using decode_encode_left_inv hk P.steps P.valid
  right_inv Q := by
    ext1
    exact (valid_and_encode_decode_right_inv hk ha n 0 m Q.steps Q.length_steps Q.valid).2

private theorem encodePeakParityZeroSteps_eq_flatMap (k : ℕ) :
    ∀ steps : List (ColoredStep (k - 1)),
      encodePeakParityZeroSteps k steps = steps.flatMap (motzkinStepToKDyckBlock k)
  | [] => rfl
  | s :: rest => by
    simp only [encodePeakParityZeroSteps, List.flatMap_cons,
      encodePeakParityZeroSteps_eq_flatMap k rest]

/-- The $k$-Dyck step list produced by `peakParityZeroEquiv` is the blockwise `flatMap` under
`motzkinStepToKDyckBlock`. -/
@[simp]
theorem peakParityZeroEquiv_steps (k a n m : ℕ) (hk : 2 ≤ k) (ha : a ≤ k - 1)
    (P : ColoredMotzkinPath (k - 1) (peakParityZeroAlpha k a) (peakParityZeroBeta k) n m) :
    (peakParityZeroEquiv k a n m hk ha P).steps =
      P.steps.flatMap (motzkinStepToKDyckBlock k) := by
  unfold peakParityZeroEquiv
  exact encodePeakParityZeroSteps_eq_flatMap k P.steps

/-- Enumeration of peak-parity-$0$ $(k, a)$-generalized Dyck paths:
$\lvert \mathcal{D}_{n,m}^{k,a}(0) \rvert = M_{n,m}^{k-1}(\vec{\alpha}, \vec{1})$ for `2 ≤ k`
and `a ≤ k - 1`. -/
theorem peakParityKDyckCount_zero (k a n m : ℕ) (hk : 2 ≤ k) (ha : a ≤ k - 1) :
    peakParityKDyckCount k a 0 n m =
      coloredMotzkinCount (k - 1) (peakParityZeroAlpha k a) (peakParityZeroBeta k) n m := by
  rw [peakParityKDyckCount_def, ← Fintype.card_congr (peakParityZeroEquiv k a n m hk ha),
    coloredMotzkinCount_def]

/-- Counterexample at $k = 3, a = 1, n = 1, m = 0$ showing that the reversed boundary rule
$\alpha_i = 1 \iff i < a$ gives $M_{1,0}^2((1, 0), (1, 1)) = 1$, whereas
$\lvert \mathcal{D}_{1,0}^{3,1}(0) \rvert = 0$ (the three length-$3$ paths $UUD$, $UDU$, $DUU$
either have peaks at heights $2$ or $1 \not\equiv 0 \pmod 3$, or drop to $y = -2 < -1$). -/
theorem erratum_thm_3_8_counterexample :
    peakParityKDyckCount 3 1 0 1 0 = 0 ∧
      coloredMotzkinCount 2 (fun i ↦ if i.val < 1 then 1 else 0) (fun _ ↦ 1) 1 0 = 1 := by
  refine ⟨by decide, ?_⟩
  rw [coloredMotzkinCount_succ_zero, Fin.sum_univ_two]
  simp

/-! ### Depth-Zero Specialization -/

/-- Depth-zero specialization of peak-parity-$0$ enumeration:
$\lvert \mathcal{D}_{n,m}^{k,0}(0) \rvert = M_{n,m}^{k-1}(\vec{0}, \vec{1})$ for all `k ≥ 2`,
`n ≥ 0`, and `m ≥ 0`. -/
theorem peakParityKDyckCount_zero_zero (k n m : ℕ) (hk : 2 ≤ k) :
    peakParityKDyckCount k 0 0 n m =
      coloredMotzkinCount (k - 1) (fun _ ↦ 0) (fun _ ↦ 1) n m := by
  have h := peakParityKDyckCount_zero k 0 n m hk (Nat.zero_le _)
  have hα : peakParityZeroAlpha k 0 = fun _ ↦ 0 := by
    ext i
    simp only [peakParityZeroAlpha_apply, Nat.sub_zero]
    exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (Nat.not_le.mpr i.isLt)
  have hβ : peakParityZeroBeta k = fun _ ↦ 1 := peakParityZeroBeta_def k
  rw [hα, hβ] at h
  exact h

end Papers.arxiv_2012_14947
