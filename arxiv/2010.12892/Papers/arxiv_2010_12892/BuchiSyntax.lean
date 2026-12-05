module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christoph Haase, Jakub Różycki, "On the Expressiveness of Büchi Arithmetic", arXiv:2010.12892
(v3), https://arxiv.org/abs/2010.12892. Original paper copyright (c) 2020 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.ModelTheory.Buchi.Definability
public import Mathlib.Data.Set.Card
public import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.ModelTheory.Arithmetic.Presburger.Definability
import Mathlib.Tactic.FinCases

/-!
# Preliminaries for Büchi Arithmetic: MSD Encoding, Relational Syntax, and Partial Automata

Formalizes Section 2 (`sec:preliminaries`, lines 290–497 of `main.tex`, `arXiv:2010.12892v3`) of
Haase and Różycki (2021):
- Most-significant-digit-first (MSD) base-`p` word and tuple evaluations (`evalWordMSD`,
  `evalTupleMSD`, `evalLangMSD`, `evalTupleLangMSD`) and their reversal equivalence to LSD-first
  `Nat.evalDigitsWord` / `Nat.evalTupleWord`.
- Bit-length and language-slice counting functions (`bitLengthCount` $d_M(n)$ and
  `langSliceCount` $d_L(n)$).
- Relational Büchi arithmetic over $\langle \mathbb{N}, 0, 1, +, V_p \rangle$ (`LinTerm`,
  `BuchiRelFormula`, `BuchiRelFormula.Realize` with $V_p(x, 0)$ false, `powPred` $P_p(x)$),
  the quantifier-alternation hierarchy $\Sigma_i\text{-}\mathbf{BA}_p$, $\mathbf{BA}_p$, and
  $\mathbf{PA}$.
- Positive existential negation elimination (`negPowPredRepaired`, `negVpRepaired`), matching
  Section 2 (`main.tex`, lines 385–395).
- Partial deterministic automata (`PartialDFA`) and ultimately periodic tuples
  (`UltimatelyPeriodicTuple`).

## Main declarations

- `Papers.arxiv_2010_12892.evalWordMSD`, `Papers.arxiv_2010_12892.evalTupleMSD`,
  `Papers.arxiv_2010_12892.evalLangMSD`, `Papers.arxiv_2010_12892.evalTupleLangMSD`.
- `Papers.arxiv_2010_12892.bitLengthCount`, `Papers.arxiv_2010_12892.langSliceCount`.
- `Papers.arxiv_2010_12892.LinTerm`, `Papers.arxiv_2010_12892.BuchiRelFormula`,
  `Papers.arxiv_2010_12892.BuchiRelFormula.IsSigma`,
  `Papers.arxiv_2010_12892.BuchiRelFormula.IsPi`,
  `Papers.arxiv_2010_12892.definableSigmaBA`, `Papers.arxiv_2010_12892.definableBA`,
  `Papers.arxiv_2010_12892.definablePA`.
- `Papers.arxiv_2010_12892.negPowPredRepaired`, `Papers.arxiv_2010_12892.negVpRepaired`.
- `Papers.arxiv_2010_12892.PartialDFA`, `Papers.arxiv_2010_12892.UltimatelyPeriodicTuple`.

## Source correspondence

- `main.tex` (`arXiv:2010.12892v3`, Section 2 `sec:preliminaries`, lines 290–497):
  all definitions and preliminaries in Section 2.
-/

@[expose] public section

namespace Papers.arxiv_2010_12892

open FirstOrder FirstOrder.Language FirstOrder.Buchi

/-! ### 1. MSD-First Base-`p` Word and Tuple Evaluation -/

/-- Most-significant-digit-first (MSD) evaluation $\llbracket w \rrbracket_p$ of a word
`w : List (Fin p)`. -/
def evalWordMSD (p : ℕ) (w : List (Fin p)) : ℕ :=
  w.foldl (fun acc d ↦ p * acc + d.val) 0

/-- Definitional unfolding of `evalWordMSD`. -/
theorem evalWordMSD_def (p : ℕ) (w : List (Fin p)) :
    evalWordMSD p w = w.foldl (fun acc d ↦ p * acc + d.val) 0 := rfl

@[simp, grind =] theorem evalWordMSD_nil (p : ℕ) : evalWordMSD p [] = 0 := rfl

private lemma foldl_msd_step (p acc : ℕ) (w : List (Fin p)) :
    w.foldl (fun a d ↦ p * a + d.val) acc =
      p ^ w.length * acc + w.foldl (fun a d ↦ p * a + d.val) 0 := by
  induction w generalizing acc with
  | nil => simp
  | cons d t ih =>
    simp only [List.foldl_cons, List.length_cons, Nat.mul_zero, Nat.zero_add]
    rw [ih (p * acc + d.val), ih d.val, pow_succ']
    ring

@[simp, grind =] theorem evalWordMSD_cons (p : ℕ) (d : Fin p) (w : List (Fin p)) :
    evalWordMSD p (d :: w) = d.val * p ^ w.length + evalWordMSD p w := by
  simp only [evalWordMSD_def, List.foldl_cons, Nat.mul_zero, Nat.zero_add]
  rw [foldl_msd_step]; ring

@[simp, grind =] theorem evalWordMSD_append_singleton (p : ℕ) (w : List (Fin p)) (d : Fin p) :
    evalWordMSD p (w ++ [d]) = p * evalWordMSD p w + d.val := by
  simp [evalWordMSD_def]

/-- Concatenation formula for `evalWordMSD`. -/
theorem evalWordMSD_append (p : ℕ) (u v : List (Fin p)) :
    evalWordMSD p (u ++ v) = evalWordMSD p u * p ^ v.length + evalWordMSD p v := by
  simp only [evalWordMSD_def, List.foldl_append]
  rw [foldl_msd_step]; ring

/-- MSD evaluation equals LSD evaluation `Nat.evalDigitsWord` on `w.reverse`. -/
theorem evalWordMSD_eq_evalDigitsWord_reverse (p : ℕ) (w : List (Fin p)) :
    evalWordMSD p w = Nat.evalDigitsWord p w.reverse := by
  induction w with
  | nil => rfl
  | cons d t ih =>
    rw [evalWordMSD_cons, List.reverse_cons, Nat.evalDigitsWord_append, ih]
    simp [Nat.mul_comm, Nat.add_comm]

/-- Reversed bridge: `Nat.evalDigitsWord p w = evalWordMSD p w.reverse`. -/
theorem evalDigitsWord_eq_evalWordMSD_reverse (p : ℕ) (w : List (Fin p)) :
    Nat.evalDigitsWord p w = evalWordMSD p w.reverse := by
  rw [evalWordMSD_eq_evalDigitsWord_reverse, List.reverse_reverse]

/-- Every base-`p` word (`2 ≤ p`) evaluates strictly below `p ^ w.length`. -/
theorem evalWordMSD_lt_pow {p : ℕ} (hp : 2 ≤ p) (w : List (Fin p)) :
    evalWordMSD p w < p ^ w.length := by
  rw [evalWordMSD_eq_evalDigitsWord_reverse, ← List.length_reverse]
  exact Nat.evalDigitsWord_lt_pow hp w.reverse

/-- Every `n < p ^ m` (`2 ≤ p`) is represented in MSD order by a word of length `m`. -/
theorem exists_evalWordMSD_eq_of_lt_pow {p : ℕ} (hp : 2 ≤ p) {n m : ℕ} (hn : n < p ^ m) :
    ∃ w : List (Fin p), w.length = m ∧ evalWordMSD p w = n := by
  obtain ⟨u, hlen, heq⟩ := Nat.exists_evalDigitsWord_eq_of_lt_pow hp hn
  refine ⟨u.reverse, by simpa using hlen, ?_⟩
  rw [evalWordMSD_eq_evalDigitsWord_reverse, List.reverse_reverse, heq]

/-- Leading zeros do not change `evalWordMSD`. -/
@[simp, grind =] theorem evalWordMSD_replicate_zero_append (p : ℕ) [NeZero p]
    (m : ℕ) (w : List (Fin p)) :
    evalWordMSD p (List.replicate m 0 ++ w) = evalWordMSD p w := by
  rw [evalWordMSD_eq_evalDigitsWord_reverse, List.reverse_append, List.reverse_replicate,
    Nat.evalDigitsWord_append_replicate_zero, ← evalWordMSD_eq_evalDigitsWord_reverse]

/-- Injectivity of `evalWordMSD p` on words of fixed length `m` (`2 ≤ p`). -/
theorem evalWordMSD_injective_of_length_eq {p : ℕ} (hp : 2 ≤ p) :
    ∀ {u v : List (Fin p)}, u.length = v.length → evalWordMSD p u = evalWordMSD p v → u = v
  | [], [], _, _ => rfl
  | a :: u, b :: v, hlen, heq => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    rw [evalWordMSD_cons, evalWordMSD_cons, hlen] at heq
    have hu : evalWordMSD p u < p ^ v.length := hlen ▸ evalWordMSD_lt_pow hp u
    have hv : evalWordMSD p v < p ^ v.length := evalWordMSD_lt_pow hp v
    have hp_pos : 0 < p ^ v.length := Nat.pow_pos (by omega)
    have hab_val : a.val = b.val := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : (a.val + 1) * p ^ v.length ≤ b.val * p ^ v.length :=
          Nat.mul_le_mul_right _ hlt
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      · have h1 : (b.val + 1) * p ^ v.length ≤ a.val * p ^ v.length :=
          Nat.mul_le_mul_right _ hgt
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
    have hab : a = b := Fin.ext hab_val
    subst hab
    congr 1
    exact evalWordMSD_injective_of_length_eq hp hlen (by omega)

/-- MSD evaluation of a tuple word `w : List (Fin d → Fin p)` in `Fin d → ℕ`. -/
def evalTupleMSD (p : ℕ) {d : ℕ} (w : List (Fin d → Fin p)) (j : Fin d) : ℕ :=
  evalWordMSD p (w.map (· j))

/-- Tuple MSD evaluation equals `Nat.evalTupleWord p w.reverse`. -/
theorem evalTupleMSD_eq_evalTupleWord_reverse (p : ℕ) {d : ℕ} (w : List (Fin d → Fin p)) :
    evalTupleMSD p w = Nat.evalTupleWord p w.reverse := by
  funext j
  simp only [evalTupleMSD, Nat.evalTupleWord_def, evalWordMSD_eq_evalDigitsWord_reverse,
    List.map_reverse]

/-- Every coordinate of `evalTupleMSD p w` (`2 ≤ p`) is strictly below `p ^ w.length`. -/
theorem evalTupleMSD_lt_pow {p : ℕ} (hp : 2 ≤ p) {d : ℕ} (w : List (Fin d → Fin p)) (j : Fin d) :
    evalTupleMSD p w j < p ^ w.length := by
  rw [evalTupleMSD_eq_evalTupleWord_reverse, ← List.length_reverse]
  exact Nat.evalTupleWord_lt_pow hp w.reverse j

/-- Every `d`-tuple strictly below `p ^ m` (`2 ≤ p`) is represented in MSD order by a length-`m`
word. -/
theorem exists_evalTupleMSD_eq_of_forall_lt_pow {p : ℕ} (hp : 2 ≤ p) {d m : ℕ} {x : Fin d → ℕ}
    (hx : ∀ j, x j < p ^ m) :
    ∃ w : List (Fin d → Fin p), w.length = m ∧ evalTupleMSD p w = x := by
  obtain ⟨u, hlen, heq⟩ := Nat.exists_evalTupleWord_eq_of_forall_lt_pow hp hx
  refine ⟨u.reverse, by simpa using hlen, ?_⟩
  rw [evalTupleMSD_eq_evalTupleWord_reverse, List.reverse_reverse, heq]

/-- Set of natural numbers encoded in base `p` by words in `L : Language (Fin p)`. -/
def evalLangMSD (p : ℕ) (L : Language (Fin p)) : Set ℕ :=
  {n : ℕ | ∃ w ∈ L, evalWordMSD p w = n}

@[simp, grind =] theorem mem_evalLangMSD_iff (p : ℕ) (L : Language (Fin p)) (n : ℕ) :
    n ∈ evalLangMSD p L ↔ ∃ w ∈ L, evalWordMSD p w = n := Iff.rfl

/-- Set of `d`-tuples encoded in base `p` by words in `L : Language (Fin d → Fin p)`. -/
def evalTupleLangMSD (p : ℕ) {d : ℕ} (L : Language (Fin d → Fin p)) : Set (Fin d → ℕ) :=
  {x : Fin d → ℕ | ∃ w ∈ L, evalTupleMSD p w = x}

@[simp, grind =] theorem mem_evalTupleLangMSD_iff (p : ℕ) {d : ℕ}
    (L : Language (Fin d → Fin p)) (x : Fin d → ℕ) :
    x ∈ evalTupleLangMSD p L ↔ ∃ w ∈ L, evalTupleMSD p w = x := Iff.rfl

/-! ### 2. Bit-Length and Language-Slice Counting Functions -/

/-- Bit-length counting function $d_M(n) := \#(M \cap \{p^{n-1}, \dots, p^n - 1\})$. -/
noncomputable def bitLengthCount (p : ℕ) (M : Set ℕ) (n : ℕ) : ℕ :=
  (M ∩ Set.Ico (p ^ (n - 1)) (p ^ n)).ncard

/-- Definitional unfolding of `bitLengthCount`. -/
theorem bitLengthCount_def (p : ℕ) (M : Set ℕ) (n : ℕ) :
    bitLengthCount p M n = (M ∩ Set.Ico (p ^ (n - 1)) (p ^ n)).ncard := rfl

/-- Language slice counting function $d_L(n) := \#(L \cap \Sigma^n)$. -/
noncomputable def langSliceCount {α : Type*} (L : Language α) (n : ℕ) : ℕ :=
  {w : List α | w.length = n ∧ w ∈ L}.ncard

/-- If `L : Language (Fin p)` (`2 ≤ p`) is closed under dropping leading zeros, then for `1 ≤ n`
every number in `[p^(n-1), p^n)` in `evalLangMSD p L` arises from a word of length `n` in `L`. -/
theorem bitLengthCount_evalLangMSD_le_of_drop_zero {p : ℕ} (hp : 2 ≤ p) (L : Language (Fin p))
    (hdrop : ∀ w : List (Fin p), ⟨0, by omega⟩ :: w ∈ L → w ∈ L) {n : ℕ} (hn : 1 ≤ n) :
    bitLengthCount p (evalLangMSD p L) n ≤ langSliceCount L n := by
  have hp0 : 0 < p := by omega
  let z0 : Fin p := ⟨0, hp0⟩
  have hdrop_rep : ∀ (k : ℕ) (v : List (Fin p)), List.replicate k z0 ++ v ∈ L → v ∈ L := by
    intro k v hkv
    induction k with
    | zero => exact hkv
    | succ k ih => exact ih (hdrop _ hkv)
  have hfin_img : (evalWordMSD p '' {w : List (Fin p) | w.length = n ∧ w ∈ L}).Finite :=
    (Set.finite_lt_nat (p ^ n)).subset
      (by rintro x ⟨w, hw, rfl⟩; exact hw.1 ▸ evalWordMSD_lt_pow hp w)
  have hfin_words : {w : List (Fin p) | w.length = n ∧ w ∈ L}.Finite :=
    Set.Finite.of_finite_image hfin_img fun u hu v hv heq ↦
      evalWordMSD_injective_of_length_eq hp (hu.1.trans hv.1.symm) heq
  have hsub : evalLangMSD p L ∩ Set.Ico (p ^ (n - 1)) (p ^ n) ⊆
      evalWordMSD p '' {w : List (Fin p) | w.length = n ∧ w ∈ L} := by
    rintro x ⟨⟨w, hwL, rfl⟩, hxlo, hxhi⟩
    have hlen_ge : n ≤ w.length := by
      by_contra hlt; rw [not_le] at hlt
      have hw_lt : evalWordMSD p w < p ^ w.length := evalWordMSD_lt_pow hp w
      have hpow_le : p ^ w.length ≤ p ^ (n - 1) := Nat.pow_le_pow_right hp0 (by omega)
      omega
    obtain ⟨u, v, huv, hulen⟩ : ∃ u v : List (Fin p), w = u ++ v ∧ u.length = w.length - n :=
      ⟨w.take (w.length - n), w.drop (w.length - n), (List.take_append_drop _ _).symm,
        by rw [List.length_take]; omega⟩
    have hvlen : v.length = n := by
      have := congrArg List.length huv; simp [hulen] at this; omega
    have hu_zero : evalWordMSD p u = 0 := by
      by_contra hne
      have h1 : 1 ≤ evalWordMSD p u := Nat.pos_of_ne_zero hne
      have hw_eq := evalWordMSD_append p u v
      rw [← huv, hvlen] at hw_eq
      have : p ^ n ≤ evalWordMSD p u * p ^ n := Nat.le_mul_of_pos_left _ h1
      omega
    have hv_eq : evalWordMSD p v = evalWordMSD p w := by
      rw [huv, evalWordMSD_append, hu_zero, Nat.zero_mul, Nat.zero_add]
    have hu_zeros : u = List.replicate (w.length - n) z0 := by
      apply evalWordMSD_injective_of_length_eq hp (by simp [hulen])
      rw [hu_zero, evalWordMSD_eq_evalDigitsWord_reverse, List.reverse_replicate]
      clear huv hulen hvlen hu_zero hv_eq hxlo hxhi hwL
      induction (w.length - n) with
      | zero => rfl
      | succ k ih =>
        rw [List.replicate_succ, Nat.evalDigitsWord_cons]
        rw [Nat.zero_add, ← ih, Nat.mul_zero]
    refine ⟨v, ⟨hvlen, hdrop_rep (w.length - n) v ?_⟩, hv_eq⟩
    rwa [huv, hu_zeros] at hwL
  exact (Set.ncard_le_ncard hsub (hfin_words.image _)).trans (Set.ncard_image_le hfin_words)

/-! ### 3. Relational Büchi Arithmetic $\langle \mathbb{N}, 0, 1, +, V_p \rangle$ and Hierarchy -/

/-- Linear term $c + \sum_{i < k} a_i x_i$ in `k` natural-number variables. -/
@[ext]
structure LinTerm (k : ℕ) where
  /-- Constant natural-number offset. -/
  const : ℕ
  /-- Coefficient vector in `Fin k → ℕ`. -/
  coeff : Fin k → ℕ
  deriving DecidableEq

namespace LinTerm

variable {k : ℕ}

/-- Evaluation of a `LinTerm k` at `xs : Fin k → ℕ`. -/
def eval (t : LinTerm k) (xs : Fin k → ℕ) : ℕ :=
  t.const + ∑ i : Fin k, t.coeff i * xs i

/-- Definitional unfolding of `LinTerm.eval`. -/
theorem eval_def (t : LinTerm k) (xs : Fin k → ℕ) :
    t.eval xs = t.const + ∑ i : Fin k, t.coeff i * xs i := rfl

/-- Constant linear term `c`. -/
def ofConst (c : ℕ) : LinTerm k := ⟨c, fun _ ↦ 0⟩

/-- Variable term `x_i`. -/
def var (i : Fin k) : LinTerm k := ⟨0, Pi.single i 1⟩

instance : Zero (LinTerm k) := ⟨ofConst 0⟩
instance : Add (LinTerm k) := ⟨fun t₁ t₂ ↦ ⟨t₁.const + t₂.const, fun i ↦ t₁.coeff i + t₂.coeff i⟩⟩
instance : SMul ℕ (LinTerm k) := ⟨fun c t ↦ ⟨c * t.const, fun i ↦ c * t.coeff i⟩⟩

@[simp, grind =] theorem eval_zero (xs : Fin k → ℕ) : (0 : LinTerm k).eval xs = 0 := by
  change (ofConst 0 : LinTerm k).eval xs = 0; simp [eval, ofConst]

@[simp, grind =] theorem eval_ofConst (c : ℕ) (xs : Fin k → ℕ) :
    (ofConst c : LinTerm k).eval xs = c := by
  simp [eval, ofConst]

@[simp, grind =] theorem eval_var (i : Fin k) (xs : Fin k → ℕ) : (var i).eval xs = xs i := by
  rw [eval, var, zero_add, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro hi; exact absurd (Finset.mem_univ i) hi

@[simp, grind =] theorem eval_add (t₁ t₂ : LinTerm k) (xs : Fin k → ℕ) :
    (t₁ + t₂).eval xs = t₁.eval xs + t₂.eval xs := by
  change (t₁.const + t₂.const) + ∑ i : Fin k, (t₁.coeff i + t₂.coeff i) * xs i =
    (t₁.const + ∑ i : Fin k, t₁.coeff i * xs i) + (t₂.const + ∑ i : Fin k, t₂.coeff i * xs i)
  simp only [Nat.add_mul, Finset.sum_add_distrib]
  omega

@[simp, grind =] theorem eval_nsmul (c : ℕ) (t : LinTerm k) (xs : Fin k → ℕ) :
    (c • t).eval xs = c * t.eval xs := by
  simp only [eval, HSMul.hSMul, SMul.smul, Nat.mul_add, Finset.mul_sum, Nat.mul_assoc]

/-- Shifts a `LinTerm k` to `LinTerm (k + 1)` by inserting a fresh variable at `Fin.last k`. -/
def weakenLast (t : LinTerm k) : LinTerm (k + 1) :=
  ⟨t.const, Fin.snoc t.coeff 0⟩

@[simp, grind =] theorem eval_weakenLast (t : LinTerm k) (xs : Fin k → ℕ) (z : ℕ) :
    t.weakenLast.eval (Fin.snoc xs z) = t.eval xs := by
  simp only [eval, weakenLast, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, zero_mul,
    add_zero]

end LinTerm

/-- Relational Büchi arithmetic formulas over $\langle \mathbb{N}, 0, 1, +, V_p \rangle$ with `k`
free variables. -/
inductive BuchiRelFormula : ℕ → Type
  | falsum {k : ℕ} : BuchiRelFormula k
  | verum {k : ℕ} : BuchiRelFormula k
  | eq {k : ℕ} (t₁ t₂ : LinTerm k) : BuchiRelFormula k
  | vpRel {k : ℕ} (t₁ t₂ : LinTerm k) : BuchiRelFormula k
  | not {k : ℕ} (φ : BuchiRelFormula k) : BuchiRelFormula k
  | and {k : ℕ} (φ ψ : BuchiRelFormula k) : BuchiRelFormula k
  | or {k : ℕ} (φ ψ : BuchiRelFormula k) : BuchiRelFormula k
  | imp {k : ℕ} (φ ψ : BuchiRelFormula k) : BuchiRelFormula k
  | ex {k : ℕ} (φ : BuchiRelFormula (k + 1)) : BuchiRelFormula k
  | all {k : ℕ} (φ : BuchiRelFormula (k + 1)) : BuchiRelFormula k

namespace BuchiRelFormula

/-- Satisfaction of `BuchiRelFormula k` in base `p` (`V_p(a, b)` holds iff `0 < b ∧ a = powVal p b`,
so `V_p(x, 0)` never holds). -/
def Realize (p : ℕ) : ∀ {k : ℕ}, BuchiRelFormula k → (Fin k → ℕ) → Prop
  | _, .falsum, _ => False
  | _, .verum, _ => True
  | _, .eq t₁ t₂, xs => t₁.eval xs = t₂.eval xs
  | _, .vpRel t₁ t₂, xs => 0 < t₂.eval xs ∧ t₁.eval xs = Nat.powVal p (t₂.eval xs)
  | _, .not φ, xs => ¬ Realize p φ xs
  | _, .and φ ψ, xs => Realize p φ xs ∧ Realize p ψ xs
  | _, .or φ ψ, xs => Realize p φ xs ∨ Realize p ψ xs
  | _, .imp φ ψ, xs => Realize p φ xs → Realize p ψ xs
  | _, .ex φ, xs => ∃ z : ℕ, Realize p φ (Fin.snoc xs z)
  | _, .all φ, xs => ∀ z : ℕ, Realize p φ (Fin.snoc xs z)

@[simp, grind =] theorem realize_falsum (p k : ℕ) (xs : Fin k → ℕ) :
    (falsum : BuchiRelFormula k).Realize p xs ↔ False := Iff.rfl

@[simp, grind =] theorem realize_verum (p k : ℕ) (xs : Fin k → ℕ) :
    (verum : BuchiRelFormula k).Realize p xs ↔ True := Iff.rfl

@[simp, grind =] theorem realize_eq {k : ℕ} (p : ℕ) (t₁ t₂ : LinTerm k) (xs : Fin k → ℕ) :
    (eq t₁ t₂).Realize p xs ↔ t₁.eval xs = t₂.eval xs := Iff.rfl

@[simp, grind =] theorem realize_vpRel {k : ℕ} (p : ℕ) (t₁ t₂ : LinTerm k) (xs : Fin k → ℕ) :
    (vpRel t₁ t₂).Realize p xs ↔ 0 < t₂.eval xs ∧ t₁.eval xs = Nat.powVal p (t₂.eval xs) :=
  Iff.rfl

@[simp, grind =] theorem realize_not {k : ℕ} (p : ℕ) (φ : BuchiRelFormula k) (xs : Fin k → ℕ) :
    (not φ).Realize p xs ↔ ¬ φ.Realize p xs := Iff.rfl

@[simp, grind =] theorem realize_and {k : ℕ} (p : ℕ) (φ ψ : BuchiRelFormula k) (xs : Fin k → ℕ) :
    (and φ ψ).Realize p xs ↔ φ.Realize p xs ∧ ψ.Realize p xs := Iff.rfl

@[simp, grind =] theorem realize_or {k : ℕ} (p : ℕ) (φ ψ : BuchiRelFormula k) (xs : Fin k → ℕ) :
    (or φ ψ).Realize p xs ↔ φ.Realize p xs ∨ ψ.Realize p xs := Iff.rfl

@[simp, grind =] theorem realize_imp {k : ℕ} (p : ℕ) (φ ψ : BuchiRelFormula k) (xs : Fin k → ℕ) :
    (imp φ ψ).Realize p xs ↔ (φ.Realize p xs → ψ.Realize p xs) := Iff.rfl

@[simp, grind =] theorem realize_ex {k : ℕ} (p : ℕ) (φ : BuchiRelFormula (k + 1))
    (xs : Fin k → ℕ) :
    (ex φ).Realize p xs ↔ ∃ z : ℕ, φ.Realize p (Fin.snoc xs z) := Iff.rfl

@[simp, grind =] theorem realize_all {k : ℕ} (p : ℕ) (φ : BuchiRelFormula (k + 1))
    (xs : Fin k → ℕ) :
    (all φ).Realize p xs ↔ ∀ z : ℕ, φ.Realize p (Fin.snoc xs z) := Iff.rfl

/-- Power-of-`p` macro $P_p(t) \equiv V_p(t, t)$. -/
def powPred {k : ℕ} (t : LinTerm k) : BuchiRelFormula k := .vpRel t t

@[simp, grind =] theorem realize_powPred {k : ℕ} {p : ℕ} (hp : 2 ≤ p) (t : LinTerm k)
    (xs : Fin k → ℕ) :
    (powPred t).Realize p xs ↔ ∃ m : ℕ, t.eval xs = p ^ m := by
  simp only [powPred, realize_vpRel]
  constructor
  · rintro ⟨hpos, heq⟩; exact (Nat.powVal_eq_self_iff hp hpos).mp heq.symm
  · rintro ⟨m, hm⟩; rw [hm]
    exact ⟨Nat.pow_pos (by omega), (Nat.powVal_pow hp m).symm⟩

/-- Order macro $t_1 \le t_2 \equiv \exists z,\, t_1 + z = t_2$. -/
def leEx {k : ℕ} (t₁ t₂ : LinTerm k) : BuchiRelFormula k :=
  .ex (.eq (t₁.weakenLast + .var (Fin.last k)) t₂.weakenLast)

@[simp, grind =] theorem realize_leEx {k : ℕ} (p : ℕ) (t₁ t₂ : LinTerm k) (xs : Fin k → ℕ) :
    (leEx t₁ t₂).Realize p xs ↔ t₁.eval xs ≤ t₂.eval xs := by
  simp only [leEx, realize_ex, realize_eq, LinTerm.eval_add, LinTerm.eval_weakenLast,
    LinTerm.eval_var, Fin.snoc_last]
  exact ⟨fun ⟨z, hz⟩ ↦ hz ▸ Nat.le_add_right _ _,
    fun h ↦ ⟨t₂.eval xs - t₁.eval xs, Nat.add_sub_of_le h⟩⟩

/-- Strict order macro $t_1 < t_2 \equiv t_1 + 1 \le t_2$. -/
def ltEx {k : ℕ} (t₁ t₂ : LinTerm k) : BuchiRelFormula k :=
  leEx (t₁ + .ofConst 1) t₂

@[simp, grind =] theorem realize_ltEx {k : ℕ} (p : ℕ) (t₁ t₂ : LinTerm k) (xs : Fin k → ℕ) :
    (ltEx t₁ t₂).Realize p xs ↔ t₁.eval xs < t₂.eval xs := by
  simp only [ltEx, realize_leEx, LinTerm.eval_add, LinTerm.eval_ofConst]
  omega

/-- Quantifier-free relational Büchi formulas. -/
inductive IsQF : ∀ {k : ℕ}, BuchiRelFormula k → Prop
  | falsum {k : ℕ} : IsQF (.falsum : BuchiRelFormula k)
  | verum {k : ℕ} : IsQF (.verum : BuchiRelFormula k)
  | eq {k : ℕ} (t₁ t₂ : LinTerm k) : IsQF (.eq t₁ t₂)
  | vpRel {k : ℕ} (t₁ t₂ : LinTerm k) : IsQF (.vpRel t₁ t₂)
  | not {k : ℕ} {φ : BuchiRelFormula k} (h : IsQF φ) : IsQF (.not φ)
  | and {k : ℕ} {φ ψ : BuchiRelFormula k} (hφ : IsQF φ) (hψ : IsQF ψ) : IsQF (.and φ ψ)
  | or {k : ℕ} {φ ψ : BuchiRelFormula k} (hφ : IsQF φ) (hψ : IsQF ψ) : IsQF (.or φ ψ)
  | imp {k : ℕ} {φ ψ : BuchiRelFormula k} (hφ : IsQF φ) (hψ : IsQF ψ) : IsQF (.imp φ ψ)

/-- Positive existential relational Büchi formulas (negation-free, built from `=`, `V_p`, `∧`, `∨`,
`∃`). -/
inductive IsPosExistential : ∀ {k : ℕ}, BuchiRelFormula k → Prop
  | falsum {k : ℕ} : IsPosExistential (.falsum : BuchiRelFormula k)
  | verum {k : ℕ} : IsPosExistential (.verum : BuchiRelFormula k)
  | eq {k : ℕ} (t₁ t₂ : LinTerm k) : IsPosExistential (.eq t₁ t₂)
  | vpRel {k : ℕ} (t₁ t₂ : LinTerm k) : IsPosExistential (.vpRel t₁ t₂)
  | and {k : ℕ} {φ ψ : BuchiRelFormula k} (hφ : IsPosExistential φ)
      (hψ : IsPosExistential ψ) : IsPosExistential (.and φ ψ)
  | or {k : ℕ} {φ ψ : BuchiRelFormula k} (hφ : IsPosExistential φ)
      (hψ : IsPosExistential ψ) : IsPosExistential (.or φ ψ)
  | ex {k : ℕ} {φ : BuchiRelFormula (k + 1)} (h : IsPosExistential φ) : IsPosExistential (.ex φ)

mutual
/-- `IsSigma i φ` asserts that `φ` is in the $\Sigma_i$ quantifier-alternation prefix class. -/
inductive IsSigma : ℕ → ∀ {k : ℕ}, BuchiRelFormula k → Prop
  | of_qf {i k : ℕ} {φ : BuchiRelFormula k} (h : IsQF φ) : IsSigma i φ
  | of_pi {i k : ℕ} {φ : BuchiRelFormula k} (h : IsPi i φ) : IsSigma (i + 1) φ
  | ex {i k : ℕ} {φ : BuchiRelFormula (k + 1)} (h : IsSigma (i + 1) φ) : IsSigma (i + 1) (.ex φ)

/-- `IsPi i φ` asserts that `φ` is in the $\Pi_i$ quantifier-alternation prefix class. -/
inductive IsPi : ℕ → ∀ {k : ℕ}, BuchiRelFormula k → Prop
  | of_qf {i k : ℕ} {φ : BuchiRelFormula k} (h : IsQF φ) : IsPi i φ
  | of_sigma {i k : ℕ} {φ : BuchiRelFormula k} (h : IsSigma i φ) : IsPi (i + 1) φ
  | all {i k : ℕ} {φ : BuchiRelFormula (k + 1)} (h : IsPi (i + 1) φ) : IsPi (i + 1) (.all φ)
end

/-- Presburger-only relational formulas (no `V_p` atomic predicates). -/
inductive IsPresburger : ∀ {k : ℕ}, BuchiRelFormula k → Prop
  | falsum {k : ℕ} : IsPresburger (.falsum : BuchiRelFormula k)
  | verum {k : ℕ} : IsPresburger (.verum : BuchiRelFormula k)
  | eq {k : ℕ} (t₁ t₂ : LinTerm k) : IsPresburger (.eq t₁ t₂)
  | not {k : ℕ} {φ : BuchiRelFormula k} (h : IsPresburger φ) : IsPresburger (.not φ)
  | and {k : ℕ} {φ ψ : BuchiRelFormula k} (hφ : IsPresburger φ) (hψ : IsPresburger ψ) :
      IsPresburger (.and φ ψ)
  | or {k : ℕ} {φ ψ : BuchiRelFormula k} (hφ : IsPresburger φ) (hψ : IsPresburger ψ) :
      IsPresburger (.or φ ψ)
  | imp {k : ℕ} {φ ψ : BuchiRelFormula k} (hφ : IsPresburger φ) (hψ : IsPresburger ψ) :
      IsPresburger (.imp φ ψ)
  | ex {k : ℕ} {φ : BuchiRelFormula (k + 1)} (h : IsPresburger φ) : IsPresburger (.ex φ)
  | all {k : ℕ} {φ : BuchiRelFormula (k + 1)} (h : IsPresburger φ) : IsPresburger (.all φ)

end BuchiRelFormula

/-- $\Sigma_i\text{-}\mathbf{BA}_p$: sets of natural numbers definable by a $\Sigma_i$-formula of
Büchi arithmetic of base `p`. -/
def definableSigmaBA (p i : ℕ) : Set (Set ℕ) :=
  {M : Set ℕ | ∃ φ : BuchiRelFormula 1, φ.IsSigma i ∧ ∀ x : ℕ, x ∈ M ↔ φ.Realize p ![x]}

/-- $\mathbf{BA}_p := \bigcup_{i \ge 1} \Sigma_i\text{-}\mathbf{BA}_p$: sets of natural numbers
definable in Büchi arithmetic of base `p`. -/
def definableBA (p : ℕ) : Set (Set ℕ) :=
  ⋃ i ≥ 1, definableSigmaBA p i

/-- $\mathbf{PA}$: sets of natural numbers definable in Presburger arithmetic. -/
def definablePA : Set (Set ℕ) :=
  {M : Set ℕ | ∃ φ : BuchiRelFormula 1, φ.IsPresburger ∧ ∀ x : ℕ, x ∈ M ↔ φ.Realize 2 ![x]}

/-! ### 4. Negation Elimination -/

/-- Positive existential formula for $\neg P_p(x)$:
$x = 0 \vee \exists y\,\exists z\colon x = y + z \wedge V_p(y, x) \wedge 0 < z$. -/
def negPowPredRepaired {k : ℕ} (t : LinTerm k) : BuchiRelFormula k :=
  let t2 := t.weakenLast.weakenLast
  let y : LinTerm (k + 2) := .var (Fin.castSucc (Fin.last k))
  let z : LinTerm (k + 2) := .var (Fin.last (k + 1))
  .or (.eq t 0) (.ex (.ex (.and (.eq t2 (y + z))
    (.and (.vpRel y t2) (BuchiRelFormula.ltEx 0 z)))))

/-- Correctness of `negPowPredRepaired` for every `p ≥ 2`. -/
theorem realize_negPowPredRepaired {k : ℕ} {p : ℕ} (hp : 2 ≤ p) (t : LinTerm k)
    (xs : Fin k → ℕ) :
    (negPowPredRepaired t).Realize p xs ↔ ¬ (BuchiRelFormula.powPred t).Realize p xs := by
  rw [BuchiRelFormula.realize_powPred hp]
  simp only [negPowPredRepaired, BuchiRelFormula.realize_or, BuchiRelFormula.realize_eq,
    LinTerm.eval_zero, BuchiRelFormula.realize_ex, BuchiRelFormula.realize_and,
    BuchiRelFormula.realize_vpRel, BuchiRelFormula.realize_ltEx, LinTerm.eval_weakenLast,
    LinTerm.eval_add, LinTerm.eval_var, Fin.snoc_castSucc, Fin.snoc_last]
  constructor
  · rintro (h0 | ⟨y, z, hsum, ⟨_, hy⟩, hzpos⟩) ⟨m, hm⟩
    · rw [hm] at h0; exact (Nat.pow_pos (by omega)).ne' h0
    · rw [hm, Nat.powVal_pow hp m] at hy
      omega
  · intro hnot
    rcases eq_or_ne (t.eval xs) 0 with h0 | hpos
    · exact Or.inl h0
    · right
      have hxpos : 0 < t.eval xs := Nat.pos_of_ne_zero hpos
      refine ⟨Nat.powVal p (t.eval xs), t.eval xs - Nat.powVal p (t.eval xs), ?_, ⟨hxpos, rfl⟩, ?_⟩
      · exact (Nat.add_sub_of_le (Nat.le_of_dvd hxpos (Nat.powVal_dvd p (t.eval xs)))).symm
      · have hle : Nat.powVal p (t.eval xs) ≤ t.eval xs :=
          Nat.le_of_dvd hxpos (Nat.powVal_dvd p (t.eval xs))
        have hne : Nat.powVal p (t.eval xs) ≠ t.eval xs := fun heq ↦
          hnot ((Nat.powVal_eq_self_iff hp hxpos).mp heq)
        omega

/-- Positive existential formula for $\neg V_p(x, y)$ (matching `main.tex`, line 392):
$y = 0 \vee \neg P_p(x) \vee \exists z\colon V_p(z, y) \wedge (x + 1 \le z \vee z + 1 \le x)$. -/
def negVpRepaired {k : ℕ} (t₁ t₂ : LinTerm k) : BuchiRelFormula k :=
  let t₁' := t₁.weakenLast
  let t₂' := t₂.weakenLast
  let z : LinTerm (k + 1) := .var (Fin.last k)
  .or (.eq t₂ 0) (.or (negPowPredRepaired t₁)
    (.ex (.and (.vpRel z t₂')
      (.or (BuchiRelFormula.ltEx t₁' z) (BuchiRelFormula.ltEx z t₁')))))

/-- Correctness of `negVpRepaired` for every `p ≥ 2`. -/
theorem realize_negVpRepaired {k : ℕ} {p : ℕ} (hp : 2 ≤ p) (t₁ t₂ : LinTerm k)
    (xs : Fin k → ℕ) :
    (negVpRepaired t₁ t₂).Realize p xs ↔ ¬ (BuchiRelFormula.vpRel t₁ t₂).Realize p xs := by
  simp only [negVpRepaired, BuchiRelFormula.realize_or, BuchiRelFormula.realize_eq,
    LinTerm.eval_zero, realize_negPowPredRepaired hp, BuchiRelFormula.realize_powPred hp,
    BuchiRelFormula.realize_ex, BuchiRelFormula.realize_and, BuchiRelFormula.realize_vpRel,
    BuchiRelFormula.realize_ltEx, LinTerm.eval_weakenLast, LinTerm.eval_var, Fin.snoc_last]
  constructor
  · rintro (hy0 | hnotP | ⟨z, ⟨_, hz⟩, hne⟩) ⟨hypos, heq⟩
    · omega
    · exact hnotP ⟨multiplicity p (t₂.eval xs),
        heq.trans (Nat.powVal_eq_pow_multiplicity hp hypos)⟩
    · rw [hz, ← heq] at hne; omega
  · intro hnot
    rcases eq_or_ne (t₂.eval xs) 0 with hy0 | hypos
    · exact Or.inl hy0
    · right; right
      have hypos' : 0 < t₂.eval xs := Nat.pos_of_ne_zero hypos
      refine ⟨Nat.powVal p (t₂.eval xs), ⟨hypos', rfl⟩, ?_⟩
      have hne : t₁.eval xs ≠ Nat.powVal p (t₂.eval xs) := fun heq ↦ hnot ⟨hypos', heq⟩
      omega

/-! ### 5. Partial Deterministic Automata and Ultimately Periodic Sets -/

/-- Partial deterministic automaton $A = (Q, \Sigma, \delta, q_0, F)$ with potentially infinite
state set `Q` and partial transition function `step : Q → Σ → Option Q`. -/
structure PartialDFA (Q Alpha : Type*) where
  /-- Partial transition function $\delta : Q \times \Sigma \to Q \cup \{\bot\}$. -/
  step : Q → Alpha → Option Q
  /-- Initial state $q_0 \in Q$. -/
  start : Q
  /-- Accepting state set $F \subseteq Q$. -/
  accept : Set Q

namespace PartialDFA

variable {Q Alpha : Type*} (A : PartialDFA Q Alpha)

/-- Multi-step reachability $q \xrightarrow{w} r$ in a `PartialDFA`. -/
def Reaches : Q → List Alpha → Q → Prop
  | q, [], r => q = r
  | q, a :: w, r => ∃ s : Q, A.step q a = some s ∧ Reaches s w r

@[simp, grind =] theorem reaches_nil (q r : Q) : A.Reaches q [] r ↔ q = r := Iff.rfl

@[simp, grind =] theorem reaches_cons (q : Q) (a : Alpha) (w : List Alpha) (r : Q) :
    A.Reaches q (a :: w) r ↔ ∃ s : Q, A.step q a = some s ∧ A.Reaches s w r := Iff.rfl

/-- Concatenation characterization of `PartialDFA.Reaches`. -/
theorem reaches_append (q r : Q) (u v : List Alpha) :
    A.Reaches q (u ++ v) r ↔ ∃ s : Q, A.Reaches q u s ∧ A.Reaches s v r := by
  induction u generalizing q with
  | nil => simp
  | cons a u ih =>
    simp only [List.cons_append, reaches_cons, ih]
    exact ⟨fun ⟨s₁, hs₁, s₂, hs₂, hr⟩ ↦ ⟨s₂, ⟨s₁, hs₁, hs₂⟩, hr⟩,
      fun ⟨s₂, ⟨s₁, hs₁, hs₂⟩, hr⟩ ↦ ⟨s₁, hs₁, s₂, hs₂, hr⟩⟩

/-- Determinism of `PartialDFA.Reaches`: at most one target state can be reached on word `w`. -/
theorem reaches_unique {q r₁ r₂ : Q} {w : List Alpha}
    (h₁ : A.Reaches q w r₁) (h₂ : A.Reaches q w r₂) : r₁ = r₂ := by
  induction w generalizing q with
  | nil => exact h₁.symm.trans h₂
  | cons a w ih =>
    obtain ⟨s₁, hs₁, hr₁⟩ := h₁
    obtain ⟨s₂, hs₂, hr₂⟩ := h₂
    rw [hs₁] at hs₂
    cases hs₂
    exact ih hr₁ hr₂

/-- Language accepted by a `PartialDFA`. -/
def accepts : Language Alpha :=
  {w : List Alpha | ∃ qf ∈ A.accept, A.Reaches A.start w qf}

@[simp, grind =] theorem mem_accepts_iff (w : List Alpha) :
    w ∈ A.accepts ↔ ∃ qf ∈ A.accept, A.Reaches A.start w qf := Iff.rfl

/-- Completion of a `PartialDFA` to a total `DFA Alpha (Option Q)` by adding a sink state `none`. -/
def toDFA : DFA Alpha (Option Q) where
  step
    | some q, a => A.step q a
    | none, _ => none
  start := some A.start
  accept := {o : Option Q | ∃ q ∈ A.accept, o = some q}

private lemma toDFA_evalFrom_none (u : List Alpha) : A.toDFA.evalFrom none u = none := by
  induction u with
  | nil => rfl
  | cons _ _ ih => exact ih

private lemma toDFA_evalFrom_eq_some {q r : Q} {w : List Alpha} :
    A.toDFA.evalFrom (some q) w = some r ↔ A.Reaches q w r := by
  induction w generalizing q with
  | nil => simp [DFA.evalFrom, toDFA]
  | cons a w ih =>
    rw [DFA.evalFrom_cons, reaches_cons]
    change A.toDFA.evalFrom (A.step q a) w = some r ↔ _
    cases hstep : A.step q a with
    | none => simp [toDFA_evalFrom_none]
    | some s => simp [ih]

/-- `A.toDFA.accepts` coincides with `A.accepts`. -/
theorem toDFA_accepts : A.toDFA.accepts = A.accepts := by
  ext w
  simp only [DFA.mem_accepts, DFA.eval, toDFA, Set.mem_ofPred_eq, mem_accepts_iff]
  constructor
  · rintro ⟨qf, hqf, hev⟩; exact ⟨qf, hqf, (toDFA_evalFrom_eq_some A).mp hev⟩
  · rintro ⟨qf, hqf, hreach⟩; exact ⟨qf, hqf, (toDFA_evalFrom_eq_some A).mpr hreach⟩

/-- If `Q : Type` is finite (`Finite Q`), then `A.accepts` is regular (`Language.IsRegular`). -/
theorem isRegular_accepts {Q : Type} {Alpha : Type*} [Finite Q] (A : PartialDFA Q Alpha) :
    A.accepts.IsRegular := by
  classical
  have _ : Fintype (Option Q) := Fintype.ofFinite (Option Q)
  rw [← toDFA_accepts]
  exact ⟨Option Q, inferInstance, A.toDFA, rfl⟩

end PartialDFA

/-- Four-tuple representation $U = (t, \ell, B, R)$ of a 1D ultimately periodic set. -/
structure UltimatelyPeriodicTuple where
  /-- Threshold $t \ge 0$. -/
  threshold : ℕ
  /-- Period $\ell > 0$. -/
  period : ℕ
  /-- Positivity of period. -/
  period_pos : 0 < period
  /-- Bounded elements $B \subseteq \{0, \dots, t - 1\}$. -/
  base : Finset ℕ
  /-- Periodic residues $R \subseteq \{0, \dots, \ell - 1\}$. -/
  residues : Finset ℕ

namespace UltimatelyPeriodicTuple

/-- Set of natural numbers $\eval{U} := B \cup \{t + r + \ell \cdot i : r \in R, i \ge 0\}$. -/
def eval (U : UltimatelyPeriodicTuple) : Set ℕ :=
  (U.base : Set ℕ) ∪ {n : ℕ | ∃ r ∈ U.residues, ∃ i : ℕ, n = U.threshold + r + U.period * i}

@[simp, grind =] theorem mem_eval_iff (U : UltimatelyPeriodicTuple) (n : ℕ) :
    n ∈ U.eval ↔
      n ∈ U.base ∨ ∃ r ∈ U.residues, ∃ i : ℕ, n = U.threshold + r + U.period * i := Iff.rfl

end UltimatelyPeriodicTuple

end Papers.arxiv_2010_12892
