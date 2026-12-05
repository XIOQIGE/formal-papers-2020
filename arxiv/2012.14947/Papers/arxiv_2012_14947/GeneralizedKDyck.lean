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

public import PaperLib.Combinatorics.Analytic.LagrangeInversion
public import PaperLib.Combinatorics.RiordanGroup.Sequences
public import Papers.arxiv_2012_14947.ColoredMotzkin

import Mathlib.Data.Fintype.Vector
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Generalized $k$-Dyck Paths and Proper Riordan Arrays

This module formalizes generalized $k$-Dyck paths $\mathcal{D}_{n,m}^{k,a}$ of depth $a$
($0 \le a \le k - 1$), semilength $n$, and semiheight $m$, together with their terminal-block
recurrences and Riordan-group / Fuss–Catalan characterizations in Subsection 3.1 of *Colored
Motzkin Paths of Higher Order* (`arXiv:2012.14947`).

## Main declarations

- `validKDyckFrom`, `kDyckEndHeight`, `KGeneralizedDyckPath`, `kDyckCount`, `kDyckCount_def`:
  generalized $k$-Dyck paths staying weakly above $y = -a$ and their cardinalities
  $D_{n,m}^{k,a}$.
- `BinaryBlock`, `ValidZeroBlock`, `binaryBlockEquiv`, `card_binaryBlock`,
  `validZeroBlockEquiv`, `card_validZeroBlock`, `kDyckSuccSuccEquiv`, `kDyckSuccZeroEquiv`,
  `kDyckCount_succ_succ`, `kDyckCount_succ_zero`: length-$k$ terminal block decompositions and
  enumerative recurrences.
- `kDyckZSeries`, `coeff_kDyckZSeries`, `X_mul_kDyckZSeries`, `kDyckCount_eq_riordan_entry`:
  identification of $D^{k,a}$ with the proper Riordan array determined by $A(t) = (1 + t)^k$ and
  $Z(t) = ((1 + t)^k - (1 + t)^{k - a - 1}) / t$.
- `kDyck_riordan_d_and_h`: closed form $d(t) = C_k(t)^{a+1}$, $h(t) = t C_k(t)^k$ in terms of
  the $k$-Fuss–Catalan series $C_k(t)$.

## Source correspondence

Compiled source `main.tex` (`arXiv:2012.14947`), Subsection
:
- Theorem : `kDyckZSeries`,
  `coeff_kDyckZSeries`, `X_mul_kDyckZSeries`, `kDyckCount_eq_riordan_entry`.
- Corollary :
  `kDyck_riordan_d_and_h`.

## Formalization Notes

None in this module (the source erratum for Corollary  is
treated in `Papers.arxiv-2012.14947.GeneralizedKDyckBijection`).
-/

public section

namespace Papers.arxiv_2012_14947

open Finset PowerSeries

/-! ### Generalized $k$-Dyck Paths of Depth $a$ -/

/-- `validKDyckFrom k h h_end steps` holds when a walk using up-steps $U = (1, 1)$ (`true`) and
down-steps $D_{k-1} = (1, 1 - k)$ (`false`) starting at shifted height `h = y + a : ℕ` stays
weakly above `0` (i.e. $y \ge -a$) at every vertex and ends at shifted height `h_end`. -/
@[expose] def validKDyckFrom (k : ℕ) : ℕ → ℕ → List Bool → Prop
  | h, h_end, [] => h = h_end
  | h, h_end, true :: rest => validKDyckFrom k (h + 1) h_end rest
  | h, h_end, false :: rest => k - 1 ≤ h ∧ validKDyckFrom k (h - (k - 1)) h_end rest

instance instDecidableValidKDyckFrom (k : ℕ) :
    ∀ (h h_end : ℕ) (steps : List Bool), Decidable (validKDyckFrom k h h_end steps)
  | h, h_end, [] => inferInstanceAs (Decidable (h = h_end))
  | h, h_end, true :: rest => instDecidableValidKDyckFrom k (h + 1) h_end rest
  | h, h_end, false :: rest =>
    @instDecidableAnd _ _ (inferInstanceAs (Decidable (k - 1 ≤ h)))
      (instDecidableValidKDyckFrom k (h - (k - 1)) h_end rest)

@[simp]
theorem validKDyckFrom_nil (k h h_end : ℕ) :
    validKDyckFrom k h h_end [] ↔ h = h_end := Iff.rfl

@[simp]
theorem validKDyckFrom_cons_true (k h h_end : ℕ) (rest : List Bool) :
    validKDyckFrom k h h_end (true :: rest) ↔ validKDyckFrom k (h + 1) h_end rest := Iff.rfl

@[simp]
theorem validKDyckFrom_cons_false (k h h_end : ℕ) (rest : List Bool) :
    validKDyckFrom k h h_end (false :: rest) ↔
      k - 1 ≤ h ∧ validKDyckFrom k (h - (k - 1)) h_end rest := Iff.rfl

/-- Endpoint shifted height of a `Bool`-step sequence starting at shifted height `h : ℕ`. -/
@[expose] def kDyckEndHeight (k : ℕ) : ℕ → List Bool → ℕ
  | h, [] => h
  | h, true :: rest => kDyckEndHeight k (h + 1) rest
  | h, false :: rest => kDyckEndHeight k (h - (k - 1)) rest

@[simp]
theorem kDyckEndHeight_nil (k h : ℕ) : kDyckEndHeight k h [] = h := rfl

@[simp]
theorem kDyckEndHeight_cons_true (k h : ℕ) (rest : List Bool) :
    kDyckEndHeight k h (true :: rest) = kDyckEndHeight k (h + 1) rest := rfl

@[simp]
theorem kDyckEndHeight_cons_false (k h : ℕ) (rest : List Bool) :
    kDyckEndHeight k h (false :: rest) = kDyckEndHeight k (h - (k - 1)) rest := rfl

theorem kDyckEndHeight_eq_of_valid (k : ℕ) (steps : List Bool) :
    ∀ {h h_end : ℕ}, validKDyckFrom k h h_end steps → kDyckEndHeight k h steps = h_end := by
  induction steps with
  | nil => intro _ _ hval; exact hval
  | cons b rest ih =>
    intro h h_end hval
    cases b with
    | true => exact ih hval
    | false => exact ih hval.2

theorem validKDyckFrom_append_iff (k : ℕ) (p q : List Bool) :
    ∀ {h h_end : ℕ}, validKDyckFrom k h h_end (p ++ q) ↔
      validKDyckFrom k h (kDyckEndHeight k h p) p ∧
        validKDyckFrom k (kDyckEndHeight k h p) h_end q := by
  induction p with
  | nil => intro h h_end; simp
  | cons b p ih =>
    intro h h_end
    cases b with
    | true => simpa [List.cons_append] using ih (h := h + 1) (h_end := h_end)
    | false =>
      simp only [List.cons_append, validKDyckFrom_cons_false, kDyckEndHeight_cons_false]
      rw [ih (h := h - (k - 1)) (h_end := h_end)]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

theorem validKDyckFrom_height_balance {k : ℕ} (hk : 2 ≤ k) (steps : List Bool) :
    ∀ {h h_end : ℕ}, validKDyckFrom k h h_end steps →
      h_end + k * steps.count false = h + steps.length := by
  induction steps with
  | nil =>
    intro h h_end hval
    simp only [validKDyckFrom_nil] at hval
    simp [hval]
  | cons b rest ih =>
    intro h h_end hval
    cases b with
    | true =>
      have h1 := ih hval
      simp only [List.count_cons_of_ne (by decide : true ≠ false), List.length_cons] at h1 ⊢
      omega
    | false =>
      have h1 := ih hval.2
      have hge := hval.1
      have hmul : k * (rest.count false + 1) = k * rest.count false + k := by ring
      simp only [List.count_cons_self, List.length_cons] at h1 ⊢
      omega

/-- A **generalized $k$-Dyck path** of depth `a`, semilength `n`, and semiheight `m`: an integer
lattice path from `(0, 0)` to `(k * n, k * m)` using steps $U = (1, 1)$ (`true`) and
$D_{k-1} = (1, 1 - k)$ (`false`) that stays weakly above $y = -a$ at every vertex. -/
@[ext]
structure KGeneralizedDyckPath (k a n m : ℕ) where
  /-- The sequence of `k * n` steps. -/
  steps : List Bool
  /-- The path has length `k * n`. -/
  length_steps : steps.length = k * n
  /-- Starting at shifted height `a`, the path stays `≥ 0` and ends at `k * m + a`. -/
  valid : validKDyckFrom k a (k * m + a) steps
  deriving DecidableEq

namespace KGeneralizedDyckPath

/-- Equivalence embedding `KGeneralizedDyckPath k a n m` into valid length-`(k * n)` vectors. -/
def equivSubtypeVector (k a n m : ℕ) :
    KGeneralizedDyckPath k a n m ≃
      { v : List.Vector Bool (k * n) // validKDyckFrom k a (k * m + a) v.toList } where
  toFun P := ⟨⟨P.steps, P.length_steps⟩, P.valid⟩
  invFun v := ⟨v.1.toList, v.1.2, v.2⟩
  left_inv P := by cases P; rfl
  right_inv v := by rcases v with ⟨⟨_, _⟩, _⟩; rfl

instance instFintype (k a n m : ℕ) : Fintype (KGeneralizedDyckPath k a n m) :=
  Fintype.ofEquiv _ (equivSubtypeVector k a n m).symm

end KGeneralizedDyckPath

/-- The number $D_{n,m}^{k,a}$ of generalized $k$-Dyck paths of depth `a`, semilength `n`, and
semiheight `m`. -/
def kDyckCount (k a n m : ℕ) : ℕ :=
  Fintype.card (KGeneralizedDyckPath k a n m)

/-- Defining formula for `kDyckCount`. -/
theorem kDyckCount_def (k a n m : ℕ) :
    kDyckCount k a n m = Fintype.card (KGeneralizedDyckPath k a n m) := by
  unfold kDyckCount
  rfl

@[simp]
theorem kDyckCount_zero_zero (k a : ℕ) : kDyckCount k a 0 0 = 1 := by
  rw [kDyckCount_def, Fintype.card_eq_one_iff]
  refine ⟨⟨[], by simp, by simp⟩, fun P ↦ ?_⟩
  rcases P with ⟨steps, hlen, _⟩
  cases steps with
  | nil => rfl
  | cons _ _ => simp at hlen

theorem kDyckCount_eq_zero_of_lt {k : ℕ} (hk : 2 ≤ k) (a : ℕ) {n m : ℕ} (hnm : n < m) :
    kDyckCount k a n m = 0 := by
  rw [kDyckCount_def, Fintype.card_eq_zero_iff]
  refine ⟨fun P ↦ ?_⟩
  have hbal := validKDyckFrom_height_balance hk P.steps P.valid
  rw [P.length_steps] at hbal
  have : k * (m + P.steps.count false) = k * n := by linear_combination hbal
  have : m + P.steps.count false = n := Nat.eq_of_mul_eq_mul_left (by omega) this
  omega

@[simp]
theorem kDyckCount_zero_left {k : ℕ} (hk : 2 ≤ k) (a m : ℕ) :
    kDyckCount k a 0 m = if m = 0 then 1 else 0 := by
  split_ifs with hm
  · subst hm; exact kDyckCount_zero_zero k a
  · exact kDyckCount_eq_zero_of_lt hk a (Nat.pos_of_ne_zero hm)

/-! ### Length-$k$ Binary Blocks and Terminal Decomposition -/

/-- Length-`k` step blocks with `j` down-steps (`false`). -/
abbrev BinaryBlock (k j : ℕ) : Type :=
  { l : List Bool // l.length = k ∧ l.count false = j }

/-- Length-`k` step blocks with `j` down-steps that do not end with $U^{a+1}$. -/
abbrev ValidZeroBlock (k a j : ℕ) : Type :=
  { l : List Bool //
      l.length = k ∧ l.count false = j ∧ ¬ (List.replicate (a + 1) true <:+ l) }

instance instFintypeBinaryBlock (k j : ℕ) : Fintype (BinaryBlock k j) :=
  Fintype.ofEquiv { v : List.Vector Bool k // v.toList.count false = j }
    { toFun := fun v ↦ ⟨v.1.toList, v.1.2, v.2⟩
      invFun := fun w ↦ ⟨⟨w.1, w.2.1⟩, w.2.2⟩
      left_inv := fun v ↦ by rcases v with ⟨⟨_, _⟩, _⟩; rfl
      right_inv := fun w ↦ by rcases w with ⟨_, _, _⟩; rfl }

noncomputable instance instFintypeValidZeroBlock (k a j : ℕ) :
    Fintype (ValidZeroBlock k a j) := by
  classical
  exact Fintype.ofEquiv { w : BinaryBlock k j // ¬ (List.replicate (a + 1) true <:+ w.1) }
    { toFun := fun w ↦ ⟨w.1.1, w.1.2.1, w.1.2.2, w.2⟩
      invFun := fun v ↦ ⟨⟨v.1, v.2.1, v.2.2.1⟩, v.2.2.2⟩
      left_inv := fun w ↦ by rcases w with ⟨⟨_, _, _⟩, _⟩; rfl
      right_inv := fun v ↦ by rcases v with ⟨_, _, _, _⟩; rfl }

private def listBoolEquivFinset (k : ℕ) :
    { l : List Bool // l.length = k } ≃ Finset (Fin k) where
  toFun l := Finset.univ.filter fun i : Fin k ↦ l.1[i.val]'(by rw [l.2]; exact i.2) = false
  invFun s := ⟨List.ofFn fun i : Fin k ↦ decide (i ∉ s), by simp⟩
  left_inv l := by
    apply Subtype.ext
    apply List.ext_getElem
    · simp [l.2]
    · intro i hi1 hi2
      simp only [List.getElem_ofFn, Finset.mem_filter, Finset.mem_univ, true_and, decide_not]
      cases l.1[i] <;> simp
  right_inv s := by
    ext i
    simp

private theorem list_count_false_eq_sum (u : List Bool) :
    u.count false = ∑ i : Fin u.length, if u[i.val] = false then 1 else 0 := by
  induction u with
  | nil => simp
  | cons b rest ih =>
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    cases b <;> simp [ih, add_comm]

private theorem count_false_listBoolEquivFinset {k : ℕ}
    (l : { l : List Bool // l.length = k }) :
    l.1.count false = (listBoolEquivFinset k l).card := by
  rcases l with ⟨u, rfl⟩
  rw [list_count_false_eq_sum u, ← Finset.card_filter]
  rfl

/-- Canonical bijection between length-`k` blocks with `j` down-steps and `Fin (k.choose j)`. -/
noncomputable def binaryBlockEquiv (k j : ℕ) : BinaryBlock k j ≃ Fin (Nat.choose k j) :=
  ((Equiv.subtypeSubtypeEquivSubtypeInter (fun l : List Bool ↦ l.length = k)
    (fun l : List Bool ↦ l.count false = j)).symm.trans
    ((Equiv.subtypeEquiv (listBoolEquivFinset k)
        (q := fun s : Finset (Fin k) ↦ s.card = j) fun l ↦ by
      rw [count_false_listBoolEquivFinset]).trans
      (Fintype.equivFinOfCardEq (by simp [Fintype.card_finset_len]))))

theorem card_binaryBlock (k j : ℕ) : Fintype.card (BinaryBlock k j) = Nat.choose k j := by
  rw [Fintype.card_congr (binaryBlockEquiv k j), Fintype.card_fin]

private def badZeroBlockEquiv (k a j : ℕ) (hk : 1 ≤ k) (ha : a ≤ k - 1) :
    { w : BinaryBlock k j // List.replicate (a + 1) true <:+ w.1 } ≃
      BinaryBlock (k - 1 - a) j where
  toFun w :=
    ⟨w.1.1.take (k - 1 - a),
      by
        simp only [List.length_take, w.1.2.1]
        omega,
      by
        obtain ⟨p, hp⟩ := w.2
        have hplen : p.length = k - 1 - a := by
          have h1 := congrArg List.length hp
          rw [List.length_append, List.length_replicate, w.1.2.1] at h1
          omega
        have htake : w.1.1.take (k - 1 - a) = p := by
          rw [← hp]
          exact List.take_left' hplen
        rw [htake]
        have hc := w.1.2.2
        rw [← hp, List.count_append, List.count_replicate] at hc
        simp only [beq_iff_eq, Bool.true_eq_false, ↓reduceIte, add_zero] at hc
        exact hc⟩
  invFun u :=
    ⟨⟨u.1 ++ List.replicate (a + 1) true,
        by
          simp only [List.length_append, u.2.1, List.length_replicate]
          omega,
        by simp [List.count_append, List.count_replicate, u.2.2]⟩,
      ⟨u.1, rfl⟩⟩
  left_inv w := by
    apply Subtype.ext
    apply Subtype.ext
    obtain ⟨p, hp⟩ := w.2
    have hplen : p.length = k - 1 - a := by
      have h1 := congrArg List.length hp
      rw [List.length_append, List.length_replicate, w.1.2.1] at h1
      omega
    dsimp only
    rw [← hp, List.take_left' hplen]
  right_inv u := by
    apply Subtype.ext
    exact List.take_left' u.2.1

/-- Canonical bijection between valid `m = 0` length-`k` blocks with `j` down-steps and
`Fin (k.choose j - (k - 1 - a).choose j)`. -/
noncomputable def validZeroBlockEquiv (k a j : ℕ) (hk : 1 ≤ k) (ha : a ≤ k - 1) :
    ValidZeroBlock k a j ≃ Fin (Nat.choose k j - Nat.choose (k - 1 - a) j) := by
  classical
  refine Fintype.equivFinOfCardEq ?_
  have hcompl := Fintype.card_subtype_compl
    (fun w : BinaryBlock k j ↦ List.replicate (a + 1) true <:+ w.1)
  have hsub :
      Fintype.card { w : BinaryBlock k j // List.replicate (a + 1) true <:+ w.1 } =
        Nat.choose (k - 1 - a) j := by
    rw [Fintype.card_congr (badZeroBlockEquiv k a j hk ha), card_binaryBlock]
  have hvalid :
      Fintype.card (ValidZeroBlock k a j) =
        Fintype.card { w : BinaryBlock k j // ¬ (List.replicate (a + 1) true <:+ w.1) } :=
    Fintype.card_congr
      { toFun := fun v ↦ ⟨⟨v.1, v.2.1, v.2.2.1⟩, v.2.2.2⟩
        invFun := fun w ↦ ⟨w.1.1, w.1.2.1, w.1.2.2, w.2⟩
        left_inv := fun v ↦ by rcases v with ⟨_, _, _, _⟩; rfl
        right_inv := fun w ↦ by rcases w with ⟨⟨_, _, _⟩, _⟩; rfl }
  rw [hvalid, hcompl, card_binaryBlock, hsub]

theorem card_validZeroBlock (k a j : ℕ) (hk : 1 ≤ k) (ha : a ≤ k - 1) :
    Fintype.card (ValidZeroBlock k a j) = Nat.choose k j - Nat.choose (k - 1 - a) j := by
  rw [Fintype.card_congr (validZeroBlockEquiv k a j hk ha), Fintype.card_fin]

private theorem validKDyckFrom_block_of_pos_aux {k : ℕ} (hk : 2 ≤ k) (a m : ℕ) (hm : 1 ≤ m) :
    ∀ (l : List Bool) (h j : ℕ),
      l.count false = j → k * (m - 1 + j) + a ≤ h → h + l.length = k * m + a + k * j →
        validKDyckFrom k h (k * m + a) l
  | [], h, j, hj, _, hbal => by
    simp only [List.count_nil] at hj
    subst hj
    simp only [List.length_nil, mul_zero, add_zero] at hbal
    exact hbal
  | true :: rest, h, j, hj, hlo, hbal => by
    simp only [List.count_cons_of_ne (by decide : true ≠ false)] at hj
    simp only [List.length_cons] at hbal
    exact validKDyckFrom_block_of_pos_aux hk a m hm rest (h + 1) j hj (by omega) (by omega)
  | false :: rest, h, j, hj, hlo, hbal => by
    simp only [List.count_cons_self] at hj
    rcases j with _ | j'
    · omega
    · simp only [List.length_cons] at hbal
      have hge : k - 1 ≤ h := by
        have : k * 1 ≤ k * (m - 1 + (j' + 1)) := Nat.mul_le_mul_left k (by omega)
        omega
      have hmul1 : k * (m - 1 + j') + k = k * (m - 1 + (j' + 1)) := by ring
      have hmul2 : k * j' + k = k * (j' + 1) := by ring
      refine ⟨hge, validKDyckFrom_block_of_pos_aux hk a m hm rest (h - (k - 1)) j'
        (by omega) (by omega) (by omega)⟩

theorem validKDyckFrom_block_of_pos {k : ℕ} (hk : 2 ≤ k) (a m : ℕ) (hm : 1 ≤ m)
    {l : List Bool} (hlen : l.length = k) :
    validKDyckFrom k (k * (m - 1 + l.count false) + a) (k * m + a) l := by
  refine validKDyckFrom_block_of_pos_aux hk a m hm l _ (l.count false) rfl le_rfl ?_
  rw [hlen]
  have h1 : k * (m - 1) + k = k * m := by
    calc
      k * (m - 1) + k = k * (m - 1 + 1) := by ring
      _ = k * m := by rw [Nat.sub_add_cancel hm]
  calc
    k * (m - 1 + l.count false) + a + k
        = (k * (m - 1) + k) + a + k * l.count false := by ring
    _ = k * m + a + k * l.count false := by rw [h1]

private theorem suffix_replicate_of_not_validKDyckFrom {k a : ℕ} (hk : 2 ≤ k) (ha : a ≤ k - 1) :
    ∀ (l : List Bool) (h j : ℕ),
      l.length ≤ k → l.count false = j → h + l.length = a + k * j →
        ¬ validKDyckFrom k h a l → List.replicate (a + 1) true <:+ l
  | [], h, j, _, hj, hbal, hnot => by
    simp only [List.count_nil] at hj
    subst hj
    simp only [List.length_nil, add_zero, mul_zero] at hbal
    exact absurd hbal hnot
  | true :: rest, h, j, hlen, hj, hbal, hnot => by
    simp only [List.count_cons_of_ne (by decide : true ≠ false)] at hj
    simp only [List.length_cons] at hlen hbal
    have hsuf := suffix_replicate_of_not_validKDyckFrom hk ha rest (h + 1) j
      (by omega) hj (by omega) hnot
    exact hsuf.trans (List.suffix_cons true rest)
  | false :: rest, h, j, hlen, hj, hbal, hnot => by
    simp only [List.count_cons_self] at hj
    rcases j with _ | j'
    · omega
    · simp only [List.length_cons] at hlen hbal
      by_cases hge : k - 1 ≤ h
      · have hnot' : ¬ validKDyckFrom k (h - (k - 1)) a rest :=
          fun hv ↦ hnot ⟨hge, hv⟩
        have hmul : k * (j' + 1) = k * j' + k := by ring
        have hsuf := suffix_replicate_of_not_validKDyckFrom hk ha rest (h - (k - 1)) j'
          (by omega) (by omega) (by omega) hnot'
        exact hsuf.trans (List.suffix_cons false rest)
      · have hj0 : j' = 0 := by
          by_contra hjpos
          have : k * 2 ≤ k * (j' + 1) := Nat.mul_le_mul_left k (by omega)
          omega
        subst hj0
        have hzero : rest.count false = 0 := by omega
        have hall_true : rest = List.replicate rest.length true := by
          apply List.eq_replicate_of_mem
          intro b hb
          cases b with
          | true => rfl
          | false =>
            have hpos := List.count_pos_iff.mpr hb
            omega
        have hlen_ge : a + 1 ≤ rest.length := by omega
        have hsuf : List.replicate (a + 1) true <:+ rest := by
          rw [hall_true]
          exact ⟨List.replicate (rest.length - (a + 1)) true, by
            rw [← List.replicate_add, Nat.sub_add_cancel hlen_ge]⟩
        exact hsuf.trans (List.suffix_cons false rest)

theorem validKDyckFrom_block_zero_iff {k a : ℕ} (hk : 2 ≤ k) (ha : a ≤ k - 1)
    {j : ℕ} (hj : 1 ≤ j) {l : List Bool} (hlen : l.length = k) (hcnt : l.count false = j) :
    validKDyckFrom k (k * (j - 1) + a) a l ↔
      ¬ (List.replicate (a + 1) true <:+ l) := by
  constructor
  · intro hval ⟨p, hp⟩
    have h1 := (validKDyckFrom_append_iff k p (List.replicate (a + 1) true)).mp (hp ▸ hval)
    have hrep : ∀ (r h : ℕ), validKDyckFrom k h a (List.replicate r true) → h + r = a := by
      intro r
      induction r with
      | zero => intro h hr; exact hr
      | succ r ih =>
        intro h hr
        have := ih (h + 1) hr
        omega
    have := hrep (a + 1) _ h1.2
    omega
  · intro hnosuf
    by_contra hnot
    have hmul : k * (j - 1) + k = k * j := by
      calc
        k * (j - 1) + k = k * (j - 1 + 1) := by ring
        _ = k * j := by rw [Nat.sub_add_cancel hj]
    exact hnosuf (suffix_replicate_of_not_validKDyckFrom hk ha l (k * (j - 1) + a) j
      (by omega) hcnt (by omega) hnot)

private theorem count_false_le_length (l : List Bool) : l.count false ≤ l.length :=
  List.count_le_length

/-- Decomposition of `KGeneralizedDyckPath k a (n + 1) (m + 1)` by its terminal length-`k` block.
-/
def kDyckSuccSuccEquiv (k a n m : ℕ) (hk : 2 ≤ k) :
    KGeneralizedDyckPath k a (n + 1) (m + 1) ≃
      (j : Fin (k + 1)) × (KGeneralizedDyckPath k a n (m + j.val) × BinaryBlock k j.val) where
  toFun P :=
    let q1 := P.steps.take (k * n)
    let q2 := P.steps.drop (k * n)
    have hlen1 : q1.length = k * n := by
      simp only [q1, List.length_take, P.length_steps]
      exact Nat.min_eq_left (Nat.mul_le_mul_left k (Nat.le_succ n))
    have hlen2 : q2.length = k := by
      simp only [q2, List.length_drop, P.length_steps]
      have : k * (n + 1) = k * n + k := by ring
      omega
    have hsplit : q1 ++ q2 = P.steps := List.take_append_drop (k * n) P.steps
    have hpair := (validKDyckFrom_append_iff k q1 q2).mp (hsplit ▸ P.valid)
    have hbal2 : k * (m + 1) + a + k * q2.count false = kDyckEndHeight k a q1 + k := by
      have h := validKDyckFrom_height_balance hk q2 hpair.2
      rw [hlen2] at h
      exact h
    have hj_le : q2.count false ≤ k := hlen2 ▸ count_false_le_length q2
    have hend1 : kDyckEndHeight k a q1 = k * (m + q2.count false) + a := by
      have hmul : k * (m + 1) + a + k * q2.count false =
          k * (m + q2.count false) + a + k := by ring
      omega
    ⟨⟨q2.count false, Nat.lt_succ_of_le hj_le⟩,
      ⟨⟨q1, hlen1, hend1 ▸ hpair.1⟩, ⟨q2, hlen2, rfl⟩⟩⟩
  invFun
    | ⟨j, Q, w⟩ =>
      ⟨Q.steps ++ w.1,
        by simp only [List.length_append, Q.length_steps, w.2.1]; ring,
        by
          rw [validKDyckFrom_append_iff, kDyckEndHeight_eq_of_valid k Q.steps Q.valid]
          refine ⟨Q.valid, ?_⟩
          have hb := validKDyckFrom_block_of_pos hk a (m + 1) (Nat.succ_pos m) w.2.1
          simpa only [Nat.add_sub_cancel, w.2.2] using hb⟩
  left_inv P := by
    ext1
    exact List.take_append_drop (k * n) P.steps
  right_inv x := by
    rcases x with ⟨j, Q, w⟩
    have htake : (Q.steps ++ w.1).take (k * n) = Q.steps :=
      List.take_left' Q.length_steps
    have hdrop : (Q.steps ++ w.1).drop (k * n) = w.1 :=
      List.drop_left' Q.length_steps
    have hcnt : ((Q.steps ++ w.1).drop (k * n)).count false = j.val := by
      rw [hdrop, w.2.2]
    have hj_eq : (⟨((Q.steps ++ w.1).drop (k * n)).count false,
        by rw [hcnt]; exact j.isLt⟩ : Fin (k + 1)) = j :=
      Fin.ext hcnt
    refine Sigma.ext hj_eq ?_
    have heq_pair :
        ∀ (j' : Fin (k + 1)), j' = j →
          ∀ (Q' : KGeneralizedDyckPath k a n (m + j'.val)) (w' : BinaryBlock k j'.val),
            Q'.steps = Q.steps → w'.1 = w.1 → HEq (Q', w') (Q, w) := by
      rintro j' rfl Q' w' hq hw
      exact heq_of_eq (Prod.ext (KGeneralizedDyckPath.ext hq) (Subtype.ext hw))
    exact heq_pair _ hj_eq _ _ htake hdrop

/-- Decomposition of `KGeneralizedDyckPath k a (n + 1) 0` by its terminal length-`k` block. -/
def kDyckSuccZeroEquiv (k a n : ℕ) (hk : 2 ≤ k) (ha : a ≤ k - 1) :
    KGeneralizedDyckPath k a (n + 1) 0 ≃
      (j : Fin k) × (KGeneralizedDyckPath k a n j.val × ValidZeroBlock k a (j.val + 1)) where
  toFun P :=
    let q1 := P.steps.take (k * n)
    let q2 := P.steps.drop (k * n)
    have hlen1 : q1.length = k * n := by
      simp only [q1, List.length_take, P.length_steps]
      exact Nat.min_eq_left (Nat.mul_le_mul_left k (Nat.le_succ n))
    have hlen2 : q2.length = k := by
      simp only [q2, List.length_drop, P.length_steps]
      have : k * (n + 1) = k * n + k := by ring
      omega
    have hsplit : q1 ++ q2 = P.steps := List.take_append_drop (k * n) P.steps
    have hPval : validKDyckFrom k a a P.steps := by
      simpa only [mul_zero, zero_add] using P.valid
    have hpair := (validKDyckFrom_append_iff k q1 q2).mp (hsplit ▸ hPval)
    have hbal2 : a + k * q2.count false = kDyckEndHeight k a q1 + k := by
      have h := validKDyckFrom_height_balance hk q2 hpair.2
      rw [hlen2] at h
      exact h
    have hj_pos : 1 ≤ q2.count false := by
      by_contra hj0
      have : q2.count false = 0 := by omega
      rw [this, mul_zero, add_zero] at hbal2
      omega
    have hj_le : q2.count false ≤ k := hlen2 ▸ count_false_le_length q2
    have hend1 : kDyckEndHeight k a q1 = k * (q2.count false - 1) + a := by
      have hmul : k * (q2.count false - 1) + k = k * q2.count false := by
        calc
          k * (q2.count false - 1) + k = k * (q2.count false - 1 + 1) := by ring
          _ = k * q2.count false := by rw [Nat.sub_add_cancel hj_pos]
      omega
    have hnosuf : ¬ (List.replicate (a + 1) true <:+ q2) :=
      (validKDyckFrom_block_zero_iff hk ha hj_pos hlen2 rfl).mp (hend1 ▸ hpair.2)
    let j : Fin k := ⟨q2.count false - 1, by omega⟩
    have hj_eq : q2.count false = j.val + 1 := by
      change q2.count false = q2.count false - 1 + 1
      omega
    ⟨j,
      ⟨⟨q1, hlen1, hend1 ▸ hpair.1⟩,
        ⟨q2, hlen2, ⟨hj_eq, hnosuf⟩⟩⟩⟩
  invFun
    | ⟨j, Q, w⟩ =>
      ⟨Q.steps ++ w.1,
        by simp only [List.length_append, Q.length_steps, w.2.1]; ring,
        by
          rw [validKDyckFrom_append_iff, kDyckEndHeight_eq_of_valid k Q.steps Q.valid, mul_zero,
            zero_add]
          refine ⟨Q.valid, ?_⟩
          have hb := (validKDyckFrom_block_zero_iff hk ha (by omega : 1 ≤ j.val + 1)
            w.2.1 w.2.2.1).mpr w.2.2.2
          simpa only [Nat.add_sub_cancel] using hb⟩
  left_inv P := by
    ext1
    exact List.take_append_drop (k * n) P.steps
  right_inv x := by
    rcases x with ⟨j, Q, w⟩
    have htake : (Q.steps ++ w.1).take (k * n) = Q.steps :=
      List.take_left' Q.length_steps
    have hdrop : (Q.steps ++ w.1).drop (k * n) = w.1 :=
      List.drop_left' Q.length_steps
    have hcnt : ((Q.steps ++ w.1).drop (k * n)).count false - 1 = j.val := by
      rw [hdrop, w.2.2.1, Nat.add_sub_cancel]
    have hj_eq : (⟨((Q.steps ++ w.1).drop (k * n)).count false - 1,
        by rw [hcnt]; exact j.isLt⟩ : Fin k) = j := Fin.ext hcnt
    refine Sigma.ext hj_eq ?_
    have heq_pair :
        ∀ (j' : Fin k), j' = j →
          ∀ (Q' : KGeneralizedDyckPath k a n j'.val) (w' : ValidZeroBlock k a (j'.val + 1)),
            Q'.steps = Q.steps → w'.1 = w.1 → HEq (Q', w') (Q, w) := by
      rintro j' rfl Q' w' hq hw
      exact heq_of_eq (Prod.ext (KGeneralizedDyckPath.ext hq) (Subtype.ext hw))
    exact heq_pair _ hj_eq _ _ htake hdrop

/-- Last-block recurrence for `kDyckCount` at semiheight `m + 1 ≥ 1`. -/
theorem kDyckCount_succ_succ {k : ℕ} (hk : 2 ≤ k) (a n m : ℕ) :
    kDyckCount k a (n + 1) (m + 1) =
      ∑ j ∈ Finset.range (k + 1), Nat.choose k j * kDyckCount k a n (m + j) := by
  have hcard := Fintype.card_congr (kDyckSuccSuccEquiv k a n m hk)
  rw [← kDyckCount_def, Fintype.card_sigma] at hcard
  simp only [Fintype.card_prod, ← kDyckCount_def, card_binaryBlock, mul_comm] at hcard
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ Nat.choose k j * kDyckCount k a n (m + j)) (k + 1)]
    at hcard
  exact hcard

/-- Last-block recurrence for `kDyckCount` at semiheight `m = 0`. -/
theorem kDyckCount_succ_zero {k a : ℕ} (hk : 2 ≤ k) (ha : a ≤ k - 1) (n : ℕ) :
    kDyckCount k a (n + 1) 0 =
      ∑ j ∈ Finset.range k,
        (Nat.choose k (j + 1) - Nat.choose (k - 1 - a) (j + 1)) * kDyckCount k a n j := by
  have hcard := Fintype.card_congr (kDyckSuccZeroEquiv k a n hk ha)
  rw [← kDyckCount_def, Fintype.card_sigma] at hcard
  simp only [Fintype.card_prod, ← kDyckCount_def, card_validZeroBlock _ _ _ (by omega) ha,
    mul_comm] at hcard
  rw [Fin.sum_univ_eq_sum_range
    (fun j ↦ (Nat.choose k (j + 1) - Nat.choose (k - 1 - a) (j + 1)) * kDyckCount k a n j) k]
    at hcard
  exact hcard

/-! ### Riordan Array and Fuss–Catalan Generating Series -/

/-- The $Z$-series $Z(t) = \frac{(1 + t)^k - (1 + t)^{k - a - 1}}{t} \in R\llbracket X \rrbracket$
for the generalized $k$-Dyck triangle $D^{k,a}$. -/
noncomputable def kDyckZSeries (R : Type*) [CommRing R] (k a : ℕ) : R⟦X⟧ :=
  ∑ j ∈ Finset.range k,
    ((Nat.choose k (j + 1) - Nat.choose (k - 1 - a) (j + 1) : ℤ) : R) • X ^ j

/-- Defining formula for `kDyckZSeries`. -/
theorem kDyckZSeries_def (R : Type*) [CommRing R] (k a : ℕ) :
    kDyckZSeries R k a =
      ∑ j ∈ Finset.range k,
        ((Nat.choose k (j + 1) - Nat.choose (k - 1 - a) (j + 1) : ℤ) : R) • X ^ j := by
  unfold kDyckZSeries
  rfl

theorem coeff_kDyckZSeries (R : Type*) [CommRing R] (k a j : ℕ) :
    coeff j (kDyckZSeries R k a) =
      if j < k then ((Nat.choose k (j + 1) - Nat.choose (k - 1 - a) (j + 1) : ℤ) : R) else 0 := by
  rw [kDyckZSeries_def, map_sum]
  simp only [coeff_smul, coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]

private theorem coeff_one_add_X_pow_ring {R : Type*} [CommRing R] (N j : ℕ) :
    coeff j ((1 + X : R⟦X⟧) ^ N) = (Nat.choose N j : R) := by
  have hpoly : (((1 + Polynomial.X : Polynomial R) ^ N : Polynomial R) : R⟦X⟧) =
      (1 + X : R⟦X⟧) ^ N := by simp
  rw [← hpoly, Polynomial.coeff_coe, add_comm (1 : Polynomial R), Polynomial.coeff_X_add_one_pow]

/-- Polynomial identity $X \cdot Z(X) = (1 + X)^k - (1 + X)^{k - 1 - a}$. -/
theorem X_mul_kDyckZSeries (R : Type*) [CommRing R] (k a : ℕ) :
    X * kDyckZSeries R k a = (1 + X : R⟦X⟧) ^ k - (1 + X : R⟦X⟧) ^ (k - 1 - a) := by
  ext n
  cases n with
  | zero =>
    simp
  | succ j =>
    rw [coeff_succ_X_mul, coeff_kDyckZSeries, map_sub, coeff_one_add_X_pow_ring,
      coeff_one_add_X_pow_ring]
    split_ifs with hjk
    · simp
    · have hk1 : k < j + 1 := by omega
      have hk2 : k - 1 - a < j + 1 := by omega
      rw [Nat.choose_eq_zero_of_lt hk1, Nat.choose_eq_zero_of_lt hk2]
      simp

/-- Over any commutative ring `R`, for `2 ≤ k` and `a ≤ k - 1`, the generalized $k$-Dyck
triangle $D^{k,a}$ coincides with the proper Riordan array defined by $A(t) = (1 + t)^k$ and
$Z(t) = ((1 + t)^k - (1 + t)^{k - a - 1}) / t$. -/
theorem kDyckCount_eq_riordan_entry (R : Type*) [CommRing R] {k a : ℕ} (hk : 2 ≤ k)
    (ha : a ≤ k - 1) (n m : ℕ) :
    (kDyckCount k a n m : R) =
      (RiordanArray.ofAZSequences (1 : Rˣ) ⟨(1 + X) ^ k, by simp⟩ (kDyckZSeries R k a)).entry
        n m := by
  refine RiordanArray.entry_eq_of_recurrence (m := fun r c ↦ (kDyckCount k a r c : R))
    (1 : Rˣ) ⟨(1 + X) ^ k, by simp⟩ (kDyckZSeries R k a)
    (by simp)
    (fun r c hrc ↦ by rw [kDyckCount_eq_zero_of_lt hk a hrc, Nat.cast_zero])
    (fun r ↦ ?_)
    (fun r c ↦ ?_)
    n m
  · rw [kDyckCount_succ_zero hk ha r, Nat.cast_sum]
    have hsub : ∀ j ∈ Finset.range k,
        Nat.choose (k - 1 - a) (j + 1) ≤ Nat.choose k (j + 1) :=
      fun j _ ↦ Nat.choose_le_choose (j + 1) (by omega)
    let N := max (r + 1) k
    have h1 : ∑ j ∈ Finset.range (r + 1),
        coeff j (kDyckZSeries R k a) * (kDyckCount k a r j : R) =
        ∑ j ∈ Finset.range N, coeff j (kDyckZSeries R k a) * (kDyckCount k a r j : R) := by
      refine Finset.sum_subset (Finset.range_mono (Nat.le_max_left _ _)) fun j _ hjr ↦ ?_
      simp only [Finset.mem_range, not_lt] at hjr
      rw [kDyckCount_eq_zero_of_lt hk a hjr, Nat.cast_zero, mul_zero]
    have h2 : ∑ j ∈ Finset.range k,
        (((Nat.choose k (j + 1) - Nat.choose (k - 1 - a) (j + 1) : ℕ) : R) *
          (kDyckCount k a r j : R)) =
        ∑ j ∈ Finset.range N, coeff j (kDyckZSeries R k a) * (kDyckCount k a r j : R) := by
      rw [← Finset.sum_subset (Finset.range_mono (Nat.le_max_right _ _)) fun j _ hjk ↦ ?_]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk := Finset.mem_range.mp hj
        rw [coeff_kDyckZSeries, ite_eq_left_iff.mpr (fun h ↦ absurd hjk h),
          ← Int.ofNat_sub (hsub j hj), Int.cast_natCast]
      · simp only [Finset.mem_range, not_lt] at hjk
        rw [coeff_kDyckZSeries, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hjk)), zero_mul]
    simpa only [Nat.cast_mul] using h2.trans h1.symm
  · rw [kDyckCount_succ_succ hk a r c, Nat.cast_sum]
    let N := max (r + 1 - c) (k + 1)
    have h1 : ∑ j ∈ Finset.range (r + 1 - c),
        coeff j ((1 + X : R⟦X⟧) ^ k) * (kDyckCount k a r (c + j) : R) =
        ∑ j ∈ Finset.range N,
          coeff j ((1 + X : R⟦X⟧) ^ k) * (kDyckCount k a r (c + j) : R) := by
      refine Finset.sum_subset (Finset.range_mono (Nat.le_max_left _ _)) fun j _ hjr ↦ ?_
      simp only [Finset.mem_range, not_lt] at hjr
      rw [kDyckCount_eq_zero_of_lt hk a (by omega), Nat.cast_zero, mul_zero]
    have h2 : ∑ j ∈ Finset.range (k + 1),
        ((Nat.choose k j : R) * (kDyckCount k a r (c + j) : R)) =
        ∑ j ∈ Finset.range N,
          coeff j ((1 + X : R⟦X⟧) ^ k) * (kDyckCount k a r (c + j) : R) := by
      rw [← Finset.sum_subset (Finset.range_mono (Nat.le_max_right _ _)) fun j _ hjk ↦ ?_]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [coeff_one_add_X_pow_ring]
      · simp only [Finset.mem_range, not_lt] at hjk
        rw [coeff_one_add_X_pow_ring, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero,
          zero_mul]
    simpa only [Nat.cast_mul] using h2.trans h1.symm

/-- Over any commutative ring `R`, for `2 ≤ k` and `a ≤ k - 1`, the proper Riordan array
`(d(t), h(t))` of $D^{k,a}$ is given by $d(t) = C_k(t)^{a + 1}$ and $h(t) = t C_k(t)^k$, where
$C_k(t)$ is the $k$-Fuss–Catalan generating series. -/
theorem kDyck_riordan_d_and_h (R : Type*) [CommRing R] {k a : ℕ} (hk : 2 ≤ k) (ha : a ≤ k - 1) :
    let D := RiordanArray.ofAZSequences (1 : Rˣ) ⟨(1 + X) ^ k, by simp⟩ (kDyckZSeries R k a)
    let G := (PowerSeries.raneyCatalanSeries k).map (Nat.castRingHom R)
    (∀ n m, (kDyckCount k a n m : R) = D.entry n m) ∧
      D.d = G ^ (a + 1) ∧ D.h.toPowerSeries = X * G ^ k := by
  intro D G
  refine ⟨fun n m ↦ kDyckCount_eq_riordan_entry R hk ha n m, ?_⟩
  have hG_eq : G = 1 + X * G ^ k := (PowerSeries.eq_map_raneyCatalanSeries_iff k).mp rfl
  have hG_const : constantCoeff G = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_raneyCatalanSeries,
      Nat.raneyCatalan_zero_right, map_one]
  let h₀ : TauCeti.FormalCoordinate R :=
    { toPowerSeries := X * G ^ k
      constantCoeff_toPowerSeries := by simp
      isUnit_coeff_one := by
        rw [coeff_succ_X_mul 0, coeff_zero_eq_constantCoeff_apply, map_pow, hG_const, one_pow]
        exact isUnit_one }
  have h₀_subst : ((1 + X : R⟦X⟧) ^ k).subst h₀.toPowerSeries = G ^ k := by
    have hs := h₀.hasSubst
    rw [← coe_substAlgHom hs, map_pow, map_add, map_one, coe_substAlgHom, subst_X hs]
    exact congrArg (· ^ k) hG_eq.symm
  have h₀_aSeries : (1 + X : R⟦X⟧) ^ k = h₀.aSeries := by
    refine TauCeti.FormalCoordinate.aSeries_unique_of_subst ?_
    rw [h₀_subst]
  have hD_h : D.h = h₀ := by
    rw [RiordanArray.h_ofAZSequences]
    apply TauCeti.FormalCoordinate.ofASeriesEquiv.symm.injective
    apply Subtype.ext
    rw [TauCeti.FormalCoordinate.ofASeriesEquiv_symm_apply,
      TauCeti.FormalCoordinate.ofASeriesEquiv_symm_apply,
      TauCeti.FormalCoordinate.aSeries_ofASeriesEquiv]
    exact h₀_aSeries
  have hD_h_ps : D.h.toPowerSeries = X * G ^ k :=
    congrArg TauCeti.FormalCoordinate.toPowerSeries hD_h
  refine ⟨?_, hD_h_ps⟩
  have hZ_subst : (X * G ^ k) * (kDyckZSeries R k a).subst (X * G ^ k) =
      G ^ k - G ^ (k - 1 - a) := by
    have hs := h₀.hasSubst
    have hsub := congrArg (PowerSeries.subst h₀.toPowerSeries) (X_mul_kDyckZSeries R k a)
    rw [← coe_substAlgHom hs, map_mul, map_sub, map_pow, map_pow, map_add, map_one,
      coe_substAlgHom, subst_X hs] at hsub
    have hG_pow : (1 + h₀.toPowerSeries) ^ k - (1 + h₀.toPowerSeries) ^ (k - 1 - a) =
        G ^ k - G ^ (k - 1 - a) := by
      rw [← hG_eq]
    exact hsub.trans hG_pow
  have hmul_cancel : G ^ k * (1 - X * (kDyckZSeries R k a).subst (X * G ^ k)) =
      G ^ (k - 1 - a) := by
    calc
      G ^ k * (1 - X * (kDyckZSeries R k a).subst (X * G ^ k))
          = G ^ k - (X * G ^ k) * (kDyckZSeries R k a).subst (X * G ^ k) := by ring
      _ = G ^ k - (G ^ k - G ^ (k - 1 - a)) := by rw [hZ_subst]
      _ = G ^ (k - 1 - a) := by ring
  have hpow_sum : G ^ (a + 1) * G ^ (k - 1 - a) = G ^ k := by
    rw [← pow_add, show a + 1 + (k - 1 - a) = k by omega]
  have hGk_unit : IsUnit (G ^ k) := (isUnit_iff_constantCoeff.mpr (by simp [hG_const])).pow k
  have hG_inv : G ^ (a + 1) * (1 - X * (kDyckZSeries R k a).subst (X * G ^ k)) = 1 := by
    refine hGk_unit.mul_left_cancel ?_
    calc
      G ^ k * (G ^ (a + 1) * (1 - X * (kDyckZSeries R k a).subst (X * G ^ k)))
          = G ^ (a + 1) * (G ^ k * (1 - X * (kDyckZSeries R k a).subst (X * G ^ k))) := by ring
      _ = G ^ (a + 1) * G ^ (k - 1 - a) := by rw [hmul_cancel]
      _ = G ^ k * 1 := by rw [hpow_sum, mul_one]
  have hD_rel := D.d_mul_one_sub_X_mul_zSeries_subst
  dsimp only [D] at hD_rel
  rw [RiordanArray.zSeries_ofAZSequences, hD_h_ps,
    RiordanArray.constantCoeff_d_ofAZSequences (1 : Rˣ) ⟨(1 + X) ^ k, by simp⟩
      (kDyckZSeries R k a),
    Units.val_one, map_one] at hD_rel
  have hunit_fac : IsUnit (1 - X * (kDyckZSeries R k a).subst (X * G ^ k)) :=
    isUnit_iff_constantCoeff.mpr (by simp)
  exact hunit_fac.mul_right_cancel (hD_rel.trans hG_inv.symm)

end Papers.arxiv_2012_14947
