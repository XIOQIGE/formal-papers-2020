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

public import Papers.arxiv_2012_14947.GeneralizedKDyck

import Mathlib.Data.Fintype.Vector
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Generalized $(k, r)$-Fine Paths, Recurrences, and Proper Riordan Arrays

This module formalizes generalized $(k, r)$-Fine paths $\mathcal{F}_{n,m}^{k,a,r}$ of depth $a$
($0 \le a \le k - 1$), hill parameter $r$ ($1 \le r \le k - 1$), semilength $n$, and semiheight
$m$, together with their monotonicity, terminal-block recurrences, and Riordan $A$- and
$Z$-sequence characterization in Subsection  of *Colored Motzkin
Paths of Higher Order* (`arXiv:2012.14947`).

## Main declarations

- `kDyckNextHeight`, `noHillAtHeight`, `noHillAtHeight_iff_forall_split`, `KGeneralizedFinePath`,
  `kFineCount`, `kFineCount_def`, `KGeneralizedFinePath.mono`, `kFineCount_mono`: hill-avoidance
  predicate forbidding $U^r D_{k-1}$ ending at true height $0$ (shifted height $a$), finite path
  types, cardinalities $F_{n,m}^{k,a,r}$, and monotonicity in $r$.
- `ValidFineZeroBlock`, `validFineZeroBlockEquiv`, `card_validFineZeroBlock`,
  `kFineSuccSuccEquiv`, `kFineSuccZeroEquiv`, `kFineCount_succ_succ`, `kFineCount_succ_zero`:
  terminal length-$k$ block decompositions and recurrences.
- `kFineZSeries`, `coeff_kFineZSeries`, `kFineZSeries_eq_kDyckZSeries_sub`,
  `kFineCount_eq_riordan_entry`: identification of $F^{k,a,r}$ as a proper Riordan array with
  $A(t) = (1 + t)^k$ and $Z(t) = ((1 + t)^k - (1 + t)^{k - a - 1}) / t - (1 + t)^{k - r - 1}$.

## Source correspondence

Compiled source `main.tex` (`arXiv:2012.14947`), Subsection
:
- Definitions and monotonicity: `noHillAtHeight`, `KGeneralizedFinePath`, `kFineCount`,
  `KGeneralizedFinePath.mono`, `kFineCount_mono`.
- Theorem : `kFineZSeries`,
  `kFineZSeries_eq_kDyckZSeries_sub`, `kFineCount_eq_riordan_entry`.

## Formalization Notes

None in this module (the source erratum in Subsection  regarding the
printed index $\mathcal{M}_{n,0}^{k-1}$ for $\mathcal{M}_{n,m}^{k-1}$ and the Fuss–Catalan
identities of Corollary  are in
`Papers.arxiv-2012.14947.GeneralizedKFineBijection`).
-/

public section

namespace Papers.arxiv_2012_14947

open Finset PowerSeries

/-! ### Generalized $(k, r)$-Fine Paths and Monotonicity -/

/-- Next shifted height after a single step `b : Bool` (`true` for $U = (1, 1)$ and `false` for
$D_{k-1} = (1, 1 - k)$) from shifted height `h : ℕ`. -/
@[expose] def kDyckNextHeight (k h : ℕ) (b : Bool) : ℕ :=
  if b then h + 1 else h - (k - 1)

/-- Defining formula for `kDyckNextHeight`. -/
theorem kDyckNextHeight_def (k h : ℕ) (b : Bool) :
    kDyckNextHeight k h b = if b then h + 1 else h - (k - 1) :=
  rfl

@[simp]
theorem kDyckNextHeight_true (k h : ℕ) : kDyckNextHeight k h true = h + 1 := rfl

@[simp]
theorem kDyckNextHeight_false (k h : ℕ) : kDyckNextHeight k h false = h - (k - 1) := rfl

@[simp]
theorem kDyckEndHeight_cons (k h : ℕ) (b : Bool) (rest : List Bool) :
    kDyckEndHeight k h (b :: rest) = kDyckEndHeight k (kDyckNextHeight k h b) rest := by
  cases b <;> rfl

theorem kDyckEndHeight_singleton (k h : ℕ) (b : Bool) :
    kDyckEndHeight k h [b] = kDyckNextHeight k h b := by
  cases b <;> rfl

@[simp]
theorem kDyckEndHeight_append (k : ℕ) (p q : List Bool) :
    ∀ h : ℕ, kDyckEndHeight k h (p ++ q) = kDyckEndHeight k (kDyckEndHeight k h p) q := by
  induction p with
  | nil => intro h; rfl
  | cons b p ih =>
    intro h
    simp only [List.cons_append, kDyckEndHeight_cons]
    exact ih (kDyckNextHeight k h b)

/-- `noHillAtHeight k a r h steps` holds when the walk `steps`, starting at shifted height `h`,
contains no contiguous subpath $U^r D_{k-1}$ (`List.replicate r true ++ [false]`) whose right
endpoint lies at shifted height `a` (true height `0`). -/
@[expose] def noHillAtHeight (k a r : ℕ) : ℕ → List Bool → Prop
  | _, [] => True
  | h, b :: rest =>
    ¬ (List.replicate r true ++ [false] <+: b :: rest ∧
        kDyckEndHeight k h (List.replicate r true ++ [false]) = a) ∧
      noHillAtHeight k a r (kDyckNextHeight k h b) rest

instance instDecidableNoHillAtHeight (k a r : ℕ) :
    ∀ (h : ℕ) (steps : List Bool), Decidable (noHillAtHeight k a r h steps)
  | _, [] => isTrue trivial
  | h, b :: rest =>
    @instDecidableAnd _ _
      (@instDecidableNot _
        (@instDecidableAnd _ _
          (inferInstanceAs (Decidable (List.replicate r true ++ [false] <+: b :: rest)))
          (inferInstanceAs (Decidable
            (kDyckEndHeight k h (List.replicate r true ++ [false]) = a)))))
      (instDecidableNoHillAtHeight k a r (kDyckNextHeight k h b) rest)

@[simp]
theorem noHillAtHeight_nil (k a r h : ℕ) : noHillAtHeight k a r h [] ↔ True := Iff.rfl

@[simp]
theorem noHillAtHeight_cons (k a r h : ℕ) (b : Bool) (rest : List Bool) :
    noHillAtHeight k a r h (b :: rest) ↔
      ¬ (List.replicate r true ++ [false] <+: b :: rest ∧
          kDyckEndHeight k h (List.replicate r true ++ [false]) = a) ∧
        noHillAtHeight k a r (kDyckNextHeight k h b) rest :=
  Iff.rfl

/-- Global split characterization of `noHillAtHeight`: no decomposition
`steps = p ++ (U^r D_{k-1}) ++ q` has right endpoint at shifted height `a`. -/
theorem noHillAtHeight_iff_forall_split (k a r : ℕ) :
    ∀ (h : ℕ) (steps : List Bool),
      noHillAtHeight k a r h steps ↔
        ∀ p q : List Bool,
          steps ≠ p ++ (List.replicate r true ++ [false]) ++ q ∨
            kDyckEndHeight k h (p ++ List.replicate r true ++ [false]) ≠ a := by
  intro h steps
  induction steps generalizing h with
  | nil =>
    simp only [noHillAtHeight_nil, true_iff]
    intro p q
    left
    intro hnil
    have hlen := congrArg List.length hnil
    simp at hlen
  | cons b rest ih =>
    rw [noHillAtHeight_cons, ih (kDyckNextHeight k h b)]
    constructor
    · rintro ⟨hhead, htail⟩ p q
      cases p with
      | nil =>
        by_cases heq : b :: rest = [] ++ (List.replicate r true ++ [false]) ++ q
        · right
          intro hend
          apply hhead
          refine ⟨⟨q, ?_⟩, ?_⟩
          · simpa only [List.nil_append] using heq.symm
          · simpa only [List.nil_append, List.append_assoc] using hend
        · exact Or.inl heq
      | cons b' p' =>
        by_cases hb : b = b'
        · subst hb
          rcases htail p' q with hne | hhend
          · left
            intro heq
            exact hne (List.cons.inj heq).2
          · right
            simpa only [List.cons_append, kDyckEndHeight_cons] using hhend
        · left
          intro heq
          exact hb (List.cons.inj heq).1
    · intro hall
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨q, hq⟩, hend⟩
        rcases hall [] q with hne | hhend
        · exact hne (by simpa only [List.nil_append] using hq.symm)
        · exact hhend (by simpa only [List.nil_append, List.append_assoc] using hend)
      · intro p q
        rcases hall (b :: p) q with hne | hhend
        · left
          intro heq
          exact hne (by simpa only [List.cons_append] using congrArg (b :: ·) heq)
        · right
          simpa only [List.cons_append, kDyckEndHeight_cons] using hhend

theorem noHillAtHeight_append_left {k a r h : ℕ} {p q : List Bool}
    (hno : noHillAtHeight k a r h (p ++ q)) : noHillAtHeight k a r h p := by
  rw [noHillAtHeight_iff_forall_split] at hno ⊢
  intro u v
  rcases hno u (v ++ q) with hne | hend
  · exact Or.inl fun hp ↦ hne (by rw [hp]; simp only [List.append_assoc])
  · exact Or.inr hend

theorem noHillAtHeight_append_right {k a r h : ℕ} {p q : List Bool}
    (hno : noHillAtHeight k a r h (p ++ q)) :
    noHillAtHeight k a r (kDyckEndHeight k h p) q := by
  rw [noHillAtHeight_iff_forall_split] at hno ⊢
  intro u v
  rcases hno (p ++ u) v with hne | hend
  · exact Or.inl fun hq ↦ hne (by rw [hq]; simp only [List.append_assoc])
  · exact Or.inr (by simpa only [List.append_assoc, kDyckEndHeight_append] using hend)

/-- Monotonicity of `noHillAtHeight` in the hill-length parameter `r`: if a walk lacks
$U^{r_1} D_{k-1}$ ending at height `a` and `r₁ ≤ r₂`, it also lacks $U^{r_2} D_{k-1}$ ending at
`a`. -/
theorem noHillAtHeight_mono {k a r₁ r₂ h : ℕ} {steps : List Bool} (hr : r₁ ≤ r₂)
    (hno : noHillAtHeight k a r₁ h steps) : noHillAtHeight k a r₂ h steps := by
  rw [noHillAtHeight_iff_forall_split] at hno ⊢
  intro p q
  have hrep : List.replicate r₂ true =
      List.replicate (r₂ - r₁) true ++ List.replicate r₁ true := by
    rw [← List.replicate_add, Nat.sub_add_cancel hr]
  rcases hno (p ++ List.replicate (r₂ - r₁) true) q with hne | hend
  · exact Or.inl fun hs ↦ hne (by rw [hs, hrep]; simp only [List.append_assoc])
  · exact Or.inr fun heq ↦ hend (by rw [← heq, hrep]; simp only [List.append_assoc])

/-- A **generalized $(k, r)$-Fine path** of depth `a`, semilength `n`, and semiheight `m`: a
generalized $k$-Dyck path staying weakly above $y = -a$ that avoids any subpath $U^r D_{k-1}$
ending at true height $0$ (shifted height `a`). -/
@[ext]
structure KGeneralizedFinePath (k a r n m : ℕ) where
  /-- The sequence of `k * n` steps. -/
  steps : List Bool
  /-- The path has length `k * n`. -/
  length_steps : steps.length = k * n
  /-- Starting at shifted height `a`, the path stays `≥ 0` and ends at `k * m + a`. -/
  valid : validKDyckFrom k a (k * m + a) steps
  /-- The path contains no hill $U^r D_{k-1}$ ending at shifted height `a`. -/
  noHill : noHillAtHeight k a r a steps
  deriving DecidableEq

namespace KGeneralizedFinePath

/-- Forget the hill-avoidance condition to obtain the underlying generalized $k$-Dyck path. -/
def toKDyckPath {k a r n m : ℕ} (P : KGeneralizedFinePath k a r n m) :
    KGeneralizedDyckPath k a n m where
  steps := P.steps
  length_steps := P.length_steps
  valid := P.valid

/-- Equivalence embedding `KGeneralizedFinePath k a r n m` into valid length-`(k * n)` vectors. -/
def equivSubtypeVector (k a r n m : ℕ) :
    KGeneralizedFinePath k a r n m ≃
      { v : List.Vector Bool (k * n) //
        validKDyckFrom k a (k * m + a) v.toList ∧ noHillAtHeight k a r a v.toList } where
  toFun P := ⟨⟨P.steps, P.length_steps⟩, P.valid, P.noHill⟩
  invFun v := ⟨v.1.toList, v.1.2, v.2.1, v.2.2⟩
  left_inv P := by cases P; rfl
  right_inv v := by rcases v with ⟨⟨_, _⟩, _, _⟩; rfl

instance instFintype (k a r n m : ℕ) : Fintype (KGeneralizedFinePath k a r n m) :=
  Fintype.ofEquiv _ (equivSubtypeVector k a r n m).symm

/-- Inclusion embedding of $(k, r_1)$-Fine paths into $(k, r_2)$-Fine paths for `r₁ ≤ r₂`. -/
def mono {k a r₁ r₂ n m : ℕ} (hr : r₁ ≤ r₂) :
    KGeneralizedFinePath k a r₁ n m ↪ KGeneralizedFinePath k a r₂ n m where
  toFun P := ⟨P.steps, P.length_steps, P.valid, noHillAtHeight_mono hr P.noHill⟩
  inj' P Q h := by
    cases P; cases Q
    simp only [KGeneralizedFinePath.mk.injEq] at h ⊢
    exact h

end KGeneralizedFinePath

/-- The number $F_{n,m}^{k,a,r}$ of generalized $(k, r)$-Fine paths of depth `a`, semilength
`n`, and semiheight `m`. -/
def kFineCount (k a r n m : ℕ) : ℕ :=
  Fintype.card (KGeneralizedFinePath k a r n m)

/-- Defining formula for `kFineCount`. -/
theorem kFineCount_def (k a r n m : ℕ) :
    kFineCount k a r n m = Fintype.card (KGeneralizedFinePath k a r n m) := by
  unfold kFineCount
  rfl

@[simp]
theorem kFineCount_zero_zero (k a r : ℕ) : kFineCount k a r 0 0 = 1 := by
  rw [kFineCount_def, Fintype.card_eq_one_iff]
  refine ⟨⟨[], by simp, by simp, trivial⟩, fun P ↦ ?_⟩
  rcases P with ⟨steps, hlen, _, _⟩
  cases steps with
  | nil => rfl
  | cons _ _ => simp at hlen

theorem kFineCount_eq_zero_of_lt {k : ℕ} (hk : 2 ≤ k) (a r : ℕ) {n m : ℕ} (hnm : n < m) :
    kFineCount k a r n m = 0 := by
  rw [kFineCount_def, Fintype.card_eq_zero_iff]
  refine ⟨fun P ↦ ?_⟩
  have hbal := validKDyckFrom_height_balance hk P.steps P.valid
  rw [P.length_steps] at hbal
  have : k * (m + P.steps.count false) = k * n := by linear_combination hbal
  have : m + P.steps.count false = n := Nat.eq_of_mul_eq_mul_left (by omega) this
  omega

@[simp]
theorem kFineCount_zero_left {k : ℕ} (hk : 2 ≤ k) (a r m : ℕ) :
    kFineCount k a r 0 m = if m = 0 then 1 else 0 := by
  split_ifs with hm
  · subst hm; exact kFineCount_zero_zero k a r
  · exact kFineCount_eq_zero_of_lt hk a r (Nat.pos_of_ne_zero hm)

/-- Monotonicity of generalized $(k, r)$-Fine path counts in `r`: if `r₁ ≤ r₂`, then
$F_{n,m}^{k,a,r_1} \le F_{n,m}^{k,a,r_2}$. -/
theorem kFineCount_mono {k a r₁ r₂ n m : ℕ} (hr : r₁ ≤ r₂) :
    kFineCount k a r₁ n m ≤ kFineCount k a r₂ n m := by
  rw [kFineCount_def, kFineCount_def]
  exact Fintype.card_le_of_injective _ (KGeneralizedFinePath.mono hr).injective

/-! ### Terminal Block Decomposition and Recurrences -/

/-- Length-`k` step blocks with `j` down-steps that avoid both the depth-violating suffix
$U^{a+1}$ and the terminal hill suffix $U^r D_{k-1}$. -/
abbrev ValidFineZeroBlock (k a r j : ℕ) : Type :=
  { l : List Bool //
      l.length = k ∧ l.count false = j ∧
        ¬ (List.replicate (a + 1) true <:+ l) ∧
        ¬ (List.replicate r true ++ [false] <:+ l) }

noncomputable instance instFintypeValidFineZeroBlock (k a r j : ℕ) :
    Fintype (ValidFineZeroBlock k a r j) := by
  classical
  exact Fintype.ofEquiv
    { w : ValidZeroBlock k a j // ¬ (List.replicate r true ++ [false] <:+ w.1) }
    { toFun := fun w ↦ ⟨w.1.1, w.1.2.1, w.1.2.2.1, w.1.2.2.2, w.2⟩
      invFun := fun v ↦ ⟨⟨v.1, v.2.1, v.2.2.1, v.2.2.2.1⟩, v.2.2.2.2⟩
      left_inv := fun w ↦ by rcases w with ⟨⟨_, _, _, _⟩, _⟩; rfl
      right_inv := fun v ↦ by rcases v with ⟨_, _, _, _, _⟩; rfl }

private theorem not_replicate_true_suffix_of_hill_suffix (a r : ℕ) {l : List Bool}
    (hsuf : List.replicate r true ++ [false] <:+ l) :
    ¬ (List.replicate (a + 1) true <:+ l) := by
  rintro ⟨q, hq⟩
  obtain ⟨p, hp⟩ := hsuf
  have hrev := congrArg List.reverse (hp.trans hq.symm)
  rw [show a + 1 = 1 + a by omega] at hrev
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.reverse_replicate] at hrev
  rw [List.replicate_add, List.replicate_one, List.singleton_append] at hrev
  exact Bool.false_ne_true (List.cons.inj hrev).1

private def badFineHillBlockEquiv (k a r j : ℕ) (hk : 2 ≤ k) (hr2 : r ≤ k - 1) (hj : 1 ≤ j) :
    { w : ValidZeroBlock k a j // List.replicate r true ++ [false] <:+ w.1 } ≃
      BinaryBlock (k - 1 - r) (j - 1) where
  toFun w :=
    ⟨w.1.1.take (k - 1 - r),
      by
        simp only [List.length_take, w.1.2.1]
        omega,
      by
        obtain ⟨p, hp⟩ := w.2
        have hplen : p.length = k - 1 - r := by
          have h1 := congrArg List.length hp
          rw [List.length_append, List.length_append, List.length_replicate,
            List.length_singleton, w.1.2.1] at h1
          omega
        have htake : w.1.1.take (k - 1 - r) = p := by
          rw [← hp]
          exact List.take_left' hplen
        rw [htake]
        have hc := w.1.2.2.1
        rw [← hp, List.count_append, List.count_append, List.count_replicate] at hc
        simp only [beq_iff_eq, Bool.true_eq_false, ↓reduceIte, List.count_cons_self,
          List.count_nil, zero_add] at hc
        omega⟩
  invFun u :=
    ⟨⟨u.1 ++ (List.replicate r true ++ [false]),
        by
          simp only [List.length_append, u.2.1, List.length_replicate, List.length_singleton]
          omega,
        by
          simp only [List.count_append, u.2.2, List.count_replicate, beq_iff_eq,
            Bool.true_eq_false, ↓reduceIte, List.count_cons_self, List.count_nil, zero_add]
          omega,
        not_replicate_true_suffix_of_hill_suffix a r ⟨u.1, rfl⟩⟩,
      ⟨u.1, rfl⟩⟩
  left_inv w := by
    apply Subtype.ext
    apply Subtype.ext
    obtain ⟨p, hp⟩ := w.2
    have hplen : p.length = k - 1 - r := by
      have h1 := congrArg List.length hp
      rw [List.length_append, List.length_append, List.length_replicate,
        List.length_singleton, w.1.2.1] at h1
      omega
    dsimp only
    rw [← hp, List.take_left' hplen]
  right_inv u := by
    apply Subtype.ext
    exact List.take_left' u.2.1

/-- Canonical bijection between valid `m = 0` length-`k` Fine blocks with `j` down-steps and
`Fin (k.choose j - (k - 1 - a).choose j - (k - 1 - r).choose (j - 1))`. -/
noncomputable def validFineZeroBlockEquiv (k a r j : ℕ) (hk : 2 ≤ k) (ha : a ≤ k - 1)
    (hr2 : r ≤ k - 1) (hj : 1 ≤ j) :
    ValidFineZeroBlock k a r j ≃
      Fin (Nat.choose k j - Nat.choose (k - 1 - a) j - Nat.choose (k - 1 - r) (j - 1)) := by
  classical
  refine Fintype.equivFinOfCardEq ?_
  have hcompl := Fintype.card_subtype_compl
    (fun w : ValidZeroBlock k a j ↦ List.replicate r true ++ [false] <:+ w.1)
  have hsub :
      Fintype.card { w : ValidZeroBlock k a j // List.replicate r true ++ [false] <:+ w.1 } =
        Nat.choose (k - 1 - r) (j - 1) := by
    rw [Fintype.card_congr (badFineHillBlockEquiv k a r j hk hr2 hj), card_binaryBlock]
  have hvalid :
      Fintype.card (ValidFineZeroBlock k a r j) =
        Fintype.card
          { w : ValidZeroBlock k a j // ¬ (List.replicate r true ++ [false] <:+ w.1) } :=
    Fintype.card_congr
      { toFun := fun v ↦ ⟨⟨v.1, v.2.1, v.2.2.1, v.2.2.2.1⟩, v.2.2.2.2⟩
        invFun := fun w ↦ ⟨w.1.1, w.1.2.1, w.1.2.2.1, w.1.2.2.2, w.2⟩
        left_inv := fun v ↦ by rcases v with ⟨_, _, _, _, _⟩; rfl
        right_inv := fun w ↦ by rcases w with ⟨⟨_, _, _, _⟩, _⟩; rfl }
  rw [hvalid, hcompl, card_validZeroBlock k a j (by omega) ha, hsub]

theorem card_validFineZeroBlock (k a r j : ℕ) (hk : 2 ≤ k) (ha : a ≤ k - 1)
    (hr2 : r ≤ k - 1) (hj : 1 ≤ j) :
    Fintype.card (ValidFineZeroBlock k a r j) =
      Nat.choose k j - Nat.choose (k - 1 - a) j - Nat.choose (k - 1 - r) (j - 1) := by
  rw [Fintype.card_congr (validFineZeroBlockEquiv k a r j hk ha hr2 hj), Fintype.card_fin]

theorem choose_add_choose_le_choose {k a r j : ℕ} (hk : 2 ≤ k) (ha : a ≤ k - 1)
    (hr2 : r ≤ k - 1) :
    Nat.choose (k - 1 - a) (j + 1) + Nat.choose (k - 1 - r) j ≤ Nat.choose k (j + 1) := by
  classical
  have h1 : Nat.choose (k - 1 - a) (j + 1) ≤ Nat.choose k (j + 1) :=
    Nat.choose_le_choose (j + 1) (by omega)
  have hsub := Fintype.card_subtype_le
    (fun w : ValidZeroBlock k a (j + 1) ↦ List.replicate r true ++ [false] <:+ w.1)
  rw [Fintype.card_congr (badFineHillBlockEquiv k a r (j + 1) hk hr2 (Nat.succ_pos j)),
    card_binaryBlock, Nat.add_sub_cancel, card_validZeroBlock k a (j + 1) (by omega) ha] at hsub
  omega

/-- Height divisibility lemma: any prefix of a valid walk from shifted height `a` that returns
to shifted height `a` has length divisible by `k`. -/
theorem dvd_length_of_validKDyckFrom_append_endHeight {k a h_end : ℕ} (hk : 2 ≤ k)
    {p q : List Bool} (hval : validKDyckFrom k a h_end (p ++ q))
    (hend : kDyckEndHeight k a p = a) : k ∣ p.length := by
  have hpair := (validKDyckFrom_append_iff k p q).mp hval
  have hbal := validKDyckFrom_height_balance hk p (hend ▸ hpair.1)
  exact ⟨p.count false, by omega⟩

private theorem prefix_of_append_eq_append_of_le {α : Type*} {u v p q : List α}
    (heq : u ++ v = p ++ q) (hle : u.length ≤ p.length) :
    ∃ w : List α, p = u ++ w := by
  refine ⟨v.take (p.length - u.length), ?_⟩
  have htake := congrArg (List.take p.length) heq
  rw [List.take_left' rfl, List.take_append, List.take_of_length_le hle] at htake
  exact htake.symm

private theorem suffix_of_append_eq_append_of_le {α : Type*} {u s p q : List α}
    (heq : u ++ s = p ++ q) (hle : s.length ≤ q.length) : s <:+ q := by
  have hlen_u : p.length ≤ u.length := by
    have h := congrArg List.length heq
    simp only [List.length_append] at h
    omega
  have hdrop := congrArg (List.drop p.length) heq
  rw [List.drop_left' rfl, List.drop_append_of_le_length hlen_u] at hdrop
  exact ⟨u.drop p.length, hdrop⟩

private theorem noHillAtHeight_append_block_aux {k a r n h_end : ℕ} (hk : 2 ≤ k)
    {q1 q2 u v : List Bool} (hq1 : q1.length = k * n) (hq2 : q2.length = k)
    (hval : validKDyckFrom k a h_end (q1 ++ q2))
    (hno : noHillAtHeight k a r a q1)
    (heq : q1 ++ q2 = u ++ (List.replicate r true ++ [false]) ++ v)
    (hend : kDyckEndHeight k a (u ++ List.replicate r true ++ [false]) = a) :
    q1 ++ q2 = u ++ (List.replicate r true ++ [false]) ∧
      kDyckEndHeight k a (q1 ++ q2) = a := by
  rw [noHillAtHeight_iff_forall_split] at hno
  have heq' : (u ++ (List.replicate r true ++ [false])) ++ v = q1 ++ q2 := by
    simpa only [List.append_assoc] using heq.symm
  have hend' : kDyckEndHeight k a (u ++ (List.replicate r true ++ [false])) = a := by
    simpa only [List.append_assoc] using hend
  rcases dvd_length_of_validKDyckFrom_append_endHeight hk (heq' ▸ hval) hend' with ⟨t, ht⟩
  have hlen12 : (q1 ++ q2).length = k * (n + 1) := by
    rw [List.length_append, hq1, hq2]; ring
  have hlen_le : (u ++ (List.replicate r true ++ [false])).length ≤ k * (n + 1) := by
    have := congrArg List.length heq'
    rw [List.length_append, hlen12] at this
    omega
  have ht_le : t ≤ n + 1 := Nat.le_of_mul_le_mul_left (ht ▸ hlen_le) (by omega)
  by_cases htn : t ≤ n
  · have hle_q1 : (u ++ (List.replicate r true ++ [false])).length ≤ q1.length := by
      rw [ht, hq1]
      exact Nat.mul_le_mul_left k htn
    obtain ⟨w, hw⟩ := prefix_of_append_eq_append_of_le heq' hle_q1
    rcases hno u w with hne | hhend
    · exact False.elim (hne (by simpa only [List.append_assoc] using hw))
    · exact False.elim (hhend hend)
  · have ht_eq : t = n + 1 := by omega
    have hlen_full : (u ++ (List.replicate r true ++ [false])).length = (q1 ++ q2).length := by
      rw [ht, ht_eq, hlen12]
    have hv_nil : v = [] := by
      have hlen := congrArg List.length heq'
      rw [List.length_append, hlen_full] at hlen
      exact List.eq_nil_of_length_eq_zero (by omega)
    rw [hv_nil, List.append_nil] at heq'
    exact ⟨heq'.symm, heq'.symm ▸ hend'⟩

/-- For `m ≥ 1`, appending a length-`k` block `q2` to a length-`k * n` prefix `q1` neither
creates nor destroys a hill ending at shifted height `a`. -/
theorem noHillAtHeight_append_iff_of_pos {k a r n m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    {q1 q2 : List Bool} (hq1 : q1.length = k * n) (hq2 : q2.length = k)
    (hval : validKDyckFrom k a (k * m + a) (q1 ++ q2)) :
    noHillAtHeight k a r a (q1 ++ q2) ↔ noHillAtHeight k a r a q1 := by
  refine ⟨noHillAtHeight_append_left, fun hno ↦ ?_⟩
  rw [noHillAtHeight_iff_forall_split]
  intro u v
  by_cases heq : q1 ++ q2 = u ++ (List.replicate r true ++ [false]) ++ v
  · right
    intro hend
    have hres := (noHillAtHeight_append_block_aux hk hq1 hq2 hval hno heq hend).2
    rw [kDyckEndHeight_eq_of_valid k (q1 ++ q2) hval] at hres
    have : 1 ≤ k * m := Nat.mul_pos (by omega) hm
    omega
  · exact Or.inl heq

/-- For `m = 0` and `r ≤ k - 1`, appending a length-`k` block `q2` to a length-`k * n` prefix
`q1` preserves `noHillAtHeight` if and only if `q2` does not end with $U^r D_{k-1}$. -/
theorem noHillAtHeight_append_iff_of_zero {k a r n : ℕ} (hk : 2 ≤ k) (hr2 : r ≤ k - 1)
    {q1 q2 : List Bool} (hq1 : q1.length = k * n) (hq2 : q2.length = k)
    (hval : validKDyckFrom k a a (q1 ++ q2)) :
    noHillAtHeight k a r a (q1 ++ q2) ↔
      noHillAtHeight k a r a q1 ∧ ¬ (List.replicate r true ++ [false] <:+ q2) := by
  constructor
  · intro hno
    refine ⟨noHillAtHeight_append_left hno, ?_⟩
    rintro ⟨w, hw⟩
    rw [noHillAtHeight_iff_forall_split] at hno
    rcases hno (q1 ++ w) [] with hne | hend
    · exact hne (by rw [← hw]; simp only [List.append_assoc, List.append_nil])
    · apply hend
      rw [show (q1 ++ w) ++ List.replicate r true ++ [false] = q1 ++ q2 by
        rw [← hw]; simp only [List.append_assoc]]
      exact kDyckEndHeight_eq_of_valid k (q1 ++ q2) hval
  · rintro ⟨hno, hnosuf⟩
    rw [noHillAtHeight_iff_forall_split]
    intro u v
    by_cases heq : q1 ++ q2 = u ++ (List.replicate r true ++ [false]) ++ v
    · right
      intro hend
      have hres := (noHillAtHeight_append_block_aux hk hq1 hq2 hval hno heq hend).1
      exact hnosuf (suffix_of_append_eq_append_of_le hres.symm (by
        simp only [List.length_append, List.length_replicate, List.length_singleton, hq2]
        omega))
    · exact Or.inl heq

/-- Decomposition of `KGeneralizedFinePath k a r (n + 1) (m + 1)` by its terminal length-`k`
block. -/
def kFineSuccSuccEquiv (k a r n m : ℕ) (hk : 2 ≤ k) :
    KGeneralizedFinePath k a r (n + 1) (m + 1) ≃
      (j : Fin (k + 1)) ×
        (KGeneralizedFinePath k a r n (m + j.val) × BinaryBlock k j.val) where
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
    have hj_le : q2.count false ≤ k := hlen2 ▸ List.count_le_length
    have hend1 : kDyckEndHeight k a q1 = k * (m + q2.count false) + a := by
      have hmul : k * (m + 1) + a + k * q2.count false =
          k * (m + q2.count false) + a + k := by ring
      omega
    have hno1 : noHillAtHeight k a r a q1 :=
      (noHillAtHeight_append_iff_of_pos hk (Nat.succ_pos m) hlen1 hlen2
        (hsplit ▸ P.valid)).mp (hsplit ▸ P.noHill)
    ⟨⟨q2.count false, Nat.lt_succ_of_le hj_le⟩,
      ⟨⟨q1, hlen1, hend1 ▸ hpair.1, hno1⟩, ⟨q2, hlen2, rfl⟩⟩⟩
  invFun
    | ⟨j, Q, w⟩ =>
      have hval : validKDyckFrom k a (k * (m + 1) + a) (Q.steps ++ w.1) := by
        rw [validKDyckFrom_append_iff, kDyckEndHeight_eq_of_valid k Q.steps Q.valid]
        refine ⟨Q.valid, ?_⟩
        have hb := validKDyckFrom_block_of_pos hk a (m + 1) (Nat.succ_pos m) w.2.1
        simpa only [Nat.add_sub_cancel, w.2.2] using hb
      have hno : noHillAtHeight k a r a (Q.steps ++ w.1) :=
        (noHillAtHeight_append_iff_of_pos hk (Nat.succ_pos m) Q.length_steps w.2.1 hval).mpr
          Q.noHill
      ⟨Q.steps ++ w.1,
        by simp only [List.length_append, Q.length_steps, w.2.1]; ring,
        hval, hno⟩
  left_inv P := by
    ext1
    exact List.take_append_drop (k * n) P.steps
  right_inv x := by
    rcases x with ⟨j, Q, w⟩
    have htake : (Q.steps ++ w.1).take (k * n) = Q.steps := List.take_left' Q.length_steps
    have hdrop : (Q.steps ++ w.1).drop (k * n) = w.1 := List.drop_left' Q.length_steps
    have hcnt : ((Q.steps ++ w.1).drop (k * n)).count false = j.val := by
      rw [hdrop, w.2.2]
    have hj_eq : (⟨((Q.steps ++ w.1).drop (k * n)).count false,
        by rw [hcnt]; exact j.isLt⟩ : Fin (k + 1)) = j := Fin.ext hcnt
    refine Sigma.ext hj_eq ?_
    have heq_pair :
        ∀ (j' : Fin (k + 1)), j' = j →
          ∀ (Q' : KGeneralizedFinePath k a r n (m + j'.val)) (w' : BinaryBlock k j'.val),
            Q'.steps = Q.steps → w'.1 = w.1 → HEq (Q', w') (Q, w) := by
      rintro j' rfl Q' w' hq hw
      exact heq_of_eq (Prod.ext (KGeneralizedFinePath.ext hq) (Subtype.ext hw))
    exact heq_pair _ hj_eq _ _ htake hdrop

/-- Decomposition of `KGeneralizedFinePath k a r (n + 1) 0` by its terminal length-`k` block. -/
def kFineSuccZeroEquiv (k a r n : ℕ) (hk : 2 ≤ k) (ha : a ≤ k - 1) (hr2 : r ≤ k - 1) :
    KGeneralizedFinePath k a r (n + 1) 0 ≃
      (j : Fin k) ×
        (KGeneralizedFinePath k a r n j.val × ValidFineZeroBlock k a r (j.val + 1)) where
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
    have hPval : validKDyckFrom k a a (q1 ++ q2) := by
      simpa only [mul_zero, zero_add] using
        (show validKDyckFrom k a (k * 0 + a) (q1 ++ q2) from hsplit ▸ P.valid)
    have hpair := (validKDyckFrom_append_iff k q1 q2).mp hPval
    have hbal2 : a + k * q2.count false = kDyckEndHeight k a q1 + k := by
      have h := validKDyckFrom_height_balance hk q2 hpair.2
      rw [hlen2] at h
      exact h
    have hj_pos : 1 ≤ q2.count false := by
      by_contra hj0
      have : q2.count false = 0 := by omega
      rw [this, mul_zero, add_zero] at hbal2
      omega
    have hj_le : q2.count false ≤ k := hlen2 ▸ List.count_le_length
    have hend1 : kDyckEndHeight k a q1 = k * (q2.count false - 1) + a := by
      have hmul : k * (q2.count false - 1) + k = k * q2.count false := by
        calc
          k * (q2.count false - 1) + k = k * (q2.count false - 1 + 1) := by ring
          _ = k * q2.count false := by rw [Nat.sub_add_cancel hj_pos]
      omega
    have hnosuf : ¬ (List.replicate (a + 1) true <:+ q2) :=
      (validKDyckFrom_block_zero_iff hk ha hj_pos hlen2 rfl).mp (hend1 ▸ hpair.2)
    have hno := (noHillAtHeight_append_iff_of_zero hk hr2 hlen1 hlen2 hPval).mp
      (hsplit ▸ P.noHill)
    let j : Fin k := ⟨q2.count false - 1, by omega⟩
    have hj_eq : q2.count false = j.val + 1 := by
      change q2.count false = q2.count false - 1 + 1
      omega
    ⟨j, ⟨⟨q1, hlen1, hend1 ▸ hpair.1, hno.1⟩, ⟨q2, hlen2, hj_eq, hnosuf, hno.2⟩⟩⟩
  invFun
    | ⟨j, Q, w⟩ =>
      have hval₀ : validKDyckFrom k a a (Q.steps ++ w.1) := by
        rw [validKDyckFrom_append_iff, kDyckEndHeight_eq_of_valid k Q.steps Q.valid]
        refine ⟨Q.valid, ?_⟩
        have hb := (validKDyckFrom_block_zero_iff hk ha (by omega : 1 ≤ j.val + 1)
          w.2.1 w.2.2.1).mpr w.2.2.2.1
        simpa only [Nat.add_sub_cancel] using hb
      have hno : noHillAtHeight k a r a (Q.steps ++ w.1) :=
        (noHillAtHeight_append_iff_of_zero hk hr2 Q.length_steps w.2.1 hval₀).mpr
          ⟨Q.noHill, w.2.2.2.2⟩
      ⟨Q.steps ++ w.1,
        by simp only [List.length_append, Q.length_steps, w.2.1]; ring,
        by simpa only [mul_zero, zero_add] using hval₀,
        hno⟩
  left_inv P := by
    ext1
    exact List.take_append_drop (k * n) P.steps
  right_inv x := by
    rcases x with ⟨j, Q, w⟩
    have htake : (Q.steps ++ w.1).take (k * n) = Q.steps := List.take_left' Q.length_steps
    have hdrop : (Q.steps ++ w.1).drop (k * n) = w.1 := List.drop_left' Q.length_steps
    have hcnt : ((Q.steps ++ w.1).drop (k * n)).count false - 1 = j.val := by
      rw [hdrop, w.2.2.1, Nat.add_sub_cancel]
    have hj_eq : (⟨((Q.steps ++ w.1).drop (k * n)).count false - 1,
        by rw [hcnt]; exact j.isLt⟩ : Fin k) = j := Fin.ext hcnt
    refine Sigma.ext hj_eq ?_
    have heq_pair :
        ∀ (j' : Fin k), j' = j →
          ∀ (Q' : KGeneralizedFinePath k a r n j'.val)
            (w' : ValidFineZeroBlock k a r (j'.val + 1)),
            Q'.steps = Q.steps → w'.1 = w.1 → HEq (Q', w') (Q, w) := by
      rintro j' rfl Q' w' hq hw
      exact heq_of_eq (Prod.ext (KGeneralizedFinePath.ext hq) (Subtype.ext hw))
    exact heq_pair _ hj_eq _ _ htake hdrop

/-- Last-block recurrence for `kFineCount` at semiheight `m + 1 ≥ 1`. -/
theorem kFineCount_succ_succ {k : ℕ} (hk : 2 ≤ k) (a r n m : ℕ) :
    kFineCount k a r (n + 1) (m + 1) =
      ∑ j ∈ Finset.range (k + 1), Nat.choose k j * kFineCount k a r n (m + j) := by
  have hcard := Fintype.card_congr (kFineSuccSuccEquiv k a r n m hk)
  rw [← kFineCount_def, Fintype.card_sigma] at hcard
  simp only [Fintype.card_prod, ← kFineCount_def, card_binaryBlock, mul_comm] at hcard
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ Nat.choose k j * kFineCount k a r n (m + j)) (k + 1)]
    at hcard
  exact hcard

/-- Last-block recurrence for `kFineCount` at semiheight `m = 0`. -/
theorem kFineCount_succ_zero {k a r : ℕ} (hk : 2 ≤ k) (ha : a ≤ k - 1)
    (hr2 : r ≤ k - 1) (n : ℕ) :
    kFineCount k a r (n + 1) 0 =
      ∑ j ∈ Finset.range k,
        (Nat.choose k (j + 1) - Nat.choose (k - 1 - a) (j + 1) - Nat.choose (k - 1 - r) j) *
          kFineCount k a r n j := by
  have hcard := Fintype.card_congr (kFineSuccZeroEquiv k a r n hk ha hr2)
  rw [← kFineCount_def, Fintype.card_sigma] at hcard
  simp only [Fintype.card_prod, ← kFineCount_def,
    fun i : Fin k ↦ card_validFineZeroBlock k a r (i.val + 1) hk ha hr2 (Nat.succ_pos i.val),
    Nat.add_sub_cancel, mul_comm] at hcard
  rw [Fin.sum_univ_eq_sum_range
    (fun j ↦
      (Nat.choose k (j + 1) - Nat.choose (k - 1 - a) (j + 1) - Nat.choose (k - 1 - r) j) *
        kFineCount k a r n j) k] at hcard
  exact hcard

/-! ### Riordan Array $A$- and $Z$-Sequence Characterization -/

/-- The $Z$-series $Z(t) = \frac{(1 + t)^k - (1 + t)^{k - a - 1}}{t} - (1 + t)^{k - r - 1}
\in R\llbracket X \rrbracket$ for the generalized $(k, r)$-Fine triangle $F^{k,a,r}$. -/
noncomputable def kFineZSeries (R : Type*) [CommRing R] (k a r : ℕ) : R⟦X⟧ :=
  ∑ j ∈ Finset.range k,
    ((Nat.choose k (j + 1) - Nat.choose (k - 1 - a) (j + 1) - Nat.choose (k - 1 - r) j : ℤ) : R) •
      X ^ j

/-- Defining formula for `kFineZSeries`. -/
theorem kFineZSeries_def (R : Type*) [CommRing R] (k a r : ℕ) :
    kFineZSeries R k a r =
      ∑ j ∈ Finset.range k,
        ((Nat.choose k (j + 1) - Nat.choose (k - 1 - a) (j + 1) -
          Nat.choose (k - 1 - r) j : ℤ) : R) • X ^ j := by
  unfold kFineZSeries
  rfl

theorem coeff_kFineZSeries (R : Type*) [CommRing R] (k a r j : ℕ) :
    coeff j (kFineZSeries R k a r) =
      if j < k then
        ((Nat.choose k (j + 1) - Nat.choose (k - 1 - a) (j + 1) -
          Nat.choose (k - 1 - r) j : ℤ) : R)
      else 0 := by
  rw [kFineZSeries_def, map_sum]
  simp only [coeff_smul, coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]

private theorem coeff_one_add_X_pow_ring {R : Type*} [CommRing R] (N j : ℕ) :
    coeff j ((1 + X : R⟦X⟧) ^ N) = (Nat.choose N j : R) := by
  have hpoly : (((1 + Polynomial.X : Polynomial R) ^ N : Polynomial R) : R⟦X⟧) =
      (1 + X : R⟦X⟧) ^ N := by simp
  rw [← hpoly, Polynomial.coeff_coe, add_comm (1 : Polynomial R), Polynomial.coeff_X_add_one_pow]

/-- Exact relation $Z_{\mathrm{Fine}}(t) = Z_{\mathrm{Dyck}}(t) - (1 + t)^{k - 1 - r}$. -/
theorem kFineZSeries_eq_kDyckZSeries_sub (R : Type*) [CommRing R] {k a r : ℕ} (hk : 2 ≤ k) :
    kFineZSeries R k a r = kDyckZSeries R k a - (1 + X : R⟦X⟧) ^ (k - 1 - r) := by
  ext j
  rw [coeff_kFineZSeries, map_sub, coeff_kDyckZSeries, coeff_one_add_X_pow_ring]
  split_ifs with hjk
  · simp
  · have hlt : k - 1 - r < j := by omega
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, sub_zero]

/-- Over any commutative ring `R`, for `2 ≤ k`, `a ≤ k - 1`, and `0 ≤ r ≤ k - 1`, the
generalized $(k, r)$-Fine triangle $F^{k,a,r}$ coincides with the proper Riordan array defined by
$A(t) = (1 + t)^k$ and
$Z(t) = \frac{(1 + t)^k - (1 + t)^{k - a - 1}}{t} - (1 + t)^{k - r - 1}$. -/
theorem kFineCount_eq_riordan_entry (R : Type*) [CommRing R] {k a r : ℕ}
    (hk : 2 ≤ k) (ha : a ≤ k - 1) (hr2 : r ≤ k - 1) (n m : ℕ) :
    (kFineCount k a r n m : R) =
      (RiordanArray.ofAZSequences (1 : Rˣ) ⟨(1 + X) ^ k, by simp⟩
        (kFineZSeries R k a r)).entry n m := by
  refine RiordanArray.entry_eq_of_recurrence (m := fun x c ↦ (kFineCount k a r x c : R))
    (1 : Rˣ) ⟨(1 + X) ^ k, by simp⟩ (kFineZSeries R k a r)
    (by simp)
    (fun x c hxc ↦ by rw [kFineCount_eq_zero_of_lt hk a r hxc, Nat.cast_zero])
    (fun x ↦ ?_)
    (fun x c ↦ ?_)
    n m
  · rw [kFineCount_succ_zero hk ha hr2 x, Nat.cast_sum]
    have hle : ∀ j ∈ Finset.range k,
        Nat.choose (k - 1 - a) (j + 1) + Nat.choose (k - 1 - r) j ≤ Nat.choose k (j + 1) :=
      fun j _ ↦ choose_add_choose_le_choose hk ha hr2
    let N := max (x + 1) k
    have h1 : ∑ j ∈ Finset.range (x + 1),
        coeff j (kFineZSeries R k a r) * (kFineCount k a r x j : R) =
        ∑ j ∈ Finset.range N, coeff j (kFineZSeries R k a r) * (kFineCount k a r x j : R) := by
      refine Finset.sum_subset (Finset.range_mono (Nat.le_max_left _ _)) fun j _ hjx ↦ ?_
      simp only [Finset.mem_range, not_lt] at hjx
      rw [kFineCount_eq_zero_of_lt hk a r hjx, Nat.cast_zero, mul_zero]
    have h2 : ∑ j ∈ Finset.range k,
        (((Nat.choose k (j + 1) - Nat.choose (k - 1 - a) (j + 1) -
          Nat.choose (k - 1 - r) j : ℕ) : R) * (kFineCount k a r x j : R)) =
        ∑ j ∈ Finset.range N, coeff j (kFineZSeries R k a r) * (kFineCount k a r x j : R) := by
      rw [← Finset.sum_subset (Finset.range_mono (Nat.le_max_right _ _)) fun j _ hjk ↦ ?_]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk := Finset.mem_range.mp hj
        have hle1 : Nat.choose (k - 1 - a) (j + 1) ≤ Nat.choose k (j + 1) := by
          have := hle j hj; omega
        have hle2 : Nat.choose (k - 1 - r) j ≤
            Nat.choose k (j + 1) - Nat.choose (k - 1 - a) (j + 1) := by
          have := hle j hj; omega
        rw [coeff_kFineZSeries, ite_eq_left_iff.mpr (fun h ↦ absurd hjk h),
          ← Int.ofNat_sub hle1, ← Int.ofNat_sub hle2, Int.cast_natCast]
      · simp only [Finset.mem_range, not_lt] at hjk
        rw [coeff_kFineZSeries, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hjk)),
          zero_mul]
    simpa only [Nat.cast_mul] using h2.trans h1.symm
  · rw [kFineCount_succ_succ hk a r x c, Nat.cast_sum]
    let N := max (x + 1 - c) (k + 1)
    have h1 : ∑ j ∈ Finset.range (x + 1 - c),
        coeff j ((1 + X : R⟦X⟧) ^ k) * (kFineCount k a r x (c + j) : R) =
        ∑ j ∈ Finset.range N,
          coeff j ((1 + X : R⟦X⟧) ^ k) * (kFineCount k a r x (c + j) : R) := by
      refine Finset.sum_subset (Finset.range_mono (Nat.le_max_left _ _)) fun j _ hjx ↦ ?_
      simp only [Finset.mem_range, not_lt] at hjx
      rw [kFineCount_eq_zero_of_lt hk a r (by omega), Nat.cast_zero, mul_zero]
    have h2 : ∑ j ∈ Finset.range (k + 1),
        ((Nat.choose k j : R) * (kFineCount k a r x (c + j) : R)) =
        ∑ j ∈ Finset.range N,
          coeff j ((1 + X : R⟦X⟧) ^ k) * (kFineCount k a r x (c + j) : R) := by
      rw [← Finset.sum_subset (Finset.range_mono (Nat.le_max_right _ _)) fun j _ hjk ↦ ?_]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [coeff_one_add_X_pow_ring]
      · simp only [Finset.mem_range, not_lt] at hjk
        rw [coeff_one_add_X_pow_ring, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero,
          zero_mul]
    simpa only [Nat.cast_mul] using h2.trans h1.symm

end Papers.arxiv_2012_14947
