module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saúl A. Blanco, Charles Buehrle,
   "Presentations of Coxeter groups of type $A$, $B$, and $D$ using prefix-reversal generators",
   arXiv:2010.13274, https://arxiv.org/abs/2010.13274. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SignedPermutation.Coxeter
public import PaperLib.Combinatorics.SignedPermutation.TypeD
public import PaperLib.GroupTheory.Presentation.Basic
public import PaperLib.GroupTheory.Presentation.Tietze.Equivalence
public import TauCeti.GroupTheory.Perm.Coxeter
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.DynkinType

/-!
# Generators and Relator Sets for Prefix-Reversal Presentations of Types $A$, $B$, and $D$

This module formalizes the concrete permutation and signed-permutation generators together with the
standard Coxeter relator sets and prefix-reversal relator sets for Coxeter groups of types
$A_{n-1} = S_n$, $B_n$, and $D_n$.

## Main declarations

* `Papers.arxiv_2010_13274.adjTransposition`, `Papers.arxiv_2010_13274.prefixReversalA`:
  adjacent transpositions $s_1, \dots, s_{n-1}$ and unsigned prefix reversals $r_2, \dots, r_n$ in
  `Equiv.Perm (Fin n)`.
* `Papers.arxiv_2010_13274.coxeterGenB`, `Papers.arxiv_2010_13274.prefixReversalB`:
  type-$B$ Coxeter generators $s_0, \dots, s_{n-1}$ and signed prefix reversals $r_1, \dots, r_n$
  in `SignedPerm n`.
* `Papers.arxiv_2010_13274.signedPairReversalD`, `Papers.arxiv_2010_13274.prefixReversalD`,
  `Papers.arxiv_2010_13274.coxeterGenD`, `Papers.arxiv_2010_13274.GenD`,
  `Papers.arxiv_2010_13274.genDVal`: type-$D$ generators $\overline{r}_2 = s_0'$,
  $r_2, \dots, r_n$, and $s_0', s_1, \dots, s_{n-1}$ in `SignedPerm.typeDSubgroup n`.
* `Papers.arxiv_2010_13274.coxeterRelatorsA`, `Papers.arxiv_2010_13274.coxeterPresentationA`,
  `Papers.arxiv_2010_13274.coxeterPresentedEquivPerm`: standard Coxeter relators `(Ca1)`–`(Ca3)`
  and presentation of `Equiv.Perm (Fin n)`.
* `Papers.arxiv_2010_13274.coxeterRelatorsB`, `Papers.arxiv_2010_13274.coxeterPresentationB`,
  `Papers.arxiv_2010_13274.coxeterPresentedEquivSignedPerm`,
  `Papers.arxiv_2010_13274.coxeterRelatorsBLiteral`,
  `Papers.arxiv_2010_13274.subsingleton_presentedGroup_coxeterRelatorsBLiteral`,
  `Papers.arxiv_2010_13274.isEmpty_coxeterRelatorsBLiteral_mulEquiv_signedPerm`: repaired
  type-$B$ Coxeter relators `(Cb1)`–`(Cb4)` and presentation of `SignedPerm n`, together with the
  literal un-squared `(Cb1)` relator set and its trivial-group counterexample.
* `Papers.arxiv_2010_13274.coxeterRelatorsD`,
  `Papers.arxiv_2010_13274.normalClosure_coxeterRelatorsD`: type-$D$ Coxeter relators
  `(Cd1)`–`(Cd6)` and normal-closure identification with
  `(((TauCeti.DynkinType.D n).coxeterMatrix).reindex Fin.revPerm).relationsSet`.
* `Papers.arxiv_2010_13274.prefixReversalRelatorsA`,
  `Papers.arxiv_2010_13274.prefixReversalRelatorsB`,
  `Papers.arxiv_2010_13274.prefixReversalRelatorsD`: prefix-reversal relator sets `(R1)`–`(R6)`,
  `(Rb1)`–`(Rb8)`, and `(Rd1)`–`(Rd10)` and their finiteness.

## Source correspondence

*  — concrete generators and standard Coxeter presentations:
  * , ,  — `coxeterRelatorsA`, `coxeterPresentationA`,
    `coxeterPresentedEquivPerm`.
  * , , ,  — `coxeterRelatorsB`,
    `coxeterPresentationB`, `coxeterPresentedEquivSignedPerm`, `coxeterRelatorsBLiteral`.
  * , , , , ,  —
    `coxeterRelatorsD`, `normalClosure_coxeterRelatorsD`.
*  — `prefixReversalRelatorsA`, `prefixReversalRelatorsA_finite`.
*  — `prefixReversalRelatorsB`,
  `prefixReversalRelatorsB_finite`.
*  (–) — `prefixReversalRelatorsD`,
  `prefixReversalRelatorsD_finite`.

## Formalization Notes

* In Section 2, the involution relator for $B_n$ is printed as `$s_i$, for
  $i \in [0, n-1]$` rather than `$s_i^2$, for $i \in [0, n-1]$` (compare the preceding sentence
  "`$s_i^2$ for any generator $s_i \in S$`" and the proof of the $B_n$ presentation where
  `$s_i^2 = e$` is verified). Taking literal un-squared generators `$s_i$` as relators collapses the
  presented group to the trivial group (`subsingleton_presentedGroup_coxeterRelatorsBLiteral`),
  which is not isomorphic to `SignedPerm n` when $3 < n$
  (`isEmpty_coxeterRelatorsBLiteral_mulEquiv_signedPerm`). `coxeterRelatorsB` uses the intended
  squared relators `$s_i^2$`.
-/

public section

namespace Papers.arxiv_2010_13274

/-! ### Section 1: Concrete Generators in Permutation and Signed-Permutation Groups -/

/-- The adjacent transposition $s_{i+1} = (i+1, i+2)$ in `Equiv.Perm (Fin n)`, indexed by
`0`-based `i : Fin (n - 1)`. -/
def adjTransposition {n : ℕ} (i : Fin (n - 1)) : Equiv.Perm (Fin n) :=
  TauCeti.BraidGroup.transposition i

/-- Unfolding lemma for `adjTransposition`. -/
theorem adjTransposition_def {n : ℕ} (i : Fin (n - 1)) :
    adjTransposition i = TauCeti.BraidGroup.transposition i := (rfl)

/-- Every adjacent transposition squares to the identity permutation. -/
@[simp, grind =]
theorem adjTransposition_mul_self {n : ℕ} (i : Fin (n - 1)) :
    adjTransposition i * adjTransposition i = 1 :=
  TauCeti.BraidGroup.transposition_mul_self i

/-- Every adjacent transposition is its own inverse. -/
@[simp, grind =]
theorem adjTransposition_inv {n : ℕ} (i : Fin (n - 1)) :
    (adjTransposition i)⁻¹ = adjTransposition i :=
  inv_eq_iff_mul_eq_one.mpr (adjTransposition_mul_self i)

/-- The unsigned prefix reversal $r_{i+2}$ in `Equiv.Perm (Fin n)` (`0`-based `i : Fin (n - 1)`,
corresponding to $k = i + 2 \in [2, n]$), reversing the prefix `{0, …, i + 1}` and fixing all
remaining elements. -/
def prefixReversalA {n : ℕ} (i : Fin (n - 1)) : Equiv.Perm (Fin n) :=
  SignedPerm.revRangePerm ⟨0, by have := i.isLt; omega⟩ ⟨i.val + 1, by have := i.isLt; omega⟩

/-- Unfolding lemma for `prefixReversalA`. -/
theorem prefixReversalA_def {n : ℕ} (i : Fin (n - 1)) :
    prefixReversalA i =
      SignedPerm.revRangePerm ⟨0, by have := i.isLt; omega⟩
        ⟨i.val + 1, by have := i.isLt; omega⟩ := (rfl)

/-- Natural-number value formula for `prefixReversalA i x`. -/
theorem val_prefixReversalA_apply {n : ℕ} (i : Fin (n - 1)) (x : Fin n) :
    (prefixReversalA i x).val = if x.val ≤ i.val + 1 then i.val + 1 - x.val else x.val := by
  rw [prefixReversalA_def, SignedPerm.val_revRangePerm]
  simp only [Fin.le_def, Nat.zero_le, true_and, zero_add]

/-- Every unsigned prefix reversal squares to the identity permutation. -/
@[simp, grind =]
theorem prefixReversalA_mul_self {n : ℕ} (i : Fin (n - 1)) :
    prefixReversalA i * prefixReversalA i = 1 :=
  SignedPerm.revRangePerm_mul_self _ _

/-- Every unsigned prefix reversal is its own inverse. -/
@[simp, grind =]
theorem prefixReversalA_inv {n : ℕ} (i : Fin (n - 1)) :
    (prefixReversalA i)⁻¹ = prefixReversalA i :=
  SignedPerm.revRangePerm_inv _ _

/-- The type-$B$ Coxeter generator $s_i \in B_n$ (`SignedPerm n`), where `0` is the sign flip
$s_0 = [-1, 2, \dots, n]$ and `k + 1` is the adjacent transposition $s_{k+1} = (k+1, k+2)$. -/
def coxeterGenB {n : ℕ} (i : Fin n) : SignedPerm n :=
  SignedPerm.coxeterSimpleRev i

/-- Unfolding lemma for `coxeterGenB`. -/
theorem coxeterGenB_def {n : ℕ} (i : Fin n) :
    coxeterGenB i = SignedPerm.coxeterSimpleRev i := (rfl)

/-- At index `0`, `coxeterGenB` is `SignedPerm.flipGen 0`. -/
@[simp, grind =]
theorem coxeterGenB_zero (m : ℕ) :
    coxeterGenB (0 : Fin (m + 1)) = SignedPerm.flipGen 0 := (rfl)

/-- At successor index `k.succ`, `coxeterGenB` is `SignedPerm.swapGen k`. -/
@[simp, grind =]
theorem coxeterGenB_succ {m : ℕ} (k : Fin m) :
    coxeterGenB k.succ = SignedPerm.swapGen (n := m + 1) k := (rfl)

/-- Every type-$B$ Coxeter generator squares to `1`. -/
@[simp, grind =]
theorem coxeterGenB_mul_self {n : ℕ} (i : Fin n) :
    coxeterGenB i * coxeterGenB i = 1 :=
  SignedPerm.coxeterSimpleRev_mul_self i

/-- The signed prefix reversal $r_{i+1} \in B_n$ (`SignedPerm n`, `0`-based `i : Fin n`
corresponding to $k = i + 1 \in [1, n]$), reversing `{0, …, i}` and negating their signs. -/
def prefixReversalB {n : ℕ} (i : Fin n) : SignedPerm n :=
  SignedPerm.signedRevRange ⟨0, i.pos⟩ i

/-- Unfolding lemma for `prefixReversalB`. -/
theorem prefixReversalB_def {n : ℕ} (i : Fin n) :
    prefixReversalB i = SignedPerm.signedRevRange ⟨0, i.pos⟩ i := (rfl)

/-- Every signed prefix reversal squares to `1` in `SignedPerm n`. -/
@[simp, grind =]
theorem prefixReversalB_mul_self {n : ℕ} (i : Fin n) :
    prefixReversalB i * prefixReversalB i = 1 :=
  SignedPerm.signedRevRange_mul_self _ _

/-- The signed pair reversal $\overline{r}_2 = s_0' = [-2, -1, 3, \dots, n]$ in the even-signed
subgroup `SignedPerm.typeDSubgroup n` for `2 ≤ n`. -/
def signedPairReversalD {n : ℕ} (hn : 2 ≤ n) : SignedPerm.typeDSubgroup n :=
  ⟨SignedPerm.signedRevRange ⟨0, by omega⟩ ⟨1, by omega⟩, by
    rw [SignedPerm.mem_typeDSubgroup_signedRevRange_iff]
    exact ⟨1, rfl⟩⟩

/-- Underlying ambient signed permutation of `signedPairReversalD`. -/
@[simp, grind =]
theorem coe_signedPairReversalD {n : ℕ} (hn : 2 ≤ n) :
    (signedPairReversalD hn : SignedPerm n) =
      SignedPerm.signedRevRange ⟨0, by omega⟩ ⟨1, by omega⟩ := (rfl)

/-- `signedPairReversalD` squares to `1` in `SignedPerm.typeDSubgroup n`. -/
@[simp, grind =]
theorem signedPairReversalD_mul_self {n : ℕ} (hn : 2 ≤ n) :
    signedPairReversalD hn * signedPairReversalD hn = 1 :=
  Subtype.ext (SignedPerm.signedRevRange_mul_self _ _)

/-- The unsigned prefix reversal $r_{i+2}$ embedded in `SignedPerm.typeDSubgroup n` (`0`-based
`i : Fin (n - 1)`, corresponding to $k = i + 2 \in [2, n]$). -/
def prefixReversalD {n : ℕ} (i : Fin (n - 1)) : SignedPerm.typeDSubgroup n :=
  ⟨SignedPerm.permEmbedHom n (prefixReversalA i),
    SignedPerm.permEmbedHom_mem_typeDSubgroup (prefixReversalA i)⟩

/-- Underlying ambient signed permutation of `prefixReversalD`. -/
@[simp, grind =]
theorem coe_prefixReversalD {n : ℕ} (i : Fin (n - 1)) :
    (prefixReversalD i : SignedPerm n) = SignedPerm.permEmbedHom n (prefixReversalA i) := (rfl)

/-- `prefixReversalD` squares to `1` in `SignedPerm.typeDSubgroup n`. -/
@[simp, grind =]
theorem prefixReversalD_mul_self {n : ℕ} (i : Fin (n - 1)) :
    prefixReversalD i * prefixReversalD i = 1 :=
  Subtype.ext <| by
    change SignedPerm.permEmbedHom n (prefixReversalA i) *
      SignedPerm.permEmbedHom n (prefixReversalA i) = 1
    rw [← map_mul, prefixReversalA_mul_self, map_one]

/-- The Coxeter generators $s_0', s_1, \dots, s_{n-1}$ of `SignedPerm.typeDSubgroup n` for
`2 ≤ n`, where index `0` is $s_0' = \overline{r}_2$ and index `k + 1` is the embedded adjacent
swap $s_{k+1}$. -/
def coxeterGenD {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : SignedPerm.typeDSubgroup n :=
  if h0 : i.val = 0 then
    signedPairReversalD hn
  else
    ⟨SignedPerm.swapGen ⟨i.val - 1, by omega⟩, by
      have hswap : SignedPerm.swapGen (n := n) ⟨i.val - 1, by omega⟩ =
          SignedPerm.permEmbedHom n
            (Equiv.swap ⟨i.val - 1, by omega⟩ ⟨i.val, i.isLt⟩) := by
        refine SignedPerm.ext ?_ (funext fun _ ↦ rfl)
        simp only [SignedPerm.swapGen_perm, SignedPerm.permEmbedHom_perm]
        have heq : (⟨i.val - 1 + 1, by omega⟩ : Fin n) = ⟨i.val, i.isLt⟩ :=
          Fin.ext (by simp; omega)
        rw [heq]
      rw [hswap]
      exact SignedPerm.permEmbedHom_mem_typeDSubgroup _⟩

/-- At index `0`, `coxeterGenD` is `signedPairReversalD`. -/
@[simp, grind =]
theorem coxeterGenD_zero {n : ℕ} (hn : 2 ≤ n) :
    coxeterGenD hn ⟨0, by omega⟩ = signedPairReversalD hn := by
  simp [coxeterGenD]

/-- At index `k + 1` (`k : Fin (n - 1)`), the ambient signed permutation of `coxeterGenD` is
`SignedPerm.swapGen k`. -/
@[simp, grind =]
theorem coe_coxeterGenD_succ {n : ℕ} (hn : 2 ≤ n) (k : Fin (n - 1)) :
    (coxeterGenD hn ⟨k.val + 1, by have := k.isLt; omega⟩ : SignedPerm n) =
      SignedPerm.swapGen k := by
  simp [coxeterGenD]

/-- Generator alphabet for the prefix-reversal presentation of $D_n$, consisting of $\overline{r}_2$
(`GenD.r2Bar`) together with $r_2, \dots, r_n$ (`GenD.r i` for `i : Fin (n - 1)`). -/
inductive GenD (n : ℕ) : Type
  /-- The signed pair reversal symbol $\overline{r}_2$. -/
  | r2Bar : GenD n
  /-- The unsigned prefix reversal symbol $r_{i+2}$ (`i : Fin (n - 1)`). -/
  | r (i : Fin (n - 1)) : GenD n
  deriving DecidableEq

/-- Canonical equivalence between `GenD n` and `Unit ⊕ Fin (n - 1)`. -/
def GenD.equivSum (n : ℕ) : GenD n ≃ Unit ⊕ Fin (n - 1) where
  toFun
    | .r2Bar => Sum.inl ()
    | .r i => Sum.inr i
  invFun
    | Sum.inl () => .r2Bar
    | Sum.inr i => .r i
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | i <;> rfl

/-- Finite type instance on `GenD n` via `GenD.equivSum n`. -/
instance GenD.instFintype (n : ℕ) : Fintype (GenD n) :=
  Fintype.ofEquiv (Unit ⊕ Fin (n - 1)) (GenD.equivSum n).symm

/-- Equivalence between `GenD n` and `Fin n` when `1 ≤ n`, sending `r2Bar` to `0` and `r i` to
`i + 1`. -/
def GenD.equivFin {n : ℕ} (hn : 1 ≤ n) : GenD n ≃ Fin n where
  toFun
    | .r2Bar => ⟨0, hn⟩
    | .r i => ⟨i.val + 1, by have := i.isLt; omega⟩
  invFun j :=
    if hj : j.val = 0 then .r2Bar else .r ⟨j.val - 1, by omega⟩
  left_inv x := by
    cases x with
    | r2Bar => simp
    | r i => simp
  right_inv j := by
    by_cases hj : j.val = 0
    · simp [hj, Fin.ext_iff]
    · simp [hj, Fin.ext_iff]; omega

/-- Evaluation of `GenD n` generators inside `SignedPerm.typeDSubgroup n` for `2 ≤ n`. -/
def genDVal {n : ℕ} (hn : 2 ≤ n) : GenD n → SignedPerm.typeDSubgroup n
  | .r2Bar => signedPairReversalD hn
  | .r i => prefixReversalD i

@[simp, grind =]
theorem genDVal_r2Bar {n : ℕ} (hn : 2 ≤ n) :
    genDVal hn .r2Bar = signedPairReversalD hn := (rfl)

@[simp, grind =]
theorem genDVal_r {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1)) :
    genDVal hn (.r i) = prefixReversalD i := (rfl)

/-! ### Section 2: Standard Coxeter Relator Sets and Presentations -/

private lemma inv_conj_pow_mem_normalClosure {α : Type*} {R : Set (FreeGroup α)} {a b : α}
    (ha : (FreeGroup.of a) ^ 2 ∈ Subgroup.normalClosure R)
    (hb : (FreeGroup.of b) ^ 2 ∈ Subgroup.normalClosure R)
    {m : ℕ} (hab : (FreeGroup.of a * FreeGroup.of b) ^ m ∈ Subgroup.normalClosure R) :
    (FreeGroup.of b * FreeGroup.of a) ^ m ∈ Subgroup.normalClosure R := by
  rw [← PresentedGroup.mk_eq_one_iff] at ha hb hab ⊢
  have ha_inv : (PresentedGroup.mk R (FreeGroup.of a))⁻¹ =
      PresentedGroup.mk R (FreeGroup.of a) := by
    apply inv_eq_of_mul_eq_one_right
    simpa [sq] using ha
  have hb_inv : (PresentedGroup.mk R (FreeGroup.of b))⁻¹ =
      PresentedGroup.mk R (FreeGroup.of b) := by
    apply inv_eq_of_mul_eq_one_right
    simpa [sq] using hb
  rw [map_pow, map_mul, ← hb_inv, ← ha_inv, ← mul_inv_rev, inv_pow, ← map_mul, ← map_pow, hab,
    inv_one]

/-- The explicit type-$A_{n-1}$ Coxeter relator set on `Fin (n - 1)` consisting of:
* `(Ca1)` $s_i^2$ for $i \in [1, n - 1]$;
* `(Ca2)` $(s_i s_{i+1})^3$ for $i \in [1, n - 2]$;
* `(Ca3)` $(s_i s_j)^2$ for $i \in [1, n - 3]$ and $j \in [i + 2, n - 1]$. -/
def coxeterRelatorsA (n : ℕ) : Set (FreeGroup (Fin (n - 1))) :=
  {w | ∃ (i : ℕ) (hi : i ∈ Set.Icc 1 (n - 1)),
      (FreeGroup.of (⟨i - 1, by simp [Set.mem_Icc] at hi; omega⟩ : Fin (n - 1))) ^ 2 = w} ∪
  {w | ∃ (i : ℕ) (hi : i ∈ Set.Icc 1 (n - 2)),
      (FreeGroup.of (⟨i - 1, by simp [Set.mem_Icc] at hi; omega⟩ : Fin (n - 1)) *
        FreeGroup.of ⟨i, by simp [Set.mem_Icc] at hi; omega⟩) ^ 3 = w} ∪
  {w | ∃ (i : ℕ) (hi : i ∈ Set.Icc 1 (n - 3)) (j : ℕ) (hj : j ∈ Set.Icc (i + 2) (n - 1)),
      (FreeGroup.of (⟨i - 1, by simp [Set.mem_Icc] at hi; omega⟩ : Fin (n - 1)) *
        FreeGroup.of ⟨j - 1, by simp [Set.mem_Icc] at hi hj; omega⟩) ^ 2 = w}

/-- Unfolding lemma for `coxeterRelatorsA`. -/
theorem coxeterRelatorsA_def (n : ℕ) :
    coxeterRelatorsA n =
      {w | ∃ (i : ℕ) (hi : i ∈ Set.Icc 1 (n - 1)),
          (FreeGroup.of (⟨i - 1, by simp [Set.mem_Icc] at hi; omega⟩ : Fin (n - 1))) ^ 2 = w} ∪
      {w | ∃ (i : ℕ) (hi : i ∈ Set.Icc 1 (n - 2)),
          (FreeGroup.of (⟨i - 1, by simp [Set.mem_Icc] at hi; omega⟩ : Fin (n - 1)) *
            FreeGroup.of ⟨i, by simp [Set.mem_Icc] at hi; omega⟩) ^ 3 = w} ∪
      {w | ∃ (i : ℕ) (hi : i ∈ Set.Icc 1 (n - 3)) (j : ℕ) (hj : j ∈ Set.Icc (i + 2) (n - 1)),
          (FreeGroup.of (⟨i - 1, by simp [Set.mem_Icc] at hi; omega⟩ : Fin (n - 1)) *
            FreeGroup.of ⟨j - 1, by simp [Set.mem_Icc] at hi hj; omega⟩) ^ 2 = w} := (rfl)

/-- The type-$A_{n-1}$ Coxeter relator set `coxeterRelatorsA n` is finite for every `n`. -/
theorem coxeterRelatorsA_finite (n : ℕ) : (coxeterRelatorsA n).Finite := by
  refine Set.Finite.union (Set.Finite.union ?_ ?_) ?_
  · refine (Set.finite_range fun a : Fin (n - 1) ↦ (FreeGroup.of a) ^ 2).subset ?_
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨⟨i - 1, by simp [Set.mem_Icc] at hi; omega⟩, rfl⟩
  · refine (Set.finite_range fun p : Fin (n - 1) × Fin (n - 1) ↦
      (FreeGroup.of p.1 * FreeGroup.of p.2) ^ 3).subset ?_
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨(⟨i - 1, by simp [Set.mem_Icc] at hi; omega⟩,
      ⟨i, by simp [Set.mem_Icc] at hi; omega⟩), rfl⟩
  · refine (Set.finite_range fun p : Fin (n - 1) × Fin (n - 1) ↦
      (FreeGroup.of p.1 * FreeGroup.of p.2) ^ 2).subset ?_
    rintro _ ⟨i, hi, j, hj, rfl⟩
    exact ⟨(⟨i - 1, by simp [Set.mem_Icc] at hi; omega⟩,
      ⟨j - 1, by simp [Set.mem_Icc] at hi hj; omega⟩), rfl⟩

/-- The normal closure of `coxeterRelatorsA n` equals the normal closure of
`(CoxeterMatrix.A (n - 1)).relationsSet`. -/
theorem normalClosure_coxeterRelatorsA (n : ℕ) :
    Subgroup.normalClosure (coxeterRelatorsA n) =
      Subgroup.normalClosure (CoxeterMatrix.A (n - 1)).relationsSet := by
  have hsq : ∀ a : Fin (n - 1),
      (FreeGroup.of a) ^ 2 ∈ Subgroup.normalClosure (coxeterRelatorsA n) := fun a ↦
    Subgroup.subset_normalClosure <| Or.inl <| Or.inl
      ⟨a.val + 1, ⟨by omega, by have := a.isLt; omega⟩, by simp⟩
  refine le_antisymm (Subgroup.normalClosure_le_normal ?_) (Subgroup.normalClosure_le_normal ?_)
  · rintro w ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, j, hj, rfl⟩)
    · let a : Fin (n - 1) := ⟨i - 1, by simp [Set.mem_Icc] at hi; omega⟩
      have hmem : (FreeGroup.of a * FreeGroup.of a) ^ CoxeterMatrix.A (n - 1) a a ∈
          (CoxeterMatrix.A (n - 1)).relationsSet := ⟨(a, a), rfl⟩
      simpa [sq] using Subgroup.subset_normalClosure hmem
    · let a : Fin (n - 1) := ⟨i - 1, by simp [Set.mem_Icc] at hi; omega⟩
      let b : Fin (n - 1) := ⟨i, by simp [Set.mem_Icc] at hi; omega⟩
      have hab : CoxeterMatrix.A (n - 1) a b = 3 := by
        simp only [CoxeterMatrix.A, Matrix.of_apply, Fin.ext_iff, a, b]
        simp [Set.mem_Icc] at hi
        split_ifs <;> omega
      have hmem : (FreeGroup.of a * FreeGroup.of b) ^ CoxeterMatrix.A (n - 1) a b ∈
          (CoxeterMatrix.A (n - 1)).relationsSet := ⟨(a, b), rfl⟩
      rw [hab] at hmem
      exact Subgroup.subset_normalClosure hmem
    · let a : Fin (n - 1) := ⟨i - 1, by simp [Set.mem_Icc] at hi; omega⟩
      let b : Fin (n - 1) := ⟨j - 1, by simp [Set.mem_Icc] at hi hj; omega⟩
      have hab : CoxeterMatrix.A (n - 1) a b = 2 := by
        simp only [CoxeterMatrix.A, Matrix.of_apply, Fin.ext_iff, a, b]
        simp [Set.mem_Icc] at hi hj
        split_ifs <;> omega
      have hmem : (FreeGroup.of a * FreeGroup.of b) ^ CoxeterMatrix.A (n - 1) a b ∈
          (CoxeterMatrix.A (n - 1)).relationsSet := ⟨(a, b), rfl⟩
      rw [hab] at hmem
      exact Subgroup.subset_normalClosure hmem
  · rintro _ ⟨⟨a, b⟩, rfl⟩
    change (FreeGroup.of a * FreeGroup.of b) ^ CoxeterMatrix.A (n - 1) a b ∈ _
    have ha := a.isLt
    have hb := b.isLt
    rcases eq_or_ne a b with rfl | hab
    · simpa [sq] using hsq a
    · have hv : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
      by_cases hadj : a.val + 1 = b.val
      · have hm : CoxeterMatrix.A (n - 1) a b = 3 := by
          change (if a = b then 1 else if b.val + 1 = a.val ∨ a.val + 1 = b.val then 3 else 2) = 3
          rw [ite_eq_right hab, ite_eq_left (by omega)]
        rw [hm]
        exact Subgroup.subset_normalClosure <| Or.inl <| Or.inr
          ⟨a.val + 1, ⟨by omega, by omega⟩, by
            have hb_eq : (⟨a.val + 1, by omega⟩ : Fin (n - 1)) = b := Fin.ext hadj
            simp [hb_eq]⟩
      · by_cases hadj' : b.val + 1 = a.val
        · have hm : CoxeterMatrix.A (n - 1) a b = 3 := by
            change (if a = b then 1 else if b.val + 1 = a.val ∨ a.val + 1 = b.val then 3 else 2) = 3
            rw [ite_eq_right hab, ite_eq_left (by omega)]
          rw [hm]
          refine inv_conj_pow_mem_normalClosure (hsq b) (hsq a) ?_
          exact Subgroup.subset_normalClosure <| Or.inl <| Or.inr
            ⟨b.val + 1, ⟨by omega, by omega⟩, by
              have ha_eq : (⟨b.val + 1, by omega⟩ : Fin (n - 1)) = a := Fin.ext hadj'
              simp [ha_eq]⟩
        · have hm : CoxeterMatrix.A (n - 1) a b = 2 := by
            change (if a = b then 1 else if b.val + 1 = a.val ∨ a.val + 1 = b.val then 3 else 2) = 2
            rw [ite_eq_right hab, ite_eq_right (by omega)]
          rw [hm]
          rcases lt_or_gt_of_ne hv with hlt | hgt
          · exact Subgroup.subset_normalClosure <| Or.inr
              ⟨a.val + 1, ⟨by omega, by omega⟩, b.val + 1, ⟨by omega, by omega⟩, by simp⟩
          · refine inv_conj_pow_mem_normalClosure (hsq b) (hsq a) ?_
            exact Subgroup.subset_normalClosure <| Or.inr
              ⟨b.val + 1, ⟨by omega, by omega⟩, a.val + 1, ⟨by omega, by omega⟩, by simp⟩

/-- Standard Coxeter presentation of `Equiv.Perm (Fin n)` with generators `adjTransposition` and
relators `coxeterRelatorsA n`. -/
noncomputable def coxeterPresentationA (n : ℕ) :
    Group.Presentation (Equiv.Perm (Fin n)) (Fin (n - 1)) :=
  let e : PresentedGroup (CoxeterMatrix.A (n - 1)).relationsSet ≃* Equiv.Perm (Fin n) :=
    (TauCeti.permCoxeterSystem n).mulEquiv.symm
  have hsimple : (TauCeti.permCoxeterSystem n).simple = adjTransposition :=
    funext fun i ↦ (TauCeti.permCoxeterSystem_simple i).trans (adjTransposition_def i).symm
  let gen : Group.Generators (Equiv.Perm (Fin n)) (Fin (n - 1)) :=
    { val := adjTransposition
      closure_eq_top := hsimple ▸ (TauCeti.permCoxeterSystem n).subgroupClosure_range_simple }
  { toGenerators := gen
    rel := coxeterRelatorsA n
    lift_ker_eq_normalClosure := by
      have hlift : gen.lift =
          (e : PresentedGroup (CoxeterMatrix.A (n - 1)).relationsSet →* Equiv.Perm (Fin n)).comp
            (PresentedGroup.mk (CoxeterMatrix.A (n - 1)).relationsSet) :=
        FreeGroup.ext_hom _ _ fun i ↦ by
          change adjTransposition i = e (PresentedGroup.of i)
          exact (congrFun hsimple i).symm
      rw [hlift, MonoidHom.ker_mulEquiv_comp, normalClosure_coxeterRelatorsA]
      ext w
      exact PresentedGroup.mk_eq_one_iff }

@[simp, grind =]
theorem coxeterPresentationA_val (n : ℕ) :
    (coxeterPresentationA n).val = adjTransposition := (rfl)

@[simp, grind =]
theorem coxeterPresentationA_rel (n : ℕ) :
    (coxeterPresentationA n).rel = coxeterRelatorsA n := (rfl)

/-- Canonical isomorphism `PresentedGroup (coxeterRelatorsA n) ≃* Equiv.Perm (Fin n)` sending
`PresentedGroup.of i` to `adjTransposition i`. -/
noncomputable def coxeterPresentedEquivPerm (n : ℕ) :
    PresentedGroup (coxeterRelatorsA n) ≃* Equiv.Perm (Fin n) :=
  (coxeterPresentationA n).presentedGroupEquiv

@[simp, grind =]
theorem coxeterPresentedEquivPerm_of {n : ℕ} (i : Fin (n - 1)) :
    coxeterPresentedEquivPerm n (PresentedGroup.of i) = adjTransposition i :=
  (coxeterPresentationA n).presentedGroupEquiv_of i

@[simp, grind =]
theorem coxeterPresentedEquivPerm_mk {n : ℕ} (w : FreeGroup (Fin (n - 1))) :
    coxeterPresentedEquivPerm n (PresentedGroup.mk (coxeterRelatorsA n) w) =
      FreeGroup.lift adjTransposition w := by
  change (coxeterPresentationA n).presentedGroupEquiv
    (PresentedGroup.mk (coxeterPresentationA n).rel w) = _
  rw [Group.Presentation.presentedGroupEquiv_mk]
  have h := FreeGroup.ext_hom (coxeterPresentationA n).lift (FreeGroup.lift adjTransposition)
    fun i ↦ by rw [Group.Presentation.lift_of, coxeterPresentationA_val, FreeGroup.lift_apply_of]
  exact DFunLike.congr_fun h w

/-- Repaired type-$B_n$ Coxeter relator set on `Fin n` consisting of:
* `(Cb1)` $s_i^2$ for $i \in [0, n - 1]$ (`i < n`);
* `(Cb2)` $(s_0 s_1)^4$ (when $2 \le n$);
* `(Cb3)` $(s_i s_{i+1})^3$ for $i \in [1, n - 2]$;
* `(Cb4)` $(s_i s_j)^2$ for $i \in [0, n - 3]$ and $j \in [i + 2, n - 1]$. -/
def coxeterRelatorsB (n : ℕ) : Set (FreeGroup (Fin n)) :=
  {w | ∃ (i : ℕ) (hi : i < n), (FreeGroup.of (⟨i, hi⟩ : Fin n)) ^ 2 = w} ∪
  {w | ∃ (h : 2 ≤ n),
      (FreeGroup.of (⟨0, by omega⟩ : Fin n) * FreeGroup.of ⟨1, by omega⟩) ^ 4 = w} ∪
  {w | ∃ (i : ℕ) (hi : i ∈ Set.Icc 1 (n - 2)),
      (FreeGroup.of (⟨i, by simp [Set.mem_Icc] at hi; omega⟩ : Fin n) *
        FreeGroup.of ⟨i + 1, by simp [Set.mem_Icc] at hi; omega⟩) ^ 3 = w} ∪
  {w | ∃ (i : ℕ) (hi : i ∈ Set.Icc 0 (n - 3)) (j : ℕ) (hj : j ∈ Set.Icc (i + 2) (n - 1)),
      (FreeGroup.of (⟨i, by simp [Set.mem_Icc] at hi hj; omega⟩ : Fin n) *
        FreeGroup.of ⟨j, by simp [Set.mem_Icc] at hi hj; omega⟩) ^ 2 = w}

/-- Unfolding lemma for `coxeterRelatorsB`. -/
theorem coxeterRelatorsB_def (n : ℕ) :
    coxeterRelatorsB n =
      {w | ∃ (i : ℕ) (hi : i < n), (FreeGroup.of (⟨i, hi⟩ : Fin n)) ^ 2 = w} ∪
      {w | ∃ (h : 2 ≤ n),
          (FreeGroup.of (⟨0, by omega⟩ : Fin n) * FreeGroup.of ⟨1, by omega⟩) ^ 4 = w} ∪
      {w | ∃ (i : ℕ) (hi : i ∈ Set.Icc 1 (n - 2)),
          (FreeGroup.of (⟨i, by simp [Set.mem_Icc] at hi; omega⟩ : Fin n) *
            FreeGroup.of ⟨i + 1, by simp [Set.mem_Icc] at hi; omega⟩) ^ 3 = w} ∪
      {w | ∃ (i : ℕ) (hi : i ∈ Set.Icc 0 (n - 3)) (j : ℕ) (hj : j ∈ Set.Icc (i + 2) (n - 1)),
          (FreeGroup.of (⟨i, by simp [Set.mem_Icc] at hi hj; omega⟩ : Fin n) *
            FreeGroup.of ⟨j, by simp [Set.mem_Icc] at hi hj; omega⟩) ^ 2 = w} := (rfl)

/-- The type-$B_n$ Coxeter relator set `coxeterRelatorsB n` is finite for every `n`. -/
theorem coxeterRelatorsB_finite (n : ℕ) : (coxeterRelatorsB n).Finite := by
  refine Set.Finite.union (Set.Finite.union (Set.Finite.union ?_ ?_) ?_) ?_
  · refine (Set.finite_range fun a : Fin n ↦ (FreeGroup.of a) ^ 2).subset ?_
    rintro _ ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩
  · refine (Set.finite_range fun p : Fin n × Fin n ↦
      (FreeGroup.of p.1 * FreeGroup.of p.2) ^ 4).subset ?_
    rintro _ ⟨h, rfl⟩; exact ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), rfl⟩
  · refine (Set.finite_range fun p : Fin n × Fin n ↦
      (FreeGroup.of p.1 * FreeGroup.of p.2) ^ 3).subset ?_
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨(⟨i, by simp [Set.mem_Icc] at hi; omega⟩,
      ⟨i + 1, by simp [Set.mem_Icc] at hi; omega⟩), rfl⟩
  · refine (Set.finite_range fun p : Fin n × Fin n ↦
      (FreeGroup.of p.1 * FreeGroup.of p.2) ^ 2).subset ?_
    rintro _ ⟨i, hi, j, hj, rfl⟩
    exact ⟨(⟨i, by simp [Set.mem_Icc] at hi hj; omega⟩,
      ⟨j, by simp [Set.mem_Icc] at hi hj; omega⟩), rfl⟩

private lemma coxeterMatrixB_reindex_revPerm_apply {n : ℕ} (a b : Fin n) :
    (CoxeterMatrix.B n).reindex Fin.revPerm a b =
      if a = b then 1
      else if (a.val = 0 ∧ b.val = 1) ∨ (b.val = 0 ∧ a.val = 1) then 4
      else if a.val + 1 = b.val ∨ b.val + 1 = a.val then 3 else 2 := by
  have ha := a.isLt
  have hb := b.isLt
  simp only [CoxeterMatrix.reindex_apply, Fin.revPerm_symm, Fin.revPerm_apply,
    CoxeterMatrix.B, Matrix.of_apply, Fin.ext_iff, Fin.val_rev]
  split_ifs <;> omega

/-- The normal closure of `coxeterRelatorsB n` equals the normal closure of
`((CoxeterMatrix.B n).reindex Fin.revPerm).relationsSet`. -/
theorem normalClosure_coxeterRelatorsB (n : ℕ) :
    Subgroup.normalClosure (coxeterRelatorsB n) =
      Subgroup.normalClosure ((CoxeterMatrix.B n).reindex Fin.revPerm).relationsSet := by
  let M := (CoxeterMatrix.B n).reindex Fin.revPerm
  have hsq : ∀ a : Fin n,
      (FreeGroup.of a) ^ 2 ∈ Subgroup.normalClosure (coxeterRelatorsB n) := fun a ↦
    Subgroup.subset_normalClosure <| Or.inl <| Or.inl <| Or.inl ⟨a.val, a.isLt, rfl⟩
  refine le_antisymm (Subgroup.normalClosure_le_normal ?_) (Subgroup.normalClosure_le_normal ?_)
  · rintro w (((⟨i, hi, rfl⟩ | ⟨h2, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, j, hj, rfl⟩)
    · let a : Fin n := ⟨i, hi⟩
      have hmem : (FreeGroup.of a * FreeGroup.of a) ^ M a a ∈ M.relationsSet := ⟨(a, a), rfl⟩
      simpa [sq] using Subgroup.subset_normalClosure hmem
    · have hm : M ⟨0, by omega⟩ ⟨1, by omega⟩ = 4 := by
        change (CoxeterMatrix.B n).reindex Fin.revPerm ⟨0, by omega⟩ ⟨1, by omega⟩ = 4
        rw [coxeterMatrixB_reindex_revPerm_apply]
        simp
      have hmem : (FreeGroup.of (⟨0, by omega⟩ : Fin n) * FreeGroup.of ⟨1, by omega⟩) ^
          M ⟨0, by omega⟩ ⟨1, by omega⟩ ∈ M.relationsSet := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), rfl⟩
      rw [hm] at hmem; exact Subgroup.subset_normalClosure hmem
    · simp only [Set.mem_Icc] at hi
      have hm : M ⟨i, by omega⟩ ⟨i + 1, by omega⟩ = 3 := by
        change (CoxeterMatrix.B n).reindex Fin.revPerm ⟨i, by omega⟩ ⟨i + 1, by omega⟩ = 3
        rw [coxeterMatrixB_reindex_revPerm_apply]
        simp only [Fin.ext_iff]
        split_ifs <;> grind
      have hmem : (FreeGroup.of (⟨i, by omega⟩ : Fin n) * FreeGroup.of ⟨i + 1, by omega⟩) ^
          M ⟨i, by omega⟩ ⟨i + 1, by omega⟩ ∈ M.relationsSet :=
        ⟨(⟨i, by omega⟩, ⟨i + 1, by omega⟩), rfl⟩
      rw [hm] at hmem; exact Subgroup.subset_normalClosure hmem
    · simp only [Set.mem_Icc] at hi hj
      have hm : M ⟨i, by omega⟩ ⟨j, by omega⟩ = 2 := by
        change (CoxeterMatrix.B n).reindex Fin.revPerm ⟨i, by omega⟩ ⟨j, by omega⟩ = 2
        rw [coxeterMatrixB_reindex_revPerm_apply]
        simp only [Fin.ext_iff]
        split_ifs <;> grind
      have hmem : (FreeGroup.of (⟨i, by omega⟩ : Fin n) * FreeGroup.of ⟨j, by omega⟩) ^
          M ⟨i, by omega⟩ ⟨j, by omega⟩ ∈ M.relationsSet :=
        ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), rfl⟩
      rw [hm] at hmem; exact Subgroup.subset_normalClosure hmem
  · rintro _ ⟨⟨a, b⟩, rfl⟩
    change (FreeGroup.of a * FreeGroup.of b) ^
      ((CoxeterMatrix.B n).reindex Fin.revPerm a b) ∈ _
    have ha := a.isLt
    have hb := b.isLt
    rw [coxeterMatrixB_reindex_revPerm_apply]
    by_cases hab : a = b
    · subst hab; simpa [sq] using hsq a
    rw [ite_eq_right hab]
    have hv : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
    by_cases h01 : (a.val = 0 ∧ b.val = 1) ∨ (b.val = 0 ∧ a.val = 1)
    · rw [ite_eq_left h01]
      rcases h01 with ⟨ha0, hb1⟩ | ⟨hb0, ha1⟩
      · exact Subgroup.subset_normalClosure <| Or.inl <| Or.inl <| Or.inr
          ⟨by omega, by
            have ha' : (⟨0, by omega⟩ : Fin n) = a := Fin.ext ha0.symm
            have hb' : (⟨1, by omega⟩ : Fin n) = b := Fin.ext hb1.symm
            rw [ha', hb']⟩
      · refine inv_conj_pow_mem_normalClosure (hsq b) (hsq a) ?_
        exact Subgroup.subset_normalClosure <| Or.inl <| Or.inl <| Or.inr
          ⟨by omega, by
            have hb' : (⟨0, by omega⟩ : Fin n) = b := Fin.ext hb0.symm
            have ha' : (⟨1, by omega⟩ : Fin n) = a := Fin.ext ha1.symm
            rw [hb', ha']⟩
    · rw [ite_eq_right h01]
      by_cases hadj : a.val + 1 = b.val ∨ b.val + 1 = a.val
      · rw [ite_eq_left hadj]
        rcases hadj with hab1 | hba1
        · have ha_pos : 1 ≤ a.val := by omega
          exact Subgroup.subset_normalClosure <| Or.inl <| Or.inr
            ⟨a.val, ⟨ha_pos, by omega⟩, by
              have hb' : (⟨a.val + 1, by omega⟩ : Fin n) = b := Fin.ext hab1
              simp [hb']⟩
        · have hb_pos : 1 ≤ b.val := by omega
          refine inv_conj_pow_mem_normalClosure (hsq b) (hsq a) ?_
          exact Subgroup.subset_normalClosure <| Or.inl <| Or.inr
            ⟨b.val, ⟨hb_pos, by omega⟩, by
              have ha' : (⟨b.val + 1, by omega⟩ : Fin n) = a := Fin.ext hba1
              simp [ha']⟩
      · rw [ite_eq_right hadj]
        rcases lt_or_gt_of_ne hv with hlt | hgt
        · exact Subgroup.subset_normalClosure <| Or.inr
            ⟨a.val, ⟨by omega, by omega⟩, b.val, ⟨by omega, by omega⟩, by simp⟩
        · refine inv_conj_pow_mem_normalClosure (hsq b) (hsq a) ?_
          exact Subgroup.subset_normalClosure <| Or.inr
            ⟨b.val, ⟨by omega, by omega⟩, a.val, ⟨by omega, by omega⟩, by simp⟩

/-- Standard Coxeter presentation of `SignedPerm n` with generators `coxeterGenB` and relators
`coxeterRelatorsB n`. -/
noncomputable def coxeterPresentationB (n : ℕ) : Group.Presentation (SignedPerm n) (Fin n) :=
  let e : PresentedGroup ((CoxeterMatrix.B n).reindex Fin.revPerm).relationsSet ≃* SignedPerm n :=
    (SignedPerm.coxeterSystemRev n).mulEquiv.symm
  have hsimple : (SignedPerm.coxeterSystemRev n).simple = coxeterGenB :=
    funext fun i ↦ (SignedPerm.coxeterSystemRev_simple i).trans (coxeterGenB_def i).symm
  let gen : Group.Generators (SignedPerm n) (Fin n) :=
    { val := coxeterGenB
      closure_eq_top := hsimple ▸ (SignedPerm.coxeterSystemRev n).subgroupClosure_range_simple }
  { toGenerators := gen
    rel := coxeterRelatorsB n
    lift_ker_eq_normalClosure := by
      have hlift : gen.lift =
          (e : PresentedGroup ((CoxeterMatrix.B n).reindex Fin.revPerm).relationsSet →*
            SignedPerm n).comp
            (PresentedGroup.mk ((CoxeterMatrix.B n).reindex Fin.revPerm).relationsSet) :=
        FreeGroup.ext_hom _ _ fun i ↦ by
          rw [Group.Generators.lift, FreeGroup.lift_apply_of, MonoidHom.comp_apply]
          exact (congrFun hsimple i).symm
      rw [hlift, MonoidHom.ker_mulEquiv_comp, normalClosure_coxeterRelatorsB]
      ext w
      exact PresentedGroup.mk_eq_one_iff }

@[simp, grind =]
theorem coxeterPresentationB_val (n : ℕ) :
    (coxeterPresentationB n).val = coxeterGenB := (rfl)

@[simp, grind =]
theorem coxeterPresentationB_rel (n : ℕ) :
    (coxeterPresentationB n).rel = coxeterRelatorsB n := (rfl)

/-- Canonical isomorphism `PresentedGroup (coxeterRelatorsB n) ≃* SignedPerm n` sending
`PresentedGroup.of i` to `coxeterGenB i`. -/
noncomputable def coxeterPresentedEquivSignedPerm (n : ℕ) :
    PresentedGroup (coxeterRelatorsB n) ≃* SignedPerm n :=
  (coxeterPresentationB n).presentedGroupEquiv

@[simp, grind =]
theorem coxeterPresentedEquivSignedPerm_of {n : ℕ} (i : Fin n) :
    coxeterPresentedEquivSignedPerm n (PresentedGroup.of i) = coxeterGenB i :=
  (coxeterPresentationB n).presentedGroupEquiv_of i

@[simp, grind =]
theorem coxeterPresentedEquivSignedPerm_mk {n : ℕ} (w : FreeGroup (Fin n)) :
    coxeterPresentedEquivSignedPerm n (PresentedGroup.mk (coxeterRelatorsB n) w) =
      FreeGroup.lift coxeterGenB w := by
  change (coxeterPresentationB n).presentedGroupEquiv
    (PresentedGroup.mk (coxeterPresentationB n).rel w) = _
  rw [Group.Presentation.presentedGroupEquiv_mk]
  have h := FreeGroup.ext_hom (coxeterPresentationB n).lift (FreeGroup.lift coxeterGenB)
    fun i ↦ by rw [Group.Presentation.lift_of, coxeterPresentationB_val, FreeGroup.lift_apply_of]
  exact DFunLike.congr_fun h w

/-- The literal un-squared `(Cb1)` relator set on `Fin n` where `(Cb1)` contains the bare generator
words `FreeGroup.of i` ($s_i$) rather than `(FreeGroup.of i) ^ 2` ($s_i^2$). -/
def coxeterRelatorsBLiteral (n : ℕ) : Set (FreeGroup (Fin n)) :=
  {w | ∃ (i : ℕ) (hi : i < n), FreeGroup.of (⟨i, hi⟩ : Fin n) = w} ∪
  {w | ∃ (h : 2 ≤ n),
      (FreeGroup.of (⟨0, by omega⟩ : Fin n) * FreeGroup.of ⟨1, by omega⟩) ^ 4 = w} ∪
  {w | ∃ (i : ℕ) (hi : i ∈ Set.Icc 1 (n - 2)),
      (FreeGroup.of (⟨i, by simp [Set.mem_Icc] at hi; omega⟩ : Fin n) *
        FreeGroup.of ⟨i + 1, by simp [Set.mem_Icc] at hi; omega⟩) ^ 3 = w} ∪
  {w | ∃ (i : ℕ) (hi : i ∈ Set.Icc 0 (n - 3)) (j : ℕ) (hj : j ∈ Set.Icc (i + 2) (n - 1)),
      (FreeGroup.of (⟨i, by simp [Set.mem_Icc] at hi hj; omega⟩ : Fin n) *
        FreeGroup.of ⟨j, by simp [Set.mem_Icc] at hi hj; omega⟩) ^ 2 = w}

/-- Taking bare generators $s_i$ in `(Cb1)` collapses `PresentedGroup (coxeterRelatorsBLiteral n)`
to a trivial group for every `n`. -/
theorem subsingleton_presentedGroup_coxeterRelatorsBLiteral (n : ℕ) :
    Subsingleton (PresentedGroup (coxeterRelatorsBLiteral n)) := by
  have hof : ∀ i : Fin n,
      (PresentedGroup.of i : PresentedGroup (coxeterRelatorsBLiteral n)) = 1 := fun i ↦
    PresentedGroup.one_of_mem <| Or.inl <| Or.inl <| Or.inl ⟨i.val, i.isLt, rfl⟩
  have hhom : MonoidHom.id (PresentedGroup (coxeterRelatorsBLiteral n)) = 1 :=
    PresentedGroup.ext fun i ↦ by simp [hof i]
  have h1 : ∀ x : PresentedGroup (coxeterRelatorsBLiteral n), x = 1 :=
    fun x ↦ DFunLike.congr_fun hhom x
  exact ⟨fun x y ↦ (h1 x).trans (h1 y).symm⟩

/-- Under the standing assumption `3 < n` (and indeed whenever `1 ≤ n`), the group presented by the
literal un-squared `(Cb1)` relator set cannot be isomorphic to `SignedPerm n`. -/
theorem isEmpty_coxeterRelatorsBLiteral_mulEquiv_signedPerm {n : ℕ} (hn : 3 < n) :
    IsEmpty (PresentedGroup (coxeterRelatorsBLiteral n) ≃* SignedPerm n) := by
  refine ⟨fun e ↦ ?_⟩
  have hsub := subsingleton_presentedGroup_coxeterRelatorsBLiteral n
  have hcard1 : Fintype.card (SignedPerm n) ≤ 1 := by
    have : Subsingleton (SignedPerm n) := e.symm.toEquiv.subsingleton
    exact Fintype.card_le_one_iff_subsingleton.mpr this
  rw [SignedPerm.card_eq] at hcard1
  have hpow : 2 ^ 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
  have hfac : 1 ≤ n.factorial := Nat.factorial_pos n
  have hge : 16 ≤ 2 ^ n * n.factorial := by
    calc 16 = 2 ^ 4 * 1 := by norm_num
      _ ≤ 2 ^ n * n.factorial := Nat.mul_le_mul hpow hfac
  omega

/-- The explicit type-$D_n$ Coxeter relator set on `Fin n` (where `0` denotes $s_0'$ and
`i ∈ [1, n - 1]` denotes $s_i$), consisting of:
* `(Cd1)` $s_i^2$ for $i \in [1, n - 1]$;
* `(Cd2)` $(s_0')^2$;
* `(Cd3)` $(s_0' s_2)^3$;
* `(Cd4)` $(s_i s_{i+1})^3$ for $i \in [1, n - 2]$;
* `(Cd5)` $(s_0' s_i)^2$ for $i \in \{1\} \cup [3, n - 1]$;
* `(Cd6)` $(s_i s_j)^2$ for $i \in [1, n - 1]$ and $j \in [i + 2, n - 1]$. -/
def coxeterRelatorsD (n : ℕ) : Set (FreeGroup (Fin n)) :=
  {w | ∃ (i : ℕ) (hi : i ∈ Set.Icc 1 (n - 1)),
      (FreeGroup.of (⟨i, by simp [Set.mem_Icc] at hi; omega⟩ : Fin n)) ^ 2 = w} ∪
  {w | ∃ (h : 1 ≤ n), (FreeGroup.of (⟨0, h⟩ : Fin n)) ^ 2 = w} ∪
  {w | ∃ (h : 3 ≤ n),
      (FreeGroup.of (⟨0, by omega⟩ : Fin n) * FreeGroup.of ⟨2, by omega⟩) ^ 3 = w} ∪
  {w | ∃ (i : ℕ) (hi : i ∈ Set.Icc 1 (n - 2)),
      (FreeGroup.of (⟨i, by simp [Set.mem_Icc] at hi; omega⟩ : Fin n) *
        FreeGroup.of ⟨i + 1, by simp [Set.mem_Icc] at hi; omega⟩) ^ 3 = w} ∪
  {w | ∃ (i : ℕ) (hi : (i = 1 ∧ 2 ≤ n) ∨ i ∈ Set.Icc 3 (n - 1)),
      (FreeGroup.of (⟨0, by simp [Set.mem_Icc] at hi; omega⟩ : Fin n) *
        FreeGroup.of ⟨i, by simp [Set.mem_Icc] at hi; omega⟩) ^ 2 = w} ∪
  {w | ∃ (i : ℕ) (hi : i ∈ Set.Icc 1 (n - 1)) (j : ℕ) (hj : j ∈ Set.Icc (i + 2) (n - 1)),
      (FreeGroup.of (⟨i, by simp [Set.mem_Icc] at hi; omega⟩ : Fin n) *
        FreeGroup.of ⟨j, by simp [Set.mem_Icc] at hi hj; omega⟩) ^ 2 = w}

/-- Unfolding lemma for `coxeterRelatorsD`. -/
theorem coxeterRelatorsD_def (n : ℕ) :
    coxeterRelatorsD n =
      {w | ∃ (i : ℕ) (hi : i ∈ Set.Icc 1 (n - 1)),
          (FreeGroup.of (⟨i, by simp [Set.mem_Icc] at hi; omega⟩ : Fin n)) ^ 2 = w} ∪
      {w | ∃ (h : 1 ≤ n), (FreeGroup.of (⟨0, h⟩ : Fin n)) ^ 2 = w} ∪
      {w | ∃ (h : 3 ≤ n),
          (FreeGroup.of (⟨0, by omega⟩ : Fin n) * FreeGroup.of ⟨2, by omega⟩) ^ 3 = w} ∪
      {w | ∃ (i : ℕ) (hi : i ∈ Set.Icc 1 (n - 2)),
          (FreeGroup.of (⟨i, by simp [Set.mem_Icc] at hi; omega⟩ : Fin n) *
            FreeGroup.of ⟨i + 1, by simp [Set.mem_Icc] at hi; omega⟩) ^ 3 = w} ∪
      {w | ∃ (i : ℕ) (hi : (i = 1 ∧ 2 ≤ n) ∨ i ∈ Set.Icc 3 (n - 1)),
          (FreeGroup.of (⟨0, by simp [Set.mem_Icc] at hi; omega⟩ : Fin n) *
            FreeGroup.of ⟨i, by simp [Set.mem_Icc] at hi; omega⟩) ^ 2 = w} ∪
      {w | ∃ (i : ℕ) (hi : i ∈ Set.Icc 1 (n - 1)) (j : ℕ) (hj : j ∈ Set.Icc (i + 2) (n - 1)),
          (FreeGroup.of (⟨i, by simp [Set.mem_Icc] at hi; omega⟩ : Fin n) *
            FreeGroup.of ⟨j, by simp [Set.mem_Icc] at hi hj; omega⟩) ^ 2 = w} := (rfl)

/-- The type-$D_n$ Coxeter relator set `coxeterRelatorsD n` is finite for every `n`. -/
theorem coxeterRelatorsD_finite (n : ℕ) : (coxeterRelatorsD n).Finite := by
  refine Set.Finite.union (Set.Finite.union (Set.Finite.union
    (Set.Finite.union (Set.Finite.union ?_ ?_) ?_) ?_) ?_) ?_
  · refine (Set.finite_range fun a : Fin n ↦ (FreeGroup.of a) ^ 2).subset ?_
    rintro _ ⟨i, hi, rfl⟩; exact ⟨⟨i, by simp [Set.mem_Icc] at hi; omega⟩, rfl⟩
  · refine (Set.finite_range fun a : Fin n ↦ (FreeGroup.of a) ^ 2).subset ?_
    rintro _ ⟨h, rfl⟩; exact ⟨⟨0, h⟩, rfl⟩
  · refine (Set.finite_range fun p : Fin n × Fin n ↦
      (FreeGroup.of p.1 * FreeGroup.of p.2) ^ 3).subset ?_
    rintro _ ⟨h, rfl⟩; exact ⟨(⟨0, by omega⟩, ⟨2, by omega⟩), rfl⟩
  · refine (Set.finite_range fun p : Fin n × Fin n ↦
      (FreeGroup.of p.1 * FreeGroup.of p.2) ^ 3).subset ?_
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨(⟨i, by simp [Set.mem_Icc] at hi; omega⟩,
      ⟨i + 1, by simp [Set.mem_Icc] at hi; omega⟩), rfl⟩
  · refine (Set.finite_range fun p : Fin n × Fin n ↦
      (FreeGroup.of p.1 * FreeGroup.of p.2) ^ 2).subset ?_
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨(⟨0, by simp [Set.mem_Icc] at hi; omega⟩,
      ⟨i, by simp [Set.mem_Icc] at hi; omega⟩), rfl⟩
  · refine (Set.finite_range fun p : Fin n × Fin n ↦
      (FreeGroup.of p.1 * FreeGroup.of p.2) ^ 2).subset ?_
    rintro _ ⟨i, hi, j, hj, rfl⟩
    exact ⟨(⟨i, by simp [Set.mem_Icc] at hi; omega⟩,
      ⟨j, by simp [Set.mem_Icc] at hi hj; omega⟩), rfl⟩

/-- Reversed-index type-$D_n$ Coxeter matrix on `Fin n`, obtained by reindexing
`(TauCeti.DynkinType.D n).coxeterMatrix` along `Fin.revPerm`. -/
def coxeterMatrixDRev (n : ℕ) : CoxeterMatrix (Fin n) :=
  (TauCeti.DynkinType.D n).coxeterMatrix.reindex
    ((finCongr (TauCeti.DynkinType.rank_D n)).trans Fin.revPerm)

private lemma coxeterMatrixDRev_apply {n : ℕ} (hn : 3 ≤ n) (a b : Fin n) :
    coxeterMatrixDRev n a b =
      if a = b then 1
      else if (a.val = 0 ∧ b.val = 2) ∨ (b.val = 0 ∧ a.val = 2) then 3
      else if (1 ≤ a.val ∧ a.val + 1 = b.val) ∨ (1 ≤ b.val ∧ b.val + 1 = a.val) then 3
      else 2 := by
  have ha := a.isLt
  have hb := b.isLt
  by_cases hab : a = b
  · subst hab; simp
  rw [ite_eq_right hab]
  have hrev_ne : (a.rev : Fin (TauCeti.DynkinType.D n).rank) ≠ b.rev :=
    fun h ↦ hab (Fin.rev_injective h)
  have hd := TauCeti.DynkinType.coxeterMatrix_D_apply n hrev_ne
  have heq : coxeterMatrixDRev n a b =
      (TauCeti.DynkinType.D n).coxeterMatrix (a.rev : Fin (TauCeti.DynkinType.D n).rank) b.rev :=
    rfl
  rw [heq, hd]
  change (if CartanMatrix.D n a.rev b.rev = 0 then 2 else 3) = _
  simp only [CartanMatrix.D, Matrix.of_apply, Fin.ext_iff, Fin.val_rev]
  split_ifs <;> grind

/-- For `3 ≤ n` (in particular for `3 < n`), the normal closure of `coxeterRelatorsD n` equals the
normal closure of `(coxeterMatrixDRev n).relationsSet` (which is definitionally
`(((TauCeti.DynkinType.D n).coxeterMatrix).reindex Fin.revPerm).relationsSet`). -/
theorem normalClosure_coxeterRelatorsD {n : ℕ} (hn : 3 ≤ n) :
    Subgroup.normalClosure (coxeterRelatorsD n) =
      Subgroup.normalClosure (coxeterMatrixDRev n).relationsSet := by
  let M : CoxeterMatrix (Fin n) := coxeterMatrixDRev n
  have hsq : ∀ a : Fin n,
      (FreeGroup.of a) ^ 2 ∈ Subgroup.normalClosure (coxeterRelatorsD n) := fun a ↦ by
    rcases Nat.eq_zero_or_pos a.val with ha0 | hapos
    · refine Subgroup.subset_normalClosure <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr
        ⟨by omega, ?_⟩
      have ha' : (⟨0, by omega⟩ : Fin n) = a := Fin.ext ha0.symm
      rw [ha']
    · exact Subgroup.subset_normalClosure <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl
        ⟨a.val, ⟨hapos, by have := a.isLt; omega⟩, rfl⟩
  refine le_antisymm (Subgroup.normalClosure_le_normal ?_) (Subgroup.normalClosure_le_normal ?_)
  · rintro w (((((⟨i, hi, rfl⟩ | ⟨h1, rfl⟩) | ⟨h3, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) |
        ⟨i, hi, j, hj, rfl⟩)
    · let a : Fin n := ⟨i, by simp [Set.mem_Icc] at hi; omega⟩
      have hmem : (FreeGroup.of a * FreeGroup.of a) ^ M a a ∈ M.relationsSet := ⟨(a, a), rfl⟩
      simpa [sq] using Subgroup.subset_normalClosure hmem
    · let a : Fin n := ⟨0, h1⟩
      have hmem : (FreeGroup.of a * FreeGroup.of a) ^ M a a ∈ M.relationsSet := ⟨(a, a), rfl⟩
      simpa [sq] using Subgroup.subset_normalClosure hmem
    · have hm : M ⟨0, by omega⟩ ⟨2, by omega⟩ = 3 := by
        change coxeterMatrixDRev n ⟨0, by omega⟩ ⟨2, by omega⟩ = 3
        rw [coxeterMatrixDRev_apply hn]; simp
      have hmem : (FreeGroup.of (⟨0, by omega⟩ : Fin n) * FreeGroup.of ⟨2, by omega⟩) ^
          M ⟨0, by omega⟩ ⟨2, by omega⟩ ∈ M.relationsSet :=
        ⟨(⟨0, by omega⟩, ⟨2, by omega⟩), rfl⟩
      rw [hm] at hmem; exact Subgroup.subset_normalClosure hmem
    · simp only [Set.mem_Icc] at hi
      have hm : M ⟨i, by omega⟩ ⟨i + 1, by omega⟩ = 3 := by
        change coxeterMatrixDRev n ⟨i, by omega⟩ ⟨i + 1, by omega⟩ = 3
        rw [coxeterMatrixDRev_apply hn]
        simp only [Fin.ext_iff]; split_ifs <;> grind
      have hmem : (FreeGroup.of (⟨i, by omega⟩ : Fin n) * FreeGroup.of ⟨i + 1, by omega⟩) ^
          M ⟨i, by omega⟩ ⟨i + 1, by omega⟩ ∈ M.relationsSet :=
        ⟨(⟨i, by omega⟩, ⟨i + 1, by omega⟩), rfl⟩
      rw [hm] at hmem; exact Subgroup.subset_normalClosure hmem
    · simp only [Set.mem_Icc] at hi
      have hm : M ⟨0, by omega⟩ ⟨i, by omega⟩ = 2 := by
        change coxeterMatrixDRev n ⟨0, by omega⟩ ⟨i, by omega⟩ = 2
        rw [coxeterMatrixDRev_apply hn]
        simp only [Fin.ext_iff]; split_ifs <;> grind
      have hmem : (FreeGroup.of (⟨0, by omega⟩ : Fin n) * FreeGroup.of ⟨i, by omega⟩) ^
          M ⟨0, by omega⟩ ⟨i, by omega⟩ ∈ M.relationsSet :=
        ⟨(⟨0, by omega⟩, ⟨i, by omega⟩), rfl⟩
      rw [hm] at hmem; exact Subgroup.subset_normalClosure hmem
    · simp only [Set.mem_Icc] at hi hj
      have hm : M ⟨i, by omega⟩ ⟨j, by omega⟩ = 2 := by
        change coxeterMatrixDRev n ⟨i, by omega⟩ ⟨j, by omega⟩ = 2
        rw [coxeterMatrixDRev_apply hn]
        simp only [Fin.ext_iff]; split_ifs <;> grind
      have hmem : (FreeGroup.of (⟨i, by omega⟩ : Fin n) * FreeGroup.of ⟨j, by omega⟩) ^
          M ⟨i, by omega⟩ ⟨j, by omega⟩ ∈ M.relationsSet :=
        ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), rfl⟩
      rw [hm] at hmem; exact Subgroup.subset_normalClosure hmem
  · rintro _ ⟨⟨a, b⟩, rfl⟩
    change (FreeGroup.of a * FreeGroup.of b) ^ coxeterMatrixDRev n a b ∈ _
    have ha := a.isLt
    have hb := b.isLt
    rw [coxeterMatrixDRev_apply hn]
    by_cases hab : a = b
    · subst hab; simpa [sq] using hsq a
    rw [ite_eq_right hab]
    have hv : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
    by_cases h02 : (a.val = 0 ∧ b.val = 2) ∨ (b.val = 0 ∧ a.val = 2)
    · rw [ite_eq_left h02]
      rcases h02 with ⟨ha0, hb2⟩ | ⟨hb0, ha2⟩
      · exact Subgroup.subset_normalClosure <| Or.inl <| Or.inl <| Or.inl <| Or.inr
          ⟨hn, by
            have ha' : (⟨0, by omega⟩ : Fin n) = a := Fin.ext ha0.symm
            have hb' : (⟨2, by omega⟩ : Fin n) = b := Fin.ext hb2.symm
            rw [ha', hb']⟩
      · refine inv_conj_pow_mem_normalClosure (hsq b) (hsq a) ?_
        exact Subgroup.subset_normalClosure <| Or.inl <| Or.inl <| Or.inl <| Or.inr
          ⟨hn, by
            have hb' : (⟨0, by omega⟩ : Fin n) = b := Fin.ext hb0.symm
            have ha' : (⟨2, by omega⟩ : Fin n) = a := Fin.ext ha2.symm
            rw [hb', ha']⟩
    · rw [ite_eq_right h02]
      by_cases hadj : (1 ≤ a.val ∧ a.val + 1 = b.val) ∨ (1 ≤ b.val ∧ b.val + 1 = a.val)
      · rw [ite_eq_left hadj]
        rcases hadj with ⟨ha1, hab1⟩ | ⟨hb1, hba1⟩
        · exact Subgroup.subset_normalClosure <| Or.inl <| Or.inl <| Or.inr
            ⟨a.val, ⟨ha1, by omega⟩, by
              have hb' : (⟨a.val + 1, by omega⟩ : Fin n) = b := Fin.ext hab1
              simp [hb']⟩
        · refine inv_conj_pow_mem_normalClosure (hsq b) (hsq a) ?_
          exact Subgroup.subset_normalClosure <| Or.inl <| Or.inl <| Or.inr
            ⟨b.val, ⟨hb1, by omega⟩, by
              have ha' : (⟨b.val + 1, by omega⟩ : Fin n) = a := Fin.ext hba1
              simp [ha']⟩
      · rw [ite_eq_right hadj]
        rcases lt_or_gt_of_ne hv with hlt | hgt
        · rcases Nat.eq_zero_or_pos a.val with ha0 | hapos
          · have hb_ne2 : b.val ≠ 2 := fun hb2 ↦ h02 (Or.inl ⟨ha0, hb2⟩)
            have hbi : (b.val = 1 ∧ 2 ≤ n) ∨ b.val ∈ Set.Icc 3 (n - 1) := by
              rcases (by omega : b.val = 1 ∨ 3 ≤ b.val) with hb1 | hb3
              · exact Or.inl ⟨hb1, by omega⟩
              · exact Or.inr ⟨hb3, by omega⟩
            exact Subgroup.subset_normalClosure <| Or.inl <| Or.inr
              ⟨b.val, hbi, by
                have ha' : (⟨0, by omega⟩ : Fin n) = a := Fin.ext ha0.symm
                rw [ha']⟩
          · exact Subgroup.subset_normalClosure <| Or.inr
              ⟨a.val, ⟨hapos, by omega⟩, b.val, ⟨by omega, by omega⟩, by simp⟩
        · refine inv_conj_pow_mem_normalClosure (hsq b) (hsq a) ?_
          rcases Nat.eq_zero_or_pos b.val with hb0 | hbpos
          · have ha_ne2 : a.val ≠ 2 := fun ha2 ↦ h02 (Or.inr ⟨hb0, ha2⟩)
            have hai : (a.val = 1 ∧ 2 ≤ n) ∨ a.val ∈ Set.Icc 3 (n - 1) := by
              rcases (by omega : a.val = 1 ∨ 3 ≤ a.val) with ha1 | ha3
              · exact Or.inl ⟨ha1, by omega⟩
              · exact Or.inr ⟨ha3, by omega⟩
            exact Subgroup.subset_normalClosure <| Or.inl <| Or.inr
              ⟨a.val, hai, by
                have hb' : (⟨0, by omega⟩ : Fin n) = b := Fin.ext hb0.symm
                rw [hb']⟩
          · exact Subgroup.subset_normalClosure <| Or.inr
              ⟨b.val, ⟨hbpos, by omega⟩, a.val, ⟨by omega, by omega⟩, by simp⟩

/-! ### Section 3: Prefix-Reversal Relator Sets for Types $A$, $B$, and $D$ -/

/-- Free-group generator word for the unsigned prefix reversal $r_k$ ($k \in [2, n]$) in
`FreeGroup (Fin (n - 1))`. -/
def rWordA {n : ℕ} (k : ℕ) (hk : 2 ≤ k ∧ k ≤ n) : FreeGroup (Fin (n - 1)) :=
  FreeGroup.of ⟨k - 2, by omega⟩

@[simp, grind =]
theorem rWordA_def {n : ℕ} (k : ℕ) (hk : 2 ≤ k ∧ k ≤ n) :
    rWordA k hk = FreeGroup.of ⟨k - 2, by omega⟩ := (rfl)

/-- The prefix-reversal relator set `(R1)`–`(R6)` for $A_{n-1} = S_n$ on `Fin (n - 1)`:
* `(R1)` $r_k^2$ for $k \in [2, n]$;
* `(R2)` $(r_2 r_3)^3$ (for $3 \le n$);
* `(R3)` $(r_2 r_k)^4$ for $k \in [4, n]$;
* `(R4)` $r_\ell r_{\ell - k + 2} r_2 r_{\ell - k + 2} r_\ell r_k r_2 r_k$ for
  $\ell \in [4, n]$ and $k \in [3, \ell - 1]$;
* `(R5)` $r_k r_{k-1} r_{k+1} r_2 r_{k+1} r_k r_{k+1}$ for $k \in [3, n - 1]$;
* `(R6)` $(r_k r_{k-1})^2 r_{k+1} r_3 r_{k+1} r_{k-1} r_{k+1}$ for $k \in [3, n - 1]$. -/
def prefixReversalRelatorsA (n : ℕ) : Set (FreeGroup (Fin (n - 1))) :=
  {w | ∃ (k : ℕ) (hk : k ∈ Set.Icc 2 n),
      (rWordA k (by simp only [Set.mem_Icc] at *; omega)) ^ 2 = w} ∪
  {w | ∃ (h : 3 ≤ n),
      (rWordA 2 (by omega) * rWordA 3 (by omega)) ^ 3 = w} ∪
  {w | ∃ (k : ℕ) (hk : k ∈ Set.Icc 4 n),
      (rWordA 2 (by simp only [Set.mem_Icc] at *; omega) *
        rWordA k (by simp only [Set.mem_Icc] at *; omega)) ^ 4 = w} ∪
  {w | ∃ (ℓ : ℕ) (hℓ : ℓ ∈ Set.Icc 4 n) (k : ℕ) (hk : k ∈ Set.Icc 3 (ℓ - 1)),
      rWordA ℓ (by simp only [Set.mem_Icc] at *; omega) *
        rWordA (ℓ - k + 2) (by simp only [Set.mem_Icc] at *; omega) *
        rWordA 2 (by simp only [Set.mem_Icc] at *; omega) *
        rWordA (ℓ - k + 2) (by simp only [Set.mem_Icc] at *; omega) *
        rWordA ℓ (by simp only [Set.mem_Icc] at *; omega) *
        rWordA k (by simp only [Set.mem_Icc] at *; omega) *
        rWordA 2 (by simp only [Set.mem_Icc] at *; omega) *
        rWordA k (by simp only [Set.mem_Icc] at *; omega) = w} ∪
  {w | ∃ (k : ℕ) (hk : k ∈ Set.Icc 3 (n - 1)),
      rWordA k (by simp only [Set.mem_Icc] at *; omega) *
        rWordA (k - 1) (by simp only [Set.mem_Icc] at *; omega) *
        rWordA (k + 1) (by simp only [Set.mem_Icc] at *; omega) *
        rWordA 2 (by simp only [Set.mem_Icc] at *; omega) *
        rWordA (k + 1) (by simp only [Set.mem_Icc] at *; omega) *
        rWordA k (by simp only [Set.mem_Icc] at *; omega) *
        rWordA (k + 1) (by simp only [Set.mem_Icc] at *; omega) = w} ∪
  {w | ∃ (k : ℕ) (hk : k ∈ Set.Icc 3 (n - 1)),
      (rWordA k (by simp only [Set.mem_Icc] at *; omega) *
        rWordA (k - 1) (by simp only [Set.mem_Icc] at *; omega)) ^ 2 *
        rWordA (k + 1) (by simp only [Set.mem_Icc] at *; omega) *
        rWordA 3 (by simp only [Set.mem_Icc] at *; omega) *
        rWordA (k + 1) (by simp only [Set.mem_Icc] at *; omega) *
        rWordA (k - 1) (by simp only [Set.mem_Icc] at *; omega) *
        rWordA (k + 1) (by simp only [Set.mem_Icc] at *; omega) = w}

/-- Unfolding lemma for `prefixReversalRelatorsA`. -/
theorem prefixReversalRelatorsA_def (n : ℕ) :
    prefixReversalRelatorsA n =
      {w | ∃ (k : ℕ) (hk : k ∈ Set.Icc 2 n),
          (rWordA k (by simp only [Set.mem_Icc] at *; omega)) ^ 2 = w} ∪
      {w | ∃ (h : 3 ≤ n),
          (rWordA 2 (by omega) * rWordA 3 (by omega)) ^ 3 = w} ∪
      {w | ∃ (k : ℕ) (hk : k ∈ Set.Icc 4 n),
          (rWordA 2 (by simp only [Set.mem_Icc] at *; omega) *
            rWordA k (by simp only [Set.mem_Icc] at *; omega)) ^ 4 = w} ∪
      {w | ∃ (ℓ : ℕ) (hℓ : ℓ ∈ Set.Icc 4 n) (k : ℕ) (hk : k ∈ Set.Icc 3 (ℓ - 1)),
          rWordA ℓ (by simp only [Set.mem_Icc] at *; omega) *
            rWordA (ℓ - k + 2) (by simp only [Set.mem_Icc] at *; omega) *
            rWordA 2 (by simp only [Set.mem_Icc] at *; omega) *
            rWordA (ℓ - k + 2) (by simp only [Set.mem_Icc] at *; omega) *
            rWordA ℓ (by simp only [Set.mem_Icc] at *; omega) *
            rWordA k (by simp only [Set.mem_Icc] at *; omega) *
            rWordA 2 (by simp only [Set.mem_Icc] at *; omega) *
            rWordA k (by simp only [Set.mem_Icc] at *; omega) = w} ∪
      {w | ∃ (k : ℕ) (hk : k ∈ Set.Icc 3 (n - 1)),
          rWordA k (by simp only [Set.mem_Icc] at *; omega) *
            rWordA (k - 1) (by simp only [Set.mem_Icc] at *; omega) *
            rWordA (k + 1) (by simp only [Set.mem_Icc] at *; omega) *
            rWordA 2 (by simp only [Set.mem_Icc] at *; omega) *
            rWordA (k + 1) (by simp only [Set.mem_Icc] at *; omega) *
            rWordA k (by simp only [Set.mem_Icc] at *; omega) *
            rWordA (k + 1) (by simp only [Set.mem_Icc] at *; omega) = w} ∪
      {w | ∃ (k : ℕ) (hk : k ∈ Set.Icc 3 (n - 1)),
          (rWordA k (by simp only [Set.mem_Icc] at *; omega) *
            rWordA (k - 1) (by simp only [Set.mem_Icc] at *; omega)) ^ 2 *
            rWordA (k + 1) (by simp only [Set.mem_Icc] at *; omega) *
            rWordA 3 (by simp only [Set.mem_Icc] at *; omega) *
            rWordA (k + 1) (by simp only [Set.mem_Icc] at *; omega) *
            rWordA (k - 1) (by simp only [Set.mem_Icc] at *; omega) *
            rWordA (k + 1) (by simp only [Set.mem_Icc] at *; omega) = w} := (rfl)

/-- The prefix-reversal relator set `prefixReversalRelatorsA n` is finite for every `n`. -/
theorem prefixReversalRelatorsA_finite (n : ℕ) : (prefixReversalRelatorsA n).Finite := by
  refine Set.Finite.union (Set.Finite.union (Set.Finite.union
    (Set.Finite.union (Set.Finite.union ?_ ?_) ?_) ?_) ?_) ?_
  · refine ((Set.finite_Icc 2 n).image fun k ↦
      if hk : 2 ≤ k ∧ k ≤ n then (rWordA k hk) ^ 2 else 1).subset ?_
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨k, hk, dite_eq_left (Set.mem_Icc.mp hk)⟩
  · by_cases h : 3 ≤ n
    · refine (Set.finite_singleton
        ((rWordA 2 (by omega) * rWordA 3 (by omega)) ^ 3)).subset ?_
      rintro _ ⟨_, rfl⟩; exact rfl
    · refine Set.finite_empty.subset ?_; rintro _ ⟨h', _⟩; exact False.elim (h h')
  · refine ((Set.finite_Icc 4 n).image fun k ↦
      if hk : 4 ≤ k ∧ k ≤ n then
        (rWordA 2 (by omega) * rWordA k (by omega)) ^ 4
      else 1).subset ?_
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨k, hk, dite_eq_left (Set.mem_Icc.mp hk)⟩
  · refine (((Set.finite_Icc 4 n).prod (Set.finite_Icc 3 n)).image fun p ↦
      if hp : (4 ≤ p.1 ∧ p.1 ≤ n) ∧ (3 ≤ p.2 ∧ p.2 ≤ p.1 - 1) then
        rWordA p.1 (by omega) * rWordA (p.1 - p.2 + 2) (by omega) *
          rWordA 2 (by omega) * rWordA (p.1 - p.2 + 2) (by omega) *
          rWordA p.1 (by omega) * rWordA p.2 (by omega) *
          rWordA 2 (by omega) * rWordA p.2 (by omega)
      else 1).subset ?_
    rintro _ ⟨ℓ, hℓ, k, hk, rfl⟩
    have hℓ' := Set.mem_Icc.mp hℓ
    have hk' := Set.mem_Icc.mp hk
    exact ⟨(ℓ, k), ⟨hℓ, ⟨hk'.1, by omega⟩⟩, dite_eq_left ⟨hℓ', hk'⟩⟩
  · refine ((Set.finite_Icc 3 (n - 1)).image fun k ↦
      if hk : 3 ≤ k ∧ k ≤ n - 1 then
        rWordA k (by omega) * rWordA (k - 1) (by omega) *
          rWordA (k + 1) (by omega) * rWordA 2 (by omega) *
          rWordA (k + 1) (by omega) * rWordA k (by omega) *
          rWordA (k + 1) (by omega)
      else 1).subset ?_
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨k, hk, dite_eq_left (Set.mem_Icc.mp hk)⟩
  · refine ((Set.finite_Icc 3 (n - 1)).image fun k ↦
      if hk : 3 ≤ k ∧ k ≤ n - 1 then
        (rWordA k (by omega) * rWordA (k - 1) (by omega)) ^ 2 *
          rWordA (k + 1) (by omega) * rWordA 3 (by omega) *
          rWordA (k + 1) (by omega) * rWordA (k - 1) (by omega) *
          rWordA (k + 1) (by omega)
      else 1).subset ?_
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨k, hk, dite_eq_left (Set.mem_Icc.mp hk)⟩

/-- Free-group generator word for the signed prefix reversal $r_k$ ($k \in [1, n]$) in
`FreeGroup (Fin n)`. -/
def rWordB {n : ℕ} (k : ℕ) (hk : 1 ≤ k ∧ k ≤ n) : FreeGroup (Fin n) :=
  FreeGroup.of ⟨k - 1, by omega⟩

@[simp, grind =]
theorem rWordB_def {n : ℕ} (k : ℕ) (hk : 1 ≤ k ∧ k ≤ n) :
    rWordB k hk = FreeGroup.of ⟨k - 1, by omega⟩ := (rfl)

/-- The prefix-reversal relator set `(Rb1)`–`(Rb8)` for $B_n$ on `Fin n`:
* `(Rb1)` $r_k^2$ for $k \in [1, n]$;
* `(Rb2)` $(r_2 r_3)^6$ (for $3 \le n$);
* `(Rb3)` $(r_1 r_k)^4$ for $k \in [2, n]$;
* `(Rb4)` $(r_1 r_2 r_1 r_k)^4$ for $k \in [4, n]$;
* `(Rb5)` $(r_k r_1 r_k r_2)^2$ for $k \in [3, n]$;
* `(Rb6)` $r_k r_1 r_2 r_1 r_k r_{k+1} r_2 r_3 r_2 r_1 r_{k+1}$ for $k \in [2, n - 1]$;
* `(Rb7)` $r_{k+1} r_1 r_2 r_1 r_{k+1} r_{k-1} r_k r_{k+1} r_k$ for $k \in [2, n - 1]$;
* `(Rb8)` $r_k r_1 r_2 r_1 r_k r_\ell r_{\ell - k + 2} r_1 r_2 r_1 r_{\ell - k + 2} r_\ell$ for
  $k \in [2, n - 2]$ and $\ell \in [k + 2, n]$. -/
def prefixReversalRelatorsB (n : ℕ) : Set (FreeGroup (Fin n)) :=
  {w | ∃ (k : ℕ) (hk : k ∈ Set.Icc 1 n),
      (rWordB k (by simp only [Set.mem_Icc] at *; omega)) ^ 2 = w} ∪
  {w | ∃ (h : 3 ≤ n),
      (rWordB 2 (by omega) * rWordB 3 (by omega)) ^ 6 = w} ∪
  {w | ∃ (k : ℕ) (hk : k ∈ Set.Icc 2 n),
      (rWordB 1 (by simp only [Set.mem_Icc] at *; omega) *
        rWordB k (by simp only [Set.mem_Icc] at *; omega)) ^ 4 = w} ∪
  {w | ∃ (k : ℕ) (hk : k ∈ Set.Icc 4 n),
      (rWordB 1 (by simp only [Set.mem_Icc] at *; omega) *
        rWordB 2 (by simp only [Set.mem_Icc] at *; omega) *
        rWordB 1 (by simp only [Set.mem_Icc] at *; omega) *
        rWordB k (by simp only [Set.mem_Icc] at *; omega)) ^ 4 = w} ∪
  {w | ∃ (k : ℕ) (hk : k ∈ Set.Icc 3 n),
      (rWordB k (by simp only [Set.mem_Icc] at *; omega) *
        rWordB 1 (by simp only [Set.mem_Icc] at *; omega) *
        rWordB k (by simp only [Set.mem_Icc] at *; omega) *
        rWordB 2 (by simp only [Set.mem_Icc] at *; omega)) ^ 2 = w} ∪
  {w | ∃ (k : ℕ) (hk : k ∈ Set.Icc 2 (n - 1)),
      rWordB k (by simp only [Set.mem_Icc] at *; omega) *
        rWordB 1 (by simp only [Set.mem_Icc] at *; omega) *
        rWordB 2 (by simp only [Set.mem_Icc] at *; omega) *
        rWordB 1 (by simp only [Set.mem_Icc] at *; omega) *
        rWordB k (by simp only [Set.mem_Icc] at *; omega) *
        rWordB (k + 1) (by simp only [Set.mem_Icc] at *; omega) *
        rWordB 2 (by simp only [Set.mem_Icc] at *; omega) *
        rWordB 3 (by simp only [Set.mem_Icc] at *; omega) *
        rWordB 2 (by simp only [Set.mem_Icc] at *; omega) *
        rWordB 1 (by simp only [Set.mem_Icc] at *; omega) *
        rWordB (k + 1) (by simp only [Set.mem_Icc] at *; omega) = w} ∪
  {w | ∃ (k : ℕ) (hk : k ∈ Set.Icc 2 (n - 1)),
      rWordB (k + 1) (by simp only [Set.mem_Icc] at *; omega) *
        rWordB 1 (by simp only [Set.mem_Icc] at *; omega) *
        rWordB 2 (by simp only [Set.mem_Icc] at *; omega) *
        rWordB 1 (by simp only [Set.mem_Icc] at *; omega) *
        rWordB (k + 1) (by simp only [Set.mem_Icc] at *; omega) *
        rWordB (k - 1) (by simp only [Set.mem_Icc] at *; omega) *
        rWordB k (by simp only [Set.mem_Icc] at *; omega) *
        rWordB (k + 1) (by simp only [Set.mem_Icc] at *; omega) *
        rWordB k (by simp only [Set.mem_Icc] at *; omega) = w} ∪
  {w | ∃ (k : ℕ) (hk : k ∈ Set.Icc 2 (n - 2)) (ℓ : ℕ) (hℓ : ℓ ∈ Set.Icc (k + 2) n),
      rWordB k (by simp only [Set.mem_Icc] at *; omega) *
        rWordB 1 (by simp only [Set.mem_Icc] at *; omega) *
        rWordB 2 (by simp only [Set.mem_Icc] at *; omega) *
        rWordB 1 (by simp only [Set.mem_Icc] at *; omega) *
        rWordB k (by simp only [Set.mem_Icc] at *; omega) *
        rWordB ℓ (by simp only [Set.mem_Icc] at *; omega) *
        rWordB (ℓ - k + 2) (by simp only [Set.mem_Icc] at *; omega) *
        rWordB 1 (by simp only [Set.mem_Icc] at *; omega) *
        rWordB 2 (by simp only [Set.mem_Icc] at *; omega) *
        rWordB 1 (by simp only [Set.mem_Icc] at *; omega) *
        rWordB (ℓ - k + 2) (by simp only [Set.mem_Icc] at *; omega) *
        rWordB ℓ (by simp only [Set.mem_Icc] at *; omega) = w}

/-- Unfolding lemma for `prefixReversalRelatorsB`. -/
theorem prefixReversalRelatorsB_def (n : ℕ) :
    prefixReversalRelatorsB n =
      {w | ∃ (k : ℕ) (hk : k ∈ Set.Icc 1 n),
          (rWordB k (by simp only [Set.mem_Icc] at *; omega)) ^ 2 = w} ∪
      {w | ∃ (h : 3 ≤ n), (rWordB 2 (by omega) * rWordB 3 (by omega)) ^ 6 = w} ∪
      {w | ∃ (k : ℕ) (hk : k ∈ Set.Icc 2 n),
          (rWordB 1 (by simp only [Set.mem_Icc] at *; omega) *
            rWordB k (by simp only [Set.mem_Icc] at *; omega)) ^ 4 = w} ∪
      {w | ∃ (k : ℕ) (hk : k ∈ Set.Icc 4 n),
          (rWordB 1 (by simp only [Set.mem_Icc] at *; omega) *
            rWordB 2 (by simp only [Set.mem_Icc] at *; omega) *
            rWordB 1 (by simp only [Set.mem_Icc] at *; omega) *
            rWordB k (by simp only [Set.mem_Icc] at *; omega)) ^ 4 = w} ∪
      {w | ∃ (k : ℕ) (hk : k ∈ Set.Icc 3 n),
          (rWordB k (by simp only [Set.mem_Icc] at *; omega) *
            rWordB 1 (by simp only [Set.mem_Icc] at *; omega) *
            rWordB k (by simp only [Set.mem_Icc] at *; omega) *
            rWordB 2 (by simp only [Set.mem_Icc] at *; omega)) ^ 2 = w} ∪
      {w | ∃ (k : ℕ) (hk : k ∈ Set.Icc 2 (n - 1)),
          rWordB k (by simp only [Set.mem_Icc] at *; omega) *
            rWordB 1 (by simp only [Set.mem_Icc] at *; omega) *
            rWordB 2 (by simp only [Set.mem_Icc] at *; omega) *
            rWordB 1 (by simp only [Set.mem_Icc] at *; omega) *
            rWordB k (by simp only [Set.mem_Icc] at *; omega) *
            rWordB (k + 1) (by simp only [Set.mem_Icc] at *; omega) *
            rWordB 2 (by simp only [Set.mem_Icc] at *; omega) *
            rWordB 3 (by simp only [Set.mem_Icc] at *; omega) *
            rWordB 2 (by simp only [Set.mem_Icc] at *; omega) *
            rWordB 1 (by simp only [Set.mem_Icc] at *; omega) *
            rWordB (k + 1) (by simp only [Set.mem_Icc] at *; omega) = w} ∪
      {w | ∃ (k : ℕ) (hk : k ∈ Set.Icc 2 (n - 1)),
          rWordB (k + 1) (by simp only [Set.mem_Icc] at *; omega) *
            rWordB 1 (by simp only [Set.mem_Icc] at *; omega) *
            rWordB 2 (by simp only [Set.mem_Icc] at *; omega) *
            rWordB 1 (by simp only [Set.mem_Icc] at *; omega) *
            rWordB (k + 1) (by simp only [Set.mem_Icc] at *; omega) *
            rWordB (k - 1) (by simp only [Set.mem_Icc] at *; omega) *
            rWordB k (by simp only [Set.mem_Icc] at *; omega) *
            rWordB (k + 1) (by simp only [Set.mem_Icc] at *; omega) *
            rWordB k (by simp only [Set.mem_Icc] at *; omega) = w} ∪
      {w | ∃ (k : ℕ) (hk : k ∈ Set.Icc 2 (n - 2)) (ℓ : ℕ) (hℓ : ℓ ∈ Set.Icc (k + 2) n),
          rWordB k (by simp only [Set.mem_Icc] at *; omega) *
            rWordB 1 (by simp only [Set.mem_Icc] at *; omega) *
            rWordB 2 (by simp only [Set.mem_Icc] at *; omega) *
            rWordB 1 (by simp only [Set.mem_Icc] at *; omega) *
            rWordB k (by simp only [Set.mem_Icc] at *; omega) *
            rWordB ℓ (by simp only [Set.mem_Icc] at *; omega) *
            rWordB (ℓ - k + 2) (by simp only [Set.mem_Icc] at *; omega) *
            rWordB 1 (by simp only [Set.mem_Icc] at *; omega) *
            rWordB 2 (by simp only [Set.mem_Icc] at *; omega) *
            rWordB 1 (by simp only [Set.mem_Icc] at *; omega) *
            rWordB (ℓ - k + 2) (by simp only [Set.mem_Icc] at *; omega) *
            rWordB ℓ (by simp only [Set.mem_Icc] at *; omega) = w} := (rfl)

/-- The prefix-reversal relator set `prefixReversalRelatorsB n` is finite for every `n`. -/
theorem prefixReversalRelatorsB_finite (n : ℕ) : (prefixReversalRelatorsB n).Finite := by
  refine Set.Finite.union (Set.Finite.union (Set.Finite.union (Set.Finite.union
    (Set.Finite.union (Set.Finite.union (Set.Finite.union ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · refine ((Set.finite_Icc 1 n).image fun k ↦
      if hk : 1 ≤ k ∧ k ≤ n then (rWordB k hk) ^ 2 else 1).subset ?_
    rintro _ ⟨k, hk, rfl⟩; exact ⟨k, hk, dite_eq_left (Set.mem_Icc.mp hk)⟩
  · by_cases h : 3 ≤ n
    · refine (Set.finite_singleton
        ((rWordB 2 (by omega) * rWordB 3 (by omega)) ^ 6)).subset ?_
      rintro _ ⟨_, rfl⟩; exact rfl
    · refine Set.finite_empty.subset ?_; rintro _ ⟨h', _⟩; exact False.elim (h h')
  · refine ((Set.finite_Icc 2 n).image fun k ↦
      if hk : 2 ≤ k ∧ k ≤ n then
        (rWordB 1 (by omega) * rWordB k (by omega)) ^ 4
      else 1).subset ?_
    rintro _ ⟨k, hk, rfl⟩; exact ⟨k, hk, dite_eq_left (Set.mem_Icc.mp hk)⟩
  · refine ((Set.finite_Icc 4 n).image fun k ↦
      if hk : 4 ≤ k ∧ k ≤ n then
        (rWordB 1 (by omega) * rWordB 2 (by omega) *
          rWordB 1 (by omega) * rWordB k (by omega)) ^ 4
      else 1).subset ?_
    rintro _ ⟨k, hk, rfl⟩; exact ⟨k, hk, dite_eq_left (Set.mem_Icc.mp hk)⟩
  · refine ((Set.finite_Icc 3 n).image fun k ↦
      if hk : 3 ≤ k ∧ k ≤ n then
        (rWordB k (by omega) * rWordB 1 (by omega) *
          rWordB k (by omega) * rWordB 2 (by omega)) ^ 2
      else 1).subset ?_
    rintro _ ⟨k, hk, rfl⟩; exact ⟨k, hk, dite_eq_left (Set.mem_Icc.mp hk)⟩
  · refine ((Set.finite_Icc 2 (n - 1)).image fun k ↦
      if hk : 2 ≤ k ∧ k ≤ n - 1 then
        rWordB k (by omega) * rWordB 1 (by omega) *
          rWordB 2 (by omega) * rWordB 1 (by omega) *
          rWordB k (by omega) * rWordB (k + 1) (by omega) *
          rWordB 2 (by omega) * rWordB 3 (by omega) *
          rWordB 2 (by omega) * rWordB 1 (by omega) *
          rWordB (k + 1) (by omega)
      else 1).subset ?_
    rintro _ ⟨k, hk, rfl⟩; exact ⟨k, hk, dite_eq_left (Set.mem_Icc.mp hk)⟩
  · refine ((Set.finite_Icc 2 (n - 1)).image fun k ↦
      if hk : 2 ≤ k ∧ k ≤ n - 1 then
        rWordB (k + 1) (by omega) * rWordB 1 (by omega) *
          rWordB 2 (by omega) * rWordB 1 (by omega) *
          rWordB (k + 1) (by omega) * rWordB (k - 1) (by omega) *
          rWordB k (by omega) * rWordB (k + 1) (by omega) *
          rWordB k (by omega)
      else 1).subset ?_
    rintro _ ⟨k, hk, rfl⟩; exact ⟨k, hk, dite_eq_left (Set.mem_Icc.mp hk)⟩
  · refine (((Set.finite_Icc 2 (n - 2)).prod (Set.finite_Icc 4 n)).image fun p ↦
      if hp : (2 ≤ p.1 ∧ p.1 ≤ n - 2) ∧ (p.1 + 2 ≤ p.2 ∧ p.2 ≤ n) then
        rWordB p.1 (by omega) * rWordB 1 (by omega) *
          rWordB 2 (by omega) * rWordB 1 (by omega) *
          rWordB p.1 (by omega) * rWordB p.2 (by omega) *
          rWordB (p.2 - p.1 + 2) (by omega) * rWordB 1 (by omega) *
          rWordB 2 (by omega) * rWordB 1 (by omega) *
          rWordB (p.2 - p.1 + 2) (by omega) * rWordB p.2 (by omega)
      else 1).subset ?_
    rintro _ ⟨k, hk, ℓ, hℓ, rfl⟩
    have hk' := Set.mem_Icc.mp hk
    have hℓ' := Set.mem_Icc.mp hℓ
    exact ⟨(k, ℓ), ⟨hk, ⟨by omega, hℓ'.2⟩⟩, dite_eq_left ⟨hk', hℓ'⟩⟩

/-- Free-group generator word for $\overline{r}_2$ in `FreeGroup (GenD n)`. -/
def r2BarWordD {n : ℕ} : FreeGroup (GenD n) :=
  FreeGroup.of GenD.r2Bar

@[simp, grind =]
theorem r2BarWordD_def (n : ℕ) : r2BarWordD (n := n) = FreeGroup.of GenD.r2Bar := (rfl)

/-- Free-group generator word for the unsigned prefix reversal $r_k$ ($k \in [2, n]$) in
`FreeGroup (GenD n)`. -/
def rWordD {n : ℕ} (k : ℕ) (hk : 2 ≤ k ∧ k ≤ n) : FreeGroup (GenD n) :=
  FreeGroup.of (GenD.r ⟨k - 2, by omega⟩)

@[simp, grind =]
theorem rWordD_def {n : ℕ} (k : ℕ) (hk : 2 ≤ k ∧ k ≤ n) :
    rWordD k hk = FreeGroup.of (GenD.r ⟨k - 2, by omega⟩) := (rfl)

/-- The prefix-reversal relator set `(Rd1)`–`(Rd10)` for $D_n$ on `GenD n`:
* `(Rd1)` $\overline{r}_2^2$;
* `(Rd2)` $r_k^2$ for $k \in [2, n]$;
* `(Rd3)` $(\overline{r}_2 r_2)^2$ (for $2 \le n$);
* `(Rd4)` $(r_2 r_3)^3$ (for $3 \le n$);
* `(Rd5)` $(r_2 r_k)^4$ for $k \in [4, n]$;
* `(Rd6)` $(\overline{r}_2 r_3 r_2 r_3)^3$ (for $3 \le n$);
* `(Rd7)` $(\overline{r}_2 r_k r_2 r_k)^2$ for $k \in [4, n]$;
* `(Rd8)` $r_k r_{k-1} r_{k+1} r_2 r_{k+1} r_k r_{k+1}$ for $k \in [3, n - 1]$;
* `(Rd9)` $(r_k r_{k-1})^2 r_{k+1} r_3 r_{k+1} r_{k-1} r_{k+1}$ for $k \in [3, n - 1]$;
* `(Rd10)` $r_\ell r_{\ell - k + 2} r_2 r_{\ell - k + 2} r_\ell r_k r_2 r_k$ for
  $\ell \in [4, n]$ and $k \in [3, \ell - 2]$. -/
def prefixReversalRelatorsD (n : ℕ) : Set (FreeGroup (GenD n)) :=
  {(r2BarWordD (n := n)) ^ 2} ∪
  {w | ∃ (k : ℕ) (hk : k ∈ Set.Icc 2 n),
      (rWordD k (by simp only [Set.mem_Icc] at *; omega)) ^ 2 = w} ∪
  {w | ∃ (h : 2 ≤ n), (r2BarWordD * rWordD 2 (by omega)) ^ 2 = w} ∪
  {w | ∃ (h : 3 ≤ n),
      (rWordD 2 (by omega) * rWordD 3 (by omega)) ^ 3 = w} ∪
  {w | ∃ (k : ℕ) (hk : k ∈ Set.Icc 4 n),
      (rWordD 2 (by simp only [Set.mem_Icc] at *; omega) *
        rWordD k (by simp only [Set.mem_Icc] at *; omega)) ^ 4 = w} ∪
  {w | ∃ (h : 3 ≤ n),
      (r2BarWordD * rWordD 3 (by omega) * rWordD 2 (by omega) *
        rWordD 3 (by omega)) ^ 3 = w} ∪
  {w | ∃ (k : ℕ) (hk : k ∈ Set.Icc 4 n),
      (r2BarWordD * rWordD k (by simp only [Set.mem_Icc] at *; omega) *
        rWordD 2 (by simp only [Set.mem_Icc] at *; omega) *
        rWordD k (by simp only [Set.mem_Icc] at *; omega)) ^ 2 = w} ∪
  {w | ∃ (k : ℕ) (hk : k ∈ Set.Icc 3 (n - 1)),
      rWordD k (by simp only [Set.mem_Icc] at *; omega) *
        rWordD (k - 1) (by simp only [Set.mem_Icc] at *; omega) *
        rWordD (k + 1) (by simp only [Set.mem_Icc] at *; omega) *
        rWordD 2 (by simp only [Set.mem_Icc] at *; omega) *
        rWordD (k + 1) (by simp only [Set.mem_Icc] at *; omega) *
        rWordD k (by simp only [Set.mem_Icc] at *; omega) *
        rWordD (k + 1) (by simp only [Set.mem_Icc] at *; omega) = w} ∪
  {w | ∃ (k : ℕ) (hk : k ∈ Set.Icc 3 (n - 1)),
      (rWordD k (by simp only [Set.mem_Icc] at *; omega) *
        rWordD (k - 1) (by simp only [Set.mem_Icc] at *; omega)) ^ 2 *
        rWordD (k + 1) (by simp only [Set.mem_Icc] at *; omega) *
        rWordD 3 (by simp only [Set.mem_Icc] at *; omega) *
        rWordD (k + 1) (by simp only [Set.mem_Icc] at *; omega) *
        rWordD (k - 1) (by simp only [Set.mem_Icc] at *; omega) *
        rWordD (k + 1) (by simp only [Set.mem_Icc] at *; omega) = w} ∪
  {w | ∃ (ℓ : ℕ) (hℓ : ℓ ∈ Set.Icc 4 n) (k : ℕ) (hk : k ∈ Set.Icc 3 (ℓ - 2)),
      rWordD ℓ (by simp only [Set.mem_Icc] at *; omega) *
        rWordD (ℓ - k + 2) (by simp only [Set.mem_Icc] at *; omega) *
        rWordD 2 (by simp only [Set.mem_Icc] at *; omega) *
        rWordD (ℓ - k + 2) (by simp only [Set.mem_Icc] at *; omega) *
        rWordD ℓ (by simp only [Set.mem_Icc] at *; omega) *
        rWordD k (by simp only [Set.mem_Icc] at *; omega) *
        rWordD 2 (by simp only [Set.mem_Icc] at *; omega) *
        rWordD k (by simp only [Set.mem_Icc] at *; omega) = w}

/-- Unfolding lemma for `prefixReversalRelatorsD`. -/
theorem prefixReversalRelatorsD_def (n : ℕ) :
    prefixReversalRelatorsD n =
      {(r2BarWordD (n := n)) ^ 2} ∪
      {w | ∃ (k : ℕ) (hk : k ∈ Set.Icc 2 n),
          (rWordD k (by simp only [Set.mem_Icc] at *; omega)) ^ 2 = w} ∪
      {w | ∃ (h : 2 ≤ n), (r2BarWordD * rWordD 2 (by omega)) ^ 2 = w} ∪
      {w | ∃ (h : 3 ≤ n), (rWordD 2 (by omega) * rWordD 3 (by omega)) ^ 3 = w} ∪
      {w | ∃ (k : ℕ) (hk : k ∈ Set.Icc 4 n),
          (rWordD 2 (by simp only [Set.mem_Icc] at *; omega) *
            rWordD k (by simp only [Set.mem_Icc] at *; omega)) ^ 4 = w} ∪
      {w | ∃ (h : 3 ≤ n),
          (r2BarWordD * rWordD 3 (by omega) * rWordD 2 (by omega) *
            rWordD 3 (by omega)) ^ 3 = w} ∪
      {w | ∃ (k : ℕ) (hk : k ∈ Set.Icc 4 n),
          (r2BarWordD * rWordD k (by simp only [Set.mem_Icc] at *; omega) *
            rWordD 2 (by simp only [Set.mem_Icc] at *; omega) *
            rWordD k (by simp only [Set.mem_Icc] at *; omega)) ^ 2 = w} ∪
      {w | ∃ (k : ℕ) (hk : k ∈ Set.Icc 3 (n - 1)),
          rWordD k (by simp only [Set.mem_Icc] at *; omega) *
            rWordD (k - 1) (by simp only [Set.mem_Icc] at *; omega) *
            rWordD (k + 1) (by simp only [Set.mem_Icc] at *; omega) *
            rWordD 2 (by simp only [Set.mem_Icc] at *; omega) *
            rWordD (k + 1) (by simp only [Set.mem_Icc] at *; omega) *
            rWordD k (by simp only [Set.mem_Icc] at *; omega) *
            rWordD (k + 1) (by simp only [Set.mem_Icc] at *; omega) = w} ∪
      {w | ∃ (k : ℕ) (hk : k ∈ Set.Icc 3 (n - 1)),
          (rWordD k (by simp only [Set.mem_Icc] at *; omega) *
            rWordD (k - 1) (by simp only [Set.mem_Icc] at *; omega)) ^ 2 *
            rWordD (k + 1) (by simp only [Set.mem_Icc] at *; omega) *
            rWordD 3 (by simp only [Set.mem_Icc] at *; omega) *
            rWordD (k + 1) (by simp only [Set.mem_Icc] at *; omega) *
            rWordD (k - 1) (by simp only [Set.mem_Icc] at *; omega) *
            rWordD (k + 1) (by simp only [Set.mem_Icc] at *; omega) = w} ∪
      {w | ∃ (ℓ : ℕ) (hℓ : ℓ ∈ Set.Icc 4 n) (k : ℕ) (hk : k ∈ Set.Icc 3 (ℓ - 2)),
          rWordD ℓ (by simp only [Set.mem_Icc] at *; omega) *
            rWordD (ℓ - k + 2) (by simp only [Set.mem_Icc] at *; omega) *
            rWordD 2 (by simp only [Set.mem_Icc] at *; omega) *
            rWordD (ℓ - k + 2) (by simp only [Set.mem_Icc] at *; omega) *
            rWordD ℓ (by simp only [Set.mem_Icc] at *; omega) *
            rWordD k (by simp only [Set.mem_Icc] at *; omega) *
            rWordD 2 (by simp only [Set.mem_Icc] at *; omega) *
            rWordD k (by simp only [Set.mem_Icc] at *; omega) = w} := (rfl)

/-- The prefix-reversal relator set `prefixReversalRelatorsD n` is finite for every `n`. -/
theorem prefixReversalRelatorsD_finite (n : ℕ) : (prefixReversalRelatorsD n).Finite := by
  refine Set.Finite.union (Set.Finite.union (Set.Finite.union (Set.Finite.union
    (Set.Finite.union (Set.Finite.union (Set.Finite.union (Set.Finite.union
      (Set.Finite.union (Set.finite_singleton _) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · refine ((Set.finite_Icc 2 n).image fun k ↦
      if hk : 2 ≤ k ∧ k ≤ n then (rWordD k hk) ^ 2 else 1).subset ?_
    rintro _ ⟨k, hk, rfl⟩; exact ⟨k, hk, dite_eq_left (Set.mem_Icc.mp hk)⟩
  · by_cases h : 2 ≤ n
    · refine (Set.finite_singleton ((r2BarWordD * rWordD 2 (by omega)) ^ 2)).subset ?_
      rintro _ ⟨_, rfl⟩; exact rfl
    · refine Set.finite_empty.subset ?_; rintro _ ⟨h', _⟩; exact False.elim (h h')
  · by_cases h : 3 ≤ n
    · refine (Set.finite_singleton
        ((rWordD 2 (by omega) * rWordD 3 (by omega)) ^ 3)).subset ?_
      rintro _ ⟨_, rfl⟩; exact rfl
    · refine Set.finite_empty.subset ?_; rintro _ ⟨h', _⟩; exact False.elim (h h')
  · refine ((Set.finite_Icc 4 n).image fun k ↦
      if hk : 4 ≤ k ∧ k ≤ n then
        (rWordD 2 (by omega) * rWordD k (by omega)) ^ 4
      else 1).subset ?_
    rintro _ ⟨k, hk, rfl⟩; exact ⟨k, hk, dite_eq_left (Set.mem_Icc.mp hk)⟩
  · by_cases h : 3 ≤ n
    · refine (Set.finite_singleton
        ((r2BarWordD * rWordD 3 (by omega) * rWordD 2 (by omega) *
          rWordD 3 (by omega)) ^ 3)).subset ?_
      rintro _ ⟨_, rfl⟩; exact rfl
    · refine Set.finite_empty.subset ?_; rintro _ ⟨h', _⟩; exact False.elim (h h')
  · refine ((Set.finite_Icc 4 n).image fun k ↦
      if hk : 4 ≤ k ∧ k ≤ n then
        (r2BarWordD * rWordD k (by omega) * rWordD 2 (by omega) *
          rWordD k (by omega)) ^ 2
      else 1).subset ?_
    rintro _ ⟨k, hk, rfl⟩; exact ⟨k, hk, dite_eq_left (Set.mem_Icc.mp hk)⟩
  · refine ((Set.finite_Icc 3 (n - 1)).image fun k ↦
      if hk : 3 ≤ k ∧ k ≤ n - 1 then
        rWordD k (by omega) * rWordD (k - 1) (by omega) *
          rWordD (k + 1) (by omega) * rWordD 2 (by omega) *
          rWordD (k + 1) (by omega) * rWordD k (by omega) *
          rWordD (k + 1) (by omega)
      else 1).subset ?_
    rintro _ ⟨k, hk, rfl⟩; exact ⟨k, hk, dite_eq_left (Set.mem_Icc.mp hk)⟩
  · refine ((Set.finite_Icc 3 (n - 1)).image fun k ↦
      if hk : 3 ≤ k ∧ k ≤ n - 1 then
        (rWordD k (by omega) * rWordD (k - 1) (by omega)) ^ 2 *
          rWordD (k + 1) (by omega) * rWordD 3 (by omega) *
          rWordD (k + 1) (by omega) * rWordD (k - 1) (by omega) *
          rWordD (k + 1) (by omega)
      else 1).subset ?_
    rintro _ ⟨k, hk, rfl⟩; exact ⟨k, hk, dite_eq_left (Set.mem_Icc.mp hk)⟩
  · refine (((Set.finite_Icc 4 n).prod (Set.finite_Icc 3 n)).image fun p ↦
      if hp : (4 ≤ p.1 ∧ p.1 ≤ n) ∧ (3 ≤ p.2 ∧ p.2 ≤ p.1 - 2) then
        rWordD p.1 (by omega) * rWordD (p.1 - p.2 + 2) (by omega) *
          rWordD 2 (by omega) * rWordD (p.1 - p.2 + 2) (by omega) *
          rWordD p.1 (by omega) * rWordD p.2 (by omega) *
          rWordD 2 (by omega) * rWordD p.2 (by omega)
      else 1).subset ?_
    rintro _ ⟨ℓ, hℓ, k, hk, rfl⟩
    have hℓ' := Set.mem_Icc.mp hℓ
    have hk' := Set.mem_Icc.mp hk
    exact ⟨(ℓ, k), ⟨hℓ, ⟨hk'.1, by omega⟩⟩, dite_eq_left ⟨hℓ', hk'⟩⟩

end Papers.arxiv_2010_13274
