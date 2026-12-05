module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christoph Haase, Jakub Różycki, "On the Expressiveness of Büchi Arithmetic", arXiv:2010.12892
(v3), https://arxiv.org/abs/2010.12892. Original paper copyright (c) 2020 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2010_12892.AutomatonCounting
public import Papers.arxiv_2010_12892.BuchiSyntax

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Normal Form Reduction of $\Sigma_1$-Büchi Formulas to Linear-Valuation Systems

Formalizes the syntactic reduction used in Corollary 1 (`cor:eba-density`, lines 793–814 of
`main.tex`, `arXiv:2010.12892v3`) of Haase and Różycki (2021):
- Elimination of negations from quantifier-free relational Büchi formulas
  (`exists_isPosExistential_of_isQF`) using `ltEx` for disequalities
  ($t_1 \ne t_2 \equiv t_1 + 1 \le t_2 \vee t_2 + 1 \le t_1$) and `negVpRepaired` for negated
  valuation literals $\neg V_p(t_1, t_2)$.
- Conversion of positive existential formulas (`IsPosExistential`) into finite unions of
  `SystemEqVal` systems (`exists_list_systemEqVal_of_isPosExistential`).
- Representation of every unary $\Sigma_1$-definable set $M \in \Sigma_1\text{-}\mathbf{BA}_p$
  ($p \ge 2$) as a finite union of MSD projections of languages accepted by `SystemEqVal.toDFA p`
  automata, each closed under dropping leading zeros (`exists_fin_systemEqVal_of_isSigmaOne`).
-/

@[expose] public section

namespace Papers.arxiv_2010_12892

open Finset

/-! ### 1. Positive Existential Normal Form for Quantifier-Free Formulas -/

private lemma isPosExistential_ltEx {k : ℕ} (t₁ t₂ : LinTerm k) :
    (BuchiRelFormula.ltEx t₁ t₂).IsPosExistential :=
  .ex (.eq _ _)

private lemma isPosExistential_negPowPredRepaired {k : ℕ} (t : LinTerm k) :
    (negPowPredRepaired t).IsPosExistential :=
  .or (.eq _ _) (.ex (.ex (.and (.eq _ _) (.and (.vpRel _ _) (isPosExistential_ltEx _ _)))))

private lemma isPosExistential_negVpRepaired {k : ℕ} (t₁ t₂ : LinTerm k) :
    (negVpRepaired t₁ t₂).IsPosExistential :=
  .or (.eq _ _) (.or (isPosExistential_negPowPredRepaired t₁)
    (.ex (.and (.vpRel _ _) (.or (isPosExistential_ltEx _ _) (isPosExistential_ltEx _ _)))))

/-- Every quantifier-free formula `φ` and its negation `∼φ` are equivalent (`2 ≤ p`) to positive
existential formulas over `=` and `V_p`. -/
theorem exists_isPosExistential_of_isQF {p : ℕ} (hp : 2 ≤ p) {k : ℕ}
    (φ : BuchiRelFormula k) (hqf : φ.IsQF) :
    (∃ ψ₁ : BuchiRelFormula k, ψ₁.IsPosExistential ∧
      ∀ xs : Fin k → ℕ, ψ₁.Realize p xs ↔ φ.Realize p xs) ∧
    (∃ ψ₂ : BuchiRelFormula k, ψ₂.IsPosExistential ∧
      ∀ xs : Fin k → ℕ, ψ₂.Realize p xs ↔ ¬ φ.Realize p xs) := by
  induction hqf with
  | falsum =>
    exact ⟨⟨.falsum, .falsum, fun _ ↦ Iff.rfl⟩, ⟨.verum, .verum, fun _ ↦ by simp⟩⟩
  | verum =>
    exact ⟨⟨.verum, .verum, fun _ ↦ Iff.rfl⟩, ⟨.falsum, .falsum, fun _ ↦ by simp⟩⟩
  | eq t₁ t₂ =>
    refine ⟨⟨.eq t₁ t₂, .eq t₁ t₂, fun _ ↦ Iff.rfl⟩,
      ⟨.or (BuchiRelFormula.ltEx t₁ t₂) (BuchiRelFormula.ltEx t₂ t₁),
        .or (isPosExistential_ltEx t₁ t₂) (isPosExistential_ltEx t₂ t₁), fun xs ↦ ?_⟩⟩
    simp only [BuchiRelFormula.realize_or, BuchiRelFormula.realize_ltEx,
      BuchiRelFormula.realize_eq]
    omega
  | vpRel t₁ t₂ =>
    exact ⟨⟨.vpRel t₁ t₂, .vpRel t₁ t₂, fun _ ↦ Iff.rfl⟩,
      ⟨negVpRepaired t₁ t₂, isPosExistential_negVpRepaired t₁ t₂,
        fun xs ↦ realize_negVpRepaired hp t₁ t₂ xs⟩⟩
  | not _ ih =>
    exact ⟨ih.2, ⟨ih.1.choose, ih.1.choose_spec.1, fun xs ↦ by
      rw [ih.1.choose_spec.2, BuchiRelFormula.realize_not, not_not]⟩⟩
  | and _ _ ih₁ ih₂ =>
    obtain ⟨⟨a₁, ha₁, h1p⟩, ⟨a₂, ha₂, h1n⟩⟩ := ih₁
    obtain ⟨⟨b₁, hb₁, h2p⟩, ⟨b₂, hb₂, h2n⟩⟩ := ih₂
    refine ⟨⟨.and a₁ b₁, .and ha₁ hb₁, fun xs ↦ ?_⟩, ⟨.or a₂ b₂, .or ha₂ hb₂, fun xs ↦ ?_⟩⟩
    · simp only [BuchiRelFormula.realize_and, h1p, h2p]
    · simp only [BuchiRelFormula.realize_or, BuchiRelFormula.realize_and, h1n, h2n]
      tauto
  | or _ _ ih₁ ih₂ =>
    obtain ⟨⟨a₁, ha₁, h1p⟩, ⟨a₂, ha₂, h1n⟩⟩ := ih₁
    obtain ⟨⟨b₁, hb₁, h2p⟩, ⟨b₂, hb₂, h2n⟩⟩ := ih₂
    refine ⟨⟨.or a₁ b₁, .or ha₁ hb₁, fun xs ↦ ?_⟩, ⟨.and a₂ b₂, .and ha₂ hb₂, fun xs ↦ ?_⟩⟩
    · simp only [BuchiRelFormula.realize_or, h1p, h2p]
    · simp only [BuchiRelFormula.realize_and, BuchiRelFormula.realize_or, h1n, h2n]
      tauto
  | imp _ _ ih₁ ih₂ =>
    obtain ⟨⟨a₁, ha₁, h1p⟩, ⟨a₂, ha₂, h1n⟩⟩ := ih₁
    obtain ⟨⟨b₁, hb₁, h2p⟩, ⟨b₂, hb₂, h2n⟩⟩ := ih₂
    refine ⟨⟨.or a₂ b₁, .or ha₂ hb₁, fun xs ↦ ?_⟩, ⟨.and a₁ b₂, .and ha₁ hb₂, fun xs ↦ ?_⟩⟩
    · simp only [BuchiRelFormula.realize_or, BuchiRelFormula.realize_imp, h1n, h2p]
      tauto
    · simp only [BuchiRelFormula.realize_and, BuchiRelFormula.realize_imp, h1p, h2n]
      tauto

/-! ### 2. Converting Positive Existential Formulas to Finite Unions of `SystemEqVal` -/

/-- A single disjunct in the existential normal form of a `k`-ary formula: `d_extra` existential
variables, `m` linear equations, and `ℓ` valuation constraints over `k + d_extra` variables. -/
structure SystemEqValDisjunct (k : ℕ) where
  /-- Number of existential witness variables. -/
  dExtra : ℕ
  /-- Number of linear Diophantine equations. -/
  numEqs : ℕ
  /-- Number of valuation constraints $V_p(x_i, y_i)$. -/
  numVp : ℕ
  /-- Linear-valuation system in `k + dExtra` variables. -/
  sys : SystemEqVal numEqs (k + dExtra) numVp

/-- Satisfaction of a `SystemEqValDisjunct k` by `xs : Fin k → ℕ` in base `p`. -/
def SystemEqValDisjunct.Realize {k : ℕ} (D : SystemEqValDisjunct k) (p : ℕ)
    (xs : Fin k → ℕ) : Prop :=
  ∃ ys : Fin D.dExtra → ℕ, D.sys.Solves p (Fin.append xs ys)

private def emptyDisjunct (k : ℕ) : SystemEqValDisjunct k where
  dExtra := 0
  numEqs := 0
  numVp := 0
  sys :=
    { sys := { mat := fun i _ ↦ Fin.elim0 i, rhs := fun i ↦ Fin.elim0 i }
      vpPairs := fun i ↦ Fin.elim0 i }

private lemma realize_emptyDisjunct {k : ℕ} (p : ℕ) (xs : Fin k → ℕ) :
    (emptyDisjunct k).Realize p xs :=
  ⟨Fin.elim0, ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩⟩

private def eqDisjunct {k : ℕ} (t₁ t₂ : LinTerm k) : SystemEqValDisjunct k where
  dExtra := 0
  numEqs := 1
  numVp := 0
  sys :=
    { sys :=
        { mat := fun _ j ↦
            if h : j.val < k then (t₁.coeff ⟨j.val, h⟩ : ℤ) - (t₂.coeff ⟨j.val, h⟩ : ℤ) else 0
          rhs := fun _ ↦ (t₂.const : ℤ) - (t₁.const : ℤ) }
      vpPairs := fun i ↦ Fin.elim0 i }

private lemma realize_eqDisjunct {k : ℕ} (p : ℕ) (t₁ t₂ : LinTerm k) (xs : Fin k → ℕ) :
    (eqDisjunct t₁ t₂).Realize p xs ↔ t₁.eval xs = t₂.eval xs := by
  dsimp only [SystemEqValDisjunct.Realize, eqDisjunct]
  constructor
  · rintro ⟨ys, hlin, _⟩
    have h0 := hlin 0
    simp only [LinearDiophantineSystem.mulVecInt_def] at h0
    rw [Fin.sum_univ_add] at h0
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Fin.val_castAdd, Fin.is_lt,
      ↓reduceDIte, Fin.append_left, Fin.eta] at h0
    have hZ : ((t₁.eval xs : ℕ) : ℤ) = ((t₂.eval xs : ℕ) : ℤ) := by
      simp only [LinTerm.eval_def]
      push_cast
      have hsub : ∑ j : Fin k, ((t₁.coeff j : ℤ) - (t₂.coeff j : ℤ)) * (xs j : ℤ) =
          (∑ j : Fin k, (t₁.coeff j : ℤ) * (xs j : ℤ)) -
            (∑ j : Fin k, (t₂.coeff j : ℤ) * (xs j : ℤ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
    exact Int.ofNat.inj hZ
  · intro heq
    refine ⟨Fin.elim0, ⟨fun i ↦ ?_, fun i ↦ Fin.elim0 i⟩⟩
    fin_cases i
    simp only [LinearDiophantineSystem.mulVecInt_def]
    rw [Fin.sum_univ_add]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Fin.val_castAdd, Fin.is_lt,
      ↓reduceDIte, Fin.append_left, Fin.eta]
    have hZ : ((t₁.eval xs : ℕ) : ℤ) = ((t₂.eval xs : ℕ) : ℤ) := congrArg Nat.cast heq
    simp only [LinTerm.eval_def] at hZ
    push_cast at hZ
    have hsub : ∑ j : Fin k, ((t₁.coeff j : ℤ) - (t₂.coeff j : ℤ)) * (xs j : ℤ) =
        (∑ j : Fin k, (t₁.coeff j : ℤ) * (xs j : ℤ)) -
          (∑ j : Fin k, (t₂.coeff j : ℤ) * (xs j : ℤ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    linarith

private def vpDisjunct {k : ℕ} (t₁ t₂ : LinTerm k) : SystemEqValDisjunct k where
  dExtra := 2
  numEqs := 2
  numVp := 1
  sys :=
    { sys :=
        { mat := fun r j ↦
            if r = 0 then
              if h : j.val < k then (t₁.coeff ⟨j.val, h⟩ : ℤ)
              else if j.val = k then -1 else 0
            else
              if h : j.val < k then (t₂.coeff ⟨j.val, h⟩ : ℤ)
              else if j.val = k + 1 then -1 else 0
          rhs := fun r ↦ if r = 0 then -(t₁.const : ℤ) else -(t₂.const : ℤ) }
      vpPairs := fun _ ↦ (⟨k, by omega⟩, ⟨k + 1, by omega⟩) }

private lemma realize_vpDisjunct {k : ℕ} (p : ℕ) (t₁ t₂ : LinTerm k) (xs : Fin k → ℕ) :
    (vpDisjunct t₁ t₂).Realize p xs ↔ 0 < t₂.eval xs ∧ t₁.eval xs = Nat.powVal p (t₂.eval xs) := by
  dsimp only [SystemEqValDisjunct.Realize, vpDisjunct]
  constructor
  · rintro ⟨ys, hlin, hvp⟩
    have hrow0 := hlin ⟨0, by decide⟩
    have hrow1 := hlin ⟨1, by decide⟩
    simp only [LinearDiophantineSystem.mulVecInt_def] at hrow0 hrow1
    rw [Fin.sum_univ_add, Fin.sum_univ_two] at hrow0 hrow1
    have h0eq : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
    have h1ne : ¬ ((⟨1, by decide⟩ : Fin 2) = 0) := by decide
    have hkne1 : ¬ (k + 1 < k) := by omega
    have hkne2 : ¬ (k + 1 = k) := by omega
    have hkne3 : ¬ (k = k + 1) := by omega
    simp only [Fin.val_castAdd, Fin.is_lt, ↓reduceDIte, Fin.append_left, Fin.eta, Fin.val_natAdd,
      Fin.val_zero, add_zero, lt_self_iff_false, ↓reduceIte, Fin.append_right, Fin.val_one,
      h0eq, h1ne, hkne1, hkne2, hkne3] at hrow0 hrow1
    have hy0 : ys 0 = t₁.eval xs := by
      have hZ : ((ys 0 : ℕ) : ℤ) = ((t₁.eval xs : ℕ) : ℤ) := by
        simp only [LinTerm.eval_def]; push_cast; linarith
      exact Int.ofNat.inj hZ
    have hy1 : ys 1 = t₂.eval xs := by
      have hZ : ((ys 1 : ℕ) : ℤ) = ((t₂.eval xs : ℕ) : ℤ) := by
        simp only [LinTerm.eval_def]; push_cast; linarith
      exact Int.ofNat.inj hZ
    have hvp0 := hvp 0
    have hidx0 : (Fin.append xs ys) ⟨k, by omega⟩ = ys 0 := by
      have : (⟨k, by omega⟩ : Fin (k + 2)) = Fin.natAdd k 0 := by ext; simp
      rw [this, Fin.append_right]
    have hidx1 : (Fin.append xs ys) ⟨k + 1, by omega⟩ = ys 1 := by
      have : (⟨k + 1, by omega⟩ : Fin (k + 2)) = Fin.natAdd k 1 := by ext; simp
      rw [this, Fin.append_right]
    rw [hidx0, hidx1, hy0, hy1] at hvp0
    exact hvp0
  · rintro ⟨hpos, heq⟩
    have hkne1 : ¬ (k + 1 < k) := by omega
    have hkne2 : ¬ (k + 1 = k) := by omega
    have hkne3 : ¬ (k = k + 1) := by omega
    refine ⟨![t₁.eval xs, t₂.eval xs], ⟨fun r ↦ ?_, fun i ↦ ?_⟩⟩
    · fin_cases r
      · simp only [LinearDiophantineSystem.mulVecInt_def]
        rw [Fin.sum_univ_add, Fin.sum_univ_two]
        have h0eq : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
        simp only [Fin.val_castAdd, Fin.is_lt, ↓reduceDIte, Fin.append_left, Fin.eta,
          Fin.val_natAdd, Fin.val_zero, add_zero, lt_self_iff_false, ↓reduceIte, Fin.append_right,
          Matrix.cons_val_zero, Fin.val_one, Matrix.cons_val_one, h0eq, hkne1, hkne2]
        simp only [LinTerm.eval_def]; push_cast; linarith
      · simp only [LinearDiophantineSystem.mulVecInt_def]
        rw [Fin.sum_univ_add, Fin.sum_univ_two]
        have h1ne : ¬ ((⟨1, by decide⟩ : Fin 2) = 0) := by decide
        simp only [Fin.val_castAdd, Fin.is_lt, ↓reduceDIte, Fin.append_left, Fin.eta,
          Fin.val_natAdd, Fin.val_zero, add_zero, lt_self_iff_false, ↓reduceIte, Fin.append_right,
          Matrix.cons_val_zero, Fin.val_one, Matrix.cons_val_one, h1ne, hkne1, hkne3]
        simp only [LinTerm.eval_def]; push_cast; linarith
    · fin_cases i
      have hidx0 : (Fin.append xs ![t₁.eval xs, t₂.eval xs]) ⟨k, by omega⟩ = t₁.eval xs := by
        have : (⟨k, by omega⟩ : Fin (k + 2)) = Fin.natAdd k 0 := by ext; simp
        rw [this, Fin.append_right]; rfl
      have hidx1 : (Fin.append xs ![t₁.eval xs, t₂.eval xs]) ⟨k + 1, by omega⟩ = t₂.eval xs := by
        have : (⟨k + 1, by omega⟩ : Fin (k + 2)) = Fin.natAdd k 1 := by ext; simp
        rw [this, Fin.append_right]; rfl
      rw [hidx0, hidx1]
      exact ⟨hpos, heq⟩

private def andDisjunct {k : ℕ} (D₁ D₂ : SystemEqValDisjunct k) : SystemEqValDisjunct k where
  dExtra := D₁.dExtra + D₂.dExtra
  numEqs := D₁.numEqs + D₂.numEqs
  numVp := D₁.numVp + D₂.numVp
  sys :=
    { sys :=
        { mat := fun r j ↦
            if hr : r.val < D₁.numEqs then
              if hj : j.val < k + D₁.dExtra then D₁.sys.sys.mat ⟨r.val, hr⟩ ⟨j.val, hj⟩ else 0
            else
              if hj : j.val < k then D₂.sys.sys.mat ⟨r.val - D₁.numEqs, by omega⟩ ⟨j.val, by omega⟩
              else if hj2 : k + D₁.dExtra ≤ j.val then
                D₂.sys.sys.mat ⟨r.val - D₁.numEqs, by omega⟩
                  ⟨k + (j.val - (k + D₁.dExtra)), by omega⟩
              else 0
          rhs := fun r ↦
            if hr : r.val < D₁.numEqs then D₁.sys.sys.rhs ⟨r.val, hr⟩
            else D₂.sys.sys.rhs ⟨r.val - D₁.numEqs, by omega⟩ }
      vpPairs := fun i ↦
        if hi : i.val < D₁.numVp then
          let p1 := D₁.sys.vpPairs ⟨i.val, hi⟩
          (⟨p1.1.val, by omega⟩, ⟨p1.2.val, by omega⟩)
        else
          let p2 := D₂.sys.vpPairs ⟨i.val - D₁.numVp, by omega⟩
          let shift (idx : Fin (k + D₂.dExtra)) : Fin (k + (D₁.dExtra + D₂.dExtra)) :=
            if h : idx.val < k then ⟨idx.val, by omega⟩ else ⟨idx.val + D₁.dExtra, by omega⟩
          (shift p2.1, shift p2.2) }

private lemma sum_fin_cast {n m : ℕ} (h : n = m) (f : Fin m → ℤ) :
    ∑ j : Fin n, f (Fin.cast h j) = ∑ j : Fin m, f j := by
  subst h; rfl

private lemma realize_andDisjunct {k : ℕ} (D₁ D₂ : SystemEqValDisjunct k) (p : ℕ)
    (xs : Fin k → ℕ) :
    (andDisjunct D₁ D₂).Realize p xs ↔ D₁.Realize p xs ∧ D₂.Realize p xs := by
  dsimp only [SystemEqValDisjunct.Realize, andDisjunct]
  have happ1 : ∀ (ys₁ : Fin D₁.dExtra → ℕ) (ys₂ : Fin D₂.dExtra → ℕ)
      (idx : Fin (k + D₁.dExtra)),
      Fin.append xs (Fin.append ys₁ ys₂) ⟨idx.val, by omega⟩ = Fin.append xs ys₁ idx := by
    intro ys₁ ys₂ idx
    by_cases h : idx.val < k
    · have h1 : (⟨idx.val, by omega⟩ : Fin (k + (D₁.dExtra + D₂.dExtra))) =
          Fin.castAdd _ ⟨idx.val, h⟩ := by ext; simp
      have h2 : idx = Fin.castAdd _ ⟨idx.val, h⟩ := by ext; simp
      rw [h1, Fin.append_left]
      conv_rhs => rw [h2, Fin.append_left]
    · have h1 : (⟨idx.val, by omega⟩ : Fin (k + (D₁.dExtra + D₂.dExtra))) =
          Fin.natAdd k (Fin.castAdd _ ⟨idx.val - k, by omega⟩) := by ext; simp; omega
      have h2 : idx = Fin.natAdd k ⟨idx.val - k, by omega⟩ := by ext; simp; omega
      rw [h1, Fin.append_right, Fin.append_left]
      conv_rhs => rw [h2, Fin.append_right]
  have happ2 : ∀ (ys₁ : Fin D₁.dExtra → ℕ) (ys₂ : Fin D₂.dExtra → ℕ)
      (idx : Fin (k + D₂.dExtra)),
      Fin.append xs (Fin.append ys₁ ys₂)
        (if h : idx.val < k then ⟨idx.val, by omega⟩ else ⟨idx.val + D₁.dExtra, by omega⟩) =
        Fin.append xs ys₂ idx := by
    intro ys₁ ys₂ idx
    split_ifs with h
    · have h1 : (⟨idx.val, by omega⟩ : Fin (k + (D₁.dExtra + D₂.dExtra))) =
          Fin.castAdd _ ⟨idx.val, h⟩ := by ext; simp
      have h2 : idx = Fin.castAdd _ ⟨idx.val, h⟩ := by ext; simp
      rw [h1, Fin.append_left]
      conv_rhs => rw [h2, Fin.append_left]
    · have h1 : (⟨idx.val + D₁.dExtra, by omega⟩ : Fin (k + (D₁.dExtra + D₂.dExtra))) =
          Fin.natAdd k (Fin.natAdd D₁.dExtra ⟨idx.val - k, by omega⟩) := by ext; simp; omega
      have h2 : idx = Fin.natAdd k ⟨idx.val - k, by omega⟩ := by ext; simp; omega
      rw [h1, Fin.append_right, Fin.append_right]
      conv_rhs => rw [h2, Fin.append_right]
  have hassoc : (k + D₁.dExtra) + D₂.dExtra = k + (D₁.dExtra + D₂.dExtra) := by omega
  constructor
  · rintro ⟨ys, hlin, hvp⟩
    let ys₁ : Fin D₁.dExtra → ℕ := fun i ↦ ys (Fin.castAdd _ i)
    let ys₂ : Fin D₂.dExtra → ℕ := fun i ↦ ys (Fin.natAdd _ i)
    have hys_eq : ys = Fin.append ys₁ ys₂ := by
      ext i
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
      · simp [ys₁]
      · simp [ys₂]
    rw [hys_eq] at hlin hvp
    refine ⟨⟨ys₁, ⟨fun r ↦ ?_, fun i ↦ ?_⟩⟩, ⟨ys₂, ⟨fun r ↦ ?_, fun i ↦ ?_⟩⟩⟩
    · have hr := hlin ⟨r.val, by omega⟩
      simp only [LinearDiophantineSystem.mulVecInt_def] at hr ⊢
      simp only [r.is_lt, ↓reduceDIte] at hr
      rw [← hr]
      conv_rhs => rw [← sum_fin_cast hassoc, Fin.sum_univ_add]
      have htail : ∑ j : Fin D₂.dExtra,
          (if hj : (Fin.cast hassoc (Fin.natAdd (k + D₁.dExtra) j)).val < k + D₁.dExtra then
            D₁.sys.sys.mat r
              ⟨(Fin.cast hassoc (Fin.natAdd (k + D₁.dExtra) j)).val, hj⟩ else 0) *
            ((Fin.append xs (Fin.append ys₁ ys₂)
              (Fin.cast hassoc (Fin.natAdd (k + D₁.dExtra) j)) : ℕ) : ℤ) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp
      rw [htail, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Fin.val_cast, Fin.val_castAdd, j.is_lt, ↓reduceDIte]
      have hcast_eq : Fin.cast hassoc (Fin.castAdd D₂.dExtra j) = ⟨j.val, by omega⟩ := by
        ext; simp
      congr 1
      rw [hcast_eq, happ1]
    · have hi := hvp ⟨i.val, by omega⟩
      simp only [i.is_lt, ↓reduceDIte, happ1] at hi
      exact hi
    · have hr := hlin ⟨D₁.numEqs + r.val, by omega⟩
      simp only [LinearDiophantineSystem.mulVecInt_def] at hr ⊢
      have hnot : ¬ (D₁.numEqs + r.val < D₁.numEqs) := by omega
      simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left] at hr
      rw [← hr, ← sum_fin_cast hassoc, Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_add]
      have hmid : ∑ j : Fin D₁.dExtra,
          (if hj : (Fin.cast hassoc (Fin.castAdd D₂.dExtra (Fin.natAdd k j))).val < k then
            D₂.sys.sys.mat ⟨r.val, by omega⟩
              ⟨(Fin.cast hassoc (Fin.castAdd D₂.dExtra (Fin.natAdd k j))).val, by omega⟩
          else if hj2 : k + D₁.dExtra ≤
              (Fin.cast hassoc (Fin.castAdd D₂.dExtra (Fin.natAdd k j))).val then
            D₂.sys.sys.mat ⟨r.val, by omega⟩
              ⟨k + ((Fin.cast hassoc (Fin.castAdd D₂.dExtra (Fin.natAdd k j))).val -
                (k + D₁.dExtra)), by omega⟩
          else 0) *
            ((Fin.append xs (Fin.append ys₁ ys₂)
              (Fin.cast hassoc (Fin.castAdd D₂.dExtra (Fin.natAdd k j))) : ℕ) : ℤ) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp
      rw [hmid, add_zero]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hlt : (Fin.cast hassoc (Fin.castAdd D₂.dExtra (Fin.castAdd D₁.dExtra j))).val < k := by
          simp
        simp only [hlt, ↓reduceDIte]
        have hval : Fin.append xs (Fin.append ys₁ ys₂)
            (Fin.cast hassoc (Fin.castAdd D₂.dExtra (Fin.castAdd D₁.dExtra j))) =
            Fin.append xs ys₂ (Fin.castAdd D₂.dExtra j) := by
          have hc : Fin.cast hassoc (Fin.castAdd D₂.dExtra (Fin.castAdd D₁.dExtra j)) =
              Fin.castAdd _ j := by ext; simp
          rw [hc, Fin.append_left, Fin.append_left]
        congr 1
        rw [hval]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h1 : ¬ ((Fin.cast hassoc (Fin.natAdd (k + D₁.dExtra) j)).val < k) := by simp; omega
        have h2 : k + D₁.dExtra ≤ (Fin.cast hassoc (Fin.natAdd (k + D₁.dExtra) j)).val := by
          simp
        simp only [h1, h2, ↓reduceDIte]
        have hval : Fin.append xs (Fin.append ys₁ ys₂)
            (Fin.cast hassoc (Fin.natAdd (k + D₁.dExtra) j)) =
            Fin.append xs ys₂ (Fin.natAdd k j) := by
          have hc : Fin.cast hassoc (Fin.natAdd (k + D₁.dExtra) j) =
              Fin.natAdd k (Fin.natAdd D₁.dExtra j) := by ext; simp; omega
          rw [hc, Fin.append_right, Fin.append_right, Fin.append_right]
        congr 1
        · congr 1; ext; simp
        · rw [hval]
    · have hi := hvp ⟨D₁.numVp + i.val, by omega⟩
      have hnot : ¬ (D₁.numVp + i.val < D₁.numVp) := by omega
      simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left, happ2] at hi
      exact hi
  · rintro ⟨⟨ys₁, hlin₁, hvp₁⟩, ⟨ys₂, hlin₂, hvp₂⟩⟩
    refine ⟨Fin.append ys₁ ys₂, ⟨fun r ↦ ?_, fun i ↦ ?_⟩⟩
    · simp only [LinearDiophantineSystem.mulVecInt_def]
      split_ifs with hr
      · rw [← hlin₁ ⟨r.val, hr⟩]
        simp only [LinearDiophantineSystem.mulVecInt_def]
        conv_lhs => rw [← sum_fin_cast hassoc, Fin.sum_univ_add]
        have htail : ∑ j : Fin D₂.dExtra,
            (if hj : (Fin.cast hassoc (Fin.natAdd (k + D₁.dExtra) j)).val < k + D₁.dExtra then
              D₁.sys.sys.mat ⟨r.val, hr⟩
                ⟨(Fin.cast hassoc (Fin.natAdd (k + D₁.dExtra) j)).val, hj⟩ else 0) *
              ((Fin.append xs (Fin.append ys₁ ys₂)
                (Fin.cast hassoc (Fin.natAdd (k + D₁.dExtra) j)) : ℕ) : ℤ) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          simp
        rw [htail, add_zero]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hlt : (Fin.cast hassoc (Fin.castAdd D₂.dExtra j)).val < k + D₁.dExtra := by simp
        simp only [hlt, ↓reduceDIte]
        have hval : Fin.append xs (Fin.append ys₁ ys₂) (Fin.cast hassoc (Fin.castAdd D₂.dExtra j)) =
            Fin.append xs ys₁ j := by
          have hcast_eq : Fin.cast hassoc (Fin.castAdd D₂.dExtra j) = ⟨j.val, by omega⟩ := by
            ext; simp
          rw [hcast_eq, happ1]
        congr 1
        rw [hval]
      · rw [← hlin₂ ⟨r.val - D₁.numEqs, by omega⟩]
        simp only [LinearDiophantineSystem.mulVecInt_def]
        rw [← sum_fin_cast hassoc, Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_add]
        have hmid : ∑ j : Fin D₁.dExtra,
            (if hj : (Fin.cast hassoc (Fin.castAdd D₂.dExtra (Fin.natAdd k j))).val < k then
              D₂.sys.sys.mat ⟨r.val - D₁.numEqs, by omega⟩
                ⟨(Fin.cast hassoc (Fin.castAdd D₂.dExtra (Fin.natAdd k j))).val, by omega⟩
            else if hj2 : k + D₁.dExtra ≤
                (Fin.cast hassoc (Fin.castAdd D₂.dExtra (Fin.natAdd k j))).val then
              D₂.sys.sys.mat ⟨r.val - D₁.numEqs, by omega⟩
                ⟨k + ((Fin.cast hassoc (Fin.castAdd D₂.dExtra (Fin.natAdd k j))).val -
                  (k + D₁.dExtra)), by omega⟩
            else 0) *
              ((Fin.append xs (Fin.append ys₁ ys₂)
                (Fin.cast hassoc (Fin.castAdd D₂.dExtra (Fin.natAdd k j))) : ℕ) : ℤ) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          simp
        rw [hmid, add_zero]
        congr 1
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hlt :
              (Fin.cast hassoc (Fin.castAdd D₂.dExtra (Fin.castAdd D₁.dExtra j))).val < k := by
            simp
          simp only [hlt, ↓reduceDIte]
          have hval : Fin.append xs (Fin.append ys₁ ys₂)
              (Fin.cast hassoc (Fin.castAdd D₂.dExtra (Fin.castAdd D₁.dExtra j))) =
              Fin.append xs ys₂ (Fin.castAdd D₂.dExtra j) := by
            have hc : Fin.cast hassoc (Fin.castAdd D₂.dExtra (Fin.castAdd D₁.dExtra j)) =
                Fin.castAdd _ j := by ext; simp
            rw [hc, Fin.append_left, Fin.append_left]
          congr 1
          rw [hval]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          have h1 : ¬ ((Fin.cast hassoc (Fin.natAdd (k + D₁.dExtra) j)).val < k) := by simp; omega
          have h2 : k + D₁.dExtra ≤ (Fin.cast hassoc (Fin.natAdd (k + D₁.dExtra) j)).val := by
            simp
          simp only [h1, h2, ↓reduceDIte]
          have hval : Fin.append xs (Fin.append ys₁ ys₂)
              (Fin.cast hassoc (Fin.natAdd (k + D₁.dExtra) j)) =
              Fin.append xs ys₂ (Fin.natAdd k j) := by
            have hc : Fin.cast hassoc (Fin.natAdd (k + D₁.dExtra) j) =
                Fin.natAdd k (Fin.natAdd D₁.dExtra j) := by ext; simp; omega
            rw [hc, Fin.append_right, Fin.append_right, Fin.append_right]
          congr 1
          · congr 1; ext; simp
          · rw [hval]
    · by_cases hi : i.val < D₁.numVp
      · simp only [hi, ↓reduceDIte, happ1]
        exact hvp₁ ⟨i.val, hi⟩
      · have hp1 := happ2 ys₁ ys₂ (D₂.sys.vpPairs ⟨i.val - D₁.numVp, by omega⟩).1
        have hp2 := happ2 ys₁ ys₂ (D₂.sys.vpPairs ⟨i.val - D₁.numVp, by omega⟩).2
        simp only [hi, ↓reduceDIte]
        rw [hp1, hp2]
        exact hvp₂ ⟨i.val - D₁.numVp, by omega⟩

private def exDisjunct {k : ℕ} (D : SystemEqValDisjunct (k + 1)) : SystemEqValDisjunct k where
  dExtra := 1 + D.dExtra
  numEqs := D.numEqs
  numVp := D.numVp
  sys :=
    { sys :=
        { mat := fun r j ↦ D.sys.sys.mat r ⟨j.val, by omega⟩
          rhs := D.sys.sys.rhs }
      vpPairs := fun i ↦
        let p0 := D.sys.vpPairs i
        (⟨p0.1.val, by omega⟩, ⟨p0.2.val, by omega⟩) }

private lemma realize_exDisjunct {k : ℕ} (D : SystemEqValDisjunct (k + 1)) (p : ℕ)
    (xs : Fin k → ℕ) :
    (exDisjunct D).Realize p xs ↔ ∃ z : ℕ, D.Realize p (Fin.snoc xs z) := by
  dsimp only [SystemEqValDisjunct.Realize, exDisjunct]
  have happ : ∀ (z : ℕ) (ys : Fin D.dExtra → ℕ) (idx : Fin ((k + 1) + D.dExtra)),
      Fin.append xs (Fin.append (fun _ : Fin 1 ↦ z) ys) ⟨idx.val, by omega⟩ =
        Fin.append (Fin.snoc xs z) ys idx := by
    intro z ys idx
    by_cases h : idx.val < k
    · have h1 : (⟨idx.val, by omega⟩ : Fin (k + (1 + D.dExtra))) =
          Fin.castAdd _ ⟨idx.val, h⟩ := by ext; simp
      have h2 : idx = Fin.castAdd _ (Fin.castSucc ⟨idx.val, h⟩) := by ext; simp
      rw [h1, Fin.append_left]
      conv_rhs => rw [h2, Fin.append_left, Fin.snoc_castSucc]
    · by_cases hk : idx.val = k
      · have h1 : (⟨idx.val, by omega⟩ : Fin (k + (1 + D.dExtra))) =
            Fin.natAdd k (Fin.castAdd D.dExtra 0) := by ext; simp; omega
        have h2 : idx = Fin.castAdd _ (Fin.last k) := by ext; simp; omega
        rw [h1, Fin.append_right, Fin.append_left]
        conv_rhs => rw [h2, Fin.append_left, Fin.snoc_last]
      · have h1 : (⟨idx.val, by omega⟩ : Fin (k + (1 + D.dExtra))) =
            Fin.natAdd k (Fin.natAdd 1 ⟨idx.val - (k + 1), by omega⟩) := by ext; simp; omega
        have h2 : idx = Fin.natAdd (k + 1) ⟨idx.val - (k + 1), by omega⟩ := by ext; simp; omega
        rw [h1, Fin.append_right, Fin.append_right]
        conv_rhs => rw [h2, Fin.append_right]
  have hassoc : (k + 1) + D.dExtra = k + (1 + D.dExtra) := by omega
  constructor
  · rintro ⟨ys', hlin, hvp⟩
    let z : ℕ := ys' (Fin.castAdd _ 0)
    let ys : Fin D.dExtra → ℕ := fun i ↦ ys' (Fin.natAdd 1 i)
    have hys'_eq : ys' = Fin.append (fun _ : Fin 1 ↦ z) ys := by
      ext i
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
      · fin_cases j; simp [z]
      · simp [ys]
    rw [hys'_eq] at hlin hvp
    refine ⟨z, ys, ⟨fun r ↦ ?_, fun i ↦ ?_⟩⟩
    · have hr := hlin r
      simp only [LinearDiophantineSystem.mulVecInt_def] at hr ⊢
      rw [← hr, ← sum_fin_cast hassoc]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcast_eq : Fin.cast hassoc j = ⟨j.val, by omega⟩ := by ext; simp
      rw [hcast_eq, happ]
    · have hi := hvp i
      rw [happ, happ] at hi
      exact hi
  · rintro ⟨z, ys, hlin, hvp⟩
    refine ⟨Fin.append (fun _ : Fin 1 ↦ z) ys, ⟨fun r ↦ ?_, fun i ↦ ?_⟩⟩
    · simp only [LinearDiophantineSystem.mulVecInt_def]
      rw [← hlin r]
      simp only [LinearDiophantineSystem.mulVecInt_def]
      rw [← sum_fin_cast hassoc]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcast_eq : Fin.cast hassoc j = ⟨j.val, by omega⟩ := by ext; simp
      rw [hcast_eq, happ]
    · rw [happ, happ]
      exact hvp i

/-- Every positive existential formula is equivalent to a finite disjunction of
`SystemEqValDisjunct` systems. -/
theorem exists_list_systemEqVal_of_isPosExistential {k : ℕ}
    (φ : BuchiRelFormula k) (hpos : φ.IsPosExistential) :
    ∃ L : List (SystemEqValDisjunct k), ∀ (p : ℕ) (xs : Fin k → ℕ),
      φ.Realize p xs ↔ ∃ D ∈ L, D.Realize p xs := by
  induction hpos with
  | falsum => exact ⟨[], fun _ _ ↦ by simp⟩
  | verum =>
    exact ⟨[emptyDisjunct _], fun p xs ↦ by simp [realize_emptyDisjunct]⟩
  | eq t₁ t₂ =>
    exact ⟨[eqDisjunct t₁ t₂], fun p xs ↦ by simp [realize_eqDisjunct]⟩
  | vpRel t₁ t₂ =>
    exact ⟨[vpDisjunct t₁ t₂], fun p xs ↦ by simp [realize_vpDisjunct]⟩
  | and _ _ ih₁ ih₂ =>
    obtain ⟨L₁, h₁⟩ := ih₁
    obtain ⟨L₂, h₂⟩ := ih₂
    refine ⟨(L₁ ×ˢ L₂).map fun pair ↦ andDisjunct pair.1 pair.2, fun p xs ↦ ?_⟩
    simp only [BuchiRelFormula.realize_and, h₁, h₂, List.mem_map, List.mem_product, Prod.exists]
    constructor
    · rintro ⟨⟨D₁, hD₁, hr₁⟩, ⟨D₂, hD₂, hr₂⟩⟩
      exact ⟨andDisjunct D₁ D₂, ⟨D₁, D₂, ⟨hD₁, hD₂⟩, rfl⟩,
        (realize_andDisjunct D₁ D₂ p xs).mpr ⟨hr₁, hr₂⟩⟩
    · rintro ⟨_, ⟨D₁, D₂, ⟨hD₁, hD₂⟩, rfl⟩, hr⟩
      obtain ⟨hr₁, hr₂⟩ := (realize_andDisjunct D₁ D₂ p xs).mp hr
      exact ⟨⟨D₁, hD₁, hr₁⟩, ⟨D₂, hD₂, hr₂⟩⟩
  | or _ _ ih₁ ih₂ =>
    obtain ⟨L₁, h₁⟩ := ih₁
    obtain ⟨L₂, h₂⟩ := ih₂
    refine ⟨L₁ ++ L₂, fun p xs ↦ ?_⟩
    simp only [BuchiRelFormula.realize_or, h₁, h₂, List.mem_append]
    constructor
    · rintro (⟨D, hD, hr⟩ | ⟨D, hD, hr⟩)
      · exact ⟨D, Or.inl hD, hr⟩
      · exact ⟨D, Or.inr hD, hr⟩
    · rintro ⟨D, hD | hD, hr⟩
      · exact Or.inl ⟨D, hD, hr⟩
      · exact Or.inr ⟨D, hD, hr⟩
  | ex _ ih =>
    obtain ⟨L, hL⟩ := ih
    refine ⟨L.map exDisjunct, fun p xs ↦ ?_⟩
    simp only [BuchiRelFormula.realize_ex, hL, List.mem_map]
    constructor
    · rintro ⟨z, D, hD, hr⟩
      exact ⟨exDisjunct D, ⟨D, hD, rfl⟩, (realize_exDisjunct D p xs).mpr ⟨z, hr⟩⟩
    · rintro ⟨_, ⟨D, hD, rfl⟩, hr⟩
      obtain ⟨z, hr'⟩ := (realize_exDisjunct D p xs).mp hr
      exact ⟨z, D, hD, hr'⟩

/-! ### 3. Unary $\Sigma_1$-Sets as Finite Unions of Automaton Projections -/

/-- Projection language $\pi_0(L(A(S_V)))$ of words in $\Sigma_p^*$ obtained by projecting
accepting runs of `S.toDFA p` onto coordinate `0`. -/
def SystemEqVal.projZeroLang {m d ℓ : ℕ} (S : SystemEqVal m (1 + d) ℓ) (p : ℕ) :
    Language (Fin p) :=
  {u : List (Fin p) | ∃ w ∈ (S.toDFA p).accepts, w.map (· 0) = u}

private lemma evalWordMSD_cons_zero (p : ℕ) (u : List (Fin p)) (hp0 : 0 < p) :
    evalWordMSD p (⟨0, hp0⟩ :: u) = evalWordMSD p u := by
  rw [evalWordMSD_cons]; simp

private lemma evalTupleMSD_cons_zero (p : ℕ) {d : ℕ} (w : List (Fin d → Fin p)) (hp0 : 0 < p) :
    evalTupleMSD p ((fun _ ↦ ⟨0, hp0⟩) :: w) = evalTupleMSD p w := by
  funext j
  change evalWordMSD p ((⟨0, hp0⟩ :: w.map (· j))) = evalWordMSD p (w.map (· j))
  exact evalWordMSD_cons_zero p _ hp0

/-- Prepending a zero digit preserves membership in `S.projZeroLang p` (`2 ≤ p`). -/
theorem SystemEqVal.projZeroLang_cons_zero {m d ℓ : ℕ} (S : SystemEqVal m (1 + d) ℓ)
    {p : ℕ} (hp : 2 ≤ p) (u : List (Fin p)) (hu : u ∈ S.projZeroLang p) :
    ⟨0, by omega⟩ :: u ∈ S.projZeroLang p := by
  obtain ⟨w, hw, rfl⟩ := hu
  rw [S.mem_toDFA_accepts_iff hp] at hw
  refine ⟨(fun _ ↦ ⟨0, by omega⟩) :: w, (S.mem_toDFA_accepts_iff hp _).mpr ?_, rfl⟩
  rwa [evalTupleMSD_cons_zero p w (by omega)]

private lemma exists_isQF_of_isPiZero {k : ℕ} {φ : BuchiRelFormula k} (h : φ.IsPi 0) :
    φ.IsQF := by
  cases h with
  | of_qf hqf => exact hqf

private def castFormula {n m : ℕ} (h : n = m) (ψ : BuchiRelFormula n) : BuchiRelFormula m :=
  h ▸ ψ

private lemma isQF_castFormula {n m : ℕ} (h : n = m) (ψ : BuchiRelFormula n) :
    (castFormula h ψ).IsQF ↔ ψ.IsQF := by
  subst h; rfl

private lemma realize_castFormula {n m : ℕ} (h : n = m) (ψ : BuchiRelFormula n) (p : ℕ)
    (xs : Fin m → ℕ) :
    (castFormula h ψ).Realize p xs ↔ ψ.Realize p (xs ∘ Fin.cast h) := by
  subst h; rfl

private lemma exists_exPrefix_isQF_of_isSigmaOne :
    ∀ {k : ℕ} {φ : BuchiRelFormula k}, φ.IsSigma 1 →
      ∃ (m : ℕ) (ψ : BuchiRelFormula (k + m)), ψ.IsQF ∧
        ∀ (p : ℕ) (xs : Fin k → ℕ),
          φ.Realize p xs ↔ ∃ ys : Fin m → ℕ, ψ.Realize p (Fin.append xs ys)
  | k, φ, .of_qf hqf =>
    ⟨0, φ, hqf, fun p xs ↦ by
      constructor
      · intro h; refine ⟨Fin.elim0, ?_⟩; convert h; ext i
        exact Fin.addCases (fun j ↦ by simp) (fun j ↦ Fin.elim0 j) i
      · rintro ⟨ys, h⟩; convert h; ext i
        exact (Fin.append_left xs ys i).symm⟩
  | k, φ, .of_pi hpi =>
    ⟨0, φ, exists_isQF_of_isPiZero hpi, fun p xs ↦ by
      constructor
      · intro h; refine ⟨Fin.elim0, ?_⟩; convert h; ext i
        exact Fin.addCases (fun j ↦ by simp) (fun j ↦ Fin.elim0 j) i
      · rintro ⟨ys, h⟩; convert h; ext i
        exact (Fin.append_left xs ys i).symm⟩
  | k, .ex φ₀, .ex hsig => by
    obtain ⟨m, ψ, hqf, hreal⟩ := exists_exPrefix_isQF_of_isSigmaOne hsig
    have hassoc : (k + 1) + m = k + (1 + m) := by omega
    refine ⟨1 + m, castFormula hassoc ψ, (isQF_castFormula hassoc ψ).mpr hqf, fun p xs ↦ ?_⟩
    simp only [BuchiRelFormula.realize_ex, hreal, realize_castFormula]
    constructor
    · rintro ⟨z, ys, h⟩
      refine ⟨Fin.append (fun _ : Fin 1 ↦ z) ys, ?_⟩
      convert h using 1
      ext i
      simp only [Function.comp_apply]
      by_cases hlt : i.val < k
      · have h1 : Fin.cast hassoc i = Fin.castAdd _ ⟨i.val, hlt⟩ := by ext; simp
        have h2 : i = Fin.castAdd _ (Fin.castSucc ⟨i.val, hlt⟩) := by ext; simp
        rw [h1, Fin.append_left]
        conv_rhs => rw [h2, Fin.append_left, Fin.snoc_castSucc]
      · by_cases hk : i.val = k
        · have h1 : Fin.cast hassoc i = Fin.natAdd k (Fin.castAdd m 0) := by ext; simp; omega
          have h2 : i = Fin.castAdd _ (Fin.last k) := by ext; simp; omega
          rw [h1, Fin.append_right, Fin.append_left]
          conv_rhs => rw [h2, Fin.append_left, Fin.snoc_last]
        · have h1 : Fin.cast hassoc i =
              Fin.natAdd k (Fin.natAdd 1 ⟨i.val - (k + 1), by omega⟩) := by ext; simp; omega
          have h2 : i = Fin.natAdd (k + 1) ⟨i.val - (k + 1), by omega⟩ := by ext; simp; omega
          rw [h1, Fin.append_right, Fin.append_right]
          conv_rhs => rw [h2, Fin.append_right]
    · rintro ⟨ys', h⟩
      refine ⟨ys' (Fin.castAdd _ 0), fun i ↦ ys' (Fin.natAdd 1 i), ?_⟩
      convert h using 1
      ext i
      simp only [Function.comp_apply]
      by_cases hlt : i.val < k
      · have hrhs : Fin.append xs ys' (Fin.cast hassoc i) = xs ⟨i.val, hlt⟩ := by
          have h2 : Fin.cast hassoc i = Fin.castAdd _ ⟨i.val, hlt⟩ := by ext; simp
          rw [h2, Fin.append_left]
        have hlhs : Fin.append (Fin.snoc xs (ys' (Fin.castAdd m 0)))
            (fun j ↦ ys' (Fin.natAdd 1 j)) i = xs ⟨i.val, hlt⟩ := by
          have h1 : i = Fin.castAdd _ (Fin.castSucc ⟨i.val, hlt⟩) := by ext; simp
          conv_lhs => rw [h1]
          rw [Fin.append_left, Fin.snoc_castSucc]
        exact hlhs.trans hrhs.symm
      · by_cases hk : i.val = k
        · have hrhs : Fin.append xs ys' (Fin.cast hassoc i) = ys' (Fin.castAdd m 0) := by
            have h2 : Fin.cast hassoc i = Fin.natAdd k (Fin.castAdd m 0) := by ext; simp; omega
            rw [h2, Fin.append_right]
          have hlhs : Fin.append (Fin.snoc xs (ys' (Fin.castAdd m 0)))
              (fun j ↦ ys' (Fin.natAdd 1 j)) i = ys' (Fin.castAdd m 0) := by
            have h1 : i = Fin.castAdd _ (Fin.last k) := by ext; simp; omega
            conv_lhs => rw [h1]
            rw [Fin.append_left, Fin.snoc_last]
          exact hlhs.trans hrhs.symm
        · have hrhs : Fin.append xs ys' (Fin.cast hassoc i) =
              ys' (Fin.natAdd 1 ⟨i.val - (k + 1), by omega⟩) := by
            have h2 : Fin.cast hassoc i =
                Fin.natAdd k (Fin.natAdd 1 ⟨i.val - (k + 1), by omega⟩) := by ext; simp; omega
            rw [h2, Fin.append_right]
          have hlhs : Fin.append (Fin.snoc xs (ys' (Fin.castAdd m 0)))
              (fun j ↦ ys' (Fin.natAdd 1 j)) i =
              ys' (Fin.natAdd 1 ⟨i.val - (k + 1), by omega⟩) := by
            have h1 : i = Fin.natAdd (k + 1) ⟨i.val - (k + 1), by omega⟩ := by ext; simp; omega
            conv_lhs => rw [h1]
            rw [Fin.append_right]
          exact hlhs.trans hrhs.symm

private def liftDisjunct1 (m : ℕ) (D : SystemEqValDisjunct (1 + m)) : SystemEqValDisjunct 1 where
  dExtra := m + D.dExtra
  numEqs := D.numEqs
  numVp := D.numVp
  sys :=
    { sys :=
        { mat := fun r j ↦ D.sys.sys.mat r ⟨j.val, by omega⟩
          rhs := D.sys.sys.rhs }
      vpPairs := fun i ↦
        let p0 := D.sys.vpPairs i
        (⟨p0.1.val, by omega⟩, ⟨p0.2.val, by omega⟩) }

private lemma realize_liftDisjunct1 (m : ℕ) (D : SystemEqValDisjunct (1 + m)) (p : ℕ) (x : ℕ) :
    (liftDisjunct1 m D).Realize p ![x] ↔ ∃ ys : Fin m → ℕ, D.Realize p (Fin.append ![x] ys) := by
  dsimp only [SystemEqValDisjunct.Realize, liftDisjunct1]
  have happ : ∀ (ys : Fin m → ℕ) (zs : Fin D.dExtra → ℕ) (idx : Fin ((1 + m) + D.dExtra)),
      Fin.append ![x] (Fin.append ys zs) ⟨idx.val, by omega⟩ =
        Fin.append (Fin.append ![x] ys) zs idx := by
    intro ys zs idx
    by_cases h0 : idx.val = 0
    · have h1 : (⟨idx.val, by omega⟩ : Fin (1 + (m + D.dExtra))) = Fin.castAdd _ 0 := by
        ext; simp [h0]
      have h2 : idx = Fin.castAdd _ (Fin.castAdd m 0) := by ext; simp [h0]
      rw [h1, Fin.append_left, h2, Fin.append_left, Fin.append_left]
    · by_cases h1 : idx.val < 1 + m
      · have ha : (⟨idx.val, by omega⟩ : Fin (1 + (m + D.dExtra))) =
            Fin.natAdd 1 (Fin.castAdd D.dExtra ⟨idx.val - 1, by omega⟩) := by ext; simp; omega
        have hb : idx = Fin.castAdd _ (Fin.natAdd 1 ⟨idx.val - 1, by omega⟩) := by
          ext; simp; omega
        rw [ha, Fin.append_right, Fin.append_left]
        conv_rhs => rw [hb, Fin.append_left, Fin.append_right]
      · have ha : (⟨idx.val, by omega⟩ : Fin (1 + (m + D.dExtra))) =
            Fin.natAdd 1 (Fin.natAdd m ⟨idx.val - (1 + m), by omega⟩) := by ext; simp; omega
        have hb : idx = Fin.natAdd (1 + m) ⟨idx.val - (1 + m), by omega⟩ := by ext; simp; omega
        rw [ha, Fin.append_right, Fin.append_right]
        conv_rhs => rw [hb, Fin.append_right]
  have hassoc : (1 + m) + D.dExtra = 1 + (m + D.dExtra) := by omega
  constructor
  · rintro ⟨yz, hlin, hvp⟩
    let ys : Fin m → ℕ := fun i ↦ yz (Fin.castAdd _ i)
    let zs : Fin D.dExtra → ℕ := fun i ↦ yz (Fin.natAdd m i)
    have hyz_eq : yz = Fin.append ys zs := by
      ext i
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
      · simp [ys]
      · simp [zs]
    rw [hyz_eq] at hlin hvp
    refine ⟨ys, zs, ⟨fun r ↦ ?_, fun i ↦ ?_⟩⟩
    · have hr := hlin r
      simp only [LinearDiophantineSystem.mulVecInt_def] at hr ⊢
      rw [← hr, ← sum_fin_cast hassoc]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcast_eq : Fin.cast hassoc j = ⟨j.val, by omega⟩ := by ext; simp
      rw [hcast_eq, happ]
    · have hi := hvp i
      rw [happ, happ] at hi
      exact hi
  · rintro ⟨ys, zs, hlin, hvp⟩
    refine ⟨Fin.append ys zs, ⟨fun r ↦ ?_, fun i ↦ ?_⟩⟩
    · simp only [LinearDiophantineSystem.mulVecInt_def]
      rw [← hlin r]
      simp only [LinearDiophantineSystem.mulVecInt_def]
      rw [← sum_fin_cast hassoc]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcast_eq : Fin.cast hassoc j = ⟨j.val, by omega⟩ := by ext; simp
      rw [hcast_eq, happ]
    · rw [happ, happ]
      exact hvp i

/-- Every unary $\Sigma_1$-formula `φ : BuchiRelFormula 1` defines (`2 ≤ p`) a finite union of
MSD projections `evalLangMSD p (S_i.projZeroLang p)` of `SystemEqVal` automata. -/
theorem exists_fin_systemEqVal_of_isSigmaOne {p : ℕ} (hp : 2 ≤ p)
    (φ : BuchiRelFormula 1) (hsig : φ.IsSigma 1) :
    ∃ (N : ℕ) (D : Fin N → SystemEqValDisjunct 1),
      {x : ℕ | φ.Realize p ![x]} =
        ⋃ i : Fin N, evalLangMSD p ((D i).sys.projZeroLang p) := by
  obtain ⟨m, ψ, hqf, hreal_ex⟩ := exists_exPrefix_isQF_of_isSigmaOne hsig
  obtain ⟨⟨ψ_pos, hpos, hreal_pos⟩, _⟩ := exists_isPosExistential_of_isQF hp ψ hqf
  obtain ⟨L, hL⟩ := exists_list_systemEqVal_of_isPosExistential ψ_pos hpos
  let L₁ : List (SystemEqValDisjunct 1) := L.map (liftDisjunct1 m)
  refine ⟨L₁.length, fun i ↦ L₁[i], ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, SystemEqVal.projZeroLang]
  rw [hreal_ex]
  have hex_L₁ : (∃ ys : Fin m → ℕ, ψ.Realize p (Fin.append ![x] ys)) ↔
      ∃ idx : Fin L₁.length, L₁[idx].Realize p ![x] := by
    simp only [← hreal_pos, hL, List.mem_iff_getElem]
    constructor
    · rintro ⟨ys, _, ⟨i, hi, rfl⟩, hreal⟩
      refine ⟨⟨i, by simpa [L₁] using hi⟩, ?_⟩
      simpa [L₁] using (realize_liftDisjunct1 m L[i] p x).mpr ⟨ys, hreal⟩
    · rintro ⟨idx, hreal⟩
      have hi : idx.val < L.length := by simpa [L₁] using idx.isLt
      have hreal' : (liftDisjunct1 m L[idx.val]).Realize p ![x] := by
        simpa [L₁] using hreal
      obtain ⟨ys, hreal''⟩ := (realize_liftDisjunct1 m L[idx.val] p x).mp hreal'
      exact ⟨ys, L[idx.val], ⟨idx.val, hi, rfl⟩, hreal''⟩
  rw [hex_L₁]
  refine exists_congr fun idx ↦ ?_
  dsimp only [SystemEqValDisjunct.Realize]
  constructor
  · rintro ⟨zs, hsol⟩
    set tup : Fin (1 + L₁[idx].dExtra) → ℕ := Fin.append ![x] zs
    have htup0 : tup 0 = x := rfl
    let M_bd : ℕ := 1 + Finset.univ.sup tup
    have hlt_pow : ∀ j : Fin (1 + L₁[idx].dExtra), tup j < p ^ M_bd := fun j ↦ by
      calc tup j ≤ Finset.univ.sup tup := Finset.le_sup (Finset.mem_univ j)
        _ < M_bd := by dsimp only [M_bd]; omega
        _ ≤ p ^ M_bd := (Nat.lt_pow_self (by omega : 1 < p)).le
    obtain ⟨w, _, hw_eval⟩ := exists_evalTupleMSD_eq_of_forall_lt_pow hp hlt_pow
    refine ⟨w.map (· 0), ⟨w, (L₁[idx].sys.mem_toDFA_accepts_iff hp w).mpr ?_, rfl⟩, ?_⟩
    · rw [hw_eval]; exact hsol
    · have h0 := congrFun hw_eval 0
      change evalWordMSD p (w.map (· 0)) = x
      rwa [← htup0]
  · rintro ⟨u, ⟨w, hw_acc, rfl⟩, rfl⟩
    rw [L₁[idx].sys.mem_toDFA_accepts_iff hp] at hw_acc
    let tup := evalTupleMSD p w
    let zs : Fin L₁[idx].dExtra → ℕ := fun j ↦ tup (Fin.natAdd 1 j)
    have htup_eq : tup = Fin.append ![evalWordMSD p (w.map (· 0))] zs := by
      ext j
      by_cases h0 : j.val = 0
      · have hj : j = Fin.castAdd _ 0 := by ext; simp [h0]
        rw [hj, Fin.append_left]; rfl
      · have hj : j = Fin.natAdd 1 ⟨j.val - 1, by omega⟩ := by ext; simp; omega
        rw [hj, Fin.append_right]
    change L₁[idx].sys.Solves p tup at hw_acc
    rw [htup_eq] at hw_acc
    exact ⟨zs, hw_acc⟩

end Papers.arxiv_2010_12892


