module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christoph Haase, Jakub Różycki, "On the Expressiveness of Büchi Arithmetic", arXiv:2010.12892
(v3), https://arxiv.org/abs/2010.12892. Original paper copyright (c) 2020 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Computability.Automata.PolyGrowth
public import Papers.arxiv_2010_12892.BuchiSyntax

import Mathlib.Data.Finset.Sort
import Mathlib.ModelTheory.Arithmetic.Presburger.Definability

/-!
# Existential Büchi Formulas for Power Shifts, Kleene Stars, and Shifted Powers

Formalizes the building blocks of Section 5 (*Existential Büchi arithmetic defines regular
languages of polynomial growth*, lines 884–996 and 1038–1048 of `main.tex`, `arXiv:2010.12892v3`)
of Haase and Różycki (2021):
- The class $\mathbf{PREG}_p$ (`pregSet p`) of base-`p` numerical encodings of regular languages
  of polynomial growth.
- Prenex positive existential combinators (`prenexAnd`, `prenexOr`, `prenexDisjList`) preserving
  both `BuchiRelFormula.IsPosExistential` and `BuchiRelFormula.IsSigma 1`.
- Existential Büchi formulas for the next-power relation $W_p(x, y)$ (`nextPowFormula`), the
  periodic power-shift relation $S_\ell(x, y)$ (`powerShiftPeriodFormula`), the ultimately
  periodic power-shift relation $S_U(x, y)$ (`powerShiftUPFormula`, Lemma 6
  `definableSigma1_powerShiftUP`), single-word Kleene stars $\Phi_{w^*}(x)$ (`wordStarFormula`,
  Lemma 7 `definableSigma1_evalWordStar`), shifted positive powers $\Phi_{U, w^+}(x)$
  (`wordPlusZerosUPFormula`, Lemma 8 `definableSigma1_evalWordPlusZerosUP`), and prefix
  concatenation (`prefixConcatFormula`).
- Compiling witnesses (`erratum_sourcePhi_UwPlus`, `erratum_sourcePhi_kplus1`) to the off-by-`p`
  exponent slips in the source formulas for $\Phi_{U, w^+}(x)$ (line 990) and $\Phi_{k+1}(x)$
  (lines 1044–1045).

## Main declarations

- `Papers.arxiv_2010_12892.pregSet`, `Papers.arxiv_2010_12892.mem_pregSet_iff`.
- `Papers.arxiv_2010_12892.nextPowFormula`, `Papers.arxiv_2010_12892.realize_nextPowFormula`,
  `Papers.arxiv_2010_12892.powerShiftPeriodFormula`,
  `Papers.arxiv_2010_12892.realize_powerShiftPeriodFormula`,
  `Papers.arxiv_2010_12892.powerShiftUPFormula`,
  `Papers.arxiv_2010_12892.realize_powerShiftUPFormula`,
  `Papers.arxiv_2010_12892.definableSigma1_powerShiftUP`.
- `Papers.arxiv_2010_12892.wordStarFormula`, `Papers.arxiv_2010_12892.realize_wordStarFormula`,
  `Papers.arxiv_2010_12892.definableSigma1_evalWordStar`,
  `Papers.arxiv_2010_12892.wordPlusZerosUPFormula`,
  `Papers.arxiv_2010_12892.realize_wordPlusZerosUPFormula`,
  `Papers.arxiv_2010_12892.definableSigma1_evalWordPlusZerosUP`,
  `Papers.arxiv_2010_12892.prefixConcatFormula`.
- `Papers.arxiv_2010_12892.erratum_sourcePhi_UwPlus`,
  `Papers.arxiv_2010_12892.erratum_sourcePhi_kplus1`.

## Source correspondence

- `main.tex` (`arXiv:2010.12892v3`, Section 5, lines 884–996 and 1038–1048):
  Lemma 6 (lines 939–942), Lemma 7 (`lem:w-star`, lines 954–957), and Lemma 8 (lines 975–979).

## Formalization notes

- In Section 5 (proof of Lemma 8, line 990), the formula $\Phi_{U, w^+}(x)$ specifies
  $t = p^{|w_0| + 1} \cdot s$ instead of $t = p^{|w_0|} \cdot s$, which fails for $p = 2$,
  $w = [1, 0]$ ($|w_0| = 1$), $U = \{0\}$, and $x = \llbracket [1, 0] \rrbracket_2 = 2$ (where
  $s = 1$ and $t = V_2(2) = 2 \neq 2^2 \cdot 1 = 4$). Proved as `erratum_sourcePhi_UwPlus` and
  amended in `wordPlusZerosUPFormula`.
- In Section 5 (proof of Proposition 2, lines 1044–1045), the inductive step formula
  $\Phi_{k+1}(x)$ specifies $x = y + p \cdot z \cdot \llbracket v_0 \rrbracket_p$ instead of
  $x = y + z \cdot \llbracket v_0 \rrbracket_p$, which fails for $p = 2$, $v_0 = [1]$,
  $N = \{[1]\}$, and $x = \llbracket [1, 1] \rrbracket_2 = 3$ (where $y = 1$, $s = 2$, $z = 2$,
  and $1 + 2 \cdot 2 \cdot 1 = 5 \neq 3$). Proved as `erratum_sourcePhi_kplus1` and amended in
  `prefixConcatFormula`.
-/

@[expose] public section


namespace Papers.arxiv_2010_12892

open scoped Computability Pointwise

/-! ### 1. The Class $\mathbf{PREG}_p$ -/

/-- $\mathbf{PREG}_p$: the class of base-`p` numerical encodings $\llbracket L \rrbracket_p$ of
regular languages $L \subseteq \Sigma_p^*$ of polynomial growth. -/
def pregSet (p : ℕ) : Set (Set ℕ) :=
  {evalLangMSD p L | (L : Language (Fin p)) (_ : L.IsRegular) (_ : L.HasPolyGrowth)}

@[simp, grind =] theorem mem_pregSet_iff (p : ℕ) (M : Set ℕ) :
    M ∈ pregSet p ↔
      ∃ L : Language (Fin p), L.IsRegular ∧ L.HasPolyGrowth ∧ evalLangMSD p L = M := by
  simp only [pregSet, Set.mem_ofPred_eq]
  exact ⟨fun ⟨L, h1, h2, h3⟩ ↦ ⟨L, h1, h2, h3⟩, fun ⟨L, h1, h2, h3⟩ ↦ ⟨L, h1, h2, h3⟩⟩

/-! ### 2. Prenex Positive Existential Combinators -/

/-- Reindexes the variables of a linear term along `ρ : Fin n → Fin n'`. -/
def liftTermGen {n n' : ℕ} (ρ : Fin n → Fin n') (t : LinTerm n) : LinTerm n' where
  const := t.const
  coeff j := ∑ i : Fin n, if ρ i = j then t.coeff i else 0

private lemma eval_liftTermGen {n n' : ℕ} (ρ : Fin n → Fin n') (t : LinTerm n)
    (xs : Fin n' → ℕ) :
    (liftTermGen ρ t).eval xs = t.eval (xs ∘ ρ) := by
  simp only [LinTerm.eval_def, liftTermGen, Function.comp_apply, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- Extends a variable map `Fin n → Fin n'` by mapping `Fin.last n` to `Fin.last n'`. -/
def liftIdx {n n' : ℕ} (ρ : Fin n → Fin n') : Fin (n + 1) → Fin (n' + 1) :=
  Fin.lastCases (Fin.last n') (fun i ↦ (ρ i).castSucc)

private lemma snoc_comp_liftIdx {n n' : ℕ} (ρ : Fin n → Fin n') (xs : Fin n' → ℕ) (w : ℕ) :
    Fin.snoc xs w ∘ liftIdx ρ = Fin.snoc (xs ∘ ρ) w := by
  ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [liftIdx]

/-- Reindexes free variables in a `BuchiRelFormula n` along `ρ : Fin n → Fin n'`. -/
def liftFormulaGen : ∀ {n n' : ℕ}, (Fin n → Fin n') → BuchiRelFormula n → BuchiRelFormula n'
  | _, _, _, .falsum => .falsum
  | _, _, _, .verum => .verum
  | _, _, ρ, .eq t₁ t₂ => .eq (liftTermGen ρ t₁) (liftTermGen ρ t₂)
  | _, _, ρ, .vpRel t₁ t₂ => .vpRel (liftTermGen ρ t₁) (liftTermGen ρ t₂)
  | _, _, ρ, .not φ => .not (liftFormulaGen ρ φ)
  | _, _, ρ, .and φ ψ => .and (liftFormulaGen ρ φ) (liftFormulaGen ρ ψ)
  | _, _, ρ, .or φ ψ => .or (liftFormulaGen ρ φ) (liftFormulaGen ρ ψ)
  | _, _, ρ, .imp φ ψ => .imp (liftFormulaGen ρ φ) (liftFormulaGen ρ ψ)
  | _, _, ρ, .ex φ => .ex (liftFormulaGen (liftIdx ρ) φ)
  | _, _, ρ, .all φ => .all (liftFormulaGen (liftIdx ρ) φ)

private lemma realize_liftFormulaGen (p : ℕ) :
    ∀ {n n' : ℕ} (ρ : Fin n → Fin n') (φ : BuchiRelFormula n) (xs : Fin n' → ℕ),
      (liftFormulaGen ρ φ).Realize p xs ↔ φ.Realize p (xs ∘ ρ)
  | _, _, _, .falsum, _ => Iff.rfl
  | _, _, _, .verum, _ => Iff.rfl
  | _, _, ρ, .eq _ _, xs => by simp [liftFormulaGen, eval_liftTermGen]
  | _, _, ρ, .vpRel _ _, xs => by simp [liftFormulaGen, eval_liftTermGen]
  | _, _, ρ, .not φ, xs => by simp [liftFormulaGen, realize_liftFormulaGen p ρ φ xs]
  | _, _, ρ, .and φ ψ, xs => by
    simp [liftFormulaGen, realize_liftFormulaGen p ρ φ xs, realize_liftFormulaGen p ρ ψ xs]
  | _, _, ρ, .or φ ψ, xs => by
    simp [liftFormulaGen, realize_liftFormulaGen p ρ φ xs, realize_liftFormulaGen p ρ ψ xs]
  | _, _, ρ, .imp φ ψ, xs => by
    simp [liftFormulaGen, realize_liftFormulaGen p ρ φ xs, realize_liftFormulaGen p ρ ψ xs]
  | _, _, ρ, .ex φ, xs => by
    simp only [liftFormulaGen, BuchiRelFormula.realize_ex]
    exact exists_congr fun w ↦ by rw [realize_liftFormulaGen, snoc_comp_liftIdx]
  | _, _, ρ, .all φ, xs => by
    simp only [liftFormulaGen, BuchiRelFormula.realize_all]
    exact forall_congr' fun w ↦ by rw [realize_liftFormulaGen, snoc_comp_liftIdx]

/-- Weakens a `BuchiRelFormula k` to `BuchiRelFormula (k + 1)` by adding a dummy last variable. -/
def weakenFormula {k : ℕ} (φ : BuchiRelFormula k) : BuchiRelFormula (k + 1) :=
  liftFormulaGen Fin.castSucc φ

@[simp, grind =] theorem realize_weakenFormula (p : ℕ) {k : ℕ} (φ : BuchiRelFormula k)
    (xs : Fin k → ℕ) (z : ℕ) :
    (weakenFormula φ).Realize p (Fin.snoc xs z) ↔ φ.Realize p xs := by
  rw [weakenFormula, realize_liftFormulaGen]
  have hcomp : Fin.snoc xs z ∘ Fin.castSucc = xs := by ext i; simp
  rw [hcomp]

/-- Lifts a unary formula `BuchiRelFormula 1` to `BuchiRelFormula (k + 1)` acting on the last
variable `Fin.last k`. -/
def liftVarZero (k : ℕ) (ψ : BuchiRelFormula 1) : BuchiRelFormula (k + 1) :=
  liftFormulaGen (fun _ ↦ Fin.last k) ψ

theorem realize_liftVarZero (p k : ℕ) (ψ : BuchiRelFormula 1) (xs : Fin k → ℕ) (y : ℕ) :
    (liftVarZero k ψ).Realize p (Fin.snoc xs y) ↔ ψ.Realize p ![y] := by
  rw [liftVarZero, realize_liftFormulaGen]
  have hcomp : (Fin.snoc xs y ∘ fun _ : Fin 1 ↦ Fin.last k) = ![y] := by ext i; fin_cases i; simp
  rw [hcomp]

/-- Prenex positive existential relational Büchi formulas: a block of existential quantifiers
preceding a quantifier-free positive (negation- and implication-free) matrix. -/
inductive IsPrenexPosEx : ∀ {k : ℕ}, BuchiRelFormula k → Prop
  | of_qf {k : ℕ} {φ : BuchiRelFormula k} (hqf : φ.IsQF) (hpos : φ.IsPosExistential) :
      IsPrenexPosEx φ
  | ex {k : ℕ} {φ : BuchiRelFormula (k + 1)} (h : IsPrenexPosEx φ) : IsPrenexPosEx (.ex φ)

private lemma isQF_liftFormulaGen :
    ∀ {n n' : ℕ} (ρ : Fin n → Fin n') {φ : BuchiRelFormula n},
      φ.IsQF → (liftFormulaGen ρ φ).IsQF
  | _, _, _, .falsum, _ => .falsum
  | _, _, _, .verum, _ => .verum
  | _, _, _, .eq _ _, _ => .eq _ _
  | _, _, _, .vpRel _ _, _ => .vpRel _ _
  | _, _, ρ, .not _, .not h => .not (isQF_liftFormulaGen ρ h)
  | _, _, ρ, .and _ _, .and h₁ h₂ => .and (isQF_liftFormulaGen ρ h₁) (isQF_liftFormulaGen ρ h₂)
  | _, _, ρ, .or _ _, .or h₁ h₂ => .or (isQF_liftFormulaGen ρ h₁) (isQF_liftFormulaGen ρ h₂)
  | _, _, ρ, .imp _ _, .imp h₁ h₂ => .imp (isQF_liftFormulaGen ρ h₁) (isQF_liftFormulaGen ρ h₂)

private lemma isPosEx_liftFormulaGen :
    ∀ {n n' : ℕ} (ρ : Fin n → Fin n') {φ : BuchiRelFormula n},
      φ.IsPosExistential → (liftFormulaGen ρ φ).IsPosExistential
  | _, _, _, .falsum, _ => .falsum
  | _, _, _, .verum, _ => .verum
  | _, _, _, .eq _ _, _ => .eq _ _
  | _, _, _, .vpRel _ _, _ => .vpRel _ _
  | _, _, ρ, .and _ _, .and h₁ h₂ =>
    .and (isPosEx_liftFormulaGen ρ h₁) (isPosEx_liftFormulaGen ρ h₂)
  | _, _, ρ, .or _ _, .or h₁ h₂ => .or (isPosEx_liftFormulaGen ρ h₁) (isPosEx_liftFormulaGen ρ h₂)
  | _, _, ρ, .ex _, .ex h => .ex (isPosEx_liftFormulaGen (liftIdx ρ) h)

private lemma isPrenexPosEx_liftFormulaGen {n n' : ℕ} (ρ : Fin n → Fin n') :
    ∀ {φ : BuchiRelFormula n}, IsPrenexPosEx φ → IsPrenexPosEx (liftFormulaGen ρ φ)
  | _, .of_qf hqf hpos => .of_qf (isQF_liftFormulaGen ρ hqf) (isPosEx_liftFormulaGen ρ hpos)
  | _, .ex h => .ex (isPrenexPosEx_liftFormulaGen (liftIdx ρ) h)

theorem isPrenexPosEx_liftVarZero (k : ℕ) {ψ : BuchiRelFormula 1} (h : IsPrenexPosEx ψ) :
    IsPrenexPosEx (liftVarZero k ψ) := isPrenexPosEx_liftFormulaGen _ h

theorem IsPrenexPosEx.weaken {k : ℕ} {φ : BuchiRelFormula k} (h : IsPrenexPosEx φ) :
    IsPrenexPosEx (weakenFormula φ) := isPrenexPosEx_liftFormulaGen _ h

theorem IsPrenexPosEx.isPosExistential :
    ∀ {k : ℕ} {φ : BuchiRelFormula k}, IsPrenexPosEx φ → φ.IsPosExistential
  | _, _, .of_qf _ hpos => hpos
  | _, _, .ex h => .ex h.isPosExistential

theorem IsPrenexPosEx.isSigmaOne :
    ∀ {k : ℕ} {φ : BuchiRelFormula k}, IsPrenexPosEx φ → φ.IsSigma 1
  | _, _, .of_qf hqf _ => .of_qf hqf
  | _, _, .ex h => .ex h.isSigmaOne

/-- Helper pulling outer existential quantifiers out of the right conjunct. -/
def prenexAndRight {k : ℕ} (φ : BuchiRelFormula k) : BuchiRelFormula k → BuchiRelFormula k
  | .ex ψ => .ex (prenexAndRight (weakenFormula φ) ψ)
  | ψ => .and φ ψ

/-- Prenex existential conjunction pulling outer existential quantifiers to the front. -/
def prenexAnd {k : ℕ} : BuchiRelFormula k → BuchiRelFormula k → BuchiRelFormula k
  | .ex φ, ψ => .ex (prenexAnd φ (weakenFormula ψ))
  | φ, ψ => prenexAndRight φ ψ

private lemma isPrenexPosEx_prenexAndRight {k : ℕ} :
    ∀ {φ ψ : BuchiRelFormula k}, φ.IsQF → φ.IsPosExistential → IsPrenexPosEx ψ →
      IsPrenexPosEx (prenexAndRight φ ψ)
  | _, .ex _, hq1, hp1, .ex hψ =>
    .ex (isPrenexPosEx_prenexAndRight (isQF_liftFormulaGen _ hq1)
      (isPosEx_liftFormulaGen _ hp1) hψ)
  | _, .ex _, _, _, .of_qf hq2 _ => by cases hq2
  | _, .falsum, hq1, hp1, .of_qf hq2 hp2 | _, .verum, hq1, hp1, .of_qf hq2 hp2
  | _, .eq _ _, hq1, hp1, .of_qf hq2 hp2 | _, .vpRel _ _, hq1, hp1, .of_qf hq2 hp2
  | _, .not _, hq1, hp1, .of_qf hq2 hp2 | _, .and _ _, hq1, hp1, .of_qf hq2 hp2
  | _, .or _ _, hq1, hp1, .of_qf hq2 hp2 | _, .imp _ _, hq1, hp1, .of_qf hq2 hp2
  | _, .all _, hq1, hp1, .of_qf hq2 hp2 => .of_qf (.and hq1 hq2) (.and hp1 hp2)

theorem isPrenexPosEx_prenexAnd {k : ℕ} :
    ∀ {φ ψ : BuchiRelFormula k}, IsPrenexPosEx φ → IsPrenexPosEx ψ → IsPrenexPosEx (prenexAnd φ ψ)
  | .ex _, _, .ex hφ, hψ => .ex (isPrenexPosEx_prenexAnd hφ hψ.weaken)
  | .ex _, _, .of_qf hq1 _, _ => by cases hq1
  | .falsum, _, .of_qf hq1 hp1, hψ | .verum, _, .of_qf hq1 hp1, hψ
  | .eq _ _, _, .of_qf hq1 hp1, hψ | .vpRel _ _, _, .of_qf hq1 hp1, hψ
  | .not _, _, .of_qf hq1 hp1, hψ | .and _ _, _, .of_qf hq1 hp1, hψ
  | .or _ _, _, .of_qf hq1 hp1, hψ | .imp _ _, _, .of_qf hq1 hp1, hψ
  | .all _, _, .of_qf hq1 hp1, hψ => isPrenexPosEx_prenexAndRight hq1 hp1 hψ

private lemma realize_prenexAndRight (p : ℕ) {k : ℕ} (φ ψ : BuchiRelFormula k) (xs : Fin k → ℕ) :
    (prenexAndRight φ ψ).Realize p xs ↔ φ.Realize p xs ∧ ψ.Realize p xs := by
  induction ψ with
  | ex ψ ih =>
    simp only [prenexAndRight, BuchiRelFormula.realize_ex, ih, realize_weakenFormula,
      exists_and_left]
  | falsum | verum | eq _ _ | vpRel _ _ | not _ | and _ _ | or _ _ | imp _ _ | all _ => rfl

@[simp, grind =] theorem realize_prenexAnd (p : ℕ) {k : ℕ} (φ ψ : BuchiRelFormula k)
    (xs : Fin k → ℕ) :
    (prenexAnd φ ψ).Realize p xs ↔ φ.Realize p xs ∧ ψ.Realize p xs := by
  induction φ with
  | ex φ ih =>
    simp only [prenexAnd, BuchiRelFormula.realize_ex, ih, realize_weakenFormula, exists_and_right]
  | falsum | verum | eq _ _ | vpRel _ _ | not _ | and _ _ | or _ _ | imp _ _ | all _ =>
    exact realize_prenexAndRight p _ ψ xs

/-- Helper pulling outer existential quantifiers out of the right disjunct. -/
def prenexOrRight {k : ℕ} (φ : BuchiRelFormula k) : BuchiRelFormula k → BuchiRelFormula k
  | .ex ψ => .ex (prenexOrRight (weakenFormula φ) ψ)
  | ψ => .or φ ψ

/-- Prenex existential disjunction pulling outer existential quantifiers to the front. -/
def prenexOr {k : ℕ} : BuchiRelFormula k → BuchiRelFormula k → BuchiRelFormula k
  | .ex φ, ψ => .ex (prenexOr φ (weakenFormula ψ))
  | φ, ψ => prenexOrRight φ ψ

private lemma isPrenexPosEx_prenexOrRight {k : ℕ} :
    ∀ {φ ψ : BuchiRelFormula k}, φ.IsQF → φ.IsPosExistential → IsPrenexPosEx ψ →
      IsPrenexPosEx (prenexOrRight φ ψ)
  | _, .ex _, hq1, hp1, .ex hψ =>
    .ex (isPrenexPosEx_prenexOrRight (isQF_liftFormulaGen _ hq1)
      (isPosEx_liftFormulaGen _ hp1) hψ)
  | _, .ex _, _, _, .of_qf hq2 _ => by cases hq2
  | _, .falsum, hq1, hp1, .of_qf hq2 hp2 | _, .verum, hq1, hp1, .of_qf hq2 hp2
  | _, .eq _ _, hq1, hp1, .of_qf hq2 hp2 | _, .vpRel _ _, hq1, hp1, .of_qf hq2 hp2
  | _, .not _, hq1, hp1, .of_qf hq2 hp2 | _, .and _ _, hq1, hp1, .of_qf hq2 hp2
  | _, .or _ _, hq1, hp1, .of_qf hq2 hp2 | _, .imp _ _, hq1, hp1, .of_qf hq2 hp2
  | _, .all _, hq1, hp1, .of_qf hq2 hp2 => .of_qf (.or hq1 hq2) (.or hp1 hp2)

private lemma isPrenexPosEx_prenexOr {k : ℕ} :
    ∀ {φ ψ : BuchiRelFormula k}, IsPrenexPosEx φ → IsPrenexPosEx ψ → IsPrenexPosEx (prenexOr φ ψ)
  | .ex _, _, .ex hφ, hψ => .ex (isPrenexPosEx_prenexOr hφ hψ.weaken)
  | .ex _, _, .of_qf hq1 _, _ => by cases hq1
  | .falsum, _, .of_qf hq1 hp1, hψ | .verum, _, .of_qf hq1 hp1, hψ
  | .eq _ _, _, .of_qf hq1 hp1, hψ | .vpRel _ _, _, .of_qf hq1 hp1, hψ
  | .not _, _, .of_qf hq1 hp1, hψ | .and _ _, _, .of_qf hq1 hp1, hψ
  | .or _ _, _, .of_qf hq1 hp1, hψ | .imp _ _, _, .of_qf hq1 hp1, hψ
  | .all _, _, .of_qf hq1 hp1, hψ => isPrenexPosEx_prenexOrRight hq1 hp1 hψ

private lemma realize_prenexOrRight (p : ℕ) {k : ℕ} (φ ψ : BuchiRelFormula k) (xs : Fin k → ℕ) :
    (prenexOrRight φ ψ).Realize p xs ↔ φ.Realize p xs ∨ ψ.Realize p xs := by
  induction ψ with
  | ex ψ ih =>
    simp only [prenexOrRight, BuchiRelFormula.realize_ex, ih, realize_weakenFormula, exists_or,
      exists_const]
  | falsum | verum | eq _ _ | vpRel _ _ | not _ | and _ _ | or _ _ | imp _ _ | all _ => rfl

@[simp, grind =] theorem realize_prenexOr (p : ℕ) {k : ℕ} (φ ψ : BuchiRelFormula k)
    (xs : Fin k → ℕ) :
    (prenexOr φ ψ).Realize p xs ↔ φ.Realize p xs ∨ ψ.Realize p xs := by
  induction φ with
  | ex φ ih =>
    simp only [prenexOr, BuchiRelFormula.realize_ex, ih, realize_weakenFormula, exists_or,
      exists_const]
  | falsum | verum | eq _ _ | vpRel _ _ | not _ | and _ _ | or _ _ | imp _ _ | all _ =>
    exact realize_prenexOrRight p _ ψ xs

/-- Finite list disjunction built via `prenexOr`. -/
def prenexDisjList {k : ℕ} : List (BuchiRelFormula k) → BuchiRelFormula k
  | [] => .falsum
  | φ :: fs => prenexOr φ (prenexDisjList fs)

theorem isPrenexPosEx_prenexDisjList {k : ℕ} :
    ∀ {fs : List (BuchiRelFormula k)}, (∀ φ ∈ fs, IsPrenexPosEx φ) →
      IsPrenexPosEx (prenexDisjList fs)
  | [], _ => .of_qf .falsum .falsum
  | _ :: _, h => isPrenexPosEx_prenexOr (h _ List.mem_cons_self)
      (isPrenexPosEx_prenexDisjList fun _ hψ ↦ h _ (List.mem_cons_of_mem _ hψ))

@[simp, grind =] theorem realize_prenexDisjList (p : ℕ) {k : ℕ} :
    ∀ (fs : List (BuchiRelFormula k)) (xs : Fin k → ℕ),
      (prenexDisjList fs).Realize p xs ↔ ∃ φ ∈ fs, φ.Realize p xs
  | [], _ => by simp [prenexDisjList]
  | _ :: _, _ => by simp [prenexDisjList, realize_prenexDisjList]

private lemma isPrenexPosEx_leEx {k : ℕ} (t₁ t₂ : LinTerm k) :
    IsPrenexPosEx (BuchiRelFormula.leEx t₁ t₂) := .ex (.of_qf (.eq _ _) (.eq _ _))

private lemma isPrenexPosEx_ltEx {k : ℕ} (t₁ t₂ : LinTerm k) :
    IsPrenexPosEx (BuchiRelFormula.ltEx t₁ t₂) := isPrenexPosEx_leEx _ _

private lemma isPrenexPosEx_powPred {k : ℕ} (t : LinTerm k) :
    IsPrenexPosEx (BuchiRelFormula.powPred t) := .of_qf (.vpRel _ _) (.vpRel _ _)

theorem eq_zero_of_one_eq_pow {p r : ℕ} (hp : 2 ≤ p) (h : 1 = p ^ r) : r = 0 := by
  by_contra hrne
  have : p ^ 1 ≤ p ^ r := Nat.pow_le_pow_right (by omega) (Nat.pos_of_ne_zero hrne)
  rw [pow_one, ← h] at this; omega

/-! ### 3. Existential Büchi Combinators from Section 5 -/

/-- Next-power-of-`p` formula $W_p(x, y)$ (guarded at $x = 0$):
$(x = 0 \wedge y = 1) \vee (0 < x \wedge P_p(y) \wedge x < y \wedge y \le p \cdot x)$. -/
def nextPowFormula (p : ℕ) {k : ℕ} (x y : LinTerm k) : BuchiRelFormula k :=
  prenexOr (prenexAnd (.eq x 0) (.eq y (.ofConst 1)))
    (prenexAnd (BuchiRelFormula.ltEx 0 x) (prenexAnd (BuchiRelFormula.powPred y)
      (prenexAnd (BuchiRelFormula.ltEx x y) (BuchiRelFormula.leEx y (p • x)))))

theorem isPrenexPosEx_nextPowFormula (p : ℕ) {k : ℕ} (x y : LinTerm k) :
    IsPrenexPosEx (nextPowFormula p x y) :=
  isPrenexPosEx_prenexOr
    (isPrenexPosEx_prenexAnd (.of_qf (.eq _ _) (.eq _ _)) (.of_qf (.eq _ _) (.eq _ _)))
    (isPrenexPosEx_prenexAnd (isPrenexPosEx_ltEx _ _)
      (isPrenexPosEx_prenexAnd (isPrenexPosEx_powPred _)
        (isPrenexPosEx_prenexAnd (isPrenexPosEx_ltEx _ _) (isPrenexPosEx_leEx _ _))))

theorem isPosExistential_nextPowFormula (p : ℕ) {k : ℕ} (x y : LinTerm k) :
    (nextPowFormula p x y).IsPosExistential :=
  (isPrenexPosEx_nextPowFormula p x y).isPosExistential

theorem isSigmaOne_nextPowFormula (p : ℕ) {k : ℕ} (x y : LinTerm k) :
    (nextPowFormula p x y).IsSigma 1 :=
  (isPrenexPosEx_nextPowFormula p x y).isSigmaOne

/-- For `2 ≤ p`, `nextPowFormula p x y` holds iff `y` is the smallest power `p ^ r` strictly
greater than `x`. -/
theorem realize_nextPowFormula {p : ℕ} (hp : 2 ≤ p) {k : ℕ} (x y : LinTerm k) (xs : Fin k → ℕ) :
    (nextPowFormula p x y).Realize p xs ↔
      ∃ r : ℕ, y.eval xs = p ^ r ∧ x.eval xs < p ^ r ∧ ∀ r' < r, p ^ r' ≤ x.eval xs := by
  have hp0 : 0 < p := by omega
  simp only [nextPowFormula, realize_prenexOr, realize_prenexAnd, BuchiRelFormula.realize_eq,
    LinTerm.eval_zero, LinTerm.eval_ofConst, BuchiRelFormula.realize_ltEx,
    BuchiRelFormula.realize_powPred hp, BuchiRelFormula.realize_leEx, LinTerm.eval_nsmul]
  constructor
  · rintro (⟨hx0, hy1⟩ | ⟨_, ⟨r, hyr⟩, hxlt, hyle⟩)
    · exact ⟨0, by simpa using hy1, by simp [hx0], fun r' hr' ↦ by omega⟩
    · rw [hyr] at hxlt hyle; refine ⟨r, hyr, hxlt, fun r' hr' ↦ ?_⟩
      have hpow_le : p ^ (r' + 1) ≤ p ^ r := Nat.pow_le_pow_right hp0 (by omega)
      rw [pow_succ'] at hpow_le; exact Nat.le_of_mul_le_mul_left (hpow_le.trans hyle) hp0
  · rintro ⟨r, hyr, hxlt, hmin⟩
    rcases eq_or_ne (x.eval xs) 0 with hx0 | hxne
    · left
      have hr0 : r = 0 := by
        by_contra hrne; have := hmin 0 (Nat.pos_of_ne_zero hrne); simp at this; omega
      exact ⟨hx0, by simp [hyr, hr0]⟩
    · right
      have hrpos : 1 ≤ r := by
        by_contra hr0; have hr0' : r = 0 := by omega
        rw [hr0', pow_zero] at hxlt; omega
      refine ⟨Nat.pos_of_ne_zero hxne, ⟨r, hyr⟩, by rw [hyr]; exact hxlt, ?_⟩
      calc y.eval xs = p ^ r := hyr
        _ = p * p ^ (r - 1) := by rw [← pow_succ', Nat.sub_add_cancel hrpos]
        _ ≤ p * x.eval xs := Nat.mul_le_mul_left p (hmin (r - 1) (by omega))

/-- Periodic power-shift formula
$S_\ell(x, y) \equiv P_p(x) \wedge P_p(y) \wedge x \le y \wedge
\exists z\colon y = x + (p^\ell - 1) \cdot z$. -/
def powerShiftPeriodFormula (p ℓ : ℕ) {k : ℕ} (x y : LinTerm k) : BuchiRelFormula k :=
  prenexAnd (BuchiRelFormula.powPred x) (prenexAnd (BuchiRelFormula.powPred y)
    (prenexAnd (BuchiRelFormula.leEx x y)
      (.ex (.eq y.weakenLast (x.weakenLast + (p ^ ℓ - 1) • .var (Fin.last k))))))

private lemma isPrenexPosEx_powerShiftPeriodFormula (p ℓ : ℕ) {k : ℕ} (x y : LinTerm k) :
    IsPrenexPosEx (powerShiftPeriodFormula p ℓ x y) :=
  isPrenexPosEx_prenexAnd (isPrenexPosEx_powPred _)
    (isPrenexPosEx_prenexAnd (isPrenexPosEx_powPred _)
      (isPrenexPosEx_prenexAnd (isPrenexPosEx_leEx _ _) (.ex (.of_qf (.eq _ _) (.eq _ _)))))

theorem isPosExistential_powerShiftPeriodFormula (p ℓ : ℕ) {k : ℕ} (x y : LinTerm k) :
    (powerShiftPeriodFormula p ℓ x y).IsPosExistential :=
  (isPrenexPosEx_powerShiftPeriodFormula p ℓ x y).isPosExistential

theorem isSigmaOne_powerShiftPeriodFormula (p ℓ : ℕ) {k : ℕ} (x y : LinTerm k) :
    (powerShiftPeriodFormula p ℓ x y).IsSigma 1 :=
  (isPrenexPosEx_powerShiftPeriodFormula p ℓ x y).isSigmaOne

private lemma sub_one_dvd_pow_sub_one (a : ℕ) : ∀ m : ℕ, (a - 1) ∣ (a ^ m - 1)
  | 0 => by simp
  | m + 1 => by
    rcases eq_or_ne a 0 with rfl | ha0
    · simp
    · have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
      have hmul1 : 1 ≤ a * a ^ m := Nat.mul_pos (Nat.pos_of_ne_zero ha0) (Nat.pow_pos ha1)
      have hid : a ^ (m + 1) - 1 = (a - 1) * a ^ m + (a ^ m - 1) := by
        rw [pow_succ']; zify [ha1, Nat.one_le_pow m a ha1, hmul1]; ring
      rw [hid]; exact dvd_add (dvd_mul_right _ _) (sub_one_dvd_pow_sub_one a m)

/-- For `2 ≤ p` and `0 < ℓ`, `powerShiftPeriodFormula p ℓ x y` holds iff `x = p ^ r` and
`y = p ^ (r + ℓ * i)` for some `r, i : ℕ`. -/
theorem realize_powerShiftPeriodFormula {p ℓ : ℕ} (hp : 2 ≤ p) (hℓ : 0 < ℓ) {k : ℕ}
    (x y : LinTerm k) (xs : Fin k → ℕ) :
    (powerShiftPeriodFormula p ℓ x y).Realize p xs ↔
      ∃ r i : ℕ, x.eval xs = p ^ r ∧ y.eval xs = p ^ (r + ℓ * i) := by
  have hp0 : 0 < p := by omega
  have hp1 : 1 < p := by omega
  have hpl_ge2 : 2 ≤ p ^ ℓ :=
    (Nat.pow_le_pow_left hp ℓ).trans' (le_trans (by decide) (Nat.pow_le_pow_right (by decide) hℓ))
  simp only [powerShiftPeriodFormula, realize_prenexAnd, BuchiRelFormula.realize_powPred hp,
    BuchiRelFormula.realize_leEx, BuchiRelFormula.realize_ex, BuchiRelFormula.realize_eq,
    LinTerm.eval_add, LinTerm.eval_weakenLast, LinTerm.eval_nsmul, LinTerm.eval_var, Fin.snoc_last]
  constructor
  · rintro ⟨⟨r, hxr⟩, ⟨s, hys⟩, hle, z, hz⟩; rw [hxr, hys] at hle hz
    have hrs : r ≤ s := (Nat.pow_le_pow_iff_right hp1).mp hle
    set d := s - r; have hs : s = r + d := (Nat.add_sub_of_le hrs).symm; rw [hs, pow_add] at hz
    have h1d : 1 ≤ p ^ d := Nat.one_le_pow d p hp0
    have hprod : p ^ r * (p ^ d - 1) = (p ^ ℓ - 1) * z := by
      have hdist : p ^ r * (p ^ d - 1) = p ^ r * p ^ d - p ^ r := by rw [Nat.mul_sub, Nat.mul_one]
      omega
    have hcop_base : Nat.Coprime (p ^ ℓ - 1) p := by
      refine Nat.coprime_of_dvd' fun q _ hd1 hdp ↦ ?_
      have hdvd_one : q ∣ (p ^ ℓ - (p ^ ℓ - 1)) := Nat.dvd_sub (dvd_pow hdp hℓ.ne') hd1
      have hsub1 : p ^ ℓ - (p ^ ℓ - 1) = 1 := by omega
      rwa [hsub1] at hdvd_one
    have hdvd_d : (p ^ ℓ - 1) ∣ (p ^ d - 1) :=
      (hcop_base.pow_right r).dvd_of_dvd_mul_left ⟨z, hprod⟩
    have hdivmod : d = ℓ * (d / ℓ) + d % ℓ := (Nat.div_add_mod d ℓ).symm
    have hdvd_q : (p ^ ℓ - 1) ∣ (p ^ (ℓ * (d / ℓ)) - 1) := by
      rw [pow_mul]; exact sub_one_dvd_pow_sub_one (p ^ ℓ) (d / ℓ)
    have hmul_pos : 1 ≤ p ^ (d % ℓ) * p ^ (ℓ * (d / ℓ)) :=
      Nat.mul_pos (Nat.pow_pos hp0) (Nat.pow_pos hp0)
    have hdecomp : p ^ d - 1 = p ^ (d % ℓ) * (p ^ (ℓ * (d / ℓ)) - 1) + (p ^ (d % ℓ) - 1) := by
      conv_lhs => rw [hdivmod, add_comm, pow_add]
      zify [h1d, Nat.one_le_pow (ℓ * (d / ℓ)) p hp0, Nat.one_le_pow (d % ℓ) p hp0, hmul_pos]
      ring
    have hdvd_rem : (p ^ ℓ - 1) ∣ (p ^ (d % ℓ) - 1) := by
      rw [hdecomp] at hdvd_d; exact (Nat.dvd_add_right (dvd_mul_of_dvd_right hdvd_q _)).mp hdvd_d
    have hrem_pow_lt : p ^ (d % ℓ) - 1 < p ^ ℓ - 1 := by
      have hlt : p ^ (d % ℓ) < p ^ ℓ := Nat.pow_lt_pow_right hp1 (Nat.mod_lt d hℓ); omega
    have hrem_zero : p ^ (d % ℓ) - 1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_rem hrem_pow_lt
    have hr1 : 1 ≤ p ^ (d % ℓ) := Nat.one_le_pow _ p hp0
    have hrem_eq0 : d % ℓ = 0 := by
      by_contra hne; have : p ^ 1 ≤ p ^ (d % ℓ) := Nat.pow_le_pow_right hp0 (Nat.pos_of_ne_zero hne)
      rw [pow_one] at this; omega
    refine ⟨r, d / ℓ, hxr, ?_⟩; rw [hys, hs]; congr 1; omega
  · rintro ⟨r, i, hxr, hyr⟩; obtain ⟨w, hw⟩ := sub_one_dvd_pow_sub_one (p ^ ℓ) i
    refine ⟨⟨r, hxr⟩, ⟨r + ℓ * i, hyr⟩,
      by rw [hxr, hyr]; exact Nat.pow_le_pow_right hp0 (Nat.le_add_right r (ℓ * i)),
      ⟨p ^ r * w, ?_⟩⟩
    rw [hxr, hyr, pow_add, pow_mul]
    have h1 : 1 ≤ (p ^ ℓ) ^ i := Nat.one_le_pow i (p ^ ℓ) (by omega)
    calc p ^ r * (p ^ ℓ) ^ i = p ^ r + p ^ r * ((p ^ ℓ) ^ i - 1) := by
          rw [Nat.mul_sub, Nat.mul_one]
          have : p ^ r ≤ p ^ r * (p ^ ℓ) ^ i := Nat.le_mul_of_pos_right _ (by omega); omega
      _ = p ^ r + (p ^ ℓ - 1) * (p ^ r * w) := by rw [hw]; ring

/-- Ultimately periodic power-shift formula $S_U(x, y)$ (lines 946–947 of `main.tex`):
$P_p(x) \wedge P_p(y) \wedge \left(\bigvee_{b \in B} y = p^b \cdot x \vee
\bigvee_{r \in R} S_\ell(p^{t + r} \cdot x, y)\right)$. -/
def powerShiftUPFormula (p : ℕ) (U : UltimatelyPeriodicTuple) {k : ℕ} (x y : LinTerm k) :
    BuchiRelFormula k :=
  let baseDisj := prenexDisjList ((U.base.sort (· ≤ ·)).map fun b ↦
    BuchiRelFormula.eq y ((p ^ b) • x))
  let resDisj := prenexDisjList ((U.residues.sort (· ≤ ·)).map fun r ↦
    powerShiftPeriodFormula p U.period ((p ^ (U.threshold + r)) • x) y)
  prenexAnd (BuchiRelFormula.powPred x) (prenexAnd (BuchiRelFormula.powPred y)
    (prenexOr baseDisj resDisj))

theorem isPrenexPosEx_powerShiftUPFormula (p : ℕ) (U : UltimatelyPeriodicTuple) {k : ℕ}
    (x y : LinTerm k) : IsPrenexPosEx (powerShiftUPFormula p U x y) :=
  isPrenexPosEx_prenexAnd (isPrenexPosEx_powPred _)
    (isPrenexPosEx_prenexAnd (isPrenexPosEx_powPred _)
      (isPrenexPosEx_prenexOr
        (isPrenexPosEx_prenexDisjList fun _ hφ ↦ by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hφ; exact .of_qf (.eq _ _) (.eq _ _))
        (isPrenexPosEx_prenexDisjList fun _ hφ ↦ by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hφ
          exact isPrenexPosEx_powerShiftPeriodFormula _ _ _ _)))

theorem isPosExistential_powerShiftUPFormula (p : ℕ) (U : UltimatelyPeriodicTuple) {k : ℕ}
    (x y : LinTerm k) : (powerShiftUPFormula p U x y).IsPosExistential :=
  (isPrenexPosEx_powerShiftUPFormula p U x y).isPosExistential

theorem isSigmaOne_powerShiftUPFormula (p : ℕ) (U : UltimatelyPeriodicTuple) {k : ℕ}
    (x y : LinTerm k) : (powerShiftUPFormula p U x y).IsSigma 1 :=
  (isPrenexPosEx_powerShiftUPFormula p U x y).isSigmaOne

/-- Realization of `powerShiftUPFormula p U x y` for `2 ≤ p`. -/
theorem realize_powerShiftUPFormula {p : ℕ} (hp : 2 ≤ p) (U : UltimatelyPeriodicTuple) {k : ℕ}
    (x y : LinTerm k) (xs : Fin k → ℕ) :
    (powerShiftUPFormula p U x y).Realize p xs ↔
      ∃ r : ℕ, ∃ u ∈ U.eval, x.eval xs = p ^ r ∧ y.eval xs = p ^ (r + u) := by
  have hp1 : 1 < p := by omega
  simp only [powerShiftUPFormula, realize_prenexAnd, BuchiRelFormula.realize_powPred hp,
    realize_prenexOr, realize_prenexDisjList, List.mem_map, Finset.mem_sort,
    UltimatelyPeriodicTuple.mem_eval_iff]
  constructor
  · rintro ⟨⟨r, hxr⟩, ⟨s, hys⟩, hdisj⟩
    rcases hdisj with ⟨_, ⟨b, hb, rfl⟩, heq⟩ | ⟨_, ⟨res, hres, rfl⟩, hshift⟩
    · simp only [BuchiRelFormula.realize_eq, LinTerm.eval_nsmul, hxr, hys] at heq
      rw [← pow_add, Nat.pow_right_inj hp1, add_comm] at heq
      exact ⟨r, b, Or.inl hb, hxr, heq ▸ hys⟩
    · rw [realize_powerShiftPeriodFormula hp U.period_pos] at hshift
      obtain ⟨r', i, hrx, hry⟩ := hshift
      simp only [LinTerm.eval_nsmul, hxr] at hrx; rw [← pow_add, Nat.pow_right_inj hp1] at hrx
      refine ⟨r, U.threshold + res + U.period * i, Or.inr ⟨res, hres, i, rfl⟩, hxr, ?_⟩
      rw [hry, ← hrx]; congr 1; omega
  · rintro ⟨r, u, hu, hxr, hyr⟩; refine ⟨⟨r, hxr⟩, ⟨r + u, hyr⟩, ?_⟩
    rcases hu with hb | ⟨res, hres, i, rfl⟩
    · left; refine ⟨BuchiRelFormula.eq y ((p ^ u) • x), ⟨u, hb, rfl⟩, ?_⟩
      simp only [BuchiRelFormula.realize_eq, LinTerm.eval_nsmul, hxr, hyr, pow_add, Nat.mul_comm]
    · right; refine ⟨powerShiftPeriodFormula p U.period ((p ^ (U.threshold + res)) • x) y,
        ⟨res, hres, rfl⟩, ?_⟩
      rw [realize_powerShiftPeriodFormula hp U.period_pos]; exact ⟨r + (U.threshold + res), i,
        by simp only [LinTerm.eval_nsmul, hxr, pow_add, Nat.mul_comm], by rw [hyr]; congr 1; omega⟩

/-- **Lemma 6** (Section 5, lines 939–942 of `main.tex`): for any ultimately periodic set `U` and
`2 ≤ p`, the binary predicate $S_U(x, y)$ is definable by a positive existential $\Sigma_1$-formula
of Büchi arithmetic. -/
theorem definableSigma1_powerShiftUP {p : ℕ} (hp : 2 ≤ p) (U : UltimatelyPeriodicTuple) :
    ∃ φ : BuchiRelFormula 2, φ.IsPosExistential ∧ φ.IsSigma 1 ∧
      ∀ x y : ℕ, φ.Realize p ![x, y] ↔
        ∃ r : ℕ, ∃ u ∈ U.eval, x = p ^ r ∧ y = p ^ (r + u) := by
  refine ⟨powerShiftUPFormula p U (.var 0) (.var 1),
    isPosExistential_powerShiftUPFormula p U (.var 0) (.var 1),
    isSigmaOne_powerShiftUPFormula p U (.var 0) (.var 1), fun x y ↦ ?_⟩
  simpa using realize_powerShiftUPFormula hp U (.var 0) (.var 1) ![x, y]

/-- Single-word Kleene-star formula $\Phi_{w^*}(x)$ (lines 965–968 of `main.tex`), handling `w = []`
via `x = 0` and `w ≠ []` via $\exists y\colon S_{|w|}(1, y) \wedge (p^{|w|} - 1) \cdot x +
\llbracket w \rrbracket_p = \llbracket w \rrbracket_p \cdot y$. -/
def wordStarFormula (p : ℕ) (w : List (Fin p)) {k : ℕ} (x : LinTerm k) : BuchiRelFormula k :=
  if w = [] then .eq x 0
  else
    let r := w.length; let y : LinTerm (k + 1) := .var (Fin.last k)
    .ex (prenexAnd (powerShiftPeriodFormula p r (.ofConst 1) y)
      (.eq ((p ^ r - 1) • x.weakenLast + .ofConst (evalWordMSD p w)) ((evalWordMSD p w) • y)))

private lemma isPrenexPosEx_wordStarFormula (p : ℕ) (w : List (Fin p)) {k : ℕ} (x : LinTerm k) :
    IsPrenexPosEx (wordStarFormula p w x) := by
  unfold wordStarFormula; split_ifs
  · exact .of_qf (.eq _ _) (.eq _ _)
  · exact .ex (isPrenexPosEx_prenexAnd (isPrenexPosEx_powerShiftPeriodFormula _ _ _ _)
      (.of_qf (.eq _ _) (.eq _ _)))

theorem isPosExistential_wordStarFormula (p : ℕ) (w : List (Fin p)) {k : ℕ} (x : LinTerm k) :
    (wordStarFormula p w x).IsPosExistential :=
  (isPrenexPosEx_wordStarFormula p w x).isPosExistential

theorem isSigmaOne_wordStarFormula (p : ℕ) (w : List (Fin p)) {k : ℕ} (x : LinTerm k) :
    (wordStarFormula p w x).IsSigma 1 :=
  (isPrenexPosEx_wordStarFormula p w x).isSigmaOne

private lemma evalWordMSD_replicate_flatten_mul_sub_one (p : ℕ) (w : List (Fin p)) (i : ℕ) :
    evalWordMSD p (List.replicate i w).flatten * (p ^ w.length - 1) + evalWordMSD p w =
      evalWordMSD p w * (p ^ w.length) ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [List.replicate_succ', List.flatten_append, List.flatten_singleton, evalWordMSD_append,
      pow_succ]
    have hm1 : 1 ≤ p ^ w.length := by
      rcases eq_or_ne p 0 with rfl | hp0
      · cases w with | nil => simp | cons d _ => exact Fin.elim0 d
      · exact Nat.one_le_pow _ p (Nat.pos_of_ne_zero hp0)
    set a := evalWordMSD p (List.replicate i w).flatten
    set b := evalWordMSD p w
    set m := p ^ w.length
    calc (a * m + b) * (m - 1) + b
        = a * m * (m - 1) + (b * (m - 1) + b * 1) := by rw [Nat.add_mul, mul_one]; ac_rfl
      _ = a * m * (m - 1) + b * m := by rw [← Nat.mul_add, Nat.sub_add_cancel hm1]
      _ = (a * (m - 1) + b) * m := by rw [Nat.add_mul]; ac_rfl
      _ = (b * m ^ i) * m := by rw [ih]
      _ = b * (m ^ i * m) := by ac_rfl

/-- Realization of `wordStarFormula p w x` for `2 ≤ p`. -/
theorem realize_wordStarFormula {p : ℕ} (hp : 2 ≤ p) (w : List (Fin p)) {k : ℕ} (x : LinTerm k)
    (xs : Fin k → ℕ) :
    (wordStarFormula p w x).Realize p xs ↔
      ∃ i : ℕ, x.eval xs = evalWordMSD p (List.replicate i w).flatten := by
  unfold wordStarFormula; split_ifs with hw
  · subst hw; simp
  · have hrpos : 0 < w.length := List.length_pos_of_ne_nil hw
    have hm_ge2 : 2 ≤ p ^ w.length :=
      (Nat.pow_le_pow_left hp w.length).trans'
        (le_trans (by decide) (Nat.pow_le_pow_right (by decide) hrpos))
    simp only [BuchiRelFormula.realize_ex, realize_prenexAnd,
      realize_powerShiftPeriodFormula hp hrpos, BuchiRelFormula.realize_eq, LinTerm.eval_ofConst,
      LinTerm.eval_add, LinTerm.eval_nsmul, LinTerm.eval_weakenLast, LinTerm.eval_var,
      Fin.snoc_last]
    constructor
    · rintro ⟨y, ⟨s, i, h1s, hy⟩, heq⟩; obtain rfl := eq_zero_of_one_eq_pow hp h1s
      rw [zero_add, pow_mul] at hy
      rw [hy, mul_comm (p ^ w.length - 1),
        ← evalWordMSD_replicate_flatten_mul_sub_one p w i] at heq
      exact ⟨i, Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_right_cancel heq)⟩
    · rintro ⟨i, hx⟩; refine ⟨(p ^ w.length) ^ i, ⟨0, i, by simp, by simp [pow_mul]⟩, ?_⟩
      rw [hx, mul_comm (p ^ w.length - 1)]
      exact evalWordMSD_replicate_flatten_mul_sub_one p w i

theorem mem_kstar_singleton_iff {α : Type*} (w x : List α) :
    x ∈ ({w} : Language α)∗ ↔ ∃ i : ℕ, x = (List.replicate i w).flatten := by
  rw [Language.mem_kstar]
  exact ⟨fun ⟨L, hx, hL⟩ ↦ ⟨L.length, hx.trans (congrArg List.flatten
      (List.eq_replicate_iff.mpr ⟨rfl, fun y hy ↦ Set.mem_singleton_iff.mp (hL y hy)⟩))⟩,
    fun ⟨i, hx⟩ ↦ ⟨List.replicate i w, hx, fun y hy ↦
      Set.mem_singleton_iff.mpr (List.mem_replicate.mp hy).2⟩⟩

/-- **Lemma 7** (`lem:w-star`, lines 954–957 of `main.tex`): for any word `w : List (Fin p)` and
`2 ≤ p`, $\llbracket w^* \rrbracket_p$ is definable in $\Sigma_1\text{-}\mathbf{BA}_p$. -/
theorem definableSigma1_evalWordStar {p : ℕ} (hp : 2 ≤ p) (w : List (Fin p)) :
    evalLangMSD p (({w} : Language (Fin p))∗) ∈ definableSigmaBA p 1 := by
  refine ⟨wordStarFormula p w (.var 0), isSigmaOne_wordStarFormula p w (.var 0), fun x ↦ ?_⟩
  rw [mem_evalLangMSD_iff, realize_wordStarFormula hp w (.var 0) ![x]]
  simp only [LinTerm.eval_var, Matrix.cons_val_zero, mem_kstar_singleton_iff]
  exact ⟨fun ⟨_, ⟨i, rfl⟩, hx⟩ ↦ ⟨i, hx.symm⟩,
    fun ⟨i, hx⟩ ↦ ⟨(List.replicate i w).flatten, ⟨i, rfl⟩, hx.symm⟩⟩

/-- Number of trailing `0` digits at the right end of a base-`p` word. -/
def trailingZeros {p : ℕ} : List (Fin p) → ℕ
  | [] => 0
  | d :: w => if trailingZeros w = w.length ∧ d.val = 0 then w.length + 1 else trailingZeros w

private lemma trailingZeros_le_length {p : ℕ} : ∀ w : List (Fin p), trailingZeros w ≤ w.length
  | [] => le_rfl
  | d :: w => by
    simp only [trailingZeros, List.length_cons]
    split_ifs <;> have := trailingZeros_le_length w <;> omega

private lemma trailingZeros_eq_length_iff {p : ℕ} :
    ∀ w : List (Fin p), trailingZeros w = w.length ↔ ∀ d ∈ w, d.val = 0
  | [] => by simp [trailingZeros]
  | d :: w => by
    simp only [trailingZeros, List.length_cons, List.mem_cons, forall_eq_or_imp]; split_ifs with h
    · exact iff_of_true rfl ⟨h.2, (trailingZeros_eq_length_iff w).mp h.1⟩
    · refine iff_of_false (by have := trailingZeros_le_length w; omega) ?_
      rintro ⟨hd, hw⟩; exact h ⟨(trailingZeros_eq_length_iff w).mpr hw, hd⟩

private lemma exists_prefix_append_replicate_zero_of_not_all_zero {p : ℕ} [NeZero p] :
    ∀ (w : List (Fin p)), (¬ ∀ d ∈ w, d.val = 0) →
      ∃ (u : List (Fin p)) (d : Fin p), d.val ≠ 0 ∧
        w = (u ++ [d]) ++ List.replicate (trailingZeros w) 0
  | [], h => absurd (by simp) h
  | a :: w, h => by
    by_cases hw : ∀ d ∈ w, d.val = 0
    · have ha : a.val ≠ 0 := fun ha0 ↦ h fun x hx ↦ by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ha0
        · exact hw x hx'
      have htz_aw : trailingZeros (a :: w) = w.length := by
        simp [trailingZeros, (trailingZeros_eq_length_iff w).mpr hw, ha]
      have hw_rep : w = List.replicate w.length 0 :=
        List.eq_replicate_iff.mpr ⟨rfl, fun x hx ↦ Fin.ext (hw x hx)⟩
      exact ⟨[], a, ha, by rw [htz_aw, ← hw_rep]; rfl⟩
    · obtain ⟨u, d, hd, hdecomp⟩ := exists_prefix_append_replicate_zero_of_not_all_zero w hw
      have htz_ne : trailingZeros w ≠ w.length := fun heq ↦
        hw ((trailingZeros_eq_length_iff w).mp heq)
      have htz_eq : trailingZeros (a :: w) = trailingZeros w := by
        simp [trailingZeros, htz_ne]
      refine ⟨a :: u, d, hd, ?_⟩
      rw [htz_eq]; conv_lhs => rw [hdecomp]
      simp [List.append_assoc]

theorem powVal_pow_mul {p : ℕ} (hp : 2 ≤ p) :
    ∀ k n : ℕ, Nat.powVal p (p ^ k * n) = p ^ k * Nat.powVal p n
  | 0, _ => by simp
  | k + 1, n => by
    rw [pow_succ', mul_assoc, Nat.powVal_mul_left hp, powVal_pow_mul hp k n, ← mul_assoc]

theorem powVal_evalWordMSD_replicate_flatten {p : ℕ} (hp : 2 ≤ p) {w : List (Fin p)}
    (hw : ¬ ∀ d ∈ w, d.val = 0) {m : ℕ} (hm : 1 ≤ m) :
    Nat.powVal p (evalWordMSD p (List.replicate m w).flatten) = p ^ trailingZeros w := by
  have : NeZero p := ⟨by omega⟩
  obtain ⟨u, d, hd, hdecomp⟩ := exists_prefix_append_replicate_zero_of_not_all_zero w hw
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]
  conv_lhs => arg 2; arg 2; rw [hdecomp]
  rw [← List.append_assoc, ← List.append_assoc, evalWordMSD_append, evalWordMSD_append_singleton,
    List.length_replicate]
  have hrep_zero : evalWordMSD p (List.replicate (trailingZeros w) (0 : Fin p)) = 0 := by
    simpa using evalWordMSD_replicate_zero_append p (trailingZeros w) ([] : List (Fin p))
  rw [hrep_zero, add_zero, mul_comm _ (p ^ trailingZeros w), powVal_pow_mul hp,
    Nat.powVal_mul_add_of_lt hp _ (Nat.pos_of_ne_zero hd) d.isLt, mul_one]

theorem evalWordMSD_replicate_flatten_pos {p : ℕ} (hp : 2 ≤ p) {w : List (Fin p)}
    (hw : ¬ ∀ d ∈ w, d.val = 0) {m : ℕ} (hm : 1 ≤ m) :
    0 < evalWordMSD p (List.replicate m w).flatten := by
  have hvp := powVal_evalWordMSD_replicate_flatten hp hw hm
  by_contra h0; rw [not_lt, Nat.le_zero] at h0; rw [h0, Nat.powVal_zero] at hvp
  exact (Nat.pow_pos (by omega)).ne' hvp.symm

private lemma strictMono_evalWordMSD_replicate_flatten {p : ℕ} (hp : 2 ≤ p) {w : List (Fin p)}
    (hw : ¬ ∀ d ∈ w, d.val = 0) {a b : ℕ} (hab : a < b) :
    evalWordMSD p (List.replicate a w).flatten < evalWordMSD p (List.replicate b w).flatten := by
  obtain ⟨k, rfl⟩ : ∃ k, b = a + (k + 1) := ⟨b - a - 1, by omega⟩
  rw [List.replicate_add, List.flatten_append, evalWordMSD_append]
  have hpos := evalWordMSD_replicate_flatten_pos hp hw (m := k + 1) (by omega)
  have hpow : 1 ≤ p ^ (List.replicate (k + 1) w).flatten.length := Nat.one_le_pow _ p (by omega)
  nlinarith

/-- Parameterized core for $\Phi_{U, w^+}(x)$ with exponent offset `shift` (`0` in the amended
formula, `1` in the source formula at line 990 of `main.tex`). -/
def wordPlusZerosUPCore (p : ℕ) (U : UltimatelyPeriodicTuple) (w : List (Fin p))
    (shift : ℕ) {k : ℕ} (x : LinTerm k) : BuchiRelFormula k :=
  if ∀ d ∈ w, d.val = 0 then
    if U.base.Nonempty ∨ U.residues.Nonempty then .eq x 0 else .falsum
  else
    let c₀ := trailingZeros w; let x' := x.weakenLast.weakenLast.weakenLast.weakenLast
    let y : LinTerm (k + 4) := .var (Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.last k))))
    let z : LinTerm (k + 4) := .var (Fin.castSucc (Fin.castSucc (Fin.last (k + 1))))
    let s : LinTerm (k + 4) := .var (Fin.castSucc (Fin.last (k + 2)))
    let t : LinTerm (k + 4) := .var (Fin.last (k + 3))
    let shiftDisj := prenexDisjList ((List.range w.length).map fun i ↦
      .eq (x' + (p ^ i) • y) ((p ^ i) • z))
    .ex (.ex (.ex (.ex (prenexAnd (BuchiRelFormula.ltEx y z)
      (prenexAnd (wordStarFormula p w y) (prenexAnd (wordStarFormula p w z)
        (prenexAnd shiftDisj (prenexAnd (powerShiftUPFormula p U (.ofConst 1) s)
          (prenexAnd (.vpRel t x') (.eq t ((p ^ (c₀ + shift)) • s)))))))))))

/-- Amended existential Büchi formula $\Phi_{U, w^+}(x)$ defining $\llbracket w^+ 0^U \rrbracket_p$
(lines 987–990 of `main.tex`, using `p ^ trailingZeros w` in place of
`p ^ (trailingZeros w + 1)`). -/
def wordPlusZerosUPFormula (p : ℕ) (U : UltimatelyPeriodicTuple) (w : List (Fin p))
    {k : ℕ} (x : LinTerm k) : BuchiRelFormula k :=
  wordPlusZerosUPCore p U w 0 x

theorem isPrenexPosEx_wordPlusZerosUPFormula (p : ℕ) (U : UltimatelyPeriodicTuple)
    (w : List (Fin p)) {k : ℕ} (x : LinTerm k) :
    IsPrenexPosEx (wordPlusZerosUPFormula p U w x) := by
  unfold wordPlusZerosUPFormula wordPlusZerosUPCore; split_ifs
  · exact .of_qf (.eq _ _) (.eq _ _)
  · exact .of_qf .falsum .falsum
  · exact .ex (.ex (.ex (.ex (isPrenexPosEx_prenexAnd (isPrenexPosEx_ltEx _ _)
      (isPrenexPosEx_prenexAnd (isPrenexPosEx_wordStarFormula _ _ _)
        (isPrenexPosEx_prenexAnd (isPrenexPosEx_wordStarFormula _ _ _)
          (isPrenexPosEx_prenexAnd
            (isPrenexPosEx_prenexDisjList fun _ hφ ↦ by
              obtain ⟨_, _, rfl⟩ := List.mem_map.mp hφ; exact .of_qf (.eq _ _) (.eq _ _))
            (isPrenexPosEx_prenexAnd (isPrenexPosEx_powerShiftUPFormula _ _ _ _)
              (isPrenexPosEx_prenexAnd (.of_qf (.vpRel _ _) (.vpRel _ _))
                (.of_qf (.eq _ _) (.eq _ _)))))))))))

theorem isPosExistential_wordPlusZerosUPFormula (p : ℕ) (U : UltimatelyPeriodicTuple)
    (w : List (Fin p)) {k : ℕ} (x : LinTerm k) :
    (wordPlusZerosUPFormula p U w x).IsPosExistential :=
  (isPrenexPosEx_wordPlusZerosUPFormula p U w x).isPosExistential

theorem isSigmaOne_wordPlusZerosUPFormula (p : ℕ) (U : UltimatelyPeriodicTuple)
    (w : List (Fin p)) {k : ℕ} (x : LinTerm k) :
    (wordPlusZerosUPFormula p U w x).IsSigma 1 :=
  (isPrenexPosEx_wordPlusZerosUPFormula p U w x).isSigmaOne

theorem evalWordMSD_all_zero {p : ℕ} :
    ∀ (w : List (Fin p)), (∀ d ∈ w, d.val = 0) → evalWordMSD p w = 0
  | [], _ => rfl
  | d :: w, h => by
    rw [evalWordMSD_cons, h d List.mem_cons_self, zero_mul, zero_add]
    exact evalWordMSD_all_zero w fun x hx ↦ h x (List.mem_cons_of_mem d hx)

theorem evalWordMSD_replicate_zero {p : ℕ} [NeZero p] (u : ℕ) :
    evalWordMSD p (List.replicate u (0 : Fin p)) = 0 :=
  evalWordMSD_all_zero _ fun d hd ↦ by simp [(List.mem_replicate.mp hd).2]

theorem evalWordMSD_append_all_zero {p : ℕ} (u z : List (Fin p))
    (hz : ∀ d ∈ z, d.val = 0) :
    evalWordMSD p (u ++ z) = evalWordMSD p u * p ^ z.length := by
  rw [evalWordMSD_append, evalWordMSD_all_zero z hz, add_zero]

/-- Realization of `wordPlusZerosUPFormula p U w x` for `2 ≤ p`. -/
theorem realize_wordPlusZerosUPFormula {p : ℕ} (hp : 2 ≤ p) (U : UltimatelyPeriodicTuple)
    (w : List (Fin p)) {k : ℕ} (x : LinTerm k) (xs : Fin k → ℕ) :
    (wordPlusZerosUPFormula p U w x).Realize p xs ↔
      ∃ m u : ℕ, 1 ≤ m ∧ u ∈ U.eval ∧
        x.eval xs = evalWordMSD p
          ((List.replicate m w).flatten ++ List.replicate u ⟨0, by omega⟩) := by
  have hp0 : 0 < p := by omega
  have hp1 : 1 < p := by omega
  have : NeZero p := ⟨by omega⟩
  unfold wordPlusZerosUPFormula wordPlusZerosUPCore; split_ifs with hw hne
  · simp only [BuchiRelFormula.realize_eq, LinTerm.eval_zero]
    have hzero : ∀ m u : ℕ,
        evalWordMSD p ((List.replicate m w).flatten ++ List.replicate u (0 : Fin p)) = 0 :=
      fun m u ↦ by
        rw [evalWordMSD_append, evalWordMSD_all_zero _ (fun d hd ↦ by
          obtain ⟨l, hl, hdl⟩ := List.mem_flatten.mp hd
          rw [(List.mem_replicate.mp hl).2] at hdl; exact hw d hdl),
          zero_mul, zero_add, evalWordMSD_replicate_zero]
    constructor
    · intro hx0; rcases hne with ⟨b, hb⟩ | ⟨res, hres⟩
      · exact ⟨1, b, le_rfl, Or.inl hb, hx0.trans (hzero 1 b).symm⟩
      · exact ⟨1, U.threshold + res + U.period * 0, le_rfl, Or.inr ⟨res, hres, 0, rfl⟩,
          hx0.trans (hzero 1 _).symm⟩
    · rintro ⟨m, u, _, _, hx⟩; exact hx.trans (hzero m u)
  · simp only [BuchiRelFormula.realize_falsum, false_iff, not_exists, not_and]
    intro m u _ hu _
    rcases hu with hb | ⟨res, hres, _, _⟩
    · exact hne (Or.inl ⟨u, hb⟩)
    · exact hne (Or.inr ⟨res, hres⟩)
  · have hwlen : 0 < w.length := by
      by_contra hlen; have hnil : w = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil; exact hw (by simp)
    have h0eq : (⟨0, by omega⟩ : Fin p) = 0 := rfl
    dsimp (config := { zetaHave := true }) only
    simp only [BuchiRelFormula.realize_ex, realize_prenexAnd, BuchiRelFormula.realize_ltEx,
      realize_wordStarFormula hp, realize_prenexDisjList, List.mem_map, List.mem_range,
      realize_powerShiftUPFormula hp, BuchiRelFormula.realize_vpRel, BuchiRelFormula.realize_eq,
      LinTerm.eval_weakenLast, LinTerm.eval_nsmul, LinTerm.eval_ofConst,
      LinTerm.eval_var, Fin.snoc_castSucc, Fin.snoc_last, add_zero]
    constructor
    · rintro ⟨y, z, s, t, hlt, ⟨a, rfl⟩, ⟨b, rfl⟩,
        ⟨_, ⟨i, _, rfl⟩, hshift⟩, ⟨r, u, hu, h1r, hsu⟩, ⟨_, htx⟩, hteq⟩
      have hab : a < b := by
        by_contra hba; rw [not_lt] at hba
        rcases eq_or_lt_of_le hba with rfl | hlt'
        · omega
        · have := strictMono_evalWordMSD_replicate_flatten hp hw hlt'; omega
      set m := b - a; have hb : b = m + a := by omega
      have hdiff : evalWordMSD p (List.replicate b w).flatten =
          evalWordMSD p (List.replicate m w).flatten * p ^ (a * w.length) +
            evalWordMSD p (List.replicate a w).flatten := by
        rw [hb, List.replicate_add, List.flatten_append, evalWordMSD_append, List.length_flatten,
          List.map_replicate, List.sum_replicate, smul_eq_mul]
      simp only [BuchiRelFormula.realize_eq, LinTerm.eval_add, LinTerm.eval_weakenLast,
        LinTerm.eval_nsmul, LinTerm.eval_var, Fin.snoc_castSucc, Fin.snoc_last] at hshift
      rw [hdiff, Nat.mul_add, mul_left_comm (p ^ i), ← pow_add] at hshift
      have hxeq : x.eval xs =
          evalWordMSD p (List.replicate m w).flatten * p ^ (i + a * w.length) :=
        Nat.add_right_cancel hshift
      obtain rfl := eq_zero_of_one_eq_pow hp h1r; rw [zero_add] at hsu
      have hvp_x : Nat.powVal p (x.eval xs) = p ^ (trailingZeros w + (i + a * w.length)) := by
        rw [hxeq, mul_comm, powVal_pow_mul hp,
          powVal_evalWordMSD_replicate_flatten hp hw (by omega), ← pow_add, add_comm]
      rw [hteq, hsu, hvp_x, ← pow_add, Nat.pow_right_inj hp1] at htx
      have hiu : u = i + a * w.length := by omega
      refine ⟨m, u, by omega, hu, ?_⟩
      rw [hxeq, ← hiu, evalWordMSD_append, List.length_replicate, h0eq,
        evalWordMSD_replicate_zero, add_zero]
    · rintro ⟨m, u, hm, hu, hx⟩
      have hx' : x.eval xs = evalWordMSD p (List.replicate m w).flatten * p ^ u := by
        rw [hx, evalWordMSD_append, List.length_replicate, h0eq,
          evalWordMSD_replicate_zero, add_zero]
      let a := u / w.length; let i := u % w.length
      have hu_decomp : i + a * w.length = u := by
        dsimp only [a, i]; rw [mul_comm, add_comm]; exact Nat.div_add_mod u w.length
      let x' := x.weakenLast.weakenLast.weakenLast.weakenLast
      let y : LinTerm (k + 4) := .var (Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.last k))))
      let z : LinTerm (k + 4) := .var (Fin.castSucc (Fin.castSucc (Fin.last (k + 1))))
      refine ⟨evalWordMSD p (List.replicate a w).flatten,
        evalWordMSD p (List.replicate (m + a) w).flatten, p ^ u, p ^ (trailingZeros w + u),
        strictMono_evalWordMSD_replicate_flatten hp hw (by omega), ⟨a, rfl⟩, ⟨m + a, rfl⟩,
        ⟨.eq (x' + (p ^ i) • y) ((p ^ i) • z), ⟨i, Nat.mod_lt u hwlen, rfl⟩, ?_⟩,
        ⟨0, u, hu, by simp, by simp⟩, ⟨?_, ?_⟩, pow_add _ _ _⟩
      · simp only [x', y, z, BuchiRelFormula.realize_eq, LinTerm.eval_weakenLast, LinTerm.eval_add,
          LinTerm.eval_nsmul, LinTerm.eval_var, Fin.snoc_castSucc, Fin.snoc_last]
        rw [List.replicate_add, List.flatten_append, evalWordMSD_append, List.length_flatten,
          List.map_replicate, List.sum_replicate, smul_eq_mul, Nat.mul_add,
          mul_left_comm (p ^ i), ← pow_add, hu_decomp, ← hx', add_comm]
      · rw [hx']; exact Nat.mul_pos (evalWordMSD_replicate_flatten_pos hp hw hm) (Nat.pow_pos hp0)
      · rw [hx', mul_comm, powVal_pow_mul hp, powVal_evalWordMSD_replicate_flatten hp hw hm,
          ← pow_add, add_comm]

/-- **Lemma 8** (Section 5, lines 975–979 of `main.tex`): for any word `w : List (Fin p)`,
ultimately periodic tuple `U`, and `2 ≤ p`, $\llbracket w^+ 0^U \rrbracket_p$ is definable in
$\Sigma_1\text{-}\mathbf{BA}_p$. -/
theorem definableSigma1_evalWordPlusZerosUP {p : ℕ} (hp : 2 ≤ p) (U : UltimatelyPeriodicTuple)
    (w : List (Fin p)) :
    evalLangMSD p (Mul.mul (({w} : Language (Fin p))∗ * ({w} : Language (Fin p)))
      (Set.ofPred fun z : List (Fin p) ↦ ∃ u ∈ U.eval, z = List.replicate u ⟨0, by omega⟩)) ∈
      definableSigmaBA p 1 := by
  refine ⟨wordPlusZerosUPFormula p U w (.var 0),
    isSigmaOne_wordPlusZerosUPFormula p U w (.var 0), fun x ↦ ?_⟩
  rw [mem_evalLangMSD_iff, realize_wordPlusZerosUPFormula hp U w (.var 0) ![x]]
  simp only [LinTerm.eval_var, Matrix.cons_val_zero]; constructor
  · rintro ⟨_, ⟨p₁, hp₁, z, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨q₁, hq₁, q₂, hq₂, rfl⟩ := Language.mem_mul.mp hp₁
    obtain ⟨i, rfl⟩ := (mem_kstar_singleton_iff w q₁).mp hq₁
    rw [Set.mem_singleton_iff.mp hq₂]; refine ⟨i + 1, u, Nat.le_add_left 1 i, hu, ?_⟩
    rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]
  · rintro ⟨m, u, hm, hu, rfl⟩
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    refine ⟨(List.replicate k w).flatten ++ w ++ List.replicate u ⟨0, by omega⟩,
      ⟨(List.replicate k w).flatten ++ w,
        Language.mem_mul.mpr ⟨(List.replicate k w).flatten,
          (mem_kstar_singleton_iff w _).mpr ⟨k, rfl⟩, w, Set.mem_singleton w, rfl⟩,
        List.replicate u ⟨0, by omega⟩, ⟨u, hu, rfl⟩, rfl⟩, ?_⟩
    rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]

/-! ### 4. Section 5 Formalization Notes Counterexamples -/

/-- Source formula $\Phi_{U, w^+}(x)$ from line 990 of `main.tex`, which uses
`p ^ (|w₀| + 1) * s` instead of `p ^ |w₀| * s`. -/
def sourceWordPlusZerosUPFormula (p : ℕ) (U : UltimatelyPeriodicTuple) (w : List (Fin p))
    {k : ℕ} (x : LinTerm k) : BuchiRelFormula k :=
  wordPlusZerosUPCore p U w 1 x

/-- Witness 1 (Section 5, proof of Lemma 8, line 990 of `main.tex`): for $p = 2$, $w = [1, 0]$
($|w_0| = 1$), $U = \{0\}$, and $x = \llbracket [1, 0] \rrbracket_2 = 2 \in
\llbracket w^+ 0^U \rrbracket_2$, the amended formula `wordPlusZerosUPFormula` holds whereas the
source formula `sourceWordPlusZerosUPFormula` fails because $V_2(t, 2)$ forces $t = 2$,
$S_{\{0\}}(1, s)$ forces $s = 1$, and $2 \neq 2^{1 + 1} \cdot 1 = 4$. -/
theorem erratum_sourcePhi_UwPlus :
    let w : List (Fin 2) := [1, 0]
    let U : UltimatelyPeriodicTuple := ⟨0, 1, Nat.zero_lt_one, {0}, ∅⟩
    evalWordMSD 2 (w ++ List.replicate 0 0) = 2 ∧
      BuchiRelFormula.Realize 2 (wordPlusZerosUPFormula 2 U w (LinTerm.ofConst 2)) Fin.elim0 ∧
      ¬ BuchiRelFormula.Realize 2
          (sourceWordPlusZerosUPFormula 2 U w (LinTerm.ofConst 2)) Fin.elim0 := by
  dsimp only
  let w : List (Fin 2) := [1, 0]; let U : UltimatelyPeriodicTuple := ⟨0, 1, Nat.zero_lt_one, {0}, ∅⟩
  refine ⟨by decide, ?_, ?_⟩
  · rw [realize_wordPlusZerosUPFormula (by decide)]
    exact ⟨1, 0, le_rfl, Or.inl (Finset.mem_singleton_self 0), by decide⟩
  · unfold sourceWordPlusZerosUPFormula wordPlusZerosUPCore
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
    simp only [BuchiRelFormula.realize_ex, realize_prenexAnd,
      realize_powerShiftUPFormula (p := 2) (by decide), BuchiRelFormula.realize_vpRel,
      BuchiRelFormula.realize_eq, LinTerm.eval_weakenLast, LinTerm.eval_ofConst,
      LinTerm.eval_nsmul, LinTerm.eval_var, Fin.snoc_castSucc, Fin.snoc_last]
    rintro ⟨_, _, s, t, _, _, _, _, ⟨r, u, hu, h1r, hsu⟩, ⟨_, htx⟩, hteq⟩
    obtain rfl := eq_zero_of_one_eq_pow (by decide) h1r
    have hu0 : u = 0 := by simpa [U] using hu
    have hs1 : s = 1 := by rw [hu0, add_zero, pow_zero] at hsu; exact hsu
    have ht2 : t = 2 := htx.trans (by simpa using Nat.powVal_pow (p := 2) (by decide) 1)
    have htz1 : trailingZeros w = 1 := by decide
    rw [htz1, hs1, ht2] at hteq; omega

/-- Parameterized core for $\Phi_{k+1}(x)$ with multiplier `scale` (`1` in the amended formula,
`p` in the source formula at lines 1044–1045 of `main.tex`). -/
def prefixConcatCore (p : ℕ) (v₀ : List (Fin p)) (T : UltimatelyPeriodicTuple)
    (ψ : BuchiRelFormula 1) (scale : ℕ) {k : ℕ} (x : LinTerm k) : BuchiRelFormula k :=
  let v := evalWordMSD p v₀; let x' := x.weakenLast.weakenLast.weakenLast
  let y : LinTerm (k + 3) := .var (Fin.castSucc (Fin.castSucc (Fin.last k)))
  let z : LinTerm (k + 3) := .var (Fin.castSucc (Fin.last (k + 1)))
  let s : LinTerm (k + 3) := .var (Fin.last (k + 2))
  let ψy : BuchiRelFormula (k + 3) := weakenFormula (weakenFormula (liftVarZero k ψ))
  .ex (.ex (.ex (prenexAnd (.eq x' (y + (scale * v) • z))
    (prenexAnd ψy (prenexAnd (nextPowFormula p y s) (powerShiftUPFormula p T s z))))))

/-- Amended prefix-concatenation formula $\Phi_{k+1}(x)$ (lines 1044–1046 of `main.tex`):
$\exists y\,\exists z\colon x = y + z \cdot \llbracket v_0 \rrbracket_p \wedge \Psi_{k+1}(y) \wedge
\exists s\colon W_p(y, s) \wedge S_T(s, z)$. -/
def prefixConcatFormula (p : ℕ) (v₀ : List (Fin p)) (T : UltimatelyPeriodicTuple)
    (ψ : BuchiRelFormula 1) {k : ℕ} (x : LinTerm k) : BuchiRelFormula k :=
  prefixConcatCore p v₀ T ψ 1 x

/-- Source formula $\Phi_{k+1}(x)$ from lines 1044–1046 of `main.tex`, which uses
$x = y + p \cdot z \cdot \llbracket v_0 \rrbracket_p$. -/
def sourcePrefixConcatFormula (p : ℕ) (v₀ : List (Fin p)) (T : UltimatelyPeriodicTuple)
    (ψ : BuchiRelFormula 1) {k : ℕ} (x : LinTerm k) : BuchiRelFormula k :=
  prefixConcatCore p v₀ T ψ p x

/-- Witness 2 (Section 5, proof of Proposition 2, lines 1044–1045 of `main.tex`): for $p = 2$,
$v_0 = [1]$, $N = \{[1]\}$ ($T = \{0\}$), and $x = \llbracket [1, 1] \rrbracket_2 = 3$, the amended
formula `prefixConcatFormula` holds whereas the source formula `sourcePrefixConcatFormula` fails
because $y = 1$, $s = 2$, $z = 2$, and $1 + 2 \cdot 2 \cdot 1 = 5 \neq 3$. -/
theorem erratum_sourcePhi_kplus1 :
    let v₀ : List (Fin 2) := [1]
    let T : UltimatelyPeriodicTuple := ⟨0, 1, Nat.zero_lt_one, {0}, ∅⟩
    let ψ : BuchiRelFormula 1 := .eq (.var 0) (.ofConst 1)
    evalWordMSD 2 (v₀ ++ [1]) = 3 ∧
      BuchiRelFormula.Realize 2
        (prefixConcatFormula 2 v₀ T ψ (LinTerm.ofConst 3)) Fin.elim0 ∧
      ¬ BuchiRelFormula.Realize 2
          (sourcePrefixConcatFormula 2 v₀ T ψ (LinTerm.ofConst 3)) Fin.elim0 := by
  dsimp only
  let v₀ : List (Fin 2) := [1]; let T : UltimatelyPeriodicTuple := ⟨0, 1, Nat.zero_lt_one, {0}, ∅⟩
  let ψ : BuchiRelFormula 1 := .eq (.var 0) (.ofConst 1)
  have hv₀ : evalWordMSD 2 v₀ = 1 := by decide
  refine ⟨by decide, ?_, ?_⟩
  · simp only [prefixConcatFormula, prefixConcatCore, BuchiRelFormula.realize_ex,
      realize_prenexAnd, BuchiRelFormula.realize_eq, realize_weakenFormula, realize_liftVarZero,
      realize_nextPowFormula (p := 2) (by decide),
      realize_powerShiftUPFormula (p := 2) (by decide), LinTerm.eval_weakenLast,
      LinTerm.eval_ofConst, LinTerm.eval_add, LinTerm.eval_nsmul, LinTerm.eval_var,
      Fin.snoc_castSucc, Fin.snoc_last, one_mul]
    exact ⟨1, 2, 2, by rw [hv₀], by simp,
      ⟨1, rfl, by decide, fun r' hr' ↦ by
        have : r' = 0 := by omega
        simp [this]⟩,
      ⟨1, 0, Or.inl (Finset.mem_singleton_self 0), rfl, rfl⟩⟩
  · simp only [sourcePrefixConcatFormula, prefixConcatCore, BuchiRelFormula.realize_ex,
      realize_prenexAnd, BuchiRelFormula.realize_eq, realize_weakenFormula, realize_liftVarZero,
      realize_nextPowFormula (p := 2) (by decide),
      realize_powerShiftUPFormula (p := 2) (by decide), LinTerm.eval_weakenLast,
      LinTerm.eval_ofConst, LinTerm.eval_add, LinTerm.eval_nsmul, LinTerm.eval_var,
      Fin.snoc_castSucc, Fin.snoc_last]
    rintro ⟨y, z, s, hsum, hyψ, ⟨r, hsr, hylt, hrmin⟩, ⟨r', u, hu, hsr', hzu⟩⟩
    have hy1 : y = 1 := by simpa [ψ] using hyψ
    have hr1 : r = 1 := by
      by_contra hrne; rcases lt_or_gt_of_ne hrne with hr0 | hrgt
      · have : r = 0 := by omega
        rw [this, pow_zero, hy1] at hylt; omega
      · have := hrmin 1 hrgt; rw [pow_one, hy1] at this; omega
    have hs2 : s = 2 := by simp [hsr, hr1]
    have hr'1 : r' = 1 := by
      rw [hs2] at hsr'; by_contra hr'ne; rcases lt_or_gt_of_ne hr'ne with hr'0 | hr'gt
      · have hr'0' : r' = 0 := by omega
        rw [hr'0', pow_zero] at hsr'; omega
      · have : 2 ^ 2 ≤ 2 ^ r' := Nat.pow_le_pow_right (by decide) hr'gt
        rw [← hsr'] at this; omega
    have hu0 : u = 0 := by simpa [T] using hu
    have hz2 : z = 2 := by simp [hzu, hr'1, hu0]
    rw [hy1, hz2, hv₀] at hsum; omega


/-- Definitional unfolding of `prefixConcatCore`. -/
theorem prefixConcatCore_def (p : ℕ) (v₀ : List (Fin p)) (T : UltimatelyPeriodicTuple)
    (ψ : BuchiRelFormula 1) (scale : ℕ) {k : ℕ} (x : LinTerm k) :
    prefixConcatCore p v₀ T ψ scale x =
      let v := evalWordMSD p v₀; let x' := x.weakenLast.weakenLast.weakenLast
      let y : LinTerm (k + 3) := .var (Fin.castSucc (Fin.castSucc (Fin.last k)))
      let z : LinTerm (k + 3) := .var (Fin.castSucc (Fin.last (k + 1)))
      let s : LinTerm (k + 3) := .var (Fin.last (k + 2))
      let ψy : BuchiRelFormula (k + 3) := weakenFormula (weakenFormula (liftVarZero k ψ))
      .ex (.ex (.ex (prenexAnd (.eq x' (y + (scale * v) • z))
        (prenexAnd ψy (prenexAnd (nextPowFormula p y s) (powerShiftUPFormula p T s z)))))) := rfl

/-- Definitional unfolding of `prefixConcatFormula`. -/
theorem prefixConcatFormula_def (p : ℕ) (v₀ : List (Fin p)) (T : UltimatelyPeriodicTuple)
    (ψ : BuchiRelFormula 1) {k : ℕ} (x : LinTerm k) :
    prefixConcatFormula p v₀ T ψ x = prefixConcatCore p v₀ T ψ 1 x := rfl

end Papers.arxiv_2010_12892
