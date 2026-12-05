module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Filmus, Or Meir, Avishay Tal,
   "Shrinkage under Random Projections, and Cubic Formula Lower Bounds for $\mathsf{AC}^0$",
   arXiv:2012.02210 (v3), https://arxiv.org/abs/2012.02210, DOI:
   https://doi.org/10.4086/toc.2023.v019a007. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Boolean.Formula.Poly
public import CslibFrontier.Computability.Circuit.Boolean.Formula.ConstantFree
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Parity
public import Cslib.Probability.PMF
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Circuit.Boolean.Simps
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definitions, Preliminaries, and Random Projections (`arXiv:2012.02210v3`, Sections 2–3, 6, 8)

This module defines the foundational objects and proves the preliminary facts and concrete random
projection examples from Yuval Filmus, Or Meir, and Avishay Tal, *Shrinkage under Random
Projections, and Cubic Formula Lower Bounds for $\mathsf{AC}^0$* (`arXiv:2012.02210v3`):

* Reuses canonical De Morgan formulas `Cslib.Circuits.Formula Boolean.signature n`, formula leaf
  complexity `Cslib.Circuits.Boolean.formulaSize` ($L(f)$), and formula depth complexity
  `Cslib.Circuits.Boolean.formulaDepth` ($D(f)$).
* Proves Fact 2.3 (`fact_subadditivity`), Fact 2.11 (`fact_am_gm`), Fact 2.12
  (`fact_special_cauchy_schwarz`), and Fact 4.5 (`fact_simplification_or`,
  `fact_simplification_and`).
* Formalizes variable-to-literal/constant projections `Projection n m`, function restrictions
  `projFun f π` ($f|_\pi$), variable substitutions `Projection.substVar π j σ`
  ($\pi_{y_j \gets \sigma}$), and all-zero evaluations `Projection.substAllZero π`
  ($\pi_{y \gets 0}$).
* Formalizes $(q_0, q_1)$-fixing and $q$-fixing random projections (Definition 3.4), proving
  Example 3.5 (`example_pRandomRestriction_isFixing`) for $p$-random restrictions.
* Formalizes $(q_0, q_1)$-hiding and $q$-hiding random projections (Definition 3.9), proving
  Example 3.11 (`example_randomMVariablesAlive_isHiding`) and Example 3.10
  (`example_randomEdge_isHiding`).
* Formalizes projection joins $\alpha \uplus \beta$ (Section 6), block-composition $f \diamond g$,
  the surjectivity function $\mathrm{Surj}_{\Sigma, r}$, its binary-encoded family
  $\mathrm{Surj}_n$,
  and the $g$-based Andreev function (Section 8).
-/

public section

namespace Papers.arxiv_2012_02210

open Finset Function
open scoped BigOperators ENNReal

/-! ## Section 2: De Morgan formulas, complexity measures, and basic inequalities -/

/-- Canonical De Morgan formula over `n` Boolean inputs (`v019a007.tex:470-480`). -/
public abbrev DeMorganFormula (n : ℕ) : Type :=
  Cslib.Circuits.Formula Cslib.Circuits.Boolean.signature n

/-- Canonical Boolean function on `n` bits (`{0, 1}^n → {0, 1}`). -/
public abbrev BoolFun (n : ℕ) : Type :=
  Cslib.BitString n → Bool

/-- Formula leaf complexity $L(f)$ (`v019a007.tex:482-489`), equal to `0` on constant functions. -/
public noncomputable abbrev formulaComplexity {n : ℕ} (f : BoolFun n) : ℕ :=
  Cslib.Circuits.Boolean.formulaSize f

/-- Formula depth complexity $D(f)$ (`v019a007.tex:482-489`), equal to `0` on constant functions. -/
public noncomputable abbrev depthComplexity {n : ℕ} (f : BoolFun n) : ℕ :=
  Cslib.Circuits.Boolean.formulaDepth f

/-- A function is constant when it takes a single value on all inputs. -/
@[expose]
def IsConstant {α β : Type*} (f : α → β) : Prop :=
  ∃ b : β, ∀ x, f x = b

theorem not_isConstant_iff {α : Type*} {f : α → Bool} :
    ¬ IsConstant f ↔ (∃ x, f x = true) ∧ (∃ y, f y = false) := by
  constructor
  · intro h
    refine ⟨by_contra fun hx => h ⟨false, fun x => ?_⟩,
      by_contra fun hy => h ⟨true, fun x => ?_⟩⟩
    · cases hfx : f x
      · rfl
      · exact False.elim (hx ⟨x, hfx⟩)
    · cases hfx : f x
      · exact False.elim (hy ⟨x, hfx⟩)
      · rfl
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ⟨b, hb⟩
    have hxy : true = false := hx.symm.trans ((hb x).trans (hb y).symm |>.trans hy)
    exact Bool.noConfusion hxy

theorem neZero_of_not_isConstant {n : ℕ} {f : BoolFun n} (hf : ¬ IsConstant f) : NeZero n := by
  refine ⟨fun hn => hf ?_⟩
  subst hn
  exact ⟨f Fin.elim0, fun x => congrArg f (Subsingleton.elim x Fin.elim0)⟩

theorem formulaComplexity_eq_zero_iff {n : ℕ} {f : BoolFun n} :
    formulaComplexity f = 0 ↔ IsConstant f := by
  constructor
  · intro h0
    obtain ⟨F, hF, hL⟩ := Cslib.Circuits.Boolean.exists_computes_leafSize_eq f
    have hFL : F.leafSize = 0 := hL.trans h0
    exact ⟨f (fun _ => false), fun x =>
      (hF x).symm.trans ((Cslib.Circuits.Formula.eval_eq_of_leafSize_eq_zero hFL
        Cslib.Circuits.Boolean.interpretation x (fun _ => false)).trans (hF _))⟩
  · rintro ⟨b, hb⟩
    have hfeq : f = fun _ => b := funext hb
    rw [hfeq]
    exact Cslib.Circuits.Boolean.formulaSize_const b

theorem formulaComplexity_pos_of_not_isConstant {n : ℕ} {f : BoolFun n} (hf : ¬ IsConstant f) :
    1 ≤ formulaComplexity f := by
  by_contra h
  exact hf (formulaComplexity_eq_zero_iff.mp (Nat.lt_one_iff.mp (not_le.mp h)))

/-- **Fact 2.3** (`fact:subadditivity`, `v019a007.tex:492-495`): subadditivity of formula leaf
complexity under conjunction and disjunction. -/
theorem fact_subadditivity {n : ℕ} (f₁ f₂ : BoolFun n) :
    formulaComplexity (fun x => f₁ x && f₂ x) ≤ formulaComplexity f₁ + formulaComplexity f₂ ∧
      formulaComplexity (fun x => f₁ x || f₂ x) ≤ formulaComplexity f₁ + formulaComplexity f₂ :=
  ⟨Cslib.Circuits.Boolean.formulaSize_and_le f₁ f₂,
    Cslib.Circuits.Boolean.formulaSize_or_le f₁ f₂⟩

/-- Literal notation $z^\sigma = z \oplus \sigma$ (`v019a007.tex:514-518`), so
$z^{\mathrm{false}} = z$ and $z^{\mathrm{true}} = \neg z$. -/
@[expose]
def litEval (z σ : Bool) : Bool :=
  xor z σ

@[simp]
theorem litEval_false (z : Bool) : litEval z false = z := by
  cases z <;> rfl

@[simp]
theorem litEval_true (z : Bool) : litEval z true = !z := by
  cases z <;> rfl

/-- **Fact 2.11** (AM–GM inequality, `v019a007.tex:554-561`): for $x, y \ge 0$,
$\sqrt{x \cdot y} \le \frac{x + y}{2}$. -/
theorem fact_am_gm {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x * y) ≤ (x + y) / 2 := by
  have hsq : 0 ≤ (Real.sqrt x - Real.sqrt y) ^ 2 := sq_nonneg _
  have hexp : (Real.sqrt x - Real.sqrt y) ^ 2 =
      x + y - 2 * (Real.sqrt x * Real.sqrt y) := by
    nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy]
  rw [Real.sqrt_mul hx]
  linarith

/-- **Fact 2.12** (`fact:special-cauchy-schwarz`, `v019a007.tex:563-568`): for $t$ non-negative real
numbers $x_1, \dots, x_t$, $\sum_i \sqrt{x_i} \le \sqrt{t} \cdot \sqrt{\sum_i x_i}$. -/
theorem fact_special_cauchy_schwarz {ι : Type*} (s : Finset ι) {x : ι → ℝ}
    (hx : ∀ i ∈ s, 0 ≤ x i) :
    ∑ i ∈ s, Real.sqrt (x i) ≤ Real.sqrt s.card * Real.sqrt (∑ i ∈ s, x i) := by
  have hsum_nonneg : 0 ≤ ∑ i ∈ s, Real.sqrt (x i) :=
    Finset.sum_nonneg fun i hi => Real.sqrt_nonneg _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => Real.sqrt (x i))
  have h1 : ∑ _ ∈ s, (1 : ℝ) ^ 2 = s.card := by simp
  have h2 : ∑ i ∈ s, (Real.sqrt (x i)) ^ 2 = ∑ i ∈ s, x i :=
    Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hx i hi)
  have h3 : ∑ i ∈ s, (1 : ℝ) * Real.sqrt (x i) = ∑ i ∈ s, Real.sqrt (x i) := by simp
  rw [h1, h2, h3] at hcs
  have hrhs_nonneg : 0 ≤ Real.sqrt s.card * Real.sqrt (∑ i ∈ s, x i) := by positivity
  have hsq_rhs : (Real.sqrt s.card * Real.sqrt (∑ i ∈ s, x i)) ^ 2 =
      (s.card : ℝ) * ∑ i ∈ s, x i := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg hx)]
  nlinarith [sq_nonneg (Real.sqrt s.card * Real.sqrt (∑ i ∈ s, x i) - ∑ i ∈ s, Real.sqrt (x i))]

/-! ## Section 3: Projections, variable substitutions, and Fact 4.5 -/

/-- Image of a single variable under a projection to $y_1, \dots, y_m$ (`v019a007.tex:585-598`):
either a Boolean constant in $\{0, 1\}$ or a literal $y_j^\tau \in \{y_j, \overline{y}_j\}$. -/
inductive ProjVal (m : ℕ) : Type
  | const (b : Bool) : ProjVal m
  | lit (j : Fin m) (neg : Bool) : ProjVal m
  deriving DecidableEq

namespace ProjVal

/-- Equivalence between `ProjVal m` and `Bool ⊕ (Fin m × Bool)` for `Fintype` instances. -/
def equivSum (m : ℕ) : ProjVal m ≃ Bool ⊕ (Fin m × Bool) where
  toFun
    | .const b => .inl b
    | .lit j neg => .inr (j, neg)
  invFun
    | .inl b => .const b
    | .inr (j, neg) => .lit j neg
  left_inv v := by cases v <;> rfl
  right_inv s := by rcases s with b | ⟨j, neg⟩ <;> rfl

instance instFintype (m : ℕ) : Fintype (ProjVal m) :=
  Fintype.ofEquiv (Bool ⊕ (Fin m × Bool)) (equivSum m).symm

/-- Evaluate a `ProjVal m` on an assignment $y \in \{0, 1\}^m$. -/
@[expose]
def eval {m : ℕ} : ProjVal m → Cslib.BitString m → Bool
  | .const b, _ => b
  | .lit j neg, y => litEval (y j) neg

@[simp]
theorem eval_const {m : ℕ} (b : Bool) (y : Cslib.BitString m) :
    (ProjVal.const b).eval y = b :=
  rfl

@[simp]
theorem eval_lit {m : ℕ} (j : Fin m) (neg : Bool) (y : Cslib.BitString m) :
    (ProjVal.lit j neg).eval y = xor (y j) neg :=
  rfl

/-- Underlying variable $\mathrm{var}(\ell)$ (`v019a007.tex:520-523`), or `none` on constants. -/
@[expose]
def var? {m : ℕ} : ProjVal m → Option (Fin m)
  | .const _ => none
  | .lit j _ => some j

@[simp]
theorem var?_const {m : ℕ} (b : Bool) : (ProjVal.const b : ProjVal m).var? = none :=
  rfl

@[simp]
theorem var?_lit {m : ℕ} (j : Fin m) (neg : Bool) :
    (ProjVal.lit j neg).var? = some j :=
  rfl

/-- Whether a `ProjVal m` is a literal (i.e., $\notin \{0, 1\}$). -/
@[expose]
def isLit {m : ℕ} (v : ProjVal m) : Prop :=
  v.var?.isSome

theorem isLit_iff_exists {m : ℕ} {v : ProjVal m} :
    v.isLit ↔ ∃ j neg, v = .lit j neg := by
  cases v <;> simp [isLit]

/-- Substitute bit `σ` for variable `y_j` in a single `ProjVal m` (`v019a007.tex:600-604`). -/
@[expose]
def substVar {m : ℕ} (v : ProjVal m) (j : Fin m) (σ : Bool) : ProjVal m :=
  match v with
  | .const b => .const b
  | .lit k neg => if k = j then .const (xor σ neg) else .lit k neg

@[simp]
theorem substVar_const {m : ℕ} (b : Bool) (j : Fin m) (σ : Bool) :
    (ProjVal.const b : ProjVal m).substVar j σ = .const b :=
  rfl

@[simp]
theorem substVar_lit_self {m : ℕ} (j : Fin m) (neg σ : Bool) :
    (ProjVal.lit j neg).substVar j σ = .const (xor σ neg) := by
  simp [substVar]

theorem substVar_lit_of_ne {m : ℕ} {k j : Fin m} (h : k ≠ j) (neg σ : Bool) :
    (ProjVal.lit k neg).substVar j σ = .lit k neg := by
  simp [substVar, h]

theorem substVar_lit {m : ℕ} (k j : Fin m) (neg σ : Bool) :
    (ProjVal.lit k neg).substVar j σ = if k = j then .const (xor σ neg) else .lit k neg :=
  rfl

@[simp]
theorem eval_substVar {m : ℕ} (v : ProjVal m) (j : Fin m) (σ : Bool) (y : Cslib.BitString m) :
    (v.substVar j σ).eval y = v.eval (Function.update y j σ) := by
  cases v with
  | const b => rfl
  | lit k neg =>
    by_cases h : k = j
    · subst h
      simp [substVar]
    · simp [substVar, h]

/-- Convert a `ProjVal m` to a 0-or-1-leaf `DeMorganFormula m`. -/
def toFormula {m : ℕ} : ProjVal m → DeMorganFormula m
  | .const b => Cslib.Circuits.Formula.const b
  | .lit j false => Cslib.Circuits.Formula.input j
  | .lit j true => (Cslib.Circuits.Formula.input j).not

@[simp]
theorem eval_toFormula {m : ℕ} (v : ProjVal m) (y : Cslib.BitString m) :
    v.toFormula.eval Cslib.Circuits.Boolean.interpretation y = v.eval y := by
  rcases v with b | ⟨j, _ | _⟩ <;> simp [toFormula]

theorem leafSize_toFormula_le_one {m : ℕ} (v : ProjVal m) :
    v.toFormula.leafSize ≤ 1 := by
  rcases v with b | ⟨j, _ | _⟩ <;> simp [toFormula]

end ProjVal

/-- A projection $\pi$ from $x_1, \dots, x_n$ to $y_1, \dots, y_m$ (`v019a007.tex:585-598`). -/
public abbrev Projection (n m : ℕ) : Type :=
  Fin n → ProjVal m

namespace Projection

/-- Evaluate a projection $\pi$ on $y \in \{0, 1\}^m$ to obtain $x \in \{0, 1\}^n$. -/
@[expose]
def eval {n m : ℕ} (π : Projection n m) (y : Cslib.BitString m) : Cslib.BitString n :=
  fun i => (π i).eval y

/-- Substitute $y_j \gets \sigma$ in a projection $\pi$ (`v019a007.tex:600-604`). -/
@[expose]
def substVar {n m : ℕ} (π : Projection n m) (j : Fin m) (σ : Bool) : Projection n m :=
  fun i => (π i).substVar j σ

/-- Substitute $0$ (`false`) for all remaining variables $y_1, \dots, y_m$ (`v019a007.tex:1355`). -/
@[expose]
def substAllZero {n m : ℕ} (π : Projection n m) : Cslib.BitString n :=
  π.eval (fun _ => false)

theorem eval_apply {n m : ℕ} (π : Projection n m) (y : Cslib.BitString m) (i : Fin n) :
    π.eval y i = (π i).eval y :=
  rfl

theorem substVar_apply {n m : ℕ} (π : Projection n m) (j : Fin m) (σ : Bool) (i : Fin n) :
    (π.substVar j σ) i = (π i).substVar j σ :=
  rfl

theorem substAllZero_eq {n m : ℕ} (π : Projection n m) :
    π.substAllZero = π.eval (fun _ => false) :=
  rfl

@[simp]
theorem eval_substVar {n m : ℕ} (π : Projection n m) (j : Fin m) (σ : Bool)
    (y : Cslib.BitString m) :
    (π.substVar j σ).eval y = π.eval (Function.update y j σ) := by
  funext i
  exact ProjVal.eval_substVar (π i) j σ y

theorem substVar_comm {n m : ℕ} (π : Projection n m) {j k : Fin m} (hjk : j ≠ k)
    (σ τ : Bool) :
    (π.substVar j σ).substVar k τ = (π.substVar k τ).substVar j σ := by
  funext i
  simp only [Projection.substVar]
  rcases π i with b | ⟨u, neg⟩
  · rfl
  · by_cases huj : u = j
    · subst huj
      simp [ProjVal.substVar, hjk]
    · by_cases huk : u = k
      · subst huk
        simp [ProjVal.substVar, huj]
      · simp [ProjVal.substVar, huj, huk]

end Projection

/-- Restriction $f|_\pi : \{0, 1\}^m \to \{0, 1\}$ of $f$ under projection $\pi$
(`v019a007.tex:590-596`). -/
@[expose]
def projFun {n m : ℕ} (f : BoolFun n) (π : Projection n m) : BoolFun m :=
  fun y => f (π.eval y)

theorem projFun_apply {n m : ℕ} (f : BoolFun n) (π : Projection n m) (y : Cslib.BitString m) :
    projFun f π y = f (π.eval y) :=
  rfl

@[simp]
theorem projFun_substVar {n m : ℕ} (f : BoolFun n) (π : Projection n m) (j : Fin m) (σ : Bool) :
    projFun f (π.substVar j σ) = fun y => projFun f π (Function.update y j σ) := by
  funext y
  simp [projFun]

/-- Apply a projection $\pi$ directly to a De Morgan formula $\phi$ and simplify constants/double
negations. -/
def projFormula {n m : ℕ} (F : DeMorganFormula n) (π : Projection n m) : DeMorganFormula m :=
  (F.bind fun i => (π i).toFormula).restrict Cslib.BitString.PartialAssignment.empty

@[simp]
theorem eval_projFormula {n m : ℕ} (F : DeMorganFormula n) (π : Projection n m)
    (y : Cslib.BitString m) :
    (projFormula F π).eval Cslib.Circuits.Boolean.interpretation y =
      projFun (F.eval Cslib.Circuits.Boolean.interpretation) π y := by
  simp [projFormula, projFun, Cslib.Circuits.Formula.eval_bind]
  rfl

theorem leafSize_projFormula_le {n m : ℕ} (F : DeMorganFormula n) (π : Projection n m) :
    (projFormula F π).leafSize ≤ F.leafSize := by
  calc (projFormula F π).leafSize
      ≤ (F.bind fun i => (π i).toFormula).leafSizeIn
          Cslib.BitString.PartialAssignment.empty.free :=
        Cslib.Circuits.Formula.leafSize_restrict_le _ _
    _ ≤ (F.bind fun i => (π i).toFormula).leafSize :=
        Cslib.Circuits.Formula.leafSizeIn_le_leafSize _ _
    _ ≤ F.leafSize :=
        F.leafSize_bind_le fun i => ProjVal.leafSize_toFormula_le_one (π i)

theorem formulaComplexity_projFun_le {n m : ℕ} (f : BoolFun n) (π : Projection n m) :
    formulaComplexity (projFun f π) ≤ formulaComplexity f := by
  obtain ⟨F, hF, hFL⟩ := Cslib.Circuits.Boolean.exists_computes_leafSize_eq f
  have hcomp : (projFormula F π).Computes Cslib.Circuits.Boolean.interpretation (projFun f π) := by
    intro y
    rw [eval_projFormula, show F.eval Cslib.Circuits.Boolean.interpretation = f from funext hF]
  exact (Cslib.Circuits.Boolean.formulaSize_le hcomp).trans
    ((leafSize_projFormula_le F π).trans hFL.le)

/-- **Fact 4.5** (One-variable simplification rule for OR, `fact:simplification-rules`,
`v019a007.tex:1225-1234`): $y_j^\sigma \vee h = y_j^\sigma \vee h_{y_j \gets \sigma}$. -/
theorem fact_simplification_or {m : ℕ} (h : BoolFun m) (j : Fin m) (σ : Bool) :
    (fun y => litEval (y j) σ || h y) =
      (fun y => litEval (y j) σ || h (Function.update y j σ)) := by
  funext y
  by_cases hy : y j = σ
  · have hupd : Function.update y j σ = y := by
      rw [← hy, Function.update_eq_self]
    rw [hupd]
  · have hlit : litEval (y j) σ = true := by
      cases hyj : y j <;> cases σ <;> simp_all [litEval]
    simp [hlit]

/-- **Fact 4.5** (One-variable simplification rule for AND, `fact:simplification-rules`,
`v019a007.tex:1225-1234`): $y_j^\sigma \wedge h =
  y_j^\sigma \wedge h_{y_j \gets \overline{\sigma}}$. -/
theorem fact_simplification_and {m : ℕ} (h : BoolFun m) (j : Fin m) (σ : Bool) :
    (fun y => litEval (y j) σ && h y) =
      (fun y => litEval (y j) σ && h (Function.update y j (!σ))) := by
  funext y
  by_cases hy : y j = !σ
  · have hupd : Function.update y j (!σ) = y := by
      rw [← hy, Function.update_eq_self]
    rw [hupd]
  · have hlit : litEval (y j) σ = false := by
      cases hyj : y j <;> cases σ <;> simp_all [litEval]
    simp [hlit]

theorem nnf_constantFree_one_le_leafSize {m : ℕ} {F : DeMorganFormula m}
    (hNNF : F.IsNNF) (hCF : F.IsConstantFree) : 1 ≤ F.leafSize := by
  induction hNNF with
  | input _ => simp
  | not_input _ => simp
  | const _ => exact False.elim hCF
  | and _ _ ihL _ =>
    have := ihL hCF.1
    simp only [Cslib.Circuits.Formula.leafSize_and]
    omega
  | or _ _ ihL _ =>
    have := ihL hCF.1
    simp only [Cslib.Circuits.Formula.leafSize_or]
    omega

private theorem nnf_constantFree_leafSize_le_one {m : ℕ} {H : DeMorganFormula m}
    (hHnnf : H.IsNNF) (hHcf : H.IsConstantFree) (hHleaf : H.leafSize ≤ 1) :
    ∃ (j : Fin m) (τ : Bool),
      ∀ y, H.eval Cslib.Circuits.Boolean.interpretation y = litEval (y j) τ := by
  cases hHnnf with
  | input j => exact ⟨j, false, fun y => by simp⟩
  | not_input j => exact ⟨j, true, fun y => by simp⟩
  | const _ => exact False.elim hHcf
  | @and A B hA hB =>
    exfalso
    have hposA := nnf_constantFree_one_le_leafSize hA hHcf.1
    have hposB := nnf_constantFree_one_le_leafSize hB hHcf.2
    simp only [Cslib.Circuits.Formula.leafSize_and] at hHleaf
    omega
  | @or A B hA hB =>
    exfalso
    have hposA := nnf_constantFree_one_le_leafSize hA hHcf.1
    have hposB := nnf_constantFree_one_le_leafSize hB hHcf.2
    simp only [Cslib.Circuits.Formula.leafSize_or] at hHleaf
    omega

/-- Formula complexity characterization $L(g) = 1$: $g$ is a single literal $y_j^\tau$. -/
theorem formulaComplexity_eq_one_iff {m : ℕ} {g : BoolFun m} :
    formulaComplexity g = 1 ↔ ∃ (j : Fin m) (τ : Bool), g = fun y => litEval (y j) τ := by
  constructor
  · intro h1
    obtain ⟨F, hF, hFL⟩ := Cslib.Circuits.Boolean.exists_computes_leafSize_eq g
    let H := (F.restrict Cslib.BitString.PartialAssignment.empty).nnf false
    have hHeval : ∀ y, H.eval Cslib.Circuits.Boolean.interpretation y = g y := by
      intro y
      simp [H, hF y]
    have hHleaf : H.leafSize ≤ 1 := by
      have hr := Cslib.Circuits.Formula.leafSize_restrict_le
        Cslib.BitString.PartialAssignment.empty F
      simp only [Cslib.BitString.PartialAssignment.free_empty,
        Cslib.Circuits.Formula.leafSizeIn_univ] at hr
      simpa [H, hFL, h1] using hr
    have hHnnf : H.IsNNF := Cslib.Circuits.Formula.isNNF_nnf _ false
    rcases Cslib.Circuits.Formula.restrict_eq_const_or_isSimplified
        Cslib.BitString.PartialAssignment.empty F with ⟨b, hb⟩ | hsimp
    · exfalso
      have hconst : g = fun _ => b := funext fun y => by
        have := hHeval y
        simp [H, hb] at this
        exact this.symm
      rw [hconst] at h1
      have h0 : formulaComplexity (fun _ : Cslib.BitString m => b) = 0 :=
        Cslib.Circuits.Boolean.formulaSize_const b
      omega
    · obtain ⟨j, τ, hj⟩ :=
        nnf_constantFree_leafSize_le_one hHnnf (hsimp.isConstantFree.nnf false) hHleaf
      exact ⟨j, τ, funext fun y => (hHeval y).symm.trans (hj y)⟩
  · rintro ⟨j, τ, rfl⟩
    have hnot_const : ¬ IsConstant (fun y : Cslib.BitString m => litEval (y j) τ) := by
      rw [not_isConstant_iff]
      refine ⟨⟨Function.update (fun _ => false) j (!τ), ?_⟩,
        ⟨Function.update (fun _ => false) j τ, ?_⟩⟩ <;> cases τ <;> simp [litEval]
    have hge : 1 ≤ formulaComplexity (fun y : Cslib.BitString m => litEval (y j) τ) :=
      formulaComplexity_pos_of_not_isConstant hnot_const
    have hle : formulaComplexity (fun y : Cslib.BitString m => litEval (y j) τ) ≤ 1 := by
      cases τ
      · exact (Cslib.Circuits.Boolean.formulaSize_le
          (f := fun y => litEval (y j) false)
          (F := Cslib.Circuits.Formula.input j) fun y => by simp).trans_eq (by simp)
      · exact (Cslib.Circuits.Boolean.formulaSize_le
          (f := fun y => litEval (y j) true)
          (F := (Cslib.Circuits.Formula.input j).not) fun y => by simp).trans_eq (by simp)
    omega

/-! ## Finite-support probability and expectation helpers on `PMF` -/

/-- Probability of an event `E` under a `PMF` over a `Fintype`. -/
@[expose] noncomputable def probPMF {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (E : Set Ω) : ℝ :=
  ∑ ω : Ω, @ite ℝ (ω ∈ E) (Classical.propDecidable _) (μ ω).toReal 0

/-- Expectation of a real-valued random variable `g` under a `PMF` over a `Fintype`. -/
@[expose] noncomputable def expectPMF {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (g : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, (μ ω).toReal * g ω

theorem sum_toReal_pmf {Ω : Type*} [Fintype Ω] (μ : PMF Ω) :
    ∑ ω : Ω, (μ ω).toReal = 1 := by
  have htsum : ∑' ω : Ω, μ ω = 1 := μ.tsum_coe
  rw [tsum_fintype] at htsum
  have hne_top : ∀ ω ∈ (Finset.univ : Finset Ω), μ ω ≠ ⊤ := fun ω _ => μ.apply_ne_top ω
  rw [← ENNReal.toReal_sum hne_top, htsum, ENNReal.toReal_one]

theorem probPMF_nonneg {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (E : Set Ω) :
    0 ≤ probPMF μ E := by
  unfold probPMF
  exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

theorem probPMF_univ {Ω : Type*} [Fintype Ω] (μ : PMF Ω) :
    probPMF μ Set.univ = 1 := by
  simp [probPMF, sum_toReal_pmf]

theorem probPMF_le_one {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (E : Set Ω) :
    probPMF μ E ≤ 1 := by
  rw [← probPMF_univ μ]
  unfold probPMF
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases h : ω ∈ E <;> simp [h, ENNReal.toReal_nonneg]

theorem probPMF_mono {Ω : Type*} [Fintype Ω] (μ : PMF Ω) {E₁ E₂ : Set Ω} (h : E₁ ⊆ E₂) :
    probPMF μ E₁ ≤ probPMF μ E₂ := by
  unfold probPMF
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases h1 : ω ∈ E₁
  · have h2 : ω ∈ E₂ := h h1
    simp [h1, h2]
  · simp only [h1, ↓reduceIte]
    split_ifs <;> positivity

theorem probPMF_union_le {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (E₁ E₂ : Set Ω) :
    probPMF μ (E₁ ∪ E₂) ≤ probPMF μ E₁ + probPMF μ E₂ := by
  rw [probPMF, probPMF, probPMF, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases h1 : ω ∈ E₁ <;> by_cases h2 : ω ∈ E₂ <;> simp [h1, h2, ENNReal.toReal_nonneg]

theorem probPMF_biUnion_le {Ω ι : Type*} [Fintype Ω] (μ : PMF Ω) (s : Finset ι)
    (E : ι → Set Ω) :
    probPMF μ (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, probPMF μ (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [probPMF]
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hu := probPMF_union_le μ (E a) (⋃ i ∈ s, E i)
    linarith

theorem probPMF_singleton {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (ω₀ : Ω) :
    probPMF μ {ω₀} = (μ ω₀).toReal := by
  classical
  simp [probPMF]

theorem probPMF_eq_sum {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (E : Set Ω) [DecidablePred (· ∈ E)] :
    probPMF μ E = ∑ ω : Ω, if ω ∈ E then (μ ω).toReal else 0 := by
  unfold probPMF
  exact Finset.sum_congr rfl fun ω _ => by by_cases h : ω ∈ E <;> simp [h]

@[simp] theorem probPMF_empty {Ω : Type*} [Fintype Ω] (μ : PMF Ω) : probPMF μ ∅ = 0 := by
  simp [probPMF]

theorem probPMF_eq_zero_of_forall_notMem {Ω : Type*} [Fintype Ω] (μ : PMF Ω) {E : Set Ω}
    (h : ∀ ω, ω ∉ E) : probPMF μ E = 0 := by
  rw [Set.eq_empty_of_forall_notMem h, probPMF_empty]

theorem probPMF_eq_of_support {Ω : Type*} [Fintype Ω] (μ : PMF Ω) {E₁ E₂ : Set Ω}
    (h : ∀ ω ∈ μ.support, ω ∈ E₁ ↔ ω ∈ E₂) : probPMF μ E₁ = probPMF μ E₂ := by
  classical
  unfold probPMF
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hs : ω ∈ μ.support
  · by_cases h2 : ω ∈ E₂
    · simp [h2, (h ω hs).mpr h2]
    · simp [h2, mt (h ω hs).mp h2]
  · simp [not_not.mp hs]

theorem probPMF_le_of_support {Ω : Type*} [Fintype Ω] (μ : PMF Ω) {E₁ E₂ : Set Ω}
    (h : ∀ ω ∈ μ.support, ω ∈ E₁ → ω ∈ E₂) : probPMF μ E₁ ≤ probPMF μ E₂ := by
  classical
  unfold probPMF
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hs : ω ∈ μ.support
  · by_cases h1 : ω ∈ E₁
    · simp [h1, h ω hs h1]
    · simp only [h1, ↓reduceIte]; split_ifs <;> positivity
  · simp [not_not.mp hs]

theorem probPMF_eq_one_of_support {Ω : Type*} [Fintype Ω] (μ : PMF Ω) {E : Set Ω}
    (h : ∀ ω ∈ μ.support, ω ∈ E) : probPMF μ E = 1 :=
  (probPMF_eq_of_support μ fun ω hω => ⟨fun _ => trivial, fun _ => h ω hω⟩).trans (probPMF_univ μ)

theorem probPMF_map {α β : Type*} [Fintype α] [Fintype β] (ν : PMF α) (f : α → β) (S : Set β) :
    probPMF (ν.map f) S = probPMF ν {a | f a ∈ S} := by
  classical
  rw [probPMF_eq_sum, probPMF_eq_sum]
  have hmv : ∀ b, (ν.map f b).toReal = ∑ a, if f a = b then (ν a).toReal else 0 := fun b => by
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum fun _ _ => by split_ifs <;> simp [PMF.apply_ne_top]]
    exact Finset.sum_congr rfl fun a _ => by
      by_cases h : f a = b
      · simp [h]
      · simp [h, Ne.symm h]
  simp_rw [hmv]
  trans ∑ b, ∑ a, if b ∈ S ∧ f a = b then (ν a).toReal else 0
  · exact Finset.sum_congr rfl fun b _ => by by_cases hS : b ∈ S <;> simp [hS]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single (f a)]
    · simp
    · intro b _ hne; simp [hne.symm]
    · intro h; exact False.elim (h (Finset.mem_univ _))

theorem expectPMF_eq_sum {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (g : Ω → ℝ) :
    expectPMF μ g = ∑ ω : Ω, (μ ω).toReal * g ω := rfl

@[simp] theorem expectPMF_zero {Ω : Type*} [Fintype Ω] (μ : PMF Ω) :
    expectPMF μ (fun _ => 0) = 0 := by simp [expectPMF]

theorem expectPMF_mono {Ω : Type*} [Fintype Ω] (μ : PMF Ω) {g₁ g₂ : Ω → ℝ}
    (h : ∀ ω, g₁ ω ≤ g₂ ω) :
    expectPMF μ g₁ ≤ expectPMF μ g₂ :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) ENNReal.toReal_nonneg

theorem expectPMF_nonneg {Ω : Type*} [Fintype Ω] (μ : PMF Ω) {g : Ω → ℝ}
    (h : ∀ ω, 0 ≤ g ω) :
    0 ≤ expectPMF μ g :=
  Finset.sum_nonneg fun ω _ => mul_nonneg ENNReal.toReal_nonneg (h ω)

theorem expectPMF_add {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (g₁ g₂ : Ω → ℝ) :
    expectPMF μ (fun ω => g₁ ω + g₂ ω) = expectPMF μ g₁ + expectPMF μ g₂ := by
  simp only [expectPMF, mul_add, Finset.sum_add_distrib]

theorem expectPMF_const_mul {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (c : ℝ) (g : Ω → ℝ) :
    expectPMF μ (fun ω => c * g ω) = c * expectPMF μ g := by
  simp only [expectPMF, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem expectPMF_sum {Ω ι : Type*} [Fintype Ω] (μ : PMF Ω) (s : Finset ι)
    (g : ι → Ω → ℝ) :
    expectPMF μ (fun ω => ∑ i ∈ s, g i ω) = ∑ i ∈ s, expectPMF μ (g i) := by
  simp only [expectPMF, Finset.mul_sum]
  exact Finset.sum_comm

theorem expectPMF_indicator_eq_probPMF {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (E : Set Ω)
    [DecidablePred (· ∈ E)] :
    expectPMF μ (fun ω => if ω ∈ E then (1 : ℝ) else 0) = probPMF μ E := by
  unfold expectPMF probPMF
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : ω ∈ E <;> simp [h]

/-! ## Section 3.1: Fixing projections and Example 3.5 -/

/-- **Definition 3.4** (`def:fixing-projections`, `v019a007.tex:623-633`): a random projection
$\boldsymbol{\pi}$ is a $(q_0, q_1)$-fixing projection when $q_0, q_1 \ge 0$ and for every target
projection $\pi$, bit $\sigma$, and input coordinate $i$,
$\Pr[\boldsymbol{\pi}(x_i) \notin \{0,
  1\} \wedge \boldsymbol{\pi}_{\mathrm{var}(\boldsymbol{\pi}(x_i)) \gets \sigma} =
    \pi] \le q_\sigma \cdot \Pr[\boldsymbol{\pi} = \pi]$. -/
@[expose] def IsPairFixingProjection {n m : ℕ} (q₀ q₁ : ℝ) (μ : PMF (Projection n m)) : Prop :=
  0 ≤ q₀ ∧ 0 ≤ q₁ ∧
    ∀ (π : Projection n m) (σ : Bool) (i : Fin n),
      probPMF μ {π' | ∃ j : Fin m, (π' i).var? = some j ∧ π'.substVar j σ = π} ≤
        (if σ then q₁ else q₀) * (μ π).toReal

/-- **Definition 3.4** (`def:fixing-projections`, `v019a007.tex:633`): a $q$-fixing projection is a
$(q_0, q_1)$-fixing projection with $q = \sqrt{q_0 \cdot q_1}$. -/
@[expose] def IsFixingProjection {n m : ℕ} (q : ℝ) (μ : PMF (Projection n m)) : Prop :=
  ∃ q₀ q₁ : ℝ, IsPairFixingProjection q₀ q₁ μ ∧ q = Real.sqrt (q₀ * q₁)

theorem IsFixingProjection.nonneg {n m : ℕ} {q : ℝ} {μ : PMF (Projection n m)}
    (h : IsFixingProjection q μ) : 0 ≤ q := by
  obtain ⟨_, _, -, rfl⟩ := h
  exact Real.sqrt_nonneg _

theorem IsPairFixingProjection.mono {n m : ℕ} {q₀ q₁ q₀' q₁' : ℝ} {μ : PMF (Projection n m)}
    (h : IsPairFixingProjection q₀ q₁ μ) (h₀ : q₀ ≤ q₀') (h₁ : q₁ ≤ q₁') :
    IsPairFixingProjection q₀' q₁' μ := by
  refine ⟨h.1.trans h₀, h.2.1.trans h₁, fun π σ i => (h.2.2 π σ i).trans ?_⟩
  refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
  cases σ <;> simp [h₀, h₁]

theorem IsFixingProjection.mono {n m : ℕ} {q q' : ℝ} {μ : PMF (Projection n m)}
    (h : IsFixingProjection q μ) (hle : q ≤ q') :
    IsFixingProjection q' μ := by
  obtain ⟨q₀, q₁, hp, rfl⟩ := h
  have hq'0 : 0 ≤ q' := (Real.sqrt_nonneg _).trans hle
  have hprod : q₀ * q₁ ≤ q' ^ 2 := by
    have := Real.sq_sqrt (mul_nonneg hp.1 hp.2.1)
    nlinarith [Real.sqrt_nonneg (q₀ * q₁)]
  by_cases hq₁ : q₁ = 0
  · subst hq₁
    by_cases hq₀ : q₀ = 0
    · subst hq₀
      exact ⟨q', q', hp.mono hq'0 hq'0, (Real.sqrt_mul_self hq'0).symm⟩
    · have hq₀pos : 0 < q₀ := lt_of_le_of_ne hp.1 (Ne.symm hq₀)
      refine ⟨q₀, q' ^ 2 / q₀, hp.mono le_rfl (by positivity), ?_⟩
      have hmul : q₀ * (q' ^ 2 / q₀) = q' ^ 2 := mul_div_cancel₀ _ hq₀
      rw [hmul, Real.sqrt_sq hq'0]
  · have hq₁pos : 0 < q₁ := lt_of_le_of_ne hp.2.1 (Ne.symm hq₁)
    have hge : q₀ ≤ q' ^ 2 / q₁ := (le_div_iff₀ hq₁pos).mpr hprod
    refine ⟨q' ^ 2 / q₁, q₁, hp.mono hge le_rfl, ?_⟩
    have hmul : q' ^ 2 / q₁ * q₁ = q' ^ 2 := div_mul_cancel₀ _ hq₁
    rw [hmul, Real.sqrt_sq hq'0]

/-- Single-coordinate distribution of a $p$-random restriction (`v019a007.tex:673-681`): leaves
$x_i$ alive with probability $p$ and fixes $x_i$ to $0$ or $1$ with probability $(1 - p) / 2$
each. -/
noncomputable def pRandomCoord (n : ℕ) (i : Fin n) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    PMF (ProjVal n) :=
  PMF.ofFintype
    (fun v =>
      if v = .lit i false then ENNReal.ofReal p
      else if v = .const false then ENNReal.ofReal ((1 - p) / 2)
      else if v = .const true then ENNReal.ofReal ((1 - p) / 2)
      else 0)
    (by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (ProjVal.lit i false))]
      have hmem0 : (ProjVal.const false : ProjVal n) ∈ Finset.univ.erase (.lit i false) := by simp
      rw [← Finset.add_sum_erase _ _ hmem0]
      have hmem1 : (ProjVal.const true : ProjVal n) ∈
          (Finset.univ.erase (.lit i false)).erase (.const false) := by simp
      rw [← Finset.add_sum_erase _ _ hmem1]
      have hzero : ∑ x ∈ ((Finset.univ.erase (ProjVal.lit i false)).erase (.const false)).erase
          (.const true),
          (if x = ProjVal.lit i false then ENNReal.ofReal p
           else if x = .const false then ENNReal.ofReal ((1 - p) / 2)
           else if x = .const true then ENNReal.ofReal ((1 - p) / 2) else 0) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        simp only [Finset.mem_erase, ne_eq] at hx
        rcases hx with ⟨hx3, hx2, hx1, -⟩
        simp [hx1, hx2, hx3]
      rw [hzero, add_zero]
      simp only [↓reduceIte, ProjVal.const.injEq, Bool.true_eq_false, reduceCtorEq]
      have hhalf : 0 ≤ (1 - p) / 2 := by linarith
      rw [← ENNReal.ofReal_add hhalf hhalf, ← ENNReal.ofReal_add hp0 (by linarith)]
      norm_num)

/-- Product distribution over `Fin n → α` from independent coordinate `PMF`s. -/
noncomputable def prodFinPMF {α : Type*} : {n : ℕ} → (Fin n → PMF α) → PMF (Fin n → α)
  | 0, _ => PMF.pure Fin.elim0
  | n + 1, μs =>
    (μs 0).bind fun a₀ =>
      (prodFinPMF (fun i : Fin n => μs i.succ)).map fun f => Fin.cons a₀ f

theorem prodFinPMF_apply {α : Type*} :
    ∀ {n : ℕ} (μs : Fin n → PMF α) (x : Fin n → α),
      prodFinPMF μs x = ∏ i : Fin n, μs i (x i)
  | 0, _, x => by
    have hx : x = Fin.elim0 := Subsingleton.elim x Fin.elim0
    subst hx
    simp [prodFinPMF]
  | n + 1, μs, x => by
    classical
    rw [prodFinPMF, PMF.bind_apply, tsum_eq_single (x 0)]
    · have hmap : (prodFinPMF (fun i : Fin n => μs i.succ)).map (Fin.cons (x 0)) x =
          prodFinPMF (fun i : Fin n => μs i.succ) (Fin.tail x) := by
        rw [PMF.map_apply, tsum_eq_single (Fin.tail x)]
        · simp [Fin.cons_self_tail]
        · intro f hf
          have hne : x ≠ Fin.cons (x 0) f := fun heq => by
            apply hf
            have := congrArg Fin.tail heq
            simpa using this.symm
          simp [hne]
      rw [hmap, prodFinPMF_apply (fun i : Fin n => μs i.succ) (Fin.tail x), Fin.prod_univ_succ]
      rfl
    · intro a ha
      have hmap0 : (prodFinPMF (fun i : Fin n => μs i.succ)).map (Fin.cons a) x = 0 := by
        rw [PMF.map_apply, tsum_eq_zero_iff]
        intro f
        have hne : x ≠ Fin.cons a f := fun heq => ha (by simpa using (congrFun heq 0).symm)
        simp [hne]
      rw [hmap0, mul_zero]

/-- The $p$-random restriction over $x_1, \dots, x_n$ (`v019a007.tex:673-681`). -/
noncomputable def pRandomRestriction (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    PMF (Projection n n) :=
  prodFinPMF fun i => pRandomCoord n i p hp0 hp1

/-- **Example 3.5** (`v019a007.tex:638-682`): a $p$-random restriction ($0 \le p < 1$) is a
$(\frac{2p}{1-p}, \frac{2p}{1-p})$-fixing projection (hence $\frac{2p}{1-p}$-fixing). -/
theorem example_pRandomRestriction_isFixing (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    IsPairFixingProjection (2 * p / (1 - p)) (2 * p / (1 - p))
      (pRandomRestriction n p hp0 hp1.le) ∧
    IsFixingProjection (2 * p / (1 - p)) (pRandomRestriction n p hp0 hp1.le) := by
  classical
  have hq0 : 0 ≤ 2 * p / (1 - p) := by
    have : 0 < 1 - p := sub_pos.mpr hp1
    positivity
  have hpair : IsPairFixingProjection (2 * p / (1 - p)) (2 * p / (1 - p))
      (pRandomRestriction n p hp0 hp1.le) := by
    refine ⟨hq0, hq0, fun ρ σ i => ?_⟩
    simp only [ite_self]
    let μ := pRandomRestriction n p hp0 hp1.le
    have hcoord_toReal : ∀ (k : Fin n) (v : ProjVal n),
        (pRandomCoord n k p hp0 hp1.le v).toReal =
          if v = .lit k false then p
          else if v = .const false then (1 - p) / 2
          else if v = .const true then (1 - p) / 2 else 0 := by
      intro k v
      simp only [pRandomCoord, PMF.ofFintype_apply]
      have hhalf : 0 ≤ (1 - p) / 2 := by linarith
      split_ifs <;> simp [ENNReal.toReal_ofReal, hp0, hhalf]
    have hμ_toReal : ∀ π' : Projection n n,
        (μ π').toReal = ∏ k : Fin n, (pRandomCoord n k p hp0 hp1.le (π' k)).toReal := by
      intro π'
      change (prodFinPMF _ π').toReal = _
      rw [prodFinPMF_apply, ENNReal.toReal_prod]
    let π₀ : Projection n n := Function.update ρ i (.lit i false)
    have hsub : ∀ π' : Projection n n,
        (∃ j : Fin n, (π' i).var? = some j ∧ π'.substVar j σ = ρ) →
        μ π' ≠ 0 → π' = π₀ ∧ ρ i = .const σ := by
      rintro π' ⟨j, hjvar, hsubst⟩ hne
      have hprod_ne : ∏ k : Fin n, pRandomCoord n k p hp0 hp1.le (π' k) ≠ 0 := by
        rwa [← prodFinPMF_apply]
      have hk_supp : ∀ k : Fin n,
          π' k = .lit k false ∨ π' k = .const false ∨ π' k = .const true := by
        intro k
        have hkne : pRandomCoord n k p hp0 hp1.le (π' k) ≠ 0 := fun h0 =>
          hprod_ne (Finset.prod_eq_zero (Finset.mem_univ k) h0)
        simp only [pRandomCoord, PMF.ofFintype_apply] at hkne
        by_contra hbad
        push Not at hbad
        rcases hbad with ⟨h1, h2, h3⟩
        simp [h1, h2, h3] at hkne
      have hπi : π' i = .lit i false := by
        rcases hk_supp i with h | h | h
        · exact h
        · simp [h] at hjvar
        · simp [h] at hjvar
      have hji : j = i := by
        rw [hπi] at hjvar
        exact Option.some.inj hjvar.symm
      subst j
      have hρi : ρ i = .const σ := by
        have := (congrFun hsubst i).symm
        simpa [Projection.substVar, hπi] using this
      refine ⟨funext fun k => ?_, hρi⟩
      by_cases hki : k = i
      · subst k
        simpa [π₀] using hπi
      · dsimp only [π₀]
        rw [Function.update_of_ne hki]
        have hk_eq := congrFun hsubst k
        rcases hk_supp k with hk | hk | hk
        · simpa [Projection.substVar, ProjVal.substVar, hk, hki] using hk_eq
        · simpa [Projection.substVar, ProjVal.substVar, hk] using hk_eq
        · simpa [Projection.substVar, ProjVal.substVar, hk] using hk_eq
    have hlhs_le : probPMF μ {π' | ∃ j : Fin n, (π' i).var? = some j ∧ π'.substVar j σ = ρ} ≤
        if ρ i = .const σ then (μ π₀).toReal else 0 := by
      unfold probPMF
      by_cases hρi : ρ i = .const σ
      · simp only [hρi, ↓reduceIte]
        refine (Finset.sum_le_sum (g := fun π' => if π' = π₀ then (μ π₀).toReal else 0)
          fun π' _ => ?_).trans_eq (by simp)
        by_cases hex : π' ∈ {π' : Projection n n |
            ∃ j, (π' i).var? = some j ∧ π'.substVar j σ = ρ}
        · simp only [hex, ↓reduceIte]
          by_cases hμ0 : μ π' = 0
          · rw [hμ0, ENNReal.toReal_zero]
            split_ifs <;> positivity
          · rw [(hsub π' hex hμ0).1, ite_eq_left rfl]
        · simp only [hex, ↓reduceIte]
          split_ifs <;> positivity
      · simp only [hρi, ↓reduceIte]
        refine le_of_eq (Finset.sum_eq_zero fun π' _ => ?_)
        by_cases hex : π' ∈ {π' : Projection n n |
            ∃ j, (π' i).var? = some j ∧ π'.substVar j σ = ρ}
        · simp only [hex, ↓reduceIte]
          by_cases hμ0 : μ π' = 0
          · simp [hμ0]
          · exact False.elim (hρi (hsub π' hex hμ0).2)
        · simp [hex]
    refine hlhs_le.trans ?_
    split_ifs with hρi
    · rw [hμ_toReal π₀, hμ_toReal ρ]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hrest : ∏ x ∈ Finset.univ.erase i,
            (pRandomCoord n x p hp0 hp1.le (π₀ x)).toReal =
          ∏ x ∈ Finset.univ.erase i,
            (pRandomCoord n x p hp0 hp1.le (ρ x)).toReal :=
        Finset.prod_congr rfl fun x hx => by
          rw [show π₀ x = ρ x from Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _]
      rw [hrest, show π₀ i = .lit i false from Function.update_self i _ ρ, hρi]
      rw [hcoord_toReal i (.lit i false), hcoord_toReal i (.const σ)]
      have hconst_val : (if (ProjVal.const σ : ProjVal n) = .lit i false then p
          else if (ProjVal.const σ : ProjVal n) = .const false then (1 - p) / 2
          else if (ProjVal.const σ : ProjVal n) = .const true then (1 - p) / 2 else 0) =
          (1 - p) / 2 := by
        cases σ <;> simp
      rw [ite_eq_left rfl, hconst_val]
      have hne1 : 1 - p ≠ 0 := sub_ne_zero.mpr (ne_of_gt hp1)
      have hident : 2 * p / (1 - p) * ((1 - p) / 2) = p := by
        field_simp [hne1]
      rw [← mul_assoc, hident]
    · positivity
  exact ⟨hpair, ⟨_, _, hpair, (Real.sqrt_mul_self hq0).symm⟩⟩

/-! ## Section 3.2: Hiding projections and Examples 3.10 & 3.11 -/

/-- **Definition 3.9** (`def:hiding-projections`, `v019a007.tex:742-752`): a random projection
$\boldsymbol{\pi}$ is a $(q_0, q_1)$-hiding projection when $q_0, q_1 \ge 0$ and for every target
projection $\pi$, bit $\sigma$, input coordinate $i$, and variable $j$,
$\Pr[\boldsymbol{\pi}(x_i) \in \{y_j, \overline{y}_j\} \wedge \boldsymbol{\pi}_{y_j \gets \sigma} =
\pi] \le q_\sigma \cdot \Pr[\boldsymbol{\pi}_{y_j \gets \sigma} = \pi]$.
This multiplicative form agrees unconditionally with the conditional probability inequality
whenever $\Pr[\boldsymbol{\pi}_{y_j \gets \sigma} = \pi] > 0$ and avoids division by zero. -/
@[expose] def IsPairHidingProjection {n m : ℕ} (q₀ q₁ : ℝ) (μ : PMF (Projection n m)) : Prop :=
  0 ≤ q₀ ∧ 0 ≤ q₁ ∧
    ∀ (π : Projection n m) (σ : Bool) (i : Fin n) (j : Fin m),
      probPMF μ {π' | (π' i).var? = some j ∧ π'.substVar j σ = π} ≤
        (if σ then q₁ else q₀) * probPMF μ {π' | π'.substVar j σ = π}

/-- **Definition 3.9** (`def:hiding-projections`, `v019a007.tex:750-752`): a $q$-hiding projection
is a $(q_0, q_1)$-hiding projection with $q = \sqrt{q_0 \cdot q_1}$. -/
@[expose] def IsHidingProjection {n m : ℕ} (q : ℝ) (μ : PMF (Projection n m)) : Prop :=
  ∃ q₀ q₁ : ℝ, IsPairHidingProjection q₀ q₁ μ ∧ q = Real.sqrt (q₀ * q₁)

theorem IsHidingProjection.nonneg {n m : ℕ} {q : ℝ} {μ : PMF (Projection n m)}
    (h : IsHidingProjection q μ) : 0 ≤ q := by
  obtain ⟨_, _, -, rfl⟩ := h
  exact Real.sqrt_nonneg _

theorem IsPairHidingProjection.mono {n m : ℕ} {q₀ q₁ q₀' q₁' : ℝ} {μ : PMF (Projection n m)}
    (h : IsPairHidingProjection q₀ q₁ μ) (h₀ : q₀ ≤ q₀') (h₁ : q₁ ≤ q₁') :
    IsPairHidingProjection q₀' q₁' μ := by
  refine ⟨h.1.trans h₀, h.2.1.trans h₁, fun π σ i j => (h.2.2 π σ i j).trans ?_⟩
  refine mul_le_mul_of_nonneg_right ?_ (probPMF_nonneg _ _)
  cases σ <;> simp [h₀, h₁]

theorem IsHidingProjection.mono {n m : ℕ} {q q' : ℝ} {μ : PMF (Projection n m)}
    (h : IsHidingProjection q μ) (hle : q ≤ q') :
    IsHidingProjection q' μ := by
  obtain ⟨q₀, q₁, hp, rfl⟩ := h
  have hq'0 : 0 ≤ q' := (Real.sqrt_nonneg _).trans hle
  have hprod : q₀ * q₁ ≤ q' ^ 2 := by
    have := Real.sq_sqrt (mul_nonneg hp.1 hp.2.1)
    nlinarith [Real.sqrt_nonneg (q₀ * q₁)]
  by_cases hq₁ : q₁ = 0
  · subst hq₁
    by_cases hq₀ : q₀ = 0
    · subst hq₀
      exact ⟨q', q', hp.mono hq'0 hq'0, (Real.sqrt_mul_self hq'0).symm⟩
    · have hq₀pos : 0 < q₀ := lt_of_le_of_ne hp.1 (Ne.symm hq₀)
      refine ⟨q₀, q' ^ 2 / q₀, hp.mono le_rfl (by positivity), ?_⟩
      rw [mul_div_cancel₀ _ hq₀, Real.sqrt_sq hq'0]
  · have hq₁pos : 0 < q₁ := lt_of_le_of_ne hp.2.1 (Ne.symm hq₁)
    refine ⟨q' ^ 2 / q₁, q₁, hp.mono ((le_div_iff₀ hq₁pos).mpr hprod) le_rfl, ?_⟩
    rw [div_mul_cancel₀ _ hq₁, Real.sqrt_sq hq'0]

/-- Projection constructed from an injective placement `emb : Fin m ↪ Fin n`, literal signs
`τ : Cslib.BitString m`, and background bits `bits : Cslib.BitString n`
(`v019a007.tex:788-793`). -/
noncomputable def mkAliveProj {n m : ℕ} (emb : Fin m ↪ Fin n) (τ : Cslib.BitString m)
    (bits : Cslib.BitString n) : Projection n m :=
  fun x =>
    if h : ∃ k : Fin m, emb k = x then
      let k := Classical.choose h
      .lit k (τ k)
    else
      .const (bits x)

/-- Random projection choosing $m$ distinct coordinates uniformly at random for
$y_1^{\boldsymbol{\tau}_1}, \dots, y_m^{\boldsymbol{\tau}_m}$ and uniform random bits elsewhere
(`ex:random-m-variables-alive`, `v019a007.tex:785-818`). -/
noncomputable def randomMVariablesAlive (n m : ℕ) (hmn : m ≤ n) : PMF (Projection n m) := by
  have : Nonempty (Fin m ↪ Fin n) := ⟨⟨Fin.castLE hmn, Fin.castLE_injective hmn⟩⟩
  exact (Cslib.Probability.PMF.uniformOfFintype
    ((Fin m ↪ Fin n) × Cslib.BitString m × Cslib.BitString n)).map
    fun ⟨emb, τ, bits⟩ => mkAliveProj emb τ bits

/-- **Example 3.11** (`ex:random-m-variables-alive`, `v019a007.tex:785-818`): for $m \le n$ with
$1 \le n - m + 1$, `randomMVariablesAlive n m hmn` is a
$(\frac{1}{n - m + 1}, \frac{1}{n - m + 1})$-hiding projection (hence
$\frac{1}{n - m + 1}$-hiding). -/
theorem example_randomMVariablesAlive_isHiding {n m : ℕ} (hmn : m ≤ n) :
    IsPairHidingProjection (1 / (n - m + 1 : ℝ)) (1 / (n - m + 1 : ℝ))
      (randomMVariablesAlive n m hmn) ∧
    IsHidingProjection (1 / (n - m + 1 : ℝ)) (randomMVariablesAlive n m hmn) := by
  classical
  have : Nonempty (Fin m ↪ Fin n) := ⟨⟨Fin.castLE hmn, Fin.castLE_injective hmn⟩⟩
  let Ω := (Fin m ↪ Fin n) × Cslib.BitString m × Cslib.BitString n
  let Φ : Ω → Projection n m := fun ω => mkAliveProj ω.1 ω.2.1 ω.2.2
  have hden_pos : (0 : ℝ) < (n - m + 1 : ℝ) := by
    have : 1 ≤ n - m + 1 := Nat.succ_pos _
    exact_mod_cast this
  have hq0 : 0 ≤ 1 / (n - m + 1 : ℝ) := by positivity
  have hprob_uniform : ∀ (S : Set (Projection n m)) (F : Finset Ω),
      (∀ ω, Φ ω ∈ S ↔ ω ∈ F) →
      probPMF (randomMVariablesAlive n m hmn) S =
        (F.card : ℝ) / (Fintype.card Ω : ℝ) := by
    intro S F hSF
    unfold probPMF
    have hmap_val : ∀ π' : Projection n m,
        (randomMVariablesAlive n m hmn π').toReal =
          ((Finset.univ.filter fun ω : Ω => Φ ω = π').card : ℝ) / (Fintype.card Ω : ℝ) := by
      intro π'
      simp only [randomMVariablesAlive, PMF.map_apply, tsum_fintype,
        Cslib.Probability.PMF.uniformOfFintype_apply, ← Finset.sum_filter, Finset.sum_const,
        nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
        div_eq_mul_inv]
      congr 3
      ext ω
      simp [Φ, eq_comm]
    simp_rw [hmap_val]
    have hpull : ∑ π' : Projection n m,
        (if π' ∈ S then ((Finset.univ.filter fun ω : Ω => Φ ω = π').card : ℝ) / Fintype.card Ω
         else 0) =
        (∑ π' ∈ Finset.univ.filter (· ∈ S),
          ((Finset.univ.filter fun ω : Ω => Φ ω = π').card : ℝ)) / Fintype.card Ω := by
      rw [Finset.sum_div, Finset.sum_filter]
    rw [hpull]
    congr 1
    norm_cast
    rw [← Finset.card_biUnion]
    · congr 1
      ext ω
      simp [hSF ω]
    · intro x _ y _ hxy
      exact Finset.disjoint_filter.mpr fun ω _ hx hy => hxy (hx.symm.trans hy)
  have hpair : IsPairHidingProjection (1 / (n - m + 1 : ℝ)) (1 / (n - m + 1 : ℝ))
      (randomMVariablesAlive n m hmn) := by
    refine ⟨hq0, hq0, fun π σ i j => ?_⟩
    simp only [ite_self]
    let A := Finset.univ.filter fun ω : Ω =>
      ((Φ ω) i).var? = some j ∧ (Φ ω).substVar j σ = π
    let B := Finset.univ.filter fun ω : Ω => (Φ ω).substVar j σ = π
    rw [hprob_uniform _ A (fun ω => by simp [A]),
      hprob_uniform _ B (fun ω => by simp [B])]
    have hcardΩ : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
    rw [div_eq_mul_inv, div_eq_mul_inv (a := (B.card : ℝ)), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hcardΩ.le)
    by_cases hA : A.Nonempty
    · obtain ⟨ω₀, hω₀⟩ := hA
      -- Every ω ∈ A has ω.1 j = i; given ω ∈ A and any coordinate x ∉ ω.1 '' (univ \ {j}),
      -- swapping ω.1 j from i to x (and adjusting τ j and bits i) produces distinct elements of B!
      have hmk_at : ∀ (emb : Fin m ↪ Fin n) (τ : Cslib.BitString m) (bits : Cslib.BitString n)
          (k : Fin m), mkAliveProj emb τ bits (emb k) = .lit k (τ k) := by
        intro emb τ bits k
        have hex : ∃ k', emb k' = emb k := ⟨k, rfl⟩
        simp only [mkAliveProj, hex, ↓reduceDIte]
        have hchoose : Classical.choose hex = k := emb.injective (Classical.choose_spec hex)
        rw [hchoose]
      have hmk_out : ∀ (emb : Fin m ↪ Fin n) (τ : Cslib.BitString m) (bits : Cslib.BitString n)
          (x : Fin n), (∀ k, emb k ≠ x) → mkAliveProj emb τ bits x = .const (bits x) := by
        intro emb τ bits x hout
        have hnot : ¬ ∃ k, emb k = x := fun ⟨k, hk⟩ => hout k hk
        simp [mkAliveProj, hnot]
      have hω_in_A : ∀ ω ∈ A, ω.1 j = i ∧ π i = .const (xor σ (ω.2.1 j)) := by
        intro ω hω
        obtain ⟨hvar, hsub⟩ := (Finset.mem_filter.mp hω).2
        dsimp only [Φ] at hvar hsub
        by_cases hex : ∃ k, ω.1 k = i
        · obtain ⟨k, hk⟩ := hex
          rw [← hk, hmk_at] at hvar
          have hkj : k = j := Option.some.inj hvar
          subst k
          refine ⟨hk, ?_⟩
          have h1 : π (ω.1 j) = .const (σ ^^ ω.2.1 j) := by
            simpa [Projection.substVar, ProjVal.substVar, hmk_at] using
              (congrFun hsub (ω.1 j)).symm
          rwa [hk] at h1
        · have hout : ∀ k, ω.1 k ≠ i := fun k hk => hex ⟨k, hk⟩
          rw [hmk_out _ _ _ i hout] at hvar
          simp at hvar
      -- Set of coordinates not used by non-j variables in π: size is n - (m - 1) = n - m + 1
      let U : Finset (Fin n) :=
        Finset.univ.filter fun x => ∀ k : Fin m, k ≠ j → (π x).var? ≠ some k
      have hU_eq : ∀ ω ∈ A, U = Finset.univ \ ((Finset.univ.erase j).image ω.1) := by
        intro ω hω
        obtain ⟨-, hsub⟩ := (Finset.mem_filter.mp hω).2
        dsimp only [Φ] at hsub
        ext x
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          Finset.mem_image, Finset.mem_erase, and_true, not_exists, not_and]
        constructor
        · intro hx k hkj hωkx
          apply hx k hkj
          rw [← hsub, Projection.substVar, ← hωkx, hmk_at]
          simp [ProjVal.substVar, hkj]
        · intro hx k hkj
          rw [← hsub, Projection.substVar]
          by_cases hex : ∃ k', ω.1 k' = x
          · obtain ⟨k', hk'⟩ := hex
            rw [← hk', hmk_at]
            by_cases hk'j : k' = j
            · subst k'
              simp
            · rw [ProjVal.substVar_lit_of_ne hk'j]
              simp only [ProjVal.var?_lit, ne_eq, Option.some.injEq]
              intro hk'k
              subst k'
              exact hx k hk'j hk'
          · rw [hmk_out _ _ _ x (fun k' hk' => hex ⟨k', hk'⟩)]
            simp
      have hU_card : U.card = n - m + 1 := by
        rw [hU_eq ω₀ hω₀]
        have hsub_univ : (Finset.univ.erase j).image ω₀.1 ⊆ Finset.univ := Finset.subset_univ _
        rw [Finset.card_sdiff_of_subset hsub_univ, Finset.card_univ, Fintype.card_fin,
          Finset.card_image_of_injective _ ω₀.1.injective,
          Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
        have hm1 : 1 ≤ m := Fin.pos j
        omega
      -- Every x ∈ U has π x = .const b_x for some Bool b_x
      have hπ_const_on_U : ∀ x ∈ U, ∃ b : Bool, π x = .const b := by
        intro x hx
        obtain ⟨-, hsub⟩ := (Finset.mem_filter.mp hω₀).2
        dsimp only [Φ] at hsub
        rw [hU_eq ω₀ hω₀] at hx
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, Finset.mem_erase,
          and_true, true_and, not_exists, not_and] at hx
        rw [← hsub, Projection.substVar]
        by_cases hxj : ω₀.1 j = x
        · rw [← hxj, hmk_at]
          exact ⟨σ ^^ ω₀.2.1 j, by simp [ProjVal.substVar]⟩
        · have hout : ∀ k, ω₀.1 k ≠ x := fun k hk => by
            by_cases hkj : k = j
            · exact hxj (hkj ▸ hk)
            · exact hx k hkj hk
          rw [hmk_out _ _ _ x hout]
          exact ⟨_, rfl⟩
      let bOf : Fin n → Bool := fun x =>
        match π x with
        | .const b => b
        | .lit _ _ => false
      have hbOf_spec : ∀ x ∈ U, π x = .const (bOf x) := by
        intro x hx
        obtain ⟨b, hb⟩ := hπ_const_on_U x hx
        simp [bOf, hb]
      -- Construct injection A ×ˢ U → B
      have hemb_upd : ∀ {ω : Ω} {x : Fin n}, x ∈ U → ω ∈ A →
          Function.Injective (Function.update ω.1 j x) := by
        intro ω x hxU hωA k₁ k₂ heq
        rw [hU_eq ω hωA] at hxU
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, Finset.mem_erase,
          and_true, true_and, not_exists, not_and] at hxU
        by_cases h1 : k₁ = j <;> by_cases h2 : k₂ = j
        · rw [h1, h2]
        · subst k₁
          simp only [Function.update_self, Function.update_of_ne h2] at heq
          exact False.elim (hxU k₂ h2 heq.symm)
        · subst k₂
          simp only [Function.update_of_ne h1, Function.update_self] at heq
          exact False.elim (hxU k₁ h1 heq)
        · simp only [Function.update_of_ne h1, Function.update_of_ne h2] at heq
          exact ω.1.injective heq
      let shiftClean : Ω × Fin n → Ω := fun ⟨ω, x⟩ =>
        if hx : x ∈ U ∧ ω ∈ A then
          (⟨Function.update ω.1 j x, hemb_upd hx.1 hx.2⟩,
           Function.update ω.2.1 j (xor σ (bOf x)),
           Function.update (Function.update ω.2.2 i (bOf i)) x (ω.2.2 i))
        else ω
      have hiU : i ∈ U := by
        rw [hU_eq ω₀ hω₀]
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, Finset.mem_erase,
          and_true, true_and, not_exists, not_and]
        intro k hkj hk
        exact hkj (ω₀.1.injective (hk.trans (hω_in_A ω₀ hω₀).1.symm))
      have hmaps : ∀ p ∈ A ×ˢ U, shiftClean p ∈ B := by
        rintro ⟨ω, x⟩ hp
        obtain ⟨hωA, hxU⟩ := Finset.mem_product.mp hp
        have hcond : x ∈ U ∧ ω ∈ A := ⟨hxU, hωA⟩
        obtain ⟨hωj, hπi⟩ := hω_in_A ω hωA
        obtain ⟨-, hsub⟩ := (Finset.mem_filter.mp hωA).2
        dsimp only [Φ] at hsub
        simp only [B, Φ, Finset.mem_filter, Finset.mem_univ, true_and, shiftClean, hcond,
          ↓reduceDIte]
        funext y
        simp only [Projection.substVar]
        let emb' : Fin m ↪ Fin n := ⟨Function.update ω.1 j x, hemb_upd hxU hωA⟩
        by_cases hyx : y = x
        · subst y
          have hat := hmk_at emb' (Function.update ω.2.1 j (xor σ (bOf x)))
            (Function.update (Function.update ω.2.2 i (bOf i)) x (ω.2.2 i)) j
          have hemb'j : emb' j = x := Function.update_self j x ω.1
          rw [hemb'j] at hat
          change (mkAliveProj emb' _ _ x).substVar j σ = π x
          rw [hat, hbOf_spec x hxU]
          simp only [ProjVal.substVar_lit_self, Function.update_self, ProjVal.const.injEq]
          cases σ <;> cases bOf x <;> rfl
        · by_cases hex : ∃ k : Fin m, emb' k = y
          · obtain ⟨k, hk⟩ := hex
            have hkj : k ≠ j := fun h => by
              subst k
              exact hyx (by simpa [emb'] using hk.symm)
            have hωky : ω.1 k = y := by simpa [emb', hkj] using hk
            change (mkAliveProj emb' _ _ y).substVar j σ = π y
            rw [← hk, hmk_at]
            simp only [Function.update_of_ne hkj, ProjVal.substVar_lit_of_ne hkj]
            rw [← hsub, Projection.substVar, hk, ← hωky, hmk_at]
            simp [ProjVal.substVar, hkj]
          · have hout' : ∀ k, emb' k ≠ y := fun k hk => hex ⟨k, hk⟩
            change (mkAliveProj emb' _ _ y).substVar j σ = π y
            rw [hmk_out _ _ _ y hout']
            simp only [ProjVal.substVar_const]
            by_cases hyi : y = i
            · subst y
              simp only [Function.update_of_ne hyx, Function.update_self]
              exact (hbOf_spec i hiU).symm
            · simp only [Function.update_of_ne hyx, Function.update_of_ne hyi]
              have houtω : ∀ k, ω.1 k ≠ y := by
                intro k hk
                by_cases hkj : k = j
                · exact hyi (hk.symm.trans (hkj ▸ hωj))
                · exact hout' k (by simpa [emb', hkj] using hk)
              rw [← hsub, Projection.substVar, hmk_out _ _ _ y houtω]
              rfl
      have hinj : Set.InjOn shiftClean ((A ×ˢ U : Finset (Ω × Fin n)) : Set (Ω × Fin n)) := by
        rintro ⟨ω₁, x₁⟩ hp₁ ⟨ω₂, x₂⟩ hp₂ heq
        obtain ⟨hω₁A, hx₁U⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp₁)
        obtain ⟨hω₂A, hx₂U⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp₂)
        have hc₁ : x₁ ∈ U ∧ ω₁ ∈ A := ⟨hx₁U, hω₁A⟩
        have hc₂ : x₂ ∈ U ∧ ω₂ ∈ A := ⟨hx₂U, hω₂A⟩
        dsimp only [shiftClean] at heq
        rw [dite_eq_left hc₁, dite_eq_left hc₂] at heq
        have hemb_eq : Function.update ω₁.1 j x₁ = Function.update ω₂.1 j x₂ :=
          congrArg DFunLike.coe (congrArg Prod.fst heq)
        have hτ_eq := congrArg (Prod.fst ∘ Prod.snd) heq
        have hbits_eq := congrArg (Prod.snd ∘ Prod.snd) heq
        have hx_eq : x₁ = x₂ := by
          have := congrFun hemb_eq j
          simpa using this
        subst x₂
        obtain ⟨hω₁j, hπi₁⟩ := hω_in_A ω₁ hω₁A
        obtain ⟨hω₂j, hπi₂⟩ := hω_in_A ω₂ hω₂A
        have hemb₁₂ : ω₁.1 = ω₂.1 := DFunLike.ext _ _ fun k => by
          by_cases hkj : k = j
          · rw [hkj, hω₁j, hω₂j]
          · have := congrFun hemb_eq k
            simpa [hkj] using this
        have hτ₁₂ : ω₁.2.1 = ω₂.2.1 := by
          funext k
          by_cases hkj : k = j
          · subst k
            have hxor : xor σ (ω₁.2.1 j) = xor σ (ω₂.2.1 j) :=
              ProjVal.const.inj (hπi₁.symm.trans hπi₂)
            cases σ <;> cases h1 : ω₁.2.1 j <;> cases h2 : ω₂.2.1 j <;> simp_all
          · have := congrFun hτ_eq k
            simpa [hkj] using this
        have hbits_x₁_of_ne : ∀ ω ∈ A, x₁ ≠ i → ω.2.2 x₁ = bOf x₁ := by
          intro ω hω hx₁i
          obtain ⟨hωj, -⟩ := hω_in_A ω hω
          obtain ⟨-, hsub⟩ := (Finset.mem_filter.mp hω).2
          have hxU' := hx₁U
          rw [hU_eq ω hω] at hxU'
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, Finset.mem_erase,
            and_true, true_and, not_exists, not_and] at hxU'
          have hout : ∀ k, ω.1 k ≠ x₁ := fun k hk => by
            by_cases hkj : k = j
            · exact hx₁i (hk.symm.trans (hkj ▸ hωj))
            · exact hxU' k hkj hk
          have hpx : π x₁ = .const (ω.2.2 x₁) := by
            rw [← hsub, Projection.substVar]
            dsimp only [Φ]
            rw [hmk_out _ _ _ x₁ hout]
            rfl
          exact ProjVal.const.inj (hpx.symm.trans (hbOf_spec x₁ hx₁U))
        have hbits₁₂ : ω₁.2.2 = ω₂.2.2 := by
          funext y
          by_cases hyi : y = i
          · subst y
            have := congrFun hbits_eq x₁
            simpa using this
          · by_cases hyx : y = x₁
            · subst y
              exact (hbits_x₁_of_ne ω₁ hω₁A hyi).trans (hbits_x₁_of_ne ω₂ hω₂A hyi).symm
            · have := congrFun hbits_eq y
              simpa [hyx, hyi] using this
        have hω_eq : ω₁ = ω₂ := Prod.ext hemb₁₂ (Prod.ext hτ₁₂ hbits₁₂)
        exact Prod.ext hω_eq rfl
      have hcard_le : (A ×ˢ U).card ≤ B.card :=
        Finset.card_le_card_of_injOn shiftClean (fun p hp => hmaps p hp) hinj
      rw [Finset.card_product, hU_card] at hcard_le
      have hreal : (A.card : ℝ) * (n - m + 1 : ℝ) ≤ (B.card : ℝ) := by
        have hcast : ((n - m + 1 : ℕ) : ℝ) = (n : ℝ) - m + 1 := by
          rw [Nat.cast_add, Nat.cast_sub hmn, Nat.cast_one]
        rw [← hcast]
        exact_mod_cast hcard_le
      rw [one_div, le_inv_mul_iff₀ hden_pos, mul_comm]
      exact hreal
    · rw [Finset.not_nonempty_iff_eq_empty.mp hA]
      simp only [Finset.card_empty, Nat.cast_zero]
      positivity
  exact ⟨hpair, ⟨_, _, hpair, (Real.sqrt_mul_self hq0).symm⟩⟩

/-- Random projection for $m = 1$ (`ex:random-edge`, `v019a007.tex:762-783`). -/
noncomputable def randomEdgeProjection (n : ℕ) (hn : 1 ≤ n) : PMF (Projection n 1) :=
  randomMVariablesAlive n 1 hn

/-- **Example 3.10** (`ex:random-edge`, `v019a007.tex:762-783`): for $n \ge 1$,
`randomEdgeProjection n hn` is a $(\frac{1}{n}, \frac{1}{n})$-hiding projection (hence
$\frac{1}{n}$-hiding). -/
theorem example_randomEdge_isHiding {n : ℕ} (hn : 1 ≤ n) :
    IsPairHidingProjection (1 / (n : ℝ)) (1 / (n : ℝ)) (randomEdgeProjection n hn) ∧
    IsHidingProjection (1 / (n : ℝ)) (randomEdgeProjection n hn) := by
  have h := example_randomMVariablesAlive_isHiding hn
  have heq : (n : ℝ) - (1 : ℕ) + 1 = (n : ℝ) := by norm_num
  simpa [randomEdgeProjection, heq] using h

/-! ## Section 6 & Section 8 Definitions: Projection join, block-composition, surjectivity,
  Andreev -/

/-- **Section 6 Definition** (`v019a007.tex:1821-1828`): disjoint-variable join
$\alpha \uplus \beta$ of two projections $\alpha : \mathrm{Projection}\,n_a\,m_a$ and
$\beta : \mathrm{Projection}\,n_b\,m_b$. -/
@[expose] def Projection.join {n_a m_a n_b m_b : ℕ} (α : Projection n_a m_a)
  (β : Projection n_b m_b) :
    Projection (n_a + n_b) (m_a + m_b) :=
  Fin.addCases
    (fun i => match α i with
      | .const b => .const b
      | .lit j neg => .lit (Fin.castAdd m_b j) neg)
    (fun i => match β i with
      | .const b => .const b
      | .lit j neg => .lit (Fin.natAdd m_a j) neg)

@[simp] theorem Projection.join_castAdd {n_a m_a n_b m_b : ℕ} (α : Projection n_a m_a)
    (β : Projection n_b m_b) (i : Fin n_a) :
    (α.join β) (Fin.castAdd n_b i) =
      match α i with | .const b => .const b | .lit j neg => .lit (Fin.castAdd m_b j) neg := by
  simp [Projection.join]

@[simp] theorem Projection.join_natAdd {n_a m_a n_b m_b : ℕ} (α : Projection n_a m_a)
    (β : Projection n_b m_b) (i : Fin n_b) :
    (α.join β) (Fin.natAdd n_a i) =
      match β i with | .const b => .const b | .lit j neg => .lit (Fin.natAdd m_a j) neg := by
  simp [Projection.join]

/-- Independent random projection join $\boldsymbol{\alpha} \uplus \boldsymbol{\beta}$
(`v019a007.tex:1830-1834`). -/
@[expose] noncomputable def joinProjPMF {n_a m_a n_b m_b : ℕ}
    (μ_a : PMF (Projection n_a m_a)) (μ_b : PMF (Projection n_b m_b)) :
    PMF (Projection (n_a + n_b) (m_a + m_b)) :=
  μ_a.bind fun α => μ_b.map fun β => α.join β

/-- Iterated $k$-fold independent join $\boldsymbol{\pi}^{\uplus k}$ mapping $k \cdot n$ variables
to $k \cdot m$ variables (`v019a007.tex:1817-1820`). -/
@[expose] noncomputable def iterJoinProjPMF {n m : ℕ} (μ : PMF (Projection n m)) :
    (k : ℕ) → PMF (Projection (k * n) (k * m))
  | 0 => PMF.pure fun i => Fin.elim0 (Fin.cast (Nat.zero_mul n) i)
  | k + 1 =>
    (joinProjPMF μ (iterJoinProjPMF μ k)).map fun π i =>
      match π (Fin.cast (by ring : (k + 1) * n = n + k * n) i) with
      | .const b => .const b
      | .lit j neg => .lit (Fin.cast (by ring : m + k * m = (k + 1) * m) j) neg

@[simp] theorem iterJoinProjPMF_succ {n m : ℕ} (μ : PMF (Projection n m)) (k : ℕ) :
    iterJoinProjPMF μ (k + 1) =
      (joinProjPMF μ (iterJoinProjPMF μ k)).map fun π i =>
        match π (Fin.cast (by ring : (k + 1) * n = n + k * n) i) with
        | .const b => .const b
        | .lit j neg => .lit (Fin.cast (by ring : m + k * m = (k + 1) * m) j) neg := rfl

/-- **Section 8.1 Block-composition** $f \diamond g : \{0, 1\}^{m \cdot n} \to \{0, 1\}$
(`v019a007.tex:224-228`, `2169-2175`). -/
@[expose]
def blockComp {m n : ℕ} (f : BoolFun m) (g : BoolFun n) : BoolFun (m * n) :=
  fun x => f fun j : Fin m => g fun i : Fin n => x (finProdFinEquiv (j, i))

theorem blockComp_apply {m n : ℕ} (f : BoolFun m) (g : BoolFun n)
    (x : Cslib.BitString (m * n)) :
    blockComp f g x = f fun j : Fin m => g fun i : Fin n => x (finProdFinEquiv (j, i)) :=
  rfl

/-- **Definition 8.4** (`def:surjectivity`, `v019a007.tex:2286-2293`): the surjectivity function
$\mathrm{Surj}_{\Sigma, r} : \Sigma^r \to \mathrm{Bool}$. -/
@[expose]
def surjectivity (Alph : Type*) [Fintype Alph] [DecidableEq Alph] (r : ℕ)
    (σ : Fin r → Alph) : Bool :=
  decide (Function.Surjective σ)

theorem surjectivity_eq_true_iff {Alph : Type*} [Fintype Alph] [DecidableEq Alph] {r : ℕ}
    {σ : Fin r → Alph} :
    surjectivity Alph r σ = true ↔ Function.Surjective σ := by
  simp [surjectivity]

theorem surjectivity_eq_false_iff {Alph : Type*} [Fintype Alph] [DecidableEq Alph] {r : ℕ}
    {σ : Fin r → Alph} :
    surjectivity Alph r σ = false ↔ ¬ Function.Surjective σ := by
  simp [surjectivity]

/-- Largest $s \ge 2$ such that $(2s - 2) \cdot \lceil \log_2 s \rceil \le n$, or `2` when `n < 2`
(`v019a007.tex:2307-2311`). -/
@[expose] def surjParamS (n : ℕ) : ℕ :=
  if n < 2 then 2
  else Nat.findGreatest (fun s => 2 ≤ s ∧ (2 * s - 2) * Nat.clog 2 s ≤ n) n

/-- Binary decoding of `Nat.clog 2 s` bits into `Fin s`, mapping out-of-range codes to `0`
(`v019a007.tex:2341-2346`: "if the binary input contains a binary string that does not encode any
number in $[s]$, then we do not care what the formula outputs"; mapping out-of-range codes to `0`
gives a concrete total Boolean function whose restriction to valid codes is exact). -/
@[expose] def decodeSymbol (s : ℕ) [NeZero s] (w : Cslib.BitString (Nat.clog 2 s)) : Fin s :=
  let v := ∑ c : Fin (Nat.clog 2 s), if w c then 2 ^ c.val else 0
  if hv : v < s then ⟨v, hv⟩ else 0

theorem decodeSymbol_eq_of_lt {s : ℕ} [NeZero s] (w : Cslib.BitString (Nat.clog 2 s))
    (hv : (∑ c : Fin (Nat.clog 2 s), if w c then 2 ^ c.val else 0) < s) :
    decodeSymbol s w = ⟨∑ c : Fin (Nat.clog 2 s), if w c then 2 ^ c.val else 0, hv⟩ := by
  simp [decodeSymbol, hv]

/-- Binary-encoded surjectivity $\mathrm{Surj}_{[s], r}$ on $r \cdot \lceil \log_2 s \rceil$ bits
(`v019a007.tex:2303-2306`). -/
@[expose] def surjBits (s r : ℕ) [NeZero s] : BoolFun (r * Nat.clog 2 s) :=
  fun x =>
    surjectivity (Fin s) r fun j =>
      decodeSymbol s fun c => x (finProdFinEquiv (j, c))

theorem surjBits_apply {s r : ℕ} [NeZero s] (x : Cslib.BitString (r * Nat.clog 2 s)) :
    surjBits s r x =
      surjectivity (Fin s) r fun j => decodeSymbol s fun c => x (finProdFinEquiv (j, c)) :=
  rfl

/-- Extended binary surjectivity function $\mathrm{Surj}_n : \{0, 1\}^n \to \mathrm{Bool}$ for
arbitrary input length $n$ (`v019a007.tex:2306-2311`). -/
@[expose] def surjBool (n : ℕ) : BoolFun n :=
  let s := surjParamS n
  have : NeZero s := ⟨by
    dsimp only [s, surjParamS]
    split_ifs with h
    · decide
    · have h2 : 2 ≤ Nat.findGreatest (fun s => 2 ≤ s ∧ (2 * s - 2) * Nat.clog 2 s ≤ n) n := by
        have hmem : (2 : ℕ) ≤ n := by omega
        have hsat : 2 ≤ 2 ∧ (2 * 2 - 2) * Nat.clog 2 2 ≤ n := by
          refine ⟨le_rfl, ?_⟩
          have : Nat.clog 2 2 = 1 := by decide
          omega
        exact (Nat.le_findGreatest hmem hsat).trans le_rfl
      omega⟩
  let r := 2 * s - 2
  let m := r * Nat.clog 2 s
  if hm : m ≤ n then
    fun x => surjBits s r (fun u => x (Fin.castLE hm u))
  else
    fun _ => false

theorem surjBool_eq_of_le (n : ℕ) [NeZero (surjParamS n)]
    (hm : (2 * surjParamS n - 2) * Nat.clog 2 (surjParamS n) ≤ n) :
    surjBool n = fun x =>
      surjBits (surjParamS n) (2 * surjParamS n - 2) (fun u => x (Fin.castLE hm u)) := by
  unfold surjBool
  simp only [hm, ↓reduceDIte]

/-- **Theorem 8.6 Definition** (`thm:andreev-general`, `v019a007.tex:2404-2413`): the $g$-based
Andreev function on $2^k + k \cdot n$ bits, whose first $2^k$ bits encode the truth table of
$f : \{0, 1\}^k \to \mathrm{Bool}$ and whose remaining $k \cdot n$ bits feed into $f \diamond g$. -/
@[expose]
def gAndreev {n : ℕ} (g : BoolFun n) (k : ℕ) : BoolFun (2 ^ k + k * n) :=
  fun w =>
    let f : BoolFun k := fun y => w (Fin.castAdd (k * n) (Cslib.BitString.equivFin k y))
    let x : BoolFun (k * n) → Bool := fun h => h (fun u => w (Fin.natAdd (2 ^ k) u))
    x (blockComp f g)

theorem gAndreev_apply {n : ℕ} (g : BoolFun n) (k : ℕ) (w : Cslib.BitString (2 ^ k + k * n)) :
    gAndreev g k w =
      blockComp (fun y => w (Fin.castAdd (k * n) (Cslib.BitString.equivFin k y))) g
        (fun u => w (Fin.natAdd (2 ^ k) u)) :=
  rfl

end Papers.arxiv_2012_02210
