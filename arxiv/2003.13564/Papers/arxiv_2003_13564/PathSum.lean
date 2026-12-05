module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Louis Lemonnier, John van de Wetering,
   Aleks Kissinger, "Hypergraph Simplification: Linking the Path-sum Approach to the
   ZH-calculus", arXiv:2003.13564, https://arxiv.org/abs/2003.13564, DOI:
   https://doi.org/10.4204/EPTCS.340.10. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2003_13564.BoolPoly
public import Papers.arxiv_2003_13564.ZHDiagram
public import Papers.arxiv_2003_13564.HypergraphNormalForm
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Path-Sums, Pure Path-Sums, Normalization, and Reduction Rules

This module formalizes Section 3 (`s:pps`), Figure 1 (`fig:rewrite`), canonical normalization of
pure path-sums, and the algebraic proof of the generalized `[Case]` rule in Appendix C
(`main.tex:1208-1237`) of Lemonnier, van de Wetering, and Kissinger,
*"Hypergraph Simplification: Linking the Path-sum Approach to the ZH-calculus"*
(`arXiv:2003.13564`, EPTCS 340.10).

## Main definitions

* `Papers.arxiv_2003_13564.PathSum`: Amy's path-sum representation (Eq. (3), `eq:amy-path-sum`).
* `Papers.arxiv_2003_13564.PurePathSum`, `Papers.arxiv_2003_13564.ScaledPurePathSum`,
  `Papers.arxiv_2003_13564.CanonicalPurePathSum`:
  pure path-sum expressions and their associated linear operators (Definition 3.2).

## Main results

* `Papers.arxiv_2003_13564.PathSum.eval_toPurePathSum`:
  soundness of the dummy-variable translation (Eq. `eq:dummy-vars`).
* `Papers.arxiv_2003_13564.pps_rule_elim`, `Papers.arxiv_2003_13564.pps_rule_omega`,
  `Papers.arxiv_2003_13564.pps_rule_hh`, `Papers.arxiv_2003_13564.pps_rule_case`:
  soundness of all four pure path-sum reduction rules `[Elim]`, `[ω]`, `[HH]`, `[Case]` (Figure 1).
* `Papers.arxiv_2003_13564.pps_rule_case_general_pointwise`:
  soundness of the generalized complex `[Case]` rule (Appendix C, `main.tex:1208-1237`).
* `Papers.arxiv_2003_13564.PurePathSum.eval_normalize`:
  modulo-`1` normalization preserves linear-map semantics identically.
* Examples 3.1 (`ex:path-sum-CNOT`), 3.4 (`eq:cnot-path-sum`, including the scalar-factor note),
  and the 2-to-1 Z-spider (`main.tex:504-516`).
-/

public section

namespace Papers.arxiv_2003_13564

open Cslib Finset BigOperators Matrix

/-! ### Phase Exponential Helper Lemmas -/

/-- The standard path-sum phase factor $e^{2\pi i \cdot r}$ for $r \in \mathbb{R}$. -/
noncomputable abbrev phaseExp (r : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))

theorem phaseExp_eq_exp (r : ℝ) :
    phaseExp r = Complex.exp (2 * Real.pi * Complex.I * (r : ℂ)) := rfl

theorem phaseExp_zero : phaseExp 0 = 1 := by
  simp [phaseExp]

theorem phaseExp_add (r s : ℝ) : phaseExp (r + s) = phaseExp r * phaseExp s := by
  simp only [phaseExp, Complex.ofReal_add]
  rw [mul_add, Complex.exp_add]

theorem phaseExp_int (n : ℤ) : phaseExp (n : ℝ) = 1 := by
  simp only [phaseExp, Complex.ofReal_intCast]
  exact exp_two_pi_i_int n

theorem phaseExp_fract (r : ℝ) : phaseExp (Int.fract r) = phaseExp r := by
  have h : r = (⌊r⌋ : ℝ) + Int.fract r := by rw [Int.fract]; ring
  conv_rhs => rw [h, phaseExp_add, phaseExp_int, one_mul]

theorem phaseExp_half_bit (b : Bool) : phaseExp ((1 / 2 : ℝ) * bitToReal b) = negOneBit b := by
  cases b with
  | false => simp [phaseExp]
  | true =>
    simp only [bitToReal_true, mul_one, phaseExp, negOneBit_true]
    have h : 2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) = Real.pi * Complex.I := by
      push_cast; ring
    rw [h, Complex.exp_pi_mul_I]

theorem phaseExp_half_int (n : ℤ) : phaseExp ((1 / 2 : ℝ) * (n : ℝ)) = (-1 : ℂ) ^ n := by
  have h : 2 * (Real.pi : ℂ) * Complex.I * (((1 / 2 : ℝ) * (n : ℝ) : ℝ) : ℂ) =
      (n : ℂ) * (Real.pi * Complex.I) := by
    push_cast; ring
  rw [phaseExp, h, Complex.exp_int_mul, Complex.exp_pi_mul_I]

theorem phaseExp_half_sum_bits (a b : Bool) :
    phaseExp ((1 / 2 : ℝ) * (bitToReal a + bitToReal b)) = negOneBit (Bool.xor a b) := by
  rw [mul_add, phaseExp_add, phaseExp_half_bit, phaseExp_half_bit, negOneBit_xor]

theorem phaseExp_quarter_bit (b : Bool) :
    phaseExp ((1 / 4 : ℝ) * bitToReal b) = if b then Complex.I else 1 := by
  cases b with
  | false => simp [phaseExp]
  | true =>
    simp only [bitToReal_true, mul_one, phaseExp, ↓reduceIte]
    have h : 2 * (Real.pi : ℂ) * Complex.I * ((1 / 4 : ℝ) : ℂ) = (Real.pi / 2 : ℂ) * Complex.I := by
      push_cast; ring
    rw [h, Complex.exp_pi_div_two_mul_I]

theorem sqrt_two_mul_phaseExp_eighth :
    ((Real.sqrt 2 : ℝ) : ℂ) * phaseExp (1 / 8 : ℝ) = 1 + Complex.I := by
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((1 / 8 : ℝ) : ℂ) =
      ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [phaseExp, h, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    simp
  push_cast
  have h1 : ((Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ) / 2 +
      ((Real.sqrt 2 : ℝ) : ℂ) / 2 * Complex.I) =
      (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)) / 2 * (1 + Complex.I) := by ring
  rw [h1, hsq]
  ring

/-! ### Section 3: Path-Sums and Pure Path-Sums -/

/-- General path-sum representation of an `m`-input, `n`-output linear map
(Eq. (3), `eq:amy-path-sum`, `main.tex:438`):
$U :: \ket{\mathbf{x}} \mapsto \lambda \sum_{\mathbf{y}} e^{2\pi i \phi(\mathbf{x}, \mathbf{y})}
\ket{f(\mathbf{x}, \mathbf{y})}$. -/
@[ext] structure PathSum (m n : ℕ) : Type where
  /-- Number of auxiliary path variables $k$. -/
  pathVars : ℕ
  /-- Global scalar factor $\lambda \in \mathbb{C}$. -/
  scalar : ℂ
  /-- Boolean output polynomials $f = (f_1, \dots, f_n)$ over $(\mathbf{x}, \mathbf{y})$. -/
  outPoly : Fin n → BoolPoly (m + pathVars)
  /-- Semi-Boolean phase function $\phi(\mathbf{x}, \mathbf{y}) \in \mathbb{R}$. -/
  phase : BitString (m + pathVars) → ℝ

namespace PathSum

/-- Linear map semantics of a path-sum expression (`main.tex:438`). -/
noncomputable def eval {m n : ℕ} (ps : PathSum m n) : Matrix (BitString n) (BitString m) ℂ :=
  fun out inp ↦
    ps.scalar * ∑ y : BitString ps.pathVars,
      if out = fun j ↦ (ps.outPoly j).evalBool (Fin.addCases inp y)
      then phaseExp (ps.phase (Fin.addCases inp y))
      else 0

end PathSum

/-- Example 3.1 (`ex:path-sum-CNOT`, `main.tex:445-447`): path-sum representation of the CNOT gate
with $\lambda = 1$, $\phi = 1$, no path variables, $f_1(x_1, x_2) = x_1$, and
$f_2(x_1, x_2) = x_1 \oplus x_2$. -/
@[expose] def cnotPathSum : PathSum 2 2 where
  pathVars := 0
  scalar := 1
  outPoly := ![.var 0, .xor (.var 0) (.var 1)]
  phase := fun _ ↦ 1

/-- Example 3.1 evaluates identically to `Cslib.Quantum.Gate.cnot`. -/
theorem eval_cnotPathSum :
    cnotPathSum.eval = (Cslib.Quantum.Gate.cnot : Matrix (BitString 2) (BitString 2) ℂ) := by
  ext out inp
  rw [Cslib.Quantum.Gate.cnot_apply]
  change (1 : ℂ) * ∑ y : BitString 0,
    (if out = fun j : Fin 2 ↦
      (![BoolPoly.var (0 : Fin 2),
         BoolPoly.xor (BoolPoly.var (0 : Fin 2)) (BoolPoly.var (1 : Fin 2))] j).evalBool
        (fun i : Fin (2 + 0) ↦ Fin.addCases inp y i)
     then phaseExp 1 else 0) = _
  rw [Fintype.sum_unique]
  simp only [one_mul, ← Int.cast_one (R := ℝ), phaseExp_int]
  have hEq : ∀ y : BitString 0,
      (out = fun j : Fin 2 ↦
        (![BoolPoly.var (0 : Fin 2),
           BoolPoly.xor (BoolPoly.var (0 : Fin 2)) (BoolPoly.var (1 : Fin 2))] j).evalBool
          (fun i : Fin (2 + 0) ↦ Fin.addCases inp y i)) ↔
      out = Function.update inp 1 (inp 1 ^^ inp 0) := by
    intro y
    rw [funext_iff, funext_iff, Fin.forall_fin_two, Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, BoolPoly.evalBool_var,
      BoolPoly.evalBool_xor, Function.update_self,
      Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
    have h0 : Fin.addCases inp y (0 : Fin 2) = inp 0 := Fin.addCases_left (0 : Fin 2)
    have h1 : Fin.addCases inp y (1 : Fin 2) = inp 1 := Fin.addCases_left (1 : Fin 2)
    rw [h0, h1, Bool.xor_comm (inp 1) (inp 0)]
  rw [if_congr (hEq _) rfl rfl]

/-- Definition 3.2 (`main.tex:453-468`): a *pure path-sum expression* consists of `numVars` path
variables, an input signature $\mathbf{i}$, an output signature $\mathbf{o}$, and a multilinear
phase polynomial $\phi(\mathbf{x}) = \sum_S c_S \prod_{j \in S} x_j$ (cf. Remark 3.3). -/
@[ext] structure PurePathSum (m n : ℕ) : Type where
  /-- Number of path variables $k$. -/
  numVars : ℕ
  /-- Input signature $\mathbf{i} : [m] \to [k]$. -/
  inSig : Fin m → Fin numVars
  /-- Output signature $\mathbf{o} : [n] \to [k]$. -/
  outSig : Fin n → Fin numVars
  /-- Canonical multilinear phase polynomial coefficients $c_S \in \mathbb{R}$ (Remark 3.3). -/
  phaseCoeff : Finset (Fin numVars) → ℝ

namespace PurePathSum

/-- Evaluate the phase polynomial $\phi(\mathbf{x})$ at a bitstring `x`. -/
@[expose] noncomputable def phaseEval {m n : ℕ} (pps : PurePathSum m n)
    (x : BitString pps.numVars) : ℝ :=
  ∑ S : Finset (Fin pps.numVars), pps.phaseCoeff S * monomialReal S x

theorem phaseEval_apply {m n : ℕ} (pps : PurePathSum m n) (x : BitString pps.numVars) :
    pps.phaseEval x = ∑ S : Finset (Fin pps.numVars), pps.phaseCoeff S * monomialReal S x := rfl

/-- Associated linear operator $U = \sum_{\mathbf{x}} e^{2\pi i \phi(\mathbf{x})}
\ket{\mathbf{x}_{\mathbf{o}}}\bra{\mathbf{x}_{\mathbf{i}}}$ (`main.tex:466`). -/
@[expose] noncomputable def eval {m n : ℕ} (pps : PurePathSum m n) :
    Matrix (BitString n) (BitString m) ℂ :=
  fun out inp ↦
    ∑ x : BitString pps.numVars,
      if (∀ i : Fin m, x (pps.inSig i) = inp i) ∧ (∀ j : Fin n, x (pps.outSig j) = out j)
      then phaseExp (pps.phaseEval x)
      else 0

theorem eval_apply {m n : ℕ} (pps : PurePathSum m n) (out : BitString n) (inp : BitString m) :
    pps.eval out inp =
      ∑ x : BitString pps.numVars,
        if (∀ i : Fin m, x (pps.inSig i) = inp i) ∧ (∀ j : Fin n, x (pps.outSig j) = out j)
        then phaseExp (pps.phaseEval x)
        else 0 := rfl

/-- Construct a `PurePathSum` from an arbitrary semi-Boolean phase function `φ : BitString k → ℝ`
via its canonical Möbius expansion (Remark 3.3). -/
@[expose] noncomputable def ofSemiBoolean {m n k : ℕ} (inSig : Fin m → Fin k)
    (outSig : Fin n → Fin k) (φ : BitString k → ℝ) : PurePathSum m n where
  numVars := k
  inSig := inSig
  outSig := outSig
  phaseCoeff := mobiusCoeff φ

theorem phaseEval_ofSemiBoolean {m n k : ℕ} (inSig : Fin m → Fin k) (outSig : Fin n → Fin k)
    (φ : BitString k → ℝ) (x : BitString k) :
    (ofSemiBoolean inSig outSig φ).phaseEval x = φ x :=
  (semiBoolean_eq_sum_mobiusCoeff φ x).symm

theorem eval_ofSemiBoolean {m n k : ℕ} (inSig : Fin m → Fin k) (outSig : Fin n → Fin k)
    (φ : BitString k → ℝ) (out : BitString n) (inp : BitString m) :
    (ofSemiBoolean inSig outSig φ).eval out inp =
      ∑ x : BitString k,
        if (∀ i : Fin m, x (inSig i) = inp i) ∧ (∀ j : Fin n, x (outSig j) = out j)
        then phaseExp (φ x)
        else 0 := by
  change (∑ x : BitString k,
      if (∀ i : Fin m, x (inSig i) = inp i) ∧ (∀ j : Fin n, x (outSig j) = out j)
      then phaseExp ((ofSemiBoolean inSig outSig φ).phaseEval x)
      else 0) = _
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [phaseEval_ofSemiBoolean]

end PurePathSum

/-- A pure path-sum expression accompanied by a global complex scalar $\lambda \in \mathbb{C}$,
as used in Eq. `eq:dummy-vars`, Example 3.4, and Figure 1 (`fig:rewrite`). -/
@[ext] structure ScaledPurePathSum (m n : ℕ) : Type where
  /-- Global scalar factor $\lambda \in \mathbb{C}$. -/
  scalar : ℂ
  /-- Underlying pure path-sum expression. -/
  body : PurePathSum m n

namespace ScaledPurePathSum

/-- Linear map semantics $\lambda \cdot \llbracket \text{body} \rrbracket$. -/
noncomputable def eval {m n : ℕ} (sp : ScaledPurePathSum m n) :
    Matrix (BitString n) (BitString m) ℂ :=
  sp.scalar • sp.body.eval

theorem eval_apply {m n : ℕ} (sp : ScaledPurePathSum m n) (out : BitString n) (inp : BitString m) :
    sp.eval out inp =
      sp.scalar * ∑ x : BitString sp.body.numVars,
        if (∀ i : Fin m, x (sp.body.inSig i) = inp i) ∧
           (∀ j : Fin n, x (sp.body.outSig j) = out j)
        then phaseExp (sp.body.phaseEval x)
        else 0 := by
  rw [eval, Matrix.smul_apply, smul_eq_mul, PurePathSum.eval]

theorem eval_ofSemiBoolean {m n k : ℕ} (lam : ℂ) (inSig : Fin m → Fin k) (outSig : Fin n → Fin k)
    (φ : BitString k → ℝ) (out : BitString n) (inp : BitString m) :
    (ScaledPurePathSum.mk lam (PurePathSum.ofSemiBoolean inSig outSig φ)).eval out inp =
      lam * ∑ x : BitString k,
        if (∀ i : Fin m, x (inSig i) = inp i) ∧ (∀ j : Fin n, x (outSig j) = out j)
        then phaseExp (φ x)
        else 0 := by
  rw [eval, Matrix.smul_apply, smul_eq_mul, PurePathSum.eval_ofSemiBoolean]

end ScaledPurePathSum

/-! ### Equation `eq:dummy-vars`: Translating Path-Sums into Pure Path-Sums -/

/-- Helper equivalence splitting `(n + n) + (m + k)` into
`(BitString n × BitString n) × BitString (m + k)`. -/
private def dummySplitEquiv (n m k : ℕ) :
    BitString ((n + n) + (m + k)) ≃ (BitString n × BitString n) × BitString (m + k) :=
  ((Equiv.arrowCongr finSumFinEquiv (Equiv.refl Bool)).symm.trans
    (Equiv.sumArrowEquivProdArrow _ _ _)).trans
    (Equiv.prodCongr
      ((Equiv.arrowCongr finSumFinEquiv (Equiv.refl Bool)).symm.trans
        (Equiv.sumArrowEquivProdArrow _ _ _))
      (Equiv.refl _))

/-- Translation of a general path-sum expression into a pure path-sum expression by introducing
`2n` dummy variables `v, w` (Eq. `eq:dummy-vars`, `main.tex:471-479`). -/
noncomputable def PathSum.toPurePathSum {m n : ℕ} (ps : PathSum m n) : ScaledPurePathSum m n where
  scalar := ps.scalar / (2 : ℂ) ^ n
  body := PurePathSum.ofSemiBoolean
    (k := (n + n) + (m + ps.pathVars))
    (inSig := fun i ↦ Fin.natAdd (n + n) (Fin.castAdd ps.pathVars i))
    (outSig := fun j ↦ Fin.castAdd (m + ps.pathVars) (Fin.natAdd n j))
    (φ := fun z ↦
      let p := dummySplitEquiv n m ps.pathVars z
      let v := p.1.1
      let w := p.1.2
      let xy := p.2
      ps.phase xy +
        (1 / 2 : ℝ) * ∑ j : Fin n,
          bitToReal (v j) * (bitToReal (w j) + bitToReal ((ps.outPoly j).evalBool xy)))

private theorem sum_half_dummy_eq_delta {n : ℕ} (w f : BitString n) :
    (∑ v : BitString n,
      phaseExp ((1 / 2 : ℝ) * ∑ j : Fin n, bitToReal (v j) * (bitToReal (w j) + bitToReal (f j)))) =
      if w = f then (2 : ℂ) ^ n else 0 := by
  have hprod : ∀ v : BitString n,
      phaseExp ((1 / 2 : ℝ) * ∑ j : Fin n, bitToReal (v j) * (bitToReal (w j) + bitToReal (f j))) =
        ∏ j : Fin n, negOneBit (v j && Bool.xor (w j) (f j)) := by
    intro v
    rw [Finset.mul_sum]
    simp only [phaseExp, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    change phaseExp ((1 / 2 : ℝ) * (bitToReal (v j) * (bitToReal (w j) + bitToReal (f j)))) = _
    cases v j with
    | false => simp [phaseExp]
    | true =>
      simp only [bitToReal_true, one_mul, Bool.true_and]
      exact phaseExp_half_sum_bits (w j) (f j)
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun j b ↦ negOneBit (b && Bool.xor (w j) (f j)))]
  by_cases hEq : w = f
  · subst hEq
    simp only [↓reduceIte]
    have hterm : ∀ j : Fin n, (∑ b : Bool, negOneBit (b && Bool.xor (w j) (w j))) = 2 := fun j ↦ by
      simp
    simp_rw [hterm]
    simp
  · simp only [hEq, ↓reduceIte]
    have hex : ∃ j : Fin n, w j ≠ f j := by
      by_contra hall
      push Not at hall
      exact hEq (funext hall)
    rcases hex with ⟨j, hj⟩
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    cases hw : w j <;> cases hf : f j <;> simp [hw, hf] at hj ⊢

/-- Equation `eq:dummy-vars` (`main.tex:471-479`): translating a general path-sum into a pure
path-sum via dummy variables preserves the associated linear operator identically. -/
theorem PathSum.eval_toPurePathSum {m n : ℕ} (ps : PathSum m n) :
    ps.toPurePathSum.eval = ps.eval := by
  classical
  ext out inp
  rw [PathSum.toPurePathSum, ScaledPurePathSum.eval_ofSemiBoolean, PathSum.eval]
  rw [← Equiv.sum_comp (dummySplitEquiv n m ps.pathVars).symm, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  let hxyEquiv : BitString (m + ps.pathVars) ≃ BitString m × BitString ps.pathVars :=
    (Equiv.arrowCongr finSumFinEquiv (Equiv.refl Bool)).symm.trans
      (Equiv.sumArrowEquivProdArrow _ _ _)
  have hstep :
      (∑ v : BitString n, ∑ w : BitString n, ∑ xy : BitString (m + ps.pathVars),
        if (∀ i : Fin m, (dummySplitEquiv n m ps.pathVars).symm ((v, w), xy)
              (Fin.natAdd (n + n) (Fin.castAdd ps.pathVars i)) = inp i) ∧
           (∀ j : Fin n, (dummySplitEquiv n m ps.pathVars).symm ((v, w), xy)
              (Fin.castAdd (m + ps.pathVars) (Fin.natAdd n j)) = out j)
        then phaseExp (ps.phase xy +
          (1 / 2 : ℝ) * ∑ j : Fin n,
            bitToReal (v j) * (bitToReal (w j) + bitToReal ((ps.outPoly j).evalBool xy)))
        else 0) =
      ∑ xy : BitString (m + ps.pathVars),
        if (∀ i : Fin m, xy (Fin.castAdd ps.pathVars i) = inp i) ∧
           (out = fun j ↦ (ps.outPoly j).evalBool xy)
        then (2 : ℂ) ^ n * phaseExp (ps.phase xy)
        else 0 := by
    have hin_simp : ∀ (v w : BitString n) (xy : BitString (m + ps.pathVars)),
        ((∀ i : Fin m, (dummySplitEquiv n m ps.pathVars).symm ((v, w), xy)
            (Fin.natAdd (n + n) (Fin.castAdd ps.pathVars i)) = inp i) ∧
         (∀ j : Fin n, (dummySplitEquiv n m ps.pathVars).symm ((v, w), xy)
            (Fin.castAdd (m + ps.pathVars) (Fin.natAdd n j)) = out j)) ↔
        (∀ i : Fin m, xy (Fin.castAdd ps.pathVars i) = inp i) ∧ w = out := by
      intro v w xy
      have h1 : ∀ i : Fin m, (dummySplitEquiv n m ps.pathVars).symm ((v, w), xy)
          (Fin.natAdd (n + n) (Fin.castAdd ps.pathVars i)) = xy (Fin.castAdd ps.pathVars i) := by
        intro i
        simp [dummySplitEquiv, Equiv.sumArrowEquivProdArrow, finSumFinEquiv_symm_apply_natAdd]
      have h2 : ∀ j : Fin n, (dummySplitEquiv n m ps.pathVars).symm ((v, w), xy)
          (Fin.castAdd (m + ps.pathVars) (Fin.natAdd n j)) = w j := by
        intro j
        simp only [dummySplitEquiv, Equiv.symm_trans_apply, Equiv.prodCongr_symm,
          Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply, Prod.map_apply,
          Equiv.sumArrowEquivProdArrow, Equiv.arrowCongr, Equiv.symm_symm, Equiv.coe_fn_mk,
          Equiv.coe_fn_symm_mk, Function.comp_apply, finSumFinEquiv_symm_apply_castAdd,
          finSumFinEquiv_symm_apply_natAdd, Sum.elim_inl, Sum.elim_inr]
      simp_rw [h1, h2]
      rw [funext_iff]
    -- Reorder sums to sum over `xy` outside, `w` next (forced to `out`), `v` innermost.
    calc
      (∑ v : BitString n, ∑ w : BitString n, ∑ xy : BitString (m + ps.pathVars),
          if (∀ i : Fin m, (dummySplitEquiv n m ps.pathVars).symm ((v, w), xy)
                (Fin.natAdd (n + n) (Fin.castAdd ps.pathVars i)) = inp i) ∧
             (∀ j : Fin n, (dummySplitEquiv n m ps.pathVars).symm ((v, w), xy)
                (Fin.castAdd (m + ps.pathVars) (Fin.natAdd n j)) = out j)
          then phaseExp (ps.phase xy +
            (1 / 2 : ℝ) * ∑ j : Fin n,
              bitToReal (v j) * (bitToReal (w j) + bitToReal ((ps.outPoly j).evalBool xy)))
          else 0)
          = ∑ v : BitString n, ∑ w : BitString n, ∑ xy : BitString (m + ps.pathVars),
              if (∀ i : Fin m, xy (Fin.castAdd ps.pathVars i) = inp i) ∧ w = out
              then phaseExp (ps.phase xy) *
                phaseExp ((1 / 2 : ℝ) * ∑ j : Fin n,
                  bitToReal (v j) * (bitToReal (w j) + bitToReal ((ps.outPoly j).evalBool xy)))
              else 0 := by
            refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦
              Finset.sum_congr rfl fun xy _ ↦ ?_
            rw [if_congr (hin_simp v w xy) (by rw [phaseExp_add]) rfl]
      _ = ∑ xy : BitString (m + ps.pathVars), ∑ v : BitString n, ∑ w : BitString n,
            if (∀ i : Fin m, xy (Fin.castAdd ps.pathVars i) = inp i) ∧ w = out
            then phaseExp (ps.phase xy) *
              phaseExp ((1 / 2 : ℝ) * ∑ j : Fin n,
                bitToReal (v j) * (bitToReal (w j) + bitToReal ((ps.outPoly j).evalBool xy)))
            else 0 := by
            conv_lhs =>
              arg 2; ext v
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
      _ = ∑ xy : BitString (m + ps.pathVars),
            if ∀ i : Fin m, xy (Fin.castAdd ps.pathVars i) = inp i then
              phaseExp (ps.phase xy) *
                ∑ v : BitString n,
                  phaseExp ((1 / 2 : ℝ) * ∑ j : Fin n,
                    bitToReal (v j) *
                      (bitToReal (out j) + bitToReal ((ps.outPoly j).evalBool xy)))
            else 0 := by
            refine Finset.sum_congr rfl fun xy _ ↦ ?_
            by_cases hinp : ∀ i : Fin m, xy (Fin.castAdd ps.pathVars i) = inp i
            · simp only [iff_true_intro hinp, ↓reduceIte, Finset.mul_sum]
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              simp only [true_and, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            · simp only [iff_false_intro hinp, false_and, ↓reduceIte, Finset.sum_const_zero]
      _ = ∑ xy : BitString (m + ps.pathVars),
            if (∀ i : Fin m, xy (Fin.castAdd ps.pathVars i) = inp i) ∧
               (out = fun j ↦ (ps.outPoly j).evalBool xy)
            then (2 : ℂ) ^ n * phaseExp (ps.phase xy)
            else 0 := by
            refine Finset.sum_congr rfl fun xy _ ↦ ?_
            rw [sum_half_dummy_eq_delta out (fun j ↦ (ps.outPoly j).evalBool xy)]
            split_ifs <;> first | (exfalso; tauto) | ring
  -- Simplify `dummySplitEquiv (dummySplitEquiv.symm ...)` and apply `hstep`.
  simp only [Equiv.apply_symm_apply]
  rw [hstep]
  -- Reduce the `xy` sum to a sum over `y : BitString ps.pathVars` with `x = inp`.
  rw [← Equiv.sum_comp hxyEquiv.symm, Fintype.sum_prod_type]
  have hxy_apply : ∀ (x : BitString m) (y : BitString ps.pathVars),
      hxyEquiv.symm (x, y) = Fin.addCases x y := by
    intro x y; funext u
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) u
    · simp [hxyEquiv, Equiv.sumArrowEquivProdArrow, finSumFinEquiv, Fin.addCases_left]
    · simp [hxyEquiv, Equiv.sumArrowEquivProdArrow, finSumFinEquiv, Fin.addCases_right]
  simp_rw [hxy_apply, Fin.addCases_left]
  have hcollapse :
      (∑ x : BitString m, ∑ y : BitString ps.pathVars,
        if (∀ i : Fin m, x i = inp i) ∧ (out = fun j ↦ (ps.outPoly j).evalBool (Fin.addCases x y))
        then (2 : ℂ) ^ n * phaseExp (ps.phase (Fin.addCases x y))
        else 0) =
      (2 : ℂ) ^ n * ∑ y : BitString ps.pathVars,
        if out = fun j ↦ (ps.outPoly j).evalBool (Fin.addCases inp y)
        then phaseExp (ps.phase (Fin.addCases inp y))
        else 0 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hiff : ∀ x : BitString m, (∀ i : Fin m, x i = inp i) ↔ x = inp := fun x ↦ funext_iff.symm
    simp_rw [hiff]
    refine (Finset.sum_eq_single inp (fun x _ hx ↦ by simp [hx]) (by simp)).trans ?_
    split_ifs <;> first | (exfalso; tauto) | simp
  rw [hcollapse]
  have h2ne : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  field_simp [h2ne]

/-! ### Examples 3.4 & Z-Spider (`main.tex:487-516`, `713-723`) -/

/-- Pure path-sum for CNOT with variables `(v₁, v₂, w₁, w₂, x₁, x₂)` and simplified monomial phase
$\frac12(v_1 w_1 + v_1 x_1 + v_2 w_2 + v_2 x_1 + v_2 x_2)$, parameterized by scalar `c`
(Example 3.4, `eq:cnot-path-sum`, `main.tex:492`). -/
@[expose] noncomputable def cnotExamplePure (c : ℂ) : ScaledPurePathSum 2 2 where
  scalar := c
  body := PurePathSum.ofSemiBoolean (k := 6)
    (inSig := ![4, 5])
    (outSig := ![2, 3])
    (φ := fun a ↦
      (1 / 2 : ℝ) * (bitToReal (a 0) * bitToReal (a 2) +
                     bitToReal (a 0) * bitToReal (a 4) +
                     bitToReal (a 1) * bitToReal (a 3) +
                     bitToReal (a 1) * bitToReal (a 4) +
                     bitToReal (a 1) * bitToReal (a 5)))

/-- Evaluating `cnotExamplePure c` yields `(4 * c) • CNOT`. -/
theorem eval_cnotExamplePure (c : ℂ) :
    (cnotExamplePure c).eval =
      (4 * c) • (Cslib.Quantum.Gate.cnot : Matrix (BitString 2) (BitString 2) ℂ) := by
  ext out inp
  rw [cnotExamplePure, ScaledPurePathSum.eval_ofSemiBoolean, Matrix.smul_apply, smul_eq_mul,
    Cslib.Quantum.Gate.cnot_apply]
  -- Split `a : Fin 6 → Bool` into `v₀, v₁, w₀, w₁, x₀, x₁`.
  have hsum :
      (∑ a : BitString 6,
        if (∀ i : Fin 2, a (![4, 5] i) = inp i) ∧ (∀ j : Fin 2, a (![2, 3] j) = out j)
        then phaseExp ((1 / 2 : ℝ) * (bitToReal (a 0) * bitToReal (a 2) +
          bitToReal (a 0) * bitToReal (a 4) + bitToReal (a 1) * bitToReal (a 3) +
          bitToReal (a 1) * bitToReal (a 4) + bitToReal (a 1) * bitToReal (a 5)))
        else 0) =
      (∑ v0 : Bool, negOneBit (v0 && Bool.xor (out 0) (inp 0))) *
      (∑ v1 : Bool, negOneBit (v1 && Bool.xor (out 1) (Bool.xor (inp 0) (inp 1)))) := by
    let mk6 (v0 v1 : Bool) : BitString 6 := ![v0, v1, out 0, out 1, inp 0, inp 1]
    have hfilt : ∀ a : BitString 6,
        ((∀ i : Fin 2, a (![4, 5] i) = inp i) ∧ (∀ j : Fin 2, a (![2, 3] j) = out j)) ↔
        a = mk6 (a 0) (a 1) := by
      intro a
      rw [Fin.forall_fin_two, Fin.forall_fin_two, funext_iff]
      constructor
      · rintro ⟨⟨hi0, hi1⟩, ⟨ho0, ho1⟩⟩ u
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hi0 hi1 ho0 ho1
        fin_cases u <;> simp [mk6, hi0, hi1, ho0, ho1]
      · intro h
        exact ⟨⟨by simpa [mk6] using h 4, by simpa [mk6] using h 5⟩,
               ⟨by simpa [mk6] using h 2, by simpa [mk6] using h 3⟩⟩
    have hbi :
        (∑ a : BitString 6,
          if (∀ i : Fin 2, a (![4, 5] i) = inp i) ∧ (∀ j : Fin 2, a (![2, 3] j) = out j)
          then phaseExp ((1 / 2 : ℝ) * (bitToReal (a 0) * bitToReal (a 2) +
            bitToReal (a 0) * bitToReal (a 4) + bitToReal (a 1) * bitToReal (a 3) +
            bitToReal (a 1) * bitToReal (a 4) + bitToReal (a 1) * bitToReal (a 5)))
          else 0) =
        ∑ p : Bool × Bool,
          phaseExp ((1 / 2 : ℝ) * (bitToReal p.1 * bitToReal (out 0) +
            bitToReal p.1 * bitToReal (inp 0) + bitToReal p.2 * bitToReal (out 1) +
            bitToReal p.2 * bitToReal (inp 0) + bitToReal p.2 * bitToReal (inp 1))) := by
      rw [← Finset.sum_filter]
      symm
      refine Finset.sum_nbij (fun p : Bool × Bool ↦ mk6 p.1 p.2) ?_ ?_ ?_ ?_
      · intro p _
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [hfilt]
        funext u; fin_cases u <;> rfl
      · intro p₁ _ p₂ _ h
        ext
        · simpa [mk6] using congrFun h 0
        · simpa [mk6] using congrFun h 1
      · intro a ha
        rw [Finset.mem_coe, Finset.mem_filter] at ha
        exact ⟨(a 0, a 1), Finset.mem_coe.mpr (Finset.mem_univ _), ((hfilt a).mp ha.2).symm⟩
      · intro p _
        simp [mk6]
    rw [hbi, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v0 _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v1 _ ↦ ?_
    have hexp :
        phaseExp ((1 / 2 : ℝ) * (bitToReal v0 * bitToReal (out 0) +
          bitToReal v0 * bitToReal (inp 0) + bitToReal v1 * bitToReal (out 1) +
          bitToReal v1 * bitToReal (inp 0) + bitToReal v1 * bitToReal (inp 1))) =
        negOneBit (v0 && Bool.xor (out 0) (inp 0)) *
        negOneBit (v1 && Bool.xor (out 1) (Bool.xor (inp 0) (inp 1))) := by
      have hr :
          (1 / 2 : ℝ) * (bitToReal v0 * bitToReal (out 0) +
            bitToReal v0 * bitToReal (inp 0) + bitToReal v1 * bitToReal (out 1) +
            bitToReal v1 * bitToReal (inp 0) + bitToReal v1 * bitToReal (inp 1)) =
          (1 / 2 : ℝ) * bitToReal (v0 && out 0) + (1 / 2 : ℝ) * bitToReal (v0 && inp 0) +
          (1 / 2 : ℝ) * bitToReal (v1 && out 1) + (1 / 2 : ℝ) * bitToReal (v1 && inp 0) +
          (1 / 2 : ℝ) * bitToReal (v1 && inp 1) := by
        simp only [bitToReal_and]; ring
      rw [hr, phaseExp_add, phaseExp_add, phaseExp_add, phaseExp_add,
        phaseExp_half_bit, phaseExp_half_bit, phaseExp_half_bit, phaseExp_half_bit,
        phaseExp_half_bit]
      cases v0 <;> cases v1 <;> cases out 0 <;> cases out 1 <;> cases inp 0 <;> cases inp 1 <;>
        norm_num
    exact hexp
  rw [hsum]
  have hEq : (out = Function.update inp 1 (inp 1 ^^ inp 0)) ↔
      out 0 = inp 0 ∧ out 1 = (inp 1 ^^ inp 0) := by
    rw [funext_iff, Fin.forall_fin_two]
    simp
  rw [if_congr hEq rfl rfl]
  cases out 0 <;> cases out 1 <;> cases inp 0 <;> cases inp 1 <;>
    simp <;> ring

/-- Formalization Note witness for Eq. `eq:cnot-path-sum` (`main.tex:492`):
with the printed prefactor `1 / 2`, Eq. `eq:cnot-path-sum` evaluates to `2 • CNOT ≠ CNOT`. -/
theorem eval_cnotExamplePure_half_ne_cnot :
    (cnotExamplePure (1 / 2 : ℂ)).eval ≠
      (Cslib.Quantum.Gate.cnot : Matrix (BitString 2) (BitString 2) ℂ) := by
  rw [eval_cnotExamplePure]
  intro h
  have h00 := congrFun (congrFun h (fun _ ↦ false)) (fun _ ↦ false)
  simp only [Matrix.smul_apply, smul_eq_mul, Cslib.Quantum.Gate.cnot_apply] at h00
  have hup :
      (fun _ : Fin 2 ↦ false) = Function.update (fun _ : Fin 2 ↦ false) 1 (false ^^ false) := by
    funext i; fin_cases i <;> simp
  rw [← hup] at h00
  simp only [↓reduceIte] at h00
  norm_num at h00

/-- Repaired Eq. `eq:cnot-path-sum`: with prefactor `1 / 4` (matching `main.tex:489`),
the pure path-sum evaluates identically to `Cslib.Quantum.Gate.cnot`. -/
theorem eval_cnotExamplePure_quarter :
    (cnotExamplePure (1 / 4 : ℂ)).eval =
      (Cslib.Quantum.Gate.cnot : Matrix (BitString 2) (BitString 2) ℂ) := by
  rw [eval_cnotExamplePure]
  norm_num

/-- Equation `eq:CNOT-path-sum-ZH` (`main.tex:719`): the 4-variable pure path-sum
$\sum_{x_1, x_2, x_3, x_4} e^{2\pi i \frac12 (x_2 x_3 + x_1 x_3 + x_3 x_4)}
\ketbra{x_1 x_4}{x_1 x_2}$. -/
@[expose] noncomputable def cnotZHPurePathSum : PurePathSum 2 2 :=
  PurePathSum.ofSemiBoolean (k := 4)
    (inSig := ![0, 1])
    (outSig := ![0, 3])
    (φ := fun a ↦
      (1 / 2 : ℝ) * (bitToReal (a 1) * bitToReal (a 2) +
                     bitToReal (a 0) * bitToReal (a 2) +
                     bitToReal (a 2) * bitToReal (a 3)))

theorem cnotZHPurePathSum_eval_apply (out inp : BitString 2) :
    cnotZHPurePathSum.eval out inp =
      ∑ x : BitString 4,
        if (∀ i : Fin 2, x (![0, 1] i) = inp i) ∧ (∀ j : Fin 2, x (![0, 3] j) = out j)
        then phaseExp ((1 / 2 : ℝ) * (bitToReal (x 1) * bitToReal (x 2) +
          bitToReal (x 0) * bitToReal (x 2) + bitToReal (x 2) * bitToReal (x 3)))
        else 0 :=
  PurePathSum.eval_ofSemiBoolean _ _ _ out inp

/-- Equation `eq:CNOT-path-sum-ZH` evaluates to `2 • CNOT` (matching Eq. `eq:cnot-path-sum` with
factor `1 / 2`, `main.tex:501` and `main.tex:719`). -/
theorem eval_cnotZHPurePathSum :
    cnotZHPurePathSum.eval =
      (2 : ℂ) • (Cslib.Quantum.Gate.cnot : Matrix (BitString 2) (BitString 2) ℂ) := by
  ext out inp
  rw [cnotZHPurePathSum, PurePathSum.eval_ofSemiBoolean, Matrix.smul_apply, smul_eq_mul,
    Cslib.Quantum.Gate.cnot_apply]
  let mk4 (x3 : Bool) : BitString 4 := ![inp 0, inp 1, x3, out 1]
  have hEq : (out = Function.update inp 1 (inp 1 ^^ inp 0)) ↔
      out 0 = inp 0 ∧ out 1 = (inp 1 ^^ inp 0) := by
    rw [funext_iff, Fin.forall_fin_two]
    simp
  rw [if_congr hEq rfl rfl]
  by_cases h0 : out 0 = inp 0
  · have hfilt : ∀ a : BitString 4,
        ((∀ i : Fin 2, a (![0, 1] i) = inp i) ∧ (∀ j : Fin 2, a (![0, 3] j) = out j)) ↔
        a = mk4 (a 2) := by
      intro a
      rw [Fin.forall_fin_two, Fin.forall_fin_two, funext_iff]
      constructor
      · rintro ⟨⟨hi0, hi1⟩, ⟨_, ho1⟩⟩ u
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hi0 hi1 ho1
        fin_cases u <;> simp [mk4, hi0, hi1, ho1]
      · intro h
        exact ⟨⟨by simpa [mk4] using h 0, by simpa [mk4] using h 1⟩,
               ⟨by simpa [mk4, h0] using h 0, by simpa [mk4] using h 3⟩⟩
    have hbi :
        (∑ a : BitString 4,
          if (∀ i : Fin 2, a (![0, 1] i) = inp i) ∧ (∀ j : Fin 2, a (![0, 3] j) = out j)
          then phaseExp ((1 / 2 : ℝ) * (bitToReal (a 1) * bitToReal (a 2) +
            bitToReal (a 0) * bitToReal (a 2) + bitToReal (a 2) * bitToReal (a 3)))
          else 0) =
        ∑ x3 : Bool,
          phaseExp ((1 / 2 : ℝ) * (bitToReal (inp 1) * bitToReal x3 +
            bitToReal (inp 0) * bitToReal x3 + bitToReal x3 * bitToReal (out 1))) := by
      rw [← Finset.sum_filter]
      symm
      refine Finset.sum_nbij mk4 ?_ ?_ ?_ ?_
      · intro x3 _
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [hfilt]; funext u; fin_cases u <;> rfl
      · intro b₁ _ b₂ _ h; simpa [mk4] using congrFun h 2
      · intro a ha
        rw [Finset.mem_coe, Finset.mem_filter] at ha
        exact ⟨a 2, Finset.mem_coe.mpr (Finset.mem_univ _), ((hfilt a).mp ha.2).symm⟩
      · intro x3 _; simp [mk4]
    rw [hbi]
    have hstep : ∀ x3 : Bool,
        phaseExp ((1 / 2 : ℝ) * (bitToReal (inp 1) * bitToReal x3 +
          bitToReal (inp 0) * bitToReal x3 + bitToReal x3 * bitToReal (out 1))) =
        negOneBit (x3 && Bool.xor (out 1) (Bool.xor (inp 1) (inp 0))) := by
      intro x3
      have hr :
          (1 / 2 : ℝ) * (bitToReal (inp 1) * bitToReal x3 +
            bitToReal (inp 0) * bitToReal x3 + bitToReal x3 * bitToReal (out 1)) =
          (1 / 2 : ℝ) * bitToReal (inp 1 && x3) + (1 / 2 : ℝ) * bitToReal (inp 0 && x3) +
          (1 / 2 : ℝ) * bitToReal (x3 && out 1) := by
        simp only [bitToReal_and]; ring
      rw [hr, phaseExp_add, phaseExp_add, phaseExp_half_bit, phaseExp_half_bit, phaseExp_half_bit]
      cases x3 <;> cases inp 0 <;> cases inp 1 <;> cases out 1 <;> norm_num
    simp_rw [hstep, Fintype.sum_bool]
    rw [h0]
    cases inp 0 <;> cases inp 1 <;> cases out 1 <;> simp <;> norm_num
  · have hzero : ∀ a : BitString 4,
        ¬((∀ i : Fin 2, a (![0, 1] i) = inp i) ∧ (∀ j : Fin 2, a (![0, 3] j) = out j)) := by
      intro a ⟨hi, ho⟩
      have h1 : a 0 = inp 0 := hi 0
      have h2 : a 0 = out 0 := ho 0
      exact h0 (h2.symm.trans h1)
    simp only [h0, false_and, ↓reduceIte, mul_zero]
    exact Finset.sum_eq_zero fun a _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hzero a)

/-- Pure path-sum representation of the 2-to-1 Z-spider $M = \sum_x e^{2\pi i \cdot 0}
\ket{x}\bra{xx}$ (`main.tex:509`). -/
@[expose] def zSpider21PurePathSum : PurePathSum 2 1 where
  numVars := 1
  inSig := ![0, 0]
  outSig := ![0]
  phaseCoeff := fun _ ↦ 0

/-- `zSpider21PurePathSum` evaluates identically to `zSpiderMatrix 2 1` (`main.tex:509`). -/
theorem eval_zSpider21PurePathSum :
    zSpider21PurePathSum.eval = zSpiderMatrix 2 1 := by
  ext out inp
  change (∑ x : BitString 1,
      if (∀ i : Fin 2, x (zSpider21PurePathSum.inSig i) = inp i) ∧
         (∀ j : Fin 1, x (zSpider21PurePathSum.outSig j) = out j)
      then phaseExp (zSpider21PurePathSum.phaseEval x)
      else 0) =
    (if (∀ i : Fin 2, inp i = false) ∧ (∀ j : Fin 1, out j = false) then 1 else 0) +
    (if (∀ i : Fin 2, inp i = true) ∧ (∀ j : Fin 1, out j = true) then 1 else 0)
  have hphase : ∀ x : BitString 1, zSpider21PurePathSum.phaseEval x = 0 := fun _ ↦ by
    simp [PurePathSum.phaseEval, zSpider21PurePathSum]
  simp_rw [hphase, phaseExp_zero]
  have hsum :
      (∑ x : BitString 1,
        if (∀ i : Fin 2, x (zSpider21PurePathSum.inSig i) = inp i) ∧
           (∀ j : Fin 1, x (zSpider21PurePathSum.outSig j) = out j)
        then (1 : ℂ) else 0) =
      ∑ b : Bool,
        if (b = inp 0 ∧ b = inp 1) ∧ b = out 0 then (1 : ℂ) else 0 := by
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun x ↦ ?_
    simp [zSpider21PurePathSum, Fin.forall_fin_two, Fin.forall_fin_one,
      Equiv.funUnique_apply, Fin.default_eq_zero]
  rw [hsum, Fintype.sum_bool]
  simp only [Fin.forall_fin_two, Fin.forall_fin_one]
  cases inp 0 <;> cases inp 1 <;> cases out 0 <;> simp

/-! ### Figure 1 (`fig:rewrite`, `main.tex:522-541`): All Four Pure Path-Sum Reduction Rules -/

/-- Lift a variable index from `Fin k` into `Fin (k + 1)` via `Fin.succ` (prepending $y_0$). -/
abbrev shift1 {k : ℕ} : Fin k → Fin (k + 1) := Fin.succ

/-- Lift a variable index from `Fin k` into `Fin (k + 2)` via `Fin.succ ∘ Fin.succ`
(prepending $y_0, y_1$). -/
abbrev shift2 {k : ℕ} : Fin k → Fin (k + 2) := fun i ↦ i.succ.succ

/-- Split a `(k + 1)`-bit string into its head bit and remaining `k` bits. -/
private def splitHeadEquiv (k : ℕ) : BitString (k + 1) ≃ Bool × BitString k where
  toFun a := (a 0, fun i ↦ a i.succ)
  invFun p := Fin.cons (α := fun _ ↦ Bool) p.1 p.2
  left_inv a := by
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
  right_inv p := Prod.ext (Fin.cons_zero (α := fun _ ↦ Bool) p.1 p.2)
    (funext fun i ↦ Fin.cons_succ (α := fun _ ↦ Bool) p.1 p.2 i)

private theorem splitHeadEquiv_symm_zero {k : ℕ} (b : Bool) (x : BitString k) :
    (splitHeadEquiv k).symm (b, x) 0 = b :=
  Fin.cons_zero (α := fun _ ↦ Bool) b x

private theorem splitHeadEquiv_symm_succ {k : ℕ} (b : Bool) (x : BitString k) (i : Fin k) :
    (splitHeadEquiv k).symm (b, x) i.succ = x i :=
  Fin.cons_succ (α := fun _ ↦ Bool) b x i

/-- Split a `(k + 2)`-bit string into its first two bits and remaining `k` bits. -/
private def splitHead2Equiv (k : ℕ) : BitString (k + 2) ≃ (Bool × Bool) × BitString k where
  toFun a := ((a 0, a 1), fun i ↦ a i.succ.succ)
  invFun p := Fin.cons (α := fun _ ↦ Bool) p.1.1 (Fin.cons (α := fun _ ↦ Bool) p.1.2 p.2)
  left_inv a := by
    funext i
    refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun r ↦ ?_) j) i <;> simp
  right_inv p := by
    rcases p with ⟨⟨b0, b1⟩, x⟩
    ext <;> simp

private theorem splitHead2Equiv_symm_zero {k : ℕ} (p : Bool × Bool) (x : BitString k) :
    (splitHead2Equiv k).symm (p, x) 0 = p.1 := by
  change Fin.cons (α := fun _ ↦ Bool) p.1 (Fin.cons (α := fun _ ↦ Bool) p.2 x) 0 = p.1
  exact Fin.cons_zero (α := fun _ ↦ Bool) p.1 _

private theorem splitHead2Equiv_symm_one {k : ℕ} (p : Bool × Bool) (x : BitString k) :
    (splitHead2Equiv k).symm (p, x) 1 = p.2 := by
  change Fin.cons (α := fun _ ↦ Bool) p.1
    (Fin.cons (α := fun _ ↦ Bool) p.2 x) (0 : Fin (k + 1)).succ = p.2
  rw [Fin.cons_succ, Fin.cons_zero]

private theorem splitHead2Equiv_symm_succ_succ {k : ℕ} (p : Bool × Bool)
    (x : BitString k) (i : Fin k) :
    (splitHead2Equiv k).symm (p, x) i.succ.succ = x i := by
  change Fin.cons (α := fun _ ↦ Bool) p.1 (Fin.cons (α := fun _ ↦ Bool) p.2 x) i.succ.succ = x i
  rw [Fin.cons_succ, Fin.cons_succ]

/-- Rule `[Elim]` (Figure 1, `main.tex:524-525`):
eliminating a path variable $y_0$ that does not appear in $R$, $\mathbf{i}$, or $\mathbf{o}$
multiplies the scalar by `2`. -/
theorem pps_rule_elim {m n k : ℕ} (lam : ℂ)
    (inSig : Fin m → Fin k) (outSig : Fin n → Fin k) (R : BitString k → ℝ) :
    (ScaledPurePathSum.mk lam (PurePathSum.ofSemiBoolean
      (inSig := shift1 ∘ inSig) (outSig := shift1 ∘ outSig)
      (φ := fun a ↦ R (fun i ↦ a i.succ)))).eval =
    (ScaledPurePathSum.mk (2 * lam) (PurePathSum.ofSemiBoolean
      (inSig := inSig) (outSig := outSig) (φ := R))).eval := by
  ext out inp
  rw [ScaledPurePathSum.eval_ofSemiBoolean, ScaledPurePathSum.eval_ofSemiBoolean]
  rw [← Equiv.sum_comp (splitHeadEquiv k).symm, Fintype.sum_prod_type]
  simp only [Function.comp_apply, shift1, splitHeadEquiv_symm_succ]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
  push_cast
  ring

/-- Rule `[ω]` (Figure 1, `main.tex:526-527`):
eliminating $y_0$ from $\frac14 y_0 + \frac12 y_0 Q(\mathbf{x}) + R(\mathbf{x})$ produces
$\sqrt{2}\lambda$ and phase $\frac18 - \frac14 \overline{Q}(\mathbf{x}) + R(\mathbf{x})$. -/
theorem pps_rule_omega {m n k : ℕ} (lam : ℂ)
    (inSig : Fin m → Fin k) (outSig : Fin n → Fin k)
    (Q : BoolPoly k) (R : BitString k → ℝ) :
    (ScaledPurePathSum.mk lam (PurePathSum.ofSemiBoolean
      (inSig := shift1 ∘ inSig) (outSig := shift1 ∘ outSig)
      (φ := fun a ↦
        let y0 := a 0
        let x : BitString k := fun i ↦ a i.succ
        (1 / 4 : ℝ) * bitToReal y0 +
        (1 / 2 : ℝ) * bitToReal y0 * bitToReal (Q.evalBool x) + R x))).eval =
    (ScaledPurePathSum.mk (((Real.sqrt 2 : ℝ) : ℂ) * lam) (PurePathSum.ofSemiBoolean
      (inSig := inSig) (outSig := outSig)
      (φ := fun x ↦ (1 / 8 : ℝ) - (1 / 4 : ℝ) * Q.evalLiftReal x + R x))).eval := by
  ext out inp
  rw [ScaledPurePathSum.eval_ofSemiBoolean, ScaledPurePathSum.eval_ofSemiBoolean]
  rw [← Equiv.sum_comp (splitHeadEquiv k).symm, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Function.comp_apply, shift1, splitHeadEquiv_symm_zero, splitHeadEquiv_symm_succ]
  rw [mul_comm ((Real.sqrt 2 : ℝ) : ℂ) lam, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hbd : (∀ i, x (inSig i) = inp i) ∧ (∀ j, x (outSig j) = out j)
  · simp only [iff_true_intro hbd, ↓reduceIte, BoolPoly.eval_lift_real]
    have hinner :
        (∑ y0 : Bool, phaseExp ((1 / 4 : ℝ) * bitToReal y0 +
          (1 / 2 : ℝ) * bitToReal y0 * bitToReal (Q.evalBool x) + R x)) =
        ((Real.sqrt 2 : ℝ) : ℂ) * phaseExp ((1 / 8 : ℝ) - (1 / 4 : ℝ) * bitToReal (Q.evalBool x) +
          R x) := by
      have hLHS :
          (∑ y0 : Bool, phaseExp ((1 / 4 : ℝ) * bitToReal y0 +
            (1 / 2 : ℝ) * bitToReal y0 * bitToReal (Q.evalBool x) + R x)) =
          (1 + Complex.I * negOneBit (Q.evalBool x)) * phaseExp (R x) := by
        rw [Fintype.sum_bool]
        have hfalse : phaseExp ((1 / 4 : ℝ) * bitToReal false +
            (1 / 2 : ℝ) * bitToReal false * bitToReal (Q.evalBool x) + R x) = phaseExp (R x) := by
          simp
        have htrue : phaseExp ((1 / 4 : ℝ) * bitToReal true +
            (1 / 2 : ℝ) * bitToReal true * bitToReal (Q.evalBool x) + R x) =
            Complex.I * negOneBit (Q.evalBool x) * phaseExp (R x) := by
          simp only [bitToReal_true, mul_one, phaseExp_add]
          rw [show (1 / 4 : ℝ) = (1 / 4 : ℝ) * bitToReal true by simp, phaseExp_quarter_bit]
          simp only [↓reduceIte, phaseExp_half_bit]
        rw [hfalse, htrue]
        ring
      rw [hLHS]
      have hRHS :
          ((Real.sqrt 2 : ℝ) : ℂ) *
            phaseExp ((1 / 8 : ℝ) - (1 / 4 : ℝ) * bitToReal (Q.evalBool x) + R x) =
          (1 + Complex.I) * phaseExp (-(1 / 4 : ℝ) * bitToReal (Q.evalBool x)) *
            phaseExp (R x) := by
        rw [sub_eq_add_neg, show -(1 / 4 * bitToReal (Q.evalBool x)) =
          -(1 / 4 : ℝ) * bitToReal (Q.evalBool x) by ring,
          phaseExp_add, phaseExp_add, ← mul_assoc, ← mul_assoc, sqrt_two_mul_phaseExp_eighth]
      rw [hRHS]
      congr 1
      cases Q.evalBool x with
      | false => simp [phaseExp]
      | true =>
        simp only [bitToReal_true, mul_one, negOneBit_true]
        have hnegI : phaseExp (-(1 / 4 : ℝ)) = -Complex.I := by
          rw [phaseExp]
          have h1 : 2 * (Real.pi : ℂ) * Complex.I * ((-(1 / 4 : ℝ) : ℝ) : ℂ) =
              -((Real.pi / 2 : ℂ) * Complex.I) := by push_cast; ring
          rw [h1, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
        rw [hnegI]
        ring_nf
        rw [Complex.I_sq]
        ring
    exact hinner
  · simp [hbd]

/-- Rule `[HH]` (Figure 1, `main.tex:528-529`):
eliminating $y_0, y_1$ from $\frac12 y_0 (y_1 + Q(\mathbf{x})) + R(y_1, \mathbf{x})$ produces
$2\lambda$ and substitutes $y_1 \gets \overline{Q}(\mathbf{x})$ into $R$. -/
theorem pps_rule_hh {m n k : ℕ} (lam : ℂ)
    (inSig : Fin m → Fin k) (outSig : Fin n → Fin k)
    (Q : BoolPoly k) (R : Bool → BitString k → ℝ) :
    (ScaledPurePathSum.mk lam (PurePathSum.ofSemiBoolean
      (inSig := shift2 ∘ inSig) (outSig := shift2 ∘ outSig)
      (φ := fun a ↦
        let y0 := a 0
        let y1 := a 1
        let x : BitString k := fun i ↦ a i.succ.succ
        (1 / 2 : ℝ) * bitToReal y0 * (bitToReal y1 + bitToReal (Q.evalBool x)) +
          R y1 x))).eval =
    (ScaledPurePathSum.mk (2 * lam) (PurePathSum.ofSemiBoolean
      (inSig := inSig) (outSig := outSig)
      (φ := fun x ↦ R (Q.evalBool x) x))).eval := by
  ext out inp
  rw [ScaledPurePathSum.eval_ofSemiBoolean, ScaledPurePathSum.eval_ofSemiBoolean]
  rw [← Equiv.sum_comp (splitHead2Equiv k).symm, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Function.comp_apply, shift2, splitHead2Equiv_symm_zero, splitHead2Equiv_symm_one,
    splitHead2Equiv_symm_succ_succ]
  rw [mul_comm (2 : ℂ) lam, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hbd : (∀ i, x (inSig i) = inp i) ∧ (∀ j, x (outSig j) = out j)
  · simp only [iff_true_intro hbd, ↓reduceIte, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    have hinner : ∀ y1 : Bool,
        (∑ y0 : Bool, phaseExp ((1 / 2 : ℝ) * bitToReal y0 *
          (bitToReal y1 + bitToReal (Q.evalBool x)) + R y1 x)) =
        if y1 = Q.evalBool x then 2 * phaseExp (R y1 x) else 0 := by
      intro y1
      rw [Fintype.sum_bool]
      have hf : phaseExp ((1 / 2 : ℝ) * bitToReal false *
          (bitToReal y1 + bitToReal (Q.evalBool x)) + R y1 x) = phaseExp (R y1 x) := by
        simp
      have ht : phaseExp ((1 / 2 : ℝ) * bitToReal true *
          (bitToReal y1 + bitToReal (Q.evalBool x)) + R y1 x) =
          negOneBit (Bool.xor y1 (Q.evalBool x)) * phaseExp (R y1 x) := by
        simp only [bitToReal_true, mul_one, phaseExp_add, phaseExp_half_sum_bits]
      rw [hf, ht]
      cases y1 <;> cases Q.evalBool x <;> simp <;> ring
    simp_rw [hinner]
    cases Q.evalBool x <;> simp
  · simp [hbd]

/-- Appendix C generalized complex `[Case]` rule (`main.tex:1208-1237`):
for any complex functions $\varphi, \psi : \mathbb{B} \times \mathbb{B}^k \to \mathbb{C}$ and
Boolean polynomials $X, Q, Q'$,
$$\sum_{y_0, y_1} \varphi(y_0, \mathbf{x})^{X(\mathbf{x})} (-1)^{y_0 Q + y_0 y_1 + y_1 Q'}
\psi(y_1, \mathbf{x})^{1 - X(\mathbf{x})}
= 2 (-1)^{Q Q'} \varphi(Q', \mathbf{x})^{X(\mathbf{x})}
\psi(Q, \mathbf{x})^{1 - X(\mathbf{x})}.$$ -/
theorem pps_rule_case_general_pointwise {k : ℕ}
    (φ ψ : Bool → BitString k → ℂ) (X Q Q' : BoolPoly k) (x : BitString k) :
    (∑ y0 : Bool, ∑ y1 : Bool,
      powBit (φ y0 x) (X.evalBool x) *
      negOneBit (y0 && Q.evalBool x) *
      negOneBit (y0 && y1) *
      negOneBit (y1 && Q'.evalBool x) *
      powBit (ψ y1 x) (!(X.evalBool x))) =
    2 * negOneBit (Q.evalBool x && Q'.evalBool x) *
      powBit (φ (Q'.evalBool x) x) (X.evalBool x) *
      powBit (ψ (Q.evalBool x) x) (!(X.evalBool x)) := by
  cases hX : X.evalBool x with
  | false =>
    simp only [Bool.not_false, powBit_false, powBit_true, one_mul, mul_one]
    rw [Finset.sum_comm]
    have hinner : ∀ y1 : Bool,
        (∑ y0 : Bool, negOneBit (y0 && Q.evalBool x) * negOneBit (y0 && y1) *
          negOneBit (y1 && Q'.evalBool x) * ψ y1 x) =
        if y1 = Q.evalBool x then 2 * negOneBit (y1 && Q'.evalBool x) * ψ y1 x else 0 := by
      intro y1
      rw [Fintype.sum_bool]
      cases y1 <;> cases Q.evalBool x <;> cases Q'.evalBool x <;> simp <;> ring
    simp_rw [hinner]
    cases Q.evalBool x <;> simp
  | true =>
    simp only [Bool.not_true, powBit_true, powBit_false, mul_one]
    have hinner : ∀ y0 : Bool,
        (∑ y1 : Bool, φ y0 x * negOneBit (y0 && Q.evalBool x) * negOneBit (y0 && y1) *
          negOneBit (y1 && Q'.evalBool x)) =
        if y0 = Q'.evalBool x then 2 * negOneBit (y0 && Q.evalBool x) * φ y0 x else 0 := by
      intro y0
      rw [Fintype.sum_bool]
      cases y0 <;> cases Q'.evalBool x <;> cases Q.evalBool x <;> simp <;> ring
    simp_rw [hinner]
    cases Q'.evalBool x <;> cases Q.evalBool x <;> simp

/-- Rule `[Case]` (Figure 1, `main.tex:533-535`):
eliminating $y_0, y_1$ from $\alpha y_0 X(\mathbf{x}) + \frac12 y_0 Q(\mathbf{x}) +
\frac12 y_0 y_1 + \frac12 y_1 Q'(\mathbf{x}) + \beta y_1 (1 - X(\mathbf{x})) + R(\mathbf{x})$. -/
theorem pps_rule_case {m n k : ℕ} (lam : ℂ) (α β : ℝ)
    (inSig : Fin m → Fin k) (outSig : Fin n → Fin k)
    (X Q Q' : BoolPoly k) (R : BitString k → ℝ) :
    (ScaledPurePathSum.mk lam (PurePathSum.ofSemiBoolean
      (inSig := shift2 ∘ inSig) (outSig := shift2 ∘ outSig)
      (φ := fun a ↦
        let y0 := a 0
        let y1 := a 1
        let x : BitString k := fun i ↦ a i.succ.succ
        α * bitToReal y0 * bitToReal (X.evalBool x) +
        (1 / 2 : ℝ) * bitToReal y0 * bitToReal (Q.evalBool x) +
        (1 / 2 : ℝ) * bitToReal y0 * bitToReal y1 +
        (1 / 2 : ℝ) * bitToReal y1 * bitToReal (Q'.evalBool x) +
        β * bitToReal y1 * (1 - bitToReal (X.evalBool x)) + R x))).eval =
    (ScaledPurePathSum.mk (2 * lam) (PurePathSum.ofSemiBoolean
      (inSig := inSig) (outSig := outSig)
      (φ := fun x ↦
        (1 / 2 : ℝ) * bitToReal (Q.evalBool x) * bitToReal (Q'.evalBool x) +
        α * bitToReal (X.evalBool x) * Q'.evalLiftReal x +
        β * (1 - bitToReal (X.evalBool x)) * Q.evalLiftReal x + R x))).eval := by
  ext out inp
  rw [ScaledPurePathSum.eval_ofSemiBoolean, ScaledPurePathSum.eval_ofSemiBoolean]
  rw [← Equiv.sum_comp (splitHead2Equiv k).symm, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Function.comp_apply, shift2, splitHead2Equiv_symm_zero, splitHead2Equiv_symm_one,
    splitHead2Equiv_symm_succ_succ]
  rw [mul_comm (2 : ℂ) lam, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hbd : (∀ i, x (inSig i) = inp i) ∧ (∀ j, x (outSig j) = out j)
  · simp only [iff_true_intro hbd, ↓reduceIte, Fintype.sum_prod_type, BoolPoly.eval_lift_real]
    have hgen := pps_rule_case_general_pointwise
      (fun y0 _ ↦ phaseExp (α * bitToReal y0))
      (fun y1 _ ↦ phaseExp (β * bitToReal y1)) X Q Q' x
    have hL :
        (∑ y0 : Bool, ∑ y1 : Bool,
          phaseExp (α * bitToReal y0 * bitToReal (X.evalBool x) +
            (1 / 2 : ℝ) * bitToReal y0 * bitToReal (Q.evalBool x) +
            (1 / 2 : ℝ) * bitToReal y0 * bitToReal y1 +
            (1 / 2 : ℝ) * bitToReal y1 * bitToReal (Q'.evalBool x) +
            β * bitToReal y1 * (1 - bitToReal (X.evalBool x)) + R x)) =
        (∑ y0 : Bool, ∑ y1 : Bool,
          powBit (phaseExp (α * bitToReal y0)) (X.evalBool x) *
          negOneBit (y0 && Q.evalBool x) * negOneBit (y0 && y1) *
          negOneBit (y1 && Q'.evalBool x) *
          powBit (phaseExp (β * bitToReal y1)) (!(X.evalBool x))) * phaseExp (R x) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y0 _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y1 _ ↦ ?_
      simp only [phaseExp_add]
      have h1 : phaseExp (α * bitToReal y0 * bitToReal (X.evalBool x)) =
          powBit (phaseExp (α * bitToReal y0)) (X.evalBool x) := by
        cases X.evalBool x <;> simp [phaseExp]
      have h2 : phaseExp ((1 / 2 : ℝ) * bitToReal y0 * bitToReal (Q.evalBool x)) =
          negOneBit (y0 && Q.evalBool x) := by
        rw [mul_assoc, ← bitToReal_and, phaseExp_half_bit]
      have h3 : phaseExp ((1 / 2 : ℝ) * bitToReal y0 * bitToReal y1) = negOneBit (y0 && y1) := by
        rw [mul_assoc, ← bitToReal_and, phaseExp_half_bit]
      have h4 : phaseExp ((1 / 2 : ℝ) * bitToReal y1 * bitToReal (Q'.evalBool x)) =
          negOneBit (y1 && Q'.evalBool x) := by
        rw [mul_assoc, ← bitToReal_and, phaseExp_half_bit]
      have h5 : phaseExp (β * bitToReal y1 * (1 - bitToReal (X.evalBool x))) =
          powBit (phaseExp (β * bitToReal y1)) (!(X.evalBool x)) := by
        cases X.evalBool x <;> simp [phaseExp]
      rw [h1, h2, h3, h4, h5]
    rw [hL, hgen]
    simp only [phaseExp_add]
    have hq : phaseExp ((1 / 2 : ℝ) * bitToReal (Q.evalBool x) * bitToReal (Q'.evalBool x)) =
        negOneBit (Q.evalBool x && Q'.evalBool x) := by
      rw [mul_assoc, ← bitToReal_and, phaseExp_half_bit]
    have hα : phaseExp (α * bitToReal (X.evalBool x) * bitToReal (Q'.evalBool x)) =
        powBit (phaseExp (α * bitToReal (Q'.evalBool x))) (X.evalBool x) := by
      cases X.evalBool x <;> simp [phaseExp]
    have hβ : phaseExp (β * (1 - bitToReal (X.evalBool x)) * bitToReal (Q.evalBool x)) =
        powBit (phaseExp (β * bitToReal (Q.evalBool x))) (!(X.evalBool x)) := by
      cases X.evalBool x <;> simp [phaseExp]
    rw [hq, hα, hβ]
    ring
  · simp [hbd]

/-! ### Section 4 (`def:zh-data`, `main.tex:651-723`): Bijection Between Hypergraph-Like ZH-Diagrams
and Canonical Pure Path-Sum Expressions -/

/-- A canonical pure path-sum expression whose multilinear coefficients lie in `[0, 1)`
(unique representative modulo integer shifts of the phase polynomial). -/
@[ext] structure CanonicalPurePathSum (m n : ℕ) : Type where
  /-- Underlying pure path-sum expression. -/
  toPurePathSum : PurePathSum m n
  /-- Every multilinear coefficient is nonnegative. -/
  coeff_nonneg : ∀ S, 0 ≤ toPurePathSum.phaseCoeff S
  /-- Every multilinear coefficient is strictly less than `1`. -/
  coeff_lt_one : ∀ S, toPurePathSum.phaseCoeff S < 1

/-- Normalize any `PurePathSum` into a `CanonicalPurePathSum` by reducing each coefficient
modulo `1` (`Int.fract`), preserving the linear operator identically. -/
@[expose] noncomputable def PurePathSum.normalize {m n : ℕ} (pps : PurePathSum m n) :
    CanonicalPurePathSum m n where
  toPurePathSum :=
    { numVars := pps.numVars
      inSig := pps.inSig
      outSig := pps.outSig
      phaseCoeff := fun S ↦ Int.fract (pps.phaseCoeff S) }
  coeff_nonneg := fun S ↦ Int.fract_nonneg (pps.phaseCoeff S)
  coeff_lt_one := fun S ↦ Int.fract_lt_one (pps.phaseCoeff S)

/-- Normalization preserves the linear map semantics of a pure path-sum identically. -/
theorem PurePathSum.eval_normalize {m n : ℕ} (pps : PurePathSum m n) :
    pps.normalize.toPurePathSum.eval = pps.eval := by
  ext out inp
  dsimp only [PurePathSum.eval, PurePathSum.normalize, PurePathSum.phaseEval]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs
  · simp only [phaseExp, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun S _ ↦ ?_
    change phaseExp (Int.fract (pps.phaseCoeff S) * monomialReal S x) =
      phaseExp (pps.phaseCoeff S * monomialReal S x)
    cases h : monomialBool S x with
    | false => simp [monomialReal_eq_bitToReal, h, phaseExp]
    | true => simp [monomialReal_eq_bitToReal, h, phaseExp_fract]
  · rfl

end Papers.arxiv_2003_13564
