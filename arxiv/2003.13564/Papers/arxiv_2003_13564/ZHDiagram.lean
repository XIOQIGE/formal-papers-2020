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
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# ZH-Calculus Diagrams, Rewrite Rules, Graphical Fourier Transform, and Parallel Edges

This module formalizes Section 2 (`s:ZH-dfn`), Appendix A (`fig:ZH-rules`), Proposition 2.1
(`prop:fourier-transform`), and Lemma 2.5 (`lem:sv`) of Lemonnier, van de Wetering, and Kissinger,
*"Hypergraph Simplification: Linking the Path-sum Approach to the ZH-calculus"*
(`arXiv:2003.13564`, EPTCS 340.10).

## Main definitions

* `Papers.arxiv_2003_13564.zSpiderMatrix`, `Papers.arxiv_2003_13564.hBoxMatrix`,
  `Papers.arxiv_2003_13564.xSpiderMatrix`, `Papers.arxiv_2003_13564.expHBoxMatrix`,
  `Papers.arxiv_2003_13564.phaseZSpiderMatrix`, `Papers.arxiv_2003_13564.phaseXSpiderMatrix`,
  `Papers.arxiv_2003_13564.disconnectBoxMatrix`:
  exact complex matrix semantics of the ZH-calculus generators and derived generators (§2).
* `Papers.arxiv_2003_13564.ZHNode`, `Papers.arxiv_2003_13564.ZHDiagram`,
  `Papers.arxiv_2003_13564.ZHDiagram.eval`:
  open wire-network representation of arbitrary ZH-diagrams and their tensor-contraction
  linear-map semantics in `Matrix (BitString n) (BitString m) ℂ`.

## Main results

* Soundness of all 11 standard ZH-calculus rules of Figure 2 (`fig:ZH-rules`):
  `(ZS1)`, `(ZS2)`, `(HS1)`, `(HS2)`, `(BA1)`, `(BA2)`, `(M)`, `(U)`, `(I)`, `(A)`, `(O)`,
  plus the derived definitions `(XS)` and `(N)`.
* `Papers.arxiv_2003_13564.prop_fourier_transform_exp`,
  `Papers.arxiv_2003_13564.prop_fourier_transform_complex`:
  the graphical Fourier-transform rule (Proposition 2.1, `prop:fourier-transform`, [KWK19])
  together with the explicit `n = 2` and `n = 3` specializations.
* `Papers.arxiv_2003_13564.lem_sv`:
  reduction of multiple parallel edges between a Z-spider and an H-box (Lemma 2.5, `lem:sv`).
-/

public section

namespace Papers.arxiv_2003_13564

open Cslib Finset BigOperators Matrix

/-! ### Helper Bit/Phase Algebra -/

/-- Complex phase `(-1 : ℂ)` raised to a Boolean bit (`false ↦ 1`, `true ↦ -1`). -/
@[expose] def negOneBit (b : Bool) : ℂ :=
  if b then -1 else 1

@[simp] theorem negOneBit_false : negOneBit false = 1 := rfl
@[simp] theorem negOneBit_true : negOneBit true = -1 := rfl

theorem negOneBit_xor (a b : Bool) :
    negOneBit (Bool.xor a b) = negOneBit a * negOneBit b := by
  cases a <;> cases b <;> norm_num [negOneBit]

theorem negOneBit_and_mul_self (a : Bool) :
    negOneBit a * negOneBit a = 1 := by
  cases a <;> norm_num [negOneBit]

theorem sum_negOneBit_and (a : Bool) :
    (∑ b : Bool, negOneBit (a && b)) = if a = false then 2 else 0 := by
  cases a <;> norm_num [negOneBit]

theorem prod_negOneBit_fin {n : ℕ} (x : BitString n) :
    (∏ i : Fin n, negOneBit (x i)) = negOneBit (BoolPoly.boolXorFin x) := by
  induction n with
  | zero => simp [BoolPoly.boolXorFin_zero]
  | succ n ih =>
    rw [Fin.prod_univ_succ, ih, BoolPoly.boolXorFin_succ, negOneBit_xor]

theorem prod_negOneBit_and_fin {n : ℕ} (x : BitString n) (b : Bool) :
    (∏ i : Fin n, negOneBit (x i && b)) = negOneBit (BoolPoly.boolXorFin x && b) := by
  cases b with
  | false => simp [negOneBit]
  | true =>
    simp only [Bool.and_true]
    exact prod_negOneBit_fin x

/-- Complex power `a` raised to a Boolean bit (`false ↦ 1`, `true ↦ a`), valid even for `a = 0`. -/
@[expose] def powBit (a : ℂ) (b : Bool) : ℂ :=
  if b then a else 1

@[simp] theorem powBit_false (a : ℂ) : powBit a false = 1 := rfl
@[simp] theorem powBit_true (a : ℂ) : powBit a true = a := rfl

theorem powBit_decide (a : ℂ) (P : Prop) [Decidable P] :
    powBit a (decide P) = if P then a else 1 := by
  by_cases h : P <;> simp [h]

theorem powBit_mul (a b : ℂ) (x : Bool) :
    powBit (a * b) x = powBit a x * powBit b x := by
  cases x <;> simp

theorem powBit_zpow (a : ℂ) (k : ℤ) (x : Bool) :
    powBit (a ^ k) x = a ^ (k * bitToInt x) := by
  cases x <;> simp

theorem powBit_exp (α : ℝ) (x : Bool) :
    powBit (Complex.exp (Complex.I * α)) x = Complex.exp (Complex.I * (α * bitToReal x)) := by
  cases x <;> simp

theorem zpow_finset_sum {ι : Type*} {a : ℂ} (ha : a ≠ 0)
    (s : Finset ι) (f : ι → ℤ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add₀ ha, ih]

theorem exp_two_pi_i_int (n : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (n : ℂ)) = 1 := by
  have h : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
    ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I n

theorem exp_pi_i_bit (b : Bool) :
    Complex.exp (Complex.I * (Real.pi * bitToReal b)) = negOneBit b := by
  cases b with
  | false => simp
  | true =>
    simp only [bitToReal_true, negOneBit_true]
    have h : Complex.I * ((Real.pi : ℂ) * (1 : ℂ)) = Real.pi * Complex.I := by ring
    push_cast
    rw [h]
    exact Complex.exp_pi_mul_I

/-! ### Section 2: Matrix Semantics of ZH-Calculus Generators -/

/-- Matrix of the Z-spider $Z_m^n = \ket{0\dots 0}\bra{0\dots 0} + \ket{1\dots 1}\bra{1\dots 1}$
(`main.tex:302`). -/
@[expose] def zSpiderMatrix (m n : ℕ) : Matrix (BitString n) (BitString m) ℂ :=
  fun y x ↦
    (if (∀ i : Fin m, x i = false) ∧ (∀ j : Fin n, y j = false) then 1 else 0) +
      (if (∀ i : Fin m, x i = true) ∧ (∀ j : Fin n, y j = true) then 1 else 0)

/-- Matrix of the $a$-labelled H-box $H_m^n(a) = \sum a^{i_1\cdots i_m j_1\cdots j_n}\ket{j}\bra{i}$
(`main.tex:303-305`). -/
@[expose] def hBoxMatrix (m n : ℕ) (a : ℂ) : Matrix (BitString n) (BitString m) ℂ :=
  fun y x ↦ if (∀ i : Fin m, x i = true) ∧ (∀ j : Fin n, y j = true) then a else 1

/-- Matrix of the derived grey X-spider $X_m^n$ (`main.tex:333`, Eq. `(XS)`). -/
@[expose] def xSpiderMatrix (m n : ℕ) : Matrix (BitString n) (BitString m) ℂ :=
  fun y x ↦
    if Bool.xor (BoolPoly.boolXorFin x) (BoolPoly.boolXorFin y) = false then 1 else 0

/-- Matrix of the NOT gate, directly matching `Cslib.Quantum.Gate.not` (`main.tex:338`, `(N)`). -/
noncomputable abbrev notMatrix : Matrix (BitString 1) (BitString 1) ℂ :=
  (Cslib.Quantum.Gate.not : Matrix (BitString 1) (BitString 1) ℂ)

/-- Exponentiated H-box with real phase $\alpha$: $H_m^n(e^{i\alpha})$ (`main.tex:372`). -/
@[expose] noncomputable def expHBoxMatrix (m n : ℕ) (α : ℝ) :
    Matrix (BitString n) (BitString m) ℂ :=
  hBoxMatrix m n (Complex.exp (Complex.I * α))

/-- Phase Z-spider $Z_m^n(\alpha) = \ket{0^n}\bra{0^m} + e^{i\alpha}\ket{1^n}\bra{1^m}$
(`main.tex:372`, `eq:phase-spider-dfn`). -/
@[expose] noncomputable def phaseZSpiderMatrix (m n : ℕ) (α : ℝ) :
    Matrix (BitString n) (BitString m) ℂ :=
  fun y x ↦
    (if (∀ i : Fin m, x i = false) ∧ (∀ j : Fin n, y j = false) then 1 else 0) +
      (if (∀ i : Fin m, x i = true) ∧ (∀ j : Fin n, y j = true) then
        Complex.exp (Complex.I * α) else 0)

/-- Phase X-spider $X_m^n(\alpha)$ (`main.tex:372`, `eq:phase-spider-dfn`). -/
@[expose] noncomputable def phaseXSpiderMatrix (m n : ℕ) (α : ℝ) :
    Matrix (BitString n) (BitString m) ℂ :=
  fun y x ↦
    (1 / 2 : ℂ) * ∑ b : Bool,
      powBit (Complex.exp (Complex.I * α)) b *
        (∏ i : Fin m, negOneBit (x i && b)) * (∏ j : Fin n, negOneBit (y j && b))

/-- Disconnect box from [KWK19] (`main.tex:376`, `eq:disconnect-box`):
identity wire when `b = true`, and $\ket{1}(\bra{0}+\bra{1})$ (disconnecting a Z-spider from an
H-box leg) when `b = false`. -/
@[expose] def disconnectBoxMatrix (b : Bool) : Matrix (BitString 1) (BitString 1) ℂ :=
  fun y x ↦ if b then (if y 0 = x 0 then 1 else 0) else (if y 0 = true then 1 else 0)

theorem disconnectBoxMatrix_false (y x : BitString 1) :
    disconnectBoxMatrix false y x = if y 0 = true then 1 else 0 := rfl

theorem disconnectBoxMatrix_true (y x : BitString 1) :
    disconnectBoxMatrix true y x = if y 0 = x 0 then 1 else 0 := rfl

/-- The 1-to-1 unlabeled H-box $H_1^1(-1)$ is $\sqrt{2}$ times the canonical Hadamard gate
`Cslib.Quantum.Gate.hadamard` (`main.tex:305`). -/
theorem hBoxMatrix_neg_one_eq_sqrt_two_smul_hadamard :
    hBoxMatrix 1 1 (-1) =
      ((Real.sqrt 2 : ℝ) : ℂ) •
        (Cslib.Quantum.Gate.hadamard : Matrix (BitString 1) (BitString 1) ℂ) := by
  ext y x
  simp only [hBoxMatrix, Matrix.smul_apply, smul_eq_mul, Cslib.Quantum.Gate.hadamard_apply,
    Fin.forall_fin_one]
  cases hx : x 0 <;> cases hy : y 0 <;> simp

/-- Equation `(XS)` (`main.tex:333`): the grey spider equals a white spider surrounded by
unlabeled H-boxes with scalar `1 / 2`. -/
theorem xSpiderMatrix_eq_def (m n : ℕ) (y : BitString n) (x : BitString m) :
    xSpiderMatrix m n y x =
      (1 / 2 : ℂ) * ∑ b : Bool,
        (∏ i : Fin m, negOneBit (x i && b)) * (∏ j : Fin n, negOneBit (y j && b)) := by
  simp_rw [prod_negOneBit_and_fin]
  have hsum :
      (∑ b : Bool,
          negOneBit (BoolPoly.boolXorFin x && b) * negOneBit (BoolPoly.boolXorFin y && b)) =
        if Bool.xor (BoolPoly.boolXorFin x) (BoolPoly.boolXorFin y) = false then 2 else 0 := by
    cases BoolPoly.boolXorFin x <;> cases BoolPoly.boolXorFin y <;> norm_num [negOneBit]
  rw [hsum, xSpiderMatrix]
  split_ifs <;> norm_num

/-- Equation `(N)` (`main.tex:338`): the NOT gate equals `1/2` times an unlabeled H-box,
a phase-$\pi$ Z-spider, and an unlabeled H-box. -/
theorem notMatrix_eq_def (y x : BitString 1) :
    notMatrix y x =
      (1 / 2 : ℂ) * ∑ b : Bool,
        negOneBit b * negOneBit (x 0 && b) * negOneBit (y 0 && b) := by
  change (Cslib.Quantum.Gate.not : Matrix (BitString 1) (BitString 1) ℂ) y x = _
  rw [Cslib.Quantum.Gate.not_apply]
  have hEq : (y = fun _ ↦ !x 0) ↔ y 0 = !x 0 := by
    constructor
    · intro h; rw [h]
    · intro h; funext i; fin_cases i; exact h
  simp_rw [hEq]
  cases hx : x 0 <;> cases hy : y 0 <;> norm_num [negOneBit]

/-- A 0-ary Z-spider evaluates to the scalar `2` (`main.tex:725`). -/
theorem zSpiderMatrix_zero_zero (y x : BitString 0) :
    zSpiderMatrix 0 0 y x = 2 := by
  simp [zSpiderMatrix]
  norm_num

/-- Rule `(ZS2)`: the 1-to-1 Z-spider is the identity matrix. -/
theorem zSpiderMatrix_one_one :
    zSpiderMatrix 1 1 = (1 : Matrix (BitString 1) (BitString 1) ℂ) := by
  ext y x
  simp only [zSpiderMatrix, Matrix.one_apply, Fin.forall_fin_one]
  have hEq : (y = x) ↔ y 0 = x 0 := by
    constructor
    · intro h; rw [h]
    · intro h; funext i; fin_cases i; exact h
  simp_rw [hEq]
  cases hx : x 0 <;> cases hy : y 0 <;> simp

/-- Rule `(HS2)`: two unlabeled H-boxes in series equal `2` times the identity matrix. -/
theorem hBoxMatrix_neg_one_mul_self :
    hBoxMatrix 1 1 (-1) * hBoxMatrix 1 1 (-1) =
      (2 : ℂ) • (1 : Matrix (BitString 1) (BitString 1) ℂ) := by
  rw [hBoxMatrix_neg_one_eq_sqrt_two_smul_hadamard, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hmul :
      (Cslib.Quantum.Gate.hadamard : Matrix (BitString 1) (BitString 1) ℂ) *
        (Cslib.Quantum.Gate.hadamard : Matrix (BitString 1) (BitString 1) ℂ) = 1 :=
    congrArg Subtype.val Cslib.Quantum.Gate.hadamard_mul_self
  rw [hmul, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  simp

/-! ### Open Wire-Network Model of General ZH-Diagrams -/

/-- A node inside a ZH-diagram with `w` wires: a Z-spider, an $a$-labelled H-box,
a derived grey X-spider, or a derived NOT gate (`main.tex:300-341`). -/
inductive ZHNode (w : ℕ) : Type
  | zSpider (legs : List (Fin w)) : ZHNode w
  | hBox (label : ℂ) (legs : List (Fin w)) : ZHNode w
  | xSpider (legs : List (Fin w)) : ZHNode w
  | notGate (src dst : Fin w) : ZHNode w

namespace ZHNode

/-- List of wires incident to a ZH node. -/
@[expose] def wires {w : ℕ} : ZHNode w → List (Fin w)
  | zSpider legs => legs
  | hBox _ legs => legs
  | xSpider legs => legs
  | notGate src dst => [src, dst]

/-- Tensor weight contributed by a single node under wire bit assignment `assign`. -/
@[expose] def weight {w : ℕ} (v : ZHNode w) (assign : BitString w) : ℂ :=
  match v with
  | zSpider legs =>
      (if ∀ u ∈ legs, assign u = false then 1 else 0) +
        (if ∀ u ∈ legs, assign u = true then 1 else 0)
  | hBox a legs =>
      if ∀ u ∈ legs, assign u = true then a else 1
  | xSpider legs =>
      if legs.foldl (fun acc u ↦ Bool.xor acc (assign u)) false = false then 1 else 0
  | notGate src dst =>
      if assign src ≠ assign dst then 1 else 0

/-- Map a node along a wire-reindexing map `f : Fin w → Fin w'`. -/
@[expose] def mapWires {w w' : ℕ} (f : Fin w → Fin w') : ZHNode w → ZHNode w'
  | zSpider legs => zSpider (legs.map f)
  | hBox a legs => hBox a (legs.map f)
  | xSpider legs => xSpider (legs.map f)
  | notGate src dst => notGate (f src) (f dst)

theorem wires_zSpider {w : ℕ} (legs : List (Fin w)) : (zSpider legs).wires = legs := rfl

theorem wires_hBox {w : ℕ} (a : ℂ) (legs : List (Fin w)) : (hBox a legs).wires = legs := rfl

theorem wires_xSpider {w : ℕ} (legs : List (Fin w)) : (xSpider legs).wires = legs := rfl

theorem wires_notGate {w : ℕ} (src dst : Fin w) : (notGate src dst).wires = [src, dst] := rfl

theorem weight_zSpider {w : ℕ} (legs : List (Fin w)) (assign : BitString w) :
    (zSpider legs).weight assign =
      (if ∀ u ∈ legs, assign u = false then 1 else 0) +
        (if ∀ u ∈ legs, assign u = true then 1 else 0) := rfl

theorem weight_hBox {w : ℕ} (a : ℂ) (legs : List (Fin w)) (assign : BitString w) :
    (hBox a legs).weight assign = if ∀ u ∈ legs, assign u = true then a else 1 := rfl

theorem weight_xSpider {w : ℕ} (legs : List (Fin w)) (assign : BitString w) :
    (xSpider legs).weight assign =
      if legs.foldl (fun acc u ↦ Bool.xor acc (assign u)) false = false then 1 else 0 := rfl

theorem weight_notGate {w : ℕ} (src dst : Fin w) (assign : BitString w) :
    (notGate src dst).weight assign = if assign src ≠ assign dst then 1 else 0 := rfl

theorem mapWires_zSpider {w w' : ℕ} (f : Fin w → Fin w') (legs : List (Fin w)) :
    (zSpider legs).mapWires f = zSpider (legs.map f) := rfl

theorem mapWires_hBox {w w' : ℕ} (f : Fin w → Fin w') (a : ℂ) (legs : List (Fin w)) :
    (hBox a legs).mapWires f = hBox a (legs.map f) := rfl

theorem mapWires_xSpider {w w' : ℕ} (f : Fin w → Fin w') (legs : List (Fin w)) :
    (xSpider legs).mapWires f = xSpider (legs.map f) := rfl

theorem mapWires_notGate {w w' : ℕ} (f : Fin w → Fin w') (src dst : Fin w) :
    (notGate src dst).mapWires f = notGate (f src) (f dst) := rfl

theorem wires_mapWires {w w' : ℕ} (f : Fin w → Fin w') (v : ZHNode w) :
    (v.mapWires f).wires = v.wires.map f := by
  cases v <;> rfl

private theorem foldl_xor_map {w w' : ℕ} (f : Fin w → Fin w') (assign : BitString w')
    (l : List (Fin w)) (init : Bool) :
    (l.map f).foldl (fun acc u ↦ Bool.xor acc (assign u)) init =
      l.foldl (fun acc u ↦ Bool.xor acc (assign (f u))) init := by
  induction l generalizing init with
  | nil => rfl
  | cons a t ih => simp [ih]

theorem weight_mapWires {w w' : ℕ} (f : Fin w → Fin w') (v : ZHNode w) (assign : BitString w') :
    (v.mapWires f).weight assign = v.weight (assign ∘ f) := by
  cases v with
  | zSpider legs => simp [mapWires, weight]
  | hBox a legs => simp [mapWires, weight]
  | xSpider legs => simp [mapWires, weight, foldl_xor_map, Function.comp]
  | notGate src dst => simp [mapWires, weight]

end ZHNode

/-- A general open ZH-diagram with `m` inputs and `n` outputs (`main.tex` §2).
It consists of `numWires` Boolean wires, input/output boundary attachments `inWire`/`outWire`,
and a finite list of ZH nodes (`zSpider`, `hBox`, `xSpider`, `notGate`). -/
@[ext] structure ZHDiagram (m n : ℕ) : Type where
  /-- Number of wires in the diagram. -/
  numWires : ℕ
  /-- Wire attached to each input port. -/
  inWire : Fin m → Fin numWires
  /-- Wire attached to each output port. -/
  outWire : Fin n → Fin numWires
  /-- Nodes (Z-spiders, H-boxes, X-spiders, NOT gates) of the diagram. -/
  nodes : List (ZHNode numWires)

namespace ZHDiagram

/-- Tensor-contraction linear-map semantics `⟦D⟧ ∈ Matrix (BitString n) (BitString m) ℂ`
of an open ZH-diagram `D`. -/
@[expose] def eval {m n : ℕ} (D : ZHDiagram m n) : Matrix (BitString n) (BitString m) ℂ :=
  fun y x ↦
    ∑ assign : BitString D.numWires,
      if (∀ i : Fin m, assign (D.inWire i) = x i) ∧
         (∀ j : Fin n, assign (D.outWire j) = y j)
      then (D.nodes.map fun v ↦ v.weight assign).prod
      else 0

theorem eval_apply {m n : ℕ} (D : ZHDiagram m n) (y : BitString n) (x : BitString m) :
    D.eval y x =
      ∑ assign : BitString D.numWires,
        if (∀ i : Fin m, assign (D.inWire i) = x i) ∧
           (∀ j : Fin n, assign (D.outWire j) = y j)
        then (D.nodes.map fun v ↦ v.weight assign).prod
        else 0 := rfl

/-- Single-generator Z-spider diagram $Z_m^n$. -/
@[expose] def zSpiderDiag (m n : ℕ) : ZHDiagram m n where
  numWires := m + n
  inWire := Fin.castAdd n
  outWire := Fin.natAdd m
  nodes := [.zSpider (List.finRange (m + n))]

/-- Single-generator H-box diagram $H_m^n(a)$. -/
@[expose] def hBoxDiag (m n : ℕ) (a : ℂ) : ZHDiagram m n where
  numWires := m + n
  inWire := Fin.castAdd n
  outWire := Fin.natAdd m
  nodes := [.hBox a (List.finRange (m + n))]

/-- Single-generator X-spider diagram $X_m^n$. -/
@[expose] def xSpiderDiag (m n : ℕ) : ZHDiagram m n where
  numWires := m + n
  inWire := Fin.castAdd n
  outWire := Fin.natAdd m
  nodes := [.xSpider (List.finRange (m + n))]

/-- Single-generator NOT-gate diagram. -/
@[expose] def notDiag : ZHDiagram 1 1 where
  numWires := 2
  inWire := fun _ ↦ 0
  outWire := fun _ ↦ 1
  nodes := [.notGate 0 1]

/-- Single identity wire diagram. -/
@[expose] def idWireDiag : ZHDiagram 1 1 where
  numWires := 1
  inWire := fun _ ↦ 0
  outWire := fun _ ↦ 0
  nodes := []

/-- Sequential composition `D₂ ∘ D₁` obtained by gluing `D₁.outWire` to `D₂.inWire` with
identity Z-spiders (`main.tex:306`). -/
@[expose] def comp {m k n : ℕ} (D₁ : ZHDiagram m k) (D₂ : ZHDiagram k n) : ZHDiagram m n where
  numWires := D₁.numWires + D₂.numWires
  inWire := fun i ↦ Fin.castAdd D₂.numWires (D₁.inWire i)
  outWire := fun j ↦ Fin.natAdd D₁.numWires (D₂.outWire j)
  nodes :=
    (D₁.nodes.map (ZHNode.mapWires (Fin.castAdd D₂.numWires))) ++
    (D₂.nodes.map (ZHNode.mapWires (Fin.natAdd D₁.numWires))) ++
    (List.finRange k).map fun r ↦
      ZHNode.zSpider [Fin.castAdd D₂.numWires (D₁.outWire r),
        Fin.natAdd D₁.numWires (D₂.inWire r)]

/-- Tensor product (parallel stacking) `D₁ ⊗ D₂` (`main.tex:306`). -/
@[expose] def tens {m₁ n₁ m₂ n₂ : ℕ} (D₁ : ZHDiagram m₁ n₁) (D₂ : ZHDiagram m₂ n₂) :
    ZHDiagram (m₁ + m₂) (n₁ + n₂) where
  numWires := D₁.numWires + D₂.numWires
  inWire := Fin.addCases (fun i ↦ Fin.castAdd D₂.numWires (D₁.inWire i))
    (fun i ↦ Fin.natAdd D₁.numWires (D₂.inWire i))
  outWire := Fin.addCases (fun j ↦ Fin.castAdd D₂.numWires (D₁.outWire j))
    (fun j ↦ Fin.natAdd D₁.numWires (D₂.outWire j))
  nodes :=
    (D₁.nodes.map (ZHNode.mapWires (Fin.castAdd D₂.numWires))) ++
    (D₂.nodes.map (ZHNode.mapWires (Fin.natAdd D₁.numWires)))

private theorem prod_zSpider_pair_eq {w : ℕ} (l : List (Fin w × Fin w)) (a : BitString w) :
    ((l.map fun p ↦ ZHNode.zSpider [p.1, p.2]).map fun v ↦ v.weight a).prod =
      if ∀ p ∈ l, a p.1 = a p.2 then 1 else 0 := by
  induction l with
  | nil => simp
  | cons p t ih =>
    simp only [List.map_cons, List.prod_cons, ih, List.mem_cons, forall_eq_or_imp]
    have hp : (ZHNode.zSpider [p.1, p.2]).weight a = if a p.1 = a p.2 then 1 else 0 := by
      simp only [ZHNode.weight, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq]
      cases a p.1 <;> cases a p.2 <;> simp
    rw [hp]
    by_cases h1 : a p.1 = a p.2
    · simp [h1]
    · simp [h1]

/-- Sequential composition of ZH-diagrams evaluates to matrix multiplication (`main.tex:306`). -/
theorem eval_comp {m k n : ℕ} (D₁ : ZHDiagram m k) (D₂ : ZHDiagram k n) :
    (D₁.comp D₂).eval = D₂.eval * D₁.eval := by
  classical
  ext y x
  rw [Matrix.mul_apply]
  dsimp only [eval, comp]
  let heqEquiv : BitString (D₁.numWires + D₂.numWires) ≃
      BitString D₁.numWires × BitString D₂.numWires :=
    (Equiv.arrowCongr finSumFinEquiv (Equiv.refl Bool)).symm.trans
      (Equiv.sumArrowEquivProdArrow _ _ _)
  rw [← Equiv.sum_comp heqEquiv.symm, Fintype.sum_prod_type]
  simp only [List.map_append, List.prod_append, List.map_map]
  have hcomp_apply : ∀ (p : BitString D₁.numWires × BitString D₂.numWires),
      (heqEquiv.symm p ∘ Fin.castAdd D₂.numWires = p.1) ∧
      (heqEquiv.symm p ∘ Fin.natAdd D₁.numWires = p.2) := by
    intro ⟨a₁, a₂⟩
    constructor <;> funext u <;> simp [heqEquiv]
  have hprod_eq : ∀ (a₁ : BitString D₁.numWires) (a₂ : BitString D₂.numWires),
      ((D₁.nodes.map ((fun v : ZHNode _ ↦ v.weight (heqEquiv.symm (a₁, a₂))) ∘
        ZHNode.mapWires (Fin.castAdd D₂.numWires))).prod) =
      (D₁.nodes.map fun v ↦ v.weight a₁).prod := by
    intro a₁ a₂
    congr 1
    refine List.map_congr_left fun v _ ↦ ?_
    simp only [Function.comp_apply, ZHNode.weight_mapWires, (hcomp_apply (a₁, a₂)).1]
  have hprod_eq₂ : ∀ (a₁ : BitString D₁.numWires) (a₂ : BitString D₂.numWires),
      ((D₂.nodes.map ((fun v : ZHNode _ ↦ v.weight (heqEquiv.symm (a₁, a₂))) ∘
        ZHNode.mapWires (Fin.natAdd D₁.numWires))).prod) =
      (D₂.nodes.map fun v ↦ v.weight a₂).prod := by
    intro a₁ a₂
    congr 1
    refine List.map_congr_left fun v _ ↦ ?_
    simp only [Function.comp_apply, ZHNode.weight_mapWires, (hcomp_apply (a₁, a₂)).2]
  have hglue : ∀ (a₁ : BitString D₁.numWires) (a₂ : BitString D₂.numWires),
      (((List.finRange k).map ((fun v : ZHNode _ ↦ v.weight (heqEquiv.symm (a₁, a₂))) ∘
        fun r ↦ ZHNode.zSpider [Fin.castAdd D₂.numWires (D₁.outWire r),
          Fin.natAdd D₁.numWires (D₂.inWire r)])).prod) =
      if ∀ r : Fin k, a₁ (D₁.outWire r) = a₂ (D₂.inWire r) then 1 else 0 := by
    intro a₁ a₂
    have h1 := prod_zSpider_pair_eq
      ((List.finRange k).map fun r ↦
        (Fin.castAdd D₂.numWires (D₁.outWire r), Fin.natAdd D₁.numWires (D₂.inWire r)))
      (heqEquiv.symm (a₁, a₂))
    simp only [List.map_map] at h1
    have hLHS :
        (((List.finRange k).map ((fun v : ZHNode _ ↦ v.weight (heqEquiv.symm (a₁, a₂))) ∘
          fun r ↦ ZHNode.zSpider [Fin.castAdd D₂.numWires (D₁.outWire r),
            Fin.natAdd D₁.numWires (D₂.inWire r)])).prod) =
        (((List.finRange k).map
          ((fun v : ZHNode _ ↦ v.weight (heqEquiv.symm (a₁, a₂))) ∘
            (fun p : Fin _ × Fin _ ↦ ZHNode.zSpider [p.1, p.2]) ∘
            fun r ↦ (Fin.castAdd D₂.numWires (D₁.outWire r),
              Fin.natAdd D₁.numWires (D₂.inWire r)))).prod) := rfl
    rw [hLHS, h1]
    have hc1 := congrFun (hcomp_apply (a₁, a₂)).1
    have hc2 := congrFun (hcomp_apply (a₁, a₂)).2
    have hiff :
        (∀ p ∈ (List.finRange k).map (fun r ↦
          (Fin.castAdd D₂.numWires (D₁.outWire r), Fin.natAdd D₁.numWires (D₂.inWire r))),
          heqEquiv.symm (a₁, a₂) p.1 = heqEquiv.symm (a₁, a₂) p.2) ↔
        ∀ r : Fin k, a₁ (D₁.outWire r) = a₂ (D₂.inWire r) := by
      simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index,
        forall_apply_eq_imp_iff]
      refine forall_congr' fun r ↦ ?_
      change (heqEquiv.symm (a₁, a₂) ∘ Fin.castAdd D₂.numWires) (D₁.outWire r) =
        (heqEquiv.symm (a₁, a₂) ∘ Fin.natAdd D₁.numWires) (D₂.inWire r) ↔ _
      rw [hc1, hc2]
    rw [if_congr hiff rfl rfl]
  have hRHS :
      (∑ z : BitString k,
        (∑ a₂ : BitString D₂.numWires,
          if (∀ r, a₂ (D₂.inWire r) = z r) ∧ (∀ j, a₂ (D₂.outWire j) = y j)
          then (D₂.nodes.map fun v ↦ v.weight a₂).prod else 0) *
        (∑ a₁ : BitString D₁.numWires,
          if (∀ i, a₁ (D₁.inWire i) = x i) ∧ (∀ r, a₁ (D₁.outWire r) = z r)
          then (D₁.nodes.map fun v ↦ v.weight a₁).prod else 0)) =
        ∑ a₁ : BitString D₁.numWires, ∑ a₂ : BitString D₂.numWires,
          if (∀ i, a₁ (D₁.inWire i) = x i) ∧ (∀ j, a₂ (D₂.outWire j) = y j) ∧
              (∀ r, a₁ (D₁.outWire r) = a₂ (D₂.inWire r))
          then (D₁.nodes.map fun v ↦ v.weight a₁).prod * (D₂.nodes.map fun v ↦ v.weight a₂).prod
          else 0 := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
    have hterm : ∀ z : BitString k,
        (if (∀ r, a₂ (D₂.inWire r) = z r) ∧ (∀ j, a₂ (D₂.outWire j) = y j)
          then (D₂.nodes.map fun v ↦ v.weight a₂).prod else 0) *
        (if (∀ i, a₁ (D₁.inWire i) = x i) ∧ (∀ r, a₁ (D₁.outWire r) = z r)
          then (D₁.nodes.map fun v ↦ v.weight a₁).prod else 0) =
        if z = fun r ↦ a₁ (D₁.outWire r) then
          if (∀ i, a₁ (D₁.inWire i) = x i) ∧ (∀ j, a₂ (D₂.outWire j) = y j) ∧
              (∀ r, a₁ (D₁.outWire r) = a₂ (D₂.inWire r))
          then (D₁.nodes.map fun v ↦ v.weight a₁).prod * (D₂.nodes.map fun v ↦ v.weight a₂).prod
          else 0
        else 0 := by
      intro z
      by_cases hz : z = fun r ↦ a₁ (D₁.outWire r)
      · subst hz
        have h3eq : (∀ r, a₂ (D₂.inWire r) = a₁ (D₁.outWire r)) ↔
            ∀ r, a₁ (D₁.outWire r) = a₂ (D₂.inWire r) := forall_congr' fun _ ↦ eq_comm
        simp_rw [h3eq]
        simp only [implies_true, and_true]
        split_ifs <;> first | (exfalso; tauto) | ring
      · have hne : ¬∀ r, a₁ (D₁.outWire r) = z r := fun h ↦ hz (funext fun r ↦ (h r).symm)
        simp [hz, hne]
    simp_rw [hterm]
    simp
  rw [hRHS]
  refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦ ?_
  have hc1 := congrFun (hcomp_apply (a₁, a₂)).1
  have hc2 := congrFun (hcomp_apply (a₁, a₂)).2
  rw [hprod_eq a₁ a₂, hprod_eq₂ a₁ a₂, hglue a₁ a₂]
  have hin : (∀ i, heqEquiv.symm (a₁, a₂) (Fin.castAdd D₂.numWires (D₁.inWire i)) = x i) ↔
      ∀ i, a₁ (D₁.inWire i) = x i :=
    forall_congr' fun i ↦ by
      change (heqEquiv.symm (a₁, a₂) ∘ Fin.castAdd _) _ = _ ↔ _; rw [hc1]
  have hout : (∀ j, heqEquiv.symm (a₁, a₂) (Fin.natAdd D₁.numWires (D₂.outWire j)) = y j) ↔
      ∀ j, a₂ (D₂.outWire j) = y j :=
    forall_congr' fun j ↦ by
      change (heqEquiv.symm (a₁, a₂) ∘ Fin.natAdd _) _ = _ ↔ _; rw [hc2]
  simp_rw [hin, hout]
  split_ifs <;> simp_all

/-- Tensor product of ZH-diagrams evaluates to the Kronecker product (`main.tex:306`). -/
theorem eval_tens {m₁ n₁ m₂ n₂ : ℕ} (D₁ : ZHDiagram m₁ n₁) (D₂ : ZHDiagram m₂ n₂)
    (y : BitString (n₁ + n₂)) (x : BitString (m₁ + m₂)) :
    (D₁.tens D₂).eval y x =
      D₁.eval (y ∘ Fin.castAdd n₂) (x ∘ Fin.castAdd m₂) *
      D₂.eval (y ∘ Fin.natAdd n₁) (x ∘ Fin.natAdd m₁) := by
  classical
  dsimp only [eval, tens]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  let heqEquiv : BitString (D₁.numWires + D₂.numWires) ≃
      BitString D₁.numWires × BitString D₂.numWires :=
    (Equiv.arrowCongr finSumFinEquiv (Equiv.refl Bool)).symm.trans
      (Equiv.sumArrowEquivProdArrow _ _ _)
  rw [← Equiv.sum_comp heqEquiv.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦ ?_
  have hc1 : heqEquiv.symm (a₁, a₂) ∘ Fin.castAdd D₂.numWires = a₁ := by
    funext u; simp [heqEquiv]
  have hc2 : heqEquiv.symm (a₁, a₂) ∘ Fin.natAdd D₁.numWires = a₂ := by
    funext u; simp [heqEquiv]
  simp only [List.map_append, List.prod_append, List.map_map]
  have hp1 : (D₁.nodes.map ((fun v : ZHNode _ ↦ v.weight (heqEquiv.symm (a₁, a₂))) ∘
      ZHNode.mapWires (Fin.castAdd D₂.numWires))).prod =
      (D₁.nodes.map fun v ↦ v.weight a₁).prod := by
    congr 1; refine List.map_congr_left fun v _ ↦ ?_
    simp [Function.comp_apply, ZHNode.weight_mapWires, hc1]
  have hp2 : (D₂.nodes.map ((fun v : ZHNode _ ↦ v.weight (heqEquiv.symm (a₁, a₂))) ∘
      ZHNode.mapWires (Fin.natAdd D₁.numWires))).prod =
      (D₂.nodes.map fun v ↦ v.weight a₂).prod := by
    congr 1; refine List.map_congr_left fun v _ ↦ ?_
    simp [Function.comp_apply, ZHNode.weight_mapWires, hc2]
  rw [hp1, hp2]
  have hin : (∀ i : Fin (m₁ + m₂), heqEquiv.symm (a₁, a₂)
        (Fin.addCases (fun i ↦ Fin.castAdd D₂.numWires (D₁.inWire i))
          (fun i ↦ Fin.natAdd D₁.numWires (D₂.inWire i)) i) = x i) ↔
      (∀ i : Fin m₁, a₁ (D₁.inWire i) = x (Fin.castAdd m₂ i)) ∧
      (∀ i : Fin m₂, a₂ (D₂.inWire i) = x (Fin.natAdd m₁ i)) := by
    rw [Fin.forall_fin_add]
    simp only [Fin.addCases_left, Fin.addCases_right]
    constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have := h1 i; rw [← congrFun hc1 (D₁.inWire i)]; exact this
    · have := h2 i; rw [← congrFun hc2 (D₂.inWire i)]; exact this
    · have hi := h1 i; rw [← congrFun hc1 (D₁.inWire i)] at hi; exact hi
    · have hi := h2 i; rw [← congrFun hc2 (D₂.inWire i)] at hi; exact hi
  have hout : (∀ j : Fin (n₁ + n₂), heqEquiv.symm (a₁, a₂)
        (Fin.addCases (fun j ↦ Fin.castAdd D₂.numWires (D₁.outWire j))
          (fun j ↦ Fin.natAdd D₁.numWires (D₂.outWire j)) j) = y j) ↔
      (∀ j : Fin n₁, a₁ (D₁.outWire j) = y (Fin.castAdd n₂ j)) ∧
      (∀ j : Fin n₂, a₂ (D₂.outWire j) = y (Fin.natAdd n₁ j)) := by
    rw [Fin.forall_fin_add]
    simp only [Fin.addCases_left, Fin.addCases_right]
    constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
    · have := h1 j; rw [← congrFun hc1 (D₁.outWire j)]; exact this
    · have := h2 j; rw [← congrFun hc2 (D₂.outWire j)]; exact this
    · have hj := h1 j; rw [← congrFun hc1 (D₁.outWire j)] at hj; exact hj
    · have hj := h2 j; rw [← congrFun hc2 (D₂.outWire j)] at hj; exact hj
  simp_rw [hin, hout]
  simp only [Function.comp_apply]
  split_ifs <;> simp_all

/-- Single-generator Z-spider diagram evaluates to `zSpiderMatrix`. -/
theorem eval_zSpiderDiag (m n : ℕ) : (zSpiderDiag m n).eval = zSpiderMatrix m n := by
  classical
  ext y x
  dsimp only [eval, zSpiderDiag, zSpiderMatrix]
  have huniq : ∀ assign : BitString (m + n),
      ((∀ i : Fin m, assign (Fin.castAdd n i) = x i) ∧
       (∀ j : Fin n, assign (Fin.natAdd m j) = y j)) ↔
      assign = Fin.addCases x y := by
    intro assign
    rw [funext_iff, Fin.forall_fin_add]
    simp [Fin.addCases_left, Fin.addCases_right]
  simp_rw [huniq]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, ZHNode.weight, List.mem_finRange, forall_true_left]
  have hfa : ∀ b : Bool, (∀ u : Fin (m + n), Fin.addCases x y u = b) ↔
      (∀ i : Fin m, x i = b) ∧ (∀ j : Fin n, y j = b) := by
    intro b; rw [Fin.forall_fin_add]; simp [Fin.addCases_left, Fin.addCases_right]
  simp_rw [hfa false, hfa true]

/-- Single-generator H-box diagram evaluates to `hBoxMatrix`. -/
theorem eval_hBoxDiag (m n : ℕ) (a : ℂ) : (hBoxDiag m n a).eval = hBoxMatrix m n a := by
  classical
  ext y x
  dsimp only [eval, hBoxDiag, hBoxMatrix]
  have huniq : ∀ assign : BitString (m + n),
      ((∀ i : Fin m, assign (Fin.castAdd n i) = x i) ∧
       (∀ j : Fin n, assign (Fin.natAdd m j) = y j)) ↔
      assign = Fin.addCases x y := by
    intro assign
    rw [funext_iff, Fin.forall_fin_add]
    simp [Fin.addCases_left, Fin.addCases_right]
  simp_rw [huniq]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, ZHNode.weight, List.mem_finRange, forall_true_left]
  have hfa : (∀ u : Fin (m + n), Fin.addCases x y u = true) ↔
      (∀ i : Fin m, x i = true) ∧ (∀ j : Fin n, y j = true) := by
    rw [Fin.forall_fin_add]; simp [Fin.addCases_left, Fin.addCases_right]
  simp_rw [hfa]

/-- Single-generator NOT diagram evaluates to `Cslib.Quantum.Gate.not`. -/
theorem eval_notDiag : notDiag.eval = notMatrix := by
  classical
  ext y x
  dsimp only [eval, notDiag]
  change _ = (Cslib.Quantum.Gate.not : Matrix (BitString 1) (BitString 1) ℂ) y x
  rw [Cslib.Quantum.Gate.not_apply]
  have hEq : (y = fun _ ↦ !x 0) ↔ y 0 = !x 0 := by
    constructor
    · intro h; rw [h]
    · intro h; funext i; fin_cases i; exact h
  simp_rw [hEq]
  have huniq : ∀ assign : BitString 2,
      (assign 0 = x 0 ∧ assign 1 = y 0) ↔ assign = ![x 0, y 0] := by
    intro assign
    rw [funext_iff, Fin.forall_fin_two]
    simp
  simp only [Fin.forall_fin_one]
  simp_rw [huniq]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, ZHNode.weight, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  cases x 0 <;> cases y 0 <;> simp

/-- Single identity wire evaluates to the identity matrix. -/
theorem eval_idWireDiag : idWireDiag.eval = (1 : Matrix (BitString 1) (BitString 1) ℂ) := by
  classical
  ext y x
  dsimp only [eval, idWireDiag]
  rw [Matrix.one_apply]
  have hEq : (y = x) ↔ y 0 = x 0 := by
    constructor
    · intro h; rw [h]
    · intro h; funext i; fin_cases i; exact h
  simp_rw [hEq]
  simp only [Fin.forall_fin_one, List.map_nil, List.prod_nil]
  have hsum : (∑ assign : BitString 1, if assign 0 = x 0 ∧ assign 0 = y 0 then (1 : ℂ) else 0) =
      ∑ b : Bool, if b = x 0 ∧ b = y 0 then (1 : ℂ) else 0 :=
    Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun _ ↦ rfl
  rw [hsum]
  cases x 0 <;> cases y 0 <;> simp

/-! ### Figure 2 (`fig:ZH-rules`): Soundness of All 11 Standard ZH-Calculus Rules -/

private theorem zSpider_fuse_arith {P0 P1 Q0 Q1 : Prop} [Decidable P0] [Decidable P1]
    [Decidable Q0] [Decidable Q1] (h01 : P0 → ¬P1) (h02 : P0 → ¬Q1) (h12 : P1 → ¬Q0) :
    ((if P0 then (1 : ℂ) else 0) + (if P1 then 1 else 0)) *
    ((if Q0 then 1 else 0) + (if Q1 then 1 else 0)) =
    (if P0 ∧ Q0 then 1 else 0) + (if P1 ∧ Q1 then 1 else 0) := by
  by_cases p0 : P0 <;> by_cases p1 : P1 <;> by_cases q0 : Q0 <;> by_cases q1 : Q1 <;> simp_all

/-- Rule `(ZS1)` (Z-spider fusion, `fig:ZH-rules`): two Z-spiders connected by `k ≥ 1` parallel
wires fuse into a single Z-spider. -/
theorem zh_rule_ZS1 {m₁ n₁ m₂ n₂ k : ℕ} (hk : 1 ≤ k) :
    ({ numWires := m₁ + n₁ + m₂ + n₂ + k
       inWire := Fin.addCases (fun i ↦ ⟨i.val, by omega⟩)
         (fun i ↦ ⟨m₁ + n₁ + i.val, by omega⟩)
       outWire := Fin.addCases (fun j ↦ ⟨m₁ + j.val, by omega⟩)
         (fun j ↦ ⟨m₁ + n₁ + m₂ + j.val, by omega⟩)
       nodes := [
         .zSpider ((List.finRange m₁).map (fun i ↦ ⟨i.val, by omega⟩) ++
                   (List.finRange n₁).map (fun j ↦ ⟨m₁ + j.val, by omega⟩) ++
                   (List.finRange k).map (fun r ↦ ⟨m₁ + n₁ + m₂ + n₂ + r.val, by omega⟩)),
         .zSpider ((List.finRange m₂).map (fun i ↦ ⟨m₁ + n₁ + i.val, by omega⟩) ++
                   (List.finRange n₂).map (fun j ↦ ⟨m₁ + n₁ + m₂ + j.val, by omega⟩) ++
                   (List.finRange k).map (fun r ↦ ⟨m₁ + n₁ + m₂ + n₂ + r.val, by omega⟩))]
     } : ZHDiagram (m₁ + m₂) (n₁ + n₂)).eval =
      (zSpiderDiag (m₁ + m₂) (n₁ + n₂)).eval := by
  classical
  rw [eval_zSpiderDiag]
  ext y x
  dsimp only [eval, zSpiderMatrix]
  set r0 : Fin k := ⟨0, hk⟩
  let mkAssign (b : Bool) : BitString (m₁ + n₁ + m₂ + n₂ + k) := fun w ↦
    if h1 : w.val < m₁ then x (Fin.castAdd m₂ ⟨w.val, h1⟩)
    else if h2 : w.val < m₁ + n₁ then y (Fin.castAdd n₂ ⟨w.val - m₁, by omega⟩)
    else if h3 : w.val < m₁ + n₁ + m₂ then x (Fin.natAdd m₁ ⟨w.val - (m₁ + n₁), by omega⟩)
    else if h4 : w.val < m₁ + n₁ + m₂ + n₂ then y (Fin.natAdd n₁ ⟨w.val - (m₁ + n₁ + m₂), by omega⟩)
    else b
  have hterm : ∀ assign : BitString (m₁ + n₁ + m₂ + n₂ + k),
      (if (∀ i : Fin (m₁ + m₂), assign (Fin.addCases (fun i ↦ ⟨i.val, by omega⟩)
            (fun i ↦ ⟨m₁ + n₁ + i.val, by omega⟩) i) = x i) ∧
          (∀ j : Fin (n₁ + n₂), assign (Fin.addCases (fun j ↦ ⟨m₁ + j.val, by omega⟩)
            (fun j ↦ ⟨m₁ + n₁ + m₂ + j.val, by omega⟩) j) = y j)
        then (([ZHNode.zSpider ((List.finRange m₁).map (fun i ↦ ⟨i.val, by omega⟩) ++
                  (List.finRange n₁).map (fun j ↦ ⟨m₁ + j.val, by omega⟩) ++
                  (List.finRange k).map (fun r ↦ ⟨m₁ + n₁ + m₂ + n₂ + r.val, by omega⟩)),
                ZHNode.zSpider ((List.finRange m₂).map (fun i ↦ ⟨m₁ + n₁ + i.val, by omega⟩) ++
                  (List.finRange n₂).map (fun j ↦ ⟨m₁ + n₁ + m₂ + j.val, by omega⟩) ++
                  (List.finRange k).map (fun r ↦ ⟨m₁ + n₁ + m₂ + n₂ + r.val, by omega⟩))]
               ).map fun v ↦ v.weight assign).prod
        else 0) =
      (if assign = mkAssign false ∧
          (∀ i, x i = false) ∧ (∀ j, y j = false) then 1 else 0) +
      (if assign = mkAssign true ∧
          (∀ i, x i = true) ∧ (∀ j, y j = true) then 1 else 0) := by
    intro assign
    by_cases hbd :
        (∀ i : Fin (m₁ + m₂), assign (Fin.addCases (fun i ↦ ⟨i.val, by omega⟩)
          (fun i ↦ ⟨m₁ + n₁ + i.val, by omega⟩) i) = x i) ∧
        (∀ j : Fin (n₁ + n₂), assign (Fin.addCases (fun j ↦ ⟨m₁ + j.val, by omega⟩)
          (fun j ↦ ⟨m₁ + n₁ + m₂ + j.val, by omega⟩) j) = y j)
    · simp only [hbd, implies_true, and_self, ↓reduceIte, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, ZHNode.weight]
      have hin1 : ∀ i : Fin m₁, assign ⟨i.val, by omega⟩ = x (Fin.castAdd m₂ i) := fun i ↦ by
        simpa [Fin.addCases_left] using hbd.1 (Fin.castAdd m₂ i)
      have hin2 : ∀ i : Fin m₂, assign ⟨m₁ + n₁ + i.val, by omega⟩ = x (Fin.natAdd m₁ i) :=
        fun i ↦ by simpa [Fin.addCases_right] using hbd.1 (Fin.natAdd m₁ i)
      have hout1 : ∀ j : Fin n₁, assign ⟨m₁ + j.val, by omega⟩ = y (Fin.castAdd n₂ j) :=
        fun j ↦ by simpa [Fin.addCases_left] using hbd.2 (Fin.castAdd n₂ j)
      have hout2 : ∀ j : Fin n₂, assign ⟨m₁ + n₁ + m₂ + j.val, by omega⟩ = y (Fin.natAdd n₁ j) :=
        fun j ↦ by simpa [Fin.addCases_right] using hbd.2 (Fin.natAdd n₁ j)
      let l₁ : List (Fin (m₁ + n₁ + m₂ + n₂ + k)) :=
        (List.finRange m₁).map (fun i ↦ ⟨i.val, by omega⟩) ++
        (List.finRange n₁).map (fun j ↦ ⟨m₁ + j.val, by omega⟩) ++
        (List.finRange k).map (fun r ↦ ⟨m₁ + n₁ + m₂ + n₂ + r.val, by omega⟩)
      let l₂ : List (Fin (m₁ + n₁ + m₂ + n₂ + k)) :=
        (List.finRange m₂).map (fun i ↦ ⟨m₁ + n₁ + i.val, by omega⟩) ++
        (List.finRange n₂).map (fun j ↦ ⟨m₁ + n₁ + m₂ + j.val, by omega⟩) ++
        (List.finRange k).map (fun r ↦ ⟨m₁ + n₁ + m₂ + n₂ + r.val, by omega⟩)
      have hr0_1 : (⟨m₁ + n₁ + m₂ + n₂ + r0.val, by omega⟩ : Fin (m₁ + n₁ + m₂ + n₂ + k)) ∈ l₁ :=
        List.mem_append_right _ (List.mem_map.mpr ⟨r0, List.mem_finRange r0, rfl⟩)
      have hr0_2 : (⟨m₁ + n₁ + m₂ + n₂ + r0.val, by omega⟩ : Fin (m₁ + n₁ + m₂ + n₂ + k)) ∈ l₂ :=
        List.mem_append_right _ (List.mem_map.mpr ⟨r0, List.mem_finRange r0, rfl⟩)
      have hconst_iff : ∀ b : Bool,
          (assign = mkAssign b ∧ (∀ i, x i = b) ∧ (∀ j, y j = b)) ↔
          ((∀ u ∈ l₁, assign u = b) ∧ (∀ u ∈ l₂, assign u = b)) := by
        intro b
        constructor
        · rintro ⟨rfl, hx, hy⟩
          refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
          · simp only [l₁, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hu
            rcases hu with (⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨r, rfl⟩
            · simp [mkAssign, i.isLt, hx]
            · simp [mkAssign, show ¬(m₁ + j.val < m₁) by omega,
                show m₁ + j.val < m₁ + n₁ by omega, hy]
            · simp [mkAssign, show ¬(m₁ + n₁ + m₂ + n₂ + r.val < m₁) by omega,
                show ¬(m₁ + n₁ + m₂ + n₂ + r.val < m₁ + n₁) by omega,
                show ¬(m₁ + n₁ + m₂ + n₂ + r.val < m₁ + n₁ + m₂) by omega,
                show ¬(m₁ + n₁ + m₂ + n₂ + r.val < m₁ + n₁ + m₂ + n₂) by omega]
          · simp only [l₂, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hu
            rcases hu with (⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨r, rfl⟩
            · simp [mkAssign, show ¬(m₁ + n₁ + i.val < m₁) by omega,
                show ¬(m₁ + n₁ + i.val < m₁ + n₁) by omega,
                show m₁ + n₁ + i.val < m₁ + n₁ + m₂ by omega, hx]
            · simp [mkAssign, show ¬(m₁ + n₁ + m₂ + j.val < m₁) by omega,
                show ¬(m₁ + n₁ + m₂ + j.val < m₁ + n₁) by omega,
                show ¬(m₁ + n₁ + m₂ + j.val < m₁ + n₁ + m₂) by omega,
                show m₁ + n₁ + m₂ + j.val < m₁ + n₁ + m₂ + n₂ by omega, hy]
            · simp [mkAssign, show ¬(m₁ + n₁ + m₂ + n₂ + r.val < m₁) by omega,
                show ¬(m₁ + n₁ + m₂ + n₂ + r.val < m₁ + n₁) by omega,
                show ¬(m₁ + n₁ + m₂ + n₂ + r.val < m₁ + n₁ + m₂) by omega,
                show ¬(m₁ + n₁ + m₂ + n₂ + r.val < m₁ + n₁ + m₂ + n₂) by omega]
        · rintro ⟨hL, hR⟩
          have hx : ∀ i : Fin (m₁ + m₂), x i = b := by
            rw [Fin.forall_fin_add]
            refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
            · rw [← hin1 i]
              exact hL _ (List.mem_append_left _ (List.mem_append_left _
                (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)))
            · rw [← hin2 i]
              exact hR _ (List.mem_append_left _ (List.mem_append_left _
                (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)))
          have hy : ∀ j : Fin (n₁ + n₂), y j = b := by
            rw [Fin.forall_fin_add]
            refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
            · rw [← hout1 j]
              exact hL _ (List.mem_append_left _ (List.mem_append_right _
                (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)))
            · rw [← hout2 j]
              exact hR _ (List.mem_append_left _ (List.mem_append_right _
                (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)))
          refine ⟨funext fun w ↦ ?_, hx, hy⟩
          by_cases h1 : w.val < m₁
          · simp only [mkAssign, h1, ↓reduceDIte]; exact hin1 ⟨w.val, h1⟩
          · by_cases h2 : w.val < m₁ + n₁
            · simp only [mkAssign, h1, h2, ↓reduceDIte]
              have hw : w = ⟨m₁ + (w.val - m₁), by omega⟩ := Fin.ext (by dsimp; omega)
              conv_lhs => rw [hw]
              exact hout1 ⟨w.val - m₁, by omega⟩
            · by_cases h3 : w.val < m₁ + n₁ + m₂
              · simp only [mkAssign, h1, h2, h3, ↓reduceDIte]
                have hw : w = ⟨m₁ + n₁ + (w.val - (m₁ + n₁)), by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                conv_lhs => rw [hw]
                exact hin2 ⟨w.val - (m₁ + n₁), by omega⟩
              · by_cases h4 : w.val < m₁ + n₁ + m₂ + n₂
                · simp only [mkAssign, h1, h2, h3, h4, ↓reduceDIte]
                  have hw : w = ⟨m₁ + n₁ + m₂ + (w.val - (m₁ + n₁ + m₂)), by omega⟩ :=
                    Fin.ext (by dsimp; omega)
                  conv_lhs => rw [hw]
                  exact hout2 ⟨w.val - (m₁ + n₁ + m₂), by omega⟩
                · simp only [mkAssign, h1, h2, h3, h4, ↓reduceDIte]
                  exact hL w (List.mem_append_right _ (List.mem_map.mpr
                    ⟨⟨w.val - (m₁ + n₁ + m₂ + n₂), by omega⟩, List.mem_finRange _,
                      Fin.ext (by dsimp; omega)⟩))
      change ((if ∀ u ∈ l₁, assign u = false then (1 : ℂ) else 0) +
              (if ∀ u ∈ l₁, assign u = true then 1 else 0)) *
             ((if ∀ u ∈ l₂, assign u = false then 1 else 0) +
              (if ∀ u ∈ l₂, assign u = true then 1 else 0)) = _
      simp_rw [hconst_iff false, hconst_iff true]
      refine zSpider_fuse_arith ?_ ?_ ?_
      · intro h0 h1; have a := h0 _ hr0_1; have b := h1 _ hr0_1; rw [a] at b; cases b
      · intro h0 h1; have a := h0 _ hr0_1; have b := h1 _ hr0_2; rw [a] at b; cases b
      · intro h1 h0; have a := h1 _ hr0_1; have b := h0 _ hr0_2; rw [a] at b; cases b
    · simp only [hbd, ↓reduceIte]
      have hne : ∀ b : Bool, assign ≠ mkAssign b := by
        intro b heq
        apply hbd
        subst heq
        constructor
        · intro i
          refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
          · simp only [Fin.addCases_left, mkAssign, i₁.isLt, ↓reduceDIte]
          · simp only [Fin.addCases_right, mkAssign, show ¬(m₁ + n₁ + i₂.val < m₁) by omega,
              show ¬(m₁ + n₁ + i₂.val < m₁ + n₁) by omega,
              show m₁ + n₁ + i₂.val < m₁ + n₁ + m₂ by omega, ↓reduceDIte]
            congr 1; ext; dsimp; omega
        · intro j
          refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
          · simp only [Fin.addCases_left, mkAssign, show ¬(m₁ + j₁.val < m₁) by omega,
              show m₁ + j₁.val < m₁ + n₁ by omega, ↓reduceDIte]
            congr 1; ext; dsimp; omega
          · simp only [Fin.addCases_right, mkAssign,
              show ¬(m₁ + n₁ + m₂ + j₂.val < m₁) by omega,
              show ¬(m₁ + n₁ + m₂ + j₂.val < m₁ + n₁) by omega,
              show ¬(m₁ + n₁ + m₂ + j₂.val < m₁ + n₁ + m₂) by omega,
              show m₁ + n₁ + m₂ + j₂.val < m₁ + n₁ + m₂ + n₂ by omega, ↓reduceDIte]
            congr 1; ext; dsimp; omega
      simp [hne false, hne true]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hsum_single : ∀ (b : Bool) (P : Prop) [Decidable P],
      (∑ assign : BitString (m₁ + n₁ + m₂ + n₂ + k),
        if assign = mkAssign b ∧ P then (1 : ℂ) else 0) = if P then 1 else 0 := by
    intro b P _
    by_cases hP : P <;> simp [hP]
  congr 1
  · exact hsum_single false _
  · exact hsum_single true _

/-- Rule `(ZS2)` (`fig:ZH-rules`): a 1-to-1 Z-spider equals an identity wire. -/
theorem zh_rule_ZS2 : (zSpiderDiag 1 1).eval = idWireDiag.eval := by
  rw [eval_zSpiderDiag, eval_idWireDiag, zSpiderMatrix_one_one]

/-- Rule `(HS1)` (H-box fusion, `fig:ZH-rules`): an unlabeled H-box connected via a 2-legged
unlabeled H-box to an $a$-labelled H-box equals `2` times a single $a$-labelled H-box. -/
theorem zh_rule_HS1 (m n : ℕ) (a : ℂ) :
    ((hBoxDiag m 1 (-1)).comp ((hBoxDiag 1 1 (-1)).comp (hBoxDiag 1 n a))).eval =
      (2 : ℂ) • (hBoxDiag m n a).eval := by
  rw [eval_comp, eval_comp, eval_hBoxDiag, eval_hBoxDiag, eval_hBoxDiag, eval_hBoxDiag]
  ext y x
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, hBoxMatrix, Fin.forall_fin_one]
  have h1 : ∀ z : BitString 1,
      (∑ w : BitString 1,
        (if w 0 = true ∧ ∀ j, y j = true then a else 1) *
        (if z 0 = true ∧ w 0 = true then (-1 : ℂ) else 1)) =
      ∑ b : Bool, (if b = true ∧ ∀ j, y j = true then a else 1) *
        (if z 0 = true ∧ b = true then (-1 : ℂ) else 1) := fun z ↦
    Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun _ ↦ rfl
  simp_rw [h1]
  have h2 :
      (∑ z : BitString 1,
        (∑ b : Bool, (if b = true ∧ ∀ j, y j = true then a else 1) *
          (if z 0 = true ∧ b = true then (-1 : ℂ) else 1)) *
        (if (∀ i, x i = true) ∧ z 0 = true then (-1 : ℂ) else 1)) =
      ∑ c : Bool,
        (∑ b : Bool, (if b = true ∧ ∀ j, y j = true then a else 1) *
          (if c = true ∧ b = true then (-1 : ℂ) else 1)) *
        (if (∀ i, x i = true) ∧ c = true then (-1 : ℂ) else 1) :=
    Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun _ ↦ rfl
  rw [h2]
  by_cases hx : ∀ i : Fin m, x i = true <;> by_cases hy : ∀ j : Fin n, y j = true <;>
    simp [hx, hy] <;> ring

/-- Rule `(HS2)` (`fig:ZH-rules`): two unlabeled H-boxes in series cancel up to scalar `2`. -/
theorem zh_rule_HS2 :
    ((hBoxDiag 1 1 (-1)).comp (hBoxDiag 1 1 (-1))).eval = (2 : ℂ) • idWireDiag.eval := by
  rw [eval_comp, eval_hBoxDiag, eval_idWireDiag, hBoxMatrix_neg_one_mul_self]

/-- Rule `(BA1)` (ZX-bialgebra, `fig:ZH-rules`): $Z_1^n \circ X_m^1$ equals the complete
bipartite diagram of $m$ Z-spiders and $n$ X-spiders. -/
theorem zh_rule_BA1 (m n : ℕ) :
    (zSpiderMatrix 1 n * xSpiderMatrix m 1) =
      fun y x ↦ ∏ j : Fin n, if y j = BoolPoly.boolXorFin x then 1 else 0 := by
  ext y x
  rw [Matrix.mul_apply]
  have hsum :
      (∑ z : BitString 1, zSpiderMatrix 1 n y z * xSpiderMatrix m 1 z x) =
        ∑ b : Bool,
          ((if b = false ∧ ∀ j, y j = false then 1 else 0) +
           (if b = true ∧ ∀ j, y j = true then 1 else 0)) *
          (if Bool.xor (BoolPoly.boolXorFin x) b = false then 1 else 0) := by
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun z ↦ ?_
    simp [zSpiderMatrix, xSpiderMatrix, BoolPoly.boolXorFin_succ, BoolPoly.boolXorFin_zero,
      Fin.forall_fin_one]
  rw [hsum]
  cases h : BoolPoly.boolXorFin x with
  | false =>
    simp only [Fintype.sum_bool, Bool.false_xor, Bool.false_eq_true, Bool.true_eq_false,
      ↓reduceIte, mul_one, mul_zero, add_zero, zero_add, true_and, false_and]
    by_cases hy : ∀ j : Fin n, y j = false
    · simp [hy]
    · simp only [hy, ↓reduceIte]
      push Not at hy
      rcases hy with ⟨j, hj⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  | true =>
    simp only [Fintype.sum_bool, Bool.true_xor, Bool.not_false, Bool.not_true, Bool.true_eq_false,
      Bool.false_eq_true, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add, true_and, false_and]
    by_cases hy : ∀ j : Fin n, y j = true
    · simp [hy]
    · simp only [hy, ↓reduceIte]
      push Not at hy
      rcases hy with ⟨j, hj⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-- Rule `(BA2)` (ZH-bialgebra, `fig:ZH-rules`): $H_1^n(-1) \circ X_m^1$ equals the complete
bipartite diagram of $m$ unlabeled H-boxes and $n$ Z-spiders. -/
theorem zh_rule_BA2 (m n : ℕ) :
    (hBoxMatrix 1 n (-1) * xSpiderMatrix m 1) =
      fun y x ↦ ∏ i : Fin m, if x i = true ∧ ∀ j : Fin n, y j = true then (-1 : ℂ) else 1 := by
  ext y x
  rw [Matrix.mul_apply]
  have hsum :
      (∑ z : BitString 1, hBoxMatrix 1 n (-1) y z * xSpiderMatrix m 1 z x) =
        ∑ b : Bool,
          (if b = true ∧ ∀ j, y j = true then (-1 : ℂ) else 1) *
          (if Bool.xor (BoolPoly.boolXorFin x) b = false then 1 else 0) := by
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun z ↦ ?_
    simp [hBoxMatrix, xSpiderMatrix, BoolPoly.boolXorFin_succ, BoolPoly.boolXorFin_zero,
      Fin.forall_fin_one]
  rw [hsum]
  by_cases hy : ∀ j : Fin n, y j = true
  · simp only [hy, implies_true, and_true]
    have hRHS : (∏ i : Fin m, if x i = true then (-1 : ℂ) else 1) =
        negOneBit (BoolPoly.boolXorFin x) := prod_negOneBit_fin x
    rw [hRHS]
    cases BoolPoly.boolXorFin x <;> simp [negOneBit]
  · simp only [hy, and_false, ↓reduceIte, Finset.prod_const_one]
    cases BoolPoly.boolXorFin x <;> simp

/-- Rule `(M)` (Multiply rule, `fig:ZH-rules`): two H-boxes on the exact same set of wires fuse
by multiplying their labels `a` and `b`. -/
theorem zh_rule_M (w : ℕ) (legs : List (Fin w)) (a b : ℂ) (assign : BitString w) :
    (ZHNode.hBox a legs).weight assign * (ZHNode.hBox b legs).weight assign =
      (ZHNode.hBox (a * b) legs).weight assign := by
  simp only [ZHNode.weight]
  split_ifs <;> simp

/-- Rule `(U)` (Unit rule, `fig:ZH-rules`): an H-box with label `1` disconnects into arity-1
Z-spiders. -/
theorem zh_rule_U (m n : ℕ) :
    hBoxMatrix m n 1 = fun _ _ ↦ (1 : ℂ) := by
  ext y x
  simp [hBoxMatrix]

/-- Rule `(I)` (Intro rule, `fig:ZH-rules`): plugging $\ket{1}$ into a leg of an $a$-labelled
H-box yields an $a$-labelled H-box on the remaining legs. -/
theorem zh_rule_I_one (m n : ℕ) (a : ℂ) (y : BitString n) (x : BitString m) :
    hBoxMatrix (m + 1) n a y (Fin.snoc (α := fun _ ↦ Bool) x true) = hBoxMatrix m n a y x := by
  simp only [hBoxMatrix]
  have hiff :
      (∀ i : Fin (m + 1), Fin.snoc (α := fun _ ↦ Bool) x true i = true) ↔
      ∀ i : Fin m, x i = true := by
    rw [Fin.forall_fin_succ']
    simp [Fin.snoc_castSucc, Fin.snoc_last]
  simp [hiff]

/-- Plugging $\ket{0}$ into a leg of an $a$-labelled H-box disconnects it to `1` (`(I)`). -/
theorem zh_rule_I_zero (m n : ℕ) (a : ℂ) (y : BitString n) (x : BitString m) :
    hBoxMatrix (m + 1) n a y (Fin.snoc (α := fun _ ↦ Bool) x false) = 1 := by
  simp only [hBoxMatrix]
  have hne : ¬∀ i : Fin (m + 1), Fin.snoc (α := fun _ ↦ Bool) x false i = true := fun h ↦ by
    have := h (Fin.last m)
    simp [Fin.snoc_last] at this
  simp [hne]

/-- Rule `(A)` (Average rule, `fig:ZH-rules`): averaging an $a$-box and a $b$-box over an
internal Boolean control wire yields `2` times an $((a + b) / 2)$-box. -/
theorem zh_rule_A (a b : ℂ) (y : BitString 1) (x : BitString 0) :
    (∑ z : Bool,
      powBit a (z && y 0) * powBit b (!z && y 0)) =
      (2 : ℂ) * hBoxMatrix 0 1 ((a + b) / 2) y x := by
  simp only [Fintype.sum_bool, hBoxMatrix, Fin.forall_fin_one]
  cases y 0 <;> simp <;> ring

/-- Rule `(O)` (Ortho rule, `fig:ZH-rules`): connecting an $a$-box and a $b$-box through a
2-legged `0`-box (killing $\ket{11}$) and an XOR spider $X_2^1$ yields an $(a + b)$-box. -/
theorem zh_rule_O (a b : ℂ) (y : BitString 1) (x : BitString 0) :
    (∑ u : Bool, ∑ v : Bool,
      powBit a u * powBit b v * (if u = true ∧ v = true then (0 : ℂ) else 1) *
        (if Bool.xor (Bool.xor u v) (y 0) = false then 1 else 0)) =
      hBoxMatrix 0 1 (a + b) y x := by
  simp only [Fintype.sum_bool, hBoxMatrix, Fin.forall_fin_one]
  cases y 0 <;> simp [powBit]

/-! ### Proposition 2.1 (`prop:fourier-transform`): Graphical Fourier Transform ([KWK19]) -/

/-- The Fourier-transform exponent multiplier
$\chi(\lambda, \mathbf{b}) = \lambda^{(-2)^{\lvert\mathbf{b}\rvert - 1}}$
(Lemma A.1, `main.tex:1144`). -/
@[expose] noncomputable def chiComplex (a : ℂ) {n : ℕ} (b : BitString n) : ℂ :=
  a ^ ((-2 : ℤ) ^ (hammingWeight b - 1))

theorem chiComplex_eq_zpow (a : ℂ) {n : ℕ} (b : BitString n) :
    chiComplex a b = a ^ ((-2 : ℤ) ^ (hammingWeight b - 1)) := rfl

/-- The exponentiated Fourier-transform phase multiplier
$\exp(i (-2)^{\lvert\mathbf{b}\rvert - 1} \alpha)$ (Proposition 2.1, Theorem 4.7). -/
@[expose] noncomputable def chiExp (α : ℝ) {n : ℕ} (b : BitString n) : ℂ :=
  Complex.exp (Complex.I * (((-2 : ℤ) ^ (hammingWeight b - 1) : ℤ) : ℂ) * α)

theorem chiExp_eq_exp (α : ℝ) {n : ℕ} (b : BitString n) :
    chiExp α b = Complex.exp (Complex.I * (((-2 : ℤ) ^ (hammingWeight b - 1) : ℤ) : ℂ) * α) := rfl

theorem chiComplex_exp (α : ℝ) {n : ℕ} (b : BitString n) :
    chiComplex (Complex.exp (Complex.I * α)) b = chiExp α b := by
  rw [chiComplex, chiExp, ← Complex.exp_int_mul]
  congr 1
  ring

/-- Left-hand side ZH-diagram of Proposition 2.1 (`prop:fourier-transform`):
`n` input wires connected to a grey spider $X_n^1$ plugged into a 1-legged H-box of label `a`. -/
@[expose] def fourierLHS (n : ℕ) (a : ℂ) : ZHDiagram n 0 where
  numWires := n + 1
  inWire := Fin.castSucc
  outWire := Fin.elim0
  nodes := [
    .xSpider (List.finRange (n + 1)),
    .hBox a [Fin.last n]
  ]

/-- Right-hand side ZH-diagram of Proposition 2.1 (`prop:fourier-transform`):
for every non-zero bitstring $\mathbf{b} \in \mathbb{B}^n_*$, an H-box with label `label b`
connected to the input wires `i` where `b i = true` (representing the disconnect boxes $b_i$). -/
@[expose] noncomputable def fourierRHS (n : ℕ) (label : BitString n → ℂ) : ZHDiagram n 0 where
  numWires := n
  inWire := id
  outWire := Fin.elim0
  nodes :=
    (nonzeroBitStrings n).toList.map fun b ↦
      ZHNode.hBox (label b) ((List.finRange n).filter fun i ↦ b i)

private theorem foldl_xor_finRange {n : ℕ} (x : BitString n) :
    (List.finRange n).foldl (fun acc i ↦ Bool.xor acc (x i)) false = BoolPoly.boolXorFin x := by
  have hgen : ∀ (m : ℕ) (f : BitString m) (init : Bool),
      (List.finRange m).foldl (fun acc i ↦ Bool.xor acc (f i)) init =
        Bool.xor init (BoolPoly.boolXorFin f) := by
    intro m
    induction m with
    | zero => intro f init; simp [BoolPoly.boolXorFin_zero]
    | succ m ih =>
      intro f init
      rw [List.finRange_succ, List.foldl_cons, List.foldl_map]
      simp only [BoolPoly.boolXorFin_succ]
      have h1 := ih (fun i ↦ f i.succ) (Bool.xor init (f 0))
      rw [h1, Bool.xor_assoc]
  simpa using hgen n x false

private theorem eval_fourierLHS (n : ℕ) (a : ℂ) (y : BitString 0) (x : BitString n) :
    (fourierLHS n a).eval y x = powBit a (BoolPoly.boolXorFin x) := by
  classical
  dsimp only [eval, fourierLHS]
  let heqEquiv : BitString (n + 1) ≃ BitString n × Bool :=
    { toFun := fun f ↦ (Fin.init f, f (Fin.last n))
      invFun := fun p ↦ Fin.snoc (α := fun _ ↦ Bool) p.1 p.2
      left_inv := fun f ↦ Fin.snoc_init_self f
      right_inv := fun ⟨g, c⟩ ↦
        Prod.ext (funext fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ Bool) c g i)
          (Fin.snoc_last (α := fun _ ↦ Bool) c g) }
  rw [← Equiv.sum_comp heqEquiv.symm, Fintype.sum_prod_type]
  have hcond : ∀ (g : BitString n) (c : Bool),
      ((∀ i : Fin n, Fin.snoc (α := fun _ ↦ Bool) g c i.castSucc = x i) ∧
       (∀ j : Fin 0, Fin.snoc (α := fun _ ↦ Bool) g c (Fin.elim0 j) = y j)) ↔ g = x := by
    intro g c
    simp only [Fin.snoc_castSucc, IsEmpty.forall_iff, and_true, funext_iff]
  simp only [heqEquiv, Equiv.coe_fn_symm_mk]
  simp_rw [hcond]
  have hsumg :
      (∑ g : BitString n, ∑ c : Bool,
        if g = x then
          (([ZHNode.xSpider (List.finRange (n + 1)), ZHNode.hBox a [Fin.last n]]).map
            fun v ↦ v.weight (Fin.snoc (α := fun _ ↦ Bool) g c)).prod
        else 0) =
      ∑ c : Bool,
        (([ZHNode.xSpider (List.finRange (n + 1)), ZHNode.hBox a [Fin.last n]]).map
          fun v ↦ v.weight (Fin.snoc (α := fun _ ↦ Bool) x c)).prod := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp
  rw [hsumg]
  have hfold : ∀ c : Bool,
      (List.finRange (n + 1)).foldl
          (fun acc u ↦ Bool.xor acc (Fin.snoc (α := fun _ ↦ Bool) x c u)) false =
        Bool.xor (BoolPoly.boolXorFin x) c := by
    intro c
    rw [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.foldl_map]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [foldl_xor_finRange]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    ZHNode.weight, hfold, List.mem_cons, List.not_mem_nil, or_false, forall_eq, Fin.snoc_last]
  cases BoolPoly.boolXorFin x <;> simp [powBit]

private theorem eval_fourierRHS (n : ℕ) (label : BitString n → ℂ) (y : BitString 0)
    (x : BitString n) :
    (fourierRHS n label).eval y x =
      ∏ b ∈ nonzeroBitStrings n,
        powBit (label b) (decide (∀ i : Fin n, b i = true → x i = true)) := by
  classical
  dsimp only [eval, fourierRHS]
  have hcond : ∀ assign : BitString n,
      ((∀ i : Fin n, assign i = x i) ∧ (∀ j : Fin 0, assign (Fin.elim0 j) = y j)) ↔
      assign = x := by
    intro assign; simp [funext_iff]
  simp_rw [id_eq, hcond]
  rw [Finset.sum_ite_eq' Finset.univ x]
  simp only [Finset.mem_univ, ↓reduceIte, List.map_map]
  have hnd : (nonzeroBitStrings n).toList.Nodup := Finset.nodup_toList _
  rw [← List.prod_toFinset _ hnd, Finset.toList_toFinset]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  simp only [Function.comp_apply, ZHNode.weight, powBit, List.mem_filter, List.mem_finRange,
    true_and, decide_eq_true_eq]

/-- Proposition 2.1 (`prop:fourier-transform`, `main.tex:379-382`, [KWK19]):
the graphical Fourier-transform rule holds for exponentiated H-boxes with arbitrary real phase
$\alpha \in \mathbb{R}$. -/
theorem prop_fourier_transform_exp (n : ℕ) (α : ℝ) :
    (fourierLHS n (Complex.exp (Complex.I * α))).eval =
      (fourierRHS n (chiExp α)).eval := by
  ext y x
  rw [eval_fourierLHS, eval_fourierRHS]
  have hL : powBit (Complex.exp (Complex.I * α)) (BoolPoly.boolXorFin x) =
      Complex.exp (Complex.I * (α * (bitToInt (BoolPoly.boolXorFin x) : ℂ))) := by
    cases BoolPoly.boolXorFin x <;> simp
  rw [hL, bitToInt_boolXorFin_eq_sum_bitStrings]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  have hprod : (∏ i : Fin n, if b i = true then (bitToInt (x i) : ℂ) else 1) =
      if ∀ i : Fin n, b i = true → x i = true then 1 else 0 := by
    split_ifs with h
    · exact Finset.prod_eq_one fun i _ ↦ by
        by_cases hb : b i = true
        · simp [hb, h i hb]
        · simp [hb]
    · push Not at h
      rcases h with ⟨i, hbi, hxi⟩
      have hxf : x i = false := Bool.eq_false_iff.mpr hxi
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hbi, hxf])
  rw [hprod]
  split_ifs with h
  · have hd : decide (∀ i : Fin n, b i = true → x i = true) = true := decide_eq_true h
    rw [hd, powBit_true, chiExp]
    congr 1; push_cast; ring
  · have hd : decide (∀ i : Fin n, b i = true → x i = true) = false := decide_eq_false h
    rw [hd, powBit_false]
    simp

/-- Remark after Proposition 2.1 (`main.tex:386-389`):
the graphical Fourier-transform rule holds for regular H-boxes with any nonzero complex label
$a \in \mathbb{C}^\times$. -/
theorem prop_fourier_transform_complex (n : ℕ) {a : ℂ} (ha : a ≠ 0) :
    (fourierLHS n a).eval = (fourierRHS n (chiComplex a)).eval := by
  ext y x
  rw [eval_fourierLHS, eval_fourierRHS]
  have hL : powBit a (BoolPoly.boolXorFin x) = a ^ (bitToInt (BoolPoly.boolXorFin x)) := by
    cases BoolPoly.boolXorFin x <;> simp
  rw [hL, bitToInt_boolXorFin_eq_sum_bitStrings, zpow_finset_sum ha]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  have hprod : (∏ i : Fin n, if b i = true then bitToInt (x i) else 1) =
      if ∀ i : Fin n, b i = true → x i = true then 1 else 0 := by
    split_ifs with h
    · exact Finset.prod_eq_one fun i _ ↦ by
        by_cases hb : b i = true
        · simp [hb, h i hb]
        · simp [hb]
    · push Not at h
      rcases h with ⟨i, hbi, hxi⟩
      have hxf : x i = false := Bool.eq_false_iff.mpr hxi
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hbi, hxf])
  rw [hprod]
  split_ifs with h
  · have hd : decide (∀ i : Fin n, b i = true → x i = true) = true := decide_eq_true h
    rw [hd, powBit_true, chiComplex]
    simp
  · have hd : decide (∀ i : Fin n, b i = true → x i = true) = false := decide_eq_false h
    rw [hd, powBit_false]
    simp

/-- Explicit `n = 2` example of Proposition 2.1 (`main.tex:383-384`):
$e^{i\alpha(x_1 \oplus x_2)} = e^{i\alpha x_1} e^{i\alpha x_2} e^{-2i\alpha x_1 x_2}$. -/
theorem fourier_transform_two_eval (α : ℝ) (y : BitString 0) (x : BitString 2) :
    (fourierLHS 2 (Complex.exp (Complex.I * α))).eval y x =
      powBit (Complex.exp (Complex.I * α)) (x 0) *
      powBit (Complex.exp (Complex.I * α)) (x 1) *
      powBit (Complex.exp (Complex.I * (-2 * α))) (x 0 && x 1) := by
  rw [eval_fourierLHS]
  have hx : BoolPoly.boolXorFin x = Bool.xor (x 0) (x 1) := by
    simp [BoolPoly.boolXorFin_succ, BoolPoly.boolXorFin_zero]
  rw [hx]
  have h0 : Complex.I * (α : ℂ) + Complex.I * (α : ℂ) + -(Complex.I * (2 * (α : ℂ))) = 0 := by ring
  cases x 0 <;> cases x 1 <;> simp [powBit, ← Complex.exp_add, h0]

/-- Explicit `n = 3` example of Proposition 2.1 (`main.tex:383-384`):
$e^{i\alpha(x_1 \oplus x_2 \oplus x_3)} =
e^{i\alpha(x_1+x_2+x_3 - 2x_1x_2 - 2x_1x_3 - 2x_2x_3 + 4x_1x_2x_3)}$. -/
theorem fourier_transform_three_eval (α : ℝ) (y : BitString 0) (x : BitString 3) :
    (fourierLHS 3 (Complex.exp (Complex.I * α))).eval y x =
      powBit (Complex.exp (Complex.I * α)) (x 0) *
      powBit (Complex.exp (Complex.I * α)) (x 1) *
      powBit (Complex.exp (Complex.I * α)) (x 2) *
      powBit (Complex.exp (Complex.I * (-2 * α))) (x 0 && x 1) *
      powBit (Complex.exp (Complex.I * (-2 * α))) (x 0 && x 2) *
      powBit (Complex.exp (Complex.I * (-2 * α))) (x 1 && x 2) *
      powBit (Complex.exp (Complex.I * (4 * α))) (x 0 && x 1 && x 2) := by
  rw [eval_fourierLHS]
  have hx : BoolPoly.boolXorFin x = Bool.xor (x 0) (Bool.xor (x 1) (x 2)) := by
    simp [BoolPoly.boolXorFin_succ, BoolPoly.boolXorFin_zero]
  rw [hx]
  have h0 : Complex.I * (α : ℂ) + Complex.I * (α : ℂ) + -(Complex.I * (2 * (α : ℂ))) = 0 := by ring
  have h1 : Complex.I * (α : ℂ) + Complex.I * (α : ℂ) + Complex.I * (α : ℂ) +
      -(Complex.I * (2 * (α : ℂ))) + -(Complex.I * (2 * (α : ℂ))) +
      -(Complex.I * (2 * (α : ℂ))) + Complex.I * (4 * (α : ℂ)) = Complex.I * (α : ℂ) := by ring
  cases x 0 <;> cases x 1 <;> cases x 2 <;> simp [powBit, ← Complex.exp_add, h0, h1]

/-! ### Lemma 2.5 (`lem:sv`): Reduction of Parallel Edges Between an H-Box and a Z-Spider -/

/-- Diagram with a Z-spider (`m` external legs) connected to an $a$-labelled H-box (`n` external
legs) by `k` parallel internal wires (`main.tex:411-416`, Eq. `eq:sv`). -/
@[expose] def parallelEdgesDiag (m n k : ℕ) (a : ℂ) : ZHDiagram m n where
  numWires := m + n + k
  inWire := fun i ↦ ⟨i.val, by omega⟩
  outWire := fun j ↦ ⟨m + j.val, by omega⟩
  nodes := [
    .zSpider ((List.finRange m).map (fun i ↦ ⟨i.val, by omega⟩) ++
              (List.finRange k).map (fun r ↦ ⟨m + n + r.val, by omega⟩)),
    .hBox a ((List.finRange n).map (fun j ↦ ⟨m + j.val, by omega⟩) ++
             (List.finRange k).map (fun r ↦ ⟨m + n + r.val, by omega⟩))
  ]

private theorem sv_arith {P0 P1 H : Prop} [Decidable P0] [Decidable P1] [Decidable H]
    (a : ℂ) (h01 : P0 → ¬P1) (h0H : P0 → ¬H) :
    ((if P0 then (1 : ℂ) else 0) + (if P1 then 1 else 0)) * (if H then a else 1) =
    (if P0 then 1 else 0) + (if P1 then if H then a else 1 else 0) := by
  by_cases p0 : P0 <;> by_cases p1 : P1 <;> by_cases h : H <;> simp_all

/-- Lemma 2.5 (`lem:sv`, `eq:sv`, `main.tex:411-419`):
multiple parallel edges (`k ≥ 1`) between an H-box and a Z-spider reduce to a single edge. -/
theorem lem_sv (m n k : ℕ) (hk : 1 ≤ k) (a : ℂ) :
    (parallelEdgesDiag m n k a).eval = (parallelEdgesDiag m n 1 a).eval := by
  classical
  have heval_k : ∀ r : ℕ, 1 ≤ r →
      (parallelEdgesDiag m n r a).eval =
        fun y x ↦
          (if ∀ i : Fin m, x i = false then 1 else 0) +
          (if ∀ i : Fin m, x i = true then
            (if ∀ j : Fin n, y j = true then a else 1) else 0) := by
    intro r hr
    ext y x
    dsimp only [eval, parallelEdgesDiag]
    let mkA (b : Bool) : BitString (m + n + r) := fun w ↦
      if h1 : w.val < m then x ⟨w.val, h1⟩
      else if h2 : w.val < m + n then y ⟨w.val - m, by omega⟩
      else b
    have hterm : ∀ assign : BitString (m + n + r),
        (if (∀ i : Fin m, assign ⟨i.val, by omega⟩ = x i) ∧
            (∀ j : Fin n, assign ⟨m + j.val, by omega⟩ = y j)
          then (([ZHNode.zSpider ((List.finRange m).map (fun i ↦ ⟨i.val, by omega⟩) ++
                    (List.finRange r).map (fun t ↦ ⟨m + n + t.val, by omega⟩)),
                  ZHNode.hBox a ((List.finRange n).map (fun j ↦ ⟨m + j.val, by omega⟩) ++
                    (List.finRange r).map (fun t ↦ ⟨m + n + t.val, by omega⟩))]
                 ).map fun v ↦ v.weight assign).prod
          else 0) =
        (if assign = mkA false ∧ (∀ i : Fin m, x i = false) then 1 else 0) +
        (if assign = mkA true ∧ (∀ i : Fin m, x i = true) then
          (if ∀ j : Fin n, y j = true then a else 1) else 0) := by
      intro assign
      by_cases hbd :
          (∀ i : Fin m, assign ⟨i.val, by omega⟩ = x i) ∧
          (∀ j : Fin n, assign ⟨m + j.val, by omega⟩ = y j)
      · simp only [hbd, implies_true, and_self, ↓reduceIte, List.map_cons, List.map_nil,
          List.prod_cons, List.prod_nil, mul_one, ZHNode.weight]
        let lz : List (Fin (m + n + r)) :=
          (List.finRange m).map (fun i ↦ ⟨i.val, by omega⟩) ++
          (List.finRange r).map (fun t ↦ ⟨m + n + t.val, by omega⟩)
        let lh : List (Fin (m + n + r)) :=
          (List.finRange n).map (fun j ↦ ⟨m + j.val, by omega⟩) ++
          (List.finRange r).map (fun t ↦ ⟨m + n + t.val, by omega⟩)
        have ht0_z : (⟨m + n + 0, by omega⟩ : Fin (m + n + r)) ∈ lz :=
          List.mem_append_right _ (List.mem_map.mpr ⟨⟨0, hr⟩, List.mem_finRange _, rfl⟩)
        have ht0_h : (⟨m + n + 0, by omega⟩ : Fin (m + n + r)) ∈ lh :=
          List.mem_append_right _ (List.mem_map.mpr ⟨⟨0, hr⟩, List.mem_finRange _, rfl⟩)
        have hiff_b : ∀ b : Bool,
            (assign = mkA b ∧ ∀ i : Fin m, x i = b) ↔ (∀ u ∈ lz, assign u = b) := by
          intro b
          constructor
          · rintro ⟨rfl, hx⟩ u hu
            simp only [lz, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hu
            rcases hu with ⟨i, rfl⟩ | ⟨t, rfl⟩
            · simp [mkA, i.isLt, hx]
            · simp [mkA, show ¬(m + n + t.val < m) by omega,
                show ¬(m + n + t.val < m + n) by omega]
          · intro h
            have hx : ∀ i : Fin m, x i = b := fun i ↦ by
              rw [← hbd.1 i]
              exact h _ (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
            refine ⟨funext fun w ↦ ?_, hx⟩
            by_cases h1 : w.val < m
            · simp only [mkA, h1, ↓reduceDIte]; exact hbd.1 ⟨w.val, h1⟩
            · by_cases h2 : w.val < m + n
              · simp only [mkA, h1, h2, ↓reduceDIte]
                have hw : w = ⟨m + (w.val - m), by omega⟩ := Fin.ext (by dsimp; omega)
                conv_lhs => rw [hw]
                exact hbd.2 ⟨w.val - m, by omega⟩
              · simp only [mkA, h1, h2, ↓reduceDIte]
                exact h w (List.mem_append_right _ (List.mem_map.mpr
                  ⟨⟨w.val - (m + n), by omega⟩, List.mem_finRange _, Fin.ext (by dsimp; omega)⟩))
        change ((if ∀ u ∈ lz, assign u = false then (1 : ℂ) else 0) +
                (if ∀ u ∈ lz, assign u = true then 1 else 0)) *
               (if ∀ u ∈ lh, assign u = true then a else 1) = _
        simp_rw [hiff_b false, hiff_b true]
        have hstep := sv_arith a
          (P0 := ∀ u ∈ lz, assign u = false) (P1 := ∀ u ∈ lz, assign u = true)
          (H := ∀ u ∈ lh, assign u = true)
          (fun h0 h1 ↦ by have a := h0 _ ht0_z; have b := h1 _ ht0_z; rw [a] at b; cases b)
          (fun h0 hH ↦ by have a := h0 _ ht0_z; have b := hH _ ht0_h; rw [a] at b; cases b)
        rw [hstep]
        congr 1
        by_cases hp1 : ∀ u ∈ lz, assign u = true
        · have hiff_y : (∀ u ∈ lh, assign u = true) ↔ ∀ j : Fin n, y j = true := by
            constructor
            · intro h j; rw [← hbd.2 j]
              exact h _ (List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))
            · intro hy u hu
              simp only [lh, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hu
              rcases hu with ⟨j, rfl⟩ | ⟨t, rfl⟩
              · rw [hbd.2 j]; exact hy j
              · exact hp1 _ (List.mem_append_right _ (List.mem_map.mpr
                  ⟨t, List.mem_finRange t, rfl⟩))
          simp only [show (∀ u ∈ lz, assign u = true) ↔ True from iff_true_intro hp1,
            ↓reduceIte, hiff_y]
        · simp only [show (∀ u ∈ lz, assign u = true) ↔ False from iff_false_intro hp1,
            ↓reduceIte]
      · simp only [hbd, ↓reduceIte]
        have hne : ∀ b : Bool, assign ≠ mkA b := by
          intro b heq; apply hbd; subst heq
          refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
          · simp [mkA, i.isLt]
          · simp only [mkA, show ¬(m + j.val < m) by omega, show m + j.val < m + n by omega,
              ↓reduceDIte]
            congr 1; ext; dsimp; omega
        simp [hne false, hne true]
    simp_rw [hterm, Finset.sum_add_distrib]
    have hs : ∀ (b : Bool) (P : Prop) [Decidable P] (v : ℂ),
        (∑ assign : BitString (m + n + r), if assign = mkA b ∧ P then v else 0) =
          if P then v else 0 := by
      intro b P _ v
      by_cases hP : P <;> simp [hP]
    congr 1
    · exact hs false _ _
    · exact hs true _ _
  rw [heval_k k hk, heval_k 1 le_rfl]

end ZHDiagram

end Papers.arxiv_2003_13564
