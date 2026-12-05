module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saulo Queiroz, João P. Vilela, Edmundo
   Monteiro, "Is FFT Fast Enough for Beyond-5G Communications?", arXiv:2012.07497 (v1),
   https://arxiv.org/abs/2012.07497v1, DOI: https://doi.org/10.1109/ACCESS.2022.3210519. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_07497.Defs

/-!
# Straight-Line Algebraic Circuits over $\mathbb{C}$ and Input-Read Lower Bounds for Exact DFT

Acyclic straight-line algebraic circuits over $\mathbb{C}$ (`ArithWire`, `ArithGate`,
`ArithCircuit`) under standard Lean axioms, together with exact gate and input-read counters
(`mulCount`, `addCount`, `subCount`, `inputReads`) and the unconditional $\Omega(N)$ input-read
and size lower bounds for any straight-line circuit computing the exact $N$-point DFT (`dftFin`) or
unnormalized IDFT (`unnormalizedIDFTFin`) in Queiroz, Vilela, and Monteiro
(`arXiv:2012.07497v1`).

## Main declarations

* `Papers.arxiv_2012_07497.ArithWire`, `Papers.arxiv_2012_07497.ArithGate`,
  `Papers.arxiv_2012_07497.ArithCircuit`, `Papers.arxiv_2012_07497.ArithCircuit.eval`
* `Papers.arxiv_2012_07497.ArithCircuit.mulCount`,
  `Papers.arxiv_2012_07497.ArithCircuit.addCount`,
  `Papers.arxiv_2012_07497.ArithCircuit.subCount`,
  `Papers.arxiv_2012_07497.ArithCircuit.referencedInputs`,
  `Papers.arxiv_2012_07497.ArithCircuit.inputReads`,
  `Papers.arxiv_2012_07497.ArithCircuit.eval_update_of_notMem_referencedInputs`
* `Papers.arxiv_2012_07497.ArithCircuit.referencedInputs_eq_univ_of_eval_eq_dftFin`,
  `Papers.arxiv_2012_07497.ArithCircuit.inputReads_ge_of_eval_eq_dftFin`,
  `Papers.arxiv_2012_07497.ArithCircuit.referencedInputs_eq_univ_of_eval_eq_unnormalizedIDFTFin`,
  `Papers.arxiv_2012_07497.ArithCircuit.inputReads_ge_of_eval_eq_unnormalizedIDFTFin`,
  `Papers.arxiv_2012_07497.ArithCircuit.two_mul_size_ge_of_eval_eq_dftFin`

## Source correspondence

* `pdft.tex` (`arXiv:2012.07497v1`):
  - Lines 380--385 ( proof) and lines 586--591: unconditional $\ge N$ input-read lower bound for
    any exact
    $N$-point DFT / IDFT straight-line computation.
  - Subsection III-D: gate-level accounting of complex
    multiplications, additions, and subtractions (`mulCount`, `addCount`, `subCount`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_07497

open scoped BigOperators

section AlgebraicCircuits

/-- A wire available at stage $k \in \mathbb{N}$ of an acyclic straight-line arithmetic circuit
over $\mathbb{C}$ with $N$ primary inputs: a complex constant, an input coordinate $t \in
\mathrm{Fin}\,N$, or the output of an earlier gate $j \in \mathrm{Fin}\,k$. -/
inductive ArithWire (N : ℕ) (k : ℕ) : Type
  /-- Constant complex scalar wire. -/
  | const (c : ℂ) : ArithWire N k
  /-- Primary input wire reading coordinate $t \in \mathrm{Fin}\,N$. -/
  | input (t : Fin N) : ArithWire N k
  /-- Internal wire reading the output of gate $j \in \mathrm{Fin}\,k$. -/
  | gate (j : Fin k) : ArithWire N k

/-- A binary arithmetic gate at stage $k \in \mathbb{N}$ of a straight-line circuit over
$\mathbb{C}$: complex addition, subtraction, or multiplication of two stage-$k$ wires. -/
inductive ArithGate (N : ℕ) (k : ℕ) : Type
  /-- Complex addition gate $w_1 + w_2$. -/
  | add (w₁ w₂ : ArithWire N k) : ArithGate N k
  /-- Complex subtraction gate $w_1 - w_2$. -/
  | sub (w₁ w₂ : ArithWire N k) : ArithGate N k
  /-- Complex multiplication gate $w_1 \cdot w_2$. -/
  | mul (w₁ w₂ : ArithWire N k) : ArithGate N k

/-- An acyclic straight-line arithmetic circuit over $\mathbb{C}$ computing a map
$(\mathrm{Fin}\,N \to \mathbb{C}) \to (\mathrm{Fin}\,N \to \mathbb{C})$ using `size` binary
arithmetic gates and `N` output wires. -/
@[ext]
structure ArithCircuit (N : ℕ) : Type where
  /-- Total number of binary arithmetic gates in the circuit. -/
  size : ℕ
  /-- Topological sequence of binary gates, where gate $k$ reads only wires from stage $k$. -/
  gates : (k : Fin size) → ArithGate N k.val
  /-- Output wires selecting the $N$ complex output coordinates. -/
  output : Fin N → ArithWire N size

/-- Default zero-gate zero-output arithmetic circuit on `N` inputs. -/
instance instInhabitedArithCircuit (N : ℕ) : Inhabited (ArithCircuit N) where
  default :=
    { size := 0
      gates := fun k ↦ Fin.elim0 k
      output := fun _ ↦ .const 0 }

/-- Evaluates a stage-$k$ wire given input vector $Y$ and prior gate values $g : \mathrm{Fin}\,k
\to \mathbb{C}$. -/
def ArithWire.evalWith {N k : ℕ} (Y : Fin N → ℂ) (g : Fin k → ℂ) : ArithWire N k → ℂ
  | .const c => c
  | .input t => Y t
  | .gate j => g j

@[simp]
theorem ArithWire.evalWith_const {N k : ℕ} (Y : Fin N → ℂ) (g : Fin k → ℂ) (c : ℂ) :
    ArithWire.evalWith Y g (.const c) = c := by rfl

@[simp]
theorem ArithWire.evalWith_input {N k : ℕ} (Y : Fin N → ℂ) (g : Fin k → ℂ) (t : Fin N) :
    ArithWire.evalWith Y g (.input t) = Y t := by rfl

@[simp]
theorem ArithWire.evalWith_gate {N k : ℕ} (Y : Fin N → ℂ) (g : Fin k → ℂ) (j : Fin k) :
    ArithWire.evalWith Y g (.gate j) = g j := by rfl

/-- Evaluates a stage-$k$ binary arithmetic gate given input vector $Y$ and prior gate values. -/
def ArithGate.evalWith {N k : ℕ} (Y : Fin N → ℂ) (g : Fin k → ℂ) : ArithGate N k → ℂ
  | .add w₁ w₂ => w₁.evalWith Y g + w₂.evalWith Y g
  | .sub w₁ w₂ => w₁.evalWith Y g - w₂.evalWith Y g
  | .mul w₁ w₂ => w₁.evalWith Y g * w₂.evalWith Y g

@[simp]
theorem ArithGate.evalWith_add {N k : ℕ} (Y : Fin N → ℂ) (g : Fin k → ℂ)
    (w₁ w₂ : ArithWire N k) :
    ArithGate.evalWith Y g (.add w₁ w₂) = w₁.evalWith Y g + w₂.evalWith Y g := by rfl

@[simp]
theorem ArithGate.evalWith_sub {N k : ℕ} (Y : Fin N → ℂ) (g : Fin k → ℂ)
    (w₁ w₂ : ArithWire N k) :
    ArithGate.evalWith Y g (.sub w₁ w₂) = w₁.evalWith Y g - w₂.evalWith Y g := by rfl

@[simp]
theorem ArithGate.evalWith_mul {N k : ℕ} (Y : Fin N → ℂ) (g : Fin k → ℂ)
    (w₁ w₂ : ArithWire N k) :
    ArithGate.evalWith Y g (.mul w₁ w₂) = w₁.evalWith Y g * w₂.evalWith Y g := by rfl

/-- Recursive gate-value helper for `ArithCircuit`, returning `0` for indices `k ≥ C.size`. -/
def ArithCircuit.gateValAux {N : ℕ} (C : ArithCircuit N) (Y : Fin N → ℂ) (k : ℕ) : ℂ :=
  if hk : k < C.size then
    (C.gates ⟨k, hk⟩).evalWith Y (fun j : Fin k ↦ C.gateValAux Y j.val)
  else 0
termination_by k
decreasing_by
  exact j.isLt

/-- Value computed at gate `k : Fin C.size` of `C` on input `Y`. -/
def ArithCircuit.gateVal {N : ℕ} (C : ArithCircuit N) (Y : Fin N → ℂ) (k : Fin C.size) : ℂ :=
  C.gateValAux Y k.val

@[simp]
theorem ArithCircuit.gateVal_apply {N : ℕ} (C : ArithCircuit N) (Y : Fin N → ℂ)
    (k : Fin C.size) :
    C.gateVal Y k = C.gateValAux Y k.val := by rfl

/-- Value carried by stage-$k$ wire `w` of `C` on input `Y`. -/
def ArithCircuit.wireVal {N : ℕ} (C : ArithCircuit N) (Y : Fin N → ℂ) {k : ℕ}
    (w : ArithWire N k) : ℂ :=
  w.evalWith Y (fun j : Fin k ↦ C.gateValAux Y j.val)

/-- Output vector in `Fin N → ℂ` computed by `C` on input `Y`. -/
def ArithCircuit.eval {N : ℕ} (C : ArithCircuit N) (Y : Fin N → ℂ) (k : Fin N) : ℂ :=
  C.wireVal Y (C.output k)

/-- Definitional equality for `ArithCircuit.eval`. -/
theorem ArithCircuit.eval_def {N : ℕ} (C : ArithCircuit N) (Y : Fin N → ℂ) :
    C.eval Y = fun k : Fin N ↦ C.wireVal Y (C.output k) := by rfl

@[simp, grind =]
theorem ArithCircuit.eval_apply {N : ℕ} (C : ArithCircuit N) (Y : Fin N → ℂ) (k : Fin N) :
    C.eval Y k = C.wireVal Y (C.output k) := by rfl

@[simp]
theorem ArithCircuit.wireVal_const {N : ℕ} (C : ArithCircuit N) (Y : Fin N → ℂ)
    {k : ℕ} (c : ℂ) :
    C.wireVal Y (.const c : ArithWire N k) = c := by rfl

@[simp]
theorem ArithCircuit.wireVal_input {N : ℕ} (C : ArithCircuit N) (Y : Fin N → ℂ)
    {k : ℕ} (t : Fin N) :
    C.wireVal Y (.input t : ArithWire N k) = Y t := by rfl

@[simp]
theorem ArithCircuit.wireVal_gate {N : ℕ} (C : ArithCircuit N) (Y : Fin N → ℂ)
    {k : ℕ} (j : Fin k) :
    C.wireVal Y (.gate j : ArithWire N k) = C.gateValAux Y j.val := by rfl

theorem ArithCircuit.gateValAux_of_lt {N : ℕ} (C : ArithCircuit N) (Y : Fin N → ℂ)
    {k : ℕ} (hk : k < C.size) :
    C.gateValAux Y k =
      (C.gates ⟨k, hk⟩).evalWith Y (fun j : Fin k ↦ C.gateValAux Y j.val) := by
  rw [ArithCircuit.gateValAux, dite_eq_left hk]

/-- Predicate testing whether an arithmetic gate is a multiplication gate. -/
def ArithGate.isMul {N k : ℕ} : ArithGate N k → Bool
  | .add _ _ => false
  | .sub _ _ => false
  | .mul _ _ => true

@[simp]
theorem ArithGate.isMul_add {N k : ℕ} (w₁ w₂ : ArithWire N k) :
    (ArithGate.add w₁ w₂).isMul = false := by rfl

@[simp]
theorem ArithGate.isMul_sub {N k : ℕ} (w₁ w₂ : ArithWire N k) :
    (ArithGate.sub w₁ w₂).isMul = false := by rfl

@[simp]
theorem ArithGate.isMul_mul {N k : ℕ} (w₁ w₂ : ArithWire N k) :
    (ArithGate.mul w₁ w₂).isMul = true := by rfl

/-- Predicate testing whether an arithmetic gate is an addition gate. -/
def ArithGate.isAdd {N k : ℕ} : ArithGate N k → Bool
  | .add _ _ => true
  | .sub _ _ => false
  | .mul _ _ => false

@[simp]
theorem ArithGate.isAdd_add {N k : ℕ} (w₁ w₂ : ArithWire N k) :
    (ArithGate.add w₁ w₂).isAdd = true := by rfl

@[simp]
theorem ArithGate.isAdd_sub {N k : ℕ} (w₁ w₂ : ArithWire N k) :
    (ArithGate.sub w₁ w₂).isAdd = false := by rfl

@[simp]
theorem ArithGate.isAdd_mul {N k : ℕ} (w₁ w₂ : ArithWire N k) :
    (ArithGate.mul w₁ w₂).isAdd = false := by rfl

/-- Predicate testing whether an arithmetic gate is a subtraction gate. -/
def ArithGate.isSub {N k : ℕ} : ArithGate N k → Bool
  | .add _ _ => false
  | .sub _ _ => true
  | .mul _ _ => false

@[simp]
theorem ArithGate.isSub_add {N k : ℕ} (w₁ w₂ : ArithWire N k) :
    (ArithGate.add w₁ w₂).isSub = false := by rfl

@[simp]
theorem ArithGate.isSub_sub {N k : ℕ} (w₁ w₂ : ArithWire N k) :
    (ArithGate.sub w₁ w₂).isSub = true := by rfl

@[simp]
theorem ArithGate.isSub_mul {N k : ℕ} (w₁ w₂ : ArithWire N k) :
    (ArithGate.mul w₁ w₂).isSub = false := by rfl

/-- Number of complex multiplication gates in `C`. -/
def ArithCircuit.mulCount {N : ℕ} (C : ArithCircuit N) : ℕ :=
  (Finset.univ.filter fun k : Fin C.size ↦ (C.gates k).isMul).card

/-- Definitional equality for `ArithCircuit.mulCount`. -/
theorem ArithCircuit.mulCount_def {N : ℕ} (C : ArithCircuit N) :
    C.mulCount = (Finset.univ.filter fun k : Fin C.size ↦ (C.gates k).isMul).card := by rfl

/-- Number of complex addition gates in `C`. -/
def ArithCircuit.addCount {N : ℕ} (C : ArithCircuit N) : ℕ :=
  (Finset.univ.filter fun k : Fin C.size ↦ (C.gates k).isAdd).card

/-- Definitional equality for `ArithCircuit.addCount`. -/
theorem ArithCircuit.addCount_def {N : ℕ} (C : ArithCircuit N) :
    C.addCount = (Finset.univ.filter fun k : Fin C.size ↦ (C.gates k).isAdd).card := by rfl

/-- Number of complex subtraction gates in `C`. -/
def ArithCircuit.subCount {N : ℕ} (C : ArithCircuit N) : ℕ :=
  (Finset.univ.filter fun k : Fin C.size ↦ (C.gates k).isSub).card

/-- Definitional equality for `ArithCircuit.subCount`. -/
theorem ArithCircuit.subCount_def {N : ℕ} (C : ArithCircuit N) :
    C.subCount = (Finset.univ.filter fun k : Fin C.size ↦ (C.gates k).isSub).card := by rfl

/-- Total binary gate count splits into complex additions, subtractions, and multiplications. -/
theorem ArithCircuit.addCount_add_subCount_add_mulCount {N : ℕ} (C : ArithCircuit N) :
    C.addCount + C.subCount + C.mulCount = C.size := by
  rw [ArithCircuit.addCount_def, ArithCircuit.subCount_def, ArithCircuit.mulCount_def]
  have hdisj₁ : Disjoint
      (Finset.univ.filter fun k : Fin C.size ↦ (C.gates k).isAdd)
      (Finset.univ.filter fun k : Fin C.size ↦ (C.gates k).isSub) := by
    rw [Finset.disjoint_filter]
    intro k _ h₁
    cases hg : C.gates k <;> simp [hg] at h₁ ⊢
  have hdisj₂ : Disjoint
      ((Finset.univ.filter fun k : Fin C.size ↦ (C.gates k).isAdd) ∪
        (Finset.univ.filter fun k : Fin C.size ↦ (C.gates k).isSub))
      (Finset.univ.filter fun k : Fin C.size ↦ (C.gates k).isMul) := by
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
    cases hg : C.gates k <;> simp [hg] at hk₁ hk₂
  have hunion :
      ((Finset.univ.filter fun k : Fin C.size ↦ (C.gates k).isAdd) ∪
        (Finset.univ.filter fun k : Fin C.size ↦ (C.gates k).isSub)) ∪
      (Finset.univ.filter fun k : Fin C.size ↦ (C.gates k).isMul) = Finset.univ := by
    ext k
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases C.gates k <;> simp
  rw [← Finset.card_union_of_disjoint hdisj₁, ← Finset.card_union_of_disjoint hdisj₂, hunion,
    Finset.card_fin]

/-- Primary input coordinates directly referenced by wire `w`. -/
def ArithWire.inputs {N k : ℕ} : ArithWire N k → Finset (Fin N)
  | .const _ => ∅
  | .input t => {t}
  | .gate _ => ∅

@[simp]
theorem ArithWire.inputs_const {N k : ℕ} (c : ℂ) :
    (ArithWire.const c : ArithWire N k).inputs = ∅ := by rfl

@[simp]
theorem ArithWire.inputs_input {N k : ℕ} (t : Fin N) :
    (ArithWire.input t : ArithWire N k).inputs = {t} := by rfl

@[simp]
theorem ArithWire.inputs_gate {N k : ℕ} (j : Fin k) :
    (ArithWire.gate j : ArithWire N k).inputs = ∅ := by rfl

/-- Primary input coordinates directly referenced by the two input wires of gate `g`. -/
def ArithGate.inputs {N k : ℕ} : ArithGate N k → Finset (Fin N)
  | .add w₁ w₂ => w₁.inputs ∪ w₂.inputs
  | .sub w₁ w₂ => w₁.inputs ∪ w₂.inputs
  | .mul w₁ w₂ => w₁.inputs ∪ w₂.inputs

@[simp]
theorem ArithGate.inputs_add {N k : ℕ} (w₁ w₂ : ArithWire N k) :
    (ArithGate.add w₁ w₂).inputs = w₁.inputs ∪ w₂.inputs := by rfl

@[simp]
theorem ArithGate.inputs_sub {N k : ℕ} (w₁ w₂ : ArithWire N k) :
    (ArithGate.sub w₁ w₂).inputs = w₁.inputs ∪ w₂.inputs := by rfl

@[simp]
theorem ArithGate.inputs_mul {N k : ℕ} (w₁ w₂ : ArithWire N k) :
    (ArithGate.mul w₁ w₂).inputs = w₁.inputs ∪ w₂.inputs := by rfl

/-- Set of all primary input coordinates referenced by any gate or output wire of `C`. -/
def ArithCircuit.referencedInputs {N : ℕ} (C : ArithCircuit N) : Finset (Fin N) :=
  (Finset.univ.biUnion fun k : Fin C.size ↦ (C.gates k).inputs) ∪
    (Finset.univ.biUnion fun k : Fin N ↦ (C.output k).inputs)

/-- Definitional equality for `ArithCircuit.referencedInputs`. -/
theorem ArithCircuit.referencedInputs_def {N : ℕ} (C : ArithCircuit N) :
    C.referencedInputs =
      (Finset.univ.biUnion fun k : Fin C.size ↦ (C.gates k).inputs) ∪
        (Finset.univ.biUnion fun k : Fin N ↦ (C.output k).inputs) := by rfl

/-- Number of primary input wire occurrences (`0` or `1`) on a wire `w`. -/
def ArithWire.inputReads {N k : ℕ} : ArithWire N k → ℕ
  | .const _ => 0
  | .input _ => 1
  | .gate _ => 0

@[simp]
theorem ArithWire.inputReads_const {N k : ℕ} (c : ℂ) :
    (ArithWire.const c : ArithWire N k).inputReads = 0 := by rfl

@[simp]
theorem ArithWire.inputReads_input {N k : ℕ} (t : Fin N) :
    (ArithWire.input t : ArithWire N k).inputReads = 1 := by rfl

@[simp]
theorem ArithWire.inputReads_gate {N k : ℕ} (j : Fin k) :
    (ArithWire.gate j : ArithWire N k).inputReads = 0 := by rfl

/-- Number of primary input wire occurrences (`≤ 2`) on a binary gate `g`. -/
def ArithGate.inputReads {N k : ℕ} : ArithGate N k → ℕ
  | .add w₁ w₂ => w₁.inputReads + w₂.inputReads
  | .sub w₁ w₂ => w₁.inputReads + w₂.inputReads
  | .mul w₁ w₂ => w₁.inputReads + w₂.inputReads

@[simp]
theorem ArithGate.inputReads_add {N k : ℕ} (w₁ w₂ : ArithWire N k) :
    (ArithGate.add w₁ w₂).inputReads = w₁.inputReads + w₂.inputReads := by rfl

@[simp]
theorem ArithGate.inputReads_sub {N k : ℕ} (w₁ w₂ : ArithWire N k) :
    (ArithGate.sub w₁ w₂).inputReads = w₁.inputReads + w₂.inputReads := by rfl

@[simp]
theorem ArithGate.inputReads_mul {N k : ℕ} (w₁ w₂ : ArithWire N k) :
    (ArithGate.mul w₁ w₂).inputReads = w₁.inputReads + w₂.inputReads := by rfl

/-- Total primary input wire occurrences across all gates and output wires of `C`. -/
def ArithCircuit.inputReads {N : ℕ} (C : ArithCircuit N) : ℕ :=
  (∑ k : Fin C.size, (C.gates k).inputReads) + (∑ k : Fin N, (C.output k).inputReads)

/-- Definitional equality for `ArithCircuit.inputReads`. -/
theorem ArithCircuit.inputReads_def {N : ℕ} (C : ArithCircuit N) :
    C.inputReads =
      (∑ k : Fin C.size, (C.gates k).inputReads) + (∑ k : Fin N, (C.output k).inputReads) := by
  rfl

private lemma ArithWire.card_inputs_le_inputReads {N k : ℕ} (w : ArithWire N k) :
    w.inputs.card ≤ w.inputReads := by
  cases w <;> simp

private lemma ArithGate.card_inputs_le_inputReads {N k : ℕ} (g : ArithGate N k) :
    g.inputs.card ≤ g.inputReads := by
  cases g with
  | add w₁ w₂ | sub w₁ w₂ | mul w₁ w₂ =>
    exact (Finset.card_union_le w₁.inputs w₂.inputs).trans
      (Nat.add_le_add w₁.card_inputs_le_inputReads w₂.card_inputs_le_inputReads)

private lemma ArithWire.inputReads_le_one {N k : ℕ} (w : ArithWire N k) :
    w.inputReads ≤ 1 := by
  cases w <;> simp

private lemma ArithGate.inputReads_le_two {N k : ℕ} (g : ArithGate N k) :
    g.inputReads ≤ 2 := by
  cases g with
  | add w₁ w₂ | sub w₁ w₂ | mul w₁ w₂ =>
    exact Nat.add_le_add w₁.inputReads_le_one w₂.inputReads_le_one

/-- The number of distinct input coordinates referenced by `C` is at most `C.inputReads`. -/
theorem ArithCircuit.referencedInputs_card_le_inputReads {N : ℕ} (C : ArithCircuit N) :
    C.referencedInputs.card ≤ C.inputReads := by
  rw [ArithCircuit.referencedInputs_def, ArithCircuit.inputReads_def]
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · exact Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun k _ ↦ (C.gates k).card_inputs_le_inputReads)
  · exact Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun k _ ↦ (C.output k).card_inputs_le_inputReads)

/-- Upper bound `C.inputReads ≤ 2 * C.size + N` on input wire reads in terms of gate count. -/
theorem ArithCircuit.inputReads_le {N : ℕ} (C : ArithCircuit N) :
    C.inputReads ≤ 2 * C.size + N := by
  rw [ArithCircuit.inputReads_def]
  refine Nat.add_le_add ?_ ?_
  · calc ∑ _k : Fin C.size, (C.gates _k).inputReads
        ≤ ∑ _k : Fin C.size, 2 := Finset.sum_le_sum fun k _ ↦ (C.gates k).inputReads_le_two
      _ = 2 * C.size := by simp [Nat.mul_comm]
  · calc ∑ _k : Fin N, (C.output _k).inputReads
        ≤ ∑ _k : Fin N, 1 := Finset.sum_le_sum fun k _ ↦ (C.output k).inputReads_le_one
      _ = N := by simp

/-- If an input coordinate `t₀` is not in `C.referencedInputs`, modifying `Y` at `t₀` leaves
`C.eval Y` unchanged. -/
theorem ArithCircuit.eval_update_of_notMem_referencedInputs {N : ℕ} (C : ArithCircuit N)
    (Y : Fin N → ℂ) {t₀ : Fin N} (ht₀ : t₀ ∉ C.referencedInputs) (z : ℂ) :
    C.eval (Function.update Y t₀ z) = C.eval Y := by
  classical
  have hgate : ∀ k : ℕ, C.gateValAux (Function.update Y t₀ z) k = C.gateValAux Y k := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hk : k < C.size
      · rw [C.gateValAux_of_lt _ hk, C.gateValAux_of_lt _ hk]
        have hnotg : t₀ ∉ (C.gates ⟨k, hk⟩).inputs := by
          intro hmem
          exact ht₀ (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨⟨k, hk⟩, Finset.mem_univ _, hmem⟩))
        have hwire : ∀ w : ArithWire N k, t₀ ∉ w.inputs →
            w.evalWith (Function.update Y t₀ z)
              (fun j : Fin k ↦ C.gateValAux (Function.update Y t₀ z) j.val) =
            w.evalWith Y (fun j : Fin k ↦ C.gateValAux Y j.val) := by
          intro w hw
          cases w with
          | const c => rfl
          | input t =>
            have hne : t ≠ t₀ := by
              intro heq
              apply hw
              rw [heq]
              exact Finset.mem_singleton_self t₀
            exact Function.update_of_ne hne z Y
          | gate j => exact ih j.val j.isLt
        cases hg : C.gates ⟨k, hk⟩ with
        | add w₁ w₂ =>
          rw [hg] at hnotg
          simp only [ArithGate.inputs_add, Finset.mem_union, not_or] at hnotg
          simp only [ArithGate.evalWith_add, hwire w₁ hnotg.1, hwire w₂ hnotg.2]
        | sub w₁ w₂ =>
          rw [hg] at hnotg
          simp only [ArithGate.inputs_sub, Finset.mem_union, not_or] at hnotg
          simp only [ArithGate.evalWith_sub, hwire w₁ hnotg.1, hwire w₂ hnotg.2]
        | mul w₁ w₂ =>
          rw [hg] at hnotg
          simp only [ArithGate.inputs_mul, Finset.mem_union, not_or] at hnotg
          simp only [ArithGate.evalWith_mul, hwire w₁ hnotg.1, hwire w₂ hnotg.2]
      · rw [ArithCircuit.gateValAux, dite_eq_right hk,
          ArithCircuit.gateValAux, dite_eq_right hk]
  ext k
  rw [ArithCircuit.eval, ArithCircuit.eval, ArithCircuit.wireVal, ArithCircuit.wireVal]
  have hnotout : t₀ ∉ (C.output k).inputs := by
    intro hmem
    exact ht₀ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hmem⟩))
  cases ho : C.output k with
  | const c => rfl
  | input t =>
    have hne : t ≠ t₀ := by
      intro heq
      apply hnotout
      rw [ho, heq]
      exact Finset.mem_singleton_self t₀
    exact Function.update_of_ne hne z Y
  | gate j => exact hgate j.val

/-- Every straight-line circuit `C` that computes an injective map `F : (Fin N → ℂ) → (Fin N → ℂ)`
must reference every input coordinate `t₀ : Fin N`. -/
theorem ArithCircuit.referencedInputs_eq_univ_of_injective {N : ℕ} (C : ArithCircuit N)
    {F : (Fin N → ℂ) → (Fin N → ℂ)} (heval : ∀ Y, C.eval Y = F Y)
    (hinj : Function.Injective F) :
    C.referencedInputs = Finset.univ := by
  classical
  ext t₀
  simp only [Finset.mem_univ, iff_true]
  by_contra ht₀
  have hupd := C.eval_update_of_notMem_referencedInputs 0 ht₀ 1
  rw [heval, heval] at hupd
  have heq := congrFun (hinj hupd) t₀
  simp at heq

/-- Any straight-line circuit over $\mathbb{C}$ computing the exact $N$-point DFT `dftFin N` must
reference all $N$ input coordinates. -/
theorem ArithCircuit.referencedInputs_eq_univ_of_eval_eq_dftFin (N : ℕ) [NeZero N]
    (C : ArithCircuit N) (heval : ∀ Y : Fin N → ℂ, C.eval Y = dftFin N Y) :
    C.referencedInputs = Finset.univ := by
  refine C.referencedInputs_eq_univ_of_injective heval fun Y₁ Y₂ h ↦ ?_
  calc Y₁ = (N : ℂ)⁻¹ • unnormalizedIDFTFin N (dftFin N Y₁) :=
        (inv_smul_unnormalizedIDFTFin_dftFin N Y₁).symm
    _ = (N : ℂ)⁻¹ • unnormalizedIDFTFin N (dftFin N Y₂) := by rw [h]
    _ = Y₂ := inv_smul_unnormalizedIDFTFin_dftFin N Y₂

/-- Unconditional $\Omega(N)$ input-read lower bound: any straight-line circuit over $\mathbb{C}$
computing `dftFin N` performs at least $N$ primary input reads (`N ≤ C.inputReads`). -/
theorem ArithCircuit.inputReads_ge_of_eval_eq_dftFin (N : ℕ) [NeZero N]
    (C : ArithCircuit N) (heval : ∀ Y : Fin N → ℂ, C.eval Y = dftFin N Y) :
    N ≤ C.inputReads := by
  calc N = (Finset.univ : Finset (Fin N)).card := (Finset.card_fin N).symm
    _ = C.referencedInputs.card := by
        rw [C.referencedInputs_eq_univ_of_eval_eq_dftFin N heval]
    _ ≤ C.inputReads := C.referencedInputs_card_le_inputReads

/-- Any straight-line circuit over $\mathbb{C}$ computing the exact unnormalized $N$-point IDFT
`unnormalizedIDFTFin N` must reference all $N$ input coordinates. -/
theorem ArithCircuit.referencedInputs_eq_univ_of_eval_eq_unnormalizedIDFTFin (N : ℕ) [NeZero N]
    (C : ArithCircuit N) (heval : ∀ X : Fin N → ℂ, C.eval X = unnormalizedIDFTFin N X) :
    C.referencedInputs = Finset.univ := by
  refine C.referencedInputs_eq_univ_of_injective heval fun X₁ X₂ h ↦ ?_
  calc X₁ = (N : ℂ)⁻¹ • dftFin N (unnormalizedIDFTFin N X₁) :=
        (inv_smul_dftFin_unnormalizedIDFTFin N X₁).symm
    _ = (N : ℂ)⁻¹ • dftFin N (unnormalizedIDFTFin N X₂) := by rw [h]
    _ = X₂ := inv_smul_dftFin_unnormalizedIDFTFin N X₂

/-- Unconditional $\Omega(N)$ input-read lower bound: any straight-line circuit over $\mathbb{C}$
computing `unnormalizedIDFTFin N` performs at least $N$ primary input reads (`N ≤ C.inputReads`). -/
theorem ArithCircuit.inputReads_ge_of_eval_eq_unnormalizedIDFTFin (N : ℕ) [NeZero N]
    (C : ArithCircuit N) (heval : ∀ X : Fin N → ℂ, C.eval X = unnormalizedIDFTFin N X) :
    N ≤ C.inputReads := by
  calc N = (Finset.univ : Finset (Fin N)).card := (Finset.card_fin N).symm
    _ = C.referencedInputs.card := by
        rw [C.referencedInputs_eq_univ_of_eval_eq_unnormalizedIDFTFin N heval]
    _ ≤ C.inputReads := C.referencedInputs_card_le_inputReads

/-- For $N \ge 2$, no single primary input wire or complex constant wire can equal the DC component
`(dftFin N Y) 0 = ∑ t, Y t` across all inputs `Y`, so every exact `dftFin N` circuit must contain
at least `(N - 1 + 1) / 2` gates; in fact, evaluating `(dftFin N Y) 0` alone forces `2 * C.size ≥
N - 1` (`N ≤ 2 * C.size + 1`), and since for $N \ge 2$ no output coordinate `k : Fin N` of
`dftFin N` can be a bare `.input` or `.const` wire, every output wire of an exact `dftFin N`
circuit is a `.gate` wire, forcing `N ≤ 2 * C.size`! -/
theorem ArithCircuit.output_is_gate_of_eval_eq_dftFin {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (C : ArithCircuit N) (heval : ∀ Y : Fin N → ℂ, C.eval Y = dftFin N Y) (k : Fin N) :
    ∃ j : Fin C.size, C.output k = .gate j := by
  classical
  cases ho : C.output k with
  | gate j => exact ⟨j, rfl⟩
  | const c =>
    exfalso
    let Y₀ : Fin N → ℂ := 0
    let Y₁ : Fin N → ℂ := fun t ↦ if t = ⟨0, by omega⟩ then 1 else 0
    have he₀ : C.eval Y₀ k = c := by rw [ArithCircuit.eval_apply, ho, ArithCircuit.wireVal_const]
    have he₁ : C.eval Y₁ k = c := by rw [ArithCircuit.eval_apply, ho, ArithCircuit.wireVal_const]
    rw [heval Y₀] at he₀
    rw [heval Y₁] at he₁
    have hz : dftFin N Y₀ k = 0 := congrFun (dftFin_zero N) k
    have h1 : dftFin N Y₁ k = 1 := by
      rw [dftFin_apply_eq_sum_range N Y₁ k.isLt]
      have hsum : ∑ t ∈ Finset.range N,
          (if ht : t < N then
            Y₁ ⟨t, ht⟩ *
              Complex.exp (-2 * ↑Real.pi * Complex.I * ((k.val : ℂ) * (t : ℂ) / (N : ℂ)))
          else 0) =
          ∑ t ∈ Finset.range N, (if t = 0 then (1 : ℂ) else 0) := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have hlt : t < N := Finset.mem_range.mp ht
        rw [dite_eq_left hlt]
        by_cases ht0 : t = 0
        · subst ht0
          simp [Y₁]
        · simp [Y₁, ht0]
      rw [hsum, Finset.sum_ite_eq' (Finset.range N) 0]
      simp [show 0 < N by omega]
    rw [hz] at he₀
    rw [h1] at he₁
    exact one_ne_zero (he₁.trans he₀.symm)
  | input t₀ =>
    exfalso
    let t₁ : Fin N := if t₀.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have ht₁_ne : t₁ ≠ t₀ := by
      intro h
      have hv := congrArg Fin.val h
      by_cases h0 : t₀.val = 0
      · simp [t₁, h0] at hv
      · simp [t₁, h0] at hv
        exact h0 hv.symm
    let Y : Fin N → ℂ := fun t ↦ if t = t₁ then 1 else 0
    have he : C.eval Y k = 0 := by
      rw [ArithCircuit.eval_apply, ho, ArithCircuit.wireVal_input]
      simp [Y, ht₁_ne.symm]
    rw [heval Y] at he
    have hnorm : ‖dftFin N Y k‖ = 1 := by
      rw [dftFin_apply_eq_sum_range N Y k.isLt]
      have hsum : ∑ t ∈ Finset.range N,
          (if ht : t < N then
            Y ⟨t, ht⟩ *
              Complex.exp (-2 * ↑Real.pi * Complex.I * ((k.val : ℂ) * (t : ℂ) / (N : ℂ)))
          else 0) =
          ∑ t ∈ Finset.range N,
            if t = t₁.val then
              Complex.exp (-2 * ↑Real.pi * Complex.I * ((k.val : ℂ) * (t₁.val : ℂ) / (N : ℂ)))
            else 0 := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have hlt : t < N := Finset.mem_range.mp ht
        rw [dite_eq_left hlt]
        by_cases htt : t = t₁.val
        · subst htt
          have hfeq : (⟨t₁.val, hlt⟩ : Fin N) = t₁ := Fin.ext rfl
          simp [Y, hfeq]
        · have hfne : (⟨t, hlt⟩ : Fin N) ≠ t₁ := fun h ↦ htt (Fin.ext_iff.mp h)
          simp [Y, hfne, htt]
      rw [hsum, Finset.sum_ite_eq' (Finset.range N) t₁.val,
        ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr t₁.isLt) h]
      have hexp : (-2 * ↑Real.pi * Complex.I * ((k.val : ℂ) * (t₁.val : ℂ) / (N : ℂ))) =
          ((-2 * Real.pi * ((k.val : ℝ) * (t₁.val : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hexp, Complex.norm_exp_ofReal_mul_I]
    rw [he, norm_zero] at hnorm
    exact zero_ne_one hnorm

/-- Unconditional $\Omega(N)$ binary gate-count lower bound: for every $N \ge 2$, any straight-line
arithmetic circuit over $\mathbb{C}$ computing `dftFin N` has at least $N / 2$ binary gates, i.e.,
`N ≤ 2 * C.size`. -/
theorem ArithCircuit.two_mul_size_ge_of_eval_eq_dftFin {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (C : ArithCircuit N) (heval : ∀ Y : Fin N → ℂ, C.eval Y = dftFin N Y) :
    N ≤ 2 * C.size := by
  have hout0 : ∑ k : Fin N, (C.output k).inputReads = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    obtain ⟨j, hj⟩ := C.output_is_gate_of_eval_eq_dftFin hN heval k
    rw [hj, ArithWire.inputReads_gate]
  calc N ≤ C.inputReads := C.inputReads_ge_of_eval_eq_dftFin N heval
    _ = (∑ k : Fin C.size, (C.gates k).inputReads) + (∑ k : Fin N, (C.output k).inputReads) :=
        C.inputReads_def
    _ = ∑ k : Fin C.size, (C.gates k).inputReads := by rw [hout0, add_zero]
    _ ≤ ∑ _k : Fin C.size, 2 := Finset.sum_le_sum fun k _ ↦ (C.gates k).inputReads_le_two
    _ = 2 * C.size := by simp [Nat.mul_comm]

end AlgebraicCircuits

end Papers.arxiv_2012_07497
