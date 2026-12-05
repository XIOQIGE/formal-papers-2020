module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ankit Garg, Mika Göös, Pritish Kamath,
   Dmitry Sokolov, "Monotone Circuit Lower Bounds from Resolution", toc-v016a013, DOI:
   https://doi.org/10.4086/toc.2020.v016a013. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.toc_v016a013.Defs
public import Papers.toc_v016a013.RectangleLifting
public import Cslib.Computability.Circuit.Basic
public import CslibFrontier.Computability.Circuit.Monotone.Basic
public import CslibFrontier.Computability.Communication.Protocol
import Cslib.Computability.Circuit.Synthesis
import CslibFrontier.Computability.Circuit.Monotone.Synthesis
import CslibFrontier.Computability.Communication.Rectangle
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equivalences between DAG-like models, monotone circuits, and protocols (Section 2)

This module formalizes the model equivalences and simulations stated in Sections 2.1 and 2.2 of
*Monotone Circuit Lower Bounds from Resolution*:

* **Top-down vs. bottom-up duality** (`dualFamily`, `FDAG.toGRefutation`, `GRefutation.toFDAG`,
  `paper.md:52-58`).
* **Equation (2.1)** (`bipartitionEquiv`, `bipartitionSearch`, `rectDAG_bipartition_le_conjDAG`,
  `conjDAG_le_pow_conjWidth`, `paper.md:83-91`):
  `rect-DAG(S') ≤ conj-DAG(S) ≤ (2 n + 1) ^ w(S)`.
* **Monotone circuits ↔ rectangle-DAGs for `mKWSearch`** (`exists_rectDAG_of_monotoneCircuit`,
  `rectDAG_mKWSearch_le_of_monotoneCircuit`, `exists_monotoneCircuit_of_rectDAG`, `paper.md:68`).
* **Communication-protocol `F_c`-DAGs simulated by rectangle-DAGs** (`ProtocolFamily`,
  `rectDAG_le_of_protocolFamily_dag`, `paper.md:70`).
-/

public section

namespace Papers.toc_v016a013

open Finset Cslib.Circuits Cslib.Communication Cslib.Logic.PL

/-! ### Section 2.1: Top-down `F`-DAGs vs. bottom-up `G`-refutations -/

/-- Complement family `G := {Aᶜ | A ∈ F}` pairing top-down `F`-DAGs with bottom-up
`G`-refutations (`paper.md:54`). -/
@[expose] def dualFamily {I : Type*} (F : Set (Set I)) : Set (Set I) :=
  {A | Aᶜ ∈ F}

/-- Every `FDAG` has a valid output `o : O` at node `0`. -/
theorem FDAG.nonempty_output {I O : Type*} {F : Set (Set I)} {S : SearchProblem I O}
    (D : FDAG F S) : Nonempty O := by
  cases hk : D.kind ⟨0, D.size_pos⟩ with
  | leaf o => exact ⟨o⟩
  | internal l _ => exact Fin.elim0 l

/-- Convert a top-down `F`-DAG solving `cnfSearch F` into a bottom-up `dualFamily F`-refutation
of `F` of the exact same size (`paper.md:52-58`). Any empty leaf is relabeled to a clause of `F`. -/
noncomputable def FDAG.toGRefutation {n : ℕ} {Ffam : Set (Set (Fin n → Bool))} {F : CNF (Fin n)}
    (D : FDAG Ffam (cnfSearch F)) : GRefutation (dualFamily Ffam) F := by
  classical
  have htot := D.isTotal (fun _ => false)
  let c₀ : Clause (Fin n) := htot.choose
  have hc₀ : c₀ ∈ F := htot.choose_spec.1
  exact {
    size := D.size
    root := D.root
    line := fun v => (D.feasible v)ᶜ
    mem_family := fun v => by
      change ((D.feasible v)ᶜ)ᶜ ∈ Ffam
      rw [compl_compl]
      exact D.mem_family v
    root_eq := by rw [D.root_eq, Set.compl_univ]
    kind := fun v => match D.kind v with
      | .leaf c => .leaf (if c ∈ F then c else c₀)
      | .internal l r => .internal l r
    internal_sound := fun v l r hk z hz => by
      cases hkv : D.kind v with
      | leaf c => simp [hkv] at hk
      | internal l' r' =>
        simp only [hkv, NodeKind.internal.injEq] at hk
        rcases hk with ⟨rfl, rfl⟩
        intro hmem
        rcases D.internal_subset v l' r' hkv hmem with hl | hr
        · exact hz.1 hl
        · exact hz.2 hr
    leaf_sound := fun v c hk => by
      cases hkv : D.kind v with
      | internal _ _ => simp [hkv] at hk
      | leaf c' =>
        simp only [hkv, NodeKind.leaf.injEq] at hk
        subst hk
        have hleaf := D.leaf_subset v c' hkv
        by_cases hc' : c' ∈ F
        · simp only [hc', ↓reduceIte]
          refine ⟨trivial, fun z hz hmem => ?_⟩
          have hfalse := (hleaf hmem).2
          rw [hz] at hfalse
          cases hfalse
        · simp only [hc', ↓reduceIte]
          refine ⟨hc₀, fun z _ hmem => hc' (hleaf hmem).1⟩
  }

/-- Convert a bottom-up `G`-refutation of `F` into a top-down `dualFamily G`-DAG solving
`cnfSearch F` of the exact same size (`paper.md:52-58`). -/
def GRefutation.toFDAG {n : ℕ} {G : Set (Set (Fin n → Bool))} {F : CNF (Fin n)}
    (R : GRefutation G F) : FDAG (dualFamily G) (cnfSearch F) where
  size := R.size
  root := R.root
  feasible v := (R.line v)ᶜ
  mem_family v := by
    change ((R.line v)ᶜ)ᶜ ∈ G
    rw [compl_compl]
    exact R.mem_family v
  root_eq := by rw [R.root_eq, Set.compl_empty]
  kind := R.kind
  internal_subset v l r hk z hz := by
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have hl : z ∈ R.line ⟨l.val, l.isLt.trans v.isLt⟩ := by simpa using hnot.1
    have hr : z ∈ R.line ⟨r.val, r.isLt.trans v.isLt⟩ := by simpa using hnot.2
    exact hz (R.internal_sound v l r hk ⟨hl, hr⟩)
  leaf_subset v c hk z hz := by
    obtain ⟨hcF, hsub⟩ := R.leaf_sound v c hk
    refine ⟨hcF, ?_⟩
    cases hcz : c.eval z
    · rfl
    · exact absurd (hsub hcz) hz

/-! ### Bipartitions and Equation (2.1) -/

/-- Reassemble a bipartitioned assignment `(x, y) ∈ {0, 1}^{n₁} × {0, 1}^{n₂}` along an
equivalence `e : Fin n₁ ⊕ Fin n₂ ≃ Fin n`. -/
@[expose] def bipartitionEquiv {n n₁ n₂ : ℕ} (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n) :
    ((Fin n₁ → Bool) × (Fin n₂ → Bool)) ≃ (Fin n → Bool) where
  toFun p i := (e.symm i).elim p.1 p.2
  invFun z := (fun i => z (e (.inl i)), fun j => z (e (.inr j)))
  left_inv p := by ext i <;> simp
  right_inv z := by
    funext i
    rcases h : e.symm i with a | b
    · have hi : e (.inl a) = i := by rw [← h, e.apply_symm_apply]
      dsimp only; rw [h]; simpa using congrArg z hi
    · have hi : e (.inr b) = i := by rw [← h, e.apply_symm_apply]
      dsimp only; rw [h]; simpa using congrArg z hi

/-- Evaluating `bipartitionEquiv e (x, y)` on a left-party coordinate returns `x i`. -/
@[simp] theorem bipartitionEquiv_apply_inl {n n₁ n₂ : ℕ} (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n)
    (x : Fin n₁ → Bool) (y : Fin n₂ → Bool) (i : Fin n₁) :
    bipartitionEquiv e (x, y) (e (.inl i)) = x i := by
  simp [bipartitionEquiv]

/-- Evaluating `bipartitionEquiv e (x, y)` on a right-party coordinate returns `y j`. -/
@[simp] theorem bipartitionEquiv_apply_inr {n n₁ n₂ : ℕ} (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n)
    (x : Fin n₁ → Bool) (y : Fin n₂ → Bool) (j : Fin n₂) :
    bipartitionEquiv e (x, y) (e (.inr j)) = y j := by
  simp [bipartitionEquiv]

/-- Two-party version `S'` of an `n`-bit search problem `S` under bipartition
`e : Fin n₁ ⊕ Fin n₂ ≃ Fin n` (`paper.md:83`). -/
@[expose] def bipartitionSearch {n n₁ n₂ : ℕ} {O : Type*} (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n)
    (S : SearchProblem (Fin n → Bool) O) :
    SearchProblem ((Fin n₁ → Bool) × (Fin n₂ → Bool)) O :=
  fun p o => S (bipartitionEquiv e p) o

theorem isTotal_bipartitionSearch {n n₁ n₂ : ℕ} {O : Type*} (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n)
    {S : SearchProblem (Fin n → Bool) O} (hS : IsTotal S) :
    IsTotal (bipartitionSearch e S) :=
  fun p => hS (bipartitionEquiv e p)

/-- Pulling back any conjunction along a variable bipartition yields a combinatorial rectangle. -/
theorem conjunction_preimage_mem_rectangles {n n₁ n₂ : ℕ} (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n)
    {A : Set (Fin n → Bool)} (hA : A ∈ Conjunctions n) :
    (bipartitionEquiv e) ⁻¹' A ∈ Rectangles (Fin n₁ → Bool) (Fin n₂ → Bool) := by
  rcases hA with rfl | ⟨ρ, _, rfl⟩
  · exact ⟨∅, ∅, by simp⟩
  · refine ⟨{x | ∀ (i : Fin n₁) (b : Bool), ρ (e (.inl i)) = some b → x i = b},
      {y | ∀ (j : Fin n₂) (b : Bool), ρ (e (.inr j)) = some b → y j = b}, ?_⟩
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, PartialAssign.mem_subcube_iff, Set.mem_prod,
      Set.mem_ofPred_eq, bipartitionEquiv, Equiv.coe_fn_mk]
    constructor
    · intro h
      refine ⟨fun i b hi => ?_, fun j b hj => ?_⟩
      · simpa using h (e (.inl i)) b hi
      · simpa using h (e (.inr j)) b hj
    · rintro ⟨hx, hy⟩ k b hk
      rcases h : e.symm k with i | j
      · have hk' : e (.inl i) = k := by rw [← h, e.apply_symm_apply]
        exact hx i b (hk'.symm ▸ hk)
      · have hk' : e (.inr j) = k := by rw [← h, e.apply_symm_apply]
        exact hy j b (hk'.symm ▸ hk)

/-- **Equation (2.1), first inequality** (`paper.md:87`): for any variable bipartition `e`,
`rect-DAG(S') ≤ conj-DAG(S)`. -/
theorem rectDAG_bipartition_le_conjDAG {n n₁ n₂ : ℕ} {O : Type*} (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n)
    {S : SearchProblem (Fin n → Bool) O} (hS : IsTotal S) :
    rectDAG (bipartitionSearch e S) ≤ conjDAG S := by
  obtain ⟨D, hD⟩ := exists_conjDAG_eq (exists_conjDAG_of_isTotal hS)
  rw [← hD]
  exact rectDAG_le_of_dag
    (D.comap (bipartitionEquiv e) id (fun _ hA => conjunction_preimage_mem_rectangles e hA)
      (fun _ _ h => h))

/-- **Equation (2.1), second inequality** (`paper.md:87`):
`conj-DAG(S) ≤ (2 * n + 1) ^ w(S)`. -/
theorem conjDAG_le_pow_conjWidth {n : ℕ} {O : Type*} {S : SearchProblem (Fin n → Bool) O}
    (hS : IsTotal S) :
    conjDAG S ≤ (2 * n + 1) ^ conjWidth S := by
  obtain ⟨D0⟩ := exists_conjDAG_of_conjWidth hS
  obtain ⟨D, hDsize, _⟩ := exists_dedup_conjDAG D0
  exact (conjDAG_le_of_dag (D.monoFamily (conjunctionsOfWidth_subset_conjunctions n _))).trans
    hDsize

/-! ### Monotone circuits ↔ rectangle-DAGs for `mKWSearch` (`paper.md:68`) -/

/-- Index mapping input wires `0 .. n-1` and gate wires `n .. n+g-1` into `Fin (n + g)`. -/
private def wireIndex {n g : ℕ} : Wire n g → Fin (n + g)
  | .input i => ⟨i.val, by omega⟩
  | .gate k => ⟨n + k.val, by omega⟩

/-- From a monotone circuit `C` computing a Boolean function `f` (`0 < n`), construct a
rectangle-DAG solving `mKWSearch f` of size `n + C.size` (`paper.md:68`). -/
theorem exists_rectDAG_of_monotoneCircuit {n : ℕ} (hn : 0 < n) {f : (Fin n → Bool) → Bool}
    (C : Circuit Monotone.signature n 1) (hC : C.Computes Monotone.interpretation (single f)) :
    ∃ D : FDAG (Rectangles {x : Fin n → Bool // f x = true} {y : Fin n → Bool // f y = false})
        (mKWSearch f), D.size = n + C.size := by
  let U := {x : Fin n → Bool // f x = true}
  let V := {y : Fin n → Bool // f y = false}
  let wireAt (v : Fin (n + C.size)) : Wire n C.size :=
    if h : v.val < n then .input ⟨v.val, h⟩ else .gate ⟨v.val - n, by omega⟩
  have hwireIndex (w : Wire n C.size) : wireAt (wireIndex w) = w := by
    cases w with
    | input i => simp [wireAt, wireIndex, i.isLt]
    | gate k =>
      have hnot : ¬ n + k.val < n := by omega
      simp [wireAt, wireIndex, hnot]
  let val (v : Fin (n + C.size)) (z : Fin n → Bool) : Bool :=
    C.program.trace Monotone.interpretation z (wireAt v)
  let feas (v : Fin (n + C.size)) : Set (U × V) :=
    {x : U | val v x.1 = true} ×ˢ {y : V | val v y.1 = false}
  have hgate_line : ∀ (k : Fin C.size),
      ∃ l : Line Monotone.signature n k.val,
        ∀ z : Fin n → Bool,
          C.program.eval Monotone.interpretation z k =
            l.eval Monotone.interpretation z (fun j => C.program.eval Monotone.interpretation z
              ⟨j.val, j.isLt.trans k.isLt⟩) := by
    suffices h : ∀ (g : ℕ) (p : Program Monotone.signature n g) (k : Fin g),
        ∃ l : Line Monotone.signature n k.val,
          ∀ z : Fin n → Bool,
            p.eval Monotone.interpretation z k =
              l.eval Monotone.interpretation z (fun j => p.eval Monotone.interpretation z
                ⟨j.val, j.isLt.trans k.isLt⟩) from h C.size C.program
    intro g p
    induction p with
    | empty => intro k; exact Fin.elim0 k
    | @gate g p line ih =>
      intro k
      refine Fin.lastCases ?_ (fun k' => ?_) k
      · refine ⟨line, fun z => ?_⟩
        rw [Program.eval_gate_last]
        congr 1; funext j
        exact (Program.eval_gate_castSucc p line Monotone.interpretation z j).symm
      · obtain ⟨l', hl'⟩ := ih k'
        refine ⟨l', fun z => ?_⟩
        rw [Program.eval_gate_castSucc, hl' z]
        congr 1; funext j
        exact (Program.eval_gate_castSucc p line Monotone.interpretation z _).symm
  let gateLine (k : Fin C.size) : Line Monotone.signature n k.val := (hgate_line k).choose
  have hgateLine_eval (k : Fin C.size) (z : Fin n → Bool) :
      C.program.eval Monotone.interpretation z k =
        (gateLine k).eval Monotone.interpretation z
          (fun j => C.program.eval Monotone.interpretation z ⟨j.val, j.isLt.trans k.isLt⟩) :=
    (hgate_line k).choose_spec z
  let argIdx {k : Fin C.size} (w : Wire n k.val) : Fin (n + k.val) :=
    match w with
    | .input i => ⟨i.val, by omega⟩
    | .gate j => ⟨n + j.val, by omega⟩
  have hargVal (k : Fin C.size) (w : Wire n k.val) (z : Fin n → Bool) :
      val ⟨(argIdx w).val, (argIdx w).isLt.trans (by omega)⟩ z =
        Wire.elim z (fun j : Fin k.val => C.program.eval Monotone.interpretation z
          ⟨j.val, j.isLt.trans k.isLt⟩) w := by
    cases w with
    | input i => simp [argIdx, val, wireAt, i.isLt]
    | gate j =>
      have hnot : ¬ n + j.val < n := by omega
      simp [argIdx, val, wireAt, hnot, Program.trace]
  let kind : (v : Fin (n + C.size)) → NodeKind (Fin n) v.val := fun v =>
    if hv : v.val < n then
      .leaf ⟨v.val, hv⟩
    else
      let k : Fin C.size := ⟨v.val - n, by omega⟩
      let ln := gateLine k
      have hk_eq : n + k.val = v.val := by change n + (v.val - n) = v.val; omega
      match hop : ln.op with
      | .const _ => .leaf ⟨0, hn⟩
      | .and =>
        let w0 : Wire n k.val := ln.wires (hop.symm ▸ (0 : Fin 2))
        let w1 : Wire n k.val := ln.wires (hop.symm ▸ (1 : Fin 2))
        .internal ⟨(argIdx w0).val, hk_eq ▸ (argIdx w0).isLt⟩
          ⟨(argIdx w1).val, hk_eq ▸ (argIdx w1).isLt⟩
      | .or =>
        let w0 : Wire n k.val := ln.wires (hop.symm ▸ (0 : Fin 2))
        let w1 : Wire n k.val := ln.wires (hop.symm ▸ (1 : Fin 2))
        .internal ⟨(argIdx w0).val, hk_eq ▸ (argIdx w0).isLt⟩
          ⟨(argIdx w1).val, hk_eq ▸ (argIdx w1).isLt⟩
  refine ⟨{
    size := n + C.size
    root := wireIndex (C.outputs 0)
    feasible := feas
    mem_family := fun v => ⟨_, _, rfl⟩
    root_eq := by
      ext ⟨x, y⟩
      simp only [feas, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_univ, iff_true, val, hwireIndex]
      have hx : C.eval Monotone.interpretation x.1 0 = true :=
        (congrFun (hC x.1) 0).trans x.2
      have hy : C.eval Monotone.interpretation y.1 0 = false :=
        (congrFun (hC y.1) 0).trans y.2
      exact ⟨hx, hy⟩
    kind := kind
    internal_subset := fun v l r hk => by
      dsimp only [kind] at hk
      by_cases hv : v.val < n
      · simp only [hv, ↓reduceDIte] at hk; cases hk
      · simp only [hv, ↓reduceDIte] at hk
        let k : Fin C.size := ⟨v.val - n, by omega⟩
        have hval_eq (z : Fin n → Bool) :
            val v z = (gateLine k).eval Monotone.interpretation z
              (fun j => C.program.eval Monotone.interpretation z ⟨j.val, j.isLt.trans k.isLt⟩) := by
          simp only [val, wireAt, hv, ↓reduceDIte, Program.trace, Wire.elim]
          exact hgateLine_eval k z
        generalize hln : gateLine k = ln at hk hval_eq
        cases ln with
        | mk op wires =>
          cases op with
          | const b => simp at hk
          | and =>
            simp only [NodeKind.internal.injEq] at hk
            rcases hk with ⟨rfl, rfl⟩
            rintro ⟨x, y⟩ ⟨hx, hy⟩
            dsimp only [feas, Set.mem_prod, Set.mem_ofPred_eq] at hx hy
            rw [hval_eq x.1, Line.eval] at hx
            rw [hval_eq y.1, Line.eval] at hy
            simp only [Monotone.interpretation, Function.comp_apply, Bool.and_eq_true,
              Bool.and_eq_false_iff] at hx hy
            rcases hy with hy0 | hy1
            · left; exact ⟨by simpa [hargVal] using hx.1, by simpa [hargVal] using hy0⟩
            · right; exact ⟨by simpa [hargVal] using hx.2, by simpa [hargVal] using hy1⟩
          | or =>
            simp only [NodeKind.internal.injEq] at hk
            rcases hk with ⟨rfl, rfl⟩
            rintro ⟨x, y⟩ ⟨hx, hy⟩
            dsimp only [feas, Set.mem_prod, Set.mem_ofPred_eq] at hx hy
            rw [hval_eq x.1, Line.eval] at hx
            rw [hval_eq y.1, Line.eval] at hy
            simp only [Monotone.interpretation, Function.comp_apply, Bool.or_eq_true,
              Bool.or_eq_false_iff] at hx hy
            rcases hx with hx0 | hx1
            · left; exact ⟨by simpa [hargVal] using hx0, by simpa [hargVal] using hy.1⟩
            · right; exact ⟨by simpa [hargVal] using hx1, by simpa [hargVal] using hy.2⟩
    leaf_subset := fun v o hk => by
      dsimp only [kind] at hk
      by_cases hv : v.val < n
      · simp only [hv, ↓reduceDIte, NodeKind.leaf.injEq] at hk; subst hk
        rintro ⟨x, y⟩ ⟨hx, hy⟩
        simp only [val, wireAt, hv, ↓reduceDIte, Program.trace_input] at hx hy
        exact ⟨hx, hy⟩
      · simp only [hv, ↓reduceDIte] at hk
        let k : Fin C.size := ⟨v.val - n, by omega⟩
        have hval_eq (z : Fin n → Bool) :
            val v z = (gateLine k).eval Monotone.interpretation z
              (fun j => C.program.eval Monotone.interpretation z ⟨j.val, j.isLt.trans k.isLt⟩) := by
          simp only [val, wireAt, hv, ↓reduceDIte, Program.trace, Wire.elim]
          exact hgateLine_eval k z
        generalize hln : gateLine k = ln at hk hval_eq
        cases ln with
        | mk op wires =>
          cases op with
          | and => simp at hk
          | or => simp at hk
          | const b =>
            rintro ⟨x, y⟩ ⟨hx, hy⟩
            dsimp only [feas, Set.mem_prod, Set.mem_ofPred_eq] at hx hy
            rw [hval_eq x.1, Line.eval] at hx
            rw [hval_eq y.1, Line.eval] at hy
            simp only [Monotone.interpretation] at hx hy
            rw [hx] at hy; cases hy
  }, rfl⟩

/-- Corollary: `rectDAG (mKWSearch f) ≤ n + C.size` for any monotone circuit `C` computing `f`
(`0 < n`). -/
theorem rectDAG_mKWSearch_le_of_monotoneCircuit {n : ℕ} (hn : 0 < n)
    {f : (Fin n → Bool) → Bool} (C : Circuit Monotone.signature n 1)
    (hC : C.Computes Monotone.interpretation (single f)) :
    rectDAG (mKWSearch f) ≤ n + C.size := by
  obtain ⟨D, hD⟩ := exists_rectDAG_of_monotoneCircuit hn C hC
  exact (rectDAG_le_of_dag D).trans hD.le

/-- **Converse Karchmer–Wigderson characterization for monotone circuits** (`paper.md:68`):
any rectangle-DAG `D` solving `mKWSearch f` yields a monotone circuit `C` computing `single f`
with `C.size ≤ D.size`. -/
theorem exists_monotoneCircuit_of_rectDAG {n : ℕ} {f : (Fin n → Bool) → Bool}
    (D : FDAG (Rectangles {x : Fin n → Bool // f x = true} {y : Fin n → Bool // f y = false})
      (mKWSearch f)) :
    ∃ C : Circuit Monotone.signature n 1,
      C.Computes Monotone.interpretation (single f) ∧ C.size ≤ D.size := by
  classical
  let U := {x : Fin n → Bool // f x = true}
  let V := {y : Fin n → Bool // f y = false}
  have hrect : ∀ v : Fin D.size, ∃ (A : Set U) (B : Set V), D.feasible v = A ×ˢ B :=
    fun v => D.mem_family v
  let A : Fin D.size → Set U := fun v => (hrect v).choose
  let B : Fin D.size → Set V := fun v => (hrect v).choose_spec.choose
  have hfeas (v : Fin D.size) : D.feasible v = A v ×ˢ B v := (hrect v).choose_spec.choose_spec
  let Sep (g : (Fin n → Bool) → Bool) (v : Fin D.size) : Prop :=
    (∀ x ∈ A v, g x.1 = true) ∧ (∀ y ∈ B v, g y.1 = false)
  have hbuild : ∀ (t : ℕ) (ht : t ≤ D.size),
      ∃ (g : Fin t → (Fin n → Bool) → Bool),
        Synthesis Monotone.interpretation (inputs n) (Set.range g) t ∧
        ∀ (u : Fin t), Sep (g u) ⟨u.val, lt_of_lt_of_le u.isLt ht⟩ := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨Fin.elim0, Synthesis.of_subset (by simp), fun u => Fin.elim0 u⟩
    | succ t ih =>
      intro ht
      obtain ⟨g0, hsyn0, hsep0⟩ := ih (Nat.le_of_succ_le ht)
      let v : Fin D.size := ⟨t, ht⟩
      have hstep : ∃ gv : (Fin n → Bool) → Bool,
          Synthesis Monotone.interpretation (inputs n ∪ Set.range g0) {gv} 1 ∧ Sep gv v := by
        by_cases hAe : ¬ (A v).Nonempty
        · refine ⟨fun _ => false,
            (Synthesis.monotone_const false).mono Set.subset_union_left Set.Subset.rfl le_rfl,
            ⟨fun x hx => absurd ⟨x, hx⟩ hAe, fun _ _ => rfl⟩⟩
        by_cases hBe : ¬ (B v).Nonempty
        · refine ⟨fun _ => true,
            (Synthesis.monotone_const true).mono Set.subset_union_left Set.Subset.rfl le_rfl,
            ⟨fun _ _ => rfl, fun y hy => absurd ⟨y, hy⟩ hBe⟩⟩
        push Not at hAe hBe
        obtain ⟨x₀, hx₀⟩ := hAe
        obtain ⟨y₀, hy₀⟩ := hBe
        cases hk : D.kind v with
        | leaf i =>
          have hleaf := D.leaf_subset v i hk
          rw [hfeas v] at hleaf
          have hi_in : (fun z : Fin n → Bool => z i) ∈ inputs n := Set.mem_range_self i
          refine ⟨fun z => z i,
            (Synthesis.of_mem (Set.mem_union_left _ hi_in)).mono Set.Subset.rfl Set.Subset.rfl
              (Nat.zero_le 1),
            ⟨fun x hx => (hleaf (Set.mk_mem_prod hx hy₀)).1,
              fun y hy => (hleaf (Set.mk_mem_prod hx₀ hy)).2⟩⟩
        | internal l r =>
          have hcov := D.internal_subset v l r hk
          let lv : Fin D.size := ⟨l.val, l.isLt.trans v.isLt⟩
          let rv : Fin D.size := ⟨r.val, r.isLt.trans v.isLt⟩
          rw [hfeas v, hfeas lv, hfeas rv] at hcov
          have hgl_mem : g0 l ∈ inputs n ∪ Set.range g0 := Set.mem_union_right _ ⟨l, rfl⟩
          have hgr_mem : g0 r ∈ inputs n ∪ Set.range g0 := Set.mem_union_right _ ⟨r, rfl⟩
          have hsepl : Sep (g0 l) lv := hsep0 l
          have hsepr : Sep (g0 r) rv := hsep0 r
          by_cases hA1 : A v ⊆ A lv
          · by_cases hA2 : A v ⊆ A rv
            · have hB12 : B v ⊆ B lv ∪ B rv := fun y hy => by
                rcases hcov (Set.mk_mem_prod hx₀ hy) with h1 | h2
                · exact .inl h1.2
                · exact .inr h2.2
              refine ⟨fun z => g0 l z && g0 r z, ?_, ?_⟩
              · simpa using Synthesis.monotone_and (Synthesis.of_mem hgl_mem)
                  (Synthesis.of_mem hgr_mem)
              · refine ⟨fun x hx => by simp [hsepl.1 x (hA1 hx), hsepr.1 x (hA2 hx)],
                fun y hy => ?_⟩
                rcases hB12 hy with hy1 | hy2
                · simp [hsepl.2 y hy1]
                · simp [hsepr.2 y hy2]
            · have hB1 : B v ⊆ B lv := by
                obtain ⟨x₁, hx₁, hx₁n⟩ := Set.not_subset.mp hA2
                intro y hy
                rcases hcov (Set.mk_mem_prod hx₁ hy) with h1 | h2
                · exact h1.2
                · exact absurd h2.1 hx₁n
              exact ⟨g0 l, (Synthesis.of_mem hgl_mem).mono Set.Subset.rfl Set.Subset.rfl
                (Nat.zero_le 1), ⟨fun x hx => hsepl.1 x (hA1 hx), fun y hy => hsepl.2 y (hB1 hy)⟩⟩
          · have hB2 : B v ⊆ B rv := by
              obtain ⟨x₁, hx₁, hx₁n⟩ := Set.not_subset.mp hA1
              intro y hy
              rcases hcov (Set.mk_mem_prod hx₁ hy) with h1 | h2
              · exact absurd h1.1 hx₁n
              · exact h2.2
            by_cases hB1 : B v ⊆ B lv
            · have hA12 : A v ⊆ A lv ∪ A rv := fun x hx => by
                rcases hcov (Set.mk_mem_prod hx hy₀) with h1 | h2
                · exact .inl h1.1
                · exact .inr h2.1
              refine ⟨fun z => g0 l z || g0 r z, ?_, ?_⟩
              · simpa using Synthesis.monotone_or (Synthesis.of_mem hgl_mem)
                  (Synthesis.of_mem hgr_mem)
              · refine ⟨fun x hx => ?_, fun y hy => by simp [hsepl.2 y (hB1 hy),
                hsepr.2 y (hB2 hy)]⟩
                rcases hA12 hx with hx1 | hx2
                · simp [hsepl.1 x hx1]
                · simp [hsepr.1 x hx2]
            · have hA2 : A v ⊆ A rv := by
                obtain ⟨y₁, hy₁, hy₁n⟩ := Set.not_subset.mp hB1
                intro x hx
                rcases hcov (Set.mk_mem_prod hx hy₁) with h1 | h2
                · exact absurd h1.2 hy₁n
                · exact h2.1
              exact ⟨g0 r, (Synthesis.of_mem hgr_mem).mono Set.Subset.rfl Set.Subset.rfl
                (Nat.zero_le 1), ⟨fun x hx => hsepr.1 x (hA2 hx), fun y hy => hsepr.2 y (hB2 hy)⟩⟩
      obtain ⟨gv, hsynv, hsepv⟩ := hstep
      let g : Fin (t + 1) → (Fin n → Bool) → Bool := Fin.lastCases gv g0
      have hrange : Set.range g = Set.range g0 ∪ {gv} := by
        ext h
        simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
        constructor
        · rintro ⟨u, rfl⟩
          refine Fin.lastCases ?_ (fun u' => ?_) u
          · exact .inr (by simp [g])
          · exact .inl ⟨u', by simp [g]⟩
        · rintro (⟨u', rfl⟩ | rfl)
          · exact ⟨u'.castSucc, by simp [g]⟩
          · exact ⟨Fin.last t, by simp [g]⟩
      refine ⟨g, hrange ▸ hsyn0.comp hsynv, fun u => ?_⟩
      refine Fin.lastCases ?_ (fun u' => ?_) u
      · simpa [g, v] using hsepv
      · simpa [g] using hsep0 u'
  by_cases hU : Nonempty U
  · by_cases hV : Nonempty V
    · obtain ⟨g, hsyn, hsep⟩ := hbuild D.size le_rfl
      have hroot_sep := hsep D.root
      have hroot_eq : A D.root ×ˢ B D.root = Set.univ := by rw [← hfeas D.root, D.root_eq]
      have hg_eq_f : g D.root = f := by
        funext z
        cases hfz : f z
        · obtain ⟨u₀⟩ := hU
          have hmem : (u₀, ⟨z, hfz⟩) ∈ A D.root ×ˢ B D.root := by rw [hroot_eq]; trivial
          exact hroot_sep.2 ⟨z, hfz⟩ hmem.2
        · obtain ⟨v₀⟩ := hV
          have hmem : (⟨z, hfz⟩, v₀) ∈ A D.root ×ˢ B D.root := by rw [hroot_eq]; trivial
          exact hroot_sep.1 ⟨z, hfz⟩ hmem.1
      have hsyn_f : Synthesis Monotone.interpretation (inputs n) {f} D.size :=
        hsyn.mono Set.Subset.rfl (Set.singleton_subset_iff.mpr ⟨D.root, hg_eq_f⟩) le_rfl
      exact hsyn_f.exists_circuit
    · have hf_true : f = fun _ => true := by
        funext z
        cases hfz : f z
        · exact False.elim (hV ⟨⟨z, hfz⟩⟩)
        · rfl
      have hsyn : Synthesis Monotone.interpretation (inputs n) {f} D.size :=
        (hf_true ▸ Synthesis.monotone_const true).mono Set.Subset.rfl Set.Subset.rfl D.size_pos
      exact hsyn.exists_circuit
  · have hf_false : f = fun _ => false := by
      funext z
      cases hfz : f z
      · rfl
      · exact False.elim (hU ⟨⟨z, hfz⟩⟩)
    have hsyn : Synthesis Monotone.interpretation (inputs n) {f} D.size :=
      (hf_false ▸ Synthesis.monotone_const false).mono Set.Subset.rfl Set.Subset.rfl D.size_pos
    exact hsyn.exists_circuit

/-! ### `F_c`-DAGs (bounded-communication protocol DAGs) simulated by rectangle-DAGs -/

/-- The family `F_c` of subsets of `X × Y` decidable by a deterministic communication protocol
of depth at most `c` (`paper.md:70`). -/
@[expose] def ProtocolFamily (X Y : Type*) (c : ℕ) : Set (Set (X × Y)) :=
  {A | ∃ p : Protocol X Y Bool, p.depth ≤ c ∧ A = {q : X × Y | p.run q.1 q.2 = true}}

private def nodeKindCast {O : Type*} {a b : ℕ} (h : a = b) : NodeKind O a → NodeKind O b
  | .leaf o => .leaf o
  | .internal l r => .internal ⟨l.val, h ▸ l.isLt⟩ ⟨r.val, h ▸ r.isLt⟩

/-- **Simulation of `F_c`-DAGs by rectangle-DAGs** (`paper.md:70`): any `F_c`-DAG of size `s`
can be simulated by a rectangle-DAG of size at most `2 ^ (3 * c + 3) * s`. -/
theorem rectDAG_le_of_protocolFamily_dag {X Y O : Type*} {c : ℕ} {S : SearchProblem (X × Y) O}
    (D : FDAG (ProtocolFamily X Y c) S) :
    rectDAG S ≤ 2 ^ (3 * c + 3) * D.size := by
  classical
  obtain ⟨o₀⟩ := D.nonempty_output
  let prot (v : Fin D.size) : Protocol X Y Bool := (D.mem_family v).choose
  have hdepth (v : Fin D.size) : (prot v).depth ≤ c := (D.mem_family v).choose_spec.1
  have hfeas (v : Fin D.size) :
      D.feasible v = {q : X × Y | (prot v).run q.1 q.2 = true} :=
    (D.mem_family v).choose_spec.2
  have appendNode : ∀ {sz₁ : ℕ} {f₁ : Fin sz₁ → Set (X × Y)}
      {k₁ : (u : Fin sz₁) → NodeKind O u.val},
      (∀ u, f₁ u ∈ Rectangles X Y) →
      (∀ u l r, k₁ u = .internal l r →
        f₁ u ⊆ f₁ ⟨l.val, l.isLt.trans u.isLt⟩ ∪ f₁ ⟨r.val, r.isLt.trans u.isLt⟩) →
      (∀ u o, k₁ u = .leaf o → f₁ u ⊆ {q | S q o}) →
      ∀ (R : Set (X × Y)) (hR : R ∈ Rectangles X Y) (kn : NodeKind O sz₁),
        (∀ l r, kn = .internal l r → R ⊆ f₁ l ∪ f₁ r) →
        (∀ o, kn = .leaf o → R ⊆ {q | S q o}) →
      ∃ (f₂ : Fin (sz₁ + 1) → Set (X × Y)) (k₂ : (u : Fin (sz₁ + 1)) → NodeKind O u.val),
        (∀ u : Fin sz₁, f₂ u.castSucc = f₁ u) ∧ f₂ (Fin.last sz₁) = R ∧
        (∀ u, f₂ u ∈ Rectangles X Y) ∧
        (∀ u l r, k₂ u = .internal l r →
          f₂ u ⊆ f₂ ⟨l.val, l.isLt.trans u.isLt⟩ ∪ f₂ ⟨r.val, r.isLt.trans u.isLt⟩) ∧
        (∀ u o, k₂ u = .leaf o → f₂ u ⊆ {q | S q o}) := by
    intro sz₁ f₁ k₁ hmem₁ hint₁ hleaf₁ R hR kn hkn_int hkn_leaf
    let f₂ : Fin (sz₁ + 1) → Set (X × Y) := fun u =>
      if h : u.val < sz₁ then f₁ ⟨u.val, h⟩ else R
    let k₂ : (u : Fin (sz₁ + 1)) → NodeKind O u.val := fun u =>
      if h : u.val < sz₁ then k₁ ⟨u.val, h⟩ else nodeKindCast (by omega) kn
    refine ⟨f₂, k₂, fun u => by simp [f₂, u.isLt], by simp [f₂], ?_, ?_, ?_⟩
    · intro u
      simp only [f₂]
      split_ifs with h
      · exact hmem₁ _
      · exact hR
    · intro u l r hku
      simp only [k₂] at hku
      split_ifs at hku with h
      · have hl : l.val < sz₁ := l.isLt.trans h
        have hr : r.val < sz₁ := r.isLt.trans h
        simpa [f₂, h, hl, hr] using hint₁ ⟨u.val, h⟩ l r hku
      · cases hkn : kn with
        | leaf o => simp [hkn, nodeKindCast] at hku
        | internal l' r' =>
          simp only [hkn, nodeKindCast, NodeKind.internal.injEq] at hku
          rcases hku with ⟨rfl, rfl⟩
          simpa [f₂, h, l'.isLt, r'.isLt] using hkn_int l' r' hkn
    · intro u o hku
      simp only [k₂] at hku
      split_ifs at hku with h
      · simpa [f₂, h] using hleaf₁ ⟨u.val, h⟩ o hku
      · cases hkn : kn with
        | leaf o' =>
          simp only [hkn, nodeKindCast, NodeKind.leaf.injEq] at hku
          subst hku
          simpa [f₂, h] using hkn_leaf o' hkn
        | internal l' r' => simp [hkn, nodeKindCast] at hku
  have hsplit : ∀ (p : Protocol X Y Bool)
      {sz : ℕ} (f : Fin sz → Set (X × Y)) (k : (u : Fin sz) → NodeKind O u.val),
      (∀ u, f u ∈ Rectangles X Y) →
      (∀ u l r, k u = .internal l r →
        f u ⊆ f ⟨l.val, l.isLt.trans u.isLt⟩ ∪ f ⟨r.val, r.isLt.trans u.isLt⟩) →
      (∀ u o, k u = .leaf o → f u ⊆ {q | S q o}) →
      ∀ (A : Set X) (B : Set Y) (budget : Fin p.leafCount → ℕ),
      (∀ (ℓ : Fin p.leafCount) (sz₁ : ℕ) (f₁ : Fin sz₁ → Set (X × Y))
          (k₁ : (u : Fin sz₁) → NodeKind O u.val) (hle₁ : sz ≤ sz₁),
          (∀ u : Fin sz, f₁ ⟨u.val, lt_of_lt_of_le u.isLt hle₁⟩ = f u) →
          (∀ u, f₁ u ∈ Rectangles X Y) →
          (∀ u l r, k₁ u = .internal l r →
            f₁ u ⊆ f₁ ⟨l.val, l.isLt.trans u.isLt⟩ ∪ f₁ ⟨r.val, r.isLt.trans u.isLt⟩) →
          (∀ u o, k₁ u = .leaf o → f₁ u ⊆ {q | S q o}) →
          ∃ (sz₂ : ℕ) (f₂ : Fin sz₂ → Set (X × Y)) (k₂ : (u : Fin sz₂) → NodeKind O u.val)
            (u_top : Fin sz₂) (hle₂ : sz₁ ≤ sz₂),
            sz₂ ≤ sz₁ + budget ℓ ∧
            (∀ u : Fin sz₁, f₂ ⟨u.val, lt_of_lt_of_le u.isLt hle₂⟩ = f₁ u) ∧
            f₂ u_top = (A ∩ p.leafAlice ℓ) ×ˢ (B ∩ p.leafBob ℓ) ∧
            (∀ u, f₂ u ∈ Rectangles X Y) ∧
            (∀ u l r, k₂ u = .internal l r →
              f₂ u ⊆ f₂ ⟨l.val, l.isLt.trans u.isLt⟩ ∪ f₂ ⟨r.val, r.isLt.trans u.isLt⟩) ∧
            (∀ u o, k₂ u = .leaf o → f₂ u ⊆ {q | S q o})) →
      ∃ (sz' : ℕ) (f' : Fin sz' → Set (X × Y)) (k' : (u : Fin sz') → NodeKind O u.val)
        (u_top : Fin sz') (hle' : sz ≤ sz'),
        sz' ≤ sz + (∑ ℓ, budget ℓ) + (p.leafCount - 1) ∧
        (∀ u : Fin sz, f' ⟨u.val, lt_of_lt_of_le u.isLt hle'⟩ = f u) ∧
        f' u_top = A ×ˢ B ∧
        (∀ u, f' u ∈ Rectangles X Y) ∧
        (∀ u l r, k' u = .internal l r →
          f' u ⊆ f' ⟨l.val, l.isLt.trans u.isLt⟩ ∪ f' ⟨r.val, r.isLt.trans u.isLt⟩) ∧
        (∀ u o, k' u = .leaf o → f' u ⊆ {q | S q o}) := by
    intro p
    induction p with
    | output b =>
      intro sz f k hmem hint hleaf A B budget hleaf_build
      obtain ⟨sz', f', k', u_top, hle, hsz, hpres, htop, hmem', hint', hleaf'⟩ :=
        hleaf_build ⟨0, Nat.zero_lt_one⟩ sz f k le_rfl (fun _ => rfl) hmem hint hleaf
      simp only [Protocol.leafAlice_output, Protocol.leafBob_output, Set.inter_univ] at htop
      refine ⟨sz', f', k', u_top, hle, ?_, hpres, htop, hmem', hint', hleaf'⟩
      have hsum1 : (∑ ℓ : Fin (Protocol.output b).leafCount, budget ℓ) =
          budget ⟨0, Nat.zero_lt_one⟩ :=
        Fin.sum_univ_one budget
      omega
    | alice send p₀ p₁ ih₀ ih₁ =>
      intro sz f k hmem hint hleaf A B budget hleaf_build
      let b₀ : Fin p₀.leafCount → ℕ := fun ℓ => budget (Fin.castAdd p₁.leafCount ℓ)
      let b₁ : Fin p₁.leafCount → ℕ := fun ℓ => budget (Fin.natAdd p₀.leafCount ℓ)
      obtain ⟨sz₁, f₁, k₁, u₀, hle₁, hsz₁, hpres₁, htop₀, hmem₁, hint₁, hleaf₁⟩ :=
        ih₀ f k hmem hint hleaf (A ∩ {x | send x = false}) B b₀
          fun ℓ sz_a f_a k_a hle_a hpres_a hmem_a hint_a hleaf_a => by
            obtain ⟨sz_b, f_b, k_b, ut, hle_b, hsz_b, hpres_b, htop_b, hmem_b, hint_b, hleaf_b⟩ :=
              hleaf_build (Fin.castAdd p₁.leafCount ℓ) sz_a f_a k_a hle_a hpres_a hmem_a hint_a
                hleaf_a
            refine ⟨sz_b, f_b, k_b, ut, hle_b, hsz_b, hpres_b, ?_, hmem_b, hint_b, hleaf_b⟩
            simpa [Protocol.leafAlice_alice_castAdd, Protocol.leafBob_alice_castAdd,
              Set.inter_assoc] using htop_b
      obtain ⟨sz₂, f₂, k₂, u₁, hle₂, hsz₂, hpres₂, htop₁, hmem₂, hint₂, hleaf₂⟩ :=
        ih₁ f₁ k₁ hmem₁ hint₁ hleaf₁ (A ∩ {x | send x = true}) B b₁
          fun ℓ sz_a f_a k_a hle_a hpres_a hmem_a hint_a hleaf_a => by
            obtain ⟨sz_b, f_b, k_b, ut, hle_b, hsz_b, hpres_b, htop_b, hmem_b, hint_b, hleaf_b⟩ :=
              hleaf_build (Fin.natAdd p₀.leafCount ℓ) sz_a f_a k_a (hle₁.trans hle_a)
                (fun u => (hpres_a ⟨u.val, lt_of_lt_of_le u.isLt hle₁⟩).trans (hpres₁ u))
                hmem_a hint_a hleaf_a
            refine ⟨sz_b, f_b, k_b, ut, hle_b, hsz_b, hpres_b, ?_, hmem_b, hint_b, hleaf_b⟩
            simpa [Protocol.leafAlice_alice_natAdd, Protocol.leafBob_alice_natAdd,
              Set.inter_assoc] using htop_b
      let u₀' : Fin sz₂ := ⟨u₀.val, lt_of_lt_of_le u₀.isLt hle₂⟩
      have hcov : A ×ˢ B ⊆ f₂ u₀' ∪ f₂ u₁ := by
        rw [hpres₂ u₀, htop₀, htop₁]
        rintro ⟨x, y⟩ ⟨hx, hy⟩
        cases hsx : send x
        · exact .inl ⟨⟨hx, hsx⟩, hy⟩
        · exact .inr ⟨⟨hx, hsx⟩, hy⟩
      obtain ⟨f₃, k₃, hpres₃, hlast₃, hmem₃, hint₃, hleaf₃⟩ :=
        appendNode hmem₂ hint₂ hleaf₂ (A ×ˢ B) ⟨A, B, rfl⟩ (.internal u₀' u₁)
          (fun _ _ h => by cases h; exact hcov) (fun _ h => by cases h)
      have hsum_eq : ∑ ℓ : Fin (Protocol.alice send p₀ p₁).leafCount, budget ℓ =
          (∑ ℓ, b₀ ℓ) + ∑ ℓ, b₁ ℓ :=
        Fin.sum_univ_add budget
      refine ⟨sz₂ + 1, f₃, k₃, Fin.last sz₂, by omega, ?_, fun u => ?_, hlast₃, hmem₃, hint₃,
        hleaf₃⟩
      · rw [hsum_eq, Protocol.leafCount_alice]
        have := p₀.leafCount_pos; have := p₁.leafCount_pos; omega
      · exact (hpres₃ ⟨u.val, lt_of_lt_of_le u.isLt (hle₁.trans hle₂)⟩).trans
          ((hpres₂ ⟨u.val, lt_of_lt_of_le u.isLt hle₁⟩).trans (hpres₁ u))
    | bob send p₀ p₁ ih₀ ih₁ =>
      intro sz f k hmem hint hleaf A B budget hleaf_build
      let b₀ : Fin p₀.leafCount → ℕ := fun ℓ => budget (Fin.castAdd p₁.leafCount ℓ)
      let b₁ : Fin p₁.leafCount → ℕ := fun ℓ => budget (Fin.natAdd p₀.leafCount ℓ)
      obtain ⟨sz₁, f₁, k₁, u₀, hle₁, hsz₁, hpres₁, htop₀, hmem₁, hint₁, hleaf₁⟩ :=
        ih₀ f k hmem hint hleaf A (B ∩ {y | send y = false}) b₀
          fun ℓ sz_a f_a k_a hle_a hpres_a hmem_a hint_a hleaf_a => by
            obtain ⟨sz_b, f_b, k_b, ut, hle_b, hsz_b, hpres_b, htop_b, hmem_b, hint_b, hleaf_b⟩ :=
              hleaf_build (Fin.castAdd p₁.leafCount ℓ) sz_a f_a k_a hle_a hpres_a hmem_a hint_a
                hleaf_a
            refine ⟨sz_b, f_b, k_b, ut, hle_b, hsz_b, hpres_b, ?_, hmem_b, hint_b, hleaf_b⟩
            simpa [Protocol.leafAlice_bob_castAdd, Protocol.leafBob_bob_castAdd,
              Set.inter_assoc] using htop_b
      obtain ⟨sz₂, f₂, k₂, u₁, hle₂, hsz₂, hpres₂, htop₁, hmem₂, hint₂, hleaf₂⟩ :=
        ih₁ f₁ k₁ hmem₁ hint₁ hleaf₁ A (B ∩ {y | send y = true}) b₁
          fun ℓ sz_a f_a k_a hle_a hpres_a hmem_a hint_a hleaf_a => by
            obtain ⟨sz_b, f_b, k_b, ut, hle_b, hsz_b, hpres_b, htop_b, hmem_b, hint_b, hleaf_b⟩ :=
              hleaf_build (Fin.natAdd p₀.leafCount ℓ) sz_a f_a k_a (hle₁.trans hle_a)
                (fun u => (hpres_a ⟨u.val, lt_of_lt_of_le u.isLt hle₁⟩).trans (hpres₁ u))
                hmem_a hint_a hleaf_a
            refine ⟨sz_b, f_b, k_b, ut, hle_b, hsz_b, hpres_b, ?_, hmem_b, hint_b, hleaf_b⟩
            simpa [Protocol.leafAlice_bob_natAdd, Protocol.leafBob_bob_natAdd,
              Set.inter_assoc] using htop_b
      let u₀' : Fin sz₂ := ⟨u₀.val, lt_of_lt_of_le u₀.isLt hle₂⟩
      have hcov : A ×ˢ B ⊆ f₂ u₀' ∪ f₂ u₁ := by
        rw [hpres₂ u₀, htop₀, htop₁]
        rintro ⟨x, y⟩ ⟨hx, hy⟩
        cases hsy : send y
        · exact .inl ⟨hx, ⟨hy, hsy⟩⟩
        · exact .inr ⟨hx, ⟨hy, hsy⟩⟩
      obtain ⟨f₃, k₃, hpres₃, hlast₃, hmem₃, hint₃, hleaf₃⟩ :=
        appendNode hmem₂ hint₂ hleaf₂ (A ×ˢ B) ⟨A, B, rfl⟩ (.internal u₀' u₁)
          (fun _ _ h => by cases h; exact hcov) (fun _ h => by cases h)
      have hsum_eq : ∑ ℓ : Fin (Protocol.bob send p₀ p₁).leafCount, budget ℓ =
          (∑ ℓ, b₀ ℓ) + ∑ ℓ, b₁ ℓ :=
        Fin.sum_univ_add budget
      refine ⟨sz₂ + 1, f₃, k₃, Fin.last sz₂, by omega, ?_, fun u => ?_, hlast₃, hmem₃, hint₃,
        hleaf₃⟩
      · rw [hsum_eq, Protocol.leafCount_bob]
        have := p₀.leafCount_pos; have := p₁.leafCount_pos; omega
      · exact (hpres₃ ⟨u.val, lt_of_lt_of_le u.isLt (hle₁.trans hle₂)⟩).trans
          ((hpres₂ ⟨u.val, lt_of_lt_of_le u.isLt hle₁⟩).trans (hpres₁ u))
  have hleaves_le (v : Fin D.size) : (prot v).leafCount ≤ 2 ^ c :=
    (prot v).leafCount_le_two_pow_depth.trans (Nat.pow_le_pow_right (by norm_num) (hdepth v))
  let perNode : ℕ := 3 * 2 ^ (3 * c)
  have hlayer : ∀ (t : ℕ) (ht : t ≤ D.size),
      ∃ (sz : ℕ) (f : Fin sz → Set (X × Y)) (k : (u : Fin sz) → NodeKind O u.val),
        sz ≤ t * perNode ∧
        (∀ u, f u ∈ Rectangles X Y) ∧
        (∀ u l r, k u = .internal l r →
          f u ⊆ f ⟨l.val, l.isLt.trans u.isLt⟩ ∪ f ⟨r.val, r.isLt.trans u.isLt⟩) ∧
        (∀ u o, k u = .leaf o → f u ⊆ {q | S q o}) ∧
        (∀ (v : Fin D.size), v.val < t → ∀ (ℓ : Fin (prot v).leafCount),
          (prot v).leafOutput ℓ = true →
          ∃ u : Fin sz, f u = (prot v).leafAlice ℓ ×ˢ (prot v).leafBob ℓ) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨0, Fin.elim0, fun u => Fin.elim0 u, by simp, fun u => Fin.elim0 u,
        fun u => Fin.elim0 u, fun u => Fin.elim0 u, fun _ hv => absurd hv (Nat.not_lt_zero _)⟩
    | succ t ih =>
      intro ht
      obtain ⟨sz0, f0, k0, hsz0, hmem0, hint0, hleaf0, hhas0⟩ := ih (Nat.le_of_succ_le ht)
      let v : Fin D.size := ⟨t, ht⟩
      have hadd_leaf : ∀ (sz : ℕ) (f : Fin sz → Set (X × Y)) (k : (u : Fin sz) → NodeKind O u.val),
          (∀ u, f u ∈ Rectangles X Y) →
          (∀ u l r, k u = .internal l r →
            f u ⊆ f ⟨l.val, l.isLt.trans u.isLt⟩ ∪ f ⟨r.val, r.isLt.trans u.isLt⟩) →
          (∀ u o, k u = .leaf o → f u ⊆ {q | S q o}) →
          (∀ (v' : Fin D.size), v'.val < t → ∀ (ℓ' : Fin (prot v').leafCount),
            (prot v').leafOutput ℓ' = true →
            ∃ u : Fin sz, f u = (prot v').leafAlice ℓ' ×ˢ (prot v').leafBob ℓ') →
          ∀ (ℓ : Fin (prot v).leafCount), (prot v).leafOutput ℓ = true →
          ∃ (sz' : ℕ) (f' : Fin sz' → Set (X × Y)) (k' : (u : Fin sz') → NodeKind O u.val)
            (hle' : sz ≤ sz'),
            sz' ≤ sz + 3 * 2 ^ (2 * c) ∧
            (∀ u : Fin sz, f' ⟨u.val, lt_of_lt_of_le u.isLt hle'⟩ = f u) ∧
            (∀ u, f' u ∈ Rectangles X Y) ∧
            (∀ u l r, k' u = .internal l r →
              f' u ⊆ f' ⟨l.val, l.isLt.trans u.isLt⟩ ∪ f' ⟨r.val, r.isLt.trans u.isLt⟩) ∧
            (∀ u o, k' u = .leaf o → f' u ⊆ {q | S q o}) ∧
            (∃ u : Fin sz', f' u = (prot v).leafAlice ℓ ×ˢ (prot v).leafBob ℓ) := by
        intro sz f k hmem hint hleaf hhas ℓ hℓtrue
        let Av := (prot v).leafAlice ℓ
        let Bv := (prot v).leafBob ℓ
        have hRv_sub_feas : Av ×ˢ Bv ⊆ D.feasible v := by
          rw [hfeas v]
          rintro ⟨x, y⟩ ⟨hx, hy⟩
          exact (Protocol.run_eq_leafOutput hx hy).trans hℓtrue
        cases hkv : D.kind v with
        | leaf o =>
          have hsub_o : Av ×ˢ Bv ⊆ {q | S q o} := hRv_sub_feas.trans (D.leaf_subset v o hkv)
          obtain ⟨f', k', hpres, hlast, hmem', hint', hleaf'⟩ :=
            appendNode hmem hint hleaf (Av ×ˢ Bv) ⟨Av, Bv, rfl⟩ (.leaf o)
              (fun _ _ h => by cases h) (fun _ h => by cases h; exact hsub_o)
          have hpos : 1 ≤ 3 * 2 ^ (2 * c) := by
            have : 1 ≤ 2 ^ (2 * c) := Nat.one_le_two_pow; omega
          exact ⟨sz + 1, f', k', Nat.le_succ sz, by omega, hpres, hmem', hint', hleaf',
            ⟨Fin.last sz, hlast⟩⟩
        | internal l r =>
          let lv : Fin D.size := ⟨l.val, l.isLt.trans v.isLt⟩
          let rv : Fin D.size := ⟨r.val, r.isLt.trans v.isLt⟩
          have hcov_v : Av ×ˢ Bv ⊆ D.feasible lv ∪ D.feasible rv :=
            hRv_sub_feas.trans (D.internal_subset v l r hkv)
          let b_l : Fin (prot lv).leafCount → ℕ := fun _ => 2 * 2 ^ c
          obtain ⟨sz', f', k', u_top, hle', hsz', hpres', htop', hmem', hint', hleaf'⟩ :=
            hsplit (prot lv) f k hmem hint hleaf Av Bv b_l
              fun ℓl sz₁ f₁ k₁ hle₁ hpres₁ hmem₁ hint₁ hleaf₁ => by
                cases hll : (prot lv).leafOutput ℓl with
                | true =>
                  obtain ⟨ul, hul⟩ := hhas lv l.isLt ℓl hll
                  let ul₁ : Fin sz₁ := ⟨ul.val, lt_of_lt_of_le ul.isLt hle₁⟩
                  have hsub_l : (Av ∩ (prot lv).leafAlice ℓl) ×ˢ (Bv ∩ (prot lv).leafBob ℓl) ⊆
                      f₁ ul₁ := by
                    rw [hpres₁ ul, hul]
                    exact Set.prod_mono Set.inter_subset_right Set.inter_subset_right
                  obtain ⟨f₂, k₂, hpres₂, hlast₂, hmem₂, hint₂, hleaf₂⟩ :=
                    appendNode hmem₁ hint₁ hleaf₁ _ ⟨_, _, rfl⟩ (.internal ul₁ ul₁)
                      (fun _ _ h => by cases h; exact fun q hq => .inl (hsub_l hq))
                      (fun _ h => by cases h)
                  have hpos : 1 ≤ 2 * 2 ^ c := by
                    have : 1 ≤ 2 ^ c := Nat.one_le_two_pow; omega
                  exact ⟨sz₁ + 1, f₂, k₂, Fin.last sz₁, Nat.le_succ sz₁, by dsimp only [b_l]; omega,
                    hpres₂, hlast₂, hmem₂, hint₂, hleaf₂⟩
                | false =>
                  obtain ⟨sz₂, f₂, k₂, ut₂, hle₂, hsz₂, hpres₂, htop₂, hmem₂, hint₂, hleaf₂⟩ :=
                    hsplit (prot rv) f₁ k₁ hmem₁ hint₁ hleaf₁
                      (Av ∩ (prot lv).leafAlice ℓl) (Bv ∩ (prot lv).leafBob ℓl) (fun _ => 1)
                      fun ℓr sz_a f_a k_a hle_a hpres_a hmem_a hint_a hleaf_a => by
                        cases hlr : (prot rv).leafOutput ℓr with
                        | true =>
                          obtain ⟨ur, hur⟩ := hhas rv r.isLt ℓr hlr
                          let ur_a : Fin sz_a :=
                            ⟨ur.val, lt_of_lt_of_le ur.isLt (hle₁.trans hle_a)⟩
                          have hsub_r :
                              ((Av ∩ (prot lv).leafAlice ℓl) ∩ (prot rv).leafAlice ℓr) ×ˢ
                                ((Bv ∩ (prot lv).leafBob ℓl) ∩ (prot rv).leafBob ℓr) ⊆
                                f_a ur_a := by
                            rw [hpres_a ⟨ur.val, lt_of_lt_of_le ur.isLt hle₁⟩, hpres₁ ur, hur]
                            exact Set.prod_mono Set.inter_subset_right Set.inter_subset_right
                          obtain ⟨f_b, k_b, hpres_b, hlast_b, hmem_b, hint_b, hleaf_b⟩ :=
                            appendNode hmem_a hint_a hleaf_a _ ⟨_, _, rfl⟩ (.internal ur_a ur_a)
                              (fun _ _ h => by cases h; exact fun q hq => .inl (hsub_r hq))
                              (fun _ h => by cases h)
                          exact ⟨sz_a + 1, f_b, k_b, Fin.last sz_a, Nat.le_succ sz_a, le_rfl,
                            hpres_b, hlast_b, hmem_b, hint_b, hleaf_b⟩
                        | false =>
                          have hemp :
                              ((Av ∩ (prot lv).leafAlice ℓl) ∩ (prot rv).leafAlice ℓr) ×ˢ
                                ((Bv ∩ (prot lv).leafBob ℓl) ∩ (prot rv).leafBob ℓr) ⊆
                                {q | S q o₀} := by
                            rintro ⟨x, y⟩ ⟨⟨⟨hx, hxl⟩, hxr⟩, ⟨⟨hy, hyl⟩, hyr⟩⟩
                            rcases hcov_v ⟨hx, hy⟩ with hl_mem | hr_mem
                            · rw [hfeas lv] at hl_mem
                              change (prot lv).run x y = true at hl_mem
                              have h1 := (Protocol.run_eq_leafOutput hxl hyl).trans hll
                              rw [h1] at hl_mem; cases hl_mem
                            · rw [hfeas rv] at hr_mem
                              change (prot rv).run x y = true at hr_mem
                              have h2 := (Protocol.run_eq_leafOutput hxr hyr).trans hlr
                              rw [h2] at hr_mem; cases hr_mem
                          obtain ⟨f_b, k_b, hpres_b, hlast_b, hmem_b, hint_b, hleaf_b⟩ :=
                            appendNode hmem_a hint_a hleaf_a _ ⟨_, _, rfl⟩ (.leaf o₀)
                              (fun _ _ h => by cases h) (fun _ h => by cases h; exact hemp)
                          exact ⟨sz_a + 1, f_b, k_b, Fin.last sz_a, Nat.le_succ sz_a, le_rfl,
                            hpres_b, hlast_b, hmem_b, hint_b, hleaf_b⟩
                  refine ⟨sz₂, f₂, k₂, ut₂, hle₂, ?_, hpres₂, htop₂, hmem₂, hint₂, hleaf₂⟩
                  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsz₂
                  have hrle := hleaves_le rv
                  change sz₂ ≤ sz₁ + 2 * 2 ^ c
                  omega
          refine ⟨sz', f', k', hle', ?_, hpres', hmem', hint', hleaf', ⟨u_top, htop'⟩⟩
          simp only [b_l, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsz'
          have hlle := hleaves_le lv
          have hpow : 2 ^ c * (2 * 2 ^ c) = 2 * 2 ^ (2 * c) := by
            rw [show 2 * c = c + c by omega, pow_add]; ring
          have h2c : 2 ^ c ≤ 2 ^ (2 * c) := Nat.pow_le_pow_right (by norm_num) (by omega)
          have hmul : (prot lv).leafCount * (2 * 2 ^ c) ≤ 2 * 2 ^ (2 * c) :=
            (Nat.mul_le_mul_right _ hlle).trans hpow.le
          omega
      let allL : List (Fin (prot v).leafCount) := List.finRange (prot v).leafCount
      have hfold : ∀ (L : List (Fin (prot v).leafCount)),
          ∃ (sz : ℕ) (f : Fin sz → Set (X × Y)) (k : (u : Fin sz) → NodeKind O u.val)
            (hle : sz0 ≤ sz),
            sz ≤ sz0 + L.length * (3 * 2 ^ (2 * c)) ∧
            (∀ u : Fin sz0, f ⟨u.val, lt_of_lt_of_le u.isLt hle⟩ = f0 u) ∧
            (∀ u, f u ∈ Rectangles X Y) ∧
            (∀ u l r, k u = .internal l r →
              f u ⊆ f ⟨l.val, l.isLt.trans u.isLt⟩ ∪ f ⟨r.val, r.isLt.trans u.isLt⟩) ∧
            (∀ u o, k u = .leaf o → f u ⊆ {q | S q o}) ∧
            (∀ ℓ ∈ L, (prot v).leafOutput ℓ = true →
              ∃ u : Fin sz, f u = (prot v).leafAlice ℓ ×ˢ (prot v).leafBob ℓ) := by
        intro L
        induction L with
        | nil =>
          exact ⟨sz0, f0, k0, le_rfl, by simp, fun _ => rfl, hmem0, hint0, hleaf0,
            fun _ h => by simp at h⟩
        | cons ℓ L ihL =>
          obtain ⟨sz1, f1, k1, hle1, hsz1, hpres1, hmem1, hint1, hleaf1, hhasL⟩ := ihL
          by_cases hℓt : (prot v).leafOutput ℓ = true
          · have hhas1 : ∀ (v' : Fin D.size), v'.val < t → ∀ (ℓ' : Fin (prot v').leafCount),
                (prot v').leafOutput ℓ' = true →
                ∃ u : Fin sz1, f1 u = (prot v').leafAlice ℓ' ×ˢ (prot v').leafBob ℓ' := by
              intro v' hv' ℓ' hℓ'
              obtain ⟨u0, hu0⟩ := hhas0 v' hv' ℓ' hℓ'
              exact ⟨⟨u0.val, lt_of_lt_of_le u0.isLt hle1⟩, (hpres1 u0).trans hu0⟩
            obtain ⟨sz2, f2, k2, hle2, hsz2, hpres2, hmem2, hint2, hleaf2, ⟨uℓ, huℓ⟩⟩ :=
              hadd_leaf sz1 f1 k1 hmem1 hint1 hleaf1 hhas1 ℓ hℓt
            refine ⟨sz2, f2, k2, hle1.trans hle2, ?_, ?_, hmem2, hint2, hleaf2, ?_⟩
            · rw [List.length_cons, Nat.add_mul, one_mul]; omega
            · intro u0
              exact (hpres2 ⟨u0.val, lt_of_lt_of_le u0.isLt hle1⟩).trans (hpres1 u0)
            · intro ℓ' hℓ' hℓ't
              rcases List.mem_cons.mp hℓ' with rfl | hℓ'L
              · exact ⟨uℓ, huℓ⟩
              · obtain ⟨u1, hu1⟩ := hhasL ℓ' hℓ'L hℓ't
                exact ⟨⟨u1.val, lt_of_lt_of_le u1.isLt hle2⟩, (hpres2 u1).trans hu1⟩
          · refine ⟨sz1, f1, k1, hle1, ?_, hpres1, hmem1, hint1, hleaf1, ?_⟩
            · rw [List.length_cons, Nat.add_mul, one_mul]; omega
            · intro ℓ' hℓ' hℓ't
              rcases List.mem_cons.mp hℓ' with rfl | hℓ'L
              · exact absurd hℓ't hℓt
              · exact hhasL ℓ' hℓ'L hℓ't
      obtain ⟨sz, f, k, hle, hsz, hpres, hmem, hint, hleaf, hhas_v⟩ := hfold allL
      refine ⟨sz, f, k, ?_, hmem, hint, hleaf, ?_⟩
      · have hlen : allL.length ≤ 2 ^ c := by simpa [allL] using hleaves_le v
        have hmul : allL.length * (3 * 2 ^ (2 * c)) ≤ perNode := by
          calc allL.length * (3 * 2 ^ (2 * c))
              ≤ 2 ^ c * (3 * 2 ^ (2 * c)) := Nat.mul_le_mul_right _ hlen
            _ = 3 * (2 ^ c * 2 ^ (2 * c)) := by ring
            _ = 3 * 2 ^ (3 * c) := by rw [← pow_add]; congr 2; omega
        rw [Nat.succ_mul]; omega
      · intro v' hv' ℓ' hℓ'
        rcases Nat.lt_succ_iff_lt_or_eq.mp hv' with hlt | heq
        · obtain ⟨u0, hu0⟩ := hhas0 v' hlt ℓ' hℓ'
          exact ⟨⟨u0.val, lt_of_lt_of_le u0.isLt hle⟩, (hpres u0).trans hu0⟩
        · have hv_eq : v' = v := Fin.ext heq
          subst hv_eq
          exact hhas_v ℓ' (List.mem_finRange ℓ') hℓ'
  obtain ⟨sz, f, k, hsz, hmem, hint, hleaf, hhas⟩ := hlayer D.size le_rfl
  obtain ⟨sz', f', k', u_root, _, hsz', _, htop', hmem', hint', hleaf'⟩ :=
    hsplit (prot D.root) f k hmem hint hleaf Set.univ Set.univ (fun _ => 1)
      fun ℓ sz₁ f₁ k₁ hle₁ hpres₁ hmem₁ hint₁ hleaf₁ => by
        cases hlt : (prot D.root).leafOutput ℓ with
        | true =>
          obtain ⟨u0, hu0⟩ := hhas D.root D.root.isLt ℓ hlt
          let u₁ : Fin sz₁ := ⟨u0.val, lt_of_lt_of_le u0.isLt hle₁⟩
          have hsub : (Set.univ ∩ (prot D.root).leafAlice ℓ) ×ˢ
              (Set.univ ∩ (prot D.root).leafBob ℓ) ⊆ f₁ u₁ := by
            rw [hpres₁ u0, hu0, Set.univ_inter, Set.univ_inter]
          obtain ⟨f₂, k₂, hpres₂, hlast₂, hmem₂, hint₂, hleaf₂⟩ :=
            appendNode hmem₁ hint₁ hleaf₁ _ ⟨_, _, rfl⟩ (.internal u₁ u₁)
              (fun _ _ h => by cases h; exact fun q hq => .inl (hsub hq))
              (fun _ h => by cases h)
          exact ⟨sz₁ + 1, f₂, k₂, Fin.last sz₁, Nat.le_succ sz₁, le_rfl, hpres₂, hlast₂,
            hmem₂, hint₂, hleaf₂⟩
        | false =>
          have hemp : (Set.univ ∩ (prot D.root).leafAlice ℓ) ×ˢ
              (Set.univ ∩ (prot D.root).leafBob ℓ) ⊆ {q | S q o₀} := by
            rintro ⟨x, y⟩ ⟨⟨_, hxl⟩, ⟨_, hyl⟩⟩
            have hmem_root : (x, y) ∈ D.feasible D.root := by rw [D.root_eq]; trivial
            rw [hfeas D.root] at hmem_root
            change (prot D.root).run x y = true at hmem_root
            have hrun := (Protocol.run_eq_leafOutput hxl hyl).trans hlt
            rw [hrun] at hmem_root; cases hmem_root
          obtain ⟨f₂, k₂, hpres₂, hlast₂, hmem₂, hint₂, hleaf₂⟩ :=
            appendNode hmem₁ hint₁ hleaf₁ _ ⟨_, _, rfl⟩ (.leaf o₀)
              (fun _ _ h => by cases h) (fun _ h => by cases h; exact hemp)
          exact ⟨sz₁ + 1, f₂, k₂, Fin.last sz₁, Nat.le_succ sz₁, le_rfl, hpres₂, hlast₂,
            hmem₂, hint₂, hleaf₂⟩
  have hroot_eq : f' u_root = Set.univ := by simpa using htop'
  let Drect : FDAG (Rectangles X Y) S := {
    size := sz'
    root := u_root
    feasible := f'
    mem_family := hmem'
    root_eq := hroot_eq
    kind := k'
    internal_subset := hint'
    leaf_subset := hleaf'
  }
  refine (rectDAG_le_of_dag Drect).trans ?_
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsz'
  have hroot_le := hleaves_le D.root
  have hDpos := D.size_pos
  have h2c : 2 ^ c ≤ 2 ^ (3 * c) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2c3 : 2 ^ (3 * c + 3) = 8 * 2 ^ (3 * c) := by rw [pow_add]; ring
  have h1 : D.size * perNode ≤ 3 * 2 ^ (3 * c) * D.size := by
    simp only [perNode]; ring_nf; exact le_rfl
  have h2 : 2 * (prot D.root).leafCount ≤ 2 * 2 ^ (3 * c) * D.size := by
    calc 2 * (prot D.root).leafCount ≤ 2 * 2 ^ c := Nat.mul_le_mul_left 2 hroot_le
      _ ≤ 2 * 2 ^ (3 * c) := Nat.mul_le_mul_left 2 h2c
      _ = 2 * 2 ^ (3 * c) * 1 := (mul_one _).symm
      _ ≤ 2 * 2 ^ (3 * c) * D.size := Nat.mul_le_mul_left _ hDpos
  calc sz' ≤ sz + (prot D.root).leafCount + ((prot D.root).leafCount - 1) := hsz'
    _ ≤ D.size * perNode + 2 * (prot D.root).leafCount := by omega
    _ ≤ 3 * 2 ^ (3 * c) * D.size + 2 * 2 ^ (3 * c) * D.size := Nat.add_le_add h1 h2
    _ ≤ 8 * 2 ^ (3 * c) * D.size := by nlinarith
    _ = 2 ^ (3 * c + 3) * D.size := by rw [h2c3]

end Papers.toc_v016a013
