module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shelly Garion, Andrew W. Cross, "Synthesis
   of CNOT-Dihedral circuits with optimal number of two qubit gates", arXiv:2006.12042 (v1),
   https://arxiv.org/abs/2006.12042v1, DOI: https://doi.org/10.22331/q-2020-12-07-369. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2006_12042.Monomial
public import Mathlib.Data.Set.Card

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.ModEq

/-!
# CNOT-Dihedral Circuits, Layer Decomposition, and Optimal CX Bounds

Formalizes the circuit model, gate-count optimality notions, inductive layer decomposition,
repaired counting corollary, and two-qubit `GL(2, \mathbb{F}_2)`
circuit-length lower bounds of `arXiv:2006.12042v1`:
- `CircuitGate`, `evalGate`, `evalCircuit`, `cxCount`, `csCount`, and circuit subsets
  `fSet n m r` ($F(r)$), `hSet n m r` ($H(r)$), and `fLeSet n m r` ($\bigcup_{k \le r} F(k)$).
- Exact equivalence between circuit realizability and subgroup membership in `localDihedralGroup`,
  `csDihedralGroup`, and `cnotDihedralGroup`.
- Inductive normal-form reductions and cardinality upper bounds for `F(r+1)` and `H(r+1)`
  (, lines 232–254 and 390–428).
- Repaired layer and cumulative counting bounds corresponding to Corollary 5 (lines 265–271),
  along with disjointness `Disjoint (fSet n m 0) (fSet n m 1)` for all `n` and `0 < m`.
- `GL (Fin 2) (ZMod 2)` linear-part lower bounds proving exact minimal `CX`-gate counts for
  1-, 2-, and 3-`CX` classes on two qubits.

## Source correspondence

Corresponds to `CNOT_Dihedral_CS_general_paper_final.tex`
(`arXiv:2006.12042v1`), Section 1 ( at lines 232–254, Corollary 5 at lines
265–271) and Section 2 (proof of  at lines 390–428).

## Formalization notes

Corollary 5 (`CNOT_Dihedral_CS_general_paper_final.tex:265-271`) states `(2m)^n (m/d)^r (n^2-n)^r`
for all operators with at most `r` `CX` gates; that formula bounds only the single layer
`fSet n m r` (`card_fSet_le`), whereas the cumulative bound is the geometric sum `card_fLeSet_le`.
See `Papers/arxiv_2006_12042/Errata.lean` for the formal disproof.
-/

public section

namespace Papers.arxiv_2006_12042

section CircuitModel

/-- Elementary gate in an $n$-qubit circuit over $\{X, T(m), CX, CS, CS^\dagger\}$. -/
inductive CircuitGate (n m : ℕ) : Type
  | x (i : Fin n)
  | t (i : Fin n)
  | cx (i j : Fin n) (hij : i ≠ j)
  | cs (i j : Fin n) (hij : i ≠ j)
  | csInv (i j : Fin n) (hij : i ≠ j)

/-- Projective unitary evaluation of a single `CircuitGate` in `projUnitary n`. -/
noncomputable def evalGate (n m : ℕ) : CircuitGate n m → projUnitary n
  | .x i => pX n i
  | .t i => pT n m i
  | .cx _ _ hij => pCX n hij
  | .cs _ _ hij => pCS n m hij
  | .csInv _ _ hij => (pCS n m hij)⁻¹

@[simp]
lemma evalGate_x (n m : ℕ) (i : Fin n) : evalGate n m (.x i) = pX n i := by rfl

@[simp]
lemma evalGate_t (n m : ℕ) (i : Fin n) : evalGate n m (.t i) = pT n m i := by rfl

@[simp]
lemma evalGate_cx (n m : ℕ) {i j : Fin n} (hij : i ≠ j) :
    evalGate n m (.cx i j hij) = pCX n hij := by rfl

@[simp]
lemma evalGate_cs (n m : ℕ) {i j : Fin n} (hij : i ≠ j) :
    evalGate n m (.cs i j hij) = pCS n m hij := by rfl

@[simp]
lemma evalGate_csInv (n m : ℕ) {i j : Fin n} (hij : i ≠ j) :
    evalGate n m (.csInv i j hij) = (pCS n m hij)⁻¹ := by rfl

/-- Projective unitary evaluation of a circuit list in left-multiplication order. -/
noncomputable def evalCircuit (n m : ℕ) : List (CircuitGate n m) → projUnitary n
  | [] => 1
  | g :: c => evalGate n m g * evalCircuit n m c

@[simp]
lemma evalCircuit_nil (n m : ℕ) : evalCircuit n m [] = 1 := by rfl

@[simp]
lemma evalCircuit_cons (n m : ℕ) (g : CircuitGate n m) (c : List (CircuitGate n m)) :
    evalCircuit n m (g :: c) = evalGate n m g * evalCircuit n m c := by rfl

lemma evalCircuit_singleton (n m : ℕ) (g : CircuitGate n m) :
    evalCircuit n m [g] = evalGate n m g := by
  simp

@[simp]
lemma evalCircuit_append (n m : ℕ) (c₁ c₂ : List (CircuitGate n m)) :
    evalCircuit n m (c₁ ++ c₂) = evalCircuit n m c₁ * evalCircuit n m c₂ := by
  induction c₁ with
  | nil => simp
  | cons g c₁ ih => simp [ih, mul_assoc]

/-- Number of $CX$ gates in a circuit. -/
def cxCount {n m : ℕ} : List (CircuitGate n m) → ℕ
  | [] => 0
  | .cx _ _ _ :: c => cxCount c + 1
  | _ :: c => cxCount c

@[simp]
lemma cxCount_nil (n m : ℕ) : cxCount ([] : List (CircuitGate n m)) = 0 := by rfl

@[simp]
lemma cxCount_x {n m : ℕ} (i : Fin n) (c : List (CircuitGate n m)) :
    cxCount (.x i :: c) = cxCount c := by rfl

@[simp]
lemma cxCount_t {n m : ℕ} (i : Fin n) (c : List (CircuitGate n m)) :
    cxCount (.t i :: c) = cxCount c := by rfl

@[simp]
lemma cxCount_cx {n m : ℕ} {i j : Fin n} (hij : i ≠ j) (c : List (CircuitGate n m)) :
    cxCount (.cx i j hij :: c) = cxCount c + 1 := by rfl

@[simp]
lemma cxCount_cs {n m : ℕ} {i j : Fin n} (hij : i ≠ j) (c : List (CircuitGate n m)) :
    cxCount (.cs i j hij :: c) = cxCount c := by rfl

@[simp]
lemma cxCount_csInv {n m : ℕ} {i j : Fin n} (hij : i ≠ j) (c : List (CircuitGate n m)) :
    cxCount (.csInv i j hij :: c) = cxCount c := by rfl

@[simp]
lemma cxCount_append {n m : ℕ} (c₁ c₂ : List (CircuitGate n m)) :
    cxCount (c₁ ++ c₂) = cxCount c₁ + cxCount c₂ := by
  induction c₁ with
  | nil => simp
  | cons g c₁ ih =>
    cases g <;> simp [ih, Nat.add_right_comm]

/-- Number of $CS$ and $CS^\dagger$ gates in a circuit. -/
def csCount {n m : ℕ} : List (CircuitGate n m) → ℕ
  | [] => 0
  | .cs _ _ _ :: c => csCount c + 1
  | .csInv _ _ _ :: c => csCount c + 1
  | _ :: c => csCount c

@[simp]
lemma csCount_nil (n m : ℕ) : csCount ([] : List (CircuitGate n m)) = 0 := by rfl

@[simp]
lemma csCount_x {n m : ℕ} (i : Fin n) (c : List (CircuitGate n m)) :
    csCount (.x i :: c) = csCount c := by rfl

@[simp]
lemma csCount_t {n m : ℕ} (i : Fin n) (c : List (CircuitGate n m)) :
    csCount (.t i :: c) = csCount c := by rfl

@[simp]
lemma csCount_cx {n m : ℕ} {i j : Fin n} (hij : i ≠ j) (c : List (CircuitGate n m)) :
    csCount (.cx i j hij :: c) = csCount c := by rfl

@[simp]
lemma csCount_cs {n m : ℕ} {i j : Fin n} (hij : i ≠ j) (c : List (CircuitGate n m)) :
    csCount (.cs i j hij :: c) = csCount c + 1 := by rfl

@[simp]
lemma csCount_csInv {n m : ℕ} {i j : Fin n} (hij : i ≠ j) (c : List (CircuitGate n m)) :
    csCount (.csInv i j hij :: c) = csCount c + 1 := by rfl

@[simp]
lemma csCount_append {n m : ℕ} (c₁ c₂ : List (CircuitGate n m)) :
    csCount (c₁ ++ c₂) = csCount c₁ + csCount c₂ := by
  induction c₁ with
  | nil => simp
  | cons g c₁ ih =>
    cases g <;> simp [ih] <;> omega

/-- Boolean predicate checking that a gate is $X$, $T$, or $CX$. -/
def gateIsXTCX {n m : ℕ} : CircuitGate n m → Bool
  | .x _ => true
  | .t _ => true
  | .cx _ _ _ => true
  | .cs _ _ _ => false
  | .csInv _ _ _ => false

@[simp] lemma gateIsXTCX_x {n m : ℕ} (i : Fin n) :
    gateIsXTCX (.x i : CircuitGate n m) = true := by rfl
@[simp] lemma gateIsXTCX_t {n m : ℕ} (i : Fin n) :
    gateIsXTCX (.t i : CircuitGate n m) = true := by rfl
@[simp] lemma gateIsXTCX_cx {n m : ℕ} {i j : Fin n} (hij : i ≠ j) :
    gateIsXTCX (.cx i j hij : CircuitGate n m) = true := by rfl
@[simp] lemma gateIsXTCX_cs {n m : ℕ} {i j : Fin n} (hij : i ≠ j) :
    gateIsXTCX (.cs i j hij : CircuitGate n m) = false := by rfl
@[simp] lemma gateIsXTCX_csInv {n m : ℕ} {i j : Fin n} (hij : i ≠ j) :
    gateIsXTCX (.csInv i j hij : CircuitGate n m) = false := by rfl

/-- Boolean predicate checking that a gate is $X$, $T$, $CS$, or $CS^\dagger$. -/
def gateIsXTCS {n m : ℕ} : CircuitGate n m → Bool
  | .x _ => true
  | .t _ => true
  | .cx _ _ _ => false
  | .cs _ _ _ => true
  | .csInv _ _ _ => true

@[simp] lemma gateIsXTCS_x {n m : ℕ} (i : Fin n) :
    gateIsXTCS (.x i : CircuitGate n m) = true := by rfl
@[simp] lemma gateIsXTCS_t {n m : ℕ} (i : Fin n) :
    gateIsXTCS (.t i : CircuitGate n m) = true := by rfl
@[simp] lemma gateIsXTCS_cx {n m : ℕ} {i j : Fin n} (hij : i ≠ j) :
    gateIsXTCS (.cx i j hij : CircuitGate n m) = false := by rfl
@[simp] lemma gateIsXTCS_cs {n m : ℕ} {i j : Fin n} (hij : i ≠ j) :
    gateIsXTCS (.cs i j hij : CircuitGate n m) = true := by rfl
@[simp] lemma gateIsXTCS_csInv {n m : ℕ} {i j : Fin n} (hij : i ≠ j) :
    gateIsXTCS (.csInv i j hij : CircuitGate n m) = true := by rfl

/-- Boolean predicate checking that a gate is a single-qubit $X$ or $T$ gate. -/
def gateIsXT {n m : ℕ} : CircuitGate n m → Bool
  | .x _ => true
  | .t _ => true
  | .cx _ _ _ => false
  | .cs _ _ _ => false
  | .csInv _ _ _ => false

@[simp] lemma gateIsXT_x {n m : ℕ} (i : Fin n) :
    gateIsXT (.x i : CircuitGate n m) = true := by rfl
@[simp] lemma gateIsXT_t {n m : ℕ} (i : Fin n) :
    gateIsXT (.t i : CircuitGate n m) = true := by rfl
@[simp] lemma gateIsXT_cx {n m : ℕ} {i j : Fin n} (hij : i ≠ j) :
    gateIsXT (.cx i j hij : CircuitGate n m) = false := by rfl
@[simp] lemma gateIsXT_cs {n m : ℕ} {i j : Fin n} (hij : i ≠ j) :
    gateIsXT (.cs i j hij : CircuitGate n m) = false := by rfl
@[simp] lemma gateIsXT_csInv {n m : ℕ} {i j : Fin n} (hij : i ≠ j) :
    gateIsXT (.csInv i j hij : CircuitGate n m) = false := by rfl

/-- Predicate asserting that a circuit uses only $\{X, T, CX\}$ gates. -/
def isXTCXCircuit {n m : ℕ} (c : List (CircuitGate n m)) : Prop :=
  ∀ g ∈ c, gateIsXTCX g = true

lemma isXTCXCircuit_iff {n m : ℕ} (c : List (CircuitGate n m)) :
    isXTCXCircuit c ↔ ∀ g ∈ c, gateIsXTCX g = true := by rfl

/-- Predicate asserting that a circuit uses only $\{X, T, CS, CS^\dagger\}$ gates. -/
def isXTCSCircuit {n m : ℕ} (c : List (CircuitGate n m)) : Prop :=
  ∀ g ∈ c, gateIsXTCS g = true

lemma isXTCSCircuit_iff {n m : ℕ} (c : List (CircuitGate n m)) :
    isXTCSCircuit c ↔ ∀ g ∈ c, gateIsXTCS g = true := by rfl

/-- Predicate asserting that a circuit uses only single-qubit $\{X, T\}$ gates. -/
def isXTCircuit {n m : ℕ} (c : List (CircuitGate n m)) : Prop :=
  ∀ g ∈ c, gateIsXT g = true

lemma isXTCircuit_iff {n m : ℕ} (c : List (CircuitGate n m)) :
    isXTCircuit c ↔ ∀ g ∈ c, gateIsXT g = true := by rfl

lemma isXTCircuit_isXTCXCircuit {n m : ℕ} {c : List (CircuitGate n m)} (hc : isXTCircuit c) :
    isXTCXCircuit c := by
  intro g hg
  have h := hc g hg
  cases g <;> simp_all [gateIsXT, gateIsXTCX]

lemma isXTCircuit_isXTCSCircuit {n m : ℕ} {c : List (CircuitGate n m)} (hc : isXTCircuit c) :
    isXTCSCircuit c := by
  intro g hg
  have h := hc g hg
  cases g <;> simp_all [gateIsXT, gateIsXTCS]

lemma cxCount_eq_zero_of_isXTCircuit {n m : ℕ} {c : List (CircuitGate n m)}
    (hc : isXTCircuit c) : cxCount c = 0 := by
  induction c with
  | nil => rfl
  | cons g c ih =>
    have hg : gateIsXT g = true := hc g List.mem_cons_self
    have hc' : isXTCircuit c := fun g' hg' ↦ hc g' (List.mem_cons_of_mem _ hg')
    cases g <;> simp_all [gateIsXT]

lemma csCount_eq_zero_of_isXTCircuit {n m : ℕ} {c : List (CircuitGate n m)}
    (hc : isXTCircuit c) : csCount c = 0 := by
  induction c with
  | nil => rfl
  | cons g c ih =>
    have hg : gateIsXT g = true := hc g List.mem_cons_self
    have hc' : isXTCircuit c := fun g' hg' ↦ hc g' (List.mem_cons_of_mem _ hg')
    cases g <;> simp_all [gateIsXT]

lemma isXTCircuit_of_isXTCXCircuit_cxCount_zero {n m : ℕ} {c : List (CircuitGate n m)}
    (hc : isXTCXCircuit c) (h0 : cxCount c = 0) : isXTCircuit c := by
  intro g hg
  have h := hc g hg
  cases g with
  | x _ => rfl
  | t _ => rfl
  | cx i j hij =>
    exfalso
    induction c with
    | nil => cases hg
    | cons g' c' ih =>
      rcases List.mem_cons.mp hg with rfl | hmem
      · simp at h0
      · have hc'' : isXTCXCircuit c' := fun x hx ↦ hc x (List.mem_cons_of_mem _ hx)
        have h0' : cxCount c' = 0 := by cases g' <;> simp_all
        exact ih hc'' h0' hmem
  | cs _ _ _ => simp [gateIsXTCX] at h
  | csInv _ _ _ => simp [gateIsXTCX] at h

lemma isXTCircuit_of_isXTCSCircuit_csCount_zero {n m : ℕ} {c : List (CircuitGate n m)}
    (hc : isXTCSCircuit c) (h0 : csCount c = 0) : isXTCircuit c := by
  intro g hg
  have h := hc g hg
  cases g with
  | x _ => rfl
  | t _ => rfl
  | cx _ _ _ => simp [gateIsXTCS] at h
  | cs i j hij =>
    exfalso
    induction c with
    | nil => cases hg
    | cons g' c' ih =>
      rcases List.mem_cons.mp hg with rfl | hmem
      · simp at h0
      · have hc'' : isXTCSCircuit c' := fun x hx ↦ hc x (List.mem_cons_of_mem _ hx)
        have h0' : csCount c' = 0 := by cases g' <;> simp_all
        exact ih hc'' h0' hmem
  | csInv i j hij =>
    exfalso
    induction c with
    | nil => cases hg
    | cons g' c' ih =>
      rcases List.mem_cons.mp hg with rfl | hmem
      · simp at h0
      · have hc'' : isXTCSCircuit c' := fun x hx ↦ hc x (List.mem_cons_of_mem _ hx)
        have h0' : csCount c' = 0 := by cases g' <;> simp_all
        exact ih hc'' h0' hmem

lemma evalCircuit_mem_localDihedralGroup {n m : ℕ} {c : List (CircuitGate n m)}
    (hc : isXTCircuit c) : evalCircuit n m c ∈ localDihedralGroup n m := by
  induction c with
  | nil => exact one_mem _
  | cons g c ih =>
    have hg : gateIsXT g = true := hc g List.mem_cons_self
    have hc' : isXTCircuit c := fun g' hg' ↦ hc g' (List.mem_cons_of_mem _ hg')
    cases g with
    | x i => simpa using mul_mem (pX_mem_localDihedral n m i) (ih hc')
    | t i => simpa using mul_mem (pT_mem_localDihedral n m i) (ih hc')
    | cx _ _ _ => simp [gateIsXT] at hg
    | cs _ _ _ => simp [gateIsXT] at hg
    | csInv _ _ _ => simp [gateIsXT] at hg

lemma evalCircuit_mem_csDihedralGroup {n m : ℕ} {c : List (CircuitGate n m)}
    (hc : isXTCSCircuit c) : evalCircuit n m c ∈ csDihedralGroup n m := by
  induction c with
  | nil => exact one_mem _
  | cons g c ih =>
    have hg : gateIsXTCS g = true := hc g List.mem_cons_self
    have hc' : isXTCSCircuit c := fun g' hg' ↦ hc g' (List.mem_cons_of_mem _ hg')
    cases g with
    | x i =>
      simpa using mul_mem
        (localDihedralGroup_le_csDihedralGroup n m (pX_mem_localDihedral n m i)) (ih hc')
    | t i =>
      simpa using mul_mem
        (localDihedralGroup_le_csDihedralGroup n m (pT_mem_localDihedral n m i)) (ih hc')
    | cx _ _ _ => simp [gateIsXTCS] at hg
    | cs _ _ hij => simpa using mul_mem (pCS_mem_csDihedralGroup n m hij) (ih hc')
    | csInv _ _ hij =>
      simpa using mul_mem (inv_mem (pCS_mem_csDihedralGroup n m hij)) (ih hc')

lemma evalCircuit_mem_cnotDihedralGroup {n m : ℕ} (c : List (CircuitGate n m)) :
    evalCircuit n m c ∈ cnotDihedralGroup n m := by
  induction c with
  | nil => exact one_mem _
  | cons g c ih =>
    cases g with
    | x i =>
      simpa using mul_mem
        (localDihedralGroup_le_cnotDihedralGroup n m (pX_mem_localDihedral n m i)) ih
    | t i =>
      simpa using mul_mem
        (localDihedralGroup_le_cnotDihedralGroup n m (pT_mem_localDihedral n m i)) ih
    | cx _ _ hij => simpa using mul_mem (pCX_mem_cnotDihedralGroup n m hij) ih
    | cs _ _ hij => simpa using mul_mem (pCS_mem_cnotDihedralGroup n m hij) ih
    | csInv _ _ hij => simpa using mul_mem (inv_mem (pCS_mem_cnotDihedralGroup n m hij)) ih

private lemma exists_xt_circuit_of_pow_pT (n m : ℕ) (i : Fin n) (k : ℕ) :
    ∃ c : List (CircuitGate n m), isXTCircuit c ∧ evalCircuit n m c = pT n m i ^ k := by
  refine ⟨List.replicate k (.t i), ?_, ?_⟩
  · intro g hg
    rw [List.mem_replicate] at hg
    rw [hg.2]
    rfl
  · induction k with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ, evalCircuit_cons, evalGate_t, ih, pow_succ']

private noncomputable def evalCircuitSubgroup {n m : ℕ} (pred : CircuitGate n m → Bool)
    (hinv : ∀ g : CircuitGate n m, pred g = true → ∃ cg : List (CircuitGate n m),
      (∀ g' ∈ cg, pred g' = true) ∧ evalCircuit n m cg = (evalGate n m g)⁻¹) :
    Subgroup (projUnitary n) where
  carrier := {v : projUnitary n | ∃ c : List (CircuitGate n m),
    (∀ g ∈ c, pred g = true) ∧ evalCircuit n m c = v}
  one_mem' := ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h), rfl⟩
  mul_mem' := by
    rintro a b ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩
    refine ⟨c₁ ++ c₂, fun g hg ↦ ?_, evalCircuit_append n m c₁ c₂⟩
    rcases List.mem_append.mp hg with hg | hg
    · exact hc₁ g hg
    · exact hc₂ g hg
  inv_mem' := by
    rintro a ⟨c, hc, rfl⟩
    induction c with
    | nil => exact ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h), by simp⟩
    | cons g c ih =>
      have hg : pred g = true := hc g List.mem_cons_self
      have hc' : ∀ g' ∈ c, pred g' = true := fun g' hg' ↦ hc g' (List.mem_cons_of_mem _ hg')
      obtain ⟨cinv, hcinv, hecinv⟩ := ih hc'
      obtain ⟨cg, hcg, hecg⟩ := hinv g hg
      refine ⟨cinv ++ cg, fun g' hg' ↦ ?_, ?_⟩
      · rcases List.mem_append.mp hg' with hg' | hg'
        · exact hcinv g' hg'
        · exact hcg g' hg'
      · rw [evalCircuit_append, hecinv, hecg, evalCircuit_cons, mul_inv_rev]

/-- When `0 < m`, every element of `localDihedralGroup n m` is realized by a circuit over
`{X, T}`. -/
theorem exists_xt_circuit_of_mem_localDihedral {n m : ℕ} (hm : 0 < m)
    {u : projUnitary n} (hu : u ∈ localDihedralGroup n m) :
    ∃ c : List (CircuitGate n m), isXTCircuit c ∧ evalCircuit n m c = u := by
  let S := evalCircuitSubgroup (n := n) (m := m) gateIsXT fun g hg ↦ by
    cases g with
    | x i =>
      exact ⟨[.x i], fun g' hg' ↦ by rcases List.mem_singleton.mp hg' with rfl; rfl, by simp⟩
    | t i =>
      obtain ⟨ct, hct, hect⟩ := exists_xt_circuit_of_pow_pT n m i (m - 1)
      exact ⟨ct, hct, by rw [hect, ← pT_inv_eq_pow hm i, evalGate_t]⟩
    | cx _ _ _ => simp [gateIsXT] at hg
    | cs _ _ _ => simp [gateIsXT] at hg
    | csInv _ _ _ => simp [gateIsXT] at hg
  have hle : localDihedralGroup n m ≤ S := by
    rw [localDihedralGroup_def, Subgroup.closure_le]
    rintro g (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨[.x i], fun g' hg' ↦ by rcases List.mem_singleton.mp hg' with rfl; rfl, by simp⟩
    · exact ⟨[.t i], fun g' hg' ↦ by rcases List.mem_singleton.mp hg' with rfl; rfl, by simp⟩
  exact hle hu

/-- When `0 < m`, every element of `cnotDihedralGroup n m` is realized by a circuit over
`{X, T, CX}`. -/
theorem exists_xt_cx_circuit_of_mem_cnotDihedral {n m : ℕ} (hm : 0 < m)
    {u : projUnitary n} (hu : u ∈ cnotDihedralGroup n m) :
    ∃ c : List (CircuitGate n m), isXTCXCircuit c ∧ evalCircuit n m c = u := by
  let S := evalCircuitSubgroup (n := n) (m := m) gateIsXTCX fun g hg ↦ by
    cases g with
    | x i =>
      exact ⟨[.x i], fun g' hg' ↦ by rcases List.mem_singleton.mp hg' with rfl; rfl, by simp⟩
    | t i =>
      obtain ⟨ct, hct, hect⟩ := exists_xt_circuit_of_pow_pT n m i (m - 1)
      exact ⟨ct, isXTCircuit_isXTCXCircuit hct,
        by rw [hect, ← pT_inv_eq_pow hm i, evalGate_t]⟩
    | cx i j hij =>
      exact ⟨[.cx i j hij], fun g' hg' ↦ by rcases List.mem_singleton.mp hg' with rfl; rfl,
        by simp⟩
    | cs _ _ _ => simp [gateIsXTCX] at hg
    | csInv _ _ _ => simp [gateIsXTCX] at hg
  have hle : cnotDihedralGroup n m ≤ S := by
    rw [cnotDihedralGroup_def, Subgroup.closure_le]
    rintro g ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, j, hij, rfl⟩)
    · exact ⟨[.x i], fun g' hg' ↦ by rcases List.mem_singleton.mp hg' with rfl; rfl, by simp⟩
    · exact ⟨[.t i], fun g' hg' ↦ by rcases List.mem_singleton.mp hg' with rfl; rfl, by simp⟩
    · exact ⟨[.cx i j hij], fun g' hg' ↦ by rcases List.mem_singleton.mp hg' with rfl; rfl,
        by simp⟩
  exact hle hu

/-- When `0 < m`, every element of `csDihedralGroup n m` is realized by a circuit over
`{X, T, CS, CS†}`. -/
theorem exists_xt_cs_circuit_of_mem_csDihedral {n m : ℕ} (hm : 0 < m)
    {u : projUnitary n} (hu : u ∈ csDihedralGroup n m) :
    ∃ c : List (CircuitGate n m), isXTCSCircuit c ∧ evalCircuit n m c = u := by
  let S := evalCircuitSubgroup (n := n) (m := m) gateIsXTCS fun g hg ↦ by
    cases g with
    | x i =>
      exact ⟨[.x i], fun g' hg' ↦ by rcases List.mem_singleton.mp hg' with rfl; rfl, by simp⟩
    | t i =>
      obtain ⟨ct, hct, hect⟩ := exists_xt_circuit_of_pow_pT n m i (m - 1)
      exact ⟨ct, isXTCircuit_isXTCSCircuit hct,
        by rw [hect, ← pT_inv_eq_pow hm i, evalGate_t]⟩
    | cx _ _ _ => simp [gateIsXTCS] at hg
    | cs i j hij =>
      exact ⟨[.csInv i j hij], fun g' hg' ↦ by rcases List.mem_singleton.mp hg' with rfl; rfl,
        by simp⟩
    | csInv i j hij =>
      exact ⟨[.cs i j hij], fun g' hg' ↦ by rcases List.mem_singleton.mp hg' with rfl; rfl,
        by simp⟩
  have hle : csDihedralGroup n m ≤ S := by
    rw [csDihedralGroup_def, Subgroup.closure_le]
    rintro g ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, j, hij, rfl⟩)
    · exact ⟨[.x i], fun g' hg' ↦ by rcases List.mem_singleton.mp hg' with rfl; rfl, by simp⟩
    · exact ⟨[.t i], fun g' hg' ↦ by rcases List.mem_singleton.mp hg' with rfl; rfl, by simp⟩
    · exact ⟨[.cs i j hij], fun g' hg' ↦ by rcases List.mem_singleton.mp hg' with rfl; rfl,
        by simp⟩
  exact hle hu

end CircuitModel

section LayersAndMainTheorem

/-- Subset $F(r)$ of operators in `projUnitary n` implementable with $r$ $CX$ gates and any
number of $X$ and $T(m)$ gates. -/
def fSet (n m r : ℕ) : Set (projUnitary n) :=
  {u | ∃ c : List (CircuitGate n m), isXTCXCircuit c ∧ cxCount c = r ∧ evalCircuit n m c = u}

lemma mem_fSet_iff {n m r : ℕ} {u : projUnitary n} :
    u ∈ fSet n m r ↔
      ∃ c : List (CircuitGate n m), isXTCXCircuit c ∧ cxCount c = r ∧ evalCircuit n m c = u := by
  rfl

/-- Subset $H(r)$ of operators in `projUnitary n` implementable with $r$ $CS$ or $CS^\dagger$ gates
and any number of $X$ and $T(m)$ gates. -/
def hSet (n m r : ℕ) : Set (projUnitary n) :=
  {u | ∃ c : List (CircuitGate n m), isXTCSCircuit c ∧ csCount c = r ∧ evalCircuit n m c = u}

lemma mem_hSet_iff {n m r : ℕ} {u : projUnitary n} :
    u ∈ hSet n m r ↔
      ∃ c : List (CircuitGate n m), isXTCSCircuit c ∧ csCount c = r ∧ evalCircuit n m c = u := by
  rfl

/-- Subset of operators in `projUnitary n` implementable with at most $r$ $CX$ gates and any number
of $X$ and $T(m)$ gates. -/
def fLeSet (n m r : ℕ) : Set (projUnitary n) :=
  {u | ∃ k ≤ r, u ∈ fSet n m k}

lemma mem_fLeSet_iff {n m r : ℕ} {u : projUnitary n} :
    u ∈ fLeSet n m r ↔ ∃ k ≤ r, u ∈ fSet n m k := by rfl

/-- Predicate stating that `u` requires exactly `r` $CX$ gates over $\{X, T, CX, CS, CS^\dagger\}$,
i.e. has a circuit with `r` $CX$ gates and admits no circuit with strictly fewer $CX$ gates. -/
def hasExactCXCountCS (n m r : ℕ) (u : projUnitary n) : Prop :=
  (∃ c : List (CircuitGate n m), cxCount c = r ∧ evalCircuit n m c = u) ∧
    ∀ c : List (CircuitGate n m), evalCircuit n m c = u → r ≤ cxCount c

lemma hasExactCXCountCS_iff {n m r : ℕ} {u : projUnitary n} :
    hasExactCXCountCS n m r u ↔
      (∃ c : List (CircuitGate n m), cxCount c = r ∧ evalCircuit n m c = u) ∧
        ∀ c : List (CircuitGate n m), evalCircuit n m c = u → r ≤ cxCount c := by rfl

/-- Minimum number of $CX$ gates required to implement `u` over $\{X, T, CX, CS, CS^\dagger\}$
(meaningful for `u ∈ cnotDihedralGroup n m`). -/
noncomputable def minCXCountCS (n m : ℕ) (u : projUnitary n) : ℕ :=
  sInf {k : ℕ | ∃ c : List (CircuitGate n m), cxCount c = k ∧ evalCircuit n m c = u}

lemma minCXCountCS_eq_of_hasExact {n m r : ℕ} {u : projUnitary n}
    (hu : hasExactCXCountCS n m r u) : minCXCountCS n m u = r := by
  apply le_antisymm
  · obtain ⟨c, hc, he⟩ := hu.1
    exact Nat.sInf_le ⟨c, hc, he⟩
  · refine le_csInf ?_ ?_
    · obtain ⟨c, hc, he⟩ := hu.1
      exact ⟨r, c, hc, he⟩
    · rintro k ⟨c, rfl, he⟩
      exact hu.2 c he

lemma hasExactCXCountCS_of_mem_cnotDihedral {n m : ℕ} {u : projUnitary n}
    (hu : u ∈ cnotDihedralGroup n m) (hm : 0 < m) :
    hasExactCXCountCS n m (minCXCountCS n m u) u := by
  have hne : {k : ℕ | ∃ c : List (CircuitGate n m), cxCount c = k ∧
      evalCircuit n m c = u}.Nonempty := by
    obtain ⟨c, _, he⟩ := exists_xt_cx_circuit_of_mem_cnotDihedral hm hu
    exact ⟨cxCount c, c, rfl, he⟩
  refine ⟨Nat.sInf_mem hne, ?_⟩
  intro c he
  exact Nat.sInf_le ⟨c, rfl, he⟩

lemma mem_fSet_zero_iff {n m : ℕ} (hm : 0 < m) (u : projUnitary n) :
    u ∈ fSet n m 0 ↔ u ∈ localDihedralGroup n m := by
  constructor
  · rintro ⟨c, hc, h0, rfl⟩
    exact evalCircuit_mem_localDihedralGroup (isXTCircuit_of_isXTCXCircuit_cxCount_zero hc h0)
  · intro hu
    obtain ⟨c, hc, rfl⟩ := exists_xt_circuit_of_mem_localDihedral hm hu
    exact ⟨c, isXTCircuit_isXTCXCircuit hc, cxCount_eq_zero_of_isXTCircuit hc, rfl⟩

lemma mem_hSet_zero_iff {n m : ℕ} (hm : 0 < m) (u : projUnitary n) :
    u ∈ hSet n m 0 ↔ u ∈ localDihedralGroup n m := by
  constructor
  · rintro ⟨c, hc, h0, rfl⟩
    exact evalCircuit_mem_localDihedralGroup (isXTCircuit_of_isXTCSCircuit_csCount_zero hc h0)
  · intro hu
    obtain ⟨c, hc, rfl⟩ := exists_xt_circuit_of_mem_localDihedral hm hu
    exact ⟨c, isXTCircuit_isXTCSCircuit hc, csCount_eq_zero_of_isXTCircuit hc, rfl⟩

lemma fSet_subset_cnotDihedralGroup (n m r : ℕ) :
    fSet n m r ⊆ (cnotDihedralGroup n m : Set (projUnitary n)) := by
  rintro u ⟨c, _, _, rfl⟩
  exact evalCircuit_mem_cnotDihedralGroup c

lemma hSet_subset_csDihedralGroup (n m r : ℕ) :
    hSet n m r ⊆ (csDihedralGroup n m : Set (projUnitary n)) := by
  rintro u ⟨c, hc, _, rfl⟩
  exact evalCircuit_mem_csDihedralGroup hc

lemma mul_fSet_of_mem_localDihedral {n m r : ℕ} (hm : 0 < m)
    {v u : projUnitary n} (hv : v ∈ localDihedralGroup n m) (hu : u ∈ fSet n m r) :
    v * u ∈ fSet n m r := by
  obtain ⟨cv, hcv, rfl⟩ := exists_xt_circuit_of_mem_localDihedral hm hv
  obtain ⟨cu, hcu, hcnt, rfl⟩ := hu
  refine ⟨cv ++ cu, fun g hg ↦ ?_, ?_, evalCircuit_append n m cv cu⟩
  · rcases List.mem_append.mp hg with hg | hg
    · exact isXTCircuit_isXTCXCircuit hcv g hg
    · exact hcu g hg
  · rw [cxCount_append, cxCount_eq_zero_of_isXTCircuit hcv, zero_add, hcnt]

lemma mul_hSet_of_mem_localDihedral {n m r : ℕ} (hm : 0 < m)
    {v u : projUnitary n} (hv : v ∈ localDihedralGroup n m) (hu : u ∈ hSet n m r) :
    v * u ∈ hSet n m r := by
  obtain ⟨cv, hcv, rfl⟩ := exists_xt_circuit_of_mem_localDihedral hm hv
  obtain ⟨cu, hcu, hcnt, rfl⟩ := hu
  refine ⟨cv ++ cu, fun g hg ↦ ?_, ?_, evalCircuit_append n m cv cu⟩
  · rcases List.mem_append.mp hg with hg | hg
    · exact isXTCircuit_isXTCSCircuit hcv g hg
    · exact hcu g hg
  · rw [csCount_append, csCount_eq_zero_of_isXTCircuit hcv, zero_add, hcnt]

private lemma split_first_cx {n m r : ℕ} (c : List (CircuitGate n m))
    (hc : isXTCXCircuit c) (hcnt : cxCount c = r + 1) :
    ∃ (c₁ c₂ : List (CircuitGate n m)) (i j : Fin n) (hij : i ≠ j),
      c = c₁ ++ [.cx i j hij] ++ c₂ ∧ isXTCircuit c₁ ∧ isXTCXCircuit c₂ ∧ cxCount c₂ = r := by
  induction c with
  | nil => simp at hcnt
  | cons g c ih =>
    have hg : gateIsXTCX g = true := hc g List.mem_cons_self
    have hc' : isXTCXCircuit c := fun g' hg' ↦ hc g' (List.mem_cons_of_mem _ hg')
    cases g with
    | x q =>
      rw [cxCount_x] at hcnt
      obtain ⟨c₁, c₂, i, j, hij, hsplit, hc₁, hc₂, hr⟩ := ih hc' hcnt
      refine ⟨.x q :: c₁, c₂, i, j, hij, by simp [hsplit], fun g' hg' ↦ ?_, hc₂, hr⟩
      rcases List.mem_cons.mp hg' with rfl | hg'
      · rfl
      · exact hc₁ g' hg'
    | t q =>
      rw [cxCount_t] at hcnt
      obtain ⟨c₁, c₂, i, j, hij, hsplit, hc₁, hc₂, hr⟩ := ih hc' hcnt
      refine ⟨.t q :: c₁, c₂, i, j, hij, by simp [hsplit], fun g' hg' ↦ ?_, hc₂, hr⟩
      rcases List.mem_cons.mp hg' with rfl | hg'
      · rfl
      · exact hc₁ g' hg'
    | cx i j hij =>
      rw [cxCount_cx] at hcnt
      exact ⟨[], c, i, j, hij, by simp, fun _ h ↦ False.elim (List.not_mem_nil h), hc',
        by omega⟩
    | cs _ _ _ => simp [gateIsXTCX] at hg
    | csInv _ _ _ => simp [gateIsXTCX] at hg

private lemma split_first_cs {n m r : ℕ} (c : List (CircuitGate n m))
    (hc : isXTCSCircuit c) (hcnt : csCount c = r + 1) :
    ∃ (c₁ c₂ : List (CircuitGate n m)) (i j : Fin n) (hij : i ≠ j) (e : ℤ),
      (e = 1 ∨ e = -1) ∧
        evalCircuit n m c = evalCircuit n m c₁ * pCS n m hij ^ e * evalCircuit n m c₂ ∧
        isXTCircuit c₁ ∧ isXTCSCircuit c₂ ∧ csCount c₂ = r := by
  induction c with
  | nil => simp at hcnt
  | cons g c ih =>
    have hg : gateIsXTCS g = true := hc g List.mem_cons_self
    have hc' : isXTCSCircuit c := fun g' hg' ↦ hc g' (List.mem_cons_of_mem _ hg')
    cases g with
    | x q =>
      rw [csCount_x] at hcnt
      obtain ⟨c₁, c₂, i, j, hij, e, he, heq, hc₁, hc₂, hr⟩ := ih hc' hcnt
      refine ⟨.x q :: c₁, c₂, i, j, hij, e, he, ?_, fun g' hg' ↦ ?_, hc₂, hr⟩
      · simp [heq, mul_assoc]
      · rcases List.mem_cons.mp hg' with rfl | hg'
        · rfl
        · exact hc₁ g' hg'
    | t q =>
      rw [csCount_t] at hcnt
      obtain ⟨c₁, c₂, i, j, hij, e, he, heq, hc₁, hc₂, hr⟩ := ih hc' hcnt
      refine ⟨.t q :: c₁, c₂, i, j, hij, e, he, ?_, fun g' hg' ↦ ?_, hc₂, hr⟩
      · simp [heq, mul_assoc]
      · rcases List.mem_cons.mp hg' with rfl | hg'
        · rfl
        · exact hc₁ g' hg'
    | cx _ _ _ => simp [gateIsXTCS] at hg
    | cs i j hij =>
      rw [csCount_cs] at hcnt
      refine ⟨[], c, i, j, hij, 1, Or.inl rfl, ?_,
        fun _ h ↦ False.elim (List.not_mem_nil h), hc', by omega⟩
      simp
    | csInv i j hij =>
      rw [csCount_csInv] at hcnt
      refine ⟨[], c, i, j, hij, -1, Or.inr rfl, ?_,
        fun _ h ↦ False.elim (List.not_mem_nil h), hc', by omega⟩
      simp

private lemma absorb_xt_cx {n m r : ℕ} (hm : 0 < m) {i j : Fin n} (hij : i ≠ j)
    (c₁ : List (CircuitGate n m)) (hc₁ : isXTCircuit c₁)
    {u' : projUnitary n} (hu' : u' ∈ fSet n m r) :
    ∃ (l : ℕ) (u'' : projUnitary n), u'' ∈ fSet n m r ∧
      evalCircuit n m c₁ * pCX n hij * u' = pT n m j ^ l * pCX n hij * u'' := by
  induction c₁ generalizing u' with
  | nil => exact ⟨0, u', hu', by simp⟩
  | cons g c₁ ih =>
    have hg : gateIsXT g = true := hc₁ g List.mem_cons_self
    have hc₁' : isXTCircuit c₁ := fun g' hg' ↦ hc₁ g' (List.mem_cons_of_mem _ hg')
    obtain ⟨l, u'', hu'', heq⟩ := ih hc₁' hu'
    rw [evalCircuit_cons, mul_assoc, mul_assoc, ← mul_assoc (evalCircuit n m c₁), heq]
    cases g with
    | x q =>
      rw [evalGate_x]
      by_cases hqi : q = i
      · subst hqi
        refine ⟨l, (pX n q * pX n j) * u'', mul_fSet_of_mem_localDihedral hm
          (mul_mem (pX_mem_localDihedral n m q) (pX_mem_localDihedral n m j)) hu'', ?_⟩
        calc pX n q * (pT n m j ^ l * pCX n hij * u'')
            = (pX n q * pT n m j ^ l) * pCX n hij * u'' := by simp only [mul_assoc]
          _ = (pT n m j ^ l * pX n q) * pCX n hij * u'' := by
              rw [Commute.pow_right (pX_pT_comm n m hij) l]
          _ = pT n m j ^ l * (pX n q * pCX n hij) * u'' := by simp only [mul_assoc]
          _ = pT n m j ^ l * (pCX n hij * (pX n q * pX n j)) * u'' := by
              rw [pX_fst_mul_pCX n hij]
          _ = pT n m j ^ l * pCX n hij * ((pX n q * pX n j) * u'') := by
              simp only [mul_assoc]
      · by_cases hqj : q = j
        · subst hqj
          have hpow_neg : (pT n m q ^ l)⁻¹ = pT n m q ^ (l * (m - 1)) := by
            rw [← inv_pow, pT_inv_eq_pow hm q, ← pow_mul, mul_comm]
          have hcomm : pX n q * pT n m q ^ l = pT n m q ^ (l * (m - 1)) * pX n q := by
            have h := congrArg (fun g ↦ g * pX n q) (pX_pT_zpow_pX n m q (l : ℤ))
            rw [zpow_natCast, zpow_neg, zpow_natCast, hpow_neg] at h
            simpa [mul_assoc, pX_mul_self] using h
          refine ⟨l * (m - 1), pX n q * u'',
            mul_fSet_of_mem_localDihedral hm (pX_mem_localDihedral n m q) hu'', ?_⟩
          calc pX n q * (pT n m q ^ l * pCX n hij * u'')
              = (pX n q * pT n m q ^ l) * pCX n hij * u'' := by simp only [mul_assoc]
            _ = pT n m q ^ (l * (m - 1)) * (pX n q * pCX n hij) * u'' := by
                rw [hcomm]; simp only [mul_assoc]
            _ = pT n m q ^ (l * (m - 1)) * (pCX n hij * pX n q) * u'' := by
                rw [pX_snd_comm_pCX n hij]
            _ = pT n m q ^ (l * (m - 1)) * pCX n hij * (pX n q * u'') := by
                simp only [mul_assoc]
        · refine ⟨l, pX n q * u'',
            mul_fSet_of_mem_localDihedral hm (pX_mem_localDihedral n m q) hu'', ?_⟩
          calc pX n q * (pT n m j ^ l * pCX n hij * u'')
              = (pX n q * pT n m j ^ l) * pCX n hij * u'' := by simp only [mul_assoc]
            _ = pT n m j ^ l * (pX n q * pCX n hij) * u'' := by
                rw [Commute.pow_right (pX_pT_comm n m hqj) l]; simp only [mul_assoc]
            _ = pT n m j ^ l * pCX n hij * (pX n q * u'') := by
                rw [pX_other_comm_pCX n hij hqi hqj]; simp only [mul_assoc]
    | t q =>
      rw [evalGate_t]
      by_cases hqj : q = j
      · subst hqj
        refine ⟨l + 1, u'', hu'', ?_⟩
        rw [← mul_assoc, ← mul_assoc, ← pow_succ']
      · refine ⟨l, pT n m q * u'',
          mul_fSet_of_mem_localDihedral hm (pT_mem_localDihedral n m q) hu'', ?_⟩
        calc pT n m q * (pT n m j ^ l * pCX n hij * u'')
            = (pT n m q * pT n m j ^ l) * pCX n hij * u'' := by simp only [mul_assoc]
          _ = pT n m j ^ l * (pT n m q * pCX n hij) * u'' := by
              rw [Commute.pow_right (pT_comm n m q j) l]; simp only [mul_assoc]
          _ = pT n m j ^ l * pCX n hij * (pT n m q * u'') := by
              rw [pT_other_comm_pCX n m hij hqj]; simp only [mul_assoc]
    | cx _ _ _ => simp [gateIsXT] at hg
    | cs _ _ _ => simp [gateIsXT] at hg
    | csInv _ _ _ => simp [gateIsXT] at hg

private lemma pT_block_mul_pCX {n m : ℕ} (hm : 0 < m) {i j : Fin n} (hij : i ≠ j) (q : ℕ) :
    ∃ w : projUnitary n, w ∈ localDihedralGroup n m ∧
      (pT n m j ^ (m / Nat.gcd m 2)) ^ q * pCX n hij = pCX n hij * w := by
  have hdvd : Nat.gcd m 2 ∣ 2 := Nat.gcd_dvd_right m 2
  rcases Nat.dvd_prime Nat.prime_two |>.mp hdvd with h1 | h2
  · rw [h1, Nat.div_one, pT_pow_self hm j, one_pow, one_mul]
    exact ⟨1, one_mem _, by rw [mul_one]⟩
  · have heven : Even m := even_iff_two_dvd.mpr (h2 ▸ Nat.gcd_dvd_left m 2)
    rw [h2, pT_half_eq_pZ hm heven j]
    have hpow : pZ n j ^ q * pCX n hij = pCX n hij * (pZ n i * pZ n j) ^ q := by
      induction q with
      | zero => simp
      | succ q ih =>
        calc pZ n j ^ (q + 1) * pCX n hij
            = pZ n j * (pZ n j ^ q * pCX n hij) := by rw [pow_succ', mul_assoc]
          _ = (pZ n j * pCX n hij) * (pZ n i * pZ n j) ^ q := by rw [ih, mul_assoc]
          _ = pCX n hij * (pZ n i * pZ n j) ^ (q + 1) := by
              rw [pZ_snd_mul_pCX n hij, pow_succ', mul_assoc]
    have hz_mem : ∀ k : Fin n, pZ n k ∈ localDihedralGroup n m := by
      intro k
      rw [← pT_half_eq_pZ hm heven k]
      exact pow_mem (pT_mem_localDihedral n m k) _
    exact ⟨(pZ n i * pZ n j) ^ q, pow_mem (mul_mem (hz_mem i) (hz_mem j)) q, hpow⟩

/-- Inductive decomposition for $F(r+1)$ when `0 < m`: every element of `fSet n m (r + 1)` can
be written as `pT n m j ^ l * pCX n hij * u'` with `l < m / gcd m 2`, `i ≠ j`, and
`u' ∈ fSet n m r`. -/
theorem fSet_succ_decomposition {n m r : ℕ} (hm : 0 < m) {u : projUnitary n}
    (hu : u ∈ fSet n m (r + 1)) :
    ∃ (i j : Fin n) (hij : i ≠ j) (l : ℕ) (_hl : l < m / Nat.gcd m 2) (u' : projUnitary n),
      u' ∈ fSet n m r ∧ u = pT n m j ^ l * pCX n hij * u' := by
  obtain ⟨c, hc, hcnt, rfl⟩ := hu
  obtain ⟨c₁, c₂, i, j, hij, hsplit, hc₁, hc₂, hr⟩ := split_first_cx c hc hcnt
  have heval : evalCircuit n m c = evalCircuit n m c₁ * pCX n hij * evalCircuit n m c₂ := by
    rw [hsplit]
    simp [mul_assoc]
  have hu₂ : evalCircuit n m c₂ ∈ fSet n m r := ⟨c₂, hc₂, hr, rfl⟩
  obtain ⟨l₀, u₁, hu₁, heq⟩ := absorb_xt_cx hm hij c₁ hc₁ hu₂
  let d := Nat.gcd m 2
  have hd_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left m 2))
    (Nat.gcd_pos_of_pos_left 2 hm)
  let q := l₀ / (m / d)
  let l := l₀ % (m / d)
  have hl : l < m / d := Nat.mod_lt l₀ hd_pos
  have hdiv : l + (m / d) * q = l₀ := by
    dsimp only [q, l]
    rw [Nat.add_comm, Nat.div_add_mod]
  obtain ⟨w, hw, hw_eq⟩ := pT_block_mul_pCX hm hij q
  refine ⟨i, j, hij, l, hl, w * u₁, mul_fSet_of_mem_localDihedral hm hw hu₁, ?_⟩
  rw [heval, heq, ← hdiv, pow_add, pow_mul]
  calc pT n m j ^ l * (pT n m j ^ (m / d)) ^ q * pCX n hij * u₁
      = pT n m j ^ l * ((pT n m j ^ (m / d)) ^ q * pCX n hij) * u₁ := by
        simp only [mul_assoc]
    _ = pT n m j ^ l * (pCX n hij * w) * u₁ := by rw [hw_eq]
    _ = pT n m j ^ l * pCX n hij * (w * u₁) := by simp only [mul_assoc]

private lemma absorb_xt_cs {n m r : ℕ} (hm : 0 < m) {i j : Fin n} (hij : i < j)
    (c₁ : List (CircuitGate n m)) (hc₁ : isXTCircuit c₁)
    {e₀ : ℤ} (he₀ : e₀ = 1 ∨ e₀ = -1) {u' : projUnitary n} (hu' : u' ∈ hSet n m r) :
    ∃ (e : ℤ) (u'' : projUnitary n), (e = 1 ∨ e = -1) ∧ u'' ∈ hSet n m r ∧
      evalCircuit n m c₁ * pCS n m hij.ne ^ e₀ * u' = pCS n m hij.ne ^ e * u'' := by
  induction c₁ generalizing e₀ u' with
  | nil => exact ⟨e₀, u', he₀, hu', by simp⟩
  | cons g c₁ ih =>
    have hg : gateIsXT g = true := hc₁ g List.mem_cons_self
    have hc₁' : isXTCircuit c₁ := fun g' hg' ↦ hc₁ g' (List.mem_cons_of_mem _ hg')
    obtain ⟨e, u'', he, hu'', heq⟩ := ih hc₁' he₀ hu'
    rw [evalCircuit_cons, mul_assoc (evalGate n m g), mul_assoc (evalGate n m g), heq]
    cases g with
    | x q =>
      rw [evalGate_x]
      have hS_mem : ∀ (k : Fin n) (s : ℤ), pS n m k ^ s ∈ localDihedralGroup n m := by
        intro k s
        rw [pS_eq_pT_sq]
        exact zpow_mem (pow_mem (pT_mem_localDihedral n m k) 2) s
      by_cases hqi : q = i
      · subst hqi
        have hconj : pX n q * pCS n m hij.ne ^ e =
            pCS n m hij.ne ^ (-e) * (pS n m j ^ e * pX n q) := by
          have h := congrArg (fun g ↦ g * pX n q) (pX_fst_conj_pCS_zpow n m hij.ne e)
          simpa [mul_assoc, pX_mul_self] using h
        refine ⟨-e, (pS n m j ^ e * pX n q) * u'', ?_,
          mul_hSet_of_mem_localDihedral hm
            (mul_mem (hS_mem j e) (pX_mem_localDihedral n m q)) hu'', ?_⟩
        · rcases he with rfl | rfl <;> simp
        · rw [← mul_assoc, hconj, mul_assoc]
      · by_cases hqj : q = j
        · subst hqj
          have hconj : pX n q * pCS n m hij.ne ^ e =
              pCS n m hij.ne ^ (-e) * (pS n m i ^ e * pX n q) := by
            have h := congrArg (fun g ↦ g * pX n q) (pX_snd_conj_pCS_zpow n m hij.ne e)
            simpa [mul_assoc, pX_mul_self] using h
          refine ⟨-e, (pS n m i ^ e * pX n q) * u'', ?_,
            mul_hSet_of_mem_localDihedral hm
              (mul_mem (hS_mem i e) (pX_mem_localDihedral n m q)) hu'', ?_⟩
          · rcases he with rfl | rfl <;> simp
          · rw [← mul_assoc, hconj, mul_assoc]
        · refine ⟨e, pX n q * u'', he,
            mul_hSet_of_mem_localDihedral hm (pX_mem_localDihedral n m q) hu'', ?_⟩
          rw [← mul_assoc, Commute.zpow_right (pX_other_comm_pCS n m hij.ne hqi hqj) e, mul_assoc]
    | t q =>
      rw [evalGate_t]
      refine ⟨e, pT n m q * u'', he,
        mul_hSet_of_mem_localDihedral hm (pT_mem_localDihedral n m q) hu'', ?_⟩
      rw [← mul_assoc, Commute.zpow_right (pT_comm_pCS n m q hij.ne) e, mul_assoc]
    | cx _ _ _ => simp [gateIsXT] at hg
    | cs _ _ _ => simp [gateIsXT] at hg
    | csInv _ _ _ => simp [gateIsXT] at hg

/-- Inductive decomposition for $H(r+1)$ when `0 < m`: every element of `hSet n m (r + 1)` can
be written as `pCS n m hij.ne ^ e * u'` with `i < j`, `e ∈ {1, -1}`, and `u' ∈ hSet n m r`. -/
theorem hSet_succ_decomposition {n m r : ℕ} (hm : 0 < m) {u : projUnitary n}
    (hu : u ∈ hSet n m (r + 1)) :
    ∃ (i j : Fin n) (hij : i < j) (e : ℤ) (_he : e = 1 ∨ e = -1) (u' : projUnitary n),
      u' ∈ hSet n m r ∧ u = pCS n m hij.ne ^ e * u' := by
  obtain ⟨c, hc, hcnt, rfl⟩ := hu
  obtain ⟨c₁, c₂, i, j, hij, e₀, he₀, heq, hc₁, hc₂, hr⟩ := split_first_cs c hc hcnt
  have hu₂ : evalCircuit n m c₂ ∈ hSet n m r := ⟨c₂, hc₂, hr, rfl⟩
  rcases lt_trichotomy i j with hij_lt | rfl | hji_lt
  · obtain ⟨e, u'', he, hu'', heq'⟩ := absorb_xt_cs hm hij_lt c₁ hc₁ he₀ hu₂
    refine ⟨i, j, hij_lt, e, he, u'', hu'', ?_⟩
    rw [heq, heq']
  · exact False.elim (hij rfl)
  · have hswap : pCS n m hij = pCS n m hji_lt.ne := (pCS_symm n m hji_lt.ne).1
    rw [hswap] at heq
    obtain ⟨e, u'', he, hu'', heq'⟩ := absorb_xt_cs hm hji_lt c₁ hc₁ he₀ hu₂
    refine ⟨j, i, hji_lt, e, he, u'', hu'', ?_⟩
    rw [heq, heq']

private lemma card_ne_pairs (n : ℕ) :
    Fintype.card {p : Fin n × Fin n // p.1 ≠ p.2} = n ^ 2 - n := by
  have heq : Fintype.card {p : Fin n × Fin n // p.1 = p.2} +
      Fintype.card {p : Fin n × Fin n // p.1 ≠ p.2} = Fintype.card (Fin n × Fin n) := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl (fun p : Fin n × Fin n ↦ p.1 = p.2))
  have hdiag : Fintype.card {p : Fin n × Fin n // p.1 = p.2} = n := by
    have e : {p : Fin n × Fin n // p.1 = p.2} ≃ Fin n := {
      toFun p := p.1.1
      invFun i := ⟨(i, i), rfl⟩
      left_inv := by rintro ⟨⟨a, b⟩, h⟩; dsimp only at h; subst h; rfl
      right_inv i := rfl }
    rw [Fintype.card_congr e, Fintype.card_fin]
  rw [hdiag, Fintype.card_prod, Fintype.card_fin, ← sq] at heq
  omega

private lemma card_lt_pairs_mul_two (n : ℕ) :
    2 * Fintype.card {p : Fin n × Fin n // p.1 < p.2} = n ^ 2 - n := by
  have e : {p : Fin n × Fin n // p.1 ≠ p.2} ≃
      {p : Fin n × Fin n // p.1 < p.2} ⊕ {p : Fin n × Fin n // p.1 < p.2} := {
    toFun p := if h : p.1.1 < p.1.2 then Sum.inl ⟨p.1, h⟩
      else Sum.inr ⟨(p.1.2, p.1.1), lt_of_le_of_ne (not_lt.mp h) p.2.symm⟩
    invFun s := match s with
      | Sum.inl p => ⟨p.1, p.2.ne⟩
      | Sum.inr p => ⟨(p.1.2, p.1.1), p.2.ne.symm⟩
    left_inv := by
      rintro ⟨⟨a, b⟩, hab⟩
      dsimp only
      split_ifs with h <;> rfl
    right_inv := by
      rintro (⟨⟨a, b⟩, hab⟩ | ⟨⟨a, b⟩, hab⟩)
      · dsimp only
        simp [hab]
      · dsimp only
        simp [not_lt.mpr hab.le] }
  rw [two_mul, ← Fintype.card_sum, ← Fintype.card_congr e, card_ne_pairs n]

lemma fSet_finite {n m : ℕ} (hm : 0 < m) (r : ℕ) : (fSet n m r).Finite := by
  induction r with
  | zero =>
    have heq : fSet n m 0 = (localDihedralGroup n m : Set (projUnitary n)) :=
      Set.ext (mem_fSet_zero_iff hm)
    rw [heq]
    have : Finite (localDihedralGroup n m) := Nat.finite_of_card_ne_zero (by
      rw [card_localDihedralGroup hm]
      positivity)
    exact Set.toFinite _
  | succ r ih =>
    have : Finite (fSet n m r) := ih.to_subtype
    let D := {p : Fin n × Fin n // p.1 ≠ p.2} × Fin (m / Nat.gcd m 2) × fSet n m r
    let f : D → projUnitary n := fun ⟨⟨p, hp⟩, l, ⟨u', _⟩⟩ ↦ pT n m p.2 ^ (l : ℕ) * pCX n hp * u'
    have hsub : fSet n m (r + 1) ⊆ Set.range f := by
      intro u hu
      obtain ⟨i, j, hij, l, hl, u', hu', rfl⟩ := fSet_succ_decomposition hm hu
      exact ⟨⟨⟨(i, j), hij⟩, ⟨l, hl⟩, ⟨u', hu'⟩⟩, rfl⟩
    exact (Set.finite_range f).subset hsub

lemma hSet_finite {n m : ℕ} (hm : 0 < m) (r : ℕ) : (hSet n m r).Finite := by
  induction r with
  | zero =>
    have heq : hSet n m 0 = (localDihedralGroup n m : Set (projUnitary n)) :=
      Set.ext (mem_hSet_zero_iff hm)
    rw [heq]
    have : Finite (localDihedralGroup n m) := Nat.finite_of_card_ne_zero (by
      rw [card_localDihedralGroup hm]
      positivity)
    exact Set.toFinite _
  | succ r ih =>
    have : Finite (hSet n m r) := ih.to_subtype
    let D := {p : Fin n × Fin n // p.1 < p.2} × Bool × hSet n m r
    let f : D → projUnitary n := fun ⟨⟨p, hp⟩, b, ⟨u', _⟩⟩ ↦
      pCS n m hp.ne ^ (if b then (1 : ℤ) else -1) * u'
    have hsub : hSet n m (r + 1) ⊆ Set.range f := by
      intro u hu
      obtain ⟨i, j, hij, e, he, u', hu', rfl⟩ := hSet_succ_decomposition hm hu
      rcases he with rfl | rfl
      · exact ⟨⟨⟨(i, j), hij⟩, true, ⟨u', hu'⟩⟩, rfl⟩
      · exact ⟨⟨⟨(i, j), hij⟩, false, ⟨u', hu'⟩⟩, rfl⟩
    exact (Set.finite_range f).subset hsub

lemma card_fSet_zero {n m : ℕ} (hm : 0 < m) : (fSet n m 0).ncard = (2 * m) ^ n := by
  have heq : fSet n m 0 = (localDihedralGroup n m : Set (projUnitary n)) :=
    Set.ext (mem_fSet_zero_iff hm)
  rw [heq, ← Nat.card_coe_set_eq]
  exact card_localDihedralGroup hm

lemma card_hSet_zero {n m : ℕ} (hm : 0 < m) : (hSet n m 0).ncard = (2 * m) ^ n := by
  have heq : hSet n m 0 = (localDihedralGroup n m : Set (projUnitary n)) :=
    Set.ext (mem_hSet_zero_iff hm)
  rw [heq, ← Nat.card_coe_set_eq]
  exact card_localDihedralGroup hm

/-- Cardinality bound for $F(r+1)$ when `0 < m`:
$|F(r+1)| \le \frac{m (n^2 - n)}{\gcd(m, 2)} |F(r)|$. -/
theorem card_fSet_succ_le {n m : ℕ} (hm : 0 < m) (r : ℕ) :
    (fSet n m (r + 1)).ncard ≤ (m * (n ^ 2 - n) / Nat.gcd m 2) * (fSet n m r).ncard := by
  have : Finite (fSet n m r) := (fSet_finite hm r).to_subtype
  let D := {p : Fin n × Fin n // p.1 ≠ p.2} × Fin (m / Nat.gcd m 2) × fSet n m r
  let f : D → projUnitary n := fun ⟨⟨p, hp⟩, l, ⟨u', _⟩⟩ ↦ pT n m p.2 ^ (l : ℕ) * pCX n hp * u'
  have hsub : fSet n m (r + 1) ⊆ Set.range f := by
    intro u hu
    obtain ⟨i, j, hij, l, hl, u', hu', rfl⟩ := fSet_succ_decomposition hm hu
    exact ⟨⟨⟨(i, j), hij⟩, ⟨l, hl⟩, ⟨u', hu'⟩⟩, rfl⟩
  have hle1 : (fSet n m (r + 1)).ncard ≤ (Set.range f).ncard :=
    Set.ncard_le_ncard hsub (Set.finite_range f)
  have hle2 : (Set.range f).ncard ≤ Nat.card D := by
    rw [← Set.image_univ, ← Set.ncard_univ D]
    exact Set.ncard_image_le (Set.toFinite _)
  have hcardD : Nat.card D =
      (m * (n ^ 2 - n) / Nat.gcd m 2) * (fSet n m r).ncard := by
    rw [Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card, card_ne_pairs n,
      Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_coe_set_eq, ← mul_assoc,
      mul_comm (n ^ 2 - n) (m / Nat.gcd m 2),
      ← Nat.div_mul_right_comm (Nat.gcd_dvd_left m 2) (n ^ 2 - n)]
  exact hle1.trans (hle2.trans hcardD.le)

/-- Cardinality bound for $H(r+1)$ when `0 < m`:
$|H(r+1)| \le (n^2 - n) |H(r)|$. -/
theorem card_hSet_succ_le {n m : ℕ} (hm : 0 < m) (r : ℕ) :
    (hSet n m (r + 1)).ncard ≤ (n ^ 2 - n) * (hSet n m r).ncard := by
  have : Finite (hSet n m r) := (hSet_finite hm r).to_subtype
  let D := {p : Fin n × Fin n // p.1 < p.2} × Bool × hSet n m r
  let f : D → projUnitary n := fun ⟨⟨p, hp⟩, b, ⟨u', _⟩⟩ ↦
    pCS n m hp.ne ^ (if b then (1 : ℤ) else -1) * u'
  have hsub : hSet n m (r + 1) ⊆ Set.range f := by
    intro u hu
    obtain ⟨i, j, hij, e, he, u', hu', rfl⟩ := hSet_succ_decomposition hm hu
    rcases he with rfl | rfl
    · exact ⟨⟨⟨(i, j), hij⟩, true, ⟨u', hu'⟩⟩, rfl⟩
    · exact ⟨⟨⟨(i, j), hij⟩, false, ⟨u', hu'⟩⟩, rfl⟩
  have hle1 : (hSet n m (r + 1)).ncard ≤ (Set.range f).ncard :=
    Set.ncard_le_ncard hsub (Set.finite_range f)
  have hle2 : (Set.range f).ncard ≤ Nat.card D := by
    rw [← Set.image_univ, ← Set.ncard_univ D]
    exact Set.ncard_image_le (Set.toFinite _)
  have hcardD : Nat.card D = (n ^ 2 - n) * (hSet n m r).ncard := by
    rw [Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_bool, Nat.card_coe_set_eq, ← mul_assoc,
      mul_comm (Fintype.card {p : Fin n × Fin n // p.1 < p.2}) 2, card_lt_pairs_mul_two n]
  exact hle1.trans (hle2.trans hcardD.le)

/-- Single-layer cardinality bound for `0 < m`:
$|F(r)| \le (2m)^n (m/\gcd(m,2))^r (n^2 - n)^r$. -/
theorem card_fSet_le {n m : ℕ} (hm : 0 < m) (r : ℕ) :
    (fSet n m r).ncard ≤ (2 * m) ^ n * (m / Nat.gcd m 2) ^ r * (n ^ 2 - n) ^ r := by
  induction r with
  | zero => simp [card_fSet_zero hm]
  | succ r ih =>
    have hstep := card_fSet_succ_le (n := n) hm r
    have hdiv : m * (n ^ 2 - n) / Nat.gcd m 2 = (m / Nat.gcd m 2) * (n ^ 2 - n) :=
      (Nat.div_mul_right_comm (Nat.gcd_dvd_left m 2) (n ^ 2 - n)).symm
    rw [hdiv] at hstep
    calc (fSet n m (r + 1)).ncard
        ≤ (m / Nat.gcd m 2 * (n ^ 2 - n)) * (fSet n m r).ncard := hstep
      _ ≤ (m / Nat.gcd m 2 * (n ^ 2 - n)) *
            ((2 * m) ^ n * (m / Nat.gcd m 2) ^ r * (n ^ 2 - n) ^ r) :=
          Nat.mul_le_mul_left _ ih
      _ = (2 * m) ^ n * (m / Nat.gcd m 2) ^ (r + 1) * (n ^ 2 - n) ^ (r + 1) := by
          rw [pow_succ, pow_succ]
          ring

lemma fLeSet_eq_union (n m r : ℕ) :
    fLeSet n m (r + 1) = fLeSet n m r ∪ fSet n m (r + 1) := by
  ext u
  simp only [fLeSet, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk, hmem⟩
    rcases Nat.le_succ_iff.mp hk with hk' | rfl
    · exact Or.inl ⟨k, hk', hmem⟩
    · exact Or.inr hmem
  · rintro (⟨k, hk, hmem⟩ | hmem)
    · exact ⟨k, Nat.le_succ_of_le hk, hmem⟩
    · exact ⟨r + 1, le_rfl, hmem⟩

lemma fLeSet_zero (n m : ℕ) : fLeSet n m 0 = fSet n m 0 := by
  ext u
  simp [fLeSet]

lemma fLeSet_finite {n m : ℕ} (hm : 0 < m) (r : ℕ) : (fLeSet n m r).Finite := by
  induction r with
  | zero => rw [fLeSet_zero]; exact fSet_finite hm 0
  | succ r ih => rw [fLeSet_eq_union]; exact ih.union (fSet_finite hm (r + 1))

/-- Cumulative cardinality bound for elements with at most `r` $CX$ gates when `0 < m`:
$|\bigcup_{k=0}^r F(k)| \le \sum_{k=0}^r (2m)^n (m/\gcd(m,2))^k (n^2 - n)^k$. -/
theorem card_fLeSet_le {n m : ℕ} (hm : 0 < m) (r : ℕ) :
    (fLeSet n m r).ncard ≤
      ∑ k ∈ Finset.range (r + 1), (2 * m) ^ n * (m / Nat.gcd m 2) ^ k * (n ^ 2 - n) ^ k := by
  induction r with
  | zero => simp [fLeSet_zero, card_fSet_zero hm]
  | succ r ih =>
    rw [fLeSet_eq_union, Finset.sum_range_succ]
    exact (Set.ncard_union_le (fLeSet n m r) (fSet n m (r + 1))).trans
      (Nat.add_le_add ih (card_fSet_le hm (r + 1)))

/-- Closed-form geometric-series bound for `0 < m` when $q = (m/\gcd(m,2))(n^2 - n) \ge 2$:
$(q - 1) |\bigcup_{k=0}^r F(k)| \le (2m)^n (q^{r+1} - 1)$. -/
theorem geom_card_fLeSet_le {n m : ℕ} (hm : 0 < m) (r : ℕ)
    (hq : 2 ≤ (m / Nat.gcd m 2) * (n ^ 2 - n)) :
    ((m / Nat.gcd m 2) * (n ^ 2 - n) - 1) * (fLeSet n m r).ncard ≤
      (2 * m) ^ n * (((m / Nat.gcd m 2) * (n ^ 2 - n)) ^ (r + 1) - 1) := by
  let q := (m / Nat.gcd m 2) * (n ^ 2 - n)
  have hsum := Nat.mul_le_mul_left (q - 1) (card_fLeSet_le (n := n) hm r)
  have hmul_sum : (q - 1) * ∑ k ∈ Finset.range (r + 1),
      (2 * m) ^ n * (m / Nat.gcd m 2) ^ k * (n ^ 2 - n) ^ k =
      (2 * m) ^ n * ∑ k ∈ Finset.range (r + 1), (q - 1) * q ^ k := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [q, mul_pow]
    ring
  have htele (s : ℕ) : ∑ k ∈ Finset.range (s + 1), (q - 1) * q ^ k = q ^ (s + 1) - 1 := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Finset.sum_range_succ, ih]
      have hq1 : 1 ≤ q ^ (s + 1) := Nat.one_le_pow _ _ (by omega)
      have hsub : (q - 1) * q ^ (s + 1) = q ^ (s + 1 + 1) - q ^ (s + 1) := by
        rw [Nat.mul_sub_right_distrib, one_mul, ← pow_succ']
      have hq2 : q ^ (s + 1) ≤ q ^ (s + 1 + 1) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
      rw [hsub]
      omega
  rw [hmul_sum, htele r] at hsum
  exact hsum

end LayersAndMainTheorem

section LinearPartLowerBounds

private lemma cnotTransvection_ne_one {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    cnotTransvection hij ≠ 1 := by
  intro h
  have hent := congrArg (fun M : GL (Fin n) (ZMod 2) ↦
    (M : Matrix (Fin n) (Fin n) (ZMod 2)) j i) h
  rw [coe_cnotTransvection, cnotTransvectionMat_apply, Matrix.GeneralLinearGroup.coe_one,
    Matrix.one_apply_ne hij.symm] at hent
  simp [hij.symm] at hent

private lemma evalGate_mem_cnotDihedralGroup {n m : ℕ} (g : CircuitGate n m) :
    evalGate n m g ∈ cnotDihedralGroup n m := by
  simpa using evalCircuit_mem_cnotDihedralGroup [g]

lemma linearPart_eq_one_of_cxCount_eq_zero {n m : ℕ} (c : List (CircuitGate n m))
    (h0 : cxCount c = 0) :
    linearPart n m ⟨evalCircuit n m c, evalCircuit_mem_cnotDihedralGroup c⟩ = 1 := by
  induction c with
  | nil =>
    have h1 : (⟨evalCircuit n m [], evalCircuit_mem_cnotDihedralGroup []⟩ :
        cnotDihedralGroup n m) = 1 := Subtype.ext (evalCircuit_nil n m)
    rw [h1, (linearPart n m).map_one]
  | cons g c ih =>
    have hc : cxCount c = 0 := by cases g <;> simp_all
    have hg1 : linearPart n m ⟨evalGate n m g, evalGate_mem_cnotDihedralGroup g⟩ = 1 := by
      cases g with
      | x i => simpa using linearPart_pX n m i
      | t i => simpa using linearPart_pT n m i
      | cx _ _ _ => simp at h0
      | cs i j hij => simpa using linearPart_pCS n m hij
      | csInv i j hij =>
        have hsub : (⟨evalGate n m (.csInv i j hij), evalGate_mem_cnotDihedralGroup _⟩ :
            cnotDihedralGroup n m) =
            ⟨pCS n m hij, pCS_mem_cnotDihedralGroup n m hij⟩⁻¹ :=
          Subtype.ext (evalGate_csInv n m hij)
        rw [hsub, (linearPart n m).map_inv, linearPart_pCS, inv_one]
    have hmul : (⟨evalCircuit n m (g :: c), evalCircuit_mem_cnotDihedralGroup (g :: c)⟩ :
        cnotDihedralGroup n m) =
        ⟨evalGate n m g, evalGate_mem_cnotDihedralGroup g⟩ *
          ⟨evalCircuit n m c, evalCircuit_mem_cnotDihedralGroup c⟩ := by
      apply Subtype.ext
      simp
    rw [hmul, (linearPart n m).map_mul, hg1, ih hc, one_mul]

/-- For any `n` and `0 < m`, `fSet n m 0` and `fSet n m 1` are disjoint (`fSet n m 1 = ∅` when
`n ≤ 1`, and `linearPart` separates `1` from `CX` transvections when `2 ≤ n`). -/
theorem disjoint_fSet_zero_one {n m : ℕ} (hm : 0 < m) :
    Disjoint (fSet n m 0) (fSet n m 1) := by
  rw [Set.disjoint_left]
  intro u hu0 hu1
  rw [mem_fSet_zero_iff hm] at hu0
  have h1 := linearPart_eq_one_of_mem_localDihedral hu0
  obtain ⟨i, j, hij, l, _, u', hu', heq⟩ := fSet_succ_decomposition hm hu1
  have hu'0 : u' ∈ localDihedralGroup n m := (mem_fSet_zero_iff hm u').mp hu'
  have hT_mem : pT n m j ^ l ∈ localDihedralGroup n m :=
    pow_mem (pT_mem_localDihedral n m j) l
  have hlin_eq : linearPart n m ⟨u, localDihedralGroup_le_cnotDihedralGroup n m hu0⟩ =
      cnotTransvection hij := by
    have hsub : (⟨u, localDihedralGroup_le_cnotDihedralGroup n m hu0⟩ : cnotDihedralGroup n m) =
        ⟨pT n m j ^ l, localDihedralGroup_le_cnotDihedralGroup n m hT_mem⟩ *
          ⟨pCX n hij, pCX_mem_cnotDihedralGroup n m hij⟩ *
          ⟨u', localDihedralGroup_le_cnotDihedralGroup n m hu'0⟩ := by
      apply Subtype.ext
      exact heq
    rw [hsub, (linearPart n m).map_mul, (linearPart n m).map_mul,
      linearPart_eq_one_of_mem_localDihedral hT_mem, linearPart_pCX n m hij,
      linearPart_eq_one_of_mem_localDihedral hu'0, one_mul, mul_one]
  exact cnotTransvection_ne_one hij (hlin_eq.symm.trans h1)

lemma card_fLeSet_one {n m : ℕ} (hm : 0 < m) :
    (fLeSet n m 1).ncard = (fSet n m 0).ncard + (fSet n m 1).ncard := by
  rw [fLeSet_eq_union, fLeSet_zero]
  exact Set.ncard_union_eq (disjoint_fSet_zero_one hm) (fSet_finite hm 0) (fSet_finite hm 1)

private lemma cnotTransvection_two {i j : Fin 2} (hij : i ≠ j) :
    cnotTransvection hij = cnotGL01 ∨ cnotTransvection hij = cnotGL10 := by
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · left; rw [cnotGL01_def]
  · right; rw [cnotGL10_def]
  · exact False.elim (hij rfl)

/-- Elements of `GL (Fin 2) (ZMod 2)` reachable with at most one $CX$ gate. -/
def gl2LeOne : Set (GL (Fin 2) (ZMod 2)) :=
  {1, cnotGL01, cnotGL10}

/-- Elements of `GL (Fin 2) (ZMod 2)` reachable with at most two $CX$ gates. -/
def gl2LeTwo : Set (GL (Fin 2) (ZMod 2)) :=
  {1, cnotGL01, cnotGL10, cnotGL01 * cnotGL10, cnotGL10 * cnotGL01}

lemma linearPart_mem_gl2LeOne {m : ℕ} (c : List (CircuitGate 2 m)) (hc : cxCount c ≤ 1) :
    linearPart 2 m ⟨evalCircuit 2 m c, evalCircuit_mem_cnotDihedralGroup c⟩ ∈ gl2LeOne := by
  induction c with
  | nil =>
    have h1 : (⟨evalCircuit 2 m [], evalCircuit_mem_cnotDihedralGroup []⟩ :
        cnotDihedralGroup 2 m) = 1 := Subtype.ext (evalCircuit_nil 2 m)
    rw [h1, (linearPart 2 m).map_one]
    simp [gl2LeOne]
  | cons g c ih =>
    have hmul : linearPart 2 m ⟨evalCircuit 2 m (g :: c),
        evalCircuit_mem_cnotDihedralGroup (g :: c)⟩ =
        linearPart 2 m ⟨evalGate 2 m g, evalGate_mem_cnotDihedralGroup g⟩ *
          linearPart 2 m ⟨evalCircuit 2 m c, evalCircuit_mem_cnotDihedralGroup c⟩ := by
      have hsub : (⟨evalCircuit 2 m (g :: c), evalCircuit_mem_cnotDihedralGroup (g :: c)⟩ :
          cnotDihedralGroup 2 m) =
          ⟨evalGate 2 m g, evalGate_mem_cnotDihedralGroup g⟩ *
            ⟨evalCircuit 2 m c, evalCircuit_mem_cnotDihedralGroup c⟩ := Subtype.ext (by simp)
      rw [hsub, (linearPart 2 m).map_mul]
    rw [hmul]
    cases g with
    | x i =>
      rw [cxCount_x] at hc
      have hg : linearPart 2 m ⟨evalGate 2 m (.x i), evalGate_mem_cnotDihedralGroup _⟩ = 1 := by
        simpa using linearPart_pX 2 m i
      rw [hg, one_mul]
      exact ih hc
    | t i =>
      rw [cxCount_t] at hc
      have hg : linearPart 2 m ⟨evalGate 2 m (.t i), evalGate_mem_cnotDihedralGroup _⟩ = 1 := by
        simpa using linearPart_pT 2 m i
      rw [hg, one_mul]
      exact ih hc
    | cs i j hij =>
      rw [cxCount_cs] at hc
      have hg : linearPart 2 m
          ⟨evalGate 2 m (.cs i j hij), evalGate_mem_cnotDihedralGroup _⟩ = 1 := by
        simpa using linearPart_pCS 2 m hij
      rw [hg, one_mul]
      exact ih hc
    | csInv i j hij =>
      rw [cxCount_csInv] at hc
      have hg : linearPart 2 m
          ⟨evalGate 2 m (.csInv i j hij), evalGate_mem_cnotDihedralGroup _⟩ = 1 := by
        have hsub : (⟨evalGate 2 m (.csInv i j hij), evalGate_mem_cnotDihedralGroup _⟩ :
            cnotDihedralGroup 2 m) =
            ⟨pCS 2 m hij, pCS_mem_cnotDihedralGroup 2 m hij⟩⁻¹ :=
          Subtype.ext (evalGate_csInv 2 m hij)
        rw [hsub, (linearPart 2 m).map_inv, linearPart_pCS, inv_one]
      rw [hg, one_mul]
      exact ih hc
    | cx i j hij =>
      rw [cxCount_cx] at hc
      have hc0 : cxCount c = 0 := by omega
      have h1 : linearPart 2 m ⟨evalCircuit 2 m c, evalCircuit_mem_cnotDihedralGroup c⟩ = 1 :=
        linearPart_eq_one_of_cxCount_eq_zero c hc0
      have hg : linearPart 2 m
          ⟨evalGate 2 m (.cx i j hij), evalGate_mem_cnotDihedralGroup _⟩ =
          cnotTransvection hij := by
        simpa using linearPart_pCX 2 m hij
      rw [hg, h1, mul_one]
      rcases cnotTransvection_two hij with h | h <;> simp [gl2LeOne, h]

lemma linearPart_mem_gl2LeTwo {m : ℕ} (c : List (CircuitGate 2 m)) (hc : cxCount c ≤ 2) :
    linearPart 2 m ⟨evalCircuit 2 m c, evalCircuit_mem_cnotDihedralGroup c⟩ ∈ gl2LeTwo := by
  induction c with
  | nil =>
    have h1 : (⟨evalCircuit 2 m [], evalCircuit_mem_cnotDihedralGroup []⟩ :
        cnotDihedralGroup 2 m) = 1 := Subtype.ext (evalCircuit_nil 2 m)
    rw [h1, (linearPart 2 m).map_one]
    simp [gl2LeTwo]
  | cons g c ih =>
    have hmul : linearPart 2 m ⟨evalCircuit 2 m (g :: c),
        evalCircuit_mem_cnotDihedralGroup (g :: c)⟩ =
        linearPart 2 m ⟨evalGate 2 m g, evalGate_mem_cnotDihedralGroup g⟩ *
          linearPart 2 m ⟨evalCircuit 2 m c, evalCircuit_mem_cnotDihedralGroup c⟩ := by
      have hsub : (⟨evalCircuit 2 m (g :: c), evalCircuit_mem_cnotDihedralGroup (g :: c)⟩ :
          cnotDihedralGroup 2 m) =
          ⟨evalGate 2 m g, evalGate_mem_cnotDihedralGroup g⟩ *
            ⟨evalCircuit 2 m c, evalCircuit_mem_cnotDihedralGroup c⟩ := Subtype.ext (by simp)
      rw [hsub, (linearPart 2 m).map_mul]
    rw [hmul]
    cases g with
    | x i =>
      rw [cxCount_x] at hc
      have hg : linearPart 2 m ⟨evalGate 2 m (.x i), evalGate_mem_cnotDihedralGroup _⟩ = 1 := by
        simpa using linearPart_pX 2 m i
      rw [hg, one_mul]
      exact ih hc
    | t i =>
      rw [cxCount_t] at hc
      have hg : linearPart 2 m ⟨evalGate 2 m (.t i), evalGate_mem_cnotDihedralGroup _⟩ = 1 := by
        simpa using linearPart_pT 2 m i
      rw [hg, one_mul]
      exact ih hc
    | cs i j hij =>
      rw [cxCount_cs] at hc
      have hg : linearPart 2 m
          ⟨evalGate 2 m (.cs i j hij), evalGate_mem_cnotDihedralGroup _⟩ = 1 := by
        simpa using linearPart_pCS 2 m hij
      rw [hg, one_mul]
      exact ih hc
    | csInv i j hij =>
      rw [cxCount_csInv] at hc
      have hg : linearPart 2 m
          ⟨evalGate 2 m (.csInv i j hij), evalGate_mem_cnotDihedralGroup _⟩ = 1 := by
        have hsub : (⟨evalGate 2 m (.csInv i j hij), evalGate_mem_cnotDihedralGroup _⟩ :
            cnotDihedralGroup 2 m) =
            ⟨pCS 2 m hij, pCS_mem_cnotDihedralGroup 2 m hij⟩⁻¹ :=
          Subtype.ext (evalGate_csInv 2 m hij)
        rw [hsub, (linearPart 2 m).map_inv, linearPart_pCS, inv_one]
      rw [hg, one_mul]
      exact ih hc
    | cx i j hij =>
      rw [cxCount_cx] at hc
      have hc1 : cxCount c ≤ 1 := by omega
      have htail := linearPart_mem_gl2LeOne c hc1
      have hg : linearPart 2 m
          ⟨evalGate 2 m (.cx i j hij), evalGate_mem_cnotDihedralGroup _⟩ =
          cnotTransvection hij := by
        simpa using linearPart_pCX 2 m hij
      rw [hg]
      rw [gl2LeOne] at htail
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at htail
      rcases cnotTransvection_two hij with h | h <;>
        rcases htail with htail | htail | htail <;>
        simp [gl2LeTwo, h, htail, cnotGL01_mul_self, cnotGL10_mul_self]

private lemma gl2_distinct_pairwise :
    let L : List (GL (Fin 2) (ZMod 2)) :=
      [1, cnotGL01, cnotGL10, cnotGL01 * cnotGL10, cnotGL10 * cnotGL01, swapGL]
    ∀ i j : Fin L.length, i ≠ j → L[i] ≠ L[j] := by
  intro L i j hij
  exact List.Nodup.get_inj_iff gl2_six_distinct |>.not.mpr hij

lemma cnotGL01_ne_one : cnotGL01 ≠ 1 :=
  (gl2_distinct_pairwise ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide))

lemma cnotGL10_ne_one : cnotGL10 ≠ 1 :=
  (gl2_distinct_pairwise ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide))

lemma cnotGL01_mul_cnotGL10_not_mem_leOne : cnotGL01 * cnotGL10 ∉ gl2LeOne := by
  rintro (h | h | h)
  · exact gl2_distinct_pairwise ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide) h
  · exact gl2_distinct_pairwise ⟨3, by decide⟩ ⟨1, by decide⟩ (by decide) h
  · exact gl2_distinct_pairwise ⟨3, by decide⟩ ⟨2, by decide⟩ (by decide) h

lemma cnotGL10_mul_cnotGL01_not_mem_leOne : cnotGL10 * cnotGL01 ∉ gl2LeOne := by
  rintro (h | h | h)
  · exact gl2_distinct_pairwise ⟨4, by decide⟩ ⟨0, by decide⟩ (by decide) h
  · exact gl2_distinct_pairwise ⟨4, by decide⟩ ⟨1, by decide⟩ (by decide) h
  · exact gl2_distinct_pairwise ⟨4, by decide⟩ ⟨2, by decide⟩ (by decide) h

lemma swapGL_not_mem_leTwo : swapGL ∉ gl2LeTwo := by
  rintro (h | h | h | h | h)
  · exact gl2_distinct_pairwise ⟨5, by decide⟩ ⟨0, by decide⟩ (by decide) h
  · exact gl2_distinct_pairwise ⟨5, by decide⟩ ⟨1, by decide⟩ (by decide) h
  · exact gl2_distinct_pairwise ⟨5, by decide⟩ ⟨2, by decide⟩ (by decide) h
  · exact gl2_distinct_pairwise ⟨5, by decide⟩ ⟨3, by decide⟩ (by decide) h
  · exact gl2_distinct_pairwise ⟨5, by decide⟩ ⟨4, by decide⟩ (by decide) h

/-- If `u ∈ cnotDihedralGroup 2 m` admits a 1-`CX` circuit and has `linearPart` equal to
`cnotGL01` or `cnotGL10`, then `u` requires `CX`-count `1` over `{X, T, CX, CS, CS†}`. -/
theorem hasExactCXCountCS_one_of_linearPart {m : ℕ} {u : projUnitary 2}
    (hu : u ∈ cnotDihedralGroup 2 m)
    (hc : ∃ c : List (CircuitGate 2 m), cxCount c = 1 ∧ evalCircuit 2 m c = u)
    (hlin : linearPart 2 m ⟨u, hu⟩ = cnotGL01 ∨ linearPart 2 m ⟨u, hu⟩ = cnotGL10) :
    hasExactCXCountCS 2 m 1 u := by
  refine ⟨hc, fun c heval ↦ ?_⟩
  by_contra hlt
  have hc0 : cxCount c = 0 := by omega
  have h1 := linearPart_eq_one_of_cxCount_eq_zero c hc0
  have hsub : (⟨evalCircuit 2 m c, evalCircuit_mem_cnotDihedralGroup c⟩ :
      cnotDihedralGroup 2 m) = ⟨u, hu⟩ := Subtype.ext heval
  rw [hsub] at h1
  rcases hlin with h | h
  · exact cnotGL01_ne_one (h.symm.trans h1)
  · exact cnotGL10_ne_one (h.symm.trans h1)

/-- If `u ∈ cnotDihedralGroup 2 m` admits a 2-`CX` circuit and has `linearPart` equal to
`cnotGL01 * cnotGL10` or `cnotGL10 * cnotGL01`, then `u` requires `CX`-count `2` over
`{X, T, CX, CS, CS†}`. -/
theorem hasExactCXCountCS_two_of_linearPart {m : ℕ} {u : projUnitary 2}
    (hu : u ∈ cnotDihedralGroup 2 m)
    (hc : ∃ c : List (CircuitGate 2 m), cxCount c = 2 ∧ evalCircuit 2 m c = u)
    (hlin : linearPart 2 m ⟨u, hu⟩ = cnotGL01 * cnotGL10 ∨
      linearPart 2 m ⟨u, hu⟩ = cnotGL10 * cnotGL01) :
    hasExactCXCountCS 2 m 2 u := by
  refine ⟨hc, fun c heval ↦ ?_⟩
  by_contra hlt
  have hc1 : cxCount c ≤ 1 := by omega
  have hmem := linearPart_mem_gl2LeOne c hc1
  have hsub : (⟨evalCircuit 2 m c, evalCircuit_mem_cnotDihedralGroup c⟩ :
      cnotDihedralGroup 2 m) = ⟨u, hu⟩ := Subtype.ext heval
  rw [hsub] at hmem
  rcases hlin with h | h <;> rw [h] at hmem
  · exact cnotGL01_mul_cnotGL10_not_mem_leOne hmem
  · exact cnotGL10_mul_cnotGL01_not_mem_leOne hmem

/-- If `u ∈ cnotDihedralGroup 2 m` admits a 3-`CX` circuit and has `linearPart` equal to
`swapGL`, then `u` requires `CX`-count `3` over `{X, T, CX, CS, CS†}`. -/
theorem hasExactCXCountCS_three_of_linearPart {m : ℕ} {u : projUnitary 2}
    (hu : u ∈ cnotDihedralGroup 2 m)
    (hc : ∃ c : List (CircuitGate 2 m), cxCount c = 3 ∧ evalCircuit 2 m c = u)
    (hlin : linearPart 2 m ⟨u, hu⟩ = swapGL) :
    hasExactCXCountCS 2 m 3 u := by
  refine ⟨hc, fun c heval ↦ ?_⟩
  by_contra hlt
  have hc2 : cxCount c ≤ 2 := by omega
  have hmem := linearPart_mem_gl2LeTwo c hc2
  have hsub : (⟨evalCircuit 2 m c, evalCircuit_mem_cnotDihedralGroup c⟩ :
      cnotDihedralGroup 2 m) = ⟨u, hu⟩ := Subtype.ext heval
  rw [hsub, hlin] at hmem
  exact swapGL_not_mem_leTwo hmem

end LinearPartLowerBounds

end Papers.arxiv_2006_12042
