module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kianna Wan, "Exponentially faster
   implementations of Select(H) for fermionic Hamiltonians", arXiv:2004.04170,
   https://arxiv.org/abs/2004.04170, DOI: https://doi.org/10.22331/q-2021-01-12-380. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2004_04170.InjectSelect
public import Papers.arxiv_2004_04170.Fermionic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quadratic Fermionic `Select(H)` Circuits (§2.1–§2.2, Eq. (11))

This module provides general wire-embedding evaluation lemmas for diagonal, single-wire, and
`Ladder` subcircuits, and constructs and verifies all three Section 2.1–2.2 implementations of
`Select(H)` for quadratic fermionic Hamiltonians (`Eq. (4)` / `\eqref{selH2}` and
`Eq. (11)` / `\eqref{selHcircuit0}`):

* `selectQuadraticCircuit n` (§2.1): uses `Inject(Z)`, `Inject-Select(Q)`, `Inject-Select(P)`, and
  `logDepthLadderCircuit`, with `T`-count `≤ 112(n - 1)` and `T`-depth `≤ 128 ⌈log₂ n⌉`;
* `selectQuadraticStarCircuit n` (§2.2): replaces components by their asterisked counterparts,
  achieving exact `T`-count `48(n - 1)` and exact `T`-depth `48 ⌈log₂ n⌉`;
* `ctrlSelectQuadraticStarCircuit n` (§2.1 line 266 + §2.2): externally controlled version with
  exact `T`-count `48(n - 1) + 28` and exact `T`-depth `48 ⌈log₂ n⌉ + 16` (`n ≥ 1`), `0` ancillae.

## Main definitions

* `Papers.arxiv_2004_04170.quadTermUnitary`: quadratic Pauli unitary `(P₁)_p Z⃗_{p,q} (P₂)_q`.
* `Papers.arxiv_2004_04170.selectQuadraticCircuit`: Section 2.1 Eq. (11) circuit.
* `Papers.arxiv_2004_04170.selectQuadraticStarCircuit`: Section 2.2 constant-reduced circuit.
* `Papers.arxiv_2004_04170.ctrlSelectQuadraticStarCircuit`: externally controlled §2.1–2.2
  circuit.

## Main results

* `Papers.arxiv_2004_04170.selectQuadraticCircuit_eval_ket`,
  `Papers.arxiv_2004_04170.selectQuadraticStarCircuit_eval_ket`,
  `Papers.arxiv_2004_04170.ctrlSelectQuadraticStarCircuit_eval_ket`: exact Eq. (4) semantics.
* `Papers.arxiv_2004_04170.selectQuadraticCircuit_costs`,
  `Papers.arxiv_2004_04170.selectQuadraticStarCircuit_costs`,
  `Papers.arxiv_2004_04170.ctrlSelectQuadraticStarCircuit_costs`: exact `T` and Clifford bounds.
-/

public section

namespace Papers.arxiv_2004_04170

open Cslib.Quantum Matrix Finset

/-! ### General `mapWires` basis-state lifting lemmas -/

/-- Lifting a diagonal action `C |x ∘ e⟩ = α |x ∘ e⟩` through an arbitrary wire embedding `e`. -/
theorem eval_mapWires_diag_ket {M N : ℕ} (C : LayeredCircuit M) (e : Fin M ↪ Fin N)
    (x : Fin N → Bool) (α : ℂ) (hC : C.eval (ket (x ∘ e)) = α • ket (x ∘ e)) :
    (C.mapWires e).eval (ket x) = α • ket x := by
  ext y
  rw [LayeredCircuit.eval_ket_apply, LayeredCircuit.matrix_mapWires]
  have h1 := congrArg (fun ψ : Qubits M ↦ ψ.ofLp (y ∘ e)) hC
  rw [LayeredCircuit.eval_ket_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply] at h1
  rw [h1]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
  by_cases hy : y = x
  · subst hy; rw [ite_eq_left (AgreeOff.refl _ _), ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right hy, mul_zero]
    by_cases hA : AgreeOff e y x
    · rw [ite_eq_left hA]
      have hne : y ∘ e ≠ x ∘ e := fun h ↦ hy (funext fun w ↦ by
        by_cases hw : ∃ i, e i = w
        · rcases hw with ⟨i, rfl⟩; exact congrFun h i
        · exact hA w fun i hi ↦ hw ⟨i, hi⟩)
      rw [ite_eq_right hne, mul_zero]
    · rw [ite_eq_right hA]

/-- Lifting a single-wire update action on wire `t : Fin M` through an arbitrary embedding `e`. -/
theorem eval_mapWires_singleWire_ket {M N : ℕ} (C : LayeredCircuit M) (e : Fin M ↪ Fin N)
    (t : Fin M) (x : Fin N → Bool) (c₀ c₁ : ℂ)
    (hC : C.eval (ket (x ∘ e)) =
      c₀ • ket (Function.update (x ∘ e) t false) + c₁ • ket (Function.update (x ∘ e) t true)) :
    (C.mapWires e).eval (ket x) =
      c₀ • ket (Function.update x (e t) false) + c₁ • ket (Function.update x (e t) true) := by
  ext y
  rw [LayeredCircuit.eval_ket_apply, LayeredCircuit.matrix_mapWires]
  have h1 := congrArg (fun ψ : Qubits M ↦ ψ.ofLp (y ∘ e)) hC
  rw [LayeredCircuit.eval_ket_apply] at h1
  rw [h1]
  simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    ket_apply]
  have hiff : ∀ b : Bool,
      (AgreeOff e y x ∧ y ∘ e = Function.update (x ∘ e) t b) ↔
        y = Function.update x (e t) b := by
    intro b; constructor
    · intro ⟨hA, hB⟩; funext w
      by_cases hw : ∃ i, e i = w
      · rcases hw with ⟨i, rfl⟩
        have hi := congrFun hB i
        rw [Function.comp_apply] at hi
        rw [hi]
        by_cases hit : i = t
        · subst hit; simp
        · have hne : e i ≠ e t := fun h ↦ hit (e.injective h)
          simp [hit, hne]
      · have hne : w ≠ e t := fun h ↦ hw ⟨t, h.symm⟩
        rw [Function.update_of_ne hne]
        exact hA w fun i hi ↦ hw ⟨i, hi⟩
    · intro h; subst h
      refine ⟨fun w hw ↦ ?_, funext fun i ↦ ?_⟩
      · have hne : w ≠ e t := fun heq ↦ hw t heq.symm
        exact Function.update_of_ne hne b x
      · rw [Function.comp_apply]
        by_cases hit : i = t
        · subst hit; simp
        · have hne : e i ≠ e t := fun h ↦ hit (e.injective h)
          simp [hit, hne]
  by_cases hA : AgreeOff e y x
  · rw [ite_eq_left hA]
    congr 1
    · by_cases hb : y ∘ e = Function.update (x ∘ e) t false
      · rw [ite_eq_left hb, ite_eq_left ((hiff false).mp ⟨hA, hb⟩)]
      · rw [ite_eq_right hb, ite_eq_right (fun hy ↦ hb ((hiff false).mpr hy).2)]
    · by_cases hb : y ∘ e = Function.update (x ∘ e) t true
      · rw [ite_eq_left hb, ite_eq_left ((hiff true).mp ⟨hA, hb⟩)]
      · rw [ite_eq_right hb, ite_eq_right (fun hy ↦ hb ((hiff true).mpr hy).2)]
  · rw [ite_eq_right hA,
      ite_eq_right (fun hy ↦ hA ((hiff false).mpr hy).1),
      ite_eq_right (fun hy ↦ hA ((hiff true).mpr hy).1)]
    simp

/-- System-register embedding `Fin n ↪ Fin (m + n)` onto the trailing `n` wires. -/
def rightSysEmb (m n : ℕ) : Fin n ↪ Fin (m + n) :=
  Fin.natAddEmb m

/-- Action of `logDepthLadderCircuit n` embedded on the trailing `n` wires of `m + n`. -/
theorem eval_ladder_right_ket {m n : ℕ} (ℓ : Fin m → Bool) (φ : Fin n → Bool) :
    ((logDepthLadderCircuit n).mapWires (rightSysEmb m n)).eval (ket (Fin.append ℓ φ)) =
      ket (Fin.append ℓ (suffixXor φ)) := by
  have hcomp : ∀ ψ : Fin n → Bool, Fin.append ℓ ψ ∘ rightSysEmb m n = ψ :=
    fun ψ ↦ funext fun j ↦ Fin.append_right ℓ ψ j
  ext y
  rw [LayeredCircuit.eval_ket_apply, LayeredCircuit.matrix_mapWires, hcomp, ket_apply]
  have hl := congrArg (fun ψ : Qubits n ↦ ψ.ofLp (y ∘ rightSysEmb m n))
    (logDepthLadderCircuit_eval_ket n φ)
  rw [LayeredCircuit.eval_ket_apply, ket_apply] at hl
  rw [hl]
  have hiff : (AgreeOff (rightSysEmb m n) y (Fin.append ℓ φ) ∧
      y ∘ rightSysEmb m n = suffixXor φ) ↔ y = Fin.append ℓ (suffixXor φ) := by
    constructor
    · intro ⟨hA, hB⟩; funext w
      by_cases hw : w.val < m
      · have hnot : ∀ j, rightSysEmb m n j ≠ w := fun j hj ↦ by
          have hv := congrArg Fin.val hj
          change m + j.val = w.val at hv; omega
        rw [hA w hnot, finAppend_of_lt _ _ w hw, finAppend_of_lt _ _ w hw]
      · rw [finAppend_of_ge _ _ w (by omega)]
        have hj := congrFun hB ⟨w.val - m, by omega⟩
        rw [Function.comp_apply] at hj
        have hweq : rightSysEmb m n ⟨w.val - m, by omega⟩ = w :=
          Fin.ext (by change m + (w.val - m) = w.val; omega)
        rwa [hweq] at hj
    · intro h; subst h
      refine ⟨fun w hw ↦ ?_, hcomp (suffixXor φ)⟩
      have hlt : w.val < m := by
        by_contra hge
        apply hw ⟨w.val - m, by omega⟩
        exact Fin.ext (by change m + (w.val - m) = w.val; omega)
      rw [finAppend_of_lt _ _ w hlt, finAppend_of_lt _ _ w hlt]
  rw [← ite_and, if_congr hiff rfl rfl]

/-- Action of `(logDepthLadderCircuit n).dagger` embedded on the trailing `n` wires of `m + n`. -/
theorem eval_ladder_dagger_right_ket {m n : ℕ} (ℓ : Fin m → Bool) (φ : Fin n → Bool) :
    (((logDepthLadderCircuit n).dagger).mapWires (rightSysEmb m n)).eval
      (ket (Fin.append ℓ (suffixXor φ))) = ket (Fin.append ℓ φ) := by
  rw [LayeredCircuit.mapWires_dagger, ← eval_ladder_right_ket ℓ φ,
    ← LayeredCircuit.eval_append, LayeredCircuit.eval_eq_unitaryEquiv,
    LayeredCircuit.matrix_append, LayeredCircuit.matrix_dagger, inv_mul_cancel]
  ext y; simp

/-- Ancilla-free 4-gate Clifford circuit implementing the global phase `(-i) I` on wire `0`
(`S† · X · S† · X = (-i) I`, `T`-count `0`, Clifford-count `4`, Clifford-depth `4`). -/
def negIGlobalCircuit (N : ℕ) (hN : 0 < N) : LayeredCircuit N :=
  let w0 : Fin N := ⟨0, hN⟩
  LayeredCircuit.single1 .gSdg rfl w0 ++
    LayeredCircuit.single1 .gX rfl w0 ++
    LayeredCircuit.single1 .gSdg rfl w0 ++
    LayeredCircuit.single1 .gX rfl w0

/-- Exact action of `negIGlobalCircuit`: multiplies every basis state by `-Complex.I`. -/
theorem negIGlobalCircuit_eval_ket {N : ℕ} (hN : 0 < N) (x : Fin N → Bool) :
    (negIGlobalCircuit N hN).eval (ket x) = (-Complex.I) • ket x := by
  simp only [negIGlobalCircuit, LayeredCircuit.eval_append, eval_single1_phaseSdg,
    eval_single1_pauliX, map_smul, smul_smul, Function.update_self, Function.update_idem,
    Bool.not_not]
  cases hx : x ⟨0, hN⟩
  · simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte, one_mul]
    congr 1; rw [← hx, Function.update_eq_self]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, mul_one]
    congr 1; rw [← hx, Function.update_eq_self]

/-- Resource counts of `negIGlobalCircuit`: `0` `T` gates, `4` Clifford gates, Clifford-depth `4`.
-/
theorem negIGlobalCircuit_costs (N : ℕ) (hN : 0 < N) :
    (negIGlobalCircuit N hN).tCount = 0 ∧
    (negIGlobalCircuit N hN).tDepth = 0 ∧
    (negIGlobalCircuit N hN).cliffordCount = 4 ∧
    (negIGlobalCircuit N hN).cliffordDepth = 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [negIGlobalCircuit]

/-! ### Quadratic `Select(H)` operator and Section 2.1–2.2 circuits -/

/-- Selection register width `2 ⌈log₂ n⌉ + 3` for quadratic `Select(H)` (`|p⟩, |q⟩, |P₁⟩, |P₂⟩`). -/
def quadSelRegWidth (n : ℕ) : ℕ := 2 * Nat.clog 2 n + 3

/-- Computational basis state `|p⟩|q⟩|P₁⟩|P₂⟩` in the quadratic selection register. -/
def quadSelState {n : ℕ} (p q : Fin n) (P₁ : Fin 2 → Bool) (P₂ : Bool) :
    Fin (quadSelRegWidth n) → Bool := fun i ↦
  let d := Nat.clog 2 n
  if h1 : i.val < d then natToBits d p.val ⟨i.val, h1⟩
  else if h2 : i.val < 2 * d then natToBits d q.val ⟨i.val - d, by omega⟩
  else if h3 : i.val < 2 * d + 2 then P₁ ⟨i.val - 2 * d, by omega⟩
  else P₂

/-- Target unitary `(P₁)_p Z⃗_{p,q} (P₂)_q` of Eq. (4) / `\eqref{selH2}` where `P₁ : Fin 2 → Bool`
encodes `{+X, -X, +Y, -Y}` (`P₁ 0` = `X/Y`, `P₁ 1` = sign) and `P₂ : Bool` encodes `{X, Y}`. -/
noncomputable def quadTermUnitary {n : ℕ} (p q : Fin n) (P₁ : Fin 2 → Bool) (P₂ : Bool) :
    unitaryGroup (Fin n → Bool) ℂ :=
  let sgn : unitaryGroup (Fin n → Bool) ℂ :=
    ⟨(if P₁ 1 then (-1 : ℂ) else 1) • (1 : Matrix _ _ ℂ), by
      rw [Matrix.mem_unitaryGroup_iff]; cases P₁ 1 <;> simp⟩
  let U1 := if P₁ 0 then pauliYGate n p else pauliXGate n p
  let U2 := if P₂ then pauliYGate n q else pauliXGate n q
  sgn * U1 * zStringGate n p q * U2

/-- Exact computational-basis action of `quadTermUnitary p q P₁ P₂` for `p < q`. -/
theorem quadTermUnitary_eval_ket {n : ℕ} {p q : Fin n} (hpq : p < q)
    (P₁ : Fin 2 → Bool) (P₂ : Bool) (φ : Fin n → Bool) :
    unitaryEquiv (quadTermUnitary p q P₁ P₂) (ket φ) =
      ((if P₁ 1 then (-1 : ℂ) else 1) *
        (if P₁ 0 then (if φ p then -Complex.I else Complex.I) else 1) *
        (if rangeXor φ (p.val + 1) q.val then (-1 : ℂ) else 1) *
        (if P₂ then (if φ q then -Complex.I else Complex.I) else 1)) •
        ket (Function.update (Function.update φ p (!φ p)) q (!φ q)) := by
  have hne : p ≠ q := ne_of_lt hpq
  have hupd_comm : Function.update (Function.update φ q (!φ q)) p (!φ p) =
      Function.update (Function.update φ p (!φ p)) q (!φ q) :=
    (Function.update_comm hne (!φ p) (!φ q) φ).symm
  have hcomp : ∀ (U V : unitaryGroup (Fin n → Bool) ℂ) (ψ : Qubits n),
      unitaryEquiv (U * V) ψ = unitaryEquiv U (unitaryEquiv V ψ) := by
    intro U V ψ; ext y; simp only [unitaryEquiv_apply]
    change ((U.1 * V.1) *ᵥ ψ.ofLp) y = (U.1 *ᵥ (V.1 *ᵥ ψ.ofLp)) y
    rw [Matrix.mulVec_mulVec]
  have hpauli_eval : ∀ (isY : Bool) (r : Fin n) (ψ : Fin n → Bool),
      unitaryEquiv (if isY then pauliYGate n r else pauliXGate n r) (ket ψ) =
        (if isY then (if ψ r then -Complex.I else Complex.I) else 1) •
          ket (Function.update ψ r (!ψ r)) := by
    intro isY r ψ; ext y
    simp only [unitaryEquiv_apply, mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    cases isY
    · simp only [Bool.false_eq_true, ↓reduceIte, pauliXGate_val, pauliXMat_apply]
    · simp only [↓reduceIte, pauliYGate_val, pauliYMat_apply]
  have hz_eval : ∀ (ψ : Fin n → Bool),
      unitaryEquiv (zStringGate n p q) (ket ψ) =
        (if rangeXor ψ (p.val + 1) q.val then (-1 : ℂ) else 1) • ket ψ := by
    intro ψ; ext y
    simp only [unitaryEquiv_apply, mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      zStringGate_val, zStringMat_apply]
    split_ifs <;> simp
  have hsgn_eval : ∀ (ψ : Fin n → Bool),
      unitaryEquiv (⟨(if P₁ 1 then (-1 : ℂ) else 1) • (1 : Matrix _ _ ℂ), by
        rw [Matrix.mem_unitaryGroup_iff]; cases P₁ 1 <;> simp⟩ :
        unitaryGroup (Fin n → Bool) ℂ) (ket ψ) =
        (if P₁ 1 then (-1 : ℂ) else 1) • ket ψ := by
    intro ψ; ext y
    simp only [unitaryEquiv_apply, mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      Matrix.smul_apply, Matrix.one_apply]
  have hrange_upd : rangeXor (Function.update φ q (!φ q)) (p.val + 1) q.val =
      rangeXor φ (p.val + 1) q.val := by
    have hagree : ∀ j : Fin n, p.val + 1 ≤ j.val → j.val < q.val →
        Function.update φ q (!φ q) j = φ j := fun j _ hlt ↦
      Function.update_of_ne (fun h ↦ by subst h; exact lt_irrefl _ hlt) _ φ
    have hgen : ∀ k, p.val + 1 + k ≤ q.val →
        rangeXor (Function.update φ q (!φ q)) (p.val + 1) (p.val + 1 + k) =
          rangeXor φ (p.val + 1) (p.val + 1 + k) := by
      intro k; induction k with
      | zero => intro _; simp [rangeXor_self]
      | succ k ih =>
        intro hle
        rw [show p.val + 1 + (k + 1) = (p.val + 1 + k).succ by omega,
          rangeXor_split _ (Nat.le_add_right _ k) (Nat.le_succ _),
          rangeXor_split _ (Nat.le_add_right _ k) (Nat.le_succ _),
          ih (by omega), rangeXor_succ, rangeXor_succ]
        have hlt : p.val + 1 + k < n := lt_of_lt_of_le (by omega) (le_of_lt q.isLt)
        rw [dite_eq_left hlt, dite_eq_left hlt,
          hagree ⟨p.val + 1 + k, hlt⟩ (by dsimp only; omega) (by dsimp only; omega)]
    have hqeq : p.val + 1 + (q.val - (p.val + 1)) = q.val := by
      have : p.val < q.val := hpq; omega
    simpa only [hqeq] using hgen (q.val - (p.val + 1)) (by omega)
  rw [quadTermUnitary, hcomp, hcomp, hcomp, hpauli_eval P₂ q φ, map_smul, map_smul, map_smul,
    hz_eval, hrange_upd, map_smul, map_smul, hpauli_eval (P₁ 0) p,
    Function.update_of_ne hne, map_smul, hsgn_eval, hupd_comm, smul_smul, smul_smul, smul_smul]
  congr 1; ring

private def quadPEmb (n : ℕ) : Fin (Nat.clog 2 n + n) ↪ Fin (quadSelRegWidth n + n) :=
  ⟨fun i ↦ if h : i.val < Nat.clog 2 n then ⟨i.val, by unfold quadSelRegWidth; omega⟩
           else ⟨quadSelRegWidth n + (i.val - Nat.clog 2 n), by unfold quadSelRegWidth; omega⟩,
   fun i j hij ↦ by
    have hv := congrArg Fin.val hij; dsimp only at hv
    by_cases hi : i.val < Nat.clog 2 n <;> by_cases hj : j.val < Nat.clog 2 n
    · simp only [hi, hj, ↓reduceDIte] at hv; exact Fin.ext hv
    · simp only [hi, hj, ↓reduceDIte] at hv; unfold quadSelRegWidth at hv; omega
    · simp only [hi, hj, ↓reduceDIte] at hv; unfold quadSelRegWidth at hv; omega
    · simp only [hi, hj, ↓reduceDIte] at hv; unfold quadSelRegWidth at hv; exact Fin.ext (by omega)⟩

private def quadQEmb (n : ℕ) : Fin (Nat.clog 2 n + n) ↪ Fin (quadSelRegWidth n + n) :=
  ⟨fun i ↦ if h : i.val < Nat.clog 2 n then ⟨Nat.clog 2 n + i.val, by unfold quadSelRegWidth; omega⟩
           else ⟨quadSelRegWidth n + (i.val - Nat.clog 2 n), by unfold quadSelRegWidth; omega⟩,
   fun i j hij ↦ by
    have hv := congrArg Fin.val hij; dsimp only at hv
    by_cases hi : i.val < Nat.clog 2 n <;> by_cases hj : j.val < Nat.clog 2 n
    · simp only [hi, hj, ↓reduceDIte] at hv; exact Fin.ext (by omega)
    · simp only [hi, hj, ↓reduceDIte] at hv; unfold quadSelRegWidth at hv; omega
    · simp only [hi, hj, ↓reduceDIte] at hv; unfold quadSelRegWidth at hv; omega
    · simp only [hi, hj, ↓reduceDIte] at hv; unfold quadSelRegWidth at hv; exact Fin.ext (by omega)⟩

private def quadSelQEmb (n : ℕ) : Fin (2 + Nat.clog 2 n + n) ↪ Fin (quadSelRegWidth n + n) :=
  ⟨fun i ↦
    if h1 : i.val < 2 then ⟨2 * Nat.clog 2 n + i.val, by unfold quadSelRegWidth; omega⟩
    else if h2 : i.val < 2 + Nat.clog 2 n then ⟨i.val - 2, by unfold quadSelRegWidth; omega⟩
    else ⟨quadSelRegWidth n + (i.val - 2 - Nat.clog 2 n), by unfold quadSelRegWidth; omega⟩,
   fun i j hij ↦ by
    have hv := congrArg Fin.val hij; dsimp only at hv
    by_cases hi1 : i.val < 2 <;> by_cases hj1 : j.val < 2
    · simp only [hi1, hj1, ↓reduceDIte] at hv; exact Fin.ext (by omega)
    · by_cases hj2 : j.val < 2 + Nat.clog 2 n <;>
        (simp only [hi1, hj1, hj2, ↓reduceDIte] at hv; (try unfold quadSelRegWidth at hv); omega)
    · by_cases hi2 : i.val < 2 + Nat.clog 2 n <;>
        (simp only [hi1, hj1, hi2, ↓reduceDIte] at hv; (try unfold quadSelRegWidth at hv); omega)
    · by_cases hi2 : i.val < 2 + Nat.clog 2 n <;> by_cases hj2 : j.val < 2 + Nat.clog 2 n
      · simp only [hi1, hj1, hi2, hj2, ↓reduceDIte] at hv; exact Fin.ext (by omega)
      · simp only [hi1, hj1, hi2, hj2, ↓reduceDIte] at hv; unfold quadSelRegWidth at hv; omega
      · simp only [hi1, hj1, hi2, hj2, ↓reduceDIte] at hv; unfold quadSelRegWidth at hv; omega
      · simp only [hi1, hj1, hi2, hj2, ↓reduceDIte] at hv; unfold quadSelRegWidth at hv
        exact Fin.ext (by omega)⟩

private def quadSelPEmb (n : ℕ) : Fin (1 + Nat.clog 2 n + n) ↪ Fin (quadSelRegWidth n + n) :=
  ⟨fun i ↦
    if h1 : i.val = 0 then ⟨2 * Nat.clog 2 n + 2, by unfold quadSelRegWidth; omega⟩
    else if h2 : i.val < 1 + Nat.clog 2 n then
      ⟨Nat.clog 2 n + (i.val - 1), by unfold quadSelRegWidth; omega⟩
    else ⟨quadSelRegWidth n + (i.val - 1 - Nat.clog 2 n), by unfold quadSelRegWidth; omega⟩,
   fun i j hij ↦ by
    have hv := congrArg Fin.val hij; dsimp only at hv
    by_cases hi1 : i.val = 0 <;> by_cases hj1 : j.val = 0
    · exact Fin.ext (by omega)
    · by_cases hj2 : j.val < 1 + Nat.clog 2 n <;>
        (simp only [hi1, hj1, hj2, ↓reduceDIte] at hv; (try unfold quadSelRegWidth at hv); omega)
    · by_cases hi2 : i.val < 1 + Nat.clog 2 n <;>
        (simp only [hi1, hj1, hi2, ↓reduceDIte] at hv; (try unfold quadSelRegWidth at hv); omega)
    · by_cases hi2 : i.val < 1 + Nat.clog 2 n <;> by_cases hj2 : j.val < 1 + Nat.clog 2 n
      · simp only [hi1, hj1, hi2, hj2, ↓reduceDIte] at hv; exact Fin.ext (by omega)
      · simp only [hi1, hj1, hi2, hj2, ↓reduceDIte] at hv; unfold quadSelRegWidth at hv; omega
      · simp only [hi1, hj1, hi2, hj2, ↓reduceDIte] at hv; unfold quadSelRegWidth at hv; omega
      · simp only [hi1, hj1, hi2, hj2, ↓reduceDIte] at hv; unfold quadSelRegWidth at hv
        exact Fin.ext (by omega)⟩

/-- Section 2.1 Eq. (11) / `\eqref{selHcircuit0}` quadratic `Select(H)` circuit on
`(2 ⌈log₂ n⌉ + 3) + n` qubits (`0` ancillae). -/
def selectQuadraticCircuit (n : ℕ) : LayeredCircuit (quadSelRegWidth n + n) :=
  (logDepthLadderCircuit n).mapWires (rightSysEmb (quadSelRegWidth n) n) ++
    (injectZCircuit n).mapWires (quadPEmb n) ++
    (injectZCircuit n).mapWires (quadQEmb n) ++
    ((logDepthLadderCircuit n).dagger).mapWires (rightSysEmb (quadSelRegWidth n) n) ++
    negIGlobalCircuit (quadSelRegWidth n + n) (by unfold quadSelRegWidth; omega) ++
    (injectSelectQCircuit n).mapWires (quadSelQEmb n) ++
    (injectSelectPCircuit n).mapWires (quadSelPEmb n)

/-- Section 2.2 constant-factor-improved quadratic `Select(H)` circuit replacing every component
with its asterisked counterpart: exact `T`-count `48(n - 1)`, exact `T`-depth `48 ⌈log₂ n⌉`,
`0` ancillae. -/
def selectQuadraticStarCircuit (n : ℕ) : LayeredCircuit (quadSelRegWidth n + n) :=
  (logDepthLadderCircuit n).mapWires (rightSysEmb (quadSelRegWidth n) n) ++
    (injectZStarCircuit n).mapWires (quadPEmb n) ++
    (injectZStarCircuit n).mapWires (quadQEmb n) ++
    ((logDepthLadderCircuit n).dagger).mapWires (rightSysEmb (quadSelRegWidth n) n) ++
    negIGlobalCircuit (quadSelRegWidth n + n) (by unfold quadSelRegWidth; omega) ++
    (injectSelectQStarCircuit n).mapWires (quadSelQEmb n) ++
    (injectSelectPStarCircuit n).mapWires (quadSelPEmb n)

private lemma comp_quadPEmb {n : ℕ} (p q : Fin n) (P₁ : Fin 2 → Bool) (P₂ : Bool)
    (ψ : Fin n → Bool) :
    Fin.append (quadSelState p q P₁ P₂) ψ ∘ quadPEmb n =
      Fin.append (natToBits (Nat.clog 2 n) p.val) ψ := by
  funext i; rw [Function.comp_apply]
  by_cases hi : i.val < Nat.clog 2 n
  · have hv : (quadPEmb n i).val = i.val := by
      change (if h : i.val < Nat.clog 2 n then (⟨i.val, _⟩ : Fin _) else _).val = i.val
      rw [dite_eq_left hi]
    rw [finAppend_of_lt _ _ _ (by rw [hv]; unfold quadSelRegWidth; omega),
      finAppend_of_lt _ _ i hi]
    dsimp only [quadSelState]; rw [dite_eq_left (by rw [hv]; exact hi)]
    congr 1; exact Fin.ext (by dsimp only; exact hv)
  · have hv : (quadPEmb n i).val = quadSelRegWidth n + (i.val - Nat.clog 2 n) := by
      change (if h : i.val < Nat.clog 2 n then _ else (⟨quadSelRegWidth n + _, _⟩ : Fin _)).val = _
      rw [dite_eq_right hi]
    rw [finAppend_of_ge _ _ _ (by rw [hv]; omega), finAppend_of_ge _ _ i (by omega)]
    congr 1; exact Fin.ext (by dsimp only; rw [hv]; omega)

private lemma comp_quadQEmb {n : ℕ} (p q : Fin n) (P₁ : Fin 2 → Bool) (P₂ : Bool)
    (ψ : Fin n → Bool) :
    Fin.append (quadSelState p q P₁ P₂) ψ ∘ quadQEmb n =
      Fin.append (natToBits (Nat.clog 2 n) q.val) ψ := by
  funext i; rw [Function.comp_apply]
  by_cases hi : i.val < Nat.clog 2 n
  · have hv : (quadQEmb n i).val = Nat.clog 2 n + i.val := by
      change (if h : i.val < Nat.clog 2 n then (⟨Nat.clog 2 n + i.val, _⟩ : Fin _) else _).val = _
      rw [dite_eq_left hi]
    rw [finAppend_of_lt _ _ _ (by rw [hv]; unfold quadSelRegWidth; omega),
      finAppend_of_lt _ _ i hi]
    dsimp only [quadSelState]
    rw [dite_eq_right (by rw [hv]; omega), dite_eq_left (by rw [hv]; omega)]
    congr 1; exact Fin.ext (by dsimp only; rw [hv]; omega)
  · have hv : (quadQEmb n i).val = quadSelRegWidth n + (i.val - Nat.clog 2 n) := by
      change (if h : i.val < Nat.clog 2 n then _ else (⟨quadSelRegWidth n + _, _⟩ : Fin _)).val = _
      rw [dite_eq_right hi]
    rw [finAppend_of_ge _ _ _ (by rw [hv]; omega), finAppend_of_ge _ _ i (by omega)]
    congr 1; exact Fin.ext (by dsimp only; rw [hv]; omega)

private lemma comp_quadSelQEmb {n : ℕ} (p q : Fin n) (P₁ : Fin 2 → Bool) (P₂ : Bool)
    (ψ : Fin n → Bool) :
    Fin.append (quadSelState p q P₁ P₂) ψ ∘ quadSelQEmb n =
      Fin.append (Fin.append P₁ (natToBits (Nat.clog 2 n) p.val)) ψ := by
  funext i; rw [Function.comp_apply]
  by_cases hi1 : i.val < 2
  · have hv : (quadSelQEmb n i).val = 2 * Nat.clog 2 n + i.val := by
      change (if h1 : i.val < 2 then (⟨2 * Nat.clog 2 n + i.val, _⟩ : Fin _) else _).val = _
      rw [dite_eq_left hi1]
    rw [finAppend_of_lt _ _ _ (by rw [hv]; unfold quadSelRegWidth; omega),
      finAppend_of_lt _ _ i (by omega), finAppend_of_lt _ _ _ (by dsimp only; exact hi1)]
    dsimp only [quadSelState]
    rw [dite_eq_right (by rw [hv]; omega), dite_eq_right (by rw [hv]; omega),
      dite_eq_left (by rw [hv]; omega)]
    congr 1; exact Fin.ext (by dsimp only; rw [hv]; omega)
  · by_cases hi2 : i.val < 2 + Nat.clog 2 n
    · have hv : (quadSelQEmb n i).val = i.val - 2 := by
        change (if h1 : i.val < 2 then _ else if h2 : i.val < 2 + Nat.clog 2 n then
          (⟨i.val - 2, _⟩ : Fin _) else _).val = _
        rw [dite_eq_right hi1, dite_eq_left hi2]
      rw [finAppend_of_lt _ _ _ (by rw [hv]; unfold quadSelRegWidth; omega),
        finAppend_of_lt _ _ i hi2, finAppend_of_ge _ _ _ (by dsimp only; omega)]
      dsimp only [quadSelState]; rw [dite_eq_left (by rw [hv]; omega)]
      congr 1; exact Fin.ext (by dsimp only; rw [hv])
    · have hv : (quadSelQEmb n i).val = quadSelRegWidth n + (i.val - 2 - Nat.clog 2 n) := by
        change (if h1 : i.val < 2 then _ else if h2 : i.val < 2 + Nat.clog 2 n then _ else
          (⟨quadSelRegWidth n + _, _⟩ : Fin _)).val = _
        rw [dite_eq_right hi1, dite_eq_right hi2]
      rw [finAppend_of_ge _ _ _ (by rw [hv]; omega), finAppend_of_ge _ _ i (by omega)]
      congr 1; exact Fin.ext (by dsimp only; rw [hv]; omega)

private lemma comp_quadSelPEmb {n : ℕ} (p q : Fin n) (P₁ : Fin 2 → Bool) (P₂ : Bool)
    (ψ : Fin n → Bool) :
    Fin.append (quadSelState p q P₁ P₂) ψ ∘ quadSelPEmb n =
      Fin.append (Fin.append (fun _ : Fin 1 ↦ P₂) (natToBits (Nat.clog 2 n) q.val)) ψ := by
  funext i; rw [Function.comp_apply]
  by_cases hi1 : i.val = 0
  · have hv : (quadSelPEmb n i).val = 2 * Nat.clog 2 n + 2 := by
      change (if h1 : i.val = 0 then (⟨2 * Nat.clog 2 n + 2, _⟩ : Fin _) else _).val = _
      rw [dite_eq_left hi1]
    rw [finAppend_of_lt _ _ _ (by rw [hv]; unfold quadSelRegWidth; omega),
      finAppend_of_lt _ _ i (by omega), finAppend_of_lt _ _ _ (by dsimp only; omega)]
    dsimp only [quadSelState]
    rw [dite_eq_right (by rw [hv]; omega), dite_eq_right (by rw [hv]; omega),
      dite_eq_right (by rw [hv]; omega)]
  · by_cases hi2 : i.val < 1 + Nat.clog 2 n
    · have hv : (quadSelPEmb n i).val = Nat.clog 2 n + (i.val - 1) := by
        change (if h1 : i.val = 0 then _ else if h2 : i.val < 1 + Nat.clog 2 n then
          (⟨Nat.clog 2 n + (i.val - 1), _⟩ : Fin _) else _).val = _
        rw [dite_eq_right hi1, dite_eq_left hi2]
      rw [finAppend_of_lt _ _ _ (by rw [hv]; unfold quadSelRegWidth; omega),
        finAppend_of_lt _ _ i hi2, finAppend_of_ge _ _ _ (by dsimp only; omega)]
      dsimp only [quadSelState]
      rw [dite_eq_right (by rw [hv]; omega), dite_eq_left (by rw [hv]; omega)]
      congr 1; exact Fin.ext (by dsimp only; rw [hv]; omega)
    · have hv : (quadSelPEmb n i).val = quadSelRegWidth n + (i.val - 1 - Nat.clog 2 n) := by
        change (if h1 : i.val = 0 then _ else if h2 : i.val < 1 + Nat.clog 2 n then _ else
          (⟨quadSelRegWidth n + _, _⟩ : Fin _)).val = _
        rw [dite_eq_right hi1, dite_eq_right hi2]
      rw [finAppend_of_ge _ _ _ (by rw [hv]; omega), finAppend_of_ge _ _ i (by omega)]
      congr 1; exact Fin.ext (by dsimp only; rw [hv]; omega)

private lemma update_append_sys {m n : ℕ} (ℓ : Fin m → Bool) (φ : Fin n → Bool) (r : Fin n)
    (b : Bool) :
    Function.update (Fin.append ℓ φ) (Fin.natAdd m r) b =
      Fin.append ℓ (Function.update φ r b) := by
  funext w
  by_cases hw : w = Fin.natAdd m r
  · subst hw; rw [Function.update_self, Fin.append_right, Function.update_self]
  · rw [Function.update_of_ne hw]
    by_cases hwm : w.val < m
    · rw [finAppend_of_lt _ _ w hwm, finAppend_of_lt _ _ w hwm]
    · rw [finAppend_of_ge _ _ w (by omega), finAppend_of_ge _ _ w (by omega)]
      have hne : (⟨w.val - m, by omega⟩ : Fin n) ≠ r := fun h ↦ hw (by
        have hv := congrArg Fin.val h; dsimp only at hv
        exact Fin.ext (by dsimp only [Fin.val_natAdd]; omega))
      rw [Function.update_of_ne hne]

private lemma quadSelQEmb_sys {n : ℕ} (p : Fin n) :
    quadSelQEmb n (injectSysEmb 2 n p) = Fin.natAdd (quadSelRegWidth n) p := by
  apply Fin.ext
  have hv := injectSysEmb_val 2 n p
  change (if h1 : (injectSysEmb 2 n p).val < 2 then _
    else if h2 : (injectSysEmb 2 n p).val < 2 + Nat.clog 2 n then _
    else (⟨quadSelRegWidth n + ((injectSysEmb 2 n p).val - 2 - Nat.clog 2 n), _⟩ : Fin _)).val = _
  rw [dite_eq_right (by omega), dite_eq_right (by omega)]
  dsimp only [Fin.val_natAdd]; omega

private lemma quadSelPEmb_sys {n : ℕ} (q : Fin n) :
    quadSelPEmb n (injectSysEmb 1 n q) = Fin.natAdd (quadSelRegWidth n) q := by
  apply Fin.ext
  have hv := injectSysEmb_val 1 n q
  change (if h1 : (injectSysEmb 1 n q).val = 0 then _
    else if h2 : (injectSysEmb 1 n q).val < 1 + Nat.clog 2 n then _
    else (⟨quadSelRegWidth n + ((injectSysEmb 1 n q).val - 1 - Nat.clog 2 n), _⟩ : Fin _)).val = _
  rw [dite_eq_right (by omega), dite_eq_right (by omega)]
  dsimp only [Fin.val_natAdd]; omega

private lemma update_inject_sys {k_aux n : ℕ} (a : Fin k_aux → Bool)
    (ctrl : Fin (Nat.clog 2 n) → Bool) (φ : Fin n → Bool) (r : Fin n) (b : Bool) :
    Function.update (Fin.append (Fin.append a ctrl) φ) (injectSysEmb k_aux n r) b =
      Fin.append (Fin.append a ctrl) (Function.update φ r b) := by
  have heq : injectSysEmb k_aux n r = Fin.natAdd (k_aux + Nat.clog 2 n) r :=
    Fin.ext (injectSysEmb_val k_aux n r)
  rw [heq, update_append_sys]

/-- Section 2.1 Eq. (4) & Eq. (11) correctness theorem: on every valid basis state
`|p, q, P₁, P₂⟩ ⊗ |φ⟩` with `p < q`, `selectQuadraticCircuit n` preserves the selection register
and applies `quadTermUnitary p q P₁ P₂ = (P₁)_p Z⃗_{p,q} (P₂)_q` to `|φ⟩`. -/
theorem selectQuadraticCircuit_eval_ket {n : ℕ} {p q : Fin n} (hpq : p < q)
    (P₁ : Fin 2 → Bool) (P₂ : Bool) (φ : Fin n → Bool) :
    let ℓ := quadSelState p q P₁ P₂
    (selectQuadraticCircuit n).eval (ket (Fin.append ℓ φ)) =
      ((if P₁ 1 then (-1 : ℂ) else 1) *
        (if P₁ 0 then (if φ p then -Complex.I else Complex.I) else 1) *
        (if rangeXor φ (p.val + 1) q.val then (-1 : ℂ) else 1) *
        (if P₂ then (if φ q then -Complex.I else Complex.I) else 1)) •
        ket (Fin.append ℓ (Function.update (Function.update φ p (!φ p)) q (!φ q))) := by
  intro ℓ
  have hne : p ≠ q := ne_of_lt hpq
  have hp_step : ((injectZCircuit n).mapWires (quadPEmb n)).eval
      (ket (Fin.append ℓ (suffixXor φ))) =
      (if suffixXor φ p then (-1 : ℂ) else 1) • ket (Fin.append ℓ (suffixXor φ)) :=
    eval_mapWires_diag_ket (injectZCircuit n) (quadPEmb n) _ _
      (by rw [comp_quadPEmb]; exact injectZCircuit_eval_ket p (suffixXor φ))
  have hq_step : ((injectZCircuit n).mapWires (quadQEmb n)).eval
      (ket (Fin.append ℓ (suffixXor φ))) =
      (if suffixXor φ q then (-1 : ℂ) else 1) • ket (Fin.append ℓ (suffixXor φ)) :=
    eval_mapWires_diag_ket (injectZCircuit n) (quadQEmb n) _ _
      (by rw [comp_quadQEmb]; exact injectZCircuit_eval_ket q (suffixXor φ))
  have hselQ : ((injectSelectQCircuit n).mapWires (quadSelQEmb n)).eval (ket (Fin.append ℓ φ)) =
      (selectQGate P₁).1 (fun _ ↦ false) (fun _ ↦ φ p) •
        ket (Fin.append ℓ (Function.update φ p false)) +
      (selectQGate P₁).1 (fun _ ↦ true) (fun _ ↦ φ p) •
        ket (Fin.append ℓ (Function.update φ p true)) := by
    have h1 := eval_mapWires_singleWire_ket (injectSelectQCircuit n) (quadSelQEmb n)
      (injectSysEmb 2 n p) (Fin.append ℓ φ)
      ((selectQGate P₁).1 (fun _ ↦ false) (fun _ ↦ φ p))
      ((selectQGate P₁).1 (fun _ ↦ true) (fun _ ↦ φ p))
      (by rw [comp_quadSelQEmb, update_inject_sys, update_inject_sys]
          exact injectSelectQCircuit_eval_ket P₁ p φ)
    simpa only [quadSelQEmb_sys, update_append_sys] using h1
  have hselP : ∀ ψ : Fin n → Bool,
      ((injectSelectPCircuit n).mapWires (quadSelPEmb n)).eval (ket (Fin.append ℓ ψ)) =
        (selectPGate P₂).1 (fun _ ↦ false) (fun _ ↦ ψ q) •
          ket (Fin.append ℓ (Function.update ψ q false)) +
        (selectPGate P₂).1 (fun _ ↦ true) (fun _ ↦ ψ q) •
          ket (Fin.append ℓ (Function.update ψ q true)) := by
    intro ψ
    have h1 := eval_mapWires_singleWire_ket (injectSelectPCircuit n) (quadSelPEmb n)
      (injectSysEmb 1 n q) (Fin.append ℓ ψ)
      ((selectPGate P₂).1 (fun _ ↦ false) (fun _ ↦ ψ q))
      ((selectPGate P₂).1 (fun _ ↦ true) (fun _ ↦ ψ q))
      (by rw [comp_quadSelPEmb, update_inject_sys, update_inject_sys]
          exact injectSelectPCircuit_eval_ket P₂ q ψ)
    simpa only [quadSelPEmb_sys, update_append_sys] using h1
  simp only [selectQuadraticCircuit, LayeredCircuit.eval_append, eval_ladder_right_ket,
    hp_step, map_smul, hq_step, smul_smul, eval_ladder_dagger_right_ket, negIGlobalCircuit_eval_ket,
    hselQ, map_add, hselP, Function.update_of_ne hne.symm, selectQGate_apply, selectPGate_apply]
  have hrx : (suffixXor φ p ^^ suffixXor φ q) = (φ p ^^ rangeXor φ (p.val + 1) q.val) := by
    rw [suffixXor_xor_suffixXor φ (le_of_lt hpq)]
    have hsplit := rangeXor_split φ (Nat.le_succ p.val) (Nat.succ_le_of_lt hpq)
    rw [rangeXor_succ, dite_eq_left p.isLt] at hsplit
    exact hsplit
  have hsign : (if suffixXor φ q then (-1 : ℂ) else 1) * (if suffixXor φ p then (-1 : ℂ) else 1) =
      (if φ p then (-1 : ℂ) else 1) * (if rangeXor φ (p.val + 1) q.val then (-1 : ℂ) else 1) := by
    have h1 : (if suffixXor φ q then (-1 : ℂ) else 1) * (if suffixXor φ p then (-1 : ℂ) else 1) =
        if suffixXor φ p ^^ suffixXor φ q then (-1 : ℂ) else 1 := by
      cases suffixXor φ p <;> cases suffixXor φ q <;> norm_num
    rw [h1, hrx]
    cases φ p <;> cases rangeXor φ (p.val + 1) q.val <;> norm_num
  have h1mul : ((if suffixXor φ p then (-1 : ℂ) else 1) *
      (if suffixXor φ q then (-1 : ℂ) else 1)) * (-Complex.I) =
      (-Complex.I) * ((if φ p then (-1 : ℂ) else 1) *
        (if rangeXor φ (p.val + 1) q.val then (-1 : ℂ) else 1)) := by
    rw [mul_comm (if suffixXor φ p then (-1 : ℂ) else 1), hsign]; ring
  rw [h1mul]
  cases hp0 : P₁ 0 <;> cases hp1 : P₁ 1 <;> cases hP2 : P₂ <;> cases hφp : φ p <;>
    cases hφq : φ q <;> cases hrz : rangeXor φ (p.val + 1) q.val <;>
    simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte, zero_mul, zero_smul, add_zero, zero_add, smul_smul] <;>
    (congr 1; apply Complex.ext <;> norm_num)

/-- Section 2.2 exact equivalence: `selectQuadraticStarCircuit n` implements the exact same action
as `selectQuadraticCircuit n` on every valid basis state `|p, q, P₁, P₂⟩ ⊗ |φ⟩`. -/
theorem selectQuadraticStarCircuit_eval_ket {n : ℕ} (p q : Fin n)
    (P₁ : Fin 2 → Bool) (P₂ : Bool) (φ : Fin n → Bool) :
    let ℓ := quadSelState p q P₁ P₂
    (selectQuadraticStarCircuit n).eval (ket (Fin.append ℓ φ)) =
      (selectQuadraticCircuit n).eval (ket (Fin.append ℓ φ)) := by
  intro ℓ
  have hZ : ∀ e : Fin (Nat.clog 2 n + n) ↪ Fin (quadSelRegWidth n + n),
      ((injectZStarCircuit n).mapWires e).matrix = ((injectZCircuit n).mapWires e).matrix := by
    intro e
    rw [LayeredCircuit.matrix_mapWires_eq_place, LayeredCircuit.matrix_mapWires_eq_place,
      injectZStarCircuit_matrix_eq]
  have hQ : ∀ ψ : Fin n → Bool,
      ((injectSelectQStarCircuit n).mapWires (quadSelQEmb n)).eval (ket (Fin.append ℓ ψ)) =
        ((injectSelectQCircuit n).mapWires (quadSelQEmb n)).eval (ket (Fin.append ℓ ψ)) := by
    intro ψ
    have h1 := eval_mapWires_singleWire_ket (injectSelectQStarCircuit n) (quadSelQEmb n)
      (injectSysEmb 2 n p) (Fin.append ℓ ψ)
      ((selectQGate P₁).1 (fun _ ↦ false) (fun _ ↦ ψ p))
      ((selectQGate P₁).1 (fun _ ↦ true) (fun _ ↦ ψ p))
      (by rw [comp_quadSelQEmb, update_inject_sys, update_inject_sys,
            injectSelectQStarCircuit_eval_ket]
          exact injectSelectQCircuit_eval_ket P₁ p ψ)
    have h2 := eval_mapWires_singleWire_ket (injectSelectQCircuit n) (quadSelQEmb n)
      (injectSysEmb 2 n p) (Fin.append ℓ ψ)
      ((selectQGate P₁).1 (fun _ ↦ false) (fun _ ↦ ψ p))
      ((selectQGate P₁).1 (fun _ ↦ true) (fun _ ↦ ψ p))
      (by rw [comp_quadSelQEmb, update_inject_sys, update_inject_sys]
          exact injectSelectQCircuit_eval_ket P₁ p ψ)
    rw [h1, h2]
  have hP : ∀ ψ : Fin n → Bool,
      ((injectSelectPStarCircuit n).mapWires (quadSelPEmb n)).eval (ket (Fin.append ℓ ψ)) =
        ((injectSelectPCircuit n).mapWires (quadSelPEmb n)).eval (ket (Fin.append ℓ ψ)) := by
    intro ψ
    have h1 := eval_mapWires_singleWire_ket (injectSelectPStarCircuit n) (quadSelPEmb n)
      (injectSysEmb 1 n q) (Fin.append ℓ ψ)
      ((selectPGate P₂).1 (fun _ ↦ false) (fun _ ↦ ψ q))
      ((selectPGate P₂).1 (fun _ ↦ true) (fun _ ↦ ψ q))
      (by rw [comp_quadSelPEmb, update_inject_sys, update_inject_sys,
            injectSelectPStarCircuit_eval_ket]
          exact injectSelectPCircuit_eval_ket P₂ q ψ)
    have h2 := eval_mapWires_singleWire_ket (injectSelectPCircuit n) (quadSelPEmb n)
      (injectSysEmb 1 n q) (Fin.append ℓ ψ)
      ((selectPGate P₂).1 (fun _ ↦ false) (fun _ ↦ ψ q))
      ((selectPGate P₂).1 (fun _ ↦ true) (fun _ ↦ ψ q))
      (by rw [comp_quadSelPEmb, update_inject_sys, update_inject_sys]
          exact injectSelectPCircuit_eval_ket P₂ q ψ)
    rw [h1, h2]
  simp only [selectQuadraticStarCircuit, selectQuadraticCircuit, LayeredCircuit.eval_append]
  have hZeq : ∀ (e : Fin (Nat.clog 2 n + n) ↪ Fin (quadSelRegWidth n + n)) (v : Qubits _),
      ((injectZStarCircuit n).mapWires e).eval v = ((injectZCircuit n).mapWires e).eval v := by
    intro e v; rw [LayeredCircuit.eval_eq_unitaryEquiv, LayeredCircuit.eval_eq_unitaryEquiv, hZ e]
  rw [hZeq (quadPEmb n), hZeq (quadQEmb n), eval_ladder_right_ket]
  have hp_step : ((injectZCircuit n).mapWires (quadPEmb n)).eval
      (ket (Fin.append ℓ (suffixXor φ))) =
      (if suffixXor φ p then (-1 : ℂ) else 1) • ket (Fin.append ℓ (suffixXor φ)) :=
    eval_mapWires_diag_ket (injectZCircuit n) (quadPEmb n) _ _
      (by rw [comp_quadPEmb]; exact injectZCircuit_eval_ket p (suffixXor φ))
  have hq_step : ((injectZCircuit n).mapWires (quadQEmb n)).eval
      (ket (Fin.append ℓ (suffixXor φ))) =
      (if suffixXor φ q then (-1 : ℂ) else 1) • ket (Fin.append ℓ (suffixXor φ)) :=
    eval_mapWires_diag_ket (injectZCircuit n) (quadQEmb n) _ _
      (by rw [comp_quadQEmb]; exact injectZCircuit_eval_ket q (suffixXor φ))
  simp only [hp_step, map_smul, hq_step, smul_smul, eval_ladder_dagger_right_ket,
    negIGlobalCircuit_eval_ket, hQ φ]
  have hQ_exp := eval_mapWires_singleWire_ket (injectSelectQCircuit n) (quadSelQEmb n)
    (injectSysEmb 2 n p) (Fin.append ℓ φ)
    ((selectQGate P₁).1 (fun _ ↦ false) (fun _ ↦ φ p))
    ((selectQGate P₁).1 (fun _ ↦ true) (fun _ ↦ φ p))
    (by rw [comp_quadSelQEmb, update_inject_sys, update_inject_sys]
        exact injectSelectQCircuit_eval_ket P₁ p φ)
  rw [quadSelQEmb_sys, update_append_sys, update_append_sys] at hQ_exp
  simp only [hQ_exp, map_add, map_smul, hP]

/-! ### Externally controlled quadratic `Select(H)` (§2.1 line 266 + §2.2) -/

private def ctrlQuadShift {M n : ℕ} (e : Fin M ↪ Fin (quadSelRegWidth n + n)) :
    Fin (1 + M) ↪ Fin (1 + quadSelRegWidth n + n) :=
  ⟨fun i ↦ if h : i.val = 0 then ⟨0, by unfold quadSelRegWidth; omega⟩
           else ⟨1 + (e ⟨i.val - 1, by omega⟩).val, by
             have := (e ⟨i.val - 1, by omega⟩).isLt; omega⟩,
   fun i j hij ↦ by
    have hv := congrArg Fin.val hij; dsimp only at hv
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · exact Fin.ext (by omega)
    · simp only [hi, hj, ↓reduceDIte] at hv; omega
    · simp only [hi, hj, ↓reduceDIte] at hv; omega
    · simp only [hi, hj, ↓reduceDIte] at hv
      have he := e.injective (Fin.ext (show (e ⟨i.val - 1, by omega⟩).val =
        (e ⟨j.val - 1, by omega⟩).val by omega))
      exact Fin.ext (by have := congrArg Fin.val he; dsimp only at this; omega)⟩

private def ctrlQuadSysEmb (n : ℕ) : Fin n ↪ Fin (1 + quadSelRegWidth n + n) :=
  rightSysEmb (1 + quadSelRegWidth n) n

private def ctrlQuadPEmb (n : ℕ) :
    Fin (1 + Nat.clog 2 n + n) ↪ Fin (1 + quadSelRegWidth n + n) :=
  (⟨fun i ↦ ⟨i.val, by omega⟩, fun i j h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩ :
    Fin (1 + Nat.clog 2 n + n) ↪ Fin (1 + (Nat.clog 2 n + n))).trans
    (ctrlQuadShift (quadPEmb n))

private def ctrlQuadQEmb (n : ℕ) :
    Fin (1 + Nat.clog 2 n + n) ↪ Fin (1 + quadSelRegWidth n + n) :=
  (⟨fun i ↦ ⟨i.val, by omega⟩, fun i j h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩ :
    Fin (1 + Nat.clog 2 n + n) ↪ Fin (1 + (Nat.clog 2 n + n))).trans
    (ctrlQuadShift (quadQEmb n))

private def ctrlQuadSelQEmb (n : ℕ) :
    Fin (3 + Nat.clog 2 n + n) ↪ Fin (1 + quadSelRegWidth n + n) :=
  (⟨fun i ↦ ⟨i.val, by omega⟩, fun i j h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩ :
    Fin (3 + Nat.clog 2 n + n) ↪ Fin (1 + (2 + Nat.clog 2 n + n))).trans
    (ctrlQuadShift (quadSelQEmb n))

private def ctrlQuadSelPEmb (n : ℕ) :
    Fin (2 + Nat.clog 2 n + n) ↪ Fin (1 + quadSelRegWidth n + n) :=
  (⟨fun i ↦ ⟨i.val, by omega⟩, fun i j h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩ :
    Fin (2 + Nat.clog 2 n + n) ↪ Fin (1 + (1 + Nat.clog 2 n + n))).trans
    (ctrlQuadShift (quadSelPEmb n))

/-- Section 2.1 line 266 + §2.2 externally controlled quadratic `Select(H)` on
`1 + (2 ⌈log₂ n⌉ + 3) + n` qubits (`0 = external ctrl`, `1..2d+3 = sel`, `2d+4.. = ψ`):
exact `T`-count `48(n - 1) + 28`, exact `T`-depth `48 ⌈log₂ n⌉ + 16` (`n ≥ 1`), `0` ancillae. -/
def ctrlSelectQuadraticStarCircuit (n : ℕ) : LayeredCircuit (1 + quadSelRegWidth n + n) :=
  LayeredCircuit.single1 .gSdg rfl ⟨0, by omega⟩ ++
    (logDepthLadderCircuit n).mapWires (ctrlQuadSysEmb n) ++
    (ctrlInjectZStarCircuit n).mapWires (ctrlQuadPEmb n) ++
    (ctrlInjectZStarCircuit n).mapWires (ctrlQuadQEmb n) ++
    ((logDepthLadderCircuit n).dagger).mapWires (ctrlQuadSysEmb n) ++
    (ctrlInjectSelectQStarCircuit n).mapWires (ctrlQuadSelQEmb n) ++
    (ctrlInjectSelectPStarCircuit n).mapWires (ctrlQuadSelPEmb n)

private lemma comp_ctrlQuadShift {M n : ℕ} (e : Fin M ↪ Fin (quadSelRegWidth n + n))
    (c : Bool) (ℓ : Fin (quadSelRegWidth n) → Bool) (ψ : Fin n → Bool) :
    Fin.append (Fin.append (fun _ : Fin 1 ↦ c) ℓ) ψ ∘ ctrlQuadShift e =
      Fin.append (fun _ : Fin 1 ↦ c) (Fin.append ℓ ψ ∘ e) := by
  funext i; rw [Function.comp_apply]
  by_cases hi : i.val = 0
  · have hv : (ctrlQuadShift e i).val = 0 := by
      change (if h : i.val = 0 then (⟨0, _⟩ : Fin _) else _).val = 0; rw [dite_eq_left hi]
    rw [finAppend_of_lt _ _ _ (by rw [hv]; omega),
      finAppend_of_lt _ _ _ (by dsimp only; rw [hv]; omega),
      finAppend_of_lt _ _ i (by omega)]
  · have hv : (ctrlQuadShift e i).val = 1 + (e ⟨i.val - 1, by omega⟩).val := by
      change (if h : i.val = 0 then _ else (⟨1 + _, _⟩ : Fin _)).val = _; rw [dite_eq_right hi]
    rw [finAppend_of_ge _ _ i (by omega), Function.comp_apply]
    by_cases he : (e ⟨i.val - 1, by omega⟩).val < quadSelRegWidth n
    · rw [finAppend_of_lt _ _ _ (by rw [hv]; omega),
        finAppend_of_ge _ _ _ (by dsimp only; rw [hv]; omega),
        finAppend_of_lt _ _ _ he]
      congr 1; exact Fin.ext (by dsimp only; rw [hv]; omega)
    · rw [finAppend_of_ge _ _ _ (by rw [hv]; omega), finAppend_of_ge _ _ _ (by omega)]
      congr 1; exact Fin.ext (by dsimp only; rw [hv]; omega)

private lemma ctrlQuad_assoc_append {k_aux n : ℕ} (c : Bool) (a : Fin k_aux → Bool)
    (ctrl : Fin (Nat.clog 2 n) → Bool) (ψ : Fin n → Bool)
    (i : Fin ((1 + k_aux) + Nat.clog 2 n + n)) :
    Fin.append (fun _ : Fin 1 ↦ c) (Fin.append (Fin.append a ctrl) ψ) ⟨i.val, by omega⟩ =
      Fin.append (Fin.append (Fin.append (fun _ : Fin 1 ↦ c) a) ctrl) ψ i := by
  by_cases hi0 : i.val = 0
  · rw [finAppend_of_lt _ _ _ (by dsimp only; omega),
      finAppend_of_lt _ _ i (by omega),
      finAppend_of_lt _ _ _ (by dsimp only; omega),
      finAppend_of_lt _ _ _ (by dsimp only; omega)]
  · by_cases hik : i.val < 1 + k_aux
    · rw [finAppend_of_ge _ _ _ (by dsimp only; omega),
        finAppend_of_lt _ _ _ (by dsimp only; omega),
        finAppend_of_lt _ _ _ (by dsimp only; omega),
        finAppend_of_lt _ _ i (by omega),
        finAppend_of_lt _ _ _ (by dsimp only; omega),
        finAppend_of_ge _ _ _ (by dsimp only; omega)]
    · by_cases hid : i.val < 1 + k_aux + Nat.clog 2 n
      · rw [finAppend_of_ge _ _ _ (by dsimp only; omega),
          finAppend_of_lt _ _ _ (by dsimp only; omega),
          finAppend_of_ge _ _ _ (by dsimp only; omega),
          finAppend_of_lt _ _ i hid,
          finAppend_of_ge _ _ _ (by dsimp only; omega)]
        congr 1; exact Fin.ext (by dsimp only; omega)
      · rw [finAppend_of_ge _ _ _ (by dsimp only; omega),
          finAppend_of_ge _ _ _ (by dsimp only; omega),
          finAppend_of_ge _ _ i (by omega)]
        congr 1; exact Fin.ext (by dsimp only; omega)

/-- Section 2.1 line 266 + §2.2 correctness of `ctrlSelectQuadraticStarCircuit n`:
when `c = true`, applies `quadTermUnitary p q P₁ P₂` to `|φ⟩`; when `c = false`, acts strictly as
identity on `|false, p, q, P₁, P₂⟩ ⊗ |φ⟩`. -/
theorem ctrlSelectQuadraticStarCircuit_eval_ket {n : ℕ} (c : Bool) {p q : Fin n} (hpq : p < q)
    (P₁ : Fin 2 → Bool) (P₂ : Bool) (φ : Fin n → Bool) :
    let ℓ := Fin.append (fun _ : Fin 1 ↦ c) (quadSelState p q P₁ P₂)
    (ctrlSelectQuadraticStarCircuit n).eval (ket (Fin.append ℓ φ)) =
      if c then
        ((if P₁ 1 then (-1 : ℂ) else 1) *
          (if P₁ 0 then (if φ p then -Complex.I else Complex.I) else 1) *
          (if rangeXor φ (p.val + 1) q.val then (-1 : ℂ) else 1) *
          (if P₂ then (if φ q then -Complex.I else Complex.I) else 1)) •
          ket (Fin.append ℓ (Function.update (Function.update φ p (!φ p)) q (!φ q)))
      else ket (Fin.append ℓ φ) := by
  intro ℓ
  have hne : p ≠ q := ne_of_lt hpq
  have h0 : Fin.append ℓ φ ⟨0, by omega⟩ = c := by
    rw [finAppend_of_lt _ _ _ (by dsimp only; omega)]
    dsimp only [ℓ]
    rw [finAppend_of_lt _ _ _ (by dsimp only; omega)]
  have hcompP : ∀ ψ : Fin n → Bool,
      Fin.append ℓ ψ ∘ ctrlQuadPEmb n =
        Fin.append (Fin.append (fun _ : Fin 1 ↦ c) (natToBits (Nat.clog 2 n) p.val)) ψ := by
    intro ψ; funext i
    have h1 := congrFun (comp_ctrlQuadShift (quadPEmb n) c (quadSelState p q P₁ P₂) ψ)
      (⟨i.val, by omega⟩ : Fin (1 + (Nat.clog 2 n + n)))
    rw [comp_quadPEmb] at h1
    change (Fin.append ℓ ψ ∘ ctrlQuadShift (quadPEmb n))
      (⟨i.val, by omega⟩ : Fin (1 + (Nat.clog 2 n + n))) = _
    rw [h1]
    by_cases hi0 : i.val = 0
    · rw [finAppend_of_lt _ _ _ (by dsimp only; omega), finAppend_of_lt _ _ i (by omega),
        finAppend_of_lt _ _ _ (by dsimp only; omega)]
    · by_cases hid : i.val < 1 + Nat.clog 2 n
      · rw [finAppend_of_ge _ _ _ (by dsimp only; omega),
          finAppend_of_lt _ _ _ (by dsimp only; omega),
          finAppend_of_lt _ _ i hid, finAppend_of_ge _ _ _ (by dsimp only; omega)]
      · rw [finAppend_of_ge _ _ _ (by dsimp only; omega),
          finAppend_of_ge _ _ _ (by dsimp only; omega), finAppend_of_ge _ _ i (by omega)]
        congr 1; exact Fin.ext (by dsimp only; omega)
  have hcompQ : ∀ ψ : Fin n → Bool,
      Fin.append ℓ ψ ∘ ctrlQuadQEmb n =
        Fin.append (Fin.append (fun _ : Fin 1 ↦ c) (natToBits (Nat.clog 2 n) q.val)) ψ := by
    intro ψ; funext i
    have h1 := congrFun (comp_ctrlQuadShift (quadQEmb n) c (quadSelState p q P₁ P₂) ψ)
      (⟨i.val, by omega⟩ : Fin (1 + (Nat.clog 2 n + n)))
    rw [comp_quadQEmb] at h1
    change (Fin.append ℓ ψ ∘ ctrlQuadShift (quadQEmb n))
      (⟨i.val, by omega⟩ : Fin (1 + (Nat.clog 2 n + n))) = _
    rw [h1]
    by_cases hi0 : i.val = 0
    · rw [finAppend_of_lt _ _ _ (by dsimp only; omega), finAppend_of_lt _ _ i (by omega),
        finAppend_of_lt _ _ _ (by dsimp only; omega)]
    · by_cases hid : i.val < 1 + Nat.clog 2 n
      · rw [finAppend_of_ge _ _ _ (by dsimp only; omega),
          finAppend_of_lt _ _ _ (by dsimp only; omega),
          finAppend_of_lt _ _ i hid, finAppend_of_ge _ _ _ (by dsimp only; omega)]
      · rw [finAppend_of_ge _ _ _ (by dsimp only; omega),
          finAppend_of_ge _ _ _ (by dsimp only; omega), finAppend_of_ge _ _ i (by omega)]
        congr 1; exact Fin.ext (by dsimp only; omega)
  have hcompSelQ : ∀ ψ : Fin n → Bool,
      Fin.append ℓ ψ ∘ ctrlQuadSelQEmb n =
        Fin.append (Fin.append (Fin.append (fun _ : Fin 1 ↦ c) P₁)
          (natToBits (Nat.clog 2 n) p.val)) ψ := by
    intro ψ; funext i
    have h1 := congrFun (comp_ctrlQuadShift (quadSelQEmb n) c (quadSelState p q P₁ P₂) ψ)
      (⟨i.val, by omega⟩ : Fin (1 + (2 + Nat.clog 2 n + n)))
    rw [comp_quadSelQEmb] at h1
    change (Fin.append ℓ ψ ∘ ctrlQuadShift (quadSelQEmb n))
      (⟨i.val, by omega⟩ : Fin (1 + (2 + Nat.clog 2 n + n))) = _
    rw [h1]
    exact ctrlQuad_assoc_append c P₁ (natToBits (Nat.clog 2 n) p.val) ψ i
  have hcompSelP : ∀ ψ : Fin n → Bool,
      Fin.append ℓ ψ ∘ ctrlQuadSelPEmb n =
        Fin.append (Fin.append (fun i : Fin 2 ↦ if i = 0 then c else P₂)
          (natToBits (Nat.clog 2 n) q.val)) ψ := by
    intro ψ; funext i
    have h1 := congrFun (comp_ctrlQuadShift (quadSelPEmb n) c (quadSelState p q P₁ P₂) ψ)
      (⟨i.val, by omega⟩ : Fin (1 + (1 + Nat.clog 2 n + n)))
    rw [comp_quadSelPEmb] at h1
    change (Fin.append ℓ ψ ∘ ctrlQuadShift (quadSelPEmb n))
      (⟨i.val, by omega⟩ : Fin (1 + (1 + Nat.clog 2 n + n))) = _
    rw [h1]
    have ha : Fin.append (fun _ : Fin 1 ↦ c) (fun _ : Fin 1 ↦ P₂) =
        fun j : Fin 2 ↦ if j = 0 then c else P₂ := by funext j; fin_cases j <;> rfl
    rw [← ha]
    exact ctrlQuad_assoc_append c (fun _ : Fin 1 ↦ P₂) (natToBits (Nat.clog 2 n) q.val) ψ i
  have hSelQ_sys : ctrlQuadSelQEmb n (injectSysEmb 3 n p) =
      Fin.natAdd (1 + quadSelRegWidth n) p := by
    apply Fin.ext
    have hv := injectSysEmb_val 3 n p
    change (ctrlQuadShift (quadSelQEmb n)
      (⟨(injectSysEmb 3 n p).val, by omega⟩ : Fin (1 + (2 + Nat.clog 2 n + n)))).val = _
    change (if h : (injectSysEmb 3 n p).val = 0 then _
      else (⟨1 + (quadSelQEmb n ⟨(injectSysEmb 3 n p).val - 1, _⟩).val, _⟩ : Fin _)).val = _
    rw [dite_eq_right (by omega)]
    have hv2 := injectSysEmb_val 2 n p
    have heq : (⟨(injectSysEmb 3 n p).val - 1, by omega⟩ : Fin (2 + Nat.clog 2 n + n)) =
        injectSysEmb 2 n p := Fin.ext (by dsimp only; omega)
    dsimp only
    rw [heq, quadSelQEmb_sys]; dsimp only [Fin.val_natAdd]; omega
  have hSelP_sys : ctrlQuadSelPEmb n (injectSysEmb 2 n q) =
      Fin.natAdd (1 + quadSelRegWidth n) q := by
    apply Fin.ext
    have hv := injectSysEmb_val 2 n q
    change (ctrlQuadShift (quadSelPEmb n)
      (⟨(injectSysEmb 2 n q).val, by omega⟩ : Fin (1 + (1 + Nat.clog 2 n + n)))).val = _
    change (if h : (injectSysEmb 2 n q).val = 0 then _
      else (⟨1 + (quadSelPEmb n ⟨(injectSysEmb 2 n q).val - 1, _⟩).val, _⟩ : Fin _)).val = _
    rw [dite_eq_right (by omega)]
    have hv1 := injectSysEmb_val 1 n q
    have heq : (⟨(injectSysEmb 2 n q).val - 1, by omega⟩ : Fin (1 + Nat.clog 2 n + n)) =
        injectSysEmb 1 n q := Fin.ext (by dsimp only; omega)
    dsimp only
    rw [heq, quadSelPEmb_sys]; dsimp only [Fin.val_natAdd]; omega
  have hp_step : ((ctrlInjectZStarCircuit n).mapWires (ctrlQuadPEmb n)).eval
      (ket (Fin.append ℓ (suffixXor φ))) =
      (if c && suffixXor φ p then (-1 : ℂ) else 1) • ket (Fin.append ℓ (suffixXor φ)) :=
    eval_mapWires_diag_ket (ctrlInjectZStarCircuit n) (ctrlQuadPEmb n) _ _
      (by rw [hcompP]; exact ctrlInjectZStarCircuit_eval_ket c p (suffixXor φ))
  have hq_step : ((ctrlInjectZStarCircuit n).mapWires (ctrlQuadQEmb n)).eval
      (ket (Fin.append ℓ (suffixXor φ))) =
      (if c && suffixXor φ q then (-1 : ℂ) else 1) • ket (Fin.append ℓ (suffixXor φ)) :=
    eval_mapWires_diag_ket (ctrlInjectZStarCircuit n) (ctrlQuadQEmb n) _ _
      (by rw [hcompQ]; exact ctrlInjectZStarCircuit_eval_ket c q (suffixXor φ))
  have hselQ : ((ctrlInjectSelectQStarCircuit n).mapWires (ctrlQuadSelQEmb n)).eval
      (ket (Fin.append ℓ φ)) =
      let G : Gate 1 := if c then selectQGate P₁ else 1
      G.1 (fun _ ↦ false) (fun _ ↦ φ p) • ket (Fin.append ℓ (Function.update φ p false)) +
      G.1 (fun _ ↦ true) (fun _ ↦ φ p) • ket (Fin.append ℓ (Function.update φ p true)) := by
    have h1 := eval_mapWires_singleWire_ket (ctrlInjectSelectQStarCircuit n) (ctrlQuadSelQEmb n)
      (injectSysEmb 3 n p) (Fin.append ℓ φ)
      ((if c then selectQGate P₁ else (1 : Gate 1)).1 (fun _ ↦ false) (fun _ ↦ φ p))
      ((if c then selectQGate P₁ else (1 : Gate 1)).1 (fun _ ↦ true) (fun _ ↦ φ p))
      (by rw [hcompSelQ, update_inject_sys, update_inject_sys]
          exact ctrlInjectSelectQStarCircuit_eval_ket c P₁ p φ)
    simpa only [hSelQ_sys, update_append_sys] using h1
  have hselP : ∀ ψ : Fin n → Bool,
      ((ctrlInjectSelectPStarCircuit n).mapWires (ctrlQuadSelPEmb n)).eval
        (ket (Fin.append ℓ ψ)) =
        let G : Gate 1 := if c then selectPGate P₂ else 1
        G.1 (fun _ ↦ false) (fun _ ↦ ψ q) • ket (Fin.append ℓ (Function.update ψ q false)) +
        G.1 (fun _ ↦ true) (fun _ ↦ ψ q) • ket (Fin.append ℓ (Function.update ψ q true)) := by
    intro ψ
    have h1 := eval_mapWires_singleWire_ket (ctrlInjectSelectPStarCircuit n) (ctrlQuadSelPEmb n)
      (injectSysEmb 2 n q) (Fin.append ℓ ψ)
      ((if c then selectPGate P₂ else (1 : Gate 1)).1 (fun _ ↦ false) (fun _ ↦ ψ q))
      ((if c then selectPGate P₂ else (1 : Gate 1)).1 (fun _ ↦ true) (fun _ ↦ ψ q))
      (by rw [hcompSelP, update_inject_sys, update_inject_sys]
          exact ctrlInjectSelectPStarCircuit_eval_ket c P₂ q ψ)
    simpa only [hSelP_sys, update_append_sys] using h1
  simp only [ctrlSelectQuadraticStarCircuit, ctrlQuadSysEmb, LayeredCircuit.eval_append,
    eval_single1_phaseSdg, h0, map_smul, eval_ladder_right_ket, hp_step, hq_step, smul_smul,
    eval_ladder_dagger_right_ket, hselQ, map_add, hselP]
  cases c
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, one_mul, one_smul]
    cases hφp : φ p <;> cases hφq : φ q <;>
    · simp only [OneMemClass.coe_one, Matrix.one_apply, Function.update_of_ne hne.symm,
        hφq, funext_iff, Fin.forall_fin_one, Bool.false_eq_true, Bool.true_eq_false,
        ↓reduceIte, zero_smul, one_smul, add_zero, zero_add]
      congr 1; congr 1; funext j
      by_cases hqj : j = q
      · subst hqj; simp [hφq]
      · by_cases hpj : j = p
        · subst hpj; simp [hqj, hφp]
        · simp [hpj, hqj]
  · simp only [Bool.true_and, ↓reduceIte, Function.update_of_ne hne.symm,
      selectQGate_apply, selectPGate_apply]
    have hrx : (suffixXor φ p ^^ suffixXor φ q) = (φ p ^^ rangeXor φ (p.val + 1) q.val) := by
      rw [suffixXor_xor_suffixXor φ (le_of_lt hpq)]
      have hsplit := rangeXor_split φ (Nat.le_succ p.val) (Nat.succ_le_of_lt hpq)
      rw [rangeXor_succ, dite_eq_left p.isLt] at hsplit
      exact hsplit
    have hsign : ((-Complex.I) * (if suffixXor φ p then (-1 : ℂ) else 1)) *
        (if suffixXor φ q then (-1 : ℂ) else 1) =
        (-Complex.I) * ((if φ p then (-1 : ℂ) else 1) *
          (if rangeXor φ (p.val + 1) q.val then (-1 : ℂ) else 1)) := by
      have h1 : (if suffixXor φ p then (-1 : ℂ) else 1) *
          (if suffixXor φ q then (-1 : ℂ) else 1) =
          if suffixXor φ p ^^ suffixXor φ q then (-1 : ℂ) else 1 := by
        cases suffixXor φ p <;> cases suffixXor φ q <;> norm_num
      rw [mul_assoc, h1, hrx]
      cases φ p <;> cases rangeXor φ (p.val + 1) q.val <;>
        simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte] <;>
        (apply Complex.ext <;> norm_num)
    rw [hsign]
    cases hp0 : P₁ 0 <;> cases hp1 : P₁ 1 <;> cases hP2 : P₂ <;> cases hφp : φ p <;>
      cases hφq : φ q <;> cases hrz : rangeXor φ (p.val + 1) q.val <;>
      simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        Bool.true_eq_false, ↓reduceIte, zero_mul, zero_smul, add_zero, zero_add, smul_smul] <;>
      (congr 1; apply Complex.ext <;> norm_num)

/-! ### Exact Section 2.1–2.2 resource bounds -/

/-- Section 2.1 + §2.2 line 293 complexity of `selectQuadraticCircuit n`:
`T`-count `≤ 112(n - 1)`, `T`-depth `≤ 128 ⌈log₂ n⌉`, Clifford-count `≤ 196(n - 1) + 20`,
Clifford-depth `≤ 4(88 + 16 ⌈log₂ n⌉) ⌈log₂ n⌉ + 4 ⌈log₂ n⌉ + 20`, `0` ancillae. -/
theorem selectQuadraticCircuit_costs (n : ℕ) :
    (selectQuadraticCircuit n).tCount ≤ 112 * (n - 1) ∧
    (selectQuadraticCircuit n).tDepth ≤ 128 * Nat.clog 2 n ∧
    (selectQuadraticCircuit n).cliffordCount ≤ 196 * (n - 1) + 20 ∧
    (selectQuadraticCircuit n).cliffordDepth ≤
      4 * ((88 + 16 * Nat.clog 2 n) * Nat.clog 2 n) + 4 * Nat.clog 2 n + 20 := by
  have hz := table1_injectZ n
  have hq := table1_injectSelectQ n
  have hp := table1_injectSelectP n
  have hlc := logDepthLadderCircuit_cliffordCount_le n
  have hld := logDepthLadderCircuit_cliffordDepth_le n
  have hni := negIGlobalCircuit_costs (quadSelRegWidth n + n) (by unfold quadSelRegWidth; omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [selectQuadraticCircuit, LayeredCircuit.tCount_append, LayeredCircuit.tCount_mapWires,
      LayeredCircuit.tCount_dagger, logDepthLadderCircuit_tCount, hni.1]
    omega
  · simp only [selectQuadraticCircuit, LayeredCircuit.tDepth_append, LayeredCircuit.tDepth_mapWires,
      LayeredCircuit.tDepth_dagger, logDepthLadderCircuit_tDepth, hni.2.1]
    omega
  · simp only [selectQuadraticCircuit, LayeredCircuit.cliffordCount_append,
      LayeredCircuit.cliffordCount_mapWires, LayeredCircuit.cliffordCount_dagger, hni.2.2.1]
    omega
  · simp only [selectQuadraticCircuit, LayeredCircuit.cliffordDepth_append,
      LayeredCircuit.cliffordDepth_mapWires, LayeredCircuit.cliffordDepth_dagger, hni.2.2.2]
    omega

/-- Section 2.2 line 293 complexity of `selectQuadraticStarCircuit n`:
exact `T`-count `48(n - 1)`, exact `T`-depth `48 ⌈log₂ n⌉`, Clifford-count
`≤ 268(n - 1) + 12n + 16`, Clifford-depth `≤ 6(42 + 4 ⌈log₂ n⌉) ⌈log₂ n⌉ + 4 ⌈log₂ n⌉ + 28`,
`0` ancillae. -/
theorem selectQuadraticStarCircuit_costs (n : ℕ) :
    (selectQuadraticStarCircuit n).tCount = 48 * (n - 1) ∧
    (selectQuadraticStarCircuit n).tDepth = 48 * Nat.clog 2 n ∧
    (selectQuadraticStarCircuit n).cliffordCount ≤ 268 * (n - 1) + 12 * n + 16 ∧
    (selectQuadraticStarCircuit n).cliffordDepth ≤
      6 * ((42 + 4 * Nat.clog 2 n) * Nat.clog 2 n) + 4 * Nat.clog 2 n + 28 := by
  have hz := table1_injectZStar n
  have hq := table1_injectSelectQStar n
  have hp := table1_injectSelectPStar n
  have hlc := logDepthLadderCircuit_cliffordCount_le n
  have hld := logDepthLadderCircuit_cliffordDepth_le n
  have hni := negIGlobalCircuit_costs (quadSelRegWidth n + n) (by unfold quadSelRegWidth; omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [selectQuadraticStarCircuit, LayeredCircuit.tCount_append,
      LayeredCircuit.tCount_mapWires, LayeredCircuit.tCount_dagger, logDepthLadderCircuit_tCount,
      hz.1, hq.1, hp.1, hni.1]
    omega
  · simp only [selectQuadraticStarCircuit, LayeredCircuit.tDepth_append,
      LayeredCircuit.tDepth_mapWires, LayeredCircuit.tDepth_dagger, logDepthLadderCircuit_tDepth,
      hz.2.1, hq.2.1, hp.2.1, hni.2.1]
    omega
  · simp only [selectQuadraticStarCircuit, LayeredCircuit.cliffordCount_append,
      LayeredCircuit.cliffordCount_mapWires, LayeredCircuit.cliffordCount_dagger, hni.2.2.1]
    omega
  · simp only [selectQuadraticStarCircuit, LayeredCircuit.cliffordDepth_append,
      LayeredCircuit.cliffordDepth_mapWires, LayeredCircuit.cliffordDepth_dagger, hni.2.2.2]
    omega

/-- Section 2.1 line 266 + §2.2 complexity of `ctrlSelectQuadraticStarCircuit n`:
exact `T`-count `48(n - 1) + 28` (`n ≥ 1`), exact `T`-depth `48 ⌈log₂ n⌉ + 16` (`n ≥ 1`),
Clifford-count `≤ 268(n - 1) + 12n + 33`, Clifford-depth
`≤ 6(42 + 4 ⌈log₂ n⌉) ⌈log₂ n⌉ + 4 ⌈log₂ n⌉ + 45`, `0` ancillae. -/
theorem ctrlSelectQuadraticStarCircuit_costs (n : ℕ) :
    (0 < n → (ctrlSelectQuadraticStarCircuit n).tCount = 48 * (n - 1) + 28) ∧
    (0 < n → (ctrlSelectQuadraticStarCircuit n).tDepth = 48 * Nat.clog 2 n + 16) ∧
    (ctrlSelectQuadraticStarCircuit n).cliffordCount ≤ 268 * (n - 1) + 12 * n + 33 ∧
    (ctrlSelectQuadraticStarCircuit n).cliffordDepth ≤
      6 * ((42 + 4 * Nat.clog 2 n) * Nat.clog 2 n) + 4 * Nat.clog 2 n + 45 := by
  have hz := ctrlInjectZStarCircuit_costs n
  have hq := ctrlInjectSelectQStarCircuit_costs n
  have hp := ctrlInjectSelectPStarCircuit_costs n
  have hlc := logDepthLadderCircuit_cliffordCount_le n
  have hld := logDepthLadderCircuit_cliffordDepth_le n
  refine ⟨fun hn ↦ ?_, fun hn ↦ ?_, ?_, ?_⟩
  · simp only [ctrlSelectQuadraticStarCircuit, LayeredCircuit.tCount_append,
      LayeredCircuit.tCount_mapWires, LayeredCircuit.tCount_dagger, logDepthLadderCircuit_tCount,
      single1_tCount, ElemGate.isT_gSdg, Bool.false_eq_true, ↓reduceIte, hz.1, hq.1 hn, hp.1 hn]
    omega
  · simp only [ctrlSelectQuadraticStarCircuit, LayeredCircuit.tDepth_append,
      LayeredCircuit.tDepth_mapWires, LayeredCircuit.tDepth_dagger, logDepthLadderCircuit_tDepth,
      single1_tDepth, ElemGate.isT_gSdg, Bool.false_eq_true, ↓reduceIte, hz.2.1, hq.2.1 hn,
      hp.2.1 hn]
    omega
  · simp only [ctrlSelectQuadraticStarCircuit, LayeredCircuit.cliffordCount_append,
      LayeredCircuit.cliffordCount_mapWires, LayeredCircuit.cliffordCount_dagger,
      single1_cliffordCount, ElemGate.isT_gSdg, Bool.false_eq_true, ↓reduceIte]
    omega
  · simp only [ctrlSelectQuadraticStarCircuit, LayeredCircuit.cliffordDepth_append,
      LayeredCircuit.cliffordDepth_mapWires, LayeredCircuit.cliffordDepth_dagger,
      single1_cliffordDepth, ElemGate.isT_gSdg, Bool.false_eq_true, ↓reduceIte]
    omega

end Papers.arxiv_2004_04170
